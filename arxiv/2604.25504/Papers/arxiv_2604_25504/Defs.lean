module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Lapidoth, Baohua Ni, Ligong Wang, "The
   Equivalence of Causal and Noncausal State Information on Bipartite Networks With
   State-Cognizant Receivers", arXiv:2604.25504 (v1), https://arxiv.org/abs/2604.25504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

/-!
# Bipartite State-Dependent Networks: Core Definitions and Coding Schemes

Formalizes the bipartite multiterminal channel model, Figure 1 message-routing topology,
conditionally memoryless $n$-use channel law, message cardinalities, and causal/noncausal coding
schemes from Section 2 of Lapidoth, Ni, and Wang (`arXiv:2604.25504v1`).

## Main declarations

- `Papers.arxiv_2604_25504.BipartiteStateNetwork`,
  `Papers.arxiv_2604_25504.IsValidMessageRouting`,
  `Papers.arxiv_2604_25504.fig1EncoderMsgs`, `Papers.arxiv_2604_25504.fig1DecoderMsgs`,
  `Papers.arxiv_2604_25504.isValidMessageRouting_fig1`.
- `Papers.arxiv_2604_25504.memorylessChannelLaw`,
  `Papers.arxiv_2604_25504.memorylessChannelLaw_apply`,
  `Papers.arxiv_2604_25504.memorylessChannelLaw_const_state`.
- `Papers.arxiv_2604_25504.msgCard`, `Papers.arxiv_2604_25504.rateMsgCard`,
  `Papers.arxiv_2604_25504.CausalCodeFor`, `Papers.arxiv_2604_25504.NoncausalCodeFor`,
  `Papers.arxiv_2604_25504.CausalCode`, `Papers.arxiv_2604_25504.NoncausalCode`,
  `Papers.arxiv_2604_25504.CausalCodeFor.toNoncausalCodeFor`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 2, lines 185–265: `BipartiteStateNetwork`,
  `IsValidMessageRouting`, `BipartiteStateNetwork.IsValidMessageRouting`, `fig1EncoderMsgs`,
  `fig1DecoderMsgs`, `isValidMessageRouting_fig1`.
- Section 2, Equation (2) (lines 275–289): `memorylessChannelLaw`, `memorylessChannelLaw_def`,
  `memorylessChannelLaw_apply`, `memorylessChannelLaw_const_state`.
- Section 2, Equations (3)–(6), lines 291–355: `msgCard`, `rateMsgCard`, `MsgTuple`, `EncoderView`,
  `DecoderView`, `projEncoderView`, `projDecoderView`, `statePrefix`, `DecoderFor`,
  `CausalEncoderFor`, `NoncausalEncoderFor`, `encAt`, `CausalCodeFor`, `NoncausalCodeFor`,
  `CausalCode`, `NoncausalCode`, `CausalCodeFor.toNoncausalCodeFor`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_25504

/-! ### Section 1: Bipartite state-dependent network and Figure 1 topology -/

/-- A bipartite state-dependent network with `k` transmitters, `l` receivers, `numMsg` messages,
state alphabet `S`, transmitter input alphabets `X : Fin k → Type*`, receiver output alphabets
`Y : Fin l → Type*`, single-letter transition kernel `channelLaw s : DiscreteChannel ...`, and
autonomous blocklength-`n` state sequence distributions `stateLaw n`. -/
@[ext]
structure BipartiteStateNetwork (k l numMsg : ℕ) (S : Type*)
    (X : Fin k → Type*) (Y : Fin l → Type*) where
  /-- Subset of message indices $\mathcal{I}_a \subseteq [1:\Sigma]$ presented to Encoder `a`. -/
  encoderMsgs : Fin k → Finset (Fin numMsg)
  /-- Subset of message indices $\mathcal{J}_b \subseteq [1:\Sigma]$ intended for Decoder `b`. -/
  decoderMsgs : Fin l → Finset (Fin numMsg)
  /-- Single-letter conditional transition law $W(y_1,\dots,y_\ell \mid x_1,\dots,x_k,s)$. -/
  channelLaw : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b)
  /-- Autonomous blocklength-`n` state sequence distribution $\Pr\{S^n = s^n\}$. -/
  stateLaw : ∀ n : ℕ, PMF (Fin n → S)

/-- Message-routing validity condition: every message $\sigma \in [1:\Sigma]$ is presented to at
least one encoder and intended for at least one decoder. -/
def IsValidMessageRouting {k l numMsg : ℕ}
    (I_enc : Fin k → Finset (Fin numMsg)) (J_dec : Fin l → Finset (Fin numMsg)) : Prop :=
  (∀ σ : Fin numMsg, ∃ a : Fin k, σ ∈ I_enc a) ∧ (∀ σ : Fin numMsg, ∃ b : Fin l, σ ∈ J_dec b)

/-- Definitional unfolding of `IsValidMessageRouting`. -/
lemma isValidMessageRouting_def {k l numMsg : ℕ}
    (I_enc : Fin k → Finset (Fin numMsg)) (J_dec : Fin l → Finset (Fin numMsg)) :
    IsValidMessageRouting I_enc J_dec =
      ((∀ σ : Fin numMsg, ∃ a : Fin k, σ ∈ I_enc a) ∧
        (∀ σ : Fin numMsg, ∃ b : Fin l, σ ∈ J_dec b)) := rfl

/-- Equivalence characterization of `IsValidMessageRouting`. -/
@[simp, grind =] lemma isValidMessageRouting_iff {k l numMsg : ℕ}
    {I_enc : Fin k → Finset (Fin numMsg)} {J_dec : Fin l → Finset (Fin numMsg)} :
    IsValidMessageRouting I_enc J_dec ↔
      (∀ σ : Fin numMsg, ∃ a : Fin k, σ ∈ I_enc a) ∧
        (∀ σ : Fin numMsg, ∃ b : Fin l, σ ∈ J_dec b) := Iff.rfl

/-- Decidability of `IsValidMessageRouting`. -/
instance instDecidableIsValidMessageRouting {k l numMsg : ℕ}
    (I_enc : Fin k → Finset (Fin numMsg)) (J_dec : Fin l → Finset (Fin numMsg)) :
    Decidable (IsValidMessageRouting I_enc J_dec) := by
  unfold IsValidMessageRouting; infer_instance

/-- A `BipartiteStateNetwork` has valid message routing if each message is presented to at least
one encoder and intended for at least one decoder. -/
def BipartiteStateNetwork.IsValidMessageRouting {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) : Prop :=
  Papers.arxiv_2604_25504.IsValidMessageRouting net.encoderMsgs net.decoderMsgs

/-- Definitional unfolding of `BipartiteStateNetwork.IsValidMessageRouting`. -/
lemma BipartiteStateNetwork.isValidMessageRouting_def {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    net.IsValidMessageRouting =
      Papers.arxiv_2604_25504.IsValidMessageRouting net.encoderMsgs net.decoderMsgs := rfl

/-- Equivalence characterization of `BipartiteStateNetwork.IsValidMessageRouting`. -/
@[simp, grind =] lemma BipartiteStateNetwork.isValidMessageRouting_iff {k l numMsg : ℕ}
    {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} :
    net.IsValidMessageRouting ↔
      (∀ σ : Fin numMsg, ∃ a : Fin k, σ ∈ net.encoderMsgs a) ∧
        (∀ σ : Fin numMsg, ∃ b : Fin l, σ ∈ net.decoderMsgs b) := Iff.rfl

/-- Encoder message assignments in the three-transmitter, two-receiver, three-message multiterminal
network of Figure 1: Encoder 0 (`E1`) observes `{0, 1, 2}`, Encoder 1 (`E2`) observes `{0, 1, 2}`,
and Encoder 2 (`E3`) observes `{2}`. -/
def fig1EncoderMsgs : Fin 3 → Finset (Fin 3)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 1, 2}
  | ⟨2, _⟩ => {2}

/-- Decoder message assignments in the three-transmitter, two-receiver, three-message multiterminal
network of Figure 1: Decoder 0 (`D1`) decodes `{1, 2}` ($\hat{M}_{1,2}, \hat{M}_{1,3}$) and
Decoder 1 (`D2`) decodes `{0, 1}` ($\hat{M}_{2,1}, \hat{M}_{2,2}$). -/
def fig1DecoderMsgs : Fin 2 → Finset (Fin 3)
  | ⟨0, _⟩ => {1, 2}
  | ⟨1, _⟩ => {0, 1}

/-- The multiterminal message topology of Figure 1 satisfies valid message routing: every message
$\sigma \in \{0, 1, 2\}$ is presented to at least one encoder and intended for at least one
decoder. -/
theorem isValidMessageRouting_fig1 : IsValidMessageRouting fig1EncoderMsgs fig1DecoderMsgs := by
  decide

/-! ### Section 2: Conditionally memoryless network law -/

/-- Blocklength-`n` conditionally memoryless network output law
$\prod_{i=1}^n W(y_{1,i},\dots,y_{\ell,i} \mid x_{1,i},\dots,x_{k,i},s_i)$ given input sequences
`xSeq` and state sequence `sSeq`. -/
def memorylessChannelLaw {k l : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (W : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b))
    (n : ℕ) (xSeq : ∀ a : Fin k, Fin n → X a) (sSeq : Fin n → S) :
    PMF (∀ b : Fin l, Fin n → Y b) :=
  (PMF.pi (fun i : Fin n ↦ W (sSeq i) (fun a ↦ xSeq a i))).map (fun y b i ↦ y i b)

/-- Definitional unfolding of `memorylessChannelLaw`. -/
lemma memorylessChannelLaw_def {k l : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (W : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b))
    (n : ℕ) (xSeq : ∀ a : Fin k, Fin n → X a) (sSeq : Fin n → S) :
    memorylessChannelLaw W n xSeq sSeq =
      (PMF.pi (fun i : Fin n ↦ W (sSeq i) (fun a ↦ xSeq a i))).map (fun y b i ↦ y i b) := rfl

/-- Pointwise evaluation of `memorylessChannelLaw`: the conditional probability of observing output
sequences `ySeq` given input sequences `xSeq` and state sequence `sSeq` factors into the product of
single-letter transition probabilities $\prod_{i=1}^n W(y_{\cdot,i} \mid x_{\cdot,i}, s_i)$. -/
@[simp, grind =] theorem memorylessChannelLaw_apply {k l : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (W : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b))
    (n : ℕ) (xSeq : ∀ a : Fin k, Fin n → X a) (sSeq : Fin n → S)
    (ySeq : ∀ b : Fin l, Fin n → Y b) :
    memorylessChannelLaw W n xSeq sSeq ySeq =
      ∏ i : Fin n, W (sSeq i) (fun a ↦ xSeq a i) (fun b ↦ ySeq b i) := by
  classical
  rw [memorylessChannelLaw, PMF.map_apply, tsum_eq_single (fun i b ↦ ySeq b i)]
  · simp only [↓reduceIte, PMF.pi_apply]
  · intro y hy
    split_ifs with heq
    · exfalso; apply hy; ext i b; exact (congrFun (congrFun heq b) i).symm
    · rfl

/-- Under a constant state sequence `fun _ ↦ s`, `memorylessChannelLaw` coincides up to coordinate
transposition with the discrete memoryless channel extension `InformationTheory.dmcExtend n (W s)`.
-/
theorem memorylessChannelLaw_const_state {k l : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (W : S → InformationTheory.DiscreteChannel (∀ a : Fin k, X a) (∀ b : Fin l, Y b))
    (n : ℕ) (xSeq : ∀ a : Fin k, Fin n → X a) (s : S) :
    memorylessChannelLaw W n xSeq (fun _ ↦ s) =
      (InformationTheory.dmcExtend n (W s) (fun i a ↦ xSeq a i)).map (fun y b i ↦ y i b) := rfl

/-! ### Section 3: Messages and causal / noncausal coding schemes -/

/-- Number of messages $\lceil 2^{n R} \rceil$ for blocklength `n` and rate `R`. -/
def msgCard (n : ℕ) (R : ℝ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊

/-- Definitional unfolding of `msgCard`. -/
lemma msgCard_def (n : ℕ) (R : ℝ) : msgCard n R = ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ := rfl

/-- The message cardinality `msgCard n R` is strictly positive for all `n : ℕ` and `R : ℝ`. -/
theorem msgCard_pos (n : ℕ) (R : ℝ) : 0 < msgCard n R :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos two_pos _)

/-- `msgCard n R` is always nonzero. -/
instance instNeZeroMsgCard (n : ℕ) (R : ℝ) : NeZero (msgCard n R) :=
  ⟨(msgCard_pos n R).ne'⟩

/-- `Fin (msgCard n R)` is always nonempty. -/
instance instNonemptyMsgAlphabet (n : ℕ) (R : ℝ) : Nonempty (Fin (msgCard n R)) :=
  Fin.pos_iff_nonempty.mp (msgCard_pos n R)

/-- If `(m : ℝ) ≤ (1 + 2 * δ) * (n : ℝ)` with `0 < δ`, then the message cardinality at blocklength
`m` and scaled rate `R / (1 + 2 * δ)` is at most the message cardinality at blocklength `n` and
rate `R`. -/
theorem msgCard_div_le {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hmn : (m : ℝ) ≤ (1 + 2 * δ) * (n : ℝ)) (R : ℝ) :
    msgCard m (R / (1 + 2 * δ)) ≤ msgCard n R := by
  have h12 : (0 : ℝ) < 1 + 2 * δ := by linarith
  rcases le_or_gt 0 R with hR | hR
  · apply Nat.ceil_mono
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [mul_div_assoc', div_le_iff₀ h12]
    calc (m : ℝ) * R ≤ ((1 + 2 * δ) * (n : ℝ)) * R := mul_le_mul_of_nonneg_right hmn hR
      _ = (n : ℝ) * R * (1 + 2 * δ) := by ring
  · have hexp : (m : ℝ) * (R / (1 + 2 * δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
        (div_nonpos_of_nonpos_of_nonneg hR.le h12.le)
    have hrpow : (2 : ℝ) ^ ((m : ℝ) * (R / (1 + 2 * δ))) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq (Real.rpow_zero 2)
    exact ((Nat.ceil_mono hrpow).trans_eq Nat.ceil_one).trans (msgCard_pos n R)

/-- Per-message cardinality profile $\sigma \mapsto \lceil 2^{n R_\sigma}\rceil$ at blocklength `n`
for a rate vector `R : Fin numMsg → ℝ`. -/
def rateMsgCard {numMsg : ℕ} (n : ℕ) (R : Fin numMsg → ℝ) (σ : Fin numMsg) : ℕ :=
  msgCard n (R σ)

/-- Definitional unfolding of `rateMsgCard`. -/
@[simp, grind =] lemma rateMsgCard_apply {numMsg : ℕ} (n : ℕ) (R : Fin numMsg → ℝ)
    (σ : Fin numMsg) : rateMsgCard n R σ = msgCard n (R σ) := rfl

/-- Every coordinate of `rateMsgCard n R` is strictly positive. -/
theorem rateMsgCard_pos {numMsg : ℕ} (n : ℕ) (R : Fin numMsg → ℝ) (σ : Fin numMsg) :
    0 < rateMsgCard n R σ := msgCard_pos n (R σ)

/-- Every coordinate of `rateMsgCard n R` is nonzero. -/
instance instNeZeroRateMsgCard {numMsg : ℕ} (n : ℕ) (R : Fin numMsg → ℝ) (σ : Fin numMsg) :
    NeZero (rateMsgCard n R σ) :=
  ⟨(rateMsgCard_pos n R σ).ne'⟩

/-- Coordinatewise bound `rateMsgCard m (fun σ ↦ R σ / (1 + 2 * δ)) σ ≤ rateMsgCard n R σ` when
`(m : ℝ) ≤ (1 + 2 * δ) * (n : ℝ)` and `0 < δ`. -/
theorem rateMsgCard_div_le {numMsg m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hmn : (m : ℝ) ≤ (1 + 2 * δ) * (n : ℝ)) (R : Fin numMsg → ℝ) (σ : Fin numMsg) :
    rateMsgCard m (fun τ ↦ R τ / (1 + 2 * δ)) σ ≤ rateMsgCard n R σ :=
  msgCard_div_le hδ hmn (R σ)

/-- Downward monotonicity of `rateMsgCard`: if `R₁ σ ≤ R₂ σ`, then
`rateMsgCard n R₁ σ ≤ rateMsgCard n R₂ σ`. -/
theorem rateMsgCard_mono {numMsg : ℕ} (n : ℕ) {R₁ R₂ : Fin numMsg → ℝ}
    (hR : ∀ σ, R₁ σ ≤ R₂ σ) (σ : Fin numMsg) : rateMsgCard n R₁ σ ≤ rateMsgCard n R₂ σ :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (hR σ) (Nat.cast_nonneg n)))

/-- Full tuple of $\Sigma$ messages $(M_\sigma)_{\sigma \in [1:\Sigma]}$ taking values in
$\prod_{\sigma} \mathrm{Fin}(M_\sigma)$. -/
abbrev MsgTuple {numMsg : ℕ} (M : Fin numMsg → ℕ) : Type := ∀ σ : Fin numMsg, Fin (M σ)

/-- Message sub-tuple $(M_\sigma)_{\sigma \in \mathcal{I}_a}$ presented to Encoder `a`. -/
abbrev EncoderView {k numMsg : ℕ} (I_enc : Fin k → Finset (Fin numMsg))
    (M : Fin numMsg → ℕ) (a : Fin k) : Type := ∀ σ : I_enc a, Fin (M σ.1)

/-- Message sub-tuple $(\hat{M}_{b,\sigma})_{\sigma \in \mathcal{J}_b}$ intended for Decoder `b`. -/
abbrev DecoderView {l numMsg : ℕ} (J_dec : Fin l → Finset (Fin numMsg))
    (M : Fin numMsg → ℕ) (b : Fin l) : Type := ∀ σ : J_dec b, Fin (M σ.1)

/-- Projection of a full message tuple `m : MsgTuple M` onto the subset $\mathcal{I}_a$ observed by
Encoder `a`. -/
def projEncoderView {k numMsg : ℕ} (I_enc : Fin k → Finset (Fin numMsg))
    {M : Fin numMsg → ℕ} (a : Fin k) (m : MsgTuple M) : EncoderView I_enc M a := fun σ ↦ m σ.1

/-- Pointwise evaluation of `projEncoderView`. -/
@[simp, grind =] lemma projEncoderView_apply {k numMsg : ℕ}
    (I_enc : Fin k → Finset (Fin numMsg)) {M : Fin numMsg → ℕ}
    (a : Fin k) (m : MsgTuple M) (σ : I_enc a) : projEncoderView I_enc a m σ = m σ.1 := rfl

/-- Projection of a full message tuple `m : MsgTuple M` onto the subset $\mathcal{J}_b$ intended for
Decoder `b`. -/
def projDecoderView {l numMsg : ℕ} (J_dec : Fin l → Finset (Fin numMsg))
    {M : Fin numMsg → ℕ} (b : Fin l) (m : MsgTuple M) : DecoderView J_dec M b := fun σ ↦ m σ.1

/-- Pointwise evaluation of `projDecoderView`. -/
@[simp, grind =] lemma projDecoderView_apply {l numMsg : ℕ}
    (J_dec : Fin l → Finset (Fin numMsg)) {M : Fin numMsg → ℕ}
    (b : Fin l) (m : MsgTuple M) (σ : J_dec b) : projDecoderView J_dec b m σ = m σ.1 := rfl

/-- Causal state prefix $s^i = (s_1, \dots, s_i)$ of a length-`n` state sequence `sSeq` up to and
including time index `i : Fin n`. -/
def statePrefix {S : Type*} {n : ℕ} (sSeq : Fin n → S) (i : Fin n) : Fin (i.1 + 1) → S :=
  fun t ↦ sSeq ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩

/-- Definitional unfolding of `statePrefix`. -/
lemma statePrefix_def {S : Type*} {n : ℕ} (sSeq : Fin n → S) (i : Fin n) :
    statePrefix sSeq i = fun t : Fin (i.1 + 1) ↦ sSeq ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩ := rfl

/-- Pointwise evaluation of `statePrefix`. -/
@[simp, grind =] lemma statePrefix_apply {S : Type*} {n : ℕ}
    (sSeq : Fin n → S) (i : Fin n) (t : Fin (i.1 + 1)) :
    statePrefix sSeq i t = sSeq ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩ := rfl

/-- The last entry of `statePrefix sSeq i` is the current state `sSeq i`. -/
@[simp] lemma statePrefix_last {S : Type*} {n : ℕ} (sSeq : Fin n → S) (i : Fin n) :
    statePrefix sSeq i (Fin.last i.1) = sSeq i := by simp [statePrefix, Fin.last]

/-- State-cognizant decoding function for Decoder `b`:
$\phi_b : \mathcal{Y}_b^{\times n} \times \mathcal{S}^{\times n} \to
\bigotimes_{\sigma \in \mathcal{J}_b} \mathcal{M}_\sigma$. -/
abbrev DecoderFor {l numMsg : ℕ} (Y : Fin l → Type*) (S : Type*)
    (J_dec : Fin l → Finset (Fin numMsg)) (n : ℕ) (M : Fin numMsg → ℕ) (b : Fin l) : Type _ :=
  (Fin n → Y b) → (Fin n → S) → DecoderView J_dec M b

/-- Causal encoding strategy $\{f_{a,i}^{\mathrm{c}}\}_{i=1}^n$ for Encoder `a`: at time `i`,
$f_{a,i}^{\mathrm{c}} : (\bigotimes_{\sigma \in \mathcal{I}_a} \mathcal{M}_\sigma) \times
\mathcal{S}^{\times i} \to \mathcal{X}_a$. -/
abbrev CausalEncoderFor {k numMsg : ℕ} (X : Fin k → Type*) (S : Type*)
    (I_enc : Fin k → Finset (Fin numMsg)) (n : ℕ) (M : Fin numMsg → ℕ) (a : Fin k) : Type _ :=
  ∀ i : Fin n, EncoderView I_enc M a → (Fin (i.1 + 1) → S) → X a

/-- Noncausal encoding function for Encoder `a`:
$f_a^{\mathrm{nc}} : (\bigotimes_{\sigma \in \mathcal{I}_a} \mathcal{M}_\sigma) \times
\mathcal{S}^{\times n} \to \mathcal{X}_a^{\times n}$. -/
abbrev NoncausalEncoderFor {k numMsg : ℕ} (X : Fin k → Type*) (S : Type*)
    (I_enc : Fin k → Finset (Fin numMsg)) (n : ℕ) (M : Fin numMsg → ℕ) (a : Fin k) : Type _ :=
  EncoderView I_enc M a → (Fin n → S) → (Fin n → X a)

/-- Coordinatewise time-`i` noncausal encoding function $f_{a,i}^{\mathrm{nc}}$ producing the
time-`i` channel input symbol $x_{a,i}$. -/
def encAt {k numMsg : ℕ} {X : Fin k → Type*} {S : Type*}
    {I_enc : Fin k → Finset (Fin numMsg)} {n : ℕ} {M : Fin numMsg → ℕ} {a : Fin k}
    (f : NoncausalEncoderFor X S I_enc n M a) (i : Fin n)
    (m : EncoderView I_enc M a) (sSeq : Fin n → S) : X a := f m sSeq i

/-- Pointwise evaluation of `encAt`. -/
@[simp, grind =] lemma encAt_apply {k numMsg : ℕ} {X : Fin k → Type*} {S : Type*}
    {I_enc : Fin k → Finset (Fin numMsg)} {n : ℕ} {M : Fin numMsg → ℕ} {a : Fin k}
    (f : NoncausalEncoderFor X S I_enc n M a) (i : Fin n)
    (m : EncoderView I_enc M a) (sSeq : Fin n → S) : encAt f i m sSeq = f m sSeq i := rfl

/-- A blocklength-`n` causal coding scheme on `net` for message cardinalities `M`. -/
@[ext]
structure CausalCodeFor {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ) where
  /-- Causal encoders $\{f_{a,i}^{\mathrm{c}}\}$ for each transmitter $a \in [1:k]$. -/
  enc : ∀ a : Fin k, CausalEncoderFor X S net.encoderMsgs n M a
  /-- State-cognizant decoders $\phi_b$ for each receiver $b \in [1:\ell]$. -/
  dec : ∀ b : Fin l, DecoderFor Y S net.decoderMsgs n M b

/-- A blocklength-`n` noncausal coding scheme on `net` for message cardinalities `M`. -/
@[ext]
structure NoncausalCodeFor {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ) where
  /-- Noncausal encoders $f_a^{\mathrm{nc}}$ for each transmitter $a \in [1:k]$. -/
  enc : ∀ a : Fin k, NoncausalEncoderFor X S net.encoderMsgs n M a
  /-- State-cognizant decoders $\phi_b$ for each receiver $b \in [1:\ell]$. -/
  dec : ∀ b : Fin l, DecoderFor Y S net.decoderMsgs n M b

/-- A blocklength-`n` causal coding scheme on `net` of rate vector `R : Fin numMsg → ℝ`. -/
abbrev CausalCode {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (R : Fin numMsg → ℝ) : Type _ :=
  CausalCodeFor net n (rateMsgCard n R)

/-- A blocklength-`n` noncausal coding scheme on `net` of rate vector `R : Fin numMsg → ℝ`. -/
abbrev NoncausalCode {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (R : Fin numMsg → ℝ) : Type _ :=
  NoncausalCodeFor net n (rateMsgCard n R)

/-- Every causal coding scheme can be viewed as a noncausal coding scheme whose time-`i`
transmission depends only on the causal state prefix `statePrefix sSeq i`. -/
def CausalCodeFor.toNoncausalCodeFor {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : CausalCodeFor net n M) : NoncausalCodeFor net n M where
  enc a m sSeq i := C.enc a i m (statePrefix sSeq i)
  dec := C.dec

/-- Pointwise evaluation of `(C.toNoncausalCodeFor).enc`. -/
@[simp, grind =] lemma CausalCodeFor.toNoncausalCodeFor_enc {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : CausalCodeFor net n M) (a : Fin k)
    (m : EncoderView net.encoderMsgs M a) (sSeq : Fin n → S) (i : Fin n) :
    C.toNoncausalCodeFor.enc a m sSeq i = C.enc a i m (statePrefix sSeq i) := rfl

/-- Decoder component of `C.toNoncausalCodeFor`. -/
@[simp, grind =] lemma CausalCodeFor.toNoncausalCodeFor_dec {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : CausalCodeFor net n M) : C.toNoncausalCodeFor.dec = C.dec := rfl

end Papers.arxiv_2604_25504
