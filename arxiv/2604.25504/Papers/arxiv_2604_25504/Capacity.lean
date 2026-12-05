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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2604_25504.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Error Probabilities, Achievable Rates, and Capacity Regions

Formalizes decoding error events, average conditional and total error probabilities, nonnegative
achievable rate vectors, and the causal and noncausal capacity regions $\mathcal{C}_{\mathrm{c}}$
and $\mathcal{C}_{\mathrm{nc}}$ from Section 2 and Equation (10) of Lapidoth, Ni, and Wang
(`arXiv:2604.25504v1`).

## Main declarations

- `Papers.arxiv_2604_25504.isErrorOutcome`,
  `Papers.arxiv_2604_25504.uniformMsgPMF`,
  `Papers.arxiv_2604_25504.condErrorProbGivenMsgState`,
  `Papers.arxiv_2604_25504.noncausalCondErrorProb`,
  `Papers.arxiv_2604_25504.causalCondErrorProb`,
  `Papers.arxiv_2604_25504.noncausalErrorProb`,
  `Papers.arxiv_2604_25504.causalErrorProb`.
- `Papers.arxiv_2604_25504.IsAchievableCausalRate`,
  `Papers.arxiv_2604_25504.IsAchievableNoncausalRate`,
  `Papers.arxiv_2604_25504.achievableCausalRates`,
  `Papers.arxiv_2604_25504.achievableNoncausalRates`,
  `Papers.arxiv_2604_25504.causalCapacityRegion`,
  `Papers.arxiv_2604_25504.noncausalCapacityRegion`,
  `Papers.arxiv_2604_25504.noncausalCapacityRegion_subset_nonneg`,
  `Papers.arxiv_2604_25504.causalCapacityRegion_subset_nonneg`,
  `Papers.arxiv_2604_25504.causalCapacityRegion_subset_noncausalCapacityRegion`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 2, Equation (7), lines 368–386, Section 3, lines 399–402, and Equation (10)
  (lines 438–440): `isErrorOutcome`, `condErrorProbGivenMsgState`,
  `noncausalCondErrorProb`, `causalCondErrorProb`, `noncausalErrorProb`, `causalErrorProb`,
  `IsAchievableCausalRate`, `IsAchievableNoncausalRate`, `achievableCausalRates`,
  `achievableNoncausalRates`, `causalCapacityRegion`, `noncausalCapacityRegion`,
  `causalCapacityRegion_subset_noncausalCapacityRegion`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_25504

/-! ### Decoding error probabilities -/

/-- Decoding error predicate $\mathcal{E} = \{\exists b \in [1:\ell], \sigma \in \mathcal{J}_b :
\hat{M}_{b,\sigma} \neq M_\sigma\}$. -/
def isErrorOutcome {l numMsg : ℕ} {J_dec : Fin l → Finset (Fin numMsg)} {M : Fin numMsg → ℕ}
    (m : MsgTuple M) (mHat : ∀ b : Fin l, DecoderView J_dec M b) : Prop :=
  ∃ (b : Fin l) (σ : J_dec b), mHat b σ ≠ m σ.1

/-- Definitional unfolding of `isErrorOutcome`. -/
lemma isErrorOutcome_def {l numMsg : ℕ} {J_dec : Fin l → Finset (Fin numMsg)} {M : Fin numMsg → ℕ}
    (m : MsgTuple M) (mHat : ∀ b : Fin l, DecoderView J_dec M b) :
    isErrorOutcome m mHat = (∃ (b : Fin l) (σ : J_dec b), mHat b σ ≠ m σ.1) := rfl

/-- Equivalence characterization of `isErrorOutcome`. -/
@[simp, grind =] lemma isErrorOutcome_iff {l numMsg : ℕ}
    {J_dec : Fin l → Finset (Fin numMsg)} {M : Fin numMsg → ℕ}
    {m : MsgTuple M} {mHat : ∀ b : Fin l, DecoderView J_dec M b} :
    isErrorOutcome m mHat ↔ ∃ (b : Fin l) (σ : J_dec b), mHat b σ ≠ m σ.1 := Iff.rfl

/-- Decidability of `isErrorOutcome`. -/
instance instDecidableIsErrorOutcome {l numMsg : ℕ}
    {J_dec : Fin l → Finset (Fin numMsg)} {M : Fin numMsg → ℕ}
    (m : MsgTuple M) (mHat : ∀ b : Fin l, DecoderView J_dec M b) :
    Decidable (isErrorOutcome m mHat) := by
  unfold isErrorOutcome; infer_instance

/-- Conditional error probability $\Pr\{\mathcal{E} \mid M = m, S^n = s^n\}$ of a noncausal coding
scheme `C` given message tuple `m` and state sequence `sSeq`. -/
def condErrorProbGivenMsgState {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (m : MsgTuple M) (sSeq : Fin n → S) : ℝ :=
  ∑ ySeq : ∀ b : Fin l, Fin n → Y b,
    if isErrorOutcome m (fun b ↦ C.dec b (ySeq b) sSeq) then
      (memorylessChannelLaw net.channelLaw n
        (fun a ↦ C.enc a (projEncoderView net.encoderMsgs a m) sSeq) sSeq ySeq).toReal
    else 0

/-- Definitional unfolding of `condErrorProbGivenMsgState`. -/
lemma condErrorProbGivenMsgState_def {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (m : MsgTuple M) (sSeq : Fin n → S) :
    condErrorProbGivenMsgState net n M C m sSeq =
      ∑ ySeq : ∀ b : Fin l, Fin n → Y b,
        if isErrorOutcome m (fun b ↦ C.dec b (ySeq b) sSeq) then
          (memorylessChannelLaw net.channelLaw n
            (fun a ↦ C.enc a (projEncoderView net.encoderMsgs a m) sSeq) sSeq ySeq).toReal
        else 0 := rfl

/-- `condErrorProbGivenMsgState` is nonnegative. -/
lemma condErrorProbGivenMsgState_nonneg {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (m : MsgTuple M) (sSeq : Fin n → S) :
    0 ≤ condErrorProbGivenMsgState net n M C m sSeq :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `condErrorProbGivenMsgState` is at most `1`. -/
lemma condErrorProbGivenMsgState_le_one {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (m : MsgTuple M) (sSeq : Fin n → S) :
    condErrorProbGivenMsgState net n M C m sSeq ≤ 1 := by
  calc condErrorProbGivenMsgState net n M C m sSeq
    _ ≤ ∑ ySeq : ∀ b : Fin l, Fin n → Y b,
          (memorylessChannelLaw net.channelLaw n
            (fun a ↦ C.enc a (projEncoderView net.encoderMsgs a m) sSeq) sSeq ySeq).toReal :=
        Finset.sum_le_sum fun ySeq _ ↦ by split_ifs <;> [exact le_rfl; positivity]
    _ = 1 := PMF.sum_toReal_eq_one _

/-- Mutually independent uniform message distribution
$\prod_{\sigma \in [1:\Sigma]} \mathrm{Unif}(\mathcal{M}_\sigma)$ over `MsgTuple M`
for nonzero message cardinalities `[∀ σ, NeZero (M σ)]`. -/
def uniformMsgPMF {numMsg : ℕ} (M : Fin numMsg → ℕ) [∀ σ, NeZero (M σ)] : PMF (MsgTuple M) :=
  PMF.pi fun σ : Fin numMsg ↦
    let _ : Nonempty (Fin (M σ)) := ⟨⟨0, NeZero.pos (M σ)⟩⟩
    PMF.uniformFintype (Fin (M σ))

/-- Pointwise evaluation of `uniformMsgPMF`. -/
@[simp, grind =] lemma uniformMsgPMF_apply {numMsg : ℕ} (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (m : MsgTuple M) :
    uniformMsgPMF M m = ∏ σ : Fin numMsg, (M σ : ℝ≥0∞)⁻¹ := by
  simp [uniformMsgPMF, PMF.pi_apply, PMF.uniformFintype_apply]

/-- Real-valued probability `(uniformMsgPMF M m).toReal = 1 / Fintype.card (MsgTuple M)`. -/
lemma uniformMsgPMF_toReal {numMsg : ℕ} (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (m : MsgTuple M) :
    (uniformMsgPMF M m).toReal = 1 / (Fintype.card (MsgTuple M) : ℝ) := by
  rw [uniformMsgPMF_apply, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.prod_inv_distrib,
    one_div, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]

/-- Conditional probability of error $\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = s^n\}$ of a
noncausal coding scheme `C` given state sequence `sSeq`, averaged over uniformly distributed and
mutually independent messages `uniformMsgPMF M` for `[∀ σ, NeZero (M σ)]`. -/
def noncausalCondErrorProb {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sSeq : Fin n → S) : ℝ :=
  ∑ m : MsgTuple M, (uniformMsgPMF M m).toReal * condErrorProbGivenMsgState net n M C m sSeq

/-- Definitional unfolding of `noncausalCondErrorProb` as an average over `MsgTuple M`. -/
lemma noncausalCondErrorProb_def {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sSeq : Fin n → S) :
    noncausalCondErrorProb net n M C sSeq =
      (1 / (Fintype.card (MsgTuple M) : ℝ)) *
        ∑ m : MsgTuple M, condErrorProbGivenMsgState net n M C m sSeq := by
  simp only [noncausalCondErrorProb, uniformMsgPMF_toReal, Finset.mul_sum]

/-- `noncausalCondErrorProb` is nonnegative. -/
lemma noncausalCondErrorProb_nonneg {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sSeq : Fin n → S) :
    0 ≤ noncausalCondErrorProb net n M C sSeq :=
  Finset.sum_nonneg fun m _ ↦
    mul_nonneg ENNReal.toReal_nonneg (condErrorProbGivenMsgState_nonneg net n M C m sSeq)

/-- `noncausalCondErrorProb` is at most `1`. -/
lemma noncausalCondErrorProb_le_one {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sSeq : Fin n → S) :
    noncausalCondErrorProb net n M C sSeq ≤ 1 := by
  have _ : Nonempty (MsgTuple M) := ⟨fun σ ↦ ⟨0, NeZero.pos (M σ)⟩⟩
  have hpos : (0 : ℝ) < (Fintype.card (MsgTuple M) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [noncausalCondErrorProb_def, one_div_mul_eq_div, div_le_one hpos]
  calc ∑ m : MsgTuple M, condErrorProbGivenMsgState net n M C m sSeq
    _ ≤ ∑ _m : MsgTuple M, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ condErrorProbGivenMsgState_le_one net n M C m sSeq
    _ = (Fintype.card (MsgTuple M) : ℝ) := by simp

/-- Conditional probability of error $\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid S^n = s^n\}$ of a
causal coding scheme `C` given state sequence `sSeq`. -/
def causalCondErrorProb {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (sSeq : Fin n → S) : ℝ :=
  noncausalCondErrorProb net n M C.toNoncausalCodeFor sSeq

/-- Definitional unfolding of `causalCondErrorProb`. -/
lemma causalCondErrorProb_def {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (sSeq : Fin n → S) :
    causalCondErrorProb net n M C sSeq =
      noncausalCondErrorProb net n M C.toNoncausalCodeFor sSeq := rfl

/-- The noncausal conditional error probability of `C.toNoncausalCodeFor` equals the causal
conditional error probability of `C`. -/
@[simp, grind =] lemma noncausalCondErrorProb_toNoncausalCodeFor {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (sSeq : Fin n → S) :
    noncausalCondErrorProb net n M C.toNoncausalCodeFor sSeq =
      causalCondErrorProb net n M C sSeq := rfl

/-- `causalCondErrorProb` is nonnegative. -/
lemma causalCondErrorProb_nonneg {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (sSeq : Fin n → S) :
    0 ≤ causalCondErrorProb net n M C sSeq :=
  noncausalCondErrorProb_nonneg net n M C.toNoncausalCodeFor sSeq

/-- `causalCondErrorProb` is at most `1`. -/
lemma causalCondErrorProb_le_one {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (sSeq : Fin n → S) :
    causalCondErrorProb net n M C sSeq ≤ 1 :=
  noncausalCondErrorProb_le_one net n M C.toNoncausalCodeFor sSeq

/-- Total average probability of error
$\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E}\} = \sum_{s^n}
\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = s^n\} \Pr\{S^n = s^n\}$ of a noncausal coding
scheme `C`. -/
def noncausalErrorProb {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) : ℝ :=
  ∑ sSeq : Fin n → S, noncausalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal

/-- Definitional unfolding of `noncausalErrorProb` (total probability decomposition over state
sequences $s^n \in \mathcal{S}^{\times n}$). -/
lemma noncausalErrorProb_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) :
    noncausalErrorProb net n M C =
      ∑ sSeq : Fin n → S,
        noncausalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal := rfl

/-- `noncausalErrorProb` is nonnegative. -/
lemma noncausalErrorProb_nonneg {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) : 0 ≤ noncausalErrorProb net n M C :=
  Finset.sum_nonneg fun sSeq _ ↦
    mul_nonneg (noncausalCondErrorProb_nonneg net n M C sSeq) ENNReal.toReal_nonneg

/-- `noncausalErrorProb` is at most `1`. -/
lemma noncausalErrorProb_le_one {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) : noncausalErrorProb net n M C ≤ 1 := by
  calc noncausalErrorProb net n M C
    _ ≤ ∑ sSeq : Fin n → S, 1 * (net.stateLaw n sSeq).toReal :=
        Finset.sum_le_sum fun sSeq _ ↦
          mul_le_mul_of_nonneg_right
            (noncausalCondErrorProb_le_one net n M C sSeq) ENNReal.toReal_nonneg
    _ = 1 := by simp

/-- Total average probability of error
$\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\} = \sum_{s^n}
\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid S^n = s^n\} \Pr\{S^n = s^n\}$ of a causal coding scheme
`C`. -/
def causalErrorProb {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) : ℝ :=
  ∑ sSeq : Fin n → S, causalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal

/-- Definitional unfolding of `causalErrorProb`. -/
lemma causalErrorProb_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) :
    causalErrorProb net n M C =
      ∑ sSeq : Fin n → S,
        causalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal := rfl

/-- The noncausal average error probability of `C.toNoncausalCodeFor` equals the causal average
error probability of `C`. -/
@[simp, grind =] lemma noncausalErrorProb_toNoncausalCodeFor {k l numMsg : ℕ}
    {S : Type*} [Fintype S] {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) :
    noncausalErrorProb net n M C.toNoncausalCodeFor = causalErrorProb net n M C := rfl

/-- `causalErrorProb` is nonnegative. -/
lemma causalErrorProb_nonneg {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) : 0 ≤ causalErrorProb net n M C :=
  noncausalErrorProb_nonneg net n M C.toNoncausalCodeFor

/-- `causalErrorProb` is at most `1`. -/
lemma causalErrorProb_le_one {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) : causalErrorProb net n M C ≤ 1 :=
  noncausalErrorProb_le_one net n M C.toNoncausalCodeFor

/-! ### Achievable rate vectors and capacity regions -/

/-- A nonnegative rate vector `R : Fin numMsg → ℝ` (`∀ σ, 0 ≤ R σ`) is achievable with causal
state information if there exists a sequence of blocklength-`n` causal codes
`C n : CausalCode net n R` whose average error probability $\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\}$
tends to `0` as $n \to \infty$. -/
def IsAchievableCausalRate {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (R : Fin numMsg → ℝ) : Prop :=
  (∀ σ : Fin numMsg, 0 ≤ R σ) ∧
    ∃ C : ∀ n : ℕ, CausalCode net n R,
      Filter.Tendsto (fun n ↦ causalErrorProb net n (rateMsgCard n R) (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableCausalRate`. -/
lemma isAchievableCausalRate_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (R : Fin numMsg → ℝ) :
    IsAchievableCausalRate net R =
      ((∀ σ : Fin numMsg, 0 ≤ R σ) ∧
        ∃ C : ∀ n : ℕ, CausalCode net n R,
          Filter.Tendsto (fun n ↦ causalErrorProb net n (rateMsgCard n R) (C n))
            Filter.atTop (nhds 0)) := rfl

/-- Equivalence characterization of `IsAchievableCausalRate`. -/
@[simp, grind =] lemma isAchievableCausalRate_iff {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ} :
    IsAchievableCausalRate net R ↔
      (∀ σ : Fin numMsg, 0 ≤ R σ) ∧
        ∃ C : ∀ n : ℕ, CausalCode net n R,
          Filter.Tendsto (fun n ↦ causalErrorProb net n (rateMsgCard n R) (C n))
            Filter.atTop (nhds 0) := Iff.rfl

/-- A nonnegative rate vector `R : Fin numMsg → ℝ` (`∀ σ, 0 ≤ R σ`) is achievable with noncausal
state information if there exists a sequence of blocklength-`n` noncausal codes
`C n : NoncausalCode net n R` whose average error probability
$\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E}\}$ tends to `0` as $n \to \infty$. -/
def IsAchievableNoncausalRate {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (R : Fin numMsg → ℝ) : Prop :=
  (∀ σ : Fin numMsg, 0 ≤ R σ) ∧
    ∃ C : ∀ n : ℕ, NoncausalCode net n R,
      Filter.Tendsto (fun n ↦ noncausalErrorProb net n (rateMsgCard n R) (C n))
        Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableNoncausalRate`. -/
lemma isAchievableNoncausalRate_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (R : Fin numMsg → ℝ) :
    IsAchievableNoncausalRate net R =
      ((∀ σ : Fin numMsg, 0 ≤ R σ) ∧
        ∃ C : ∀ n : ℕ, NoncausalCode net n R,
          Filter.Tendsto (fun n ↦ noncausalErrorProb net n (rateMsgCard n R) (C n))
            Filter.atTop (nhds 0)) := rfl

/-- Equivalence characterization of `IsAchievableNoncausalRate`. -/
@[simp, grind =] lemma isAchievableNoncausalRate_iff {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ} :
    IsAchievableNoncausalRate net R ↔
      (∀ σ : Fin numMsg, 0 ≤ R σ) ∧
        ∃ C : ∀ n : ℕ, NoncausalCode net n R,
          Filter.Tendsto (fun n ↦ noncausalErrorProb net n (rateMsgCard n R) (C n))
            Filter.atTop (nhds 0) := Iff.rfl

/-- Every causally achievable rate vector is noncausally achievable, since every causal encoding
strategy can be employed with noncausal state information. -/
theorem IsAchievableCausalRate.isAchievableNoncausalRate {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ}
    (h : IsAchievableCausalRate net R) : IsAchievableNoncausalRate net R := by
  rcases h with ⟨hR0, C, hC⟩
  exact ⟨hR0, fun n ↦ (C n).toNoncausalCodeFor, hC⟩

/-- Set of achievable rate vectors in the causal setting. -/
def achievableCausalRates {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : Set (Fin numMsg → ℝ) :=
  {R | IsAchievableCausalRate net R}

/-- Definitional unfolding of `achievableCausalRates`. -/
lemma achievableCausalRates_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    achievableCausalRates net = {R | IsAchievableCausalRate net R} := rfl

/-- Membership characterization for `achievableCausalRates`. -/
@[simp, grind =] lemma mem_achievableCausalRates {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ} :
    R ∈ achievableCausalRates net ↔ IsAchievableCausalRate net R := Iff.rfl

/-- Set of achievable rate vectors in the noncausal setting. -/
def achievableNoncausalRates {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : Set (Fin numMsg → ℝ) :=
  {R | IsAchievableNoncausalRate net R}

/-- Definitional unfolding of `achievableNoncausalRates`. -/
lemma achievableNoncausalRates_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    achievableNoncausalRates net = {R | IsAchievableNoncausalRate net R} := rfl

/-- Membership characterization for `achievableNoncausalRates`. -/
@[simp, grind =] lemma mem_achievableNoncausalRates {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    {net : BipartiteStateNetwork k l numMsg S X Y} {R : Fin numMsg → ℝ} :
    R ∈ achievableNoncausalRates net ↔ IsAchievableNoncausalRate net R := Iff.rfl

/-- Inclusion of achievable rate sets:
`achievableCausalRates net ⊆ achievableNoncausalRates net`. -/
theorem achievableCausalRates_subset_achievableNoncausalRates {k l numMsg : ℕ}
    {S : Type*} [Fintype S] {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    achievableCausalRates net ⊆ achievableNoncausalRates net :=
  fun _ hR ↦ hR.isAchievableNoncausalRate

/-- Causal capacity region $\mathcal{C}_{\mathrm{c}}$, defined as the topological closure of the set
of causally achievable rate vectors. -/
def causalCapacityRegion {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : Set (Fin numMsg → ℝ) :=
  closure (achievableCausalRates net)

/-- Definitional unfolding of `causalCapacityRegion`. -/
lemma causalCapacityRegion_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    causalCapacityRegion net = closure (achievableCausalRates net) := rfl

/-- Noncausal capacity region $\mathcal{C}_{\mathrm{nc}}$, defined as the topological closure of the
set of noncausally achievable rate vectors. -/
def noncausalCapacityRegion {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) : Set (Fin numMsg → ℝ) :=
  closure (achievableNoncausalRates net)

/-- Definitional unfolding of `noncausalCapacityRegion`. -/
lemma noncausalCapacityRegion_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    noncausalCapacityRegion net = closure (achievableNoncausalRates net) := rfl

/-- Every rate vector in `noncausalCapacityRegion net` is coordinatewise nonnegative. -/
theorem noncausalCapacityRegion_subset_nonneg {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    noncausalCapacityRegion net ⊆ {R : Fin numMsg → ℝ | ∀ σ : Fin numMsg, 0 ≤ R σ} := by
  refine closure_minimal (fun _ hR ↦ hR.1) ?_
  have hcl : {R : Fin numMsg → ℝ | ∀ σ : Fin numMsg, 0 ≤ R σ} =
      ⋂ σ : Fin numMsg, {R : Fin numMsg → ℝ | 0 ≤ R σ} := by
    ext R; simp
  rw [hcl]
  exact isClosed_iInter fun σ ↦ isClosed_le continuous_const (continuous_apply σ)

/-- Every rate vector in `causalCapacityRegion net` is coordinatewise nonnegative. -/
theorem causalCapacityRegion_subset_nonneg {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    causalCapacityRegion net ⊆ {R : Fin numMsg → ℝ | ∀ σ : Fin numMsg, 0 ≤ R σ} := by
  refine closure_minimal (fun _ hR ↦ hR.1) ?_
  have hcl : {R : Fin numMsg → ℝ | ∀ σ : Fin numMsg, 0 ≤ R σ} =
      ⋂ σ : Fin numMsg, {R : Fin numMsg → ℝ | 0 ≤ R σ} := by
    ext R; simp
  rw [hcl]
  exact isClosed_iInter fun σ ↦ isClosed_le continuous_const (continuous_apply σ)

/-- The causal capacity region is contained in the noncausal capacity region:
$\mathcal{C}_{\mathrm{c}} \subseteq \mathcal{C}_{\mathrm{nc}}$. -/
theorem causalCapacityRegion_subset_noncausalCapacityRegion {k l numMsg : ℕ}
    {S : Type*} [Fintype S] {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) :
    causalCapacityRegion net ⊆ noncausalCapacityRegion net :=
  closure_mono (achievableCausalRates_subset_achievableNoncausalRates net)

end Papers.arxiv_2604_25504
