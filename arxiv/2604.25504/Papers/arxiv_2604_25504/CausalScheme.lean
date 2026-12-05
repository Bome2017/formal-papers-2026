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

public import Papers.arxiv_2604_25504.Capacity
public import Papers.arxiv_2604_25504.ChannelReduction
public import Papers.arxiv_2604_25504.StateProcess

/-!
# Reindexed Codes, Causal Matching, and $3p$ Total Error Bound

Formalizes the causal coding construction and error analysis in Section 3 (Equations (12)–(27))
of Lapidoth, Ni, and Wang (`arXiv:2604.25504v1`):

1. **Reindexed noncausal codes**: `reindexedNoncausalEnc`, `reindexedDecoder` grouped by
   state-occurrence index `StateOccurrenceIdx sTilde` via `stateTimeEquiv`.
2. **Causal matching and no-fail event**: `causalMatchIndex` ($\kappa$), `IsNoFailStateSeq`,
   `noFailEvent` ($\mathcal{A}$), inverse embedding `causalMatchInv` ($\kappa^{-1}$), and
   injectivity/left-inverse properties.
3. **Constructed causal coding scheme**: `constructedCausalEnc`, `constructedCausalDec`,
   `constructedCausalCodeFor`, and exact evaluation agreements with `reindexedNoncausalEnc` and
   `reindexedDecoder` on `noFailEvent`.
4. **Conditional error equivalence and $3p$ bound**:
   `condErrorProbGivenMsgState_constructedCausalCodeFor`,
   `causalCondErrorProb_constructedCausalCodeFor`, `causalCondErrorProbOnEvent`,
   `causalErrorProb_eq_condOnEvent_add_compl`, `causalCondErrorProbOnEvent_noFailEvent`,
   `causalErrorProb_constructedCausalCodeFor_le`,
   `causalErrorProb_constructedCausalCodeFor_lt_three_mul`, and
   `causalErrorProb_constructedCausalCodeFor_le_three_mul`.

## Main declarations

- `Papers.arxiv_2604_25504.reindexedNoncausalEnc`, `Papers.arxiv_2604_25504.reindexedDecoder`.
- `Papers.arxiv_2604_25504.causalMatchIndex`, `Papers.arxiv_2604_25504.IsNoFailStateSeq`,
  `Papers.arxiv_2604_25504.noFailEvent`, `Papers.arxiv_2604_25504.causalMatchInv`,
  `Papers.arxiv_2604_25504.constructedCausalEnc`,
  `Papers.arxiv_2604_25504.constructedCausalDec`,
  `Papers.arxiv_2604_25504.constructedCausalCodeFor`.
- `Papers.arxiv_2604_25504.condErrorProbGivenMsgState_constructedCausalCodeFor`,
  `Papers.arxiv_2604_25504.causalCondErrorProb_constructedCausalCodeFor`,
  `Papers.arxiv_2604_25504.causalCondErrorProbOnEvent`,
  `Papers.arxiv_2604_25504.causalErrorProb_eq_condOnEvent_add_compl`,
  `Papers.arxiv_2604_25504.causalCondErrorProbOnEvent_noFailEvent`,
  `Papers.arxiv_2604_25504.causalErrorProb_constructedCausalCodeFor_le`,
  `Papers.arxiv_2604_25504.causalErrorProb_constructedCausalCodeFor_lt_three_mul`,
  `Papers.arxiv_2604_25504.causalErrorProb_constructedCausalCodeFor_le_three_mul`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 3, Equations (12)–(22) (lines 490–618):
  reindexed and constructed causal coding schemes and causal matching $\kappa, \kappa^{-1}$.
- Section 3, Equations (23)–(27) (lines 619–637): conditional error identity on
  `noFailEvent`, total probability decomposition `causalErrorProb_eq_condOnEvent_add_compl`,
  and the $3p$ causal error bound.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2604_25504

/-! ### Reindexed codes, causal matching, and constructed causal scheme -/

/-- Reindexed noncausal encoding function
$\tilde{f}_{a,s,j}(m_a) = f_{a, \tilde{g}^{-1}(s,j)}^{\mathrm{nc}}(m_a, \tilde{s}^n)$ for
Encoder `a`, conditioned on the fixed reference state sequence `sTilde`. -/
def reindexedNoncausalEnc {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (a : Fin k) (p : StateOccurrenceIdx sTilde) (m_a : EncoderView net.encoderMsgs M a) : X a :=
  encAt (C.enc a) ((stateTimeEquiv sTilde).symm p) m_a sTilde

/-- Definitional unfolding of `reindexedNoncausalEnc`. -/
lemma reindexedNoncausalEnc_def {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (a : Fin k) (p : StateOccurrenceIdx sTilde) (m_a : EncoderView net.encoderMsgs M a) :
    reindexedNoncausalEnc C sTilde a p m_a =
      C.enc a m_a sTilde ((stateTimeEquiv sTilde).symm p) := rfl

/-- Evaluating `reindexedNoncausalEnc` at `stateTimeEquiv sTilde i` recovers `C.enc a m_a sTilde i`.
-/
@[simp, grind =] lemma reindexedNoncausalEnc_stateTimeEquiv
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (a : Fin k) (i : Fin n) (m_a : EncoderView net.encoderMsgs M a) :
    reindexedNoncausalEnc C sTilde a (stateTimeEquiv sTilde i) m_a = C.enc a m_a sTilde i := by
  simp [reindexedNoncausalEnc_def]

/-- Reindexed state-cognizant decoding function
$\tilde{\phi}_b(\{y_{b,s,j}\}) = \phi_b(i \mapsto y_{b, \tilde{g}(i)}, \tilde{s}^n)$ for
Decoder `b`, conditioned on the fixed reference state sequence `sTilde`. -/
def reindexedDecoder {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (b : Fin l) (yGrouped : StateOccurrenceIdx sTilde → Y b) : DecoderView net.decoderMsgs M b :=
  C.dec b (fun i ↦ yGrouped (stateTimeEquiv sTilde i)) sTilde

/-- Definitional unfolding of `reindexedDecoder`. -/
@[simp, grind =] lemma reindexedDecoder_apply {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    {net : BipartiteStateNetwork k l numMsg S X Y} {n : ℕ} {M : Fin numMsg → ℕ}
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (b : Fin l) (yGrouped : StateOccurrenceIdx sTilde → Y b) :
    reindexedDecoder C sTilde b yGrouped =
      C.dec b (fun i ↦ yGrouped (stateTimeEquiv sTilde i)) sTilde := rfl

/-- Causal state-occurrence matching index $\kappa(s^t) \in \mathrm{Option}(\mathrm{Fin}\,n)$: given
a causal state prefix `sPref : Fin (t + 1) → S` with current state $s_t = s^t(t)$ and 0-indexed
occurrence rank $r = N(s_t \mid s^t) - 1$, returns `some (\tilde{g}^{-1}(s_t, r))` if
$r < N(s_t \mid \tilde{s}^n)$, and `none` otherwise. -/
def causalMatchIndex {S : Type*} {n t : ℕ}
    (sTilde : Fin n → S) (sPref : Fin (t + 1) → S) : Option (Fin n) := by
  classical
  let s := sPref (Fin.last t); let r := Function.occCount sPref s - 1
  exact if h : r < Function.occCount sTilde s then
    some ((stateTimeEquiv sTilde).symm ⟨s, ⟨r, h⟩⟩)
  else none

/-- Definitional unfolding of `causalMatchIndex`. -/
lemma causalMatchIndex_def {S : Type*} {n t : ℕ}
    (sTilde : Fin n → S) (sPref : Fin (t + 1) → S) :
    causalMatchIndex sTilde sPref = by
      classical
      exact if h : Function.occCount sPref (sPref (Fin.last t)) - 1 <
          Function.occCount sTilde (sPref (Fin.last t)) then
        some ((stateTimeEquiv sTilde).symm ⟨sPref (Fin.last t),
          ⟨Function.occCount sPref (sPref (Fin.last t)) - 1, h⟩⟩)
      else none := rfl

private lemma causalMatchIndex_eq_of_eq {S : Type*} {n t : ℕ}
    (sTilde : Fin n → S) (sPref : Fin (t + 1) → S) {s : S} {r : ℕ}
    (hs : sPref (Fin.last t) = s) (hr : Function.occCount sPref s - 1 = r) :
    causalMatchIndex sTilde sPref =
      if h : r < Function.occCount sTilde s then
        some ((stateTimeEquiv sTilde).symm ⟨s, ⟨r, h⟩⟩)
      else none := by
  unfold causalMatchIndex; dsimp only; subst hs; subst hr; rfl

/-- Evaluation of `causalMatchIndex` on `statePrefix sSeq j` at time `j : Fin nBar`. -/
theorem causalMatchIndex_statePrefix {S : Type*} {n nBar : ℕ}
    (sTilde : Fin n → S) (sSeq : Fin nBar → S) (j : Fin nBar) :
    causalMatchIndex sTilde (statePrefix sSeq j) =
      if h : prefixRank sSeq j < Function.occCount sTilde (sSeq j) then
        some ((stateTimeEquiv sTilde).symm ⟨sSeq j, ⟨prefixRank sSeq j, h⟩⟩)
      else none :=
  causalMatchIndex_eq_of_eq sTilde (statePrefix sSeq j) (statePrefix_last sSeq j) (by
    rw [occCount_statePrefix, prefixStateCount_self_eq_prefixRank_add_one, Nat.add_sub_cancel])

/-- No-fail condition $N(s \mid s^{\bar{n}}) \ge N(s \mid \tilde{s}^n)$ for all $s \in \mathcal{S}$,
guaranteeing that every occurrence of every state in $\tilde{s}^n$ is matched by time $\bar{n}$. -/
def IsNoFailStateSeq {S : Type*} {n nBar : ℕ} (sTilde : Fin n → S) (sSeq : Fin nBar → S) : Prop :=
  ∀ s : S, Function.occCount sTilde s ≤ Function.occCount sSeq s

/-- Definitional unfolding of `IsNoFailStateSeq`. -/
lemma isNoFailStateSeq_def {S : Type*} {n nBar : ℕ} (sTilde : Fin n → S) (sSeq : Fin nBar → S) :
    IsNoFailStateSeq sTilde sSeq =
      (∀ s : S, Function.occCount sTilde s ≤ Function.occCount sSeq s) := rfl

/-- Equivalence characterization of `IsNoFailStateSeq`. -/
@[simp, grind =] lemma isNoFailStateSeq_iff {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S} :
    IsNoFailStateSeq sTilde sSeq ↔
      ∀ s : S, Function.occCount sTilde s ≤ Function.occCount sSeq s := Iff.rfl

/-- The no-fail state event $\mathcal{A} = \{s^{\bar{n}} \in \mathcal{S}^{\times \bar{n}} :
\forall s \in \mathcal{S},\; N(s \mid s^{\bar{n}}) \ge N(s \mid \tilde{s}^n)\}$. -/
def noFailEvent {S : Type*} {n : ℕ} (sTilde : Fin n → S) (nBar : ℕ) : Set (Fin nBar → S) :=
  {sSeq : Fin nBar → S | IsNoFailStateSeq sTilde sSeq}

/-- Definitional unfolding of `noFailEvent`. -/
lemma noFailEvent_def {S : Type*} {n : ℕ} (sTilde : Fin n → S) (nBar : ℕ) :
    noFailEvent sTilde nBar = {sSeq : Fin nBar → S | IsNoFailStateSeq sTilde sSeq} := rfl

/-- Membership characterization for `noFailEvent`. -/
@[simp, grind =] lemma mem_noFailEvent {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S} :
    sSeq ∈ noFailEvent sTilde nBar ↔ IsNoFailStateSeq sTilde sSeq := Iff.rfl

/-- Reverse causal matching map $\kappa^{-1} : \mathrm{Fin}\,n \to \mathrm{Fin}\,\bar{n}$ when
`sSeq` satisfies `IsNoFailStateSeq sTilde sSeq`. -/
def causalMatchInv {S : Type*} {n nBar : ℕ} {sTilde : Fin n → S} {sSeq : Fin nBar → S}
    (hA : IsNoFailStateSeq sTilde sSeq) (i : Fin n) : Fin nBar :=
  (stateTimeEquiv sSeq).symm ⟨sTilde i, Fin.castLE (hA (sTilde i)) (stateTimeEquiv sTilde i).2⟩

/-- Evaluation of `stateTimeEquiv sSeq` on `causalMatchInv hA i`. -/
@[simp, grind =] lemma stateTimeEquiv_causalMatchInv {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S}
    (hA : IsNoFailStateSeq sTilde sSeq) (i : Fin n) :
    stateTimeEquiv sSeq (causalMatchInv hA i) =
      ⟨sTilde i, Fin.castLE (hA (sTilde i)) (stateTimeEquiv sTilde i).2⟩ :=
  (stateTimeEquiv sSeq).apply_symm_apply _

/-- At time `causalMatchInv hA i`, `sSeq` takes the reference state value `sTilde i`. -/
theorem state_causalMatchInv {S : Type*} {n nBar : ℕ} {sTilde : Fin n → S} {sSeq : Fin nBar → S}
    (hA : IsNoFailStateSeq sTilde sSeq) (i : Fin n) :
    sSeq (causalMatchInv hA i) = sTilde i := state_stateTimeEquiv_symm sSeq _

/-- At time `causalMatchInv hA i`, `prefixRank sSeq` equals `prefixRank sTilde i`. -/
@[simp, grind =] theorem prefixRank_causalMatchInv {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S}
    (hA : IsNoFailStateSeq sTilde sSeq) (i : Fin n) :
    prefixRank sSeq (causalMatchInv hA i) = prefixRank sTilde i :=
  prefixRank_stateTimeEquiv_symm sSeq _

/-- The reverse causal matching map `causalMatchInv hA : Fin n → Fin nBar` is injective. -/
theorem causalMatchInv_injective {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq) :
    Function.Injective (causalMatchInv hA) := fun i₁ i₂ heq ↦ by
  have hs : sTilde i₁ = sTilde i₂ := by
    rw [← state_causalMatchInv hA i₁, ← state_causalMatchInv hA i₂, heq]
  have hr : prefixRank sTilde i₁ = prefixRank sTilde i₂ := by
    rw [← prefixRank_causalMatchInv hA i₁, ← prefixRank_causalMatchInv hA i₂, heq]
  exact eq_of_state_eq_of_prefixRank_eq hs hr

/-- Left-inverse property $\kappa(\kappa^{-1}(i)) = i$ on `statePrefix sSeq (causalMatchInv hA i)`.
-/
@[simp, grind =] theorem causalMatchIndex_causalMatchInv {S : Type*} {n nBar : ℕ}
    {sTilde : Fin n → S} {sSeq : Fin nBar → S}
    (hA : IsNoFailStateSeq sTilde sSeq) (i : Fin n) :
    causalMatchIndex sTilde (statePrefix sSeq (causalMatchInv hA i)) = some i := by
  rw [causalMatchIndex_statePrefix]
  have hs := state_causalMatchInv hA i; have hr := prefixRank_causalMatchInv hA i
  have hlt : prefixRank sSeq (causalMatchInv hA i) <
      Function.occCount sTilde (sSeq (causalMatchInv hA i)) := by
    rw [hs, hr]; exact prefixRank_lt_occCount sTilde i
  rw [dite_eq_left_of_eq_true (eq_true hlt)]; congr 1
  rw [stateTimeEquiv_symm_eq_iff]; exact ⟨hs.symm, hr.symm⟩

/-- Blocklength-$\bar{n}$ causal encoder $f_{a,t}^{\mathrm{c}}$ constructed from `C` and `sTilde`:
at time $t \in \mathrm{Fin}\,\bar{n}$, if `causalMatchIndex sTilde sPref = some i`, transmits
$f_{a,i}^{\mathrm{nc}}(m_a, \tilde{s}^n)$; otherwise transmits `defaultX a`. -/
def constructedCausalEnc {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) (a : Fin k) :
    CausalEncoderFor X S net.encoderMsgs nBar M a := fun _t m_a sPref ↦
  match causalMatchIndex sTilde sPref with
  | some i => C.enc a m_a sTilde i
  | none => defaultX a

/-- Blocklength-$\bar{n}$ state-cognizant decoder $\phi_b^{\mathrm{c}}$ constructed from `C` and
`sTilde`: on `IsNoFailStateSeq sTilde sSeq`, feeds the reordered output sequence
`i ↦ ySeq (causalMatchInv hA i)` into `C.dec b` with `sTilde`. -/
def constructedCausalDec {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) (b : Fin l) :
    DecoderFor Y S net.decoderMsgs nBar M b := fun ySeq sSeq ↦ by
  classical
  exact if hA : IsNoFailStateSeq sTilde sSeq then
    C.dec b (fun i ↦ ySeq (causalMatchInv hA i)) sTilde
  else match n with
    | 0 => C.dec b Fin.elim0 sTilde
    | n' + 1 =>
      let y₀ : ∀ b' : Fin l, Y b' :=
        (PMF.support_nonempty (net.channelLaw (sTilde 0) defaultX)).some
      C.dec b (fun _ ↦ y₀ b) sTilde

/-- When $N(s_t \mid s^t) \le N(s_t \mid \tilde{s}^n)$, `constructedCausalEnc` evaluates to the
reindexed noncausal encoder $\tilde{f}_{a, s_t, N(s_t \mid s^t)}(m_a)$. -/
theorem constructedCausalEnc_eq_reindexedNoncausalEnc
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) (a : Fin k) (t : Fin nBar)
    (m_a : EncoderView net.encoderMsgs M a) (sPref : Fin (t.1 + 1) → S)
    (h : Function.occCount sPref (sPref (Fin.last t.1)) - 1 <
      Function.occCount sTilde (sPref (Fin.last t.1))) :
    constructedCausalEnc net n nBar M C sTilde defaultX a t m_a sPref =
      reindexedNoncausalEnc C sTilde a
        ⟨sPref (Fin.last t.1),
          ⟨Function.occCount sPref (sPref (Fin.last t.1)) - 1, h⟩⟩ m_a := by
  dsimp [constructedCausalEnc, causalMatchIndex, reindexedNoncausalEnc_def]
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- Blocklength-$\bar{n}$ causal coding scheme constructed from a blocklength-`n` noncausal code
`C` and fixed reference state sequence `sTilde`. -/
def constructedCausalCodeFor {k l numMsg : ℕ} {S : Type*}
    {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S) (defaultX : ∀ a : Fin k, X a) :
    CausalCodeFor net nBar M where
  enc := constructedCausalEnc net n nBar M C sTilde defaultX
  dec := constructedCausalDec net n nBar M C sTilde defaultX

/-- On `hA : IsNoFailStateSeq sTilde sSeq`, the channel input produced by `constructedCausalCodeFor`
at time `causalMatchInv hA i` equals `C.enc a m_a sTilde i`. -/
@[simp, grind =] theorem constructedCausalCodeFor_enc_causalMatchInv
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S) (defaultX : ∀ a : Fin k, X a)
    {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq)
    (a : Fin k) (m_a : EncoderView net.encoderMsgs M a) (i : Fin n) :
    (constructedCausalCodeFor net n nBar M C sTilde defaultX).enc a
      (causalMatchInv hA i) m_a (statePrefix sSeq (causalMatchInv hA i)) =
      C.enc a m_a sTilde i := by
  dsimp [constructedCausalCodeFor, constructedCausalEnc]
  rw [causalMatchIndex_causalMatchInv hA i]

/-- On `hA : IsNoFailStateSeq sTilde sSeq`, Decoder `b` of `constructedCausalCodeFor` feeds the
reordered output sequence `i ↦ ySeq (causalMatchInv hA i)` and `sTilde` into `C.dec b`. -/
theorem constructedCausalCodeFor_dec_of_isNoFailStateSeq
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S) (defaultX : ∀ a : Fin k, X a)
    {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq)
    (b : Fin l) (ySeq : Fin nBar → Y b) :
    (constructedCausalCodeFor net n nBar M C sTilde defaultX).dec b ySeq sSeq =
      C.dec b (fun i ↦ ySeq (causalMatchInv hA i)) sTilde := by
  dsimp [constructedCausalCodeFor, constructedCausalDec]
  rw [dite_eq_left_of_eq_true (eq_true hA)]

/-- Equivalence between `constructedCausalCodeFor.dec` on `IsNoFailStateSeq sTilde sSeq` and the
state-grouped reindexed decoder `reindexedDecoder`. -/
theorem constructedCausalCodeFor_dec_eq_reindexedDecoder
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*}
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S) (defaultX : ∀ a : Fin k, X a)
    {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq)
    (b : Fin l) (ySeq : Fin nBar → Y b) :
    (constructedCausalCodeFor net n nBar M C sTilde defaultX).dec b ySeq sSeq =
      reindexedDecoder C sTilde b
        (fun p ↦ ySeq ((stateTimeEquiv sSeq).symm ⟨p.1, Fin.castLE (hA p.1) p.2⟩)) :=
  constructedCausalCodeFor_dec_of_isNoFailStateSeq net n nBar M C sTilde defaultX hA b ySeq

/-! ### Conditional error equivalence on $\mathcal{A}$ and $3p$ total error bound -/

private lemma sum_ite_toReal_pmf_map {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (f : α → β) (p : β → Prop) [DecidablePred p] :
    (∑ b : β, if p b then ((P.map f) b).toReal else 0) =
      ∑ a : α, if p (f a) then (P a).toReal else 0 := by
  classical
  have hmap : ∀ b : β, ((P.map f) b).toReal = ∑ a : α, if b = f a then (P a).toReal else 0 :=
    fun b ↦ by
      have hne : ∀ a ∈ (Finset.univ : Finset α), (if b = f a then P a else 0) ≠ ⊤ := fun a _ ↦ by
        split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top]
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum hne]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap]
  have hpush : ∀ b : β,
      (if p b then ∑ a : α, (if b = f a then (P a).toReal else 0) else 0) =
        ∑ a : α, if b = f a then (if p b then (P a).toReal else 0) else 0 := fun b ↦ by
    split_ifs <;> [rfl; simp]
  simp_rw [hpush]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp

/-- For every state sequence `sSeq : Fin nBar → S` satisfying `hA : IsNoFailStateSeq sTilde sSeq`
and every message tuple `m : MsgTuple M`, the conditional error probability of
`constructedCausalCodeFor` given `(m, sSeq)` equals that of `C` given `(m, sTilde)`. -/
theorem condErrorProbGivenMsgState_constructedCausalCodeFor
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    (C : NoncausalCodeFor net n M) (sTilde : Fin n → S) (defaultX : ∀ a : Fin k, X a)
    (m : MsgTuple M) {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq) :
    condErrorProbGivenMsgState net nBar M
      (constructedCausalCodeFor net n nBar M C sTilde defaultX).toNoncausalCodeFor m sSeq =
      condErrorProbGivenMsgState net n M C m sTilde := by
  let C_c := constructedCausalCodeFor net n nBar M C sTilde defaultX
  let e : Fin n → Fin nBar := causalMatchInv hA
  let xSeq : ∀ a : Fin k, Fin n → X a :=
    fun a ↦ C.enc a (projEncoderView net.encoderMsgs a m) sTilde
  let xBarSeq : ∀ a : Fin k, Fin nBar → X a :=
    fun a ↦ C_c.toNoncausalCodeFor.enc a (projEncoderView net.encoderMsgs a m) sSeq
  have hx : ∀ (a : Fin k) (i : Fin n), xBarSeq a (e i) = xSeq a i := fun a i ↦
    constructedCausalCodeFor_enc_causalMatchInv net n nBar M C sTilde defaultX hA
      a (projEncoderView net.encoderMsgs a m) i
  have hlaw : (memorylessChannelLaw net.channelLaw nBar xBarSeq sSeq).map
      (fun (yBar : ∀ b : Fin l, Fin nBar → Y b) b i ↦ yBar b (e i)) =
      memorylessChannelLaw net.channelLaw n xSeq sTilde :=
    map_subsequence_memorylessChannelLaw net.channelLaw (causalMatchInv_injective hA)
      xSeq sTilde xBarSeq sSeq hx (state_causalMatchInv hA)
  rw [condErrorProbGivenMsgState_def, condErrorProbGivenMsgState_def]
  change (∑ yBar : ∀ b : Fin l, Fin nBar → Y b,
      if isErrorOutcome m (fun b ↦ C_c.toNoncausalCodeFor.dec b (yBar b) sSeq) then
        (memorylessChannelLaw net.channelLaw nBar xBarSeq sSeq yBar).toReal else 0) =
    ∑ ySeq : ∀ b : Fin l, Fin n → Y b,
      if isErrorOutcome m (fun b ↦ C.dec b (ySeq b) sTilde) then
        (memorylessChannelLaw net.channelLaw n xSeq sTilde ySeq).toReal else 0
  rw [← hlaw, sum_ite_toReal_pmf_map (memorylessChannelLaw net.channelLaw nBar xBarSeq sSeq)
    (fun (yBar : ∀ b : Fin l, Fin nBar → Y b) b i ↦ yBar b (e i))
    (fun ySeq ↦ isErrorOutcome m (fun b ↦ C.dec b (ySeq b) sTilde))]
  refine Finset.sum_congr rfl fun yBar _ ↦ ?_
  have hdec : (fun b ↦ C_c.toNoncausalCodeFor.dec b (yBar b) sSeq) =
      (fun b ↦ C.dec b (fun i ↦ yBar b (e i)) sTilde) :=
    funext fun b ↦ constructedCausalCodeFor_dec_of_isNoFailStateSeq net n nBar M C sTilde defaultX
      hA b (yBar b)
  simp only [hdec]

/-- Conditional error probability equivalence averaged over uniform messages on `IsNoFailStateSeq`:
$\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid S^{\bar{n}} = s^{\bar{n}}\} =
\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\}$. -/
theorem causalCondErrorProb_constructedCausalCodeFor
    {k l numMsg : ℕ} {S : Type*} {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) {sSeq : Fin nBar → S} (hA : IsNoFailStateSeq sTilde sSeq) :
    causalCondErrorProb net nBar M
      (constructedCausalCodeFor net n nBar M C sTilde defaultX) sSeq =
      noncausalCondErrorProb net n M C sTilde := by
  rw [causalCondErrorProb_def, noncausalCondErrorProb_def, noncausalCondErrorProb_def]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦
    condErrorProbGivenMsgState_constructedCausalCodeFor net n nBar M C sTilde defaultX m hA

/-- Conditional probability of error $\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid \mathcal{A}\}$ of
a causal coding scheme `C` conditioned on a state event `A : Set (Fin n → S)`. -/
def causalCondErrorProbOnEvent {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (A : Set (Fin n → S)) : ℝ := by
  classical
  exact (∑ sSeq : Fin n → S,
      if sSeq ∈ A then causalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal else 0) /
    ((net.stateLaw n).toOuterMeasure A).toReal

/-- Definitional unfolding of `causalCondErrorProbOnEvent`. -/
lemma causalCondErrorProbOnEvent_def {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (A : Set (Fin n → S)) :
    causalCondErrorProbOnEvent net n M C A = (by
      classical
      exact (∑ sSeq : Fin n → S, if sSeq ∈ A then
          causalCondErrorProb net n M C sSeq * (net.stateLaw n sSeq).toReal else 0) /
        ((net.stateLaw n).toOuterMeasure A).toReal) := rfl

/-- Total probability law decomposing $\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\}$ across a state event
`A` and its complement `Aᶜ`:
$\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\} =
\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid A\}\Pr\{A\} +
\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid A^{\mathrm{c}}\}\Pr\{A^{\mathrm{c}}\}$. -/
theorem causalErrorProb_eq_condOnEvent_add_compl
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : CausalCodeFor net n M) (A : Set (Fin n → S))
    (hA : ((net.stateLaw n).toOuterMeasure A).toReal ≠ 0)
    (hAc : ((net.stateLaw n).toOuterMeasure Aᶜ).toReal ≠ 0) :
    causalErrorProb net n M C =
      causalCondErrorProbOnEvent net n M C A * ((net.stateLaw n).toOuterMeasure A).toReal +
        causalCondErrorProbOnEvent net n M C Aᶜ *
          ((net.stateLaw n).toOuterMeasure Aᶜ).toReal := by
  classical
  rw [causalErrorProb_def, causalCondErrorProbOnEvent_def, causalCondErrorProbOnEvent_def,
    div_mul_cancel₀ _ hA, div_mul_cancel₀ _ hAc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
  by_cases hs : sSeq ∈ A <;> simp [hs]

/-- Conditional error identity on the no-fail event $\mathcal{A}$: whenever
$\Pr\{\mathcal{A}\} > 0$,
$\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E} \mid \mathcal{A}\} =
\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\}$. -/
theorem causalCondErrorProbOnEvent_noFailEvent
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a)
    (hA : 0 < ((net.stateLaw nBar).toOuterMeasure (noFailEvent sTilde nBar)).toReal) :
    causalCondErrorProbOnEvent net nBar M
      (constructedCausalCodeFor net n nBar M C sTilde defaultX) (noFailEvent sTilde nBar) =
      noncausalCondErrorProb net n M C sTilde := by
  classical
  rw [causalCondErrorProbOnEvent_def]
  have hsum : (∑ sSeq : Fin nBar → S, if sSeq ∈ noFailEvent sTilde nBar then
      causalCondErrorProb net nBar M
        (constructedCausalCodeFor net n nBar M C sTilde defaultX) sSeq *
        (net.stateLaw nBar sSeq).toReal else 0) =
      noncausalCondErrorProb net n M C sTilde *
        ((net.stateLaw nBar).toOuterMeasure (noFailEvent sTilde nBar)).toReal := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
    by_cases hsSeq : sSeq ∈ noFailEvent sTilde nBar
    · simp [hsSeq, causalCondErrorProb_constructedCausalCodeFor net n nBar M C sTilde defaultX
        (mem_noFailEvent.mp hsSeq)]
    · simp [hsSeq]
  rw [hsum, mul_div_cancel_right₀ _ hA.ne']

/-- Upper bound on the average error probability of `constructedCausalCodeFor`:
$\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\} \le
\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\} +
\Pr\{\mathcal{A}^{\mathrm{c}}\}$. -/
theorem causalErrorProb_constructedCausalCodeFor_le
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) :
    causalErrorProb net nBar M (constructedCausalCodeFor net n nBar M C sTilde defaultX) ≤
      noncausalCondErrorProb net n M C sTilde +
        ((net.stateLaw nBar).toOuterMeasure (noFailEvent sTilde nBar)ᶜ).toReal := by
  classical
  let C_c := constructedCausalCodeFor net n nBar M C sTilde defaultX
  let A := noFailEvent sTilde nBar
  have hsplit : causalErrorProb net nBar M C_c =
      (∑ sSeq : Fin nBar → S, if sSeq ∈ A then
        causalCondErrorProb net nBar M C_c sSeq * (net.stateLaw nBar sSeq).toReal else 0) +
      (∑ sSeq : Fin nBar → S, if sSeq ∈ Aᶜ then
        causalCondErrorProb net nBar M C_c sSeq * (net.stateLaw nBar sSeq).toReal else 0) := by
    rw [causalErrorProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
    by_cases hs : sSeq ∈ A <;> simp [hs]
  have hA_le :
      (∑ sSeq : Fin nBar → S, if sSeq ∈ A then
        causalCondErrorProb net nBar M C_c sSeq * (net.stateLaw nBar sSeq).toReal else 0) ≤
        noncausalCondErrorProb net n M C sTilde := by
    have hsum :
        (∑ sSeq : Fin nBar → S, if sSeq ∈ A then
          causalCondErrorProb net nBar M C_c sSeq * (net.stateLaw nBar sSeq).toReal else 0) =
          noncausalCondErrorProb net n M C sTilde *
            ((net.stateLaw nBar).toOuterMeasure A).toReal := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
      by_cases hsSeq : sSeq ∈ A
      · dsimp only [C_c]
        simp [hsSeq, causalCondErrorProb_constructedCausalCodeFor net n nBar M C sTilde defaultX
          (mem_noFailEvent.mp hsSeq)]
      · simp [hsSeq]
    rw [hsum]
    exact mul_le_of_le_one_right (noncausalCondErrorProb_nonneg net n M C sTilde)
      (PMF.toReal_toOuterMeasure_le_one _ _)
  have hAc_le :
      (∑ sSeq : Fin nBar → S, if sSeq ∈ Aᶜ then
        causalCondErrorProb net nBar M C_c sSeq * (net.stateLaw nBar sSeq).toReal else 0) ≤
        ((net.stateLaw nBar).toOuterMeasure Aᶜ).toReal := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype]
    refine Finset.sum_le_sum fun sSeq _ ↦ ?_
    by_cases hsSeq : sSeq ∈ Aᶜ
    · simp only [hsSeq, ↓reduceIte, Set.indicator_of_mem]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (causalCondErrorProb_le_one net nBar M C_c sSeq)
    · simp [hsSeq]
  linarith

/-- If $\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\} < 2p$ and
$\Pr\{\mathcal{A}^{\mathrm{c}}\} \le p$, then `constructedCausalCodeFor` has average error
probability $\mathrm{Pr}_{\mathrm{c}}\{\mathcal{E}\} < 3p$. -/
theorem causalErrorProb_constructedCausalCodeFor_lt_three_mul
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) {p : ℝ}
    (hCond : noncausalCondErrorProb net n M C sTilde < 2 * p)
    (hFail : ((net.stateLaw nBar).toOuterMeasure (noFailEvent sTilde nBar)ᶜ).toReal ≤ p) :
    causalErrorProb net nBar M (constructedCausalCodeFor net n nBar M C sTilde defaultX) <
      3 * p := by
  have hle := causalErrorProb_constructedCausalCodeFor_le net n nBar M C sTilde defaultX; linarith

/-- Non-strict $3p$ bound on the average error probability of `constructedCausalCodeFor`. -/
theorem causalErrorProb_constructedCausalCodeFor_le_three_mul
    {k l numMsg : ℕ} {S : Type*} [Fintype S]
    {X : Fin k → Type*} {Y : Fin l → Type*} [∀ b, Fintype (Y b)]
    (net : BipartiteStateNetwork k l numMsg S X Y) (n nBar : ℕ) (M : Fin numMsg → ℕ)
    [∀ σ, NeZero (M σ)] (C : NoncausalCodeFor net n M) (sTilde : Fin n → S)
    (defaultX : ∀ a : Fin k, X a) {p : ℝ}
    (hCond : noncausalCondErrorProb net n M C sTilde ≤ 2 * p)
    (hFail : ((net.stateLaw nBar).toOuterMeasure (noFailEvent sTilde nBar)ᶜ).toReal ≤ p) :
    causalErrorProb net nBar M (constructedCausalCodeFor net n nBar M C sTilde defaultX) ≤
      3 * p := by
  have hle := causalErrorProb_constructedCausalCodeFor_le net n nBar M C sTilde defaultX; linarith

end Papers.arxiv_2604_25504
