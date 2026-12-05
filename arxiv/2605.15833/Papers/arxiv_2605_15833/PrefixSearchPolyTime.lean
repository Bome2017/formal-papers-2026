module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.KnownSpanPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Spanning-Tree Search and Walk Lifting Without a Known Spanning Tree

This module formalizes input encodings, validity predicates (`KDefAlgStepValid`, `KDefAlgValid`,
`AlwaysConnKDefValid` and their fixed-`k` variants), polynomial-time prefix length search
(`kDefChooseQ`), and `prefixFinGraph` walk assembly/lifting (`kDefAssemble_liftPrefix`) for
Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear
time"* (`arXiv:2605.15833v1`), proved under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 1.1 (`\label{th:k-def-exploration-alg}`, lines 160–175) and Section 3.2
  (`\label{subsec:efficient-finding-tree}`, lines 633–642).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x / fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_div_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x ≤ fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_le_unary
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

/-! ### 1. Input Encoding and Validity Predicates (Theorem 1.2 & Corollary 1.3) -/

/-- Input type `(I, v)` for unknown-spanning-tree temporal exploration. -/
abbrev KDefAlgInput : Type := FinTemporalGraph × ℕ

/-- Finite input alphabet for `encodeKDefAlgInput`. -/
abbrev KDefAlgInputAlphabet : Type := ((Unit ⊕ Unit) ⊕ Bool) ⊕ Unit

/-- Canonical finite-alphabet encoding of `KDefAlgInput`. -/
noncomputable def encodeKDefAlgInput : KDefAlgInput → List KDefAlgInputAlphabet :=
  encodeProdList encodeFinTemporalGraph unaryUnit

theorem encodeKDefAlgInput_def (p : KDefAlgInput) :
    encodeKDefAlgInput p = encodeProdList encodeFinTemporalGraph unaryUnit p := by rfl

/-- `encodeKDefAlgInput` is injective. -/
theorem encodeKDefAlgInput_injective : Function.Injective encodeKDefAlgInput :=
  encodeProdList_injective encodeFinTemporalGraph_injective unaryUnit_injective

/-- Polynomial-time first projection out of `encodeKDefAlgInput`. -/
theorem computableInPolyTime_kDefAlgInput_fst :
    ComputableInPolyTime encodeKDefAlgInput encodeFinTemporalGraph Prod.fst :=
  pfst

/-- Polynomial-time second projection out of `encodeKDefAlgInput`. -/
theorem computableInPolyTime_kDefAlgInput_snd :
    ComputableInPolyTime encodeKDefAlgInput unaryUnit Prod.snd :=
  psnd

/-- Integer-threshold validity predicate for Theorem 1.2 (unknown `Δ, k > 0`). -/
def KDefAlgStepValid (p : KDefAlgInput) : Prop :=
  1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    ∃ Δ k : ℕ, 0 < k ∧ p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
      2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) ≤ p.1.2.lifetime

theorem kDefAlgStepValid_iff (p : KDefAlgInput) :
    KDefAlgStepValid p ↔
      1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        ∃ Δ k : ℕ, 0 < k ∧ p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
          2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) ≤ p.1.2.lifetime := by rfl

/-- Fixed-`k` integer-threshold validity predicate (`k > 0`, unknown `Δ`). -/
def KDefAlgStepValidFor (k : ℕ) (p : KDefAlgInput) : Prop :=
  0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    ∃ Δ : ℕ, p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
      2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) ≤ p.1.2.lifetime

theorem kDefAlgStepValidFor_iff (k : ℕ) (p : KDefAlgInput) :
    KDefAlgStepValidFor k p ↔
      0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        ∃ Δ : ℕ, p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
          2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) ≤ p.1.2.lifetime := by rfl

/-- Real-threshold validity predicate for Theorem 1.2 (`2 * tauBound n (2 * k) Δ ≤ L`). -/
def KDefAlgValid (p : KDefAlgInput) : Prop :=
  1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    ∃ Δ k : ℕ, 0 < k ∧ p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
      2 * tauBound p.1.1 (2 * k) Δ ≤ (p.1.2.lifetime : ℝ)

theorem kDefAlgValid_iff (p : KDefAlgInput) :
    KDefAlgValid p ↔
      1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        ∃ Δ k : ℕ, 0 < k ∧ p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
          2 * tauBound p.1.1 (2 * k) Δ ≤ (p.1.2.lifetime : ℝ) := by rfl

/-- Fixed-`k` real-threshold validity predicate (`2 * tauBound n (2 * k) Δ ≤ L`). -/
def KDefAlgValidFor (k : ℕ) (p : KDefAlgInput) : Prop :=
  0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    ∃ Δ : ℕ, p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
      2 * tauBound p.1.1 (2 * k) Δ ≤ (p.1.2.lifetime : ℝ)

theorem kDefAlgValidFor_iff (k : ℕ) (p : KDefAlgInput) :
    KDefAlgValidFor k p ↔
      0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        ∃ Δ : ℕ, p.1.2.IsDeltaTemporallyConnected Δ ∧ p.1.2.IsKEdgeDeficient k ∧
          2 * tauBound p.1.1 (2 * k) Δ ≤ (p.1.2.lifetime : ℝ) := by rfl

/-- Validity predicate for Corollary 1.3 (`alwaysConnectedStepThreshold n k ≤ L`, unknown `k`). -/
def AlwaysConnKDefValid (p : KDefAlgInput) : Prop :=
  1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    ∃ k : ℕ, 0 < k ∧ p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient k ∧
      alwaysConnectedStepThreshold p.1.1 k ≤ p.1.2.lifetime

theorem alwaysConnKDefValid_iff (p : KDefAlgInput) :
    AlwaysConnKDefValid p ↔
      1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        ∃ k : ℕ, 0 < k ∧ p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient k ∧
          alwaysConnectedStepThreshold p.1.1 k ≤ p.1.2.lifetime := by rfl

/-- Fixed-`k` validity predicate for Corollary 1.3 (`alwaysConnectedStepThreshold n k ≤ L`). -/
def AlwaysConnKDefValidFor (k : ℕ) (p : KDefAlgInput) : Prop :=
  0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
    p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient k ∧
      alwaysConnectedStepThreshold p.1.1 k ≤ p.1.2.lifetime

theorem alwaysConnKDefValidFor_iff (k : ℕ) (p : KDefAlgInput) :
    AlwaysConnKDefValidFor k p ↔
      0 < k ∧ 1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧
        p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient k ∧
          alwaysConnectedStepThreshold p.1.1 k ≤ p.1.2.lifetime := by rfl

/-- Integer exploration bound `2 * numEpochs (2k) * (Δ + (n - 1) / (2k))` is at most
`2 * tauBound n (2k) Δ`. -/
theorem two_mul_epoch_steps_le_tauBound_real (n k Δ : ℕ) (hk : 0 < k) :
    ((2 * (numEpochs (2 * k) * (Δ + (n - 1) / (2 * k))) : ℕ) : ℝ) ≤
      2 * tauBound n (2 * k) Δ := by
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hdiv_le : (((n - 1) / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) / ((2 * k : ℕ) : ℝ) := by
    rw [le_div_iff₀ h2k_pos]
    exact_mod_cast (Nat.div_mul_le_self (n - 1) (2 * k)).trans (Nat.sub_le n 1)
  rw [tauBound_def]; push_cast at hdiv_le ⊢
  calc 2 * ((numEpochs (2 * k) : ℝ) * ((Δ : ℝ) + (((n - 1) / (2 * k) : ℕ) : ℝ)))
      = (2 * (numEpochs (2 * k) : ℝ)) * ((Δ : ℝ) + (((n - 1) / (2 * k) : ℕ) : ℝ)) := by ring
    _ ≤ (2 * (numEpochs (2 * k) : ℝ)) * ((Δ : ℝ) + (n : ℝ) / (2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((numEpochs (2 * k) : ℝ) * ((Δ : ℝ) + (n : ℝ) / (2 * (k : ℝ)))) := by ring

/-- `KDefAlgStepValidFor k p` implies `KDefAlgStepValid p`. -/
theorem KDefAlgStepValidFor.stepValid {k : ℕ} {p : KDefAlgInput}
    (hp : KDefAlgStepValidFor k p) : KDefAlgStepValid p :=
  ⟨hp.2.1, hp.2.2.1, let ⟨Δ, hΔ⟩ := hp.2.2.2; ⟨Δ, k, hp.1, hΔ⟩⟩

/-- `KDefAlgValid p` implies `KDefAlgStepValid p`. -/
theorem KDefAlgValid.stepValid {p : KDefAlgInput} (hp : KDefAlgValid p) : KDefAlgStepValid p := by
  rcases hp with ⟨hn, hv, Δ, k, hk, hconn, hdef, htau⟩
  refine ⟨hn, hv, Δ, k, hk, hconn, hdef, ?_⟩
  exact_mod_cast (two_mul_epoch_steps_le_tauBound_real p.1.1 k Δ hk).trans htau

/-- `KDefAlgValidFor k p` implies `KDefAlgStepValidFor k p`. -/
theorem KDefAlgValidFor.stepValidFor {k : ℕ} {p : KDefAlgInput}
    (hp : KDefAlgValidFor k p) : KDefAlgStepValidFor k p := by
  rcases hp with ⟨hk, hn, hv, Δ, hconn, hdef, htau⟩
  refine ⟨hk, hn, hv, Δ, hconn, hdef, ?_⟩
  exact_mod_cast (two_mul_epoch_steps_le_tauBound_real p.1.1 k Δ hk).trans htau

/-- `KDefAlgValidFor k p` implies `KDefAlgValid p`. -/
theorem KDefAlgValidFor.kDefAlgValid {k : ℕ} {p : KDefAlgInput}
    (hp : KDefAlgValidFor k p) : KDefAlgValid p :=
  ⟨hp.2.1, hp.2.2.1, let ⟨Δ, hΔ⟩ := hp.2.2.2; ⟨Δ, k, hp.1, hΔ⟩⟩

/-- `AlwaysConnKDefValidFor k p` implies `KDefAlgStepValidFor k p` with `Δ = p.1.1 - 1`. -/
theorem AlwaysConnKDefValidFor.stepValidFor {k : ℕ} {p : KDefAlgInput}
    (hp : AlwaysConnKDefValidFor k p) : KDefAlgStepValidFor k p := by
  rcases hp with ⟨hk, hn, hv, hconn, hdef, hL⟩
  refine ⟨hk, hn, hv, p.1.1 - 1, ?_, hdef, ?_⟩
  · simpa [Fintype.card_fin] using hconn.isDeltaTemporallyConnected
  · simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hL

/-- `AlwaysConnKDefValidFor k p` implies `AlwaysConnKDefValid p`. -/
theorem AlwaysConnKDefValidFor.alwaysConnKDefValid {k : ℕ} {p : KDefAlgInput}
    (hp : AlwaysConnKDefValidFor k p) : AlwaysConnKDefValid p :=
  ⟨hp.2.1, hp.2.2.1, k, hp.1, hp.2.2.2⟩

/-- `AlwaysConnKDefValid p` implies `KDefAlgStepValid p`. -/
theorem AlwaysConnKDefValid.stepValid {p : KDefAlgInput} (hp : AlwaysConnKDefValid p) :
    KDefAlgStepValid p := by
  rcases hp with ⟨hn, hv, k, hk, hconn, hdef, hL⟩
  exact (AlwaysConnKDefValidFor.stepValidFor ⟨hk, hn, hv, hconn, hdef, hL⟩).stepValid

/-! ### 2. Prefix Good-Tree Search, Runtime Checks, and Walk Lifting -/

/-- Runtime Boolean predicate verifying whether prefix length `2 * q` admits a valid
`computeGoodTreeBits I q` tree and parameter `k' < kBound` satisfying `isGoodParamK`. -/
noncomputable def isGoodPrefixQ (I : FinTemporalGraph) (kBound q : ℕ) : Bool :=
  let treeBits := computeGoodTreeBits I q
  let I_q := prefixFinGraph I (2 * q)
  let Δ' := minDelta I_q
  let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
  decide (1 ≤ q) && decide (2 * q ≤ I.2.lifetime) &&
    isTreeBool I.1 treeBits && decide (0 < Δ') && decide (Δ' ≤ I_q.2.lifetime) &&
    decide (k' < kBound) && isGoodParamK I_q treeBits Δ' k'

theorem isGoodPrefixQ_def (I : FinTemporalGraph) (kBound q : ℕ) :
    isGoodPrefixQ I kBound q =
      (let treeBits := computeGoodTreeBits I q
       let I_q := prefixFinGraph I (2 * q)
       let Δ' := minDelta I_q
       let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
       decide (1 ≤ q) && decide (2 * q ≤ I.2.lifetime) &&
         isTreeBool I.1 treeBits && decide (0 < Δ') && decide (Δ' ≤ I_q.2.lifetime) &&
         decide (k' < kBound) && isGoodParamK I_q treeBits Δ' k') := by rfl

/-- Parameterized polynomial-time combinator for `isGoodPrefixQ`. -/
theorem computableInPolyTime_isGoodPrefixQ_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fkB fq : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hkB : ComputableInPolyTime ea unaryUnit fkB)
    (hq : ComputableInPolyTime ea unaryUnit fq) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isGoodPrefixQ (fI x) (fkB x) (fq x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have htree : ComputableInPolyTime ea PBool (fun x ↦ computeGoodTreeBits (fI x) (fq x)) :=
    ((hI.prodMk hq).comp computableInPolyTime_computeGoodTreeBits).of_eq fun _ ↦ rfl
  have h2q := pmul (pconst ea unaryUnit 2) hq
  have hIq := computableInPolyTime_prefixFinGraph_of hI h2q
  have hLq := (hIq.comp computableInPolyTime_lifetime).of_eq fun x ↦
    lifetime_def (prefixFinGraph (fI x) (2 * fq x))
  have hΔ : ComputableInPolyTime ea unaryUnit
      (fun x ↦ minDelta (prefixFinGraph (fI x) (2 * fq x))) :=
    (hIq.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' : ComputableInPolyTime ea unaryUnit (fun x ↦
      firstTrueLt (fkB x) (isGoodParamK (prefixFinGraph (fI x) (2 * fq x))
        (computeGoodTreeBits (fI x) (fq x))
        (minDelta (prefixFinGraph (fI x) (2 * fq x))))) :=
    pfirst (fun x r ↦ isGoodParamK (prefixFinGraph (fI x) (2 * fq x))
        (computeGoodTreeBits (fI x) (fq x))
        (minDelta (prefixFinGraph (fI x) (2 * fq x))) r) hkB
      (computableInPolyTime_isGoodParamK_of (pfst.comp hIq) (pfst.comp htree) (pfst.comp hΔ) psnd)
  have hc1 := (ple (pconst ea unaryUnit 1) hq).and (ple h2q hL)
  have hc2 := (hc1.and (computableInPolyTime_isTreeBool_of hn htree)).and
    (plt (pconst ea unaryUnit 0) hΔ)
  have hc3 := ((hc2.and (ple hΔ hLq)).and (plt hk' hkB)).and
    (computableInPolyTime_isGoodParamK_of hIq htree hΔ hk')
  exact hc3.of_eq fun _ ↦ rfl

/-- Minimum prefix parameter `q < I.2.lifetime / 2 + 1` passing `isGoodPrefixQ I kBound`. -/
noncomputable def kDefChooseQ (I : FinTemporalGraph) (kBound : ℕ) : ℕ :=
  firstTrueLt (I.2.lifetime / 2 + 1) (isGoodPrefixQ I kBound)

theorem kDefChooseQ_def (I : FinTemporalGraph) (kBound : ℕ) :
    kDefChooseQ I kBound = firstTrueLt (I.2.lifetime / 2 + 1) (isGoodPrefixQ I kBound) := by rfl

/-- Parameterized polynomial-time combinator for `kDefChooseQ`. -/
theorem computableInPolyTime_kDefChooseQ_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fkB : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hkB : ComputableInPolyTime ea unaryUnit fkB) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ kDefChooseQ (fI x) (fkB x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have hM := psucc (pdiv hL (pconst ea unaryUnit 2))
  exact (pfirst (fun x q ↦ isGoodPrefixQ (fI x) (fkB x) q) hM
    (computableInPolyTime_isGoodPrefixQ_of (pfst.comp hI) (pfst.comp hkB) psnd)).of_eq
      fun _ ↦ rfl

/-- Unpack all verified invariants from `isGoodPrefixQ I kBound q = true`. -/
theorem isGoodPrefixQ_unpack {I : FinTemporalGraph} {kBound q : ℕ}
    (hc : isGoodPrefixQ I kBound q = true) :
    let treeBits := computeGoodTreeBits I q
    let I_q := prefixFinGraph I (2 * q)
    let Δ' := minDelta I_q
    let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
    1 ≤ q ∧ 2 * q ≤ I.2.lifetime ∧ I_q.2.lifetime = 2 * q ∧
      isTreeBool I_q.1 treeBits = true ∧ 0 < Δ' ∧ Δ' ≤ I_q.2.lifetime ∧
      allWindowsConnectedBool I_q Δ' = true ∧ k' < kBound ∧
      isGoodParamK I_q treeBits Δ' k' = true := by
  rw [isGoodPrefixQ_def] at hc
  repeat rw [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [decide_eq_true_eq] at h1 h2 h4 h5 h6
  have hL_eq : (prefixFinGraph I (2 * q)).2.lifetime = 2 * q := by
    rw [prefixFinGraph_lifetime, min_eq_left h2]
  have h3' : isTreeBool (prefixFinGraph I (2 * q)).1 (computeGoodTreeBits I q) = true := by
    rw [prefixFinGraph_numVerts]; exact h3
  exact ⟨h1, h2, hL_eq, h3', h4, h5, allWindowsConnectedBool_minDelta_of_le h5, h6, h7⟩

private lemma exists_goodPrefixQ_of_valid {I : FinTemporalGraph} {kBound Δ k : ℕ}
    (hn : 2 ≤ I.1) (hk : 0 < k) (hconn : I.2.IsDeltaTemporallyConnected Δ)
    (hdef : I.2.IsKEdgeDeficient k)
    (hL : 2 * (numEpochs (2 * k) * (Δ + (I.1 - 1) / (2 * k))) ≤ I.2.lifetime)
    (hkB : min (2 * k) (I.1 - 1) < kBound) :
    let q₀ := numEpochs (2 * k) * (Δ + (I.1 - 1) / (2 * k))
    q₀ < I.2.lifetime / 2 + 1 ∧ isGoodPrefixQ I kBound q₀ = true := by
  let q₀ := numEpochs (2 * k) * (Δ + (I.1 - 1) / (2 * k))
  have h2k_pos : 0 < 2 * k := by omega
  have hΔ_pos : 0 < Δ := delta_pos_of_two_le_of_isDeltaConn hn hconn
  have hρ2k_pos : 0 < numEpochs (2 * k) := numEpochs_pos h2k_pos
  have hq₀_ge1 : 1 ≤ q₀ := Nat.mul_pos hρ2k_pos (Nat.add_pos_left hΔ_pos _)
  have hL' : 2 * q₀ ≤ I.2.lifetime := hL
  have hq₀_lt : q₀ < I.2.lifetime / 2 + 1 := by omega
  have hIq_eq : prefixFinGraph I (2 * q₀) = ⟨I.1, I.2.prefixGraph (2 * q₀) hL⟩ :=
    prefixFinGraph_eq_of_le I hL
  have hconn_q₀ : (prefixFinGraph I (2 * q₀)).2.IsDeltaTemporallyConnected Δ := by
    rw [hIq_eq]; exact hconn.prefixGraph (2 * q₀) hL
  have hΔ_le_2q₀ : Δ ≤ (prefixFinGraph I (2 * q₀)).2.lifetime := by
    rw [prefixFinGraph_lifetime, min_eq_left hL']
    have h1 : Δ ≤ Δ + (I.1 - 1) / (2 * k) := Nat.le_add_right _ _
    have h2 : Δ + (I.1 - 1) / (2 * k) ≤ q₀ := by
      simpa [q₀] using Nat.mul_le_mul_right (Δ + (I.1 - 1) / (2 * k)) hρ2k_pos
    omega
  obtain ⟨hΔ'_le_Δ, _⟩ := minDelta_spec (prefixFinGraph I (2 * q₀)) hconn_q₀ hΔ_le_2q₀
  have hΔ'_pos : 0 < minDelta (prefixFinGraph I (2 * q₀)) :=
    minDelta_pos_of_two_le (prefixFinGraph I (2 * q₀)) (by simpa using hn)
  have hΔ'_le_L : minDelta (prefixFinGraph I (2 * q₀)) ≤ (prefixFinGraph I (2 * q₀)).2.lifetime :=
    hΔ'_le_Δ.trans hΔ_le_2q₀
  obtain ⟨_, _, hT, hq₀_cnt⟩ := computeGoodTree_spec hdef hL
  let treeBits := computeGoodTreeBits I q₀
  let T := decodeBitMatrixGraph I.1 treeBits
  have htreeB : isTreeBool I.1 treeBits = true := (isTreeBool_eq_true_iff _).mpr ⟨by omega, hT⟩
  let k₁ := min (2 * k) (I.1 - 1)
  have hk₁_pos : 0 < k₁ := lt_min h2k_pos (by omega)
  have hrat : isGoodRatioBool k₁ (goodEpochRatio k₁) = true :=
    isGoodRatioBool_goodEpochRatio hk₁_pos
  have hcnt_q₀ : goodEpochRatio k₁ *
      (minDelta (prefixFinGraph I (2 * q₀)) +
        roundaboutSteps (2 * ((prefixFinGraph I (2 * q₀)).1 - 1)) k₁) ≤
      kDefSnapCount (prefixFinGraph I (2 * q₀)) treeBits k₁ := by
    rw [prefixFinGraph_numVerts]
    have hcnt_eq : kDefSnapCount (prefixFinGraph I (2 * q₀)) treeBits k₁ =
        (I.2.prefixGraph (2 * q₀) hL).kDeficientSnapshotCount k₁ T := by
      rw [kDefSnapCount_eq_kDeficientSnapshotCount, hIq_eq]
    rw [hcnt_eq]
    by_cases h2k_le : 2 * k ≤ I.1 - 1
    · have hk₁_eq : k₁ = 2 * k := min_eq_left h2k_le
      rw [hk₁_eq, roundaboutSteps_two_mul]
      have hρ_le : goodEpochRatio (2 * k) ≤ numEpochs (2 * k) := goodEpochRatio_le_numEpochs h2k_pos
      have hmul : goodEpochRatio (2 * k) *
          (minDelta (prefixFinGraph I (2 * q₀)) + (I.1 - 1) / (2 * k)) ≤ q₀ :=
        Nat.mul_le_mul hρ_le (by omega)
      exact hmul.trans (by simpa [T, treeBits] using hq₀_cnt)
    · have hk₁_eq : k₁ = I.1 - 1 := min_eq_right (by omega)
      rw [hk₁_eq, roundaboutSteps_two_mul, Nat.div_self (by omega)]
      have hcnt_all :=
        kDeficientSnapshotCount_sub_one_eq_lifetime (G := I.2.prefixGraph (2 * q₀) hL) T hT
      rw [Fintype.card_fin, TemporalGraph.prefixGraph_lifetime] at hcnt_all
      rw [hcnt_all]
      have hρ_le1 : goodEpochRatio (I.1 - 1) ≤ numEpochs (I.1 - 1) :=
        goodEpochRatio_le_numEpochs (by omega)
      have hρ_le2 : numEpochs (I.1 - 1) ≤ numEpochs (2 * k) :=
        numEpochs_mono (by omega) (by omega)
      have hΔ_sum : minDelta (prefixFinGraph I (2 * q₀)) + 1 ≤
          2 * (Δ + (I.1 - 1) / (2 * k)) := by
        have h0 : 0 ≤ (I.1 - 1) / (2 * k) := Nat.zero_le _
        omega
      have hmul2 : goodEpochRatio (I.1 - 1) * (minDelta (prefixFinGraph I (2 * q₀)) + 1) ≤
          numEpochs (2 * k) * (2 * (Δ + (I.1 - 1) / (2 * k))) :=
        Nat.mul_le_mul (hρ_le1.trans hρ_le2) hΔ_sum
      have hmul2_eq : numEpochs (2 * k) * (2 * (Δ + (I.1 - 1) / (2 * k))) = 2 * q₀ := by
        dsimp [q₀]; ring
      exact hmul2_eq ▸ hmul2
  have hgood₁ : isGoodParamK (prefixFinGraph I (2 * q₀)) treeBits
      (minDelta (prefixFinGraph I (2 * q₀))) k₁ = true := by
    rw [isGoodParamK_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨hk₁_pos, hrat⟩, hcnt_q₀⟩
  obtain ⟨hk'_lt, hgood', _⟩ := firstTrueLt_spec ⟨k₁, hkB, hgood₁⟩
  refine ⟨hq₀_lt, ?_⟩
  rw [isGoodPrefixQ_def]
  repeat rw [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨decide_eq_true hq₀_ge1, decide_eq_true hL⟩, htreeB⟩, decide_eq_true hΔ'_pos⟩,
    decide_eq_true hΔ'_le_L⟩, decide_eq_true hk'_lt⟩, hgood'⟩

/-- Completeness and minimality of `kDefChooseQ`. -/
theorem kDefChooseQ_spec {I : FinTemporalGraph} {kBound Δ k : ℕ}
    (hn : 2 ≤ I.1) (hk : 0 < k) (hconn : I.2.IsDeltaTemporallyConnected Δ)
    (hdef : I.2.IsKEdgeDeficient k)
    (hL : 2 * (numEpochs (2 * k) * (Δ + (I.1 - 1) / (2 * k))) ≤ I.2.lifetime)
    (hkB : min (2 * k) (I.1 - 1) < kBound) :
    kDefChooseQ I kBound ≤ numEpochs (2 * k) * (Δ + (I.1 - 1) / (2 * k)) ∧
      isGoodPrefixQ I kBound (kDefChooseQ I kBound) = true := by
  obtain ⟨hq₀_lt, hgood₀⟩ := exists_goodPrefixQ_of_valid hn hk hconn hdef hL hkB
  obtain ⟨_, hgood, hmin⟩ := firstTrueLt_spec ⟨_, hq₀_lt, hgood₀⟩
  refine ⟨?_, hgood⟩
  by_contra! hgt
  exact Bool.false_ne_true ((hmin _ hgt).symm.trans hgood₀)

/-- Step bound achieved by `kDefChooseQ` (0 on 1-vertex inputs, `2 * kDefChooseQ I kBound`
otherwise). -/
noncomputable def minPrefixSteps (kBound : ℕ) (p : KDefAlgInput) : ℕ :=
  if isOneVertValid p.1 p.2 then 0 else 2 * kDefChooseQ p.1 kBound

theorem minPrefixSteps_def (kBound : ℕ) (p : KDefAlgInput) :
    minPrefixSteps kBound p =
      if isOneVertValid p.1 p.2 then 0 else 2 * kDefChooseQ p.1 kBound := by rfl

/-- On any valid input `(I, v)` with `kBound` above `min (2 * k) (I.1 - 1)`, `minPrefixSteps` is
at most `2 * numEpochs (2k) * (Δ + (I.1 - 1) / (2k))`. -/
theorem minPrefixSteps_le_of_valid {p : KDefAlgInput} {kBound Δ k : ℕ}
    (hv : p.2 < p.1.1) (hk : 0 < k) (hconn : p.1.2.IsDeltaTemporallyConnected Δ)
    (hdef : p.1.2.IsKEdgeDeficient k)
    (hL : 2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) ≤ p.1.2.lifetime)
    (hkB : p.1.1 = 1 ∨ min (2 * k) (p.1.1 - 1) < kBound) :
    minPrefixSteps kBound p ≤ 2 * (numEpochs (2 * k) * (Δ + (p.1.1 - 1) / (2 * k))) := by
  by_cases h1 : isOneVertValid p.1 p.2 = true
  · simp [minPrefixSteps_def, h1]
  · have hn2 : 2 ≤ p.1.1 := by
      by_cases h0 : p.1.1 = 0
      · omega
      · by_contra! hlt
        exact h1 (isOneVertValid_eq_true_iff _ _ |>.mpr ⟨by omega, hv⟩)
    obtain ⟨hq_le, _⟩ := kDefChooseQ_spec hn2 hk hconn hdef hL (hkB.resolve_left (by omega))
    simp only [minPrefixSteps_def, h1, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_le_mul_left 2 hq_le

private lemma prefixFinGraph_walk_lift {I : FinTemporalGraph} {m v : ℕ} (hv : v < I.1)
    (hvq : v < (prefixFinGraph I m).1) (u : Fin (prefixFinGraph I m).1)
    (p : (prefixFinGraph I m).2.TemporalWalk ⟨v, hvq⟩ u) :
    ∃ (u' : Fin I.1) (p' : I.2.TemporalWalk ⟨v, hv⟩ u'),
      u'.1 = u.1 ∧
      (p.visitedSet = Set.univ → p'.visitedSet = Set.univ) ∧
      p'.length = p.length ∧
      p'.length ≤ m ∧
      walkVertexBits I.1 p'.length p'.vertices =
        walkVertexBits (prefixFinGraph I m).1 p.length p.vertices ∧
      walkTimeBits I.2.lifetime p'.length p'.times =
        widenTimeBits (prefixFinGraph I m).2.lifetime I.2.lifetime p.length
          (walkTimeBits (prefixFinGraph I m).2.lifetime p.length p.times) := by
  have hdef : prefixFinGraph I m =
      ⟨I.1, I.2.prefixGraph (min m I.2.lifetime) (min_le_right m I.2.lifetime)⟩ :=
    prefixFinGraph_def I m
  revert hvq u p
  rw [hdef]
  intro hvq u p
  let hm := min_le_right m I.2.lifetime
  refine ⟨u, p.liftPrefix hm, rfl,
    fun h ↦ (TemporalGraph.TemporalWalk.liftPrefix_visitedSet hm p).trans h, rfl,
    p.length_le_lifetime.trans (by simp), rfl, (widenTimeBits_liftPrefix hm p).symm⟩

/-- Core soundness + walk lifting theorem for unknown-tree exploration: whenever `isGoodPrefixQ`
and `knownSpanTupleValidBool` pass on the chosen prefix `I_q`, lifting `p_pref` produces a valid
exploration walk in `I.2` of length at most `2 * q` whose timestamps match `widenTimeBits`. -/
theorem kDefAssemble_liftPrefix {I : FinTemporalGraph} {kBound v : ℕ} {tupArr : List Bool}
    (hn : 2 ≤ I.1) (hv : v < I.1)
    (hq : isGoodPrefixQ I kBound (kDefChooseQ I kBound) = true)
    (htup : knownSpanTupleValidBool (prefixFinGraph I (2 * kDefChooseQ I kBound))
      (computeGoodTreeBits I (kDefChooseQ I kBound))
      (computeDFSTourBits I.1 (computeGoodTreeBits I (kDefChooseQ I kBound)) v)
      (firstTrueLt kBound (isGoodParamK (prefixFinGraph I (2 * kDefChooseQ I kBound))
        (computeGoodTreeBits I (kDefChooseQ I kBound))
        (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound)))))
      (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound)))
      (roundaboutSteps (2 * (I.1 - 1)) (firstTrueLt kBound (isGoodParamK
        (prefixFinGraph I (2 * kDefChooseQ I kBound))
        (computeGoodTreeBits I (kDefChooseQ I kBound))
        (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound))))))
      (goodEpochRatio (firstTrueLt kBound (isGoodParamK
        (prefixFinGraph I (2 * kDefChooseQ I kBound))
        (computeGoodTreeBits I (kDefChooseQ I kBound))
        (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound))))))
      tupArr = true) :
    let q := kDefChooseQ I kBound
    let treeBits := computeGoodTreeBits I q
    let I_q := prefixFinGraph I (2 * q)
    let Δ' := minDelta I_q
    let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
    let t' := roundaboutSteps (2 * (I.1 - 1)) k'
    let ρ' := goodEpochRatio k'
    let tourBits := computeDFSTourBits I.1 treeBits v
    ∃ (u : Fin I.1) (p : I.2.TemporalWalk ⟨v, hv⟩ u),
      p.visitedSet = Set.univ ∧
      p.length ≤ 2 * q ∧
      u.1 = assembleWalkEndVert I_q treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      p.length = assembleWalkLen I_q treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      walkVertexBits I.1 p.length p.vertices =
        assembleWalkVertBits I_q treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      walkTimeBits I.2.lifetime p.length p.times =
        widenTimeBits I_q.2.lifetime I.2.lifetime
          (assembleWalkLen I_q treeBits tourBits k' Δ' t' ρ' tupArr v)
          (assembleWalkTimeBits I_q treeBits tourBits k' Δ' t' ρ' tupArr v) := by
  have hc := isGoodPrefixQ_unpack hq
  have htup' : knownSpanTupleValidBool (prefixFinGraph I (2 * kDefChooseQ I kBound))
      (computeGoodTreeBits I (kDefChooseQ I kBound))
      (computeDFSTourBits (prefixFinGraph I (2 * kDefChooseQ I kBound)).1
        (computeGoodTreeBits I (kDefChooseQ I kBound)) v)
      (firstTrueLt kBound (isGoodParamK (prefixFinGraph I (2 * kDefChooseQ I kBound))
        (computeGoodTreeBits I (kDefChooseQ I kBound))
        (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound)))))
      (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound)))
      (roundaboutSteps (2 * ((prefixFinGraph I (2 * kDefChooseQ I kBound)).1 - 1))
        (firstTrueLt kBound (isGoodParamK (prefixFinGraph I (2 * kDefChooseQ I kBound))
          (computeGoodTreeBits I (kDefChooseQ I kBound))
          (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound))))))
      (goodEpochRatio (firstTrueLt kBound (isGoodParamK
        (prefixFinGraph I (2 * kDefChooseQ I kBound))
        (computeGoodTreeBits I (kDefChooseQ I kBound))
        (minDelta (prefixFinGraph I (2 * kDefChooseQ I kBound))))))
      tupArr = true := by
    simpa [prefixFinGraph_numVerts] using htup
  obtain ⟨u, p_pref, hvis, hend, hlen, hvb, htb⟩ := knownSpanCore_assemble (v := v)
    (by simpa using hn) (by simpa using hv) hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1
    hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2 htup'
  obtain ⟨u', p_full, hu_eq, hvis_eq, hlen_eq, hlen_le, hvb_eq, htb_eq⟩ :=
    prefixFinGraph_walk_lift hv (by simpa using hv) u p_pref
  refine ⟨u', p_full, hvis_eq hvis, hlen_le, ?_, ?_, ?_, ?_⟩
  · simpa [prefixFinGraph_numVerts] using hu_eq.trans hend
  · simpa [prefixFinGraph_numVerts] using hlen_eq.trans hlen
  · simpa [prefixFinGraph_numVerts] using hvb_eq.trans hvb
  · simp only [prefixFinGraph_numVerts] at hlen htb
    exact htb_eq.trans (congrArg₂ (widenTimeBits _ I.2.lifetime) hlen htb)

end Papers.arxiv_2605_15833
