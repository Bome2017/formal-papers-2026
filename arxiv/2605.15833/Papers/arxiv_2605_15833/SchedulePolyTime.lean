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

public import Papers.arxiv_2605_15833.PrefixSearchPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Exploration Algorithms for $k$-Edge-Deficient Temporal Graphs

This module completes the formalization of Theorem 1.2,
Corollary 1.3, the zero-edge-deficient specialization,
and a genuine `Fin 3` joint non-vacuity witness for Ivan Lahtin and Viktor Zamaraev, *"Exploration
of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under
standard Lean axioms.

## Main declarations

* `computableInPolyTime_kDefAlgCoinLen`, `kDefAlgLasVegas`, and `kDefAlgLasVegas_correct`:
  polynomial-time coin-count computability and Las Vegas expected-polynomial-time exploration
  algorithm on `KDefAlgStepValid` (unknown `Δ` and `k`), returning a schedule within
  `minPrefixSteps p.1.1 p` steps.
* `alwaysConnectedLasVegas` and `alwaysConnectedLasVegas_correct`: Las Vegas restriction to
  `AlwaysConnKDefValid` (unknown `k`).
* `kDefAlgDet` and `kDefAlgDet_correct`: fixed-`k` deterministic polynomial-time exploration
  algorithm on `KDefAlgStepValidFor k`.
* `k_def_exploration_alg`: complete statement of Theorem 1.2.
* `always_connected_k_def_exploration` and `always_connected_zero_edge_deficient_exploration`:
  complete statements of Corollary 1.3 including the
  `O(n k log k)` and fixed-`k` `O(n)` step bounds and the `k = 0` specialization.
* `exists_joint_nonvacuous_algorithmic_witness`: genuine `Fin 3` joint non-vacuity witness.

## Source correspondence

* `main.tex`, Section 1.1 (`\label{th:k-def-exploration-alg}`, lines 160–175) and Section 3.2
  (`\label{subsec:efficient-finding-tree}`, lines 633–642).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing MeasureTheory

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
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x - fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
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
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ
private lemma proundabout {α αΓ : Type} {ea : α → List αΓ} {fN fk : α → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ roundaboutSteps (fN x) (fk x)) := by
  have : Finite αΓ := finite_of_poly hN
  exact (pdiv hN (pmul (pconst ea unaryUnit 2) hk)).of_eq fun x ↦ (roundaboutSteps_def _ _).symm
where
  pdiv {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
      (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
      ComputableInPolyTime ea unaryUnit (fun x ↦ fa x / fb x) :=
    (ha.prodMk hb).comp computableInPolyTime_div_unary

private def dummyFinWalk : FinTemporalWalk :=
  ⟨⟨1, ⟨0, fun i ↦ Fin.elim0 i⟩⟩, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩,
    TemporalGraph.TemporalWalk.nil (⟨0, fun i ↦ Fin.elim0 i⟩ : TemporalGraph (Fin 1))
      ⟨0, Nat.zero_lt_one⟩⟩

private lemma poly_subtype_mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P Q : α → Prop} (hQP : ∀ a, Q a → P a) {f : {a // P a} → β}
    (hf : ComputableInPolyTime (ea ∘ Subtype.val) eb f) :
    ComputableInPolyTime (ea ∘ Subtype.val) eb (fun x : {a // Q a} ↦ f ⟨x.1, hQP x.1 x.2⟩) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨⟨M.toTM2ComputableAux, M.time, fun x ↦ M.outputsFun ⟨x.1, hQP x.1 x.2⟩⟩⟩

private lemma restrict_probAlg_expectedPolyTime {X Ω Y : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {size : X → ℕ} {P Q : X → Prop} (hQP : ∀ x, Q x → P x)
    {A : ProbAlg {x : X // P x} Ω Y}
    (hA : RunsInExpectedPolyTime μ (fun x ↦ size x.1) A) :
    RunsInExpectedPolyTime μ (fun x : {x : X // Q x} ↦ size x.1)
      ⟨fun x ω ↦ A.out ⟨x.1, hQP x.1 x.2⟩ ω, fun x ω ↦ A.time ⟨x.1, hQP x.1 x.2⟩ ω⟩ := by
  rcases hA with ⟨poly, hpoly⟩
  exact ⟨poly, fun x ↦ hpoly ⟨x.1, hQP x.1 x.2⟩⟩

/-! ### 1. Runtime Readiness Guards and Las Vegas Trial (Theorem 1.2) -/

private noncomputable def kDefAlgReady (p : KDefAlgInput) (kBound : ℕ) : Bool :=
  decide (2 ≤ p.1.1) && decide (p.2 < p.1.1) &&
    isGoodPrefixQ p.1 kBound (kDefChooseQ p.1 kBound)

private lemma poly_kDefAlgReady {α αΓ : Type} {ea : α → List αΓ}
    {fp : α → KDefAlgInput} {fkB : α → ℕ}
    (hp : ComputableInPolyTime ea encodeKDefAlgInput fp)
    (hkB : ComputableInPolyTime ea unaryUnit fkB) :
    ComputableInPolyTime ea encodeBool (fun x ↦ kDefAlgReady (fp x) (fkB x)) := by
  have : Finite αΓ := finite_of_poly hp
  have hI : ComputableInPolyTime ea encodeFinTemporalGraph (fun x ↦ (fp x).1) :=
    hp.comp computableInPolyTime_kDefAlgInput_fst
  have hv : ComputableInPolyTime ea unaryUnit (fun x ↦ (fp x).2) :=
    hp.comp computableInPolyTime_kDefAlgInput_snd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fp x).1
  have hq := computableInPolyTime_kDefChooseQ_of hI hkB
  exact (((ple (pconst ea unaryUnit 2) hn).and (plt hv hn)).and
    (computableInPolyTime_isGoodPrefixQ_of hI hkB hq)).of_eq fun _ ↦ rfl

private lemma kDefAlgReady_unpack {p : KDefAlgInput} {kBound : ℕ}
    (hc : kDefAlgReady p kBound = true) :
    2 ≤ p.1.1 ∧ p.2 < p.1.1 ∧ isGoodPrefixQ p.1 kBound (kDefChooseQ p.1 kBound) = true := by
  dsimp only [kDefAlgReady] at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

private lemma poly_isOneVertValid {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isOneVertValid (fI x) (fv x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  exact ((peq hn (pconst ea unaryUnit 1)).and (plt hv hn)).of_eq
    fun x ↦ (isOneVertValid_def (fI x) (fv x)).symm

/-- Coin-tape length used by each Las Vegas trial of Theorem 1.2 on `p : KDefAlgInput`. -/
noncomputable def kDefAlgCoinLen (p : KDefAlgInput) : ℕ :=
  let I := p.1
  if isOneVertValid I p.2 then 0
  else
    let q := kDefChooseQ I I.1
    let I_q := prefixFinGraph I (2 * q)
    let k' := firstTrueLt I.1 (isGoodParamK I_q (computeGoodTreeBits I q) (minDelta I_q))
    let ρ' := goodEpochRatio k'
    ρ' * (ρ' + 2 * (I.1 - 1) + 2)

/-- `kDefAlgCoinLen` is computable in polynomial time on `encodeKDefAlgInput`. -/
theorem computableInPolyTime_kDefAlgCoinLen :
    ComputableInPolyTime encodeKDefAlgInput unaryUnit kDefAlgCoinLen := by
  have hI : ComputableInPolyTime encodeKDefAlgInput encodeFinTemporalGraph (fun p ↦ p.1) :=
    computableInPolyTime_kDefAlgInput_fst
  have hv : ComputableInPolyTime encodeKDefAlgInput unaryUnit (fun p ↦ p.2) :=
    computableInPolyTime_kDefAlgInput_snd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1
  have hq := computableInPolyTime_kDefChooseQ_of hI hn
  have htree : ComputableInPolyTime encodeKDefAlgInput PBool
      (fun p ↦ computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1)) :=
    ((hI.prodMk hq).comp computableInPolyTime_computeGoodTreeBits).of_eq fun _ ↦ rfl
  have h2q := pmul (pconst encodeKDefAlgInput unaryUnit 2) hq
  have hIq := computableInPolyTime_prefixFinGraph_of hI h2q
  have hΔ : ComputableInPolyTime encodeKDefAlgInput unaryUnit (fun p ↦
      minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1))) :=
    (hIq.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' := pfirst (fun p x ↦ isGoodParamK
      (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1))
      (computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1))
      (minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1))) x) hn
    (computableInPolyTime_isGoodParamK_of (pfst.comp hIq) (pfst.comp htree) (pfst.comp hΔ) psnd)
  have hN := pmul (pconst encodeKDefAlgInput unaryUnit 2)
    (psub hn (pconst encodeKDefAlgInput unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have hB := padd (padd hρ hN) (pconst encodeKDefAlgInput unaryUnit 2)
  exact (ComputableInPolyTime.ite (poly_isOneVertValid hI hv)
    (pconst encodeKDefAlgInput unaryUnit 0) (pmul hρ hB)).of_eq fun _ ↦ rfl

/-- Single Las Vegas trial of Theorem 1.2 mapping `(p, coins)` to `some W` when either `I.1 = 1` or
the sampled tuple covers the chosen prefix `I_q`, and `none` otherwise. -/
noncomputable def kDefAlgTrial (r : KDefAlgInput × List Bool) : Option FinTemporalWalk :=
  let p := r.1; let coins := r.2
  let I := p.1; let v := p.2
  if h1 : isOneVertValid I v = true then
    some (oneVertWalk I v ((isOneVertValid_eq_true_iff I v).mp h1).2)
  else
    let q := kDefChooseQ I I.1
    let treeBits := computeGoodTreeBits I q
    let I_q := prefixFinGraph I (2 * q)
    let Δ' := minDelta I_q
    let k' := firstTrueLt I.1 (isGoodParamK I_q treeBits Δ')
    let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
    let B := ρ' + N + 2; let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I_q treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I_q treeBits tourBits k' Δ' t' ρ'
    let tupArr := decodeTupleFromFlags N ρ' flagsArr (sampleTupleCoords ρ' B N countsArr coins)
    if hcond : kDefAlgReady p I.1 = true ∧
        knownSpanTupleValidBool I_q treeBits tourBits k' Δ' t' ρ' tupArr = true then
      let hc := kDefAlgReady_unpack hcond.1
      let hs := kDefAssemble_liftPrefix hc.1 hc.2.1 hc.2.2 hcond.2
      some ⟨I, ⟨v, hc.2.1⟩, hs.choose, hs.choose_spec.choose⟩
    else none

private lemma computableInPolyTime_kDefAlgTrial :
    ComputableInPolyTime (encodeProdList encodeKDefAlgInput PBool)
      (encodeOptionList encodeFinTemporalWalk) kDefAlgTrial := by
  let encR := encodeProdList encodeKDefAlgInput PBool
  have hp : ComputableInPolyTime encR encodeKDefAlgInput Prod.fst := pfst
  have hcoins : ComputableInPolyTime encR PBool Prod.snd := psnd
  have hI : ComputableInPolyTime encR encodeFinTemporalGraph (fun r ↦ r.1.1) :=
    hp.comp computableInPolyTime_kDefAlgInput_fst
  have hv : ComputableInPolyTime encR unaryUnit (fun r ↦ r.1.2) :=
    hp.comp computableInPolyTime_kDefAlgInput_snd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun r ↦ numVerts_def r.1.1
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun r ↦ lifetime_def r.1.1
  have hq := computableInPolyTime_kDefChooseQ_of hI hn
  have htree : ComputableInPolyTime encR PBool
      (fun r ↦ computeGoodTreeBits r.1.1 (kDefChooseQ r.1.1 r.1.1.1)) :=
    ((hI.prodMk hq).comp computableInPolyTime_computeGoodTreeBits).of_eq fun _ ↦ rfl
  have h2q := pmul (pconst encR unaryUnit 2) hq
  have hIq := computableInPolyTime_prefixFinGraph_of hI h2q
  have hLq := (hIq.comp computableInPolyTime_lifetime).of_eq fun r ↦
    lifetime_def (prefixFinGraph r.1.1 (2 * kDefChooseQ r.1.1 r.1.1.1))
  have hΔ : ComputableInPolyTime encR unaryUnit (fun r ↦
      minDelta (prefixFinGraph r.1.1 (2 * kDefChooseQ r.1.1 r.1.1.1))) :=
    (hIq.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' := pfirst (fun r x ↦ isGoodParamK
      (prefixFinGraph r.1.1 (2 * kDefChooseQ r.1.1 r.1.1.1))
      (computeGoodTreeBits r.1.1 (kDefChooseQ r.1.1 r.1.1.1))
      (minDelta (prefixFinGraph r.1.1 (2 * kDefChooseQ r.1.1 r.1.1.1))) x) hn
    (computableInPolyTime_isGoodParamK_of (pfst.comp hIq) (pfst.comp htree) (pfst.comp hΔ) psnd)
  have hN := pmul (pconst encR unaryUnit 2) (psub hn (pconst encR unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have ht := proundabout hN hk'
  have hB := padd (padd hρ hN) (pconst encR unaryUnit 2)
  have htour := computableInPolyTime_computeDFSTourBits_of hn htree hv
  have hcounts := computableInPolyTime_epochActiveCountArr_of hIq htree htour hk' hΔ ht hρ
  have hflags := computableInPolyTime_epochActiveFlagsArr_of hIq htree htour hk' hΔ ht hρ
  have hcoords := computableInPolyTime_sampleTupleCoords_of hρ hB hN hcounts hcoins
  have htup := computableInPolyTime_decodeTupleFromFlags_of hN hρ hflags hcoords
  have h1 := poly_isOneVertValid hI hv
  have hrdy := poly_kDefAlgReady hp hn
  have htv := computableInPolyTime_knownSpanTupleValidBool_of hIq htree htour hk' hΔ ht hρ htup
  have hCond := h1.or (hrdy.and htv)
  have hu := ComputableInPolyTime.ite h1 hv
    (computableInPolyTime_assembleWalkEndVert_of hIq htree htour hk' hΔ ht hρ htup hv)
  have hlenAsm := computableInPolyTime_assembleWalkLen_of hIq htree htour hk' hΔ ht hρ htup hv
  have hlen := ComputableInPolyTime.ite h1 (pconst encR unaryUnit 0) hlenAsm
  have hverts := ComputableInPolyTime.ite h1 (computableInPolyTime_natCellEncode_of hn hv)
    (computableInPolyTime_assembleWalkVertBits_of hIq htree htour hk' hΔ ht hρ htup hv)
  have htimes := ComputableInPolyTime.ite h1 (pconst encR PBool [])
    (computableInPolyTime_widenTimeBits_of hLq hL hlenAsm
      (computableInPolyTime_assembleWalkTimeBits_of hIq htree htour hk' hΔ ht hρ htup hv))
  refine computableInPolyTime_option_mkFinTemporalWalk hCond hI hv hu hlen hverts htimes
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · dsimp only [kDefAlgTrial]
    by_cases h1r : isOneVertValid r.1.1 r.1.2 = true
    · obtain ⟨h1I, hv_lt⟩ := (isOneVertValid_eq_true_iff _ _).mp h1r
      rcases oneVertWalk_spec h1I hv_lt with ⟨hone, _, _, hvb, htb⟩
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hv_lt hv_lt
        (TemporalGraph.TemporalWalk.nil r.1.1.2 ⟨r.1.2, hv_lt⟩) rfl
        (by simp [h1r]) ?_ (by simp [h1r]) (by simp [h1r, hvb]) (by simp [h1r, htb])
      simp [h1r, hone]
    · have h1f : isOneVertValid r.1.1 r.1.2 = false := Bool.eq_false_iff.mpr h1r
      rw [h1f, Bool.false_or, Bool.and_eq_true] at hr
      have hc := kDefAlgReady_unpack hr.1
      let hs := kDefAssemble_liftPrefix hc.1 hc.2.1 hc.2.2 hr.2
      obtain ⟨_, _, hend, hlp, hvp, htp⟩ := hs.choose_spec.choose_spec
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hc.2.1 hs.choose.2
        hs.choose_spec.choose rfl
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hend.symm) ?_
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hlp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hvp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact htp)
      simp only [h1f, Bool.false_eq_true, ↓reduceDIte, hr, and_self]
  · rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hr
    dsimp only [kDefAlgTrial]
    simp only [hr.1, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hc
    · exfalso; rcases hr.2 with hrr | hrt
      · exact Bool.false_ne_true (hrr.symm.trans hc.1)
      · exact Bool.false_ne_true (hrt.symm.trans hc.2)
    · rfl

private lemma kDefAlgTrial_sound (p : KDefAlgInput) (bits : List Bool) (y : FinTemporalWalk)
    (hy : kDefAlgTrial (p, bits) = some y) :
    IsExplorationScheduleInSteps p.1 p.2 (minPrefixSteps p.1.1 p) y := by
  dsimp only [kDefAlgTrial] at hy
  by_cases h1 : isOneVertValid p.1 p.2 = true
  · simp only [h1, ↓reduceDIte, Option.some.injEq] at hy
    subst hy
    have h1p := (isOneVertValid_eq_true_iff p.1 p.2).mp h1
    simpa [minPrefixSteps_def, h1] using (oneVertWalk_spec h1p.1 h1p.2).2.1
  · have h1f : isOneVertValid p.1 p.2 = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceDIte] at hy
    split_ifs at hy with hcond
    rw [Option.some.injEq] at hy; subst hy
    have hc := kDefAlgReady_unpack hcond.1
    let hs := kDefAssemble_liftPrefix hc.1 hc.2.1 hc.2.2 hcond.2
    obtain ⟨hvis, hlen_le, _⟩ := hs.choose_spec.choose_spec
    exact (isExplorationScheduleInSteps_iff _ _ _ _).mpr
      ⟨(isExplorationSchedule_iff _ _ _).mpr ⟨rfl, rfl, hvis⟩,
        (by simp only [minPrefixSteps_def, h1f, Bool.false_eq_true, ↓reduceIte]; exact hlen_le)⟩

private lemma kDefAlgCoinLen_le_poly (p : KDefAlgInput) :
    kDefAlgCoinLen p ≤
      ((Polynomial.C 108 * Polynomial.X ^ 2 + 1) *
        (Polynomial.C 108 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X +
          Polynomial.C 3)).eval (encodeKDefAlgInput p).length := by
  set X := (encodeKDefAlgInput p).length
  have hn_le : p.1.1 ≤ X := by
    simp only [X, encodeKDefAlgInput_def, length_encodeProdList, encodeFinTemporalGraph_def,
      length_unaryUnit]
    omega
  dsimp only [kDefAlgCoinLen]; split_ifs
  · exact Nat.zero_le _
  · set q := kDefChooseQ p.1 p.1.1
    set I_q := prefixFinGraph p.1 (2 * q)
    set k' := firstTrueLt p.1.1 (isGoodParamK I_q (computeGoodTreeBits p.1 q) (minDelta I_q))
    have hk'_le : k' ≤ X := (firstTrueLt_le _ _).trans hn_le
    have hρ_le : goodEpochRatio k' ≤ 108 * X * X + 1 :=
      (goodEpochRatio_le_quad k').trans (by nlinarith)
    have hfac : goodEpochRatio k' + 2 * (p.1.1 - 1) + 2 ≤ 108 * X * X + 2 * X + 3 := by omega
    have hmul := Nat.mul_le_mul hρ_le hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    convert hmul using 1; ring

private lemma kDefAlgTrial_prob {p : KDefAlgInput} (hp : KDefAlgStepValid p) :
    2 ^ kDefAlgCoinLen p ≤ 24 * (Finset.univ.filter fun f : Fin (kDefAlgCoinLen p) → Bool ↦
      (kDefAlgTrial (p, List.ofFn f)).isSome).card := by
  rw [kDefAlgStepValid_iff] at hp
  rcases hp with ⟨hn1, hv, Δ, k, hk, hconn, hdef, hL⟩
  by_cases h1 : isOneVertValid p.1 p.2 = true
  · have hsub : Finset.univ ⊆ Finset.univ.filter fun f : Fin (kDefAlgCoinLen p) → Bool ↦
        (kDefAlgTrial (p, List.ofFn f)).isSome := fun f _ ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      simp [kDefAlgTrial, h1]
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    omega
  · have hn2 : 2 ≤ p.1.1 := by
      by_contra! hlt
      exact h1 ((isOneVertValid_eq_true_iff p.1 p.2).mpr ⟨by omega, hv⟩)
    have hkB : min (2 * k) (p.1.1 - 1) < p.1.1 := lt_of_le_of_lt (min_le_right _ _) (by omega)
    obtain ⟨_, hgood_q⟩ := kDefChooseQ_spec hn2 hk hconn hdef hL hkB
    have hc := isGoodPrefixQ_unpack hgood_q
    have hrdy : kDefAlgReady p p.1.1 = true := by
      dsimp only [kDefAlgReady]
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨hn2, hv⟩, hgood_q⟩
    have hcore := knownSpanCore_prob (v := p.2) (by simpa using hn2) (by simpa using hv)
      hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2
    have hB_eq :
        goodEpochRatio (firstTrueLt p.1.1 (isGoodParamK (prefixFinGraph p.1 (2 * kDefChooseQ
          p.1 p.1.1)) (computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1))
          (minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1))))) *
        (goodEpochRatio (firstTrueLt p.1.1 (isGoodParamK (prefixFinGraph p.1 (2 * kDefChooseQ
          p.1 p.1.1)) (computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1))
          (minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1))))) +
          2 * ((prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1)).1 - 1) + 2) =
        kDefAlgCoinLen p := by
      simp [kDefAlgCoinLen, h1, prefixFinGraph_numVerts]
    have htour_eq : computeDFSTourBits (prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1)).1
        (computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1)) p.2 =
        computeDFSTourBits p.1.1 (computeGoodTreeBits p.1 (kDefChooseQ p.1 p.1.1)) p.2 := by
      rw [prefixFinGraph_numVerts]
    have hN_eq : 2 * ((prefixFinGraph p.1 (2 * kDefChooseQ p.1 p.1.1)).1 - 1) =
        2 * (p.1.1 - 1) := by
      rw [prefixFinGraph_numVerts]
    conv_lhs => rw [← hB_eq]
    refine hcore.trans (Nat.mul_le_mul_left 24 (Finset.card_le_card_of_injOn
      (fun f i ↦ f ⟨i.1, lt_of_lt_of_eq i.2 hB_eq.symm⟩) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_)))
    · rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hof :
          List.ofFn (fun i : Fin (kDefAlgCoinLen p) ↦ f ⟨i.1, lt_of_lt_of_eq i.2 hB_eq.symm⟩) =
          List.ofFn f :=
        List.ext_getElem (by simpa only [List.length_ofFn] using hB_eq.symm) fun i hi₁ _ ↦ by
          simp only [List.getElem_ofFn]
      have h2 := hf.2; dsimp only at h2
      let q := kDefChooseQ p.1 p.1.1; let treeBits := computeGoodTreeBits p.1 q
      let I_q := prefixFinGraph p.1 (2 * q); let Δ' := minDelta I_q
      let k' := firstTrueLt p.1.1 (isGoodParamK I_q treeBits Δ')
      let N := 2 * (p.1.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
      let B := ρ' + N + 2; let tourBits := computeDFSTourBits p.1.1 treeBits p.2
      let countsArr := epochActiveCountArr I_q treeBits tourBits k' Δ' t' ρ'
      let flagsArr := epochActiveFlagsArr I_q treeBits tourBits k' Δ' t' ρ'
      let tupArr := decodeTupleFromFlags N ρ' flagsArr
        (sampleTupleCoords ρ' B N countsArr
          (List.ofFn fun i : Fin (kDefAlgCoinLen p) ↦ f ⟨i.1, lt_of_lt_of_eq i.2 hB_eq.symm⟩))
      have hc2 : knownSpanTupleValidBool I_q treeBits tourBits k' Δ' t' ρ' tupArr = true := by
        dsimp only [tupArr, flagsArr, countsArr, tourBits, B, t', ρ', N, k', Δ', I_q, treeBits, q]
        simpa only [hof, ← htour_eq, ← hN_eq] using h2
      dsimp only [kDefAlgTrial]
      rw [dite_eq_right h1, dite_eq_left ⟨hrdy, hc2⟩]
      rfl
    · funext j
      simpa using congrFun h ⟨j.1, lt_of_lt_of_eq j.2 hB_eq⟩

/-- Las Vegas expected-polynomial-time exploration algorithm for Theorem 1.2 on `KDefAlgStepValid`
(without knowing `Δ`, `k`, or a spanning tree). -/
noncomputable def kDefAlgLasVegas :
    ProbAlg {p : KDefAlgInput // KDefAlgStepValid p} CoinStream FinTemporalWalk :=
  lasVegasOfPolyTimeTrial encodeKDefAlgInput encodeFinTemporalWalk KDefAlgStepValid
    (fun p W ↦ IsExplorationScheduleInSteps p.1 p.2 (minPrefixSteps p.1.1 p) W)
    kDefAlgCoinLen kDefAlgTrial computableInPolyTime_kDefAlgTrial
    (fun p _ _ _ y hy ↦ kDefAlgTrial_sound p _ y hy) (fun _ hp ↦ kDefAlgTrial_prob hp)

/-- Polynomial-time coin-count computability, zero-error exploration within `minPrefixSteps`,
almost-sure `Turing.FinTM2` trial halting, and expected polynomial running time for
`kDefAlgLasVegas`. -/
theorem kDefAlgLasVegas_correct :
    ComputableInPolyTime encodeKDefAlgInput unaryUnit kDefAlgCoinLen ∧
    (∀ (x : {p : KDefAlgInput // KDefAlgStepValid p}) (ω : CoinStream),
      IsExplorationScheduleInSteps x.1.1 x.1.2 (minPrefixSteps x.1.1.1 x.1)
        (kDefAlgLasVegas.out x ω)) ∧
    (∃ M : TM2ComputableInPolyTime
        (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool))
        (encodeOptionList encodeFinTemporalWalk) kDefAlgTrial,
      ∀ x : {p : KDefAlgInput // KDefAlgStepValid p}, ∀ᵐ ω ∂coinStreamMeasure,
        ∃ r y, kDefAlgTrial (x.1, extractCoinBits (ω r) (kDefAlgCoinLen x.1)) = some y ∧
          (∀ j < r,
            kDefAlgTrial (x.1, extractCoinBits (ω j) (kDefAlgCoinLen x.1)) = none) ∧
          kDefAlgLasVegas.out x ω = y ∧
          kDefAlgLasVegas.time x ω =
            (r + 1) * M.time.eval (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool)
              (x.1, List.replicate (kDefAlgCoinLen x.1) false)).length) ∧
    RunsInExpectedPolyTime coinStreamMeasure
      (fun x : {p : KDefAlgInput // KDefAlgStepValid p} ↦ (encodeKDefAlgInput x.1).length)
      kDefAlgLasVegas :=
  lasVegasOfPolyTimeTrial_correct encodeKDefAlgInput encodeFinTemporalWalk KDefAlgStepValid
    (fun p W ↦ IsExplorationScheduleInSteps p.1 p.2 (minPrefixSteps p.1.1 p) W)
    kDefAlgCoinLen _ kDefAlgTrial computableInPolyTime_kDefAlgCoinLen
    computableInPolyTime_kDefAlgTrial (fun p _ ↦ kDefAlgCoinLen_le_poly p)
    (fun p _ _ _ y hy ↦ kDefAlgTrial_sound p _ y hy) (fun _ hp ↦ kDefAlgTrial_prob hp)

/-- Las Vegas expected-polynomial-time exploration algorithm for Corollary 1.3 on
`AlwaysConnKDefValid` (without knowing `k`). -/
noncomputable def alwaysConnectedLasVegas :
    ProbAlg {p : KDefAlgInput // AlwaysConnKDefValid p} CoinStream FinTemporalWalk where
  out x ω := kDefAlgLasVegas.out ⟨x.1, x.2.stepValid⟩ ω
  time x ω := kDefAlgLasVegas.time ⟨x.1, x.2.stepValid⟩ ω

/-- Polynomial-time coin-count computability, zero-error `alwaysConnectedStepThreshold` exploration,
almost-sure `Turing.FinTM2` trial halting, and expected polynomial running time for
`alwaysConnectedLasVegas`. -/
theorem alwaysConnectedLasVegas_correct :
    ComputableInPolyTime encodeKDefAlgInput unaryUnit kDefAlgCoinLen ∧
    (∀ (x : {p : KDefAlgInput // AlwaysConnKDefValid p}) (k : ℕ), 0 < k →
      x.1.1.2.IsKEdgeDeficient k → alwaysConnectedStepThreshold x.1.1.1 k ≤ x.1.1.2.lifetime →
      ∀ ω : CoinStream,
        IsExplorationScheduleInSteps x.1.1 x.1.2
          (alwaysConnectedStepThreshold x.1.1.1 k) (alwaysConnectedLasVegas.out x ω)) ∧
    (∃ M : TM2ComputableInPolyTime
        (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool))
        (encodeOptionList encodeFinTemporalWalk) kDefAlgTrial,
      ∀ x : {p : KDefAlgInput // AlwaysConnKDefValid p}, ∀ᵐ ω ∂coinStreamMeasure,
        ∃ r y, kDefAlgTrial (x.1, extractCoinBits (ω r) (kDefAlgCoinLen x.1)) = some y ∧
          (∀ j < r,
            kDefAlgTrial (x.1, extractCoinBits (ω j) (kDefAlgCoinLen x.1)) = none) ∧
          alwaysConnectedLasVegas.out x ω = y ∧
          alwaysConnectedLasVegas.time x ω =
            (r + 1) * M.time.eval (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool)
              (x.1, List.replicate (kDefAlgCoinLen x.1) false)).length) ∧
    RunsInExpectedPolyTime coinStreamMeasure
      (fun x : {p : KDefAlgInput // AlwaysConnKDefValid p} ↦ (encodeKDefAlgInput x.1).length)
      alwaysConnectedLasVegas := by
  refine ⟨kDefAlgLasVegas_correct.1, ?_, ?_, ?_⟩
  · intro x k hk hdef hL ω
    have hx := (alwaysConnKDefValid_iff x.1).mp x.2
    rcases hx with ⟨_, hv, _, _, hA, _, _⟩
    have hs := kDefAlgLasVegas_correct.2.1 ⟨x.1, x.2.stepValid⟩ ω
    have hconn : x.1.1.2.IsDeltaTemporallyConnected (x.1.1.1 - 1) := by
      simpa [Fintype.card_fin] using hA.isDeltaTemporallyConnected
    have hL' : 2 * (numEpochs (2 * k) *
        ((x.1.1.1 - 1) + (x.1.1.1 - 1) / (2 * k))) ≤ x.1.1.2.lifetime := by
      simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hL
    have hstep := minPrefixSteps_le_of_valid (p := x.1) (kBound := x.1.1.1) hv hk hconn hdef hL'
      (by by_cases h1 : x.1.1.1 = 1
          · exact Or.inl h1
          · exact Or.inr (lt_of_le_of_lt (min_le_right (2 * k) (x.1.1.1 - 1)) (by omega)))
    have hle : minPrefixSteps x.1.1.1 x.1 ≤ alwaysConnectedStepThreshold x.1.1.1 k := by
      simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep
    exact hs.mono hle
  · obtain ⟨M, hM⟩ := kDefAlgLasVegas_correct.2.2.1
    exact ⟨M, fun x ↦ hM ⟨x.1, x.2.stepValid⟩⟩
  · exact restrict_probAlg_expectedPolyTime (size := fun p ↦ (encodeKDefAlgInput p).length)
      (fun _ h ↦ AlwaysConnKDefValid.stepValid h) kDefAlgLasVegas_correct.2.2.2

/-! ### 2. Fixed-`k` Deterministic Algorithm (Theorem 1.2) -/

private noncomputable def kDefAlgDetPred (k : ℕ) (p : KDefAlgInput) (i : ℕ) : Bool :=
  let I := p.1; let v := p.2; let kBound := min (2 * k + 1) I.1
  let q := kDefChooseQ I kBound
  let treeBits := computeGoodTreeBits I q
  let I_q := prefixFinGraph I (2 * q)
  let Δ' := minDelta I_q
  let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
  let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
  let tourBits := computeDFSTourBits I.1 treeBits v
  let countsArr := epochActiveCountArr I_q treeBits tourBits k' Δ' t' ρ'
  let flagsArr := epochActiveFlagsArr I_q treeBits tourBits k' Δ' t' ρ'
  let tupArr := decodeTupleFromFlags N ρ' flagsArr (mixedRadixCoords ρ' N countsArr i)
  knownSpanTupleValidBool I_q treeBits tourBits k' Δ' t' ρ' tupArr

private noncomputable def kDefAlgDetOpt (k : ℕ) (p : KDefAlgInput) : Option FinTemporalWalk :=
  let I := p.1; let v := p.2
  if h1 : isOneVertValid I v = true then
    some (oneVertWalk I v ((isOneVertValid_eq_true_iff I v).mp h1).2)
  else
    let kBound := min (2 * k + 1) I.1
    let q := kDefChooseQ I kBound
    let treeBits := computeGoodTreeBits I q
    let I_q := prefixFinGraph I (2 * q)
    let Δ' := minDelta I_q
    let k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
    let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
    let M_k := (6 * (2 * k)) ^ (18 * (2 * k) * halvingSteps (6 * (2 * k)))
    let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I_q treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I_q treeBits tourBits k' Δ' t' ρ'
    let idx := firstTrueLt M_k (kDefAlgDetPred k p)
    let tupArr := decodeTupleFromFlags N ρ' flagsArr (mixedRadixCoords ρ' N countsArr idx)
    if hcond : kDefAlgReady p kBound = true ∧
        knownSpanTupleValidBool I_q treeBits tourBits k' Δ' t' ρ' tupArr = true then
      let hc := kDefAlgReady_unpack hcond.1
      let hs := kDefAssemble_liftPrefix hc.1 hc.2.1 hc.2.2 hcond.2
      some ⟨I, ⟨v, hc.2.1⟩, hs.choose, hs.choose_spec.choose⟩
    else none

private lemma poly_kDefAlgDetOpt (k : ℕ) :
    ComputableInPolyTime encodeKDefAlgInput (encodeOptionList encodeFinTemporalWalk)
      (kDefAlgDetOpt k) := by
  have hI : ComputableInPolyTime encodeKDefAlgInput encodeFinTemporalGraph (fun p ↦ p.1) :=
    computableInPolyTime_kDefAlgInput_fst
  have hv : ComputableInPolyTime encodeKDefAlgInput unaryUnit (fun p ↦ p.2) :=
    computableInPolyTime_kDefAlgInput_snd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def p.1
  have hk21 := pconst encodeKDefAlgInput unaryUnit (2 * k + 1)
  have hkBound : ComputableInPolyTime encodeKDefAlgInput unaryUnit
      (fun p ↦ min (2 * k + 1) p.1.1) :=
    (ComputableInPolyTime.ite (ple hk21 hn) hk21 hn).of_eq fun p ↦ by
      by_cases h : 2 * k + 1 ≤ p.1.1 <;> simp [h, Nat.le_of_not_ge]
  have hq := computableInPolyTime_kDefChooseQ_of hI hkBound
  have htree : ComputableInPolyTime encodeKDefAlgInput PBool
      (fun p ↦ computeGoodTreeBits p.1 (kDefChooseQ p.1 (min (2 * k + 1) p.1.1))) :=
    ((hI.prodMk hq).comp computableInPolyTime_computeGoodTreeBits).of_eq fun _ ↦ rfl
  have h2q := pmul (pconst encodeKDefAlgInput unaryUnit 2) hq
  have hIq := computableInPolyTime_prefixFinGraph_of hI h2q
  have hLq := (hIq.comp computableInPolyTime_lifetime).of_eq fun p ↦
    lifetime_def (prefixFinGraph p.1 (2 * kDefChooseQ p.1 (min (2 * k + 1) p.1.1)))
  have hΔ : ComputableInPolyTime encodeKDefAlgInput unaryUnit (fun p ↦
      minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 (min (2 * k + 1) p.1.1)))) :=
    (hIq.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' := pfirst (fun p x ↦ isGoodParamK
      (prefixFinGraph p.1 (2 * kDefChooseQ p.1 (min (2 * k + 1) p.1.1)))
      (computeGoodTreeBits p.1 (kDefChooseQ p.1 (min (2 * k + 1) p.1.1)))
      (minDelta (prefixFinGraph p.1 (2 * kDefChooseQ p.1 (min (2 * k + 1) p.1.1)))) x) hkBound
    (computableInPolyTime_isGoodParamK_of (pfst.comp hIq) (pfst.comp htree) (pfst.comp hΔ) psnd)
  have hN := pmul (pconst encodeKDefAlgInput unaryUnit 2)
    (psub hn (pconst encodeKDefAlgInput unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have ht := proundabout hN hk'
  have htour := computableInPolyTime_computeDFSTourBits_of hn htree hv
  have hcounts := computableInPolyTime_epochActiveCountArr_of hIq htree htour hk' hΔ ht hρ
  have hflags := computableInPolyTime_epochActiveFlagsArr_of hIq htree htour hk' hΔ ht hρ
  let M_k := (6 * (2 * k)) ^ (18 * (2 * k) * halvingSteps (6 * (2 * k)))
  let encIdx := encodeProdList encodeKDefAlgInput unaryUnit
  have hpf : ComputableInPolyTime encIdx encodeKDefAlgInput Prod.fst := pfst
  have htupIdx := computableInPolyTime_decodeTupleFromFlags_of (hpf.comp hN) (hpf.comp hρ)
    (hpf.comp hflags) (computableInPolyTime_mixedRadixCoords_of (hpf.comp hρ) (hpf.comp hN)
      (hpf.comp hcounts) psnd)
  have hidx := pfirst (kDefAlgDetPred k) (pconst encodeKDefAlgInput unaryUnit M_k)
    ((computableInPolyTime_knownSpanTupleValidBool_of (hpf.comp hIq) (hpf.comp htree)
      (hpf.comp htour) (hpf.comp hk') (hpf.comp hΔ) (hpf.comp ht) (hpf.comp hρ) htupIdx).of_eq
      fun _ ↦ rfl)
  have htup := computableInPolyTime_decodeTupleFromFlags_of hN hρ hflags
    (computableInPolyTime_mixedRadixCoords_of hρ hN hcounts hidx)
  have h1 := poly_isOneVertValid hI hv
  have hidK : ComputableInPolyTime encodeKDefAlgInput encodeKDefAlgInput (fun p ↦ p) :=
    (computableInPolyTime_id encodeKDefAlgInput).of_eq fun _ ↦ rfl
  have hrdy := poly_kDefAlgReady hidK hkBound
  have htv := computableInPolyTime_knownSpanTupleValidBool_of hIq htree htour hk' hΔ ht hρ htup
  have hCond := h1.or (hrdy.and htv)
  have hu := ComputableInPolyTime.ite h1 hv
    (computableInPolyTime_assembleWalkEndVert_of hIq htree htour hk' hΔ ht hρ htup hv)
  have hlenAsm := computableInPolyTime_assembleWalkLen_of hIq htree htour hk' hΔ ht hρ htup hv
  have hlen := ComputableInPolyTime.ite h1 (pconst encodeKDefAlgInput unaryUnit 0) hlenAsm
  have hverts := ComputableInPolyTime.ite h1 (computableInPolyTime_natCellEncode_of hn hv)
    (computableInPolyTime_assembleWalkVertBits_of hIq htree htour hk' hΔ ht hρ htup hv)
  have htimes := ComputableInPolyTime.ite h1 (pconst encodeKDefAlgInput PBool [])
    (computableInPolyTime_widenTimeBits_of hLq hL hlenAsm
      (computableInPolyTime_assembleWalkTimeBits_of hIq htree htour hk' hΔ ht hρ htup hv))
  refine computableInPolyTime_option_mkFinTemporalWalk hCond hI hv hu hlen hverts htimes
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · dsimp only [kDefAlgDetOpt]
    by_cases h1p : isOneVertValid p.1 p.2 = true
    · obtain ⟨h1I, hv_lt⟩ := (isOneVertValid_eq_true_iff _ _).mp h1p
      rcases oneVertWalk_spec h1I hv_lt with ⟨hone, _, _, hvb, htb⟩
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hv_lt hv_lt
        (TemporalGraph.TemporalWalk.nil p.1.2 ⟨p.2, hv_lt⟩) rfl
        (by simp [h1p]) ?_ (by simp [h1p]) (by simp [h1p, hvb]) (by simp [h1p, htb])
      simp [h1p, hone]
    · have h1f : isOneVertValid p.1 p.2 = false := Bool.eq_false_iff.mpr h1p
      rw [h1f, Bool.false_or, Bool.and_eq_true] at hp
      have hc := kDefAlgReady_unpack hp.1
      let hs := kDefAssemble_liftPrefix hc.1 hc.2.1 hc.2.2 hp.2
      obtain ⟨_, _, hend, hlp, hvp, htp⟩ := hs.choose_spec.choose_spec
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hc.2.1 hs.choose.2
        hs.choose_spec.choose rfl
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hend.symm) ?_
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hlp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hvp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact htp)
      simp only [h1f, Bool.false_eq_true, ↓reduceDIte]
      split_ifs
      · rfl
      · contradiction
  · rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hp
    dsimp only [kDefAlgDetOpt]
    simp only [hp.1, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hc
    · exfalso; rcases hp.2 with hpr | hpt
      · exact Bool.false_ne_true (hpr.symm.trans hc.1)
      · exact Bool.false_ne_true (hpt.symm.trans hc.2)
    · rfl

private lemma kDefAlgDetOpt_isSome {k : ℕ} {p : KDefAlgInput} (hp : KDefAlgStepValidFor k p) :
    ∃ W : FinTemporalWalk, kDefAlgDetOpt k p = some W ∧
      IsExplorationScheduleInSteps p.1 p.2 (minPrefixSteps (min (2 * k + 1) p.1.1) p) W := by
  rw [kDefAlgStepValidFor_iff] at hp
  rcases hp with ⟨hk, _, hv, Δ, hconn, hdef, hL⟩
  by_cases h1 : isOneVertValid p.1 p.2 = true
  · refine ⟨oneVertWalk p.1 p.2 hv, ?_, ?_⟩
    · simp [kDefAlgDetOpt, h1]
    · have h1p := (isOneVertValid_eq_true_iff p.1 p.2).mp h1
      simpa [minPrefixSteps_def, h1] using (oneVertWalk_spec h1p.1 h1p.2).2.1
  · have hn2 : 2 ≤ p.1.1 := by
      by_contra! hlt
      exact h1 ((isOneVertValid_eq_true_iff p.1 p.2).mpr ⟨by omega, hv⟩)
    let kBound := min (2 * k + 1) p.1.1
    have hkB : min (2 * k) (p.1.1 - 1) < kBound :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) (by omega))
        (lt_of_le_of_lt (min_le_right _ _) (by omega))
    obtain ⟨_, hgood_q⟩ := kDefChooseQ_spec hn2 hk hconn hdef hL hkB
    have hc := isGoodPrefixQ_unpack hgood_q
    set q := kDefChooseQ p.1 kBound
    set treeBits := computeGoodTreeBits p.1 q
    set I_q := prefixFinGraph p.1 (2 * q)
    set Δ' := minDelta I_q
    set k' := firstTrueLt kBound (isGoodParamK I_q treeBits Δ')
    have hk'_pos : 0 < k' := by
      have hg := hc.2.2.2.2.2.2.2.2
      rw [isGoodParamK_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1
    have hk'_le : k' ≤ 2 * k := by
      have hk'_lt : k' < kBound := hc.2.2.2.2.2.2.2.1
      have hk'_lt2 : k' < 2 * k + 1 := lt_of_lt_of_le hk'_lt (min_le_left _ _)
      omega
    have hrdy : kDefAlgReady p kBound = true := by
      dsimp only [kDefAlgReady]
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨hn2, hv⟩, hgood_q⟩
    have hcore := knownSpanCore_det (v := p.2) (by simpa [I_q] using hn2)
      (by simpa [I_q] using hv) hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1
      hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2
    dsimp only [I_q, treeBits, Δ', q] at hcore
    simp only [prefixFinGraph_numVerts] at hcore
    obtain ⟨i₀, hi₀_lt, hi₀_true⟩ := hcore
    have hi₀_Mk : i₀ < (6 * (2 * k)) ^ (18 * (2 * k) * halvingSteps (6 * (2 * k))) :=
      lt_of_lt_of_le hi₀_lt (pow_goodEpochRatio_le_const hk'_pos hk'_le)
    have hi₀_pred : kDefAlgDetPred k p i₀ = true := hi₀_true
    obtain ⟨_, hidx_true, _⟩ := firstTrueLt_spec (Q := kDefAlgDetPred k p) ⟨i₀, hi₀_Mk, hi₀_pred⟩
    let N := 2 * (p.1.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
    let M_k := (6 * (2 * k)) ^ (18 * (2 * k) * halvingSteps (6 * (2 * k)))
    let tourBits := computeDFSTourBits p.1.1 treeBits p.2
    let countsArr := epochActiveCountArr I_q treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I_q treeBits tourBits k' Δ' t' ρ'
    let tupArr := decodeTupleFromFlags N ρ' flagsArr
      (mixedRadixCoords ρ' N countsArr (firstTrueLt M_k (kDefAlgDetPred k p)))
    have hidx_true' : knownSpanTupleValidBool I_q treeBits tourBits k' Δ' t' ρ' tupArr = true :=
      hidx_true
    have h1f : isOneVertValid p.1 p.2 = false := Bool.eq_false_iff.mpr h1
    dsimp only [kDefAlgDetOpt]
    simp only [h1f, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hcond
    · have hc' := kDefAlgReady_unpack hcond.1
      let hs := kDefAssemble_liftPrefix hc'.1 hc'.2.1 hc'.2.2 hcond.2
      obtain ⟨hvis, hlen_le, _⟩ := hs.choose_spec.choose_spec
      exact ⟨_, rfl, (isExplorationScheduleInSteps_iff _ _ _ _).mpr
        ⟨(isExplorationSchedule_iff _ _ _).mpr ⟨rfl, rfl, hvis⟩,
          (by simp only [minPrefixSteps_def, h1f, Bool.false_eq_true, ↓reduceIte]; exact hlen_le)⟩⟩
    · exact absurd ⟨hrdy, hidx_true'⟩ hcond

/-- Fixed-`k` deterministic exploration algorithm of Theorem 1.2 on `KDefAlgStepValidFor k`. -/
noncomputable def kDefAlgDet (k : ℕ) (x : {p : KDefAlgInput // KDefAlgStepValidFor k p}) :
    FinTemporalWalk :=
  (kDefAlgDetOpt k x.1).getD dummyFinWalk

/-- Deterministic polynomial-time computability and step-bounded correctness of `kDefAlgDet k`. -/
theorem kDefAlgDet_correct (k : ℕ) :
    ComputableInPolyTime (encodeKDefAlgInput ∘ Subtype.val) encodeFinTemporalWalk
        (kDefAlgDet k) ∧
      ∀ x : {p : KDefAlgInput // KDefAlgStepValidFor k p},
        IsExplorationScheduleInSteps x.1.1 x.1.2 (minPrefixSteps (min (2 * k + 1) x.1.1.1) x.1)
          (kDefAlgDet k x) := by
  refine ⟨computableInPolyTime_subtype_of_option (poly_kDefAlgDetOpt k) fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨W, hW, _⟩ := kDefAlgDetOpt_isSome x.2
    simp [kDefAlgDet, hW]
  · obtain ⟨W, hW, hspec⟩ := kDefAlgDetOpt_isSome x.2
    simpa [kDefAlgDet, hW] using hspec

/-! ### 3. Main Theorems (Theorem 1.2 and Corollary 1.3) -/

/-- **Theorem 1.2** (`\label{th:k-def-exploration-alg}`, Section 1.1, p. 3 & Section 3.2, p. 11):
any `Δ`-temporally connected `k`-edge-deficient temporal graph `G` (`k > 0`) on `n` vertices of
lifetime at least `2 * τ(n, 2k, Δ) = 2 * ⌈36 k ln(12k)⌉ (Δ + n / (2k))` can be explored from
any vertex; moreover, an exploration schedule can be computed by a Las Vegas algorithm in expected
polynomial time (without knowing `Δ` or `k`), and deterministically in polynomial time for any
constant `k > 0`. -/
theorem k_def_exploration_alg :
    (∀ {V : Type*} [Fintype V] {Δ k : ℕ}, 0 < k →
      ∀ {G : TemporalGraph V}, G.IsDeltaTemporallyConnected Δ → G.IsKEdgeDeficient k →
        2 * tauBound (Fintype.card V) (2 * k) Δ ≤ (G.lifetime : ℝ) →
        ∀ v : V, G.CanExploreFrom v) ∧
    (∃ (coinLen : KDefAlgInput → ℕ)
       (trial : KDefAlgInput × List Bool → Option FinTemporalWalk)
       (pCoin : Polynomial ℕ)
       (alg : ProbAlg {p : KDefAlgInput // KDefAlgValid p} CoinStream FinTemporalWalk),
      ComputableInPolyTime encodeKDefAlgInput unaryUnit coinLen ∧
      (∀ x : {p : KDefAlgInput // KDefAlgValid p},
        coinLen x.1 ≤ pCoin.eval (encodeKDefAlgInput x.1).length) ∧
      (∀ (x : {p : KDefAlgInput // KDefAlgValid p}) (ω : CoinStream),
        IsExplorationSchedule x.1.1 x.1.2 (alg.out x ω)) ∧
      (∃ M : TM2ComputableInPolyTime
          (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool))
          (encodeOptionList encodeFinTemporalWalk) trial,
        ∀ x : {p : KDefAlgInput // KDefAlgValid p}, ∀ᵐ ω ∂coinStreamMeasure,
          ∃ r y, trial (x.1, extractCoinBits (ω r) (coinLen x.1)) = some y ∧
            (∀ j < r, trial (x.1, extractCoinBits (ω j) (coinLen x.1)) = none) ∧
            alg.out x ω = y ∧
            alg.time x ω = (r + 1) * M.time.eval (encodeProdList encodeKDefAlgInput
              (id : List Bool → List Bool)
              (x.1, List.replicate (coinLen x.1) false)).length) ∧
      RunsInExpectedPolyTime coinStreamMeasure
        (fun x : {p : KDefAlgInput // KDefAlgValid p} ↦ (encodeKDefAlgInput x.1).length)
        alg) ∧
    (∀ k : ℕ, 0 < k →
      ∃ alg : {p : KDefAlgInput // KDefAlgValidFor k p} → FinTemporalWalk,
        ComputableInPolyTime (encodeKDefAlgInput ∘ Subtype.val) encodeFinTemporalWalk alg ∧
        ∀ x : {p : KDefAlgInput // KDefAlgValidFor k p},
          IsExplorationSchedule x.1.1 x.1.2 (alg x)) := by
  refine ⟨fun hk _ hconn hdef hL v ↦ canExploreFrom_of_isKEdgeDeficient hk hconn hdef hL v,
    ?_, fun k _ ↦ ?_⟩
  · refine ⟨kDefAlgCoinLen, kDefAlgTrial, _,
      ⟨fun x ω ↦ kDefAlgLasVegas.out ⟨x.1, x.2.stepValid⟩ ω,
        fun x ω ↦ kDefAlgLasVegas.time ⟨x.1, x.2.stepValid⟩ ω⟩,
      kDefAlgLasVegas_correct.1, fun x ↦ kDefAlgCoinLen_le_poly x.1, ?_, ?_, ?_⟩
    · exact fun x ω ↦
        ((isExplorationScheduleInSteps_iff _ _ _ _).mp
          (kDefAlgLasVegas_correct.2.1 ⟨x.1, x.2.stepValid⟩ ω)).1
    · obtain ⟨M, hM⟩ := kDefAlgLasVegas_correct.2.2.1
      exact ⟨M, fun x ↦ hM ⟨x.1, x.2.stepValid⟩⟩
    · exact restrict_probAlg_expectedPolyTime (size := fun p ↦ (encodeKDefAlgInput p).length)
        (fun _ h ↦ KDefAlgValid.stepValid h) kDefAlgLasVegas_correct.2.2.2
  · refine ⟨fun x ↦ kDefAlgDet k ⟨x.1, x.2.stepValidFor⟩,
      poly_subtype_mono (fun _ h ↦ KDefAlgValidFor.stepValidFor h) (kDefAlgDet_correct k).1,
      fun x ↦ ((isExplorationScheduleInSteps_iff _ _ _ _).mp
        ((kDefAlgDet_correct k).2 ⟨x.1, x.2.stepValidFor⟩)).1⟩

/-- **Corollary 1.3** (`\label{cor:k-deficient-always-connected}`, Section 1.1, p. 3):
any always-connected `k`-edge-deficient temporal graph `G` (`k > 0`) on `n` vertices with at least
`alwaysConnectedStepThreshold n k = O(n k log k)` (and `O(n)` for fixed `k`) snapshots can be
explored from any vertex within `alwaysConnectedStepThreshold n k` steps; moreover, such a schedule
can be computed by a Las Vegas algorithm in expected polynomial time, and deterministically in
polynomial time for any constant `k > 0`. -/
theorem always_connected_k_def_exploration :
    ((fun p : ℕ × ℕ ↦ (alwaysConnectedStepThreshold p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ))) ∧
    (∀ k : ℕ, (fun n : ℕ ↦ (alwaysConnectedStepThreshold n k : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))) ∧
    (∀ {V : Type*} [Fintype V] {k : ℕ}, 0 < k →
      ∀ {G : TemporalGraph V}, G.IsAlwaysConnected → G.IsKEdgeDeficient k →
        alwaysConnectedStepThreshold (Fintype.card V) k ≤ G.lifetime →
        ∀ v : V, G.CanExploreInSteps v (alwaysConnectedStepThreshold (Fintype.card V) k)) ∧
    (∃ (coinLen : KDefAlgInput → ℕ)
       (trial : KDefAlgInput × List Bool → Option FinTemporalWalk)
       (pCoin : Polynomial ℕ)
       (alg : ProbAlg {p : KDefAlgInput // AlwaysConnKDefValid p} CoinStream FinTemporalWalk),
      ComputableInPolyTime encodeKDefAlgInput unaryUnit coinLen ∧
      (∀ x : {p : KDefAlgInput // AlwaysConnKDefValid p},
        coinLen x.1 ≤ pCoin.eval (encodeKDefAlgInput x.1).length) ∧
      (∀ (x : {p : KDefAlgInput // AlwaysConnKDefValid p}) (k : ℕ), 0 < k →
        x.1.1.2.IsKEdgeDeficient k → alwaysConnectedStepThreshold x.1.1.1 k ≤ x.1.1.2.lifetime →
        ∀ ω : CoinStream,
          IsExplorationScheduleInSteps x.1.1 x.1.2
            (alwaysConnectedStepThreshold x.1.1.1 k) (alg.out x ω)) ∧
      (∃ M : TM2ComputableInPolyTime
          (encodeProdList encodeKDefAlgInput (id : List Bool → List Bool))
          (encodeOptionList encodeFinTemporalWalk) trial,
        ∀ x : {p : KDefAlgInput // AlwaysConnKDefValid p}, ∀ᵐ ω ∂coinStreamMeasure,
          ∃ r y, trial (x.1, extractCoinBits (ω r) (coinLen x.1)) = some y ∧
            (∀ j < r, trial (x.1, extractCoinBits (ω j) (coinLen x.1)) = none) ∧
            alg.out x ω = y ∧
            alg.time x ω = (r + 1) * M.time.eval (encodeProdList encodeKDefAlgInput
              (id : List Bool → List Bool)
              (x.1, List.replicate (coinLen x.1) false)).length) ∧
      RunsInExpectedPolyTime coinStreamMeasure
        (fun x : {p : KDefAlgInput // AlwaysConnKDefValid p} ↦ (encodeKDefAlgInput x.1).length)
        alg) ∧
    (∀ k : ℕ, 0 < k →
      ∃ alg : {p : KDefAlgInput // AlwaysConnKDefValidFor k p} → FinTemporalWalk,
        ComputableInPolyTime (encodeKDefAlgInput ∘ Subtype.val) encodeFinTemporalWalk alg ∧
        ∀ x : {p : KDefAlgInput // AlwaysConnKDefValidFor k p},
          IsExplorationScheduleInSteps x.1.1 x.1.2
            (alwaysConnectedStepThreshold x.1.1.1 k) (alg x)) := by
  refine ⟨alwaysConnectedStepThreshold_isBigO, alwaysConnectedStepThreshold_fixed_k_isBigO,
    fun hk _ hconn hdef hL v ↦
      canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient hk hconn hdef hL v,
    ?_, fun k hk ↦ ?_⟩
  · exact ⟨kDefAlgCoinLen, kDefAlgTrial, _, alwaysConnectedLasVegas,
      alwaysConnectedLasVegas_correct.1, fun x ↦ kDefAlgCoinLen_le_poly x.1,
      alwaysConnectedLasVegas_correct.2.1, alwaysConnectedLasVegas_correct.2.2.1,
      alwaysConnectedLasVegas_correct.2.2.2⟩
  · refine ⟨fun x ↦ kDefAlgDet k ⟨x.1, x.2.stepValidFor⟩,
      poly_subtype_mono (fun _ h ↦ AlwaysConnKDefValidFor.stepValidFor h)
        (kDefAlgDet_correct k).1, fun x ↦ ?_⟩
    have hx := (alwaysConnKDefValidFor_iff k x.1).mp x.2
    rcases hx with ⟨_, hn1, hv, hA, hdef, hL⟩
    have hs := (kDefAlgDet_correct k).2 ⟨x.1, x.2.stepValidFor⟩
    have hconn : x.1.1.2.IsDeltaTemporallyConnected (x.1.1.1 - 1) := by
      simpa [Fintype.card_fin] using hA.isDeltaTemporallyConnected
    have hL' : 2 * (numEpochs (2 * k) *
        ((x.1.1.1 - 1) + (x.1.1.1 - 1) / (2 * k))) ≤ x.1.1.2.lifetime := by
      simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hL
    have hstep := minPrefixSteps_le_of_valid (p := x.1) (kBound := min (2 * k + 1) x.1.1.1)
      hv hk hconn hdef hL'
      (by by_cases h1 : x.1.1.1 = 1
          · exact Or.inl h1
          · exact Or.inr (lt_min (lt_of_le_of_lt (min_le_left (2 * k) (x.1.1.1 - 1)) (by omega))
              (lt_of_le_of_lt (min_le_right (2 * k) (x.1.1.1 - 1)) (by omega))))
    have hle : minPrefixSteps (min (2 * k + 1) x.1.1.1) x.1 ≤
        alwaysConnectedStepThreshold x.1.1.1 k := by
      simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep
    exact hs.mono hle

/-- Zero-edge-deficient (`k = 0`) specialization of Corollary 1.3 via monotonicity to `k = 1`:
any always-connected `0`-edge-deficient (i.e., static-backbone-containing) temporal graph on `n`
vertices with at least `alwaysConnectedStepThreshold n 1 = O(n)` snapshots can be explored in
`alwaysConnectedStepThreshold n 1` steps, and the corresponding schedule is computable
deterministically in polynomial time. -/
theorem always_connected_zero_edge_deficient_exploration :
    (∀ {V : Type*} [Fintype V] {G : TemporalGraph V}, G.IsAlwaysConnected →
      G.IsKEdgeDeficient 0 → alwaysConnectedStepThreshold (Fintype.card V) 1 ≤ G.lifetime →
      ∀ v : V, G.CanExploreInSteps v (alwaysConnectedStepThreshold (Fintype.card V) 1)) ∧
    (∃ alg : {p : KDefAlgInput //
        1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧ p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient 0 ∧
          alwaysConnectedStepThreshold p.1.1 1 ≤ p.1.2.lifetime} → FinTemporalWalk,
      ComputableInPolyTime (encodeKDefAlgInput ∘ Subtype.val) encodeFinTemporalWalk alg ∧
      ∀ x, IsExplorationScheduleInSteps x.1.1 x.1.2
        (alwaysConnectedStepThreshold x.1.1.1 1) (alg x)) := by
  have h1 := always_connected_k_def_exploration.{0}.2.2.2.2 1 Nat.one_pos
  rcases h1 with ⟨alg1, hpoly1, hspec1⟩
  have hcast : ∀ p : KDefAlgInput,
      (1 ≤ p.1.1 ∧ p.2 < p.1.1 ∧ p.1.2.IsAlwaysConnected ∧ p.1.2.IsKEdgeDeficient 0 ∧
        alwaysConnectedStepThreshold p.1.1 1 ≤ p.1.2.lifetime) →
      AlwaysConnKDefValidFor 1 p :=
    fun p ⟨hn, hv, hA, h0, hL⟩ ↦ (alwaysConnKDefValidFor_iff 1 p).mpr
      ⟨Nat.one_pos, hn, hv, hA, h0.mono (Nat.zero_le 1), hL⟩
  exact ⟨fun hA h0 hL v ↦
    canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient Nat.one_pos hA (h0.mono (Nat.zero_le 1))
      hL v,
    ⟨fun x ↦ alg1 ⟨x.1, hcast x.1 x.2⟩, poly_subtype_mono hcast hpoly1,
      fun x ↦ hspec1 ⟨x.1, hcast x.1 x.2⟩⟩⟩

/-! ### 4. Joint Non-Vacuity Algorithmic Witness on `Fin 3` -/

/-- Joint non-vacuity witness on `Fin 3`: an explicit time-varying, non-complete, always-connected,
`1`-edge-deficient (and not `0`-edge-deficient) temporal graph `(I, H)` on `Fin 3` simultaneously
satisfying all known-tree and unknown-tree validity predicates (`KnownSpanValidFor 1`,
`KDefAlgStepValidFor 1`, `KDefAlgValidFor 1`, `AlwaysConnKDefValidFor 1`) and executing all four
algorithms (`knownSpanDet 1`, `kDefAlgDet 1`, `knownSpanLasVegas`, `kDefAlgLasVegas`). -/
theorem exists_joint_nonvacuous_algorithmic_witness :
    ∃ (L : ℕ) (I : FinTemporalGraph) (H : FinStaticGraph) (v : ℕ)
      (hks : KnownSpanValidFor 1 ((I, H), v))
      (hkd : KDefAlgStepValidFor 1 (I, v)),
      3 ≤ L ∧ I.1 = 3 ∧ I.2.lifetime = L ∧ H.1 = 3 ∧ v = 0 ∧
      KDefAlgValidFor 1 (I, v) ∧ AlwaysConnKDefValidFor 1 (I, v) ∧
      (∀ t : Fin I.2.lifetime, I.2.snapshot t ≠ ⊤) ∧
      (∃ t₁ t₂ : Fin I.2.lifetime, I.2.snapshot t₁ ≠ I.2.snapshot t₂) ∧
      ¬ I.2.IsKEdgeDeficient 0 ∧
      IsExplorationSchedule I v (knownSpanDet 1 ⟨((I, H), v), hks⟩) ∧
      IsExplorationScheduleInSteps I v (alwaysConnectedStepThreshold 3 1)
        (kDefAlgDet 1 ⟨(I, v), hkd⟩) ∧
      (∀ ω : CoinStream,
        IsExplorationSchedule I v
          (knownSpanLasVegas.out ⟨((I, H), v), hks.knownSpanValid⟩ ω)) ∧
      (∀ ω : CoinStream,
        IsExplorationScheduleInSteps I v (alwaysConnectedStepThreshold 3 1)
          (kDefAlgLasVegas.out ⟨(I, v), hkd.stepValid⟩ ω)) := by
  let L : ℕ := max 3 (max ⌈tauBound 3 1 2⌉₊ (max ⌈2 * tauBound 3 2 2⌉₊
    (alwaysConnectedAlgThreshold 3 1)))
  have hL3 : 3 ≤ L := le_max_left _ _; have hL2 : 2 ≤ L := by omega
  have htau1 : tauBound 3 1 2 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have htau2 : 2 * tauBound 3 2 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have halg : alwaysConnectedAlgThreshold 3 1 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hstep : alwaysConnectedStepThreshold 3 1 ≤ L :=
    (alwaysConnectedStepThreshold_le_algThreshold Nat.one_pos).trans halg
  let I : FinTemporalGraph := ⟨3, alternatingTriangleGraph L⟩
  let T := alternatingTriangleTree hL2
  let H : FinStaticGraph := ⟨3, T.toSimpleGraph⟩
  have hconnA := isAlwaysConnected_alternatingTriangleGraph L
  have hconn2 := isDeltaTemporallyConnected_alternatingTriangleGraph L
  have hdef1 := isKEdgeDeficient_one_alternatingTriangleGraph hL2
  have hks : KnownSpanValidFor 1 ((I, H), 0) := by
    rw [knownSpanValidFor_iff]
    refine ⟨Nat.one_pos, by dsimp only [I]; omega, by dsimp only [I]; omega, rfl,
      fun u v hadj ↦ ?_, T.isTree, 2, hconn2, ?_⟩
    · rw [decodeBitMatrixGraph_staticGraphBits H] at hadj; exact T.le hadj
    · rw [decodeBitMatrixGraph_staticGraphBits H]
      change tauBound 3 1 2 ≤
        ((alternatingTriangleGraph L).kDeficientSnapshotCount 1 T.toSimpleGraph : ℝ)
      rw [kDeficientSnapshotCount_alternatingTriangleTree hL2]; exact htau1
  have hkdv : KDefAlgValidFor 1 (I, 0) :=
    (kDefAlgValidFor_iff 1 (I, 0)).mpr
      ⟨Nat.one_pos, by dsimp only [I]; omega, by dsimp only [I]; omega, 2, hconn2, hdef1, htau2⟩
  have hkd : KDefAlgStepValidFor 1 (I, 0) := hkdv.stepValidFor
  have hka : AlwaysConnKDefValidFor 1 (I, 0) :=
    (alwaysConnKDefValidFor_iff 1 (I, 0)).mpr
      ⟨Nat.one_pos, by dsimp only [I]; omega, by dsimp only [I]; omega, hconnA, hdef1, hstep⟩
  have hkDet : IsExplorationScheduleInSteps I 0 (alwaysConnectedStepThreshold 3 1)
      (kDefAlgDet 1 ⟨(I, 0), hkd⟩) := by
    have h1 := (kDefAlgDet_correct 1).2 ⟨(I, 0), hkd⟩
    have hle : minPrefixSteps (min (2 * 1 + 1) I.1) (I, 0) ≤ alwaysConnectedStepThreshold 3 1 := by
      have hL' : 2 * (numEpochs 2 * ((I.1 - 1) + (I.1 - 1) / 2)) ≤ I.2.lifetime := by
        dsimp only [I]
        simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep
      have hstep0 := minPrefixSteps_le_of_valid (p := (I, 0)) (kBound := min (2 * 1 + 1) I.1)
        (Δ := 2) (k := 1) (by decide) Nat.one_pos hconn2 hdef1 hL'
        (Or.inr (by dsimp only [I]; decide))
      simpa [I, alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep0
    exact h1.mono hle
  have hkLV : ∀ ω : CoinStream,
      IsExplorationScheduleInSteps I 0 (alwaysConnectedStepThreshold 3 1)
        (kDefAlgLasVegas.out ⟨(I, 0), hkd.stepValid⟩ ω) := fun ω ↦ by
    have h1 := kDefAlgLasVegas_correct.2.1 ⟨(I, 0), hkd.stepValid⟩ ω
    have hL' : 2 * (numEpochs 2 * ((I.1 - 1) + (I.1 - 1) / 2)) ≤ I.2.lifetime := by
      dsimp only [I]
      simpa [alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep
    have hstep0 := minPrefixSteps_le_of_valid (p := (I, 0)) (kBound := I.1) (Δ := 2) (k := 1)
      (by decide) Nat.one_pos hconn2 hdef1 hL'
      (Or.inr (by dsimp only [I]; decide))
    have hle : minPrefixSteps I.1 (I, 0) ≤ alwaysConnectedStepThreshold 3 1 := by
      simpa [I, alwaysConnectedStepThreshold_def, Nat.mul_assoc] using hstep0
    exact h1.mono hle
  refine ⟨L, I, H, 0, hks, hkd, hL3, rfl, rfl, rfl, rfl, hkdv, hka,
    fun t ↦ alternatingTriangleGraph_snapshot_ne_top t,
    ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hL2⟩, ⟨1, Nat.lt_of_lt_of_le (by decide) hL2⟩,
      alternatingTriangleGraph_snapshot_zero_ne_one hL2⟩,
    not_isKEdgeDeficient_zero_alternatingTriangleGraph hL3,
    (knownSpanDet_correct 1).2 ⟨((I, H), 0), hks⟩,
    hkDet,
    fun ω ↦ knownSpanLasVegas_correct.2.1 ⟨((I, H), 0), hks.knownSpanValid⟩ ω,
    hkLV⟩

end Papers.arxiv_2605_15833
