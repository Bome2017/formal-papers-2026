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

public import Papers.arxiv_2605_15833.TupleEnumPolyTime
public import Papers.arxiv_2605_15833.WalkConcatPolyTime

import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Exploration When a Spanning Tree Is Given

This module formalizes Section 3.1 of Ivan Lahtin and
Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"*
(`arXiv:2605.15833v1`), together with reusable guarded `FinTemporalWalk` and subtype
`ComputableInPolyTime` wrappers and the core roundabout-simulation/assembly engine, proved under
standard Lean axioms.

## Main declarations

* `KnownSpanInput`, `encodeKnownSpanInput`, `IsExplorationSchedule`,
  `IsExplorationScheduleInSteps`, `KnownSpanValid`, and `KnownSpanValidFor`: canonical encodings,
  schedule specifications, and validity predicates for known-tree temporal exploration.
* `computableInPolyTime_option_mkFinTemporalWalk`, `computableInPolyTime_subtype_of_option`,
  `allWindowsConnectedBool_minDelta_of_le`, and `computableInPolyTime_kDefSnapCount_of`:
  reusable polynomial-time builders for `Option FinTemporalWalk` and subtype algorithms.
* `knownSpanCore_assemble`, `knownSpanCore_prob`, and `knownSpanCore_det`: core soundness, `1/24`
  coin-sampling lower bound, and `(6 * k') ^ ρ'` deterministic tuple enumeration results.
* `knownSpanLasVegas`, `knownSpanLasVegas_correct`, `knownSpanDet`, `knownSpanDet_correct`, and
  `known_span_exploration`: Las Vegas expected-polynomial-time algorithm (for arbitrary unknown
  `Δ, k`) and fixed-`k` deterministic polynomial-time algorithm for Lemma 3.1.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{subsec:efficient-given-tree}`,
  lines 546–595): `\label{lem:known-span-exploration}`.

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

private lemma flatMap_finRange_succ {β : Type*} (m : ℕ) (g : Fin (m + 1) → List β) :
    (List.finRange (m + 1)).flatMap g = g 0 ++ (List.finRange m).flatMap (fun k ↦ g k.succ) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

/-! ### 1. Input Types, Exploration Specifications, and General Poly-Time Plumbing -/

/-- Input type `((I, H), v)` for known-spanning-tree exploration. -/
abbrev KnownSpanInput : Type := (FinTemporalGraph × FinStaticGraph) × ℕ

/-- Alphabet for `encodeKnownSpanInput`. -/
abbrev KnownSpanInputAlphabet : Type := (((Unit ⊕ Unit) ⊕ Bool) ⊕ (Unit ⊕ Bool)) ⊕ Unit

/-- Canonical finite-alphabet encoding of `KnownSpanInput`. -/
noncomputable def encodeKnownSpanInput : KnownSpanInput → List KnownSpanInputAlphabet :=
  encodeProdList (encodeProdList encodeFinTemporalGraph encodeFinStaticGraph) unaryUnit

theorem encodeKnownSpanInput_def (p : KnownSpanInput) :
    encodeKnownSpanInput p =
      encodeProdList (encodeProdList encodeFinTemporalGraph encodeFinStaticGraph) unaryUnit p := by
  rfl

/-- `encodeKnownSpanInput` is injective. -/
theorem encodeKnownSpanInput_injective : Function.Injective encodeKnownSpanInput :=
  encodeProdList_injective
    (encodeProdList_injective encodeFinTemporalGraph_injective encodeFinStaticGraph_injective)
    unaryUnit_injective

/-- Predicate stating that `W : FinTemporalWalk` is an exploration walk of `I` starting from
vertex `v`. -/
def IsExplorationSchedule (I : FinTemporalGraph) (v : ℕ) (W : FinTemporalWalk) : Prop :=
  W.1 = I ∧ W.2.1.1 = v ∧ W.2.2.2.visitedSet = Set.univ

theorem isExplorationSchedule_iff (I : FinTemporalGraph) (v : ℕ) (W : FinTemporalWalk) :
    IsExplorationSchedule I v W ↔ W.1 = I ∧ W.2.1.1 = v ∧ W.2.2.2.visitedSet = Set.univ := by
  rfl

/-- Predicate stating that `W` is an exploration schedule of `I` from `v` of length at most
`ℓ`. -/
def IsExplorationScheduleInSteps (I : FinTemporalGraph) (v ℓ : ℕ) (W : FinTemporalWalk) : Prop :=
  IsExplorationSchedule I v W ∧ W.2.2.2.length ≤ ℓ

theorem isExplorationScheduleInSteps_iff (I : FinTemporalGraph) (v ℓ : ℕ)
    (W : FinTemporalWalk) :
    IsExplorationScheduleInSteps I v ℓ W ↔
      IsExplorationSchedule I v W ∧ W.2.2.2.length ≤ ℓ := by rfl

theorem IsExplorationScheduleInSteps.mono {I : FinTemporalGraph} {v ℓ₁ ℓ₂ : ℕ}
    {W : FinTemporalWalk} (hW : IsExplorationScheduleInSteps I v ℓ₁ W) (hle : ℓ₁ ≤ ℓ₂) :
    IsExplorationScheduleInSteps I v ℓ₂ W :=
  ⟨hW.1, hW.2.trans hle⟩

/-- Every exploration schedule starting at `⟨v, hv⟩` witnesses `I.2.CanExploreFrom ⟨v, hv⟩`. -/
theorem IsExplorationSchedule.canExploreFrom {I : FinTemporalGraph} {v : ℕ}
    {W : FinTemporalWalk} (hW : IsExplorationSchedule I v W) (hv : v < I.1) :
    I.2.CanExploreFrom ⟨v, hv⟩ := by
  rcases W with ⟨I', v', u', p⟩
  rcases hW with ⟨rfl, hv', hvis⟩
  have h : I'.2.CanExploreFrom v' := (I'.2.canExploreFrom_iff v').mpr ⟨u', p, hvis⟩
  rwa [show v' = ⟨v, hv⟩ from Fin.ext hv'] at h

/-- Every `ℓ`-step exploration schedule starting at `⟨v, hv⟩` witnesses
`I.2.CanExploreInSteps ⟨v, hv⟩ ℓ`. -/
theorem IsExplorationScheduleInSteps.canExploreInSteps {I : FinTemporalGraph} {v ℓ : ℕ}
    {W : FinTemporalWalk} (hW : IsExplorationScheduleInSteps I v ℓ W) (hv : v < I.1) :
    I.2.CanExploreInSteps ⟨v, hv⟩ ℓ := by
  rcases W with ⟨I', v', u', p⟩
  rcases hW with ⟨⟨rfl, hv', hvis⟩, hlen⟩
  have h : I'.2.CanExploreInSteps v' ℓ := (I'.2.canExploreInSteps_iff v' ℓ).mpr ⟨u', p, hlen, hvis⟩
  rwa [show v' = ⟨v, hv⟩ from Fin.ext hv'] at h

/-- Validity predicate for Lemma 3.1 when `(Δ, k)` are existential (unknown to the algorithm). -/
def KnownSpanValid (p : KnownSpanInput) : Prop :=
  1 ≤ p.1.1.1 ∧ p.2 < p.1.1.1 ∧ p.1.2.1 = p.1.1.1 ∧
    (∀ u v : Fin p.1.1.1,
      (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)).Adj u v →
        p.1.1.2.underlyingGraph.Adj u v) ∧
    p.1.2.2.IsTree ∧
    ∃ Δ k : ℕ, 0 < k ∧ p.1.1.2.IsDeltaTemporallyConnected Δ ∧
      tauBound p.1.1.1 k Δ ≤
        (p.1.1.2.kDeficientSnapshotCount k
          (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)) : ℝ)

theorem knownSpanValid_iff (p : KnownSpanInput) :
    KnownSpanValid p ↔
      1 ≤ p.1.1.1 ∧ p.2 < p.1.1.1 ∧ p.1.2.1 = p.1.1.1 ∧
        (∀ u v : Fin p.1.1.1,
          (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)).Adj u v →
            p.1.1.2.underlyingGraph.Adj u v) ∧
        p.1.2.2.IsTree ∧
        ∃ Δ k : ℕ, 0 < k ∧ p.1.1.2.IsDeltaTemporallyConnected Δ ∧
          tauBound p.1.1.1 k Δ ≤
            (p.1.1.2.kDeficientSnapshotCount k
              (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)) : ℝ) := by rfl

/-- Validity predicate for Lemma 3.1 when `k > 0` is a fixed constant (`Δ` existential). -/
def KnownSpanValidFor (k : ℕ) (p : KnownSpanInput) : Prop :=
  0 < k ∧ 1 ≤ p.1.1.1 ∧ p.2 < p.1.1.1 ∧ p.1.2.1 = p.1.1.1 ∧
    (∀ u v : Fin p.1.1.1,
      (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)).Adj u v →
        p.1.1.2.underlyingGraph.Adj u v) ∧
    p.1.2.2.IsTree ∧
    ∃ Δ : ℕ, p.1.1.2.IsDeltaTemporallyConnected Δ ∧
      tauBound p.1.1.1 k Δ ≤
        (p.1.1.2.kDeficientSnapshotCount k
          (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)) : ℝ)

theorem knownSpanValidFor_iff (k : ℕ) (p : KnownSpanInput) :
    KnownSpanValidFor k p ↔
      0 < k ∧ 1 ≤ p.1.1.1 ∧ p.2 < p.1.1.1 ∧ p.1.2.1 = p.1.1.1 ∧
        (∀ u v : Fin p.1.1.1,
          (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)).Adj u v →
            p.1.1.2.underlyingGraph.Adj u v) ∧
        p.1.2.2.IsTree ∧
        ∃ Δ : ℕ, p.1.1.2.IsDeltaTemporallyConnected Δ ∧
          tauBound p.1.1.1 k Δ ≤
            (p.1.1.2.kDeficientSnapshotCount k
              (decodeBitMatrixGraph p.1.1.1 (staticGraphBits p.1.2)) : ℝ) := by rfl

/-- Equivalence showing `KnownSpanValid` matches the spanning-tree hypothesis on `H` when
`H.1 = I.1`. -/
theorem knownSpanValid_iff_spanningTree (I : FinTemporalGraph)
    (T : I.2.underlyingGraph.SpanningTree) (v : ℕ) :
    KnownSpanValid ((I, ⟨I.1, T.toSimpleGraph⟩), v) ↔
      1 ≤ I.1 ∧ v < I.1 ∧ ∃ Δ k : ℕ, 0 < k ∧ I.2.IsDeltaTemporallyConnected Δ ∧
        tauBound I.1 k Δ ≤ (I.2.kDeficientSnapshotCount k T.toSimpleGraph : ℝ) := by
  rw [KnownSpanValid]; dsimp only
  rw [decodeBitMatrixGraph_staticGraphBits ⟨I.1, T.toSimpleGraph⟩]
  simp only [T.isTree, true_and]
  exact ⟨fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ h ↦ T.le h, h3⟩⟩

/-- Any instance valid for fixed `k` is also in `KnownSpanValid`. -/
theorem KnownSpanValidFor.knownSpanValid {k : ℕ} {p : KnownSpanInput}
    (hp : KnownSpanValidFor k p) : KnownSpanValid p :=
  ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    let ⟨Δ, hΔ⟩ := hp.2.2.2.2.2.2; ⟨Δ, k, hp.1, hΔ⟩⟩

private def dummyFinWalk : FinTemporalWalk :=
  ⟨⟨1, ⟨0, fun i ↦ Fin.elim0 i⟩⟩, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩,
    TemporalGraph.TemporalWalk.nil (⟨0, fun i ↦ Fin.elim0 i⟩ : TemporalGraph (Fin 1))
      ⟨0, Nat.zero_lt_one⟩⟩

private def dummyFinGraph : FinTemporalGraph := dummyFinWalk.1

private lemma walkVertexBits_dummy :
    walkVertexBits dummyFinGraph.1 dummyFinWalk.2.2.2.length dummyFinWalk.2.2.2.vertices =
      [false] := by
  change walkVertexBits 1 0 (fun _ : Fin 1 ↦ (0 : Fin 1)) = [false]
  rw [walkVertexBits_eq_flatMap_natCellEncode, flatMap_finRange_succ]
  simp [natCellEncode_def]

private lemma walkTimeBits_dummy :
    walkTimeBits dummyFinGraph.2.lifetime dummyFinWalk.2.2.2.length dummyFinWalk.2.2.2.times =
      [] := by
  let G₀ : TemporalGraph (Fin 1) := ⟨0, fun i ↦ Fin.elim0 i⟩
  let p₀ := TemporalGraph.TemporalWalk.nil G₀ ⟨0, Nat.zero_lt_one⟩
  have h : walkTimeBits 0 p₀.length p₀.times = [] := by
    rw [walkTimeBits_eq_flatMap_natCellEncode]
    change (List.finRange 0).flatMap (fun k ↦ natCellEncode 0 (p₀.times k).1) = []
    rfl
  exact h

/-- Guarded polynomial-time builder for functions `α → Option FinTemporalWalk` whose `some` branch
exposes polynomial-time computable walk components. -/
theorem computableInPolyTime_option_mkFinTemporalWalk {α αΓ : Type} {ea : α → List αΓ}
    {f : α → Option FinTemporalWalk} {fCond : α → Bool} {fI : α → FinTemporalGraph}
    {fv fu flen : α → ℕ} {fverts ftimes : α → List Bool}
    (hCond : ComputableInPolyTime ea encodeBool fCond)
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hv : ComputableInPolyTime ea unaryUnit fv) (hu : ComputableInPolyTime ea unaryUnit fu)
    (hlen : ComputableInPolyTime ea unaryUnit flen)
    (hverts : ComputableInPolyTime ea (id : List Bool → List Bool) fverts)
    (htimes : ComputableInPolyTime ea (id : List Bool → List Bool) ftimes)
    (hf_some : ∀ x, fCond x = true →
      ∃ (hv_lt : fv x < (fI x).1) (hu_lt : fu x < (fI x).1)
        (p : (fI x).2.TemporalWalk ⟨fv x, hv_lt⟩ ⟨fu x, hu_lt⟩),
        f x = some ⟨fI x, ⟨fv x, hv_lt⟩, ⟨fu x, hu_lt⟩, p⟩ ∧
        p.length = flen x ∧
        walkVertexBits (fI x).1 p.length p.vertices = fverts x ∧
        walkTimeBits (fI x).2.lifetime p.length p.times = ftimes x)
    (hf_none : ∀ x, fCond x = false → f x = none) :
    ComputableInPolyTime ea (encodeOptionList encodeFinTemporalWalk) f := by
  have : Finite αΓ := finite_of_poly hCond
  let g : α → FinTemporalWalk := fun x ↦ (f x).getD dummyFinWalk
  have hg_some : ∀ {x} {W : FinTemporalWalk}, f x = some W → g x = W := fun h ↦ by simp [g, h]
  have hg_none : ∀ {x}, f x = none → g x = dummyFinWalk := fun h ↦ by simp [g, h]
  have hg : ComputableInPolyTime ea encodeFinTemporalWalk g := by
    refine computableInPolyTime_mkFinTemporalWalk
      (ComputableInPolyTime.ite hCond hI (pconst ea encodeFinTemporalGraph dummyFinGraph))
      (ComputableInPolyTime.ite hCond hv (pconst ea unaryUnit 0))
      (ComputableInPolyTime.ite hCond hu (pconst ea unaryUnit 0))
      (ComputableInPolyTime.ite hCond hlen (pconst ea unaryUnit 0))
      (ComputableInPolyTime.ite hCond hverts (pconst ea PBool [false]))
      (ComputableInPolyTime.ite hCond htimes (pconst ea PBool []))
      (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, _⟩; rw [hg_some hfx]; simp [hc]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]; simp [hcf]; rfl
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, _⟩; rw [hg_some hfx]; simp [hc]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]; simp [hcf]; rfl
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, _⟩; rw [hg_some hfx]; simp [hc]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]; simp [hcf]; rfl
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, hlp, _⟩; rw [hg_some hfx]; simp [hc, hlp]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]; simp [hcf]; rfl
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, _, hvp, _⟩; rw [hg_some hfx]; simp [hc, hvp]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact walkVertexBits_dummy
    · by_cases hc : fCond x = true
      · rcases hf_some x hc with ⟨_, _, _, hfx, _, _, htp⟩; rw [hg_some hfx]; simp [hc, htp]
      · have hcf := Bool.eq_false_iff.mpr hc; rw [hg_none (hf_none x hcf)]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact walkTimeBits_dummy
  refine (ComputableInPolyTime.ite hCond (computableInPolyTime_option_some hg)
    (pconst ea (encodeOptionList encodeFinTemporalWalk) none)).of_eq fun x ↦ ?_
  by_cases hc : fCond x = true
  · rcases hf_some x hc with ⟨_, _, _, hfx, _⟩; simp [hc, hg_some hfx, hfx]
  · have hcf := Bool.eq_false_iff.mpr hc; simp [hcf, hf_none x hcf]

/-- Cast helper for discharging the `hf_some` obligation of
`computableInPolyTime_option_mkFinTemporalWalk` when `v` or `u` is equal (not defeq) to `v₀, u₀`. -/
theorem computableInPolyTime_option_mkFinTemporalWalk_branch {I : FinTemporalGraph}
    {v₀ u₀ v u : ℕ} (hv₀ : v₀ < I.1) (hu₀ : u₀ < I.1)
    (p₀ : I.2.TemporalWalk ⟨v₀, hv₀⟩ ⟨u₀, hu₀⟩) (hveq : v = v₀) (hueq : u = u₀)
    {f : Option FinTemporalWalk} (hf : f = some ⟨I, ⟨v₀, hv₀⟩, ⟨u₀, hu₀⟩, p₀⟩)
    {flen : ℕ} (hlen : p₀.length = flen) {fverts ftimes : List Bool}
    (hverts : walkVertexBits I.1 p₀.length p₀.vertices = fverts)
    (htimes : walkTimeBits I.2.lifetime p₀.length p₀.times = ftimes) :
    ∃ (hv : v < I.1) (hu : u < I.1) (p : I.2.TemporalWalk ⟨v, hv⟩ ⟨u, hu⟩),
      f = some ⟨I, ⟨v, hv⟩, ⟨u, hu⟩, p⟩ ∧ p.length = flen ∧
        walkVertexBits I.1 p.length p.vertices = fverts ∧
        walkTimeBits I.2.lifetime p.length p.times = ftimes := by
  subst hveq hueq
  exact ⟨hv₀, hu₀, p₀, hf, hlen, hverts, htimes⟩

/-- Lift a deterministic polynomial-time `Option`-valued algorithm that always succeeds on
`Valid` inputs to a polynomial-time algorithm on `{x : α // Valid x}`. -/
theorem computableInPolyTime_subtype_of_option {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {Valid : α → Prop}
    {g : α → Option β} (hg : ComputableInPolyTime ea (encodeOptionList eb) g)
    {f : {x : α // Valid x} → β} (hf : ∀ x : {x : α // Valid x}, g x.1 = some (f x)) :
    ComputableInPolyTime (ea ∘ Subtype.val) eb f := by
  have hg_raw : ComputableInPolyTime ea (id : List (Bool ⊕ βΓ) → List (Bool ⊕ βΓ))
      (fun x ↦ encodeOptionList eb (g x)) := by
    rcases computableInPolyTime_iff.mp hg with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨⟨M.toTM2ComputableAux, M.time, M.outputsFun⟩⟩
  have hcomp := hg_raw.comp (computableInPolyTime_filterMap (projInr : Bool ⊕ βΓ → Option βΓ))
  rcases computableInPolyTime_iff.mp hcomp with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨⟨M.toTM2ComputableAux, M.time, fun x ↦ ?_⟩⟩
  have heq : (encodeOptionList eb (g x.1)).filterMap projInr = eb (f x) := by
    rw [hf x, encodeOptionList_some]
    simpa using filterMap_projInr_append [true] (eb (f x))
  have hM := M.outputsFun x.1
  change TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun ((ea ∘ Subtype.val) x))
    (some (List.map M.outputAlphabet.invFun (eb (f x))))
    (Polynomial.eval ((ea ∘ Subtype.val) x).length M.time)
  rwa [← heq]

/-- Trivial single-vertex condition `I.1 = 1 ∧ v < I.1`. -/
def isOneVertValid (I : FinTemporalGraph) (v : ℕ) : Bool :=
  decide (I.1 = 1) && decide (v < I.1)

theorem isOneVertValid_def (I : FinTemporalGraph) (v : ℕ) :
    isOneVertValid I v = (decide (I.1 = 1) && decide (v < I.1)) := by rfl

@[simp] theorem isOneVertValid_eq_true_iff (I : FinTemporalGraph) (v : ℕ) :
    isOneVertValid I v = true ↔ I.1 = 1 ∧ v < I.1 := by
  rw [isOneVertValid_def, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- Trivial zero-step exploration walk on a 1-vertex temporal graph. -/
def oneVertWalk (I : FinTemporalGraph) (v : ℕ) (hv : v < I.1) : FinTemporalWalk :=
  ⟨I, ⟨v, hv⟩, ⟨v, hv⟩, TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩⟩

/-- Component and exploration-schedule properties of `oneVertWalk`. -/
theorem oneVertWalk_spec {I : FinTemporalGraph} {v : ℕ} (h1 : I.1 = 1) (hv : v < I.1) :
    let p := TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩
    oneVertWalk I v hv = ⟨I, ⟨v, hv⟩, ⟨v, hv⟩, p⟩ ∧
      IsExplorationScheduleInSteps I v 0 (oneVertWalk I v hv) ∧
      p.length = 0 ∧
      walkVertexBits I.1 p.length p.vertices = natCellEncode I.1 v ∧
      walkTimeBits I.2.lifetime p.length p.times = [] := by
  have hvis : (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).visitedSet = Set.univ := by
    ext x; simp only [TemporalGraph.TemporalWalk.nil_visitedSet, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    exact Fin.ext (by omega)
  have hvb : walkVertexBits I.1 (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).length
      (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).vertices = natCellEncode I.1 v := by
    rw [walkVertexBits_eq_flatMap_natCellEncode]
    exact (flatMap_finRange_succ 0 _).trans (by
      rw [List.finRange_zero, List.flatMap_nil, List.append_nil]
      exact congrArg (natCellEncode I.1 ∘ Fin.val)
        (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).start_eq)
  have htb : walkTimeBits I.2.lifetime (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).length
      (TemporalGraph.TemporalWalk.nil I.2 ⟨v, hv⟩).times = [] := by
    rw [walkTimeBits_eq_flatMap_natCellEncode]
    change (List.finRange 0).flatMap _ = []
    rfl
  exact ⟨rfl, ⟨⟨rfl, rfl, hvis⟩, le_rfl⟩, rfl, hvb, htb⟩

/-! ### 2. Reusable Subroutines (`allWindowsConnectedBool_minDelta_of_le`, `kDefSnapCount`) -/

/-- Whenever `minDelta I ≤ I.2.lifetime`, `allWindowsConnectedBool I (minDelta I) = true`. -/
theorem allWindowsConnectedBool_minDelta_of_le {I : FinTemporalGraph}
    (h : minDelta I ≤ I.2.lifetime) :
    allWindowsConnectedBool I (minDelta I) = true := by
  by_contra hfalse
  have hex : ∃ d < I.2.lifetime + 1, allWindowsConnectedBool I d = true := by
    by_contra! hall
    have heq := firstTrueLt_eq_of_forall_false fun d hd ↦ Bool.eq_false_iff.mpr (hall d hd)
    rw [← minDelta_def] at heq; omega
  exact hfalse (minDelta_def I ▸ (firstTrueLt_spec hex).2.1)

/-- Polynomial-time count of snapshots of `I` that are `k`-edge-deficient with respect to
`decodeBitMatrixGraph I.1 treeBits`. -/
noncomputable def kDefSnapCount (I : FinTemporalGraph) (treeBits : List Bool) (k : ℕ) : ℕ :=
  ((List.range I.2.lifetime).filter fun t ↦ isKEdgeDeficientSnapBool I.1 treeBits I t k).length

theorem kDefSnapCount_def (I : FinTemporalGraph) (treeBits : List Bool) (k : ℕ) :
    kDefSnapCount I treeBits k =
      ((List.range I.2.lifetime).filter fun t ↦
        isKEdgeDeficientSnapBool I.1 treeBits I t k).length := by rfl

/-- Exact equality between `kDefSnapCount` and `TemporalGraph.kDeficientSnapshotCount`. -/
theorem kDefSnapCount_eq_kDeficientSnapshotCount (I : FinTemporalGraph) (treeBits : List Bool)
    (k : ℕ) :
    kDefSnapCount I treeBits k =
      I.2.kDeficientSnapshotCount k (decodeBitMatrixGraph I.1 treeBits) := by
  classical
  rcases I with ⟨n, G⟩
  rw [TemporalGraph.kDeficientSnapshotCount_def, kDefSnapCount_def]
  let A := (Finset.range G.lifetime).filter fun t ↦
    isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ t k = true
  have hlen : ((List.range G.lifetime).filter fun t ↦
      isKEdgeDeficientSnapBool n treeBits ⟨n, G⟩ t k).length = A.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext t; simp [A]
  rw [hlen]
  refine Finset.card_bij (fun t ht ↦ ⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩)
    (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun x hx ↦ ?_)
  · rw [TemporalGraph.mem_kDeficientSnapshotSet_iff, ← isKEdgeDeficientSnapBool_eq_true_iff]
    exact (Finset.mem_filter.mp ht).2
  · rw [TemporalGraph.mem_kDeficientSnapshotSet_iff, ← isKEdgeDeficientSnapBool_eq_true_iff] at hx
    exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.2, hx⟩, rfl⟩

/-- Parameterized polynomial-time combinator for `kDefSnapCount`. -/
theorem computableInPolyTime_kDefSnapCount_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fk : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ kDefSnapCount (fI x) (ftree x) (fk x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  exact hL.count_lt <| computableInPolyTime_isKEdgeDeficientSnapBool_of
    (pfst.comp hn) (pfst.comp htree) (pfst.comp hI) psnd (pfst.comp hk)

/-- Monotonicity of `halvingSteps`. -/
theorem halvingSteps_mono : Monotone halvingSteps := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases ha : 0 < a
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [halvingSteps_of_pos ha, halvingSteps_of_pos hb]
      exact Nat.succ_le_succ
        (ih (b / 2) (Nat.div_lt_self hb (by omega)) (Nat.div_le_div_right hab))
    · rw [show a = 0 by omega, halvingSteps_zero]; exact Nat.zero_le _

/-- Constant upper bound `(6 * k') ^ goodEpochRatio k' ≤ (6 * k) ^ (18 * k * halvingSteps (6 * k))`
for all `0 < k' ≤ k`. -/
theorem pow_goodEpochRatio_le_const {k' k : ℕ} (hk' : 0 < k') (hk : k' ≤ k) :
    (6 * k') ^ (goodEpochRatio k') ≤ (6 * k) ^ (18 * k * halvingSteps (6 * k)) := by
  have h1 : 6 * k' ≤ 6 * k := Nat.mul_le_mul_left 6 hk
  have h2 : 1 ≤ 6 * k := by omega
  have hρ1 : goodEpochRatio k' ≤ 18 * k' * halvingSteps (6 * k') :=
    (goodEpochRatio_le_numEpochs hk').trans (numEpochs_le_mul_halvingSteps hk')
  have hρ2 : 18 * k' * halvingSteps (6 * k') ≤ 18 * k * halvingSteps (6 * k) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 18 hk) (halvingSteps_mono h1)
  exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right h2 (hρ1.trans hρ2))

/-- Polynomial upper bound on `goodEpochRatio r` in terms of `r`. -/
theorem goodEpochRatio_le_quad (r : ℕ) : goodEpochRatio r ≤ 108 * r * r + 1 := by
  rw [goodEpochRatio_def]
  have h1 := firstTrueLt_le (18 * r * halvingSteps (6 * r) + 1) (isGoodRatioBool r)
  have h2 : halvingSteps (6 * r) ≤ 6 * r := halvingSteps_le (6 * r)
  have h3 : 18 * r * halvingSteps (6 * r) ≤ 18 * r * (6 * r) := Nat.mul_le_mul_left _ h2
  nlinarith

/-- Any `Δ`-temporally connected temporal graph on `n ≥ 2` vertices has `0 < Δ`. -/
theorem delta_pos_of_two_le_of_isDeltaConn {n Δ : ℕ} (hn : 2 ≤ n)
    {G : TemporalGraph (Fin n)} (hconn : G.IsDeltaTemporallyConnected Δ) : 0 < Δ := by
  by_contra h0
  have hΔ0 : Δ = 0 := by omega
  subst hΔ0
  obtain ⟨p⟩ := ((TemporalGraph.isTemporallyConnected_iff _).mp
    (hconn.window 0 (Nat.zero_le _))) ⟨0, by omega⟩ ⟨1, by omega⟩
  have hp0 : p.length = 0 := by
    have hlen := p.length_le_lifetime; rw [TemporalGraph.window_lifetime] at hlen; omega
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    have hl : (0 : Fin (p.length + 1)) = Fin.last p.length := by ext; simp [hp0]
    rw [← p.start_eq, hl, p.end_eq]
  have hval := congrArg Fin.val h01; dsimp at hval; omega

/-! ### 3. Core Known-Tree Parameter Check, Tuple Simulation, and Walk Assembly -/

/-- Runtime Boolean check verifying that parameter `k'` satisfies `0 < k'`,
`isGoodRatioBool k' (goodEpochRatio k') = true`, and `I` has enough `k'`-deficient snapshots
with respect to `decodeBitMatrixGraph I.1 treeBits`. -/
noncomputable def isGoodParamK (I : FinTemporalGraph) (treeBits : List Bool)
    (Δ k' : ℕ) : Bool :=
  let ρ' := goodEpochRatio k'
  let t' := roundaboutSteps (2 * (I.1 - 1)) k'
  decide (0 < k') && isGoodRatioBool k' ρ' && decide (ρ' * (Δ + t') ≤ kDefSnapCount I treeBits k')

theorem isGoodParamK_def (I : FinTemporalGraph) (treeBits : List Bool) (Δ k' : ℕ) :
    isGoodParamK I treeBits Δ k' =
      (decide (0 < k') && isGoodRatioBool k' (goodEpochRatio k') &&
        decide (goodEpochRatio k' * (Δ + roundaboutSteps (2 * (I.1 - 1)) k') ≤
          kDefSnapCount I treeBits k')) := by rfl

/-- Parameterized polynomial-time combinator for `isGoodParamK`. -/
theorem computableInPolyTime_isGoodParamK_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fΔ fk' : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (hk' : ComputableInPolyTime ea unaryUnit fk') :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isGoodParamK (fI x) (ftree x) (fΔ x) (fk' x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have hN := pmul (pconst ea unaryUnit 2) (psub hn (pconst ea unaryUnit 1))
  have ht := proundabout hN hk'
  have hcnt := computableInPolyTime_kDefSnapCount_of hI htree hk'
  have hpos := plt (pconst ea unaryUnit 0) hk'
  have hrat := computableInPolyTime_isGoodRatioBool_of hk' hρ
  have hle := ple (pmul hρ (padd hΔ ht)) hcnt
  exact ((hpos.and hrat).and hle).of_eq fun _ ↦ rfl

/-- Boolean tuple validity check combining coordinate bounds and `tupleCoversAllBool`. -/
noncomputable def knownSpanTupleValidBool (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k' Δ' t' ρ' : ℕ) (tupArr : List Bool) : Bool :=
  let N := 2 * (I.1 - 1)
  ((List.range ρ').all fun j ↦ decide (natArrayRead tupArr N j < N)) &&
    tupleCoversAllBool N ρ' t' (epochMovesArr I treeBits tourBits k' Δ' t' ρ') tupArr

/-- Parameterized polynomial-time combinator for `knownSpanTupleValidBool`. -/
theorem computableInPolyTime_knownSpanTupleValidBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour ftup : α → List Bool} {fk' fΔ' ft' fρ' : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (fk : ComputableInPolyTime ea unaryUnit fk') (hΔ : ComputableInPolyTime ea unaryUnit fΔ')
    (ht : ComputableInPolyTime ea unaryUnit ft') (hρ : ComputableInPolyTime ea unaryUnit fρ')
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup) :
    ComputableInPolyTime ea encodeBool (fun x ↦
      knownSpanTupleValidBool (fI x) (ftree x) (ftour x) (fk' x) (fΔ' x) (ft' x) (fρ' x)
        (ftup x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hN := pmul (pconst ea unaryUnit 2) (psub hn (pconst ea unaryUnit 1))
  have hall := hρ.forall_lt <| plt
    (computableInPolyTime_natArrayRead_of (pfst.comp htup) (pfst.comp hN) psnd) (pfst.comp hN)
  have hmoves := computableInPolyTime_epochMovesArr_of hI htree htour fk hΔ ht hρ
  have hcov := computableInPolyTime_tupleCoversAllBool_of hN hρ ht hmoves htup
  exact (hall.and hcov).of_eq fun _ ↦ rfl

private lemma decodeCoreCond {I : FinTemporalGraph} {treeBits : List Bool} {k' Δ' : ℕ}
    (_hn : 2 ≤ I.1) (htree : isTreeBool I.1 treeBits = true) (hΔ_pos : 0 < Δ')
    (hΔ_le : Δ' ≤ I.2.lifetime) (hconn : allWindowsConnectedBool I Δ' = true)
    (hk' : isGoodParamK I treeBits Δ' k' = true) :
    let T := decodeBitMatrixGraph I.1 treeBits
    let ρ' := goodEpochRatio k'
    let t' := roundaboutSteps (2 * (I.1 - 1)) k'
    T.IsTree ∧ I.2.IsDeltaTemporallyConnected Δ' ∧ 0 < k' ∧ 0 < ρ' ∧
      isGoodRatioBool k' ρ' = true ∧
      ∃ E : MultiEpochPartition I.2 Δ' t' ρ',
        (∀ j : Fin ρ', E.epochStart j = greedyEpochStart I treeBits k' Δ' t' j.1) ∧
        (∀ (j : Fin ρ') (s : Fin t'),
          (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k' Δ' t' j.1 s.1) ∧
        (∀ (j : Fin ρ') (s : Fin t'),
          IsKEdgeDeficientSnapshot k' T (I.2.snapshot (E.roundaboutSnaps j s))) := by
  have hT : (decodeBitMatrixGraph I.1 treeBits).IsTree :=
    ((isTreeBool_eq_true_iff treeBits).mp htree).2
  have hIc : I.2.IsDeltaTemporallyConnected Δ' :=
    (allWindowsConnectedBool_eq_true_iff I hΔ_le).mp hconn
  rw [isGoodParamK_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hk'
  rcases hk' with ⟨⟨hk'_pos, hrat⟩, hcnt⟩
  have hρ'_pos : 0 < goodEpochRatio k' := goodEpochRatio_pos hk'_pos
  have hcnt' : goodEpochRatio k' * (Δ' + roundaboutSteps (2 * (I.1 - 1)) k') ≤
      I.2.kDeficientSnapshotCount k' (decodeBitMatrixGraph I.1 treeBits) := by
    rwa [kDefSnapCount_eq_kDeficientSnapshotCount] at hcnt
  obtain ⟨hρ_le_m, E_full, hEs, _, hEsn, hEdef⟩ :=
    greedyEpochs_spec treeBits (G := I.2) (Or.inl hΔ_pos) hcnt'
  let E := E_full.take hρ_le_m
  refine ⟨hT, hIc, hk'_pos, hρ'_pos, hrat, E,
    fun j ↦ (E_full.take_epochStart hρ_le_m j).trans (hEs _),
    fun j s ↦ (congrArg Fin.val (E_full.take_roundaboutSnaps hρ_le_m j s)).trans (hEsn _ s),
    fun j s ↦ by simpa [E, MultiEpochPartition.take_roundaboutSnaps] using hEdef _ s⟩

/-- Core walk-assembly soundness theorem: whenever all runtime checks pass for `(I, treeBits,
k', Δ', v, tupArr)`, `assembleWalk*` encodes an exploration walk in `I.2` starting at `⟨v, hv⟩`. -/
theorem knownSpanCore_assemble {I : FinTemporalGraph} {treeBits : List Bool} {k' Δ' v : ℕ}
    {tupArr : List Bool} (hn : 2 ≤ I.1) (hv : v < I.1) (htree : isTreeBool I.1 treeBits = true)
    (hΔ_pos : 0 < Δ') (hΔ_le : Δ' ≤ I.2.lifetime) (hconn : allWindowsConnectedBool I Δ' = true)
    (hk' : isGoodParamK I treeBits Δ' k' = true)
    (htup : knownSpanTupleValidBool I treeBits (computeDFSTourBits I.1 treeBits v) k' Δ'
      (roundaboutSteps (2 * (I.1 - 1)) k') (goodEpochRatio k') tupArr = true) :
    let tourBits := computeDFSTourBits I.1 treeBits v
    let t' := roundaboutSteps (2 * (I.1 - 1)) k'
    let ρ' := goodEpochRatio k'
    ∃ (u : Fin I.1) (p : I.2.TemporalWalk ⟨v, hv⟩ u),
      p.visitedSet = Set.univ ∧
      u.1 = assembleWalkEndVert I treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      p.length = assembleWalkLen I treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      walkVertexBits I.1 p.length p.vertices =
        assembleWalkVertBits I treeBits tourBits k' Δ' t' ρ' tupArr v ∧
      walkTimeBits I.2.lifetime p.length p.times =
        assembleWalkTimeBits I treeBits tourBits k' Δ' t' ρ' tupArr v := by
  obtain ⟨hT, hIc, _, hρ'_pos, _, E, hEs, hEsn, _⟩ :=
    decodeCoreCond hn htree hΔ_pos hΔ_le hconn hk'
  obtain ⟨tour, htour, _⟩ := computeDFSTour_spec hn hT ⟨v, hv⟩
  dsimp only [knownSpanTupleValidBool] at htup
  rw [Bool.and_eq_true, List.all_eq_true] at htup
  rcases htup with ⟨hall_lt, hcov_b⟩
  let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
  let tup : Fin ρ' → Fin N := fun j ↦
    ⟨natArrayRead tupArr N j.1, of_decide_eq_true (hall_lt j.1 (List.mem_range.mpr j.2))⟩
  have ht_le : t' ≤ I.2.lifetime := by
    have hinj := (E.roundaboutSnaps_strictMono ⟨0, hρ'_pos⟩).injective
    simpa using Fintype.card_le_of_injective _ hinj
  have hcov_univ := (tupleCoversAllBool_eq_true_iff I treeBits (computeDFSTourBits I.1 treeBits v)
    hn tour htour E hEsn ht_le (tup := tup) fun _ ↦ rfl).mp hcov_b
  exact assembleWalk_spec I treeBits (computeDFSTourBits I.1 treeBits v) tour htour E hEs hEsn
    hIc (fun _ ↦ rfl) hcov_univ ⟨v, hv⟩

/-- Core coin-sampling `1/24` probability lower bound under verified runtime parameters. -/
theorem knownSpanCore_prob {I : FinTemporalGraph} {treeBits : List Bool} {k' Δ' v : ℕ}
    (hn : 2 ≤ I.1) (hv : v < I.1) (htree : isTreeBool I.1 treeBits = true)
    (hΔ_pos : 0 < Δ') (hΔ_le : Δ' ≤ I.2.lifetime) (hconn : allWindowsConnectedBool I Δ' = true)
    (hk' : isGoodParamK I treeBits Δ' k' = true) :
    let N := 2 * (I.1 - 1)
    let ρ' := goodEpochRatio k'
    let t' := roundaboutSteps N k'
    let B := ρ' + N + 2
    let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k' Δ' t' ρ'
    2 ^ (ρ' * B) ≤ 24 * (Finset.univ.filter fun f : Fin (ρ' * B) → Bool ↦
      let coords := sampleTupleCoords ρ' B N countsArr (List.ofFn f)
      let tupArr := decodeTupleFromFlags N ρ' flagsArr coords
      knownSpanTupleValidBool I treeBits tourBits k' Δ' t' ρ' tupArr = true).card := by
  obtain ⟨hT, _, hk'_pos, hρ'_pos, hrat, E, _, hEsn, hEdef⟩ :=
    decodeCoreCond hn htree hΔ_pos hΔ_le hconn hk'
  obtain ⟨tour, htour, _⟩ := computeDFSTour_spec hn hT ⟨v, hv⟩
  exact card_filter_sampleTupleCoords_covering_ge I treeBits (computeDFSTourBits I.1 treeBits v)
    hn hk'_pos hρ'_pos rfl hrat tour htour E hEsn hEdef

/-- Core deterministic enumeration completeness under verified runtime parameters. -/
theorem knownSpanCore_det {I : FinTemporalGraph} {treeBits : List Bool} {k' Δ' v : ℕ}
    (hn : 2 ≤ I.1) (hv : v < I.1) (htree : isTreeBool I.1 treeBits = true)
    (hΔ_pos : 0 < Δ') (hΔ_le : Δ' ≤ I.2.lifetime) (hconn : allWindowsConnectedBool I Δ' = true)
    (hk' : isGoodParamK I treeBits Δ' k' = true) :
    let N := 2 * (I.1 - 1)
    let ρ' := goodEpochRatio k'
    let t' := roundaboutSteps N k'
    let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k' Δ' t' ρ'
    ∃ idx < (6 * k') ^ ρ',
      let tupArr := decodeTupleFromFlags N ρ' flagsArr (mixedRadixCoords ρ' N countsArr idx)
      knownSpanTupleValidBool I treeBits tourBits k' Δ' t' ρ' tupArr = true := by
  obtain ⟨hT, _, hk'_pos, hρ'_pos, hrat, E, _, hEsn, hEdef⟩ :=
    decodeCoreCond hn htree hΔ_pos hΔ_le hconn hk'
  obtain ⟨tour, htour, _⟩ := computeDFSTour_spec hn hT ⟨v, hv⟩
  rcases exists_idx_lt_pow_coveringTuple I treeBits (computeDFSTourBits I.1 treeBits v) hn
      hk'_pos hρ'_pos rfl hrat tour htour E hEsn hEdef with ⟨idx, hlt, htrue⟩
  exact ⟨idx, hlt, by simpa [knownSpanTupleValidBool] using htrue⟩

/-! ### 4. Parameter Completeness Helper -/

private lemma exists_goodParamK_of_valid {I : FinTemporalGraph} {H : FinStaticGraph}
    (hn : 2 ≤ I.1) (hH : H.1 = I.1) (hT : H.2.IsTree) {Δ k : ℕ} (hk : 0 < k)
    (hconn : I.2.IsDeltaTemporallyConnected Δ)
    (htau : tauBound I.1 k Δ ≤
      (I.2.kDeficientSnapshotCount k (decodeBitMatrixGraph I.1 (staticGraphBits H)) : ℝ)) :
    let treeBits := staticGraphBits H
    let Δ' := minDelta I
    let k₁ := min k (I.1 - 1)
    0 < Δ' ∧ Δ' ≤ I.2.lifetime ∧ allWindowsConnectedBool I Δ' = true ∧
      isTreeBool I.1 treeBits = true ∧ isGoodParamK I treeBits Δ' k₁ = true := by
  rcases H with ⟨nH, HT⟩; dsimp at hH; subst hH
  have hdec : decodeBitMatrixGraph I.1 (staticGraphBits ⟨I.1, HT⟩) = HT :=
    decodeBitMatrixGraph_staticGraphBits ⟨I.1, HT⟩
  have hTdec : (decodeBitMatrixGraph I.1 (staticGraphBits ⟨I.1, HT⟩)).IsTree := by
    rw [hdec]; exact hT
  have htreeB : isTreeBool I.1 (staticGraphBits ⟨I.1, HT⟩) = true :=
    (isTreeBool_eq_true_iff _).mpr ⟨by omega, hTdec⟩
  have hΔ'_pos : 0 < minDelta I := minDelta_pos_of_two_le I hn
  have htau_L : tauBound I.1 k Δ ≤ (I.2.lifetime : ℝ) :=
    htau.trans (by exact_mod_cast I.2.kDeficientSnapshotCount_le_lifetime k _)
  have hΔ_le : Δ ≤ I.2.lifetime := delta_le_lifetime_of_tauBound hk htau_L
  obtain ⟨hΔ'_le_Δ, hconn'⟩ := minDelta_spec I hconn hΔ_le
  have hΔ'_le : minDelta I ≤ I.2.lifetime := hΔ'_le_Δ.trans hΔ_le
  have hallW : allWindowsConnectedBool I (minDelta I) = true :=
    (allWindowsConnectedBool_eq_true_iff I hΔ'_le).mpr hconn'
  refine ⟨hΔ'_pos, hΔ'_le, hallW, htreeB, ?_⟩
  let k₁ := min k (I.1 - 1)
  have hk₁_pos : 0 < k₁ := lt_min hk (by omega)
  have hrat : isGoodRatioBool k₁ (goodEpochRatio k₁) = true :=
    isGoodRatioBool_goodEpochRatio hk₁_pos
  have hmul_real :
      ((goodEpochRatio k₁ * (minDelta I + roundaboutSteps (2 * (I.1 - 1)) k₁) : ℕ) : ℝ) ≤
        tauBound I.1 k Δ := by
    rw [roundaboutSteps_two_mul]
    have hρ_le : (goodEpochRatio k₁ : ℝ) ≤ (numEpochs k₁ : ℝ) := by
      exact_mod_cast goodEpochRatio_le_numEpochs hk₁_pos
    have hΔ_real : (minDelta I : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ'_le_Δ
    have hsum_le :
        (goodEpochRatio k₁ : ℝ) * ((minDelta I : ℝ) + (((I.1 - 1) / k₁ : ℕ) : ℝ)) ≤
          (numEpochs k₁ : ℝ) * ((Δ : ℝ) + (((I.1 - 1) / k₁ : ℕ) : ℝ)) :=
      mul_le_mul hρ_le (by linarith) (by positivity) (Nat.cast_nonneg _)
    push_cast at hsum_le ⊢
    exact hsum_le.trans (numEpochs_mul_div_le_tauBound hk₁_pos (min_le_left _ _))
  have hle_cnt :
      goodEpochRatio k₁ * (minDelta I + roundaboutSteps (2 * (I.1 - 1)) k₁) ≤
        kDefSnapCount I (staticGraphBits ⟨I.1, HT⟩) k₁ := by
    rw [kDefSnapCount_eq_kDeficientSnapshotCount]
    by_cases hk_le : k ≤ I.1 - 1
    · have hk₁_eq : k₁ = k := min_eq_left hk_le
      rw [hk₁_eq] at hmul_real ⊢; exact_mod_cast hmul_real.trans htau
    · have hk₁_eq : k₁ = I.1 - 1 := min_eq_right (by omega)
      rw [hk₁_eq] at hmul_real ⊢
      have hcnt := kDeficientSnapshotCount_sub_one_eq_lifetime (G := I.2) _ hTdec
      rw [Fintype.card_fin] at hcnt
      rw [hcnt]
      exact_mod_cast hmul_real.trans htau_L
  rw [isGoodParamK_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  exact ⟨⟨hk₁_pos, hrat⟩, hle_cnt⟩

private noncomputable def knownSpanChooseK (I : FinTemporalGraph) (treeBits : List Bool)
    (Δ kBound : ℕ) : ℕ :=
  firstTrueLt kBound (isGoodParamK I treeBits Δ)

private noncomputable def knownSpanReady (p : KnownSpanInput) (kBound : ℕ) : Bool :=
  let I := p.1.1; let H := p.1.2; let v := p.2
  let treeBits := staticGraphBits H
  let Δ' := minDelta I
  let k' := knownSpanChooseK I treeBits Δ' kBound
  decide (2 ≤ I.1) && decide (v < I.1) && decide (H.1 = I.1) &&
    isTreeBool I.1 treeBits && decide (0 < Δ') && decide (Δ' ≤ I.2.lifetime) &&
    isGoodParamK I treeBits Δ' k'

private lemma poly_knownSpanChooseK {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool} {fΔ fBound : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea PBool ftree)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ)
    (hBound : ComputableInPolyTime ea unaryUnit fBound) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ knownSpanChooseK (fI x) (ftree x) (fΔ x) (fBound x)) := by
  have : Finite αΓ := finite_of_poly hI
  exact pfirst (fun x r ↦ isGoodParamK (fI x) (ftree x) (fΔ x) r) hBound
    (computableInPolyTime_isGoodParamK_of (pfst.comp hI) (pfst.comp htree) (pfst.comp hΔ) psnd)

private lemma poly_knownSpanReady {α αΓ : Type} {ea : α → List αΓ}
    {fp : α → KnownSpanInput} {fBound : α → ℕ}
    (hp : ComputableInPolyTime ea encodeKnownSpanInput fp)
    (hBound : ComputableInPolyTime ea unaryUnit fBound) :
    ComputableInPolyTime ea encodeBool (fun x ↦ knownSpanReady (fp x) (fBound x)) := by
  have : Finite αΓ := finite_of_poly hp
  have hI : ComputableInPolyTime ea encodeFinTemporalGraph (fun x ↦ (fp x).1.1) :=
    hp.comp (pfst.comp pfst)
  have hH : ComputableInPolyTime ea encodeFinStaticGraph (fun x ↦ (fp x).1.2) :=
    hp.comp (pfst.comp psnd)
  have hv : ComputableInPolyTime ea unaryUnit (fun x ↦ (fp x).2) := hp.comp psnd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fp x).1.1
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fp x).1.1
  have hHn := hH.comp computableInPolyTime_staticNumVerts
  have htree := hH.comp computableInPolyTime_staticGraphBits
  have hΔ := hI.comp computableInPolyTime_minDelta
  have hk' := poly_knownSpanChooseK hI htree hΔ hBound
  have hc1 := (ple (pconst ea unaryUnit 2) hn).and (plt hv hn)
  have hc2 := (hc1.and (peq hHn hn)).and (computableInPolyTime_isTreeBool_of hn htree)
  have hc3 := (hc2.and (plt (pconst ea unaryUnit 0) hΔ)).and (ple hΔ hL)
  have hc4 := hc3.and (computableInPolyTime_isGoodParamK_of hI htree hΔ hk')
  exact hc4.of_eq fun _ ↦ rfl

private lemma poly_isOneVertValid {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isOneVertValid (fI x) (fv x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  exact ((peq hn (pconst ea unaryUnit 1)).and (plt hv hn)).of_eq fun _ ↦ rfl

private lemma knownSpanReady_unpack {p : KnownSpanInput} {kBound : ℕ}
    (hc : knownSpanReady p kBound = true) :
    2 ≤ p.1.1.1 ∧ p.2 < p.1.1.1 ∧ p.1.2.1 = p.1.1.1 ∧
      isTreeBool p.1.1.1 (staticGraphBits p.1.2) = true ∧
      0 < minDelta p.1.1 ∧ minDelta p.1.1 ≤ p.1.1.2.lifetime ∧
      allWindowsConnectedBool p.1.1 (minDelta p.1.1) = true ∧
      isGoodParamK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1)
        (knownSpanChooseK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1) kBound) = true := by
  dsimp only [knownSpanReady] at hc
  repeat rw [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩
  rw [decide_eq_true_eq] at h1 h2 h3 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6, allWindowsConnectedBool_minDelta_of_le h6, h8⟩

private lemma isOneVertValid_unpack {I : FinTemporalGraph} {v : ℕ}
    (hc : isOneVertValid I v = true) : I.1 = 1 ∧ v < I.1 := by
  dsimp only [isOneVertValid] at hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  exact hc

/-! ### 5. Known-Tree Las Vegas and Fixed-`k` Deterministic Algorithms (Lemma 3.1) -/

/-- Randomized coin tape length used by each trial of Lemma 3.1 on input `p : KnownSpanInput`. -/
noncomputable def knownSpanCoinLen (p : KnownSpanInput) : ℕ :=
  let I := p.1.1
  if isOneVertValid I p.2 then 0
  else
    let k' := knownSpanChooseK I (staticGraphBits p.1.2) (minDelta I) I.1
    let ρ' := goodEpochRatio k'
    ρ' * (ρ' + 2 * (I.1 - 1) + 2)

/-- `knownSpanCoinLen` is computable in polynomial time on `encodeKnownSpanInput`. -/
theorem computableInPolyTime_knownSpanCoinLen :
    ComputableInPolyTime encodeKnownSpanInput unaryUnit knownSpanCoinLen := by
  have hI : ComputableInPolyTime encodeKnownSpanInput encodeFinTemporalGraph (fun p ↦ p.1.1) :=
    pfst.comp pfst
  have hH : ComputableInPolyTime encodeKnownSpanInput encodeFinStaticGraph (fun p ↦ p.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime encodeKnownSpanInput unaryUnit (fun p ↦ p.2) := psnd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1.1
  have htree : ComputableInPolyTime encodeKnownSpanInput PBool (fun p ↦ staticGraphBits p.1.2) :=
    (hH.comp computableInPolyTime_staticGraphBits).of_eq fun _ ↦ rfl
  have hΔ : ComputableInPolyTime encodeKnownSpanInput unaryUnit (fun p ↦ minDelta p.1.1) :=
    (hI.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' := poly_knownSpanChooseK hI htree hΔ hn
  have hN := pmul (pconst encodeKnownSpanInput unaryUnit 2)
    (psub hn (pconst encodeKnownSpanInput unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have hB := padd (padd hρ hN) (pconst encodeKnownSpanInput unaryUnit 2)
  exact (ComputableInPolyTime.ite (poly_isOneVertValid hI hv)
    (pconst encodeKnownSpanInput unaryUnit 0) (pmul hρ hB)).of_eq fun _ ↦ rfl

/-- Single Las Vegas trial of Lemma 3.1 mapping `(p, coins)` to `some W` when either `I.1 = 1` or
the sampled tuple is covering, and `none` otherwise. -/
noncomputable def knownSpanTrial (q : KnownSpanInput × List Bool) : Option FinTemporalWalk :=
  let p := q.1; let coins := q.2
  let I := p.1.1; let H := p.1.2; let v := p.2
  if h1 : isOneVertValid I v = true then
    some (oneVertWalk I v (isOneVertValid_unpack h1).2)
  else
    let treeBits := staticGraphBits H; let Δ' := minDelta I
    let k' := knownSpanChooseK I treeBits Δ' I.1
    let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
    let B := ρ' + N + 2; let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k' Δ' t' ρ'
    let tupArr := decodeTupleFromFlags N ρ' flagsArr (sampleTupleCoords ρ' B N countsArr coins)
    if hcond : knownSpanReady p I.1 = true ∧
        knownSpanTupleValidBool I treeBits tourBits k' Δ' t' ρ' tupArr = true then
      let hc := knownSpanReady_unpack hcond.1
      let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hcond.2
      some ⟨I, ⟨v, hc.2.1⟩, hs.choose, hs.choose_spec.choose⟩
    else none

private lemma computableInPolyTime_knownSpanTrial :
    ComputableInPolyTime (encodeProdList encodeKnownSpanInput PBool)
      (encodeOptionList encodeFinTemporalWalk) knownSpanTrial := by
  let encQ := encodeProdList encodeKnownSpanInput PBool
  have hp : ComputableInPolyTime encQ encodeKnownSpanInput Prod.fst := pfst
  have hcoins : ComputableInPolyTime encQ PBool Prod.snd := psnd
  have hI : ComputableInPolyTime encQ encodeFinTemporalGraph (fun q ↦ q.1.1.1) :=
    hp.comp (pfst.comp pfst)
  have hH : ComputableInPolyTime encQ encodeFinStaticGraph (fun q ↦ q.1.1.2) :=
    hp.comp (pfst.comp psnd)
  have hv : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := hp.comp psnd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun q ↦ numVerts_def q.1.1.1
  have htree : ComputableInPolyTime encQ PBool (fun q ↦ staticGraphBits q.1.1.2) :=
    (hH.comp computableInPolyTime_staticGraphBits).of_eq fun _ ↦ rfl
  have hΔ : ComputableInPolyTime encQ unaryUnit (fun q ↦ minDelta q.1.1.1) :=
    (hI.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk' := poly_knownSpanChooseK hI htree hΔ hn
  have hN := pmul (pconst encQ unaryUnit 2) (psub hn (pconst encQ unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have ht := proundabout hN hk'
  have hB := padd (padd hρ hN) (pconst encQ unaryUnit 2)
  have htour := computableInPolyTime_computeDFSTourBits_of hn htree hv
  have hcounts := computableInPolyTime_epochActiveCountArr_of hI htree htour hk' hΔ ht hρ
  have hflags := computableInPolyTime_epochActiveFlagsArr_of hI htree htour hk' hΔ ht hρ
  have hcoords := computableInPolyTime_sampleTupleCoords_of hρ hB hN hcounts hcoins
  have htup := computableInPolyTime_decodeTupleFromFlags_of hN hρ hflags hcoords
  have h1 := poly_isOneVertValid hI hv
  have hrdy := poly_knownSpanReady hp hn
  have htv := computableInPolyTime_knownSpanTupleValidBool_of hI htree htour hk' hΔ ht hρ htup
  have hCond := h1.or (hrdy.and htv)
  have hu := ComputableInPolyTime.ite h1 hv
    (computableInPolyTime_assembleWalkEndVert_of hI htree htour hk' hΔ ht hρ htup hv)
  have hlen := ComputableInPolyTime.ite h1 (pconst encQ unaryUnit 0)
    (computableInPolyTime_assembleWalkLen_of hI htree htour hk' hΔ ht hρ htup hv)
  have hverts := ComputableInPolyTime.ite h1 (computableInPolyTime_natCellEncode_of hn hv)
    (computableInPolyTime_assembleWalkVertBits_of hI htree htour hk' hΔ ht hρ htup hv)
  have htimes := ComputableInPolyTime.ite h1 (pconst encQ PBool [])
    (computableInPolyTime_assembleWalkTimeBits_of hI htree htour hk' hΔ ht hρ htup hv)
  refine computableInPolyTime_option_mkFinTemporalWalk hCond hI hv hu hlen hverts htimes
    (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · dsimp only [knownSpanTrial]
    by_cases h1q : isOneVertValid q.1.1.1 q.1.2 = true
    · obtain ⟨h1I, hv_lt⟩ := isOneVertValid_unpack h1q
      rcases oneVertWalk_spec h1I hv_lt with ⟨hone, _, _, hvb, htb⟩
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hv_lt hv_lt
        (TemporalGraph.TemporalWalk.nil q.1.1.1.2 ⟨q.1.2, hv_lt⟩) rfl
        (by simp [h1q]) ?_ (by simp [h1q]) (by simp [h1q, hvb]) (by simp [h1q, htb])
      simp [h1q, hone]
    · have h1f : isOneVertValid q.1.1.1 q.1.2 = false := Bool.eq_false_iff.mpr h1q
      rw [h1f, Bool.false_or, Bool.and_eq_true] at hq
      have hc := knownSpanReady_unpack hq.1
      let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hq.2
      obtain ⟨hvis, hend, hlp, hvp, htp⟩ := hs.choose_spec.choose_spec
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hc.2.1 hs.choose.2
        hs.choose_spec.choose rfl
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hend.symm) ?_
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hlp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact hvp)
        (by simp only [h1f, Bool.false_eq_true, ↓reduceIte]; exact htp)
      simp only [h1f, Bool.false_eq_true, ↓reduceDIte, hq, and_self]
  · rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hq
    dsimp only [knownSpanTrial]
    simp only [hq.1, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hc
    · exfalso; rcases hq.2 with hr | ht'
      · exact Bool.false_ne_true (hr.symm.trans hc.1)
      · exact Bool.false_ne_true (ht'.symm.trans hc.2)
    · rfl

private lemma knownSpanTrial_sound (p : KnownSpanInput) (bits : List Bool) (y : FinTemporalWalk)
    (hy : knownSpanTrial (p, bits) = some y) : IsExplorationSchedule p.1.1 p.2 y := by
  dsimp only [knownSpanTrial] at hy
  by_cases h1 : isOneVertValid p.1.1 p.2 = true
  · simp only [h1, ↓reduceDIte, Option.some.injEq] at hy
    subst hy; exact (oneVertWalk_spec (isOneVertValid_unpack h1).1 _).2.1.1
  · have h1f : isOneVertValid p.1.1 p.2 = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceDIte] at hy
    split_ifs at hy with hcond
    rw [Option.some.injEq] at hy; subst hy
    have hc := knownSpanReady_unpack hcond.1
    let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hcond.2
    exact ⟨rfl, rfl, hs.choose_spec.choose_spec.1⟩

private lemma knownSpanCoinLen_le_poly (p : KnownSpanInput) :
    knownSpanCoinLen p ≤
      ((Polynomial.C 108 * Polynomial.X ^ 2 + 1) *
        (Polynomial.C 108 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3)).eval
          (encodeKnownSpanInput p).length := by
  set X := (encodeKnownSpanInput p).length
  have hn_le : p.1.1.1 ≤ X := by
    simp only [X, encodeKnownSpanInput_def, length_encodeProdList, encodeFinTemporalGraph_def,
      length_unaryUnit]
    omega
  dsimp only [knownSpanCoinLen]; split_ifs
  · exact Nat.zero_le _
  · set k' := knownSpanChooseK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1) p.1.1.1
    have hk'_le : k' ≤ X := (firstTrueLt_le _ _).trans hn_le
    have hρ_le : goodEpochRatio k' ≤ 108 * X * X + 1 :=
      (goodEpochRatio_le_quad k').trans (by nlinarith)
    have hfac : goodEpochRatio k' + 2 * (p.1.1.1 - 1) + 2 ≤ 108 * X * X + 2 * X + 3 := by omega
    have hmul := Nat.mul_le_mul hρ_le hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    convert hmul using 1; ring

private lemma knownSpanTrial_prob {p : KnownSpanInput} (hp : KnownSpanValid p) :
    2 ^ knownSpanCoinLen p ≤ 24 * (Finset.univ.filter fun f : Fin (knownSpanCoinLen p) → Bool ↦
      (knownSpanTrial (p, List.ofFn f)).isSome).card := by
  rcases hp with ⟨hn1, hv, hH, _, hT, Δ, k, hk, hconn, htau⟩
  by_cases h1 : isOneVertValid p.1.1 p.2 = true
  · have hsub : Finset.univ ⊆ Finset.univ.filter fun f : Fin (knownSpanCoinLen p) → Bool ↦
        (knownSpanTrial (p, List.ofFn f)).isSome := fun f _ ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      simp [knownSpanTrial, h1]
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    omega
  · have hn2 : 2 ≤ p.1.1.1 := by
      by_contra! hlt
      have heq1 : p.1.1.1 = 1 := by omega
      exact h1 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true heq1, decide_eq_true hv⟩)
    obtain ⟨hΔ'_pos, hΔ'_le, hallW, htreeB, hgood₁⟩ :=
      exists_goodParamK_of_valid hn2 hH hT hk hconn htau
    have hk₁_lt : min k (p.1.1.1 - 1) < p.1.1.1 := lt_of_le_of_lt (min_le_right _ _) (by omega)
    obtain ⟨hk'_lt, hgood', _⟩ :=
      firstTrueLt_spec ⟨min k (p.1.1.1 - 1), hk₁_lt, hgood₁⟩
    have hgood'' : isGoodParamK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1)
        (knownSpanChooseK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1) p.1.1.1) = true :=
      hgood'
    have hrdy : knownSpanReady p p.1.1.1 = true := by
      dsimp only [knownSpanReady]
      repeat rw [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨decide_eq_true hn2, decide_eq_true hv⟩, decide_eq_true hH⟩, htreeB⟩,
        decide_eq_true hΔ'_pos⟩, decide_eq_true hΔ'_le⟩, hgood''⟩
    have hcore := knownSpanCore_prob (v := p.2) hn2 hv htreeB hΔ'_pos hΔ'_le hallW hgood''
    have hlen_eq : knownSpanCoinLen p =
        goodEpochRatio (knownSpanChooseK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1) p.1.1.1) *
          (goodEpochRatio (knownSpanChooseK p.1.1 (staticGraphBits p.1.2)
            (minDelta p.1.1) p.1.1.1) + 2 * (p.1.1.1 - 1) + 2) := by
      simp [knownSpanCoinLen, h1]
    rw [hlen_eq]
    refine hcore.trans (Nat.mul_le_mul_left 24 (Finset.card_le_card fun f hf ↦ ?_))
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [knownSpanTrial, h1, hrdy, hf.2, and_self, ↓reduceDIte]
    rfl

/-- Las Vegas exploration algorithm of Lemma 3.1 for `(I, H, v)` (without knowing `Δ` or `k`). -/
noncomputable def knownSpanLasVegas :
    ProbAlg {p : KnownSpanInput // KnownSpanValid p} CoinStream FinTemporalWalk :=
  lasVegasOfPolyTimeTrial encodeKnownSpanInput encodeFinTemporalWalk KnownSpanValid
    (fun p W ↦ IsExplorationSchedule p.1.1 p.2 W) knownSpanCoinLen knownSpanTrial
    computableInPolyTime_knownSpanTrial (fun p _ _ _ y hy ↦ knownSpanTrial_sound p _ y hy)
    (fun _ hp ↦ knownSpanTrial_prob hp)

/-- Polynomial-time coin-count computability, zero-error correctness, almost-sure `Turing.FinTM2`
trial halting, and expected polynomial running time of `knownSpanLasVegas`. -/
theorem knownSpanLasVegas_correct :
    ComputableInPolyTime encodeKnownSpanInput unaryUnit knownSpanCoinLen ∧
    (∀ (x : {p : KnownSpanInput // KnownSpanValid p}) (ω : CoinStream),
      IsExplorationSchedule x.1.1.1 x.1.2 (knownSpanLasVegas.out x ω)) ∧
    (∃ M : TM2ComputableInPolyTime
        (encodeProdList encodeKnownSpanInput (id : List Bool → List Bool))
        (encodeOptionList encodeFinTemporalWalk) knownSpanTrial,
      ∀ x : {p : KnownSpanInput // KnownSpanValid p}, ∀ᵐ ω ∂coinStreamMeasure,
        ∃ r y, knownSpanTrial (x.1, extractCoinBits (ω r) (knownSpanCoinLen x.1)) = some y ∧
          (∀ j < r,
            knownSpanTrial (x.1, extractCoinBits (ω j) (knownSpanCoinLen x.1)) = none) ∧
          knownSpanLasVegas.out x ω = y ∧
          knownSpanLasVegas.time x ω =
            (r + 1) * M.time.eval (encodeProdList encodeKnownSpanInput (id : List Bool → List Bool)
              (x.1, List.replicate (knownSpanCoinLen x.1) false)).length) ∧
    RunsInExpectedPolyTime coinStreamMeasure
      (fun x : {p : KnownSpanInput // KnownSpanValid p} ↦ (encodeKnownSpanInput x.1).length)
      knownSpanLasVegas :=
  lasVegasOfPolyTimeTrial_correct encodeKnownSpanInput encodeFinTemporalWalk KnownSpanValid
    (fun p W ↦ IsExplorationSchedule p.1.1 p.2 W) knownSpanCoinLen _ knownSpanTrial
    computableInPolyTime_knownSpanCoinLen computableInPolyTime_knownSpanTrial
    (fun p _ ↦ knownSpanCoinLen_le_poly p) (fun p _ _ _ y hy ↦ knownSpanTrial_sound p _ y hy)
    (fun _ hp ↦ knownSpanTrial_prob hp)

private noncomputable def knownSpanDetPred (k : ℕ) (p : KnownSpanInput) (i : ℕ) : Bool :=
  let I := p.1.1; let H := p.1.2; let v := p.2
  let treeBits := staticGraphBits H; let Δ' := minDelta I; let kBound := min (k + 1) I.1
  let k' := knownSpanChooseK I treeBits Δ' kBound
  let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
  let tourBits := computeDFSTourBits I.1 treeBits v
  let countsArr := epochActiveCountArr I treeBits tourBits k' Δ' t' ρ'
  let flagsArr := epochActiveFlagsArr I treeBits tourBits k' Δ' t' ρ'
  let tupArr := decodeTupleFromFlags N ρ' flagsArr (mixedRadixCoords ρ' N countsArr i)
  knownSpanTupleValidBool I treeBits tourBits k' Δ' t' ρ' tupArr

private noncomputable def knownSpanDetOpt (k : ℕ) (p : KnownSpanInput) :
    Option FinTemporalWalk :=
  let I := p.1.1; let H := p.1.2; let v := p.2
  if h1 : isOneVertValid I v = true then
    some (oneVertWalk I v (isOneVertValid_unpack h1).2)
  else
    let treeBits := staticGraphBits H; let Δ' := minDelta I
    let kBound := min (k + 1) I.1
    let k' := knownSpanChooseK I treeBits Δ' kBound
    let N := 2 * (I.1 - 1); let ρ' := goodEpochRatio k'; let t' := roundaboutSteps N k'
    let M_k := (6 * k) ^ (18 * k * halvingSteps (6 * k))
    let tourBits := computeDFSTourBits I.1 treeBits v
    let countsArr := epochActiveCountArr I treeBits tourBits k' Δ' t' ρ'
    let flagsArr := epochActiveFlagsArr I treeBits tourBits k' Δ' t' ρ'
    let idx := firstTrueLt M_k (knownSpanDetPred k p)
    let tupArr := decodeTupleFromFlags N ρ' flagsArr (mixedRadixCoords ρ' N countsArr idx)
    if hcond : knownSpanReady p kBound = true ∧
        knownSpanTupleValidBool I treeBits tourBits k' Δ' t' ρ' tupArr = true then
      let hc := knownSpanReady_unpack hcond.1
      let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hcond.2
      some ⟨I, ⟨v, hc.2.1⟩, hs.choose, hs.choose_spec.choose⟩
    else none

private lemma poly_knownSpanDetOpt (k : ℕ) :
    ComputableInPolyTime encodeKnownSpanInput (encodeOptionList encodeFinTemporalWalk)
      (knownSpanDetOpt k) := by
  have hI : ComputableInPolyTime encodeKnownSpanInput encodeFinTemporalGraph (fun p ↦ p.1.1) :=
    pfst.comp pfst
  have hH : ComputableInPolyTime encodeKnownSpanInput encodeFinStaticGraph (fun p ↦ p.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime encodeKnownSpanInput unaryUnit (fun p ↦ p.2) := psnd
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def p.1.1
  have htree : ComputableInPolyTime encodeKnownSpanInput PBool (fun p ↦ staticGraphBits p.1.2) :=
    (hH.comp computableInPolyTime_staticGraphBits).of_eq fun _ ↦ rfl
  have hΔ : ComputableInPolyTime encodeKnownSpanInput unaryUnit (fun p ↦ minDelta p.1.1) :=
    (hI.comp computableInPolyTime_minDelta).of_eq fun _ ↦ rfl
  have hk1 := pconst encodeKnownSpanInput unaryUnit (k + 1)
  have hkBound : ComputableInPolyTime encodeKnownSpanInput unaryUnit
      (fun p ↦ min (k + 1) p.1.1.1) :=
    (ComputableInPolyTime.ite (ple hk1 hn) hk1 hn).of_eq fun p ↦ by
      by_cases h : k + 1 ≤ p.1.1.1 <;> simp [h, Nat.le_of_not_ge]
  have hk' := poly_knownSpanChooseK hI htree hΔ hkBound
  have hN := pmul (pconst encodeKnownSpanInput unaryUnit 2)
    (psub hn (pconst encodeKnownSpanInput unaryUnit 1))
  have hρ := computableInPolyTime_goodEpochRatio_of hk'
  have ht := proundabout hN hk'
  have htour := computableInPolyTime_computeDFSTourBits_of hn htree hv
  have hcounts := computableInPolyTime_epochActiveCountArr_of hI htree htour hk' hΔ ht hρ
  have hflags := computableInPolyTime_epochActiveFlagsArr_of hI htree htour hk' hΔ ht hρ
  let M_k := (6 * k) ^ (18 * k * halvingSteps (6 * k))
  let encIdx := encodeProdList encodeKnownSpanInput unaryUnit
  have hpf : ComputableInPolyTime encIdx encodeKnownSpanInput Prod.fst := pfst
  have htupIdx := computableInPolyTime_decodeTupleFromFlags_of (hpf.comp hN) (hpf.comp hρ)
    (hpf.comp hflags) (computableInPolyTime_mixedRadixCoords_of (hpf.comp hρ) (hpf.comp hN)
      (hpf.comp hcounts) psnd)
  have hidx := pfirst (knownSpanDetPred k) (pconst encodeKnownSpanInput unaryUnit M_k)
    ((computableInPolyTime_knownSpanTupleValidBool_of (hpf.comp hI) (hpf.comp htree)
      (hpf.comp htour) (hpf.comp hk') (hpf.comp hΔ) (hpf.comp ht) (hpf.comp hρ) htupIdx).of_eq
      fun _ ↦ rfl)
  have htup := computableInPolyTime_decodeTupleFromFlags_of hN hρ hflags
    (computableInPolyTime_mixedRadixCoords_of hρ hN hcounts hidx)
  have h1 := poly_isOneVertValid hI hv
  have hidK : ComputableInPolyTime encodeKnownSpanInput encodeKnownSpanInput (fun p ↦ p) :=
    (computableInPolyTime_id encodeKnownSpanInput).of_eq fun _ ↦ rfl
  have hrdy := poly_knownSpanReady hidK hkBound
  have htv := computableInPolyTime_knownSpanTupleValidBool_of hI htree htour hk' hΔ ht hρ htup
  have hCond := h1.or (hrdy.and htv)
  have hu := ComputableInPolyTime.ite h1 hv
    (computableInPolyTime_assembleWalkEndVert_of hI htree htour hk' hΔ ht hρ htup hv)
  have hlen := ComputableInPolyTime.ite h1 (pconst encodeKnownSpanInput unaryUnit 0)
    (computableInPolyTime_assembleWalkLen_of hI htree htour hk' hΔ ht hρ htup hv)
  have hverts := ComputableInPolyTime.ite h1 (computableInPolyTime_natCellEncode_of hn hv)
    (computableInPolyTime_assembleWalkVertBits_of hI htree htour hk' hΔ ht hρ htup hv)
  have htimes := ComputableInPolyTime.ite h1 (pconst encodeKnownSpanInput PBool [])
    (computableInPolyTime_assembleWalkTimeBits_of hI htree htour hk' hΔ ht hρ htup hv)
  refine computableInPolyTime_option_mkFinTemporalWalk hCond hI hv hu hlen hverts htimes
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · dsimp only [knownSpanDetOpt]
    by_cases h1p : isOneVertValid p.1.1 p.2 = true
    · obtain ⟨h1I, hv_lt⟩ := isOneVertValid_unpack h1p
      rcases oneVertWalk_spec h1I hv_lt with ⟨hone, _, _, hvb, htb⟩
      refine computableInPolyTime_option_mkFinTemporalWalk_branch hv_lt hv_lt
        (TemporalGraph.TemporalWalk.nil p.1.1.2 ⟨p.2, hv_lt⟩) rfl
        (by simp [h1p]) ?_ (by simp [h1p]) (by simp [h1p, hvb]) (by simp [h1p, htb])
      simp [h1p, hone]
    · have h1f : isOneVertValid p.1.1 p.2 = false := Bool.eq_false_iff.mpr h1p
      rw [h1f, Bool.false_or, Bool.and_eq_true] at hp
      have hc := knownSpanReady_unpack hp.1
      let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hp.2
      obtain ⟨_, hend, hlp, hvp, htp⟩ := hs.choose_spec.choose_spec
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
    dsimp only [knownSpanDetOpt]
    simp only [hp.1, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hc
    · exfalso; rcases hp.2 with hr | ht'
      · exact Bool.false_ne_true (hr.symm.trans hc.1)
      · exact Bool.false_ne_true (ht'.symm.trans hc.2)
    · rfl

private lemma knownSpanDetOpt_isSome {k : ℕ} {p : KnownSpanInput}
    (hp : KnownSpanValidFor k p) :
    ∃ W : FinTemporalWalk, knownSpanDetOpt k p = some W ∧ IsExplorationSchedule p.1.1 p.2 W := by
  rcases hp with ⟨hk, _, hv, hH, _, hT, Δ, hconn, htau⟩
  by_cases h1 : isOneVertValid p.1.1 p.2 = true
  · refine ⟨oneVertWalk p.1.1 p.2 hv, ?_, (oneVertWalk_spec (isOneVertValid_unpack h1).1 _).2.1.1⟩
    simp [knownSpanDetOpt, h1]
  · have hn2 : 2 ≤ p.1.1.1 := by
      by_contra! hlt
      have heq1 : p.1.1.1 = 1 := by omega
      exact h1 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true heq1, decide_eq_true hv⟩)
    obtain ⟨hΔ'_pos, hΔ'_le, hallW, htreeB, hgood₁⟩ :=
      exists_goodParamK_of_valid hn2 hH hT hk hconn htau
    have hk₁_lt : min k (p.1.1.1 - 1) < min (k + 1) p.1.1.1 :=
      lt_min (Nat.lt_succ_of_le (min_le_left _ _))
        (lt_of_le_of_lt (min_le_right _ _) (by omega))
    obtain ⟨hk'_lt, hgood', _⟩ :=
      firstTrueLt_spec ⟨min k (p.1.1.1 - 1), hk₁_lt, hgood₁⟩
    set k' := knownSpanChooseK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1)
      (min (k + 1) p.1.1.1)
    have hgood'' : isGoodParamK p.1.1 (staticGraphBits p.1.2) (minDelta p.1.1) k' = true := hgood'
    have hk'_pos : 0 < k' := by
      have hg := hgood''; rw [isGoodParamK_def, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hg
      exact hg.1.1
    have hk'_lt1 : k' < min (k + 1) p.1.1.1 := hk'_lt
    have hk'_lt2 : k' < k + 1 := lt_of_lt_of_le hk'_lt1 (min_le_left _ _)
    have hk'_le : k' ≤ k := Nat.lt_succ_iff.mp hk'_lt2
    have hrdy : knownSpanReady p (min (k + 1) p.1.1.1) = true := by
      dsimp only [knownSpanReady]
      repeat rw [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨decide_eq_true hn2, decide_eq_true hv⟩, decide_eq_true hH⟩, htreeB⟩,
        decide_eq_true hΔ'_pos⟩, decide_eq_true hΔ'_le⟩, hgood''⟩
    obtain ⟨i₀, hi₀_lt, hi₀_true⟩ :=
      knownSpanCore_det (v := p.2) hn2 hv htreeB hΔ'_pos hΔ'_le hallW hgood''
    have hi₀_Mk : i₀ < (6 * k) ^ (18 * k * halvingSteps (6 * k)) :=
      lt_of_lt_of_le hi₀_lt (pow_goodEpochRatio_le_const hk'_pos hk'_le)
    have hi₀_true' : knownSpanDetPred k p i₀ = true := hi₀_true
    obtain ⟨_, hidx_true, _⟩ := firstTrueLt_spec ⟨i₀, hi₀_Mk, hi₀_true'⟩
    have h1f : isOneVertValid p.1.1 p.2 = false := Bool.eq_false_iff.mpr h1
    dsimp only [knownSpanDetOpt]
    simp only [h1f, Bool.false_eq_true, ↓reduceDIte]
    split_ifs with hcond
    · let hc := knownSpanReady_unpack hcond.1
      let hs := knownSpanCore_assemble hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hcond.2
      exact ⟨_, rfl, rfl, rfl, hs.choose_spec.choose_spec.1⟩
    · exact absurd ⟨hrdy, hidx_true⟩ hcond

/-- Fixed-`k` deterministic exploration algorithm of Lemma 3.1. -/
noncomputable def knownSpanDet (k : ℕ) (x : {p : KnownSpanInput // KnownSpanValidFor k p}) :
    FinTemporalWalk :=
  (knownSpanDetOpt k x.1).getD dummyFinWalk

/-- Deterministic polynomial-time computability and correctness of `knownSpanDet k`. -/
theorem knownSpanDet_correct (k : ℕ) :
    ComputableInPolyTime (encodeKnownSpanInput ∘ Subtype.val) encodeFinTemporalWalk
        (knownSpanDet k) ∧
      ∀ x : {p : KnownSpanInput // KnownSpanValidFor k p},
        IsExplorationSchedule x.1.1.1 x.1.2 (knownSpanDet k x) := by
  refine ⟨computableInPolyTime_subtype_of_option (poly_knownSpanDetOpt k) fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨W, hW, _⟩ := knownSpanDetOpt_isSome x.2
    simp [knownSpanDet, hW]
  · obtain ⟨W, hW, hspec⟩ := knownSpanDetOpt_isSome x.2
    simpa [knownSpanDet, hW] using hspec

/-- Lemma 3.1: given `𝒢`, a spanning tree `T`, and a
starting vertex `v` satisfying `\tau(n, k, \Delta) \le` the number of `k`-edge-deficient
snapshots wrt `T`, an exploration schedule from `v` can be computed by a Las Vegas algorithm in
expected polynomial time, and deterministically in polynomial time for any constant `k > 0`. -/
theorem known_span_exploration :
    (∃ (coinLen : KnownSpanInput → ℕ)
       (trial : KnownSpanInput × List Bool → Option FinTemporalWalk)
       (pCoin : Polynomial ℕ)
       (alg : ProbAlg {p : KnownSpanInput // KnownSpanValid p} CoinStream FinTemporalWalk),
      ComputableInPolyTime encodeKnownSpanInput unaryUnit coinLen ∧
      (∀ x : {p : KnownSpanInput // KnownSpanValid p},
        coinLen x.1 ≤ pCoin.eval (encodeKnownSpanInput x.1).length) ∧
      (∀ (x : {p : KnownSpanInput // KnownSpanValid p}) (ω : CoinStream),
        IsExplorationSchedule x.1.1.1 x.1.2 (alg.out x ω)) ∧
      (∃ M : TM2ComputableInPolyTime
          (encodeProdList encodeKnownSpanInput (id : List Bool → List Bool))
          (encodeOptionList encodeFinTemporalWalk) trial,
        ∀ x : {p : KnownSpanInput // KnownSpanValid p}, ∀ᵐ ω ∂coinStreamMeasure,
          ∃ r y, trial (x.1, extractCoinBits (ω r) (coinLen x.1)) = some y ∧
            (∀ j < r, trial (x.1, extractCoinBits (ω j) (coinLen x.1)) = none) ∧
            alg.out x ω = y ∧
            alg.time x ω = (r + 1) * M.time.eval (encodeProdList encodeKnownSpanInput
              (id : List Bool → List Bool)
              (x.1, List.replicate (coinLen x.1) false)).length) ∧
      RunsInExpectedPolyTime coinStreamMeasure
        (fun x : {p : KnownSpanInput // KnownSpanValid p} ↦ (encodeKnownSpanInput x.1).length)
        alg) ∧
    (∀ k : ℕ, 0 < k →
      ∃ alg : {p : KnownSpanInput // KnownSpanValidFor k p} → FinTemporalWalk,
        ComputableInPolyTime (encodeKnownSpanInput ∘ Subtype.val) encodeFinTemporalWalk alg ∧
        ∀ x : {p : KnownSpanInput // KnownSpanValidFor k p},
          IsExplorationSchedule x.1.1.1 x.1.2 (alg x)) :=
  ⟨⟨knownSpanCoinLen, knownSpanTrial, _, knownSpanLasVegas,
    knownSpanLasVegas_correct.1, fun x ↦ knownSpanCoinLen_le_poly x.1,
    knownSpanLasVegas_correct.2.1, knownSpanLasVegas_correct.2.2.1,
    knownSpanLasVegas_correct.2.2.2⟩,
    fun k _ ↦ ⟨knownSpanDet k, (knownSpanDet_correct k).1, (knownSpanDet_correct k).2⟩⟩

end Papers.arxiv_2605_15833
