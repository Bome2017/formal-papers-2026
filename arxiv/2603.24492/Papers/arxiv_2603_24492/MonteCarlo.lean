module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.ComputePAlgorithm
public import Papers.arxiv_2603_24492.SampleVerifySpace
public import CslibFrontier.Foundations.Data.BitString.List
import Papers.arxiv_2603_24492.CycleCovers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Probability.BitString
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Monte-Carlo Algorithm for Partial Cycle Cover

This module implements the fair-coin edge-weight isolation algorithm on bipartite graphs and proves
**Theorem `theorem:partialcyclecover:bipartite`** (`main.tex:630-633`): a fair-coin multi-tape
probabilistic Turing machine solving `Partial Cycle Cover` on bipartite graphs with elimination
forest of depth `τ` in worst-case time `C · 4 ^ τ · (|input| + 1) ^ E`, all-branch workspace
`C · (|input| + 1) ^ E`, zero false positives, and false-negative probability at most `1 / 2`.

## Main definitions

* `Papers.«arxiv-2603.24492».PartialCycleCoverInput`, `encPartialCycleCoverInput`: binary-encoded
  input `(ef, k, ℓ)` for `Partial Cycle Cover`.
* `Papers.«arxiv-2603.24492».edgesList`, `edgeBitWidth`, `randBitCount`, `edgeIdx`,
  `decodedWeights`: canonical edge enumeration and fair-coin edge-weight decoder.
* `Papers.«arxiv-2603.24492».bipartitePccVerifier`, `bipartitePccCert`: deterministic seeded
  verifier and native Turing-machine certificate.

## Main results

* `Papers.«arxiv-2603.24492».adjN_eq_true_iff_adj`: agreement between `UGraphInstance.adjN` and
  `SimpleGraph.Adj` on in-bounds vertices.
* `Papers.«arxiv-2603.24492».bipartitePccCert_factorTimePolySpace`: `4 ^ τ · poly(|input|)` time
  and polynomial space certificate for `bipartitePccVerifier`.
* `Papers.«arxiv-2603.24492».bipartitePccVerifier_sound`: zero false positives and at least `1 / 2`
  acceptance probability on bipartite graphs via the Isolation Lemma.
* `Papers.«arxiv-2603.24492».theorem_partialcyclecover_bipartite`: **Theorem
  `theorem:partialcyclecover:bipartite`** (`main.tex:630-633`).
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib Cslib.Complexity Cslib.GenericRAM
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraphMC (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-! ### Encoded `PartialCycleCoverInput` and fair-coin edge-weight decoder -/

/-- Encoded input `(ef, k, ℓ)` for `Partial Cycle Cover` given an elimination forest `ef`. -/
@[ext]
structure PartialCycleCoverInput where
  /-- Graph paired with its elimination-forest parent array. -/
  ef : ElimForestInput
  /-- Maximum number of cycles `k`. -/
  k : ℕ
  /-- Target number of covered vertices `ℓ`. -/
  ℓ : ℕ

/-- Adjacency query `G.adjN u v = true` agrees with `G.graph.Adj` on in-bounds vertices. -/
theorem adjN_eq_true_iff_adj (G : UGraphInstance) {u v : ℕ} (hu : u < G.n) (hv : v < G.n) :
    G.adjN u v = true ↔ G.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [UGraphInstance.adjN, hu, hv]

/-- Canonical binary encoding of `PartialCycleCoverInput`. -/
@[expose]
def encPartialCycleCoverInput : PartialCycleCoverInput ↪ List Bool :=
  ⟨fun x => encPair encElimForestInput (encPair encNat encNat) (x.ef, (x.k, x.ℓ)), by
    rintro ⟨e₁, k₁, l₁⟩ ⟨e₂, k₂, l₂⟩ h
    have hp := (encPair encElimForestInput (encPair encNat encNat)).injective h
    simp only [Prod.mk.injEq] at hp
    exact PartialCycleCoverInput.ext hp.1 hp.2.1 hp.2.2⟩

theorem encPartialCycleCoverInput_apply (x : PartialCycleCoverInput) :
    encPartialCycleCoverInput x =
      encPair encElimForestInput (encPair encNat encNat) (x.ef, (x.k, x.ℓ)) := rfl

theorem pccInput_ef_polyTime :
    ComputableInPolyTime (fun x : PartialCycleCoverInput => x.ef)
      encPartialCycleCoverInput encElimForestInput :=
  ((fst encElimForestInput (encPair encNat encNat)).comp
    (of_eq (f := fun x : PartialCycleCoverInput => (x.ef, (x.k, x.ℓ)))
      (encIn := encPartialCycleCoverInput)
      (encOut := encPair encElimForestInput (encPair encNat encNat)) fun _ => rfl)).of_enc_eq
        fun _ => rfl

theorem pccInput_k_polyTime :
    ComputableInPolyTime (fun x : PartialCycleCoverInput => x.k)
      encPartialCycleCoverInput encNat :=
  ((snd encElimForestInput (encPair encNat encNat)).fst'.comp
    (of_eq (f := fun x : PartialCycleCoverInput => (x.ef, (x.k, x.ℓ)))
      (encIn := encPartialCycleCoverInput)
      (encOut := encPair encElimForestInput (encPair encNat encNat)) fun _ => rfl)).of_enc_eq
        fun _ => rfl

theorem pccInput_l_polyTime :
    ComputableInPolyTime (fun x : PartialCycleCoverInput => x.ℓ)
      encPartialCycleCoverInput encNat :=
  ((snd encElimForestInput (encPair encNat encNat)).snd'.comp
    (of_eq (f := fun x : PartialCycleCoverInput => (x.ef, (x.k, x.ℓ)))
      (encIn := encPartialCycleCoverInput)
      (encOut := encPair encElimForestInput (encPair encNat encNat)) fun _ => rfl)).of_enc_eq
        fun _ => rfl

/-- Ordered list of undirected edges `(u, v)` with `u < v` in `G`. -/
@[expose]
def edgesList (G : UGraphInstance) : List (ℕ × ℕ) :=
  (List.range G.n).flatMap fun u =>
    ((List.range G.n).filter fun v => decide (u < v) && G.adjN u v).map fun v => (u, v)

theorem mem_edgesList_iff (G : UGraphInstance) (u v : ℕ) :
    (u, v) ∈ edgesList G ↔ u < G.n ∧ v < G.n ∧ u < v ∧ G.adjN u v = true := by
  simp only [edgesList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu', v', ⟨hv', hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hu', hv', hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩

theorem edgesList_nodup (G : UGraphInstance) : (edgesList G).Nodup := by
  unfold edgesList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun a b h => by simpa using h
  · refine List.nodup_range.pairwise_of_forall_ne fun u _ u' _ hne => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hne (congrArg Prod.fst h2).symm

theorem edgesList_length_eq_card_edgeFinset (G : UGraphInstance) :
    (edgesList G).length = G.graph.edgeFinset.card := by
  rw [← List.toFinset_card_of_nodup (edgesList_nodup G)]
  refine Finset.card_bij
    (fun p hp =>
      let h := (mem_edgesList_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
      s((⟨p.1, h.1⟩ : Fin G.n), ⟨p.2, h.2.1⟩))
    (fun p hp => by
      have h := (mem_edgesList_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
      exact SimpleGraph.mem_edgeFinset.mpr ((adjN_eq_true_iff_adj G h.1 h.2.1).mp h.2.2.2))
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := (mem_edgesList_iff G p₁.1 p₁.2).mp (List.mem_toFinset.mp hp₁)
      have h2 := (mem_edgesList_iff G p₂.1 p₂.2).mp (List.mem_toFinset.mp hp₂)
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have ha' : p₁.1 = p₂.2 := congrArg Fin.val ha
        have hb' : p₁.2 = p₂.1 := congrArg Fin.val hb
        omega)
    (fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        have hne : a.1 ≠ b.1 := fun h => hadj.ne (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(a.1, b.1), List.mem_toFinset.mpr
            ((mem_edgesList_iff G a.1 b.1).mpr ⟨a.isLt, b.isLt, hlt,
              (adjN_eq_true_iff_adj G a.isLt b.isLt).mpr hadj⟩), rfl⟩
        · refine ⟨(b.1, a.1), List.mem_toFinset.mpr
            ((mem_edgesList_iff G b.1 a.1).mpr ⟨b.isLt, a.isLt, hgt,
              (adjN_eq_true_iff_adj G b.isLt a.isLt).mpr hadj.symm⟩), Sym2.eq_swap⟩)

theorem edgesList_length_le_sq (G : UGraphInstance) : (edgesList G).length ≤ G.n * G.n := by
  have h1 : (edgesList G).length ≤ (List.range G.n).length * (List.range G.n).length := by
    unfold edgesList
    calc ((List.range G.n).flatMap _).length
        = ((List.range G.n).map fun u =>
            (((List.range G.n).filter fun v => decide (u < v) && G.adjN u v).map
              fun v => (u, v)).length).sum := List.length_flatMap
      _ ≤ ((List.range G.n).map fun _ => (List.range G.n).length).sum := by
          refine List.sum_le_sum fun u _ => ?_
          rw [List.length_map]
          exact List.length_filter_le _ _
      _ = (List.range G.n).length * (List.range G.n).length := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
  simpa [List.length_range] using h1

theorem edgesList_polyTime :
    ComputableInPolyTime edgesList encUGraph (encList (encPair encUnary encUnary)) := by
  unfold edgesList
  have hrange : ComputableInPolyTime (fun G : UGraphInstance => List.range G.n)
      encUGraph (encList encUnary) := range.comp ugraphN_polyTime
  refine flatMapWithInput hrange ?_
  let enc1 := encPair encUGraph encUnary
  have hG : ComputableInPolyTime (fun p : UGraphInstance × ℕ => p.1) enc1 encUGraph := fst _ _
  have hr2 : ComputableInPolyTime (fun p : UGraphInstance × ℕ => List.range p.1.n)
      enc1 (encList encUnary) := range.comp (ugraphN_polyTime.comp hG)
  have hfilt : ComputableInPolyTime
      (fun p : UGraphInstance × ℕ =>
        (List.range p.1.n).filter fun v => decide (p.2 < v) && p.1.adjN p.2 v)
      enc1 (encList encUnary) := by
    refine filterWithInput hr2 ?_
    let enc2 := encPair enc1 encUnary
    have hp1 : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1) enc2 enc1 := fst _ _
    have hv : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.2) enc2 encUnary :=
      snd _ _
    have hlt := unary_lt' hp1.snd' hv
    have hadj := ugraphAdjN_polyTime.comp (hp1.fst'.prod (hp1.snd'.prod hv))
    exact (bool_and' hlt hadj).of_enc_eq fun _ => by simp only [Function.comp_apply]
  refine mapWithInput hfilt ?_
  exact ((fst enc1 encUnary).snd'.prod (snd enc1 encUnary)).of_enc_eq fun _ => rfl

/-- Number of random bits per edge: `b = (2 * m).size`, ensuring `2 * m < 2 ^ b ≤ 4 * m + 1`. -/
@[expose]
def edgeBitWidth (G : UGraphInstance) : ℕ :=
  (2 * (edgesList G).length).size

/-- Total number of fair coin flips `m * b` used to assign edge weights on `G`. -/
@[expose]
def randBitCount (G : UGraphInstance) : ℕ :=
  (edgesList G).length * edgeBitWidth G

theorem two_mul_edges_lt_two_pow_edgeBitWidth (G : UGraphInstance) :
    2 * (edgesList G).length < 2 ^ edgeBitWidth G :=
  Nat.lt_size_self _

theorem two_pow_edgeBitWidth_le_weightCap (G : UGraphInstance) :
    2 ^ edgeBitWidth G ≤ weightCap 4 2 G.n := by
  unfold edgeBitWidth
  set m := (edgesList G).length
  have hm : m ≤ G.n * G.n := edgesList_length_le_sq G
  by_cases hm0 : m = 0
  · simp only [hm0, Nat.mul_zero, Nat.size_zero, pow_zero]
    exact one_le_weightCap_four_two G.n
  · have hpos : 0 < 2 * m := by omega
    have hsz : 1 ≤ (2 * m).size := Nat.size_pos.mpr hpos
    have hpow : 2 ^ ((2 * m).size - 1) ≤ 2 * m :=
      Nat.lt_size.mp (by omega : (2 * m).size - 1 < (2 * m).size)
    have h2 : 2 ^ (2 * m).size ≤ 4 * m := by
      rw [show (2 * m).size = ((2 * m).size - 1) + 1 by omega, pow_succ]
      omega
    exact h2.trans (four_mul_le_weightCap_four_two hm)

theorem edgeBitWidth_polyTime :
    ComputableInPolyTime edgeBitWidth encUGraph encUnary :=
  (binary_size.comp (binary_mul' (const (encOut := encNat) 2)
    (unary_to_binary.comp
      ((length_list (encPair encUnary encUnary)).comp edgesList_polyTime)))).of_enc_eq
        fun _ => by simp only [Function.comp_apply, edgeBitWidth]

theorem randBitCount_polyTime :
    ComputableInPolyTime randBitCount encUGraph encUnary :=
  (unary_mul.comp (((length_list (encPair encUnary encUnary)).comp edgesList_polyTime).prod
    edgeBitWidth_polyTime)).of_enc_eq fun _ => by simp only [Function.comp_apply, randBitCount]

/-- Index of undirected edge `{u, v}` in `edgesList G` (returning `0` if absent). -/
@[expose]
def edgeIdx (G : UGraphInstance) (u v : ℕ) : ℕ :=
  let a := min u v
  let b := max u v
  let es := edgesList G
  ((List.range es.length).filter fun idx =>
    let p := es.getD idx (0, 0)
    (p.1 == a) && (p.2 == b)).getD 0 0

theorem edgeIdx_eq_of_getElem (G : UGraphInstance) {idx : ℕ}
    (hidx : idx < (edgesList G).length) :
    edgeIdx G ((edgesList G)[idx]'hidx).1 ((edgesList G)[idx]'hidx).2 = idx := by
  set es := edgesList G
  set u := (es[idx]'hidx).1
  set v := (es[idx]'hidx).2
  have huv : u < v := ((mem_edgesList_iff G u v).mp (List.getElem_mem hidx)).2.2.1
  have hmin : min u v = u := Nat.min_eq_left (Nat.le_of_lt huv)
  have hmax : max u v = v := Nat.max_eq_right (Nat.le_of_lt huv)
  unfold edgeIdx
  dsimp only
  rw [hmin, hmax]
  let pred : ℕ → Bool := fun j =>
    let p := es.getD j (0, 0)
    (p.1 == u) && (p.2 == v)
  have hpred_iff : ∀ j < es.length, pred j = true ↔ j = idx := by
    intro j hj
    have hget : es.getD j (0, 0) = es[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    simp only [pred, hget, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have heq : es[j]'hj = es[idx]'hidx := Prod.ext h1 h2
      exact (List.Nodup.getElem_inj_iff (edgesList_nodup G)).mp heq
    · rintro rfl; exact ⟨rfl, rfl⟩
  have hfilt_eq : (List.range es.length).filter pred = [idx] := by
    have hnd : ((List.range es.length).filter pred).Nodup := List.nodup_range.filter _
    have hmem : ∀ j, j ∈ (List.range es.length).filter pred ↔ j = idx := by
      intro j
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun ⟨hj, hp⟩ => (hpred_iff j hj).mp hp,
        fun hj => hj ▸ ⟨hidx, (hpred_iff idx hidx).mpr rfl⟩⟩
    cases hf : (List.range es.length).filter pred with
    | nil =>
      have := (hmem idx).mpr rfl
      rw [hf] at this; cases this
    | cons a l =>
      have ha : a = idx := (hmem a).mp (by rw [hf]; simp)
      subst a
      cases l with
      | nil => rfl
      | cons b t =>
        have hb : b = idx := (hmem b).mp (by rw [hf]; simp)
        subst b
        rw [hf, List.nodup_cons] at hnd
        exact False.elim (hnd.1 (by simp))
  change ((List.range es.length).filter pred).getD 0 0 = idx
  rw [hfilt_eq]
  rfl

theorem edgeIdx_comm (G : UGraphInstance) (u v : ℕ) : edgeIdx G u v = edgeIdx G v u := by
  unfold edgeIdx
  rw [Nat.min_comm, Nat.max_comm]

theorem edgeIdx_polyTime :
    ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => edgeIdx q.1.1 q.1.2 q.2)
      (encPair (encPair encUGraph encUnary) encUnary) encUnary := by
  let enc := encPair (encPair encUGraph encUnary) encUnary
  have hG : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1.1) enc encUGraph :=
    (fst _ _).fst'
  have hes : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => edgesList q.1.1)
      enc (encList (encPair encUnary encUnary)) := edgesList_polyTime.comp hG
  have hrange := range.comp ((length_list (encPair encUnary encUnary)).comp hes)
  have hfilt : ComputableInPolyTime
      (fun q : (UGraphInstance × ℕ) × ℕ =>
        (List.range (edgesList q.1.1).length).filter fun idx =>
          let p := (edgesList q.1.1).getD idx (0, 0)
          (p.1 == min q.1.2 q.2) && (p.2 == max q.1.2 q.2))
      enc (encList encUnary) := by
    refine filterWithInput hrange ?_
    let enc2 := encPair enc encUnary
    have hq : ComputableInPolyTime (fun r : ((UGraphInstance × ℕ) × ℕ) × ℕ => r.1) enc2 enc :=
      fst _ _
    have hidx : ComputableInPolyTime (fun r : ((UGraphInstance × ℕ) × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hu2 := hq.fst'.snd'
    have hv2 := hq.snd'
    have hmin := (unary_le' hu2 hv2).ite' hu2 hv2
    have hmax := (unary_le' hu2 hv2).ite' hv2 hu2
    have hp := listGetDWithInput (hes.comp hq) hidx (0, 0)
    have htest := bool_and' (unary_beq hp.fst' hmin) (unary_beq hp.snd' hmax)
    exact htest.of_enc_eq fun r => by
      simp only [Function.comp_apply]
      congr 1
      have h1 : (if decide (r.1.1.2 ≤ r.1.2) = true then r.1.1.2 else r.1.2) =
          min r.1.1.2 r.1.2 := by
        by_cases h : r.1.1.2 ≤ r.1.2
        · simp [h]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
      have h2 : (if decide (r.1.1.2 ≤ r.1.2) = true then r.1.2 else r.1.1.2) =
          max r.1.1.2 r.1.2 := by
        by_cases h : r.1.1.2 ≤ r.1.2
        · simp [h]
        · simp [h, Nat.max_eq_left (Nat.le_of_not_le h)]
      rw [h1, h2]
  exact (listGetDWithInput hfilt (const (encOut := encUnary) 0) 0).of_enc_eq fun _ => by
    simp only [edgeIdx]

/-- Flat `n × n` edge-weight table decoded from a random bitstring `randBits` (`1 + binaryValue`
per `edgeBitWidth G`-bit chunk). -/
@[expose]
def decodedWeights (G : UGraphInstance) (randBits : List Bool) : List ℕ :=
  let b := edgeBitWidth G
  (List.range G.n).flatMap fun u =>
    (List.range G.n).map fun v =>
      if G.adjN u v then
        1 + Cslib.BitString.binaryValue (Cslib.BitString.listRow b (edgeIdx G u v) randBits)
      else 0

theorem rawEdgeWeight_decodedWeights (G : UGraphInstance) (randBits : List Bool)
    {u v : Fin G.n} (hadj : G.graph.Adj u v) :
    rawEdgeWeight G.n (decodedWeights G randBits) u.1 v.1 =
      1 + Cslib.BitString.binaryValue
        (Cslib.BitString.listRow (edgeBitWidth G) (edgeIdx G u.1 v.1) randBits) := by
  have hrow_len : ∀ a : ℕ, ((List.range G.n).map fun v' =>
      if G.adjN a v' then
        1 + Cslib.BitString.binaryValue
          (Cslib.BitString.listRow (edgeBitWidth G) (edgeIdx G a v') randBits)
      else 0).length = G.n := fun _ => by simp
  have hget : ∀ (a b : ℕ), a < G.n → b < G.n →
      (decodedWeights G randBits).getD (a * G.n + b) 0 =
        if G.adjN a b then
          1 + Cslib.BitString.binaryValue
            (Cslib.BitString.listRow (edgeBitWidth G) (edgeIdx G a b) randBits)
        else 0 := by
    intro a b ha hb
    let rowFn : ℕ → List ℕ := fun r =>
      (List.range G.n).map fun c =>
        if G.adjN r c then
          1 + Cslib.BitString.binaryValue
            (Cslib.BitString.listRow (edgeBitWidth G) (edgeIdx G r c) randBits)
        else 0
    have hflat : ∀ (k : ℕ), a < k →
        ((List.range k).flatMap rowFn).getD (a * G.n + b) 0 = (rowFn a).getD b 0 := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro hak
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlenL : ((List.range k).flatMap rowFn).length = k * G.n := by
          rw [List.length_flatMap]
          have : (List.range k).map (fun r => (rowFn r).length) = List.replicate k G.n := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, rowFn]
            exact hrow_len i
          rw [this, List.sum_replicate, smul_eq_mul]
        by_cases hlt : a < k
        · have hidx : a * G.n + b < ((List.range k).flatMap rowFn).length := by
            rw [hlenL]; nlinarith
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
            ← List.getD_eq_getElem?_getD]
          exact ih hlt
        · have haeq : a = k := by omega
          subst haeq
          have hge : ((List.range a).flatMap rowFn).length ≤ a * G.n + b := by
            rw [hlenL]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlenL,
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have h1 := hflat G.n ha
    change (decodedWeights G randBits).getD (a * G.n + b) 0 = (rowFn a).getD b 0 at h1
    rw [h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem
        (by simp only [rowFn, List.length_map, List.length_range]; exact hb : b < (rowFn a).length),
      Option.getD_some]
    simp [rowFn]
  refine rawEdgeWeight_eq_of_getD_eq ?_ ?_
  · rw [hget u.1 v.1 u.isLt v.isLt, (adjN_eq_true_iff_adj G u.isLt v.isLt).mpr hadj]
    rfl
  · rw [hget v.1 u.1 v.isLt u.isLt, (adjN_eq_true_iff_adj G v.isLt u.isLt).mpr hadj.symm,
      edgeIdx_comm G v.1 u.1]
    rfl

theorem decodedWeights_le_weightCap (G : UGraphInstance) (randBits : List Bool)
    (e : Sym2 (Fin G.n)) (he : e ∈ G.graph.edgeFinset) :
    Sym2.lift ⟨fun a b => rawEdgeWeight G.n (decodedWeights G randBits) a.1 b.1,
      fun a b => rawEdgeWeight_comm G.n (decodedWeights G randBits) a.1 b.1⟩ e ≤
      weightCap 4 2 G.n := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.graph.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    change rawEdgeWeight G.n (decodedWeights G randBits) u.1 v.1 ≤ weightCap 4 2 G.n
    rw [rawEdgeWeight_decodedWeights G randBits hadj]
    have hlt := Cslib.BitString.binaryValue_lt_two_pow
      (Cslib.BitString.listRow (edgeBitWidth G) (edgeIdx G u.1 v.1) randBits)
    rw [Cslib.BitString.length_listRow] at hlt
    have hcap := two_pow_edgeBitWidth_le_weightCap G
    omega

theorem decodedWeights_polyTime :
    ComputableInPolyTime (fun p : UGraphInstance × List Bool => decodedWeights p.1 p.2)
      (encPair encUGraph encBits) (encList encNat) := by
  let enc := encPair encUGraph encBits
  have hG : ComputableInPolyTime (fun p : UGraphInstance × List Bool => p.1) enc encUGraph :=
    fst _ _
  have hrange : ComputableInPolyTime (fun p : UGraphInstance × List Bool => List.range p.1.n)
      enc (encList encUnary) := range.comp (ugraphN_polyTime.comp hG)
  have hinner : ComputableInPolyTime
      (fun q : (UGraphInstance × List Bool) × ℕ =>
        (List.range q.1.1.n).map fun v =>
          if q.1.1.adjN q.2 v then
            1 + Cslib.BitString.binaryValue
              (Cslib.BitString.listRow (edgeBitWidth q.1.1) (edgeIdx q.1.1 q.2 v) q.1.2)
          else 0)
      (encPair enc encUnary) (encList encNat) := by
    let enc1 := encPair enc encUnary
    have hp : ComputableInPolyTime (fun q : (UGraphInstance × List Bool) × ℕ => q.1) enc1 enc :=
      fst _ _
    have hr2 : ComputableInPolyTime
        (fun q : (UGraphInstance × List Bool) × ℕ => List.range q.1.1.n)
        enc1 (encList encUnary) := range.comp (ugraphN_polyTime.comp hp.fst')
    refine mapWithInput hr2 ?_
    let enc2 := encPair enc1 encUnary
    have hq : ComputableInPolyTime (fun r : ((UGraphInstance × List Bool) × ℕ) × ℕ => r.1)
        enc2 enc1 := fst _ _
    have hv : ComputableInPolyTime (fun r : ((UGraphInstance × List Bool) × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hG2 := hq.fst'.fst'
    have hbits := hq.fst'.snd'
    have hu2 := hq.snd'
    have hadj := ugraphAdjN_polyTime.comp (hG2.prod (hu2.prod hv))
    have hb := edgeBitWidth_polyTime.comp hG2
    have hidx := edgeIdx_polyTime.comp ((hG2.prod hu2).prod hv)
    have hrow := bitsRowWithInput hb hidx hbits
    have hval := binary_add' (const (encOut := encNat) 1) (bitsBinaryValue.comp hrow)
    exact (hadj.ite' hval (const (encOut := encNat) 0)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  exact (flatMapWithInput
    (f := fun (p : UGraphInstance × List Bool) (u : ℕ) =>
      (List.range p.1.n).map fun v =>
        if p.1.adjN u v then
          1 + Cslib.BitString.binaryValue
            (Cslib.BitString.listRow (edgeBitWidth p.1) (edgeIdx p.1 u v) p.2)
        else 0)
    hrange hinner).of_enc_eq fun _ => by
      simp only [decodedWeights]

/-! ### Bipartite Partial Cycle Cover verifier and Theorem `theorem:partialcyclecover:bipartite` -/

/-- State carried across the `w`-loop in `bipartitePccVerifier`:
`((ef, weights), ((ℓ, powK), found))`. -/
abbrev PccLoopState := (ElimForestInput × List ℕ) × ((ℕ × ℕ) × Bool)

/-- Canonical encoding of `PccLoopState`. -/
@[expose]
def encPccLoopState : PccLoopState ↪ List Bool :=
  encPair (encPair encElimForestInput (encList encNat))
    (encPair (encPair encNat encNat) encBool)

/-- One iteration of the weight loop in Theorem `theorem:partialcyclecover:bipartite`:
test whether `|ℳ_{w, ℓ}| ≢ 0 (mod 2 ^ (min n k + 1))`. -/
@[expose]
def pccLoopBody (p : ℕ × PccLoopState) : PccLoopState :=
  let w := p.1
  let st := p.2
  let ef := st.1.1
  let weights := st.1.2
  let ℓ := st.2.1.1
  let powK := st.2.1.2
  let found := st.2.2
  let cnt := wdpmAlgo 4 2 ⟨ef, weights, w, ℓ⟩
  ((ef, weights), ((ℓ, powK), found || (cnt % powK != 0)))

/-- Deterministic seeded verifier for **Theorem `theorem:partialcyclecover:bipartite`**
(`main.tex:630-633`): decodes `randBits` into edge weights in `{1, ..., 2 ^ b}` and checks whether
`|ℳ_{w, ℓ}| ≢ 0 (mod 2 ^ (min n k + 1))` for some `w ∈ {0, ..., (min n ℓ) * weightCap 4 2 n}`.
Starting at `w = 0` also handles the empty cover `ℓ = 0` cleanly. -/
@[expose]
def bipartitePccVerifier (p : PartialCycleCoverInput × List Bool) : Bool :=
  let x := p.1
  let n := x.ef.graph.n
  if isValidElimForestBool x.ef && decide (x.ℓ ≤ n) && (x.ℓ % 2 == 0) then
    let weights := decodedWeights x.ef.graph p.2
    let lU := min n x.ℓ
    let count := lU * weightCap 4 2 n + 1
    let powK := 2 ^ (min n x.k + 1)
    let init : PccLoopState := ((x.ef, weights), ((x.ℓ, powK), false))
    (IndexFold.run pccLoopBody count init).2.2.2
  else false

private theorem pccLoopToWdpm_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × PccLoopState =>
        (⟨p.2.1.1, p.2.1.2, p.1, p.2.2.1.1⟩ : WdpmInput))
      (encPair encNat encPccLoopState) encWdpmInput := by
  let enc := encPair encNat encPccLoopState
  have hw : ComputableInPolyTime (fun p : ℕ × PccLoopState => p.1) enc encNat := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × PccLoopState => p.2) enc encPccLoopState :=
    snd _ _
  exact wdpmInput_mk_polyTime hst.fst'.fst' hst.fst'.snd' hw hst.snd'.fst'.fst'

/-- Native certificate for `pccLoopBody`. -/
noncomputable def pccLoopBodyCert :
    NativeCertificate pccLoopBody (encPair encNat encPccLoopState) encPccLoopState :=
  let enc := encPair encNat encPccLoopState
  let hcnt : NativeCertificate
      (fun p : ℕ × PccLoopState => wdpmAlgo 4 2 ⟨p.2.1.1, p.2.1.2, p.1, p.2.2.1.1⟩) enc encNat :=
    (wdpmCertificate 4 2).comp (NativeCertificate.ofPolyTime pccLoopToWdpm_polyTime)
  let hpost : ComputableInPolyTime
      (fun q : (ℕ × PccLoopState) × ℕ =>
        let st := q.1.2
        ((st.1.1, st.1.2), ((st.2.1.1, st.2.1.2), st.2.2 || (q.2 % st.2.1.2 != 0))))
      (encPair enc encNat) encPccLoopState := by
    let enc2 := encPair enc encNat
    have h1 : ComputableInPolyTime (fun q : (ℕ × PccLoopState) × ℕ => q.1) enc2 enc := fst _ _
    have h2 : ComputableInPolyTime (fun q : (ℕ × PccLoopState) × ℕ => q.2) enc2 encNat := snd _ _
    have hst := h1.snd'
    have hmod := binary_mod' h2 hst.snd'.fst'.snd'
    have hne := hmod.bne (const (encOut := encNat) 0)
    have hnew := bool_or' hst.snd'.snd' hne
    exact (hst.fst'.prod (hst.snd'.fst'.prod hnew)).of_enc_eq fun _ => by
      simp only [encPccLoopState]
  ((NativeCertificate.ofPolyTime hpost).comp ((NativeCertificate.ofPolyTime id').prod hcnt)).congr
    fun _ => rfl

theorem pccLoopBodyCert_factorTimePolySpace :
    pccLoopBodyCert.FactorTimePolySpace (fun p => 4 ^ tauEst p.2.1.1) := by
  unfold pccLoopBodyCert
  dsimp only
  refine NativeCertificate.FactorTimePolySpace.congr ?_ _
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun (p : ℕ × PccLoopState) => Nat.one_le_pow (tauEst p.2.1.1) 4 (by omega)) _
  have h1 := NativeCertificate.FactorTimePolySpace.ofPolyTime
    (id' (encIn := encPair encNat encPccLoopState))
  have h2 := (wdpmCertificate_factorTimePolySpace 4 2).comp_polyPre
    (K₂ := fun w : WdpmInput => 4 ^ tauEst w.ef)
    pccLoopToWdpm_polyTime
    (fun (p : ℕ × PccLoopState) => Nat.one_le_pow (tauEst p.2.1.1) 4 (by omega))
  exact (h1.prod h2).mono_const 2 (K' := fun p : ℕ × PccLoopState => 4 ^ tauEst p.2.1.1) fun p => by
    dsimp only; have := Nat.one_le_pow (tauEst p.2.1.1) 4 (by omega); omega

/-- Prefix invariant of `IndexFold.run pccLoopBody`: only the single `found : Bool` bit changes,
and it records `∃ w < j, wdpmAlgo 4 2 ... % powK ≠ 0`. -/
private theorem pccLoop_prefix_inv (ef : ElimForestInput) (weights : List ℕ) (ℓ powK : ℕ) :
    ∀ j,
      let st := (IndexFold.run pccLoopBody j ((ef, weights), ((ℓ, powK), false))).2
      st.1 = (ef, weights) ∧ st.2.1 = (ℓ, powK) ∧
      (st.2.2 = true ↔ ∃ w < j, wdpmAlgo 4 2 ⟨ef, weights, w, ℓ⟩ % powK ≠ 0) := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    simp
  | succ j ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hidx := IndexFold.run_index pccLoopBody j ((ef, weights), ((ℓ, powK), false))
    rw [IndexFold.run_succ, IndexFold.step]
    set st0 := IndexFold.run pccLoopBody j ((ef, weights), ((ℓ, powK), false))
    change (pccLoopBody st0).1 = (ef, weights) ∧ (pccLoopBody st0).2.1 = (ℓ, powK) ∧
      ((pccLoopBody st0).2.2 = true ↔ _)
    have h11 : st0.2.1.1 = ef := congrArg Prod.fst h1
    have h12 : st0.2.1.2 = weights := congrArg Prod.snd h1
    have h21 : st0.2.2.1.1 = ℓ := congrArg Prod.fst h2
    have h22 : st0.2.2.1.2 = powK := congrArg Prod.snd h2
    unfold pccLoopBody
    dsimp only
    rw [h11, h12, h21, h22, hidx]
    refine ⟨rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, h3]
    constructor
    · rintro (⟨w, hw, hne⟩ | hne)
      · exact ⟨w, Nat.lt_succ_of_lt hw, hne⟩
      · exact ⟨j, Nat.lt_succ_self j, hne⟩
    · rintro ⟨w, hw, hne⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | rfl
      · exact Or.inl ⟨w, hlt, hne⟩
      · exact Or.inr hne

private theorem pccLoopInit_polyTime :
    ComputableInPolyTime
      (fun p : PartialCycleCoverInput × List Bool =>
        (((p.1.ef, decodedWeights p.1.ef.graph p.2),
          ((p.1.ℓ, 2 ^ (min p.1.ef.graph.n p.1.k + 1)), false)) : PccLoopState))
      (encPair encPartialCycleCoverInput encBits) encPccLoopState := by
  let enc := encPair encPartialCycleCoverInput encBits
  have hx : ComputableInPolyTime (fun p : PartialCycleCoverInput × List Bool => p.1)
      enc encPartialCycleCoverInput := fst _ _
  have hbits : ComputableInPolyTime (fun p : PartialCycleCoverInput × List Bool => p.2)
      enc encBits := snd _ _
  have hef := pccInput_ef_polyTime.comp hx
  have hk := pccInput_k_polyTime.comp hx
  have hl := pccInput_l_polyTime.comp hx
  have hG := elimForestInput_graph_polyTime.comp hef
  have hn := ugraphN_polyTime.comp hG
  have hwts := decodedWeights_polyTime.comp (hG.prod hbits)
  have hkU := unary_add.comp ((binary_min_unary' hn hk).prod (const (encOut := encUnary) 1))
  have hpowK := binary_two_pow.comp hkU
  exact ((hef.prod hwts).prod ((hl.prod hpowK).prod (const (encOut := encBool) false))).of_enc_eq
    fun _ => by simp only [Function.comp_apply, encPccLoopState]

/-- Native certificate for `bipartitePccVerifier`. -/
noncomputable def bipartitePccCert :
    NativeCertificate bipartitePccVerifier (encPair encPartialCycleCoverInput encBits) encBool :=
  let enc := encPair encPartialCycleCoverInput encBits
  let hcond : ComputableInPolyTime
      (fun p : PartialCycleCoverInput × List Bool =>
        isValidElimForestBool p.1.ef && decide (p.1.ℓ ≤ p.1.ef.graph.n) && (p.1.ℓ % 2 == 0))
      enc encBool := by
    have hx : ComputableInPolyTime (fun p : PartialCycleCoverInput × List Bool => p.1)
        enc encPartialCycleCoverInput := fst _ _
    have hef := pccInput_ef_polyTime.comp hx
    have hl := pccInput_l_polyTime.comp hx
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have h1 := isValidElimForestBool_polyTime.comp hef
    have h2 := binary_le' hl (unary_to_binary.comp hn)
    have h3 := (binary_mod' hl (const (encOut := encNat) 2)).beq (const (encOut := encNat) 0)
    exact (bool_and' (bool_and' h1 h2) h3).of_enc_eq fun _ => by simp only [Function.comp_apply]
  let hcnt : ComputableInPolyTime
      (fun p : PartialCycleCoverInput × List Bool =>
        min p.1.ef.graph.n p.1.ℓ * weightCap 4 2 p.1.ef.graph.n + 1)
      enc encNat := by
    have hx : ComputableInPolyTime (fun p : PartialCycleCoverInput × List Bool => p.1)
        enc encPartialCycleCoverInput := fst _ _
    have hef := pccInput_ef_polyTime.comp hx
    have hl := pccInput_l_polyTime.comp hx
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have hlU := binary_min_unary' hn hl
    have hcap : ComputableInPolyTime
        (fun p : PartialCycleCoverInput × List Bool => weightCap 4 2 p.1.ef.graph.n)
        enc encUnary :=
      weightCap_polyTime 4 2 hn
    exact (binary_add' (unary_to_binary.comp (unary_mul.comp (hlU.prod hcap)))
      (const (encOut := encNat) 1)).of_enc_eq fun _ => by simp only [Function.comp_apply]
  let hloop := IndexFold.certificate (NativeCertificate.ofPolyTime hcnt)
    (NativeCertificate.ofPolyTime pccLoopInit_polyTime) pccLoopBodyCert
  let hyes := (NativeCertificate.ofPolyTime
    ((snd encNat encPccLoopState).snd'.snd')).comp hloop
  NativeCertificate.branch (NativeCertificate.ofPolyTime hcond) hyes (NativeCertificate.const false)

/-- **`bipartitePccCert` runs in time `4 ^ tauEst · poly(|input|)` and polynomial space** on every
pair `(x, randBits)`. -/
theorem bipartitePccCert_factorTimePolySpace :
    bipartitePccCert.FactorTimePolySpace (fun p => 4 ^ tauEst p.1.ef) := by
  unfold bipartitePccCert
  dsimp only
  let enc := encPair encPartialCycleCoverInput encBits
  have hn_le : ∀ p : PartialCycleCoverInput × List Bool, p.1.ef.graph.n ≤ (enc p).length := by
    intro p
    have h1 : p.1.ef.graph.n ≤ (encUGraph p.1.ef.graph).length := by
      rw [encUGraph_apply, UGraphInstance.length_encode]; omega
    have h2 : (encUGraph p.1.ef.graph).length ≤ (encElimForestInput p.1.ef).length := by
      rw [encElimForestInput_apply, length_encPair]; dsimp only; omega
    have h3 : (encElimForestInput p.1.ef).length ≤ (encPartialCycleCoverInput p.1).length := by
      rw [encPartialCycleCoverInput_apply, length_encPair]; dsimp only; omega
    have h4 : (encPartialCycleCoverInput p.1).length ≤ (enc p).length := by
      rw [length_encPair]; omega
    omega
  refine NativeCertificate.FactorTimePolySpace.branch
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime _).mono
      (K' := fun p : PartialCycleCoverInput × List Bool => 4 ^ tauEst p.1.ef)
      fun p => Nat.one_le_pow (tauEst p.1.ef) 4 (by omega))
    ?yes (fun _ _ => le_rfl)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.const_isPolynomial (eb := encBool) false)).mono
      (K' := fun p : PartialCycleCoverInput × List Bool => 4 ^ tauEst p.1.ef)
      fun p => Nat.one_le_pow (tauEst p.1.ef) 4 (by omega))
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun (p : PartialCycleCoverInput × List Bool) => Nat.one_le_pow (tauEst p.1.ef) 4 (by omega)) _
  have hcnt_poly : PolyBounded (fun p : PartialCycleCoverInput × List Bool => (enc p).length)
      (fun p => min p.1.ef.graph.n p.1.ℓ * weightCap 4 2 p.1.ef.graph.n + 1) := by
    have hL : PolyBounded (fun p : PartialCycleCoverInput × List Bool => (enc p).length)
        (fun p => (enc p).length * (4 * ((enc p).length + 1) ^ 2) + 1) :=
      (PolyBounded.self.mul
        ((PolyBounded.const 4).mul ((PolyBounded.self.add (.const 1)).pow 2))).add (.const 1)
    refine hL.mono fun p => ?_
    have hn := hn_le p
    have hmin : min p.1.ef.graph.n p.1.ℓ ≤ (enc p).length := (Nat.min_le_left _ _).trans hn
    have hcap : weightCap 4 2 p.1.ef.graph.n ≤ 4 * ((enc p).length + 1) ^ 2 :=
      weightCap_le_of_le 4 2 hn
    exact Nat.add_le_add_right (Nat.mul_le_mul hmin hcap) 1
  have hinit_poly : PolyBounded (fun p : PartialCycleCoverInput × List Bool => (enc p).length)
      (fun p => (encPccLoopState ((p.1.ef, decodedWeights p.1.ef.graph p.2),
        ((p.1.ℓ, 2 ^ (min p.1.ef.graph.n p.1.k + 1)), false))).length + 2) :=
    (pccLoopInit_polyTime.polyBounded_length).add (.const 2)
  exact IndexFold.certificate_factorTimePolySpace_of_polyBounded
    (NativeCertificate.ofPolyTime_isPolynomial _)
    (NativeCertificate.ofPolyTime_isPolynomial _)
    pccLoopBodyCert_factorTimePolySpace
    hcnt_poly
    (fun (p : PartialCycleCoverInput × List Bool) => Nat.one_le_pow (tauEst p.1.ef) 4 (by omega))
    hinit_poly
    (fun p j _ => by
      have h1 := (pccLoop_prefix_inv p.1.ef (decodedWeights p.1.ef.graph p.2) p.1.ℓ
        (2 ^ (min p.1.ef.graph.n p.1.k + 1)) j).1
      change 4 ^ tauEst (IndexFold.run pccLoopBody j _).2.1.1 ≤ 4 ^ tauEst p.1.ef
      rw [congrArg Prod.fst h1])
    (fun p j _ => by
      obtain ⟨h1, h2, _⟩ := pccLoop_prefix_inv p.1.ef (decodedWeights p.1.ef.graph p.2) p.1.ℓ
        (2 ^ (min p.1.ef.graph.n p.1.k + 1)) j
      set st := (IndexFold.run pccLoopBody j _).2
      have hb : (encBool st.2.2).length = (encBool false).length := by
        cases st.2.2 <;> rfl
      have hst2 : ((encPair (encPair encNat encNat) encBool) st.2).length =
          ((encPair (encPair encNat encNat) encBool)
            ((p.1.ℓ, 2 ^ (min p.1.ef.graph.n p.1.k + 1)), false)).length := by
        rw [length_encPair, h2, hb]
        symm
        exact length_encPair _
      have heq : (encPccLoopState st).length =
          (encPccLoopState ((p.1.ef, decodedWeights p.1.ef.graph p.2),
            ((p.1.ℓ, 2 ^ (min p.1.ef.graph.n p.1.k + 1)), false))).length := by
        rw [encPccLoopState, length_encPair, h1, hst2]
        symm
        exact length_encPair _
      omega)

/-! ### Exact equivalence between `Fin (m * b) → Bool` and `Fin m → Fin (2 ^ b)` -/

/-- Decode a bitstring `r : Fin (m * b) → Bool` into `m` uniform edge weights in `Fin (2 ^ b)`. -/
private def decodeEdgeWeights (m b : ℕ) (r : Fin (m * b) → Bool) : Fin m → Fin (2 ^ b) :=
  fun idx =>
    ⟨Cslib.BitString.binaryValue (Cslib.BitString.listRow b idx.1 (List.ofFn r)), by
      have hlen := Cslib.BitString.length_listRow b idx.1 (List.ofFn r)
      have hlt := Cslib.BitString.binaryValue_lt_two_pow
        (Cslib.BitString.listRow b idx.1 (List.ofFn r))
      rwa [hlen] at hlt⟩

private theorem decodeEdgeWeights_bijective (m b : ℕ) :
    Function.Bijective (decodeEdgeWeights m b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r₁ r₂ h => ?_, ?_⟩
  · funext k
    have hb_pos : 0 < b := by
      by_contra hb0
      have hb' : b = 0 := by omega
      have hzero : m * b = 0 := by rw [hb', Nat.mul_zero]
      have hk := lt_of_lt_of_eq k.isLt hzero
      omega
    have hidx_lt : k.1 / b < m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm m b))
    have hrem_lt : k.1 % b < b := Nat.mod_lt k.1 hb_pos
    have hval := congrArg Fin.val (congrFun h ⟨k.1 / b, hidx_lt⟩)
    dsimp only [decodeEdgeWeights] at hval
    have hrow_eq := Cslib.BitString.binaryValue_injective_of_length_eq
      (by simp [Cslib.BitString.length_listRow]) hval
    have hget := congrArg (fun l => l.getD (k.1 % b) false) hrow_eq
    rw [Cslib.BitString.getD_listRow hrem_lt, Cslib.BitString.getD_listRow hrem_lt] at hget
    have hdiv : k.1 / b * b + k.1 % b = k.1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k.1 b
    rw [hdiv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [k.isLt]),
      List.getElem?_eq_getElem (by simp [k.isLt])] at hget
    simpa using hget
  · simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- Semantic soundness of `bipartitePccVerifier` on bipartite graphs:
1. Zero false positives on every seed `randBits`.
2. Accepts on at least half of all `(randBitCount ef.graph)`-bit seeds when a cover exists. -/
theorem bipartitePccVerifier_sound {x : PartialCycleCoverInput} (hef : x.ef.IsValid)
    (hBip : x.ef.graph.graph.IsBipartite) :
    (¬HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
      ∀ randBits : List Bool, bipartitePccVerifier (x, randBits) = false) ∧
    (HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
      (1 / 2 : ENNReal) ≤
        ((Cslib.BitString.uniformList (randBitCount x.ef.graph)).map
          fun w => [bipartitePccVerifier (x, w)]) [true]) := by
  set G := x.ef.graph
  set n := G.n
  set es := edgesList G
  set m := es.length
  set b := edgeBitWidth G
  have hiff : ∀ randBits : List Bool,
      bipartitePccVerifier (x, randBits) = true ↔
        x.ℓ ≤ n ∧ x.ℓ % 2 = 0 ∧
        ∃ w < min n x.ℓ * weightCap 4 2 n + 1,
          let wFn : Sym2 (Fin n) → ℕ :=
            Sym2.lift ⟨fun a b => rawEdgeWeight n (decodedWeights G randBits) a.1 b.1,
              fun a b => rawEdgeWeight_comm n (decodedWeights G randBits) a.1 b.1⟩
          ¬(2 ^ (min n x.k + 1) ∣ (consistentMatchingPairs G.graph wFn w x.ℓ).card) := by
    intro randBits
    unfold bipartitePccVerifier
    dsimp only
    have hval : isValidElimForestBool x.ef = true := (isValidElimForestBool_iff x.ef).mpr hef
    by_cases hguard : (isValidElimForestBool x.ef && decide (x.ℓ ≤ n) && (x.ℓ % 2 == 0)) = true
    · rw [hguard, ite_eq_left rfl]
      simp only [hval, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
      rw [(pccLoop_prefix_inv x.ef (decodedWeights G randBits) x.ℓ
        (2 ^ (min n x.k + 1)) (min n x.ℓ * weightCap 4 2 n + 1)).2.2]
      refine ⟨fun ⟨w, hw, hne⟩ => ⟨hguard.1, hguard.2, w, hw, ?_⟩,
        fun ⟨_, _, w, hw, hndvd⟩ => ⟨w, hw, ?_⟩⟩
      · have heq := wdpmAlgo_eq_card_consistentMatchingPairs (C_N := 4) (d_N := 2)
          (x := ⟨x.ef, decodedWeights G randBits, w, x.ℓ⟩) hef
          (fun e he => decodedWeights_le_weightCap G randBits e he)
        rw [heq] at hne
        exact fun hdvd => hne (Nat.mod_eq_zero_of_dvd hdvd)
      · have heq := wdpmAlgo_eq_card_consistentMatchingPairs (C_N := 4) (d_N := 2)
          (x := ⟨x.ef, decodedWeights G randBits, w, x.ℓ⟩) hef
          (fun e he => decodedWeights_le_weightCap G randBits e he)
        rw [heq]
        exact fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod)
    · rw [Bool.eq_false_iff.mpr hguard, ite_eq_right Bool.false_ne_true]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨hl1, hl2, _⟩
      exact hguard (by simp [hval, hl1, hl2])
  constructor
  · intro hno randBits
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨_, _, w, _, hndvd⟩ := (hiff randBits).mp htrue
    have hempty : partialCycleCovers G.graph (min n x.k) x.ℓ = ∅ := by
      have hmin : partialCycleCovers G.graph (min n x.k) x.ℓ =
          partialCycleCovers G.graph x.k x.ℓ := by
        rw [Nat.min_comm]
        simpa [Fintype.card_fin] using partialCycleCovers_min_card G.graph x.k x.ℓ
      rw [hmin, Finset.eq_empty_iff_forall_notMem]
      intro C hC
      exact hno ⟨C, hC⟩
    exact hndvd (two_pow_dvd_card_consistentMatchingPairs_of_empty hBip hempty _ w)
  · intro ⟨C₀, hC₀⟩
    obtain ⟨hC₀cov, _, hC₀card⟩ := mem_partialCycleCovers.mp hC₀
    have hl_le : x.ℓ ≤ n := by
      rw [← hC₀card]
      simpa [Fintype.card_fin] using Finset.card_le_univ (edgeVerts C₀)
    have hl_even : x.ℓ % 2 = 0 := by
      obtain ⟨M₁, M₂, hcons, hunion⟩ :=
        exists_consistentMatchingPair_of_isBipartite hBip hC₀cov
      have hcardV := hcons.card_edgeVerts_union
      rw [hunion, hC₀card] at hcardV
      omega
    let edgeOfIdx : Fin m → Sym2 (Fin n) := fun idx =>
      let p := es[idx.1]'idx.isLt
      have hmem := (mem_edgesList_iff G p.1 p.2).mp (List.getElem_mem idx.isLt)
      s(⟨p.1, hmem.1⟩, ⟨p.2, hmem.2.1⟩)
    have hedgeOfIdx_inj : Function.Injective edgeOfIdx := by
      intro i j hij
      set pi := es[i.1]'i.isLt
      set pj := es[j.1]'j.isLt
      have hi := (mem_edgesList_iff G pi.1 pi.2).mp (List.getElem_mem i.isLt)
      have hj := (mem_edgesList_iff G pj.1 pj.2).mp (List.getElem_mem j.isLt)
      have hpeq : pi = pj := by
        rcases Sym2.eq_iff.mp hij with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
        · have ha' : pi.1 = pj.2 := congrArg Fin.val ha
          have hb' : pi.2 = pj.1 := congrArg Fin.val hb
          omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff (edgesList_nodup G)).mp hpeq)
    let liftC (S : Finset (Fin m)) : Finset (Sym2 (Fin n)) := S.image edgeOfIdx
    let F : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun S => liftC S ∈ partialCycleCovers G.graph (min n x.k) x.ℓ
    have hF_nonempty : F.Nonempty := by
      let S₀ : Finset (Fin m) := Finset.univ.filter fun idx => edgeOfIdx idx ∈ C₀
      refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hlift : liftC S₀ = C₀ := by
        ext e
        simp only [liftC, S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨idx, hmem, rfl⟩; exact hmem
        · intro heC₀
          have heG : e ∈ G.graph.edgeFinset := hC₀cov.1 heC₀
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
            have hne : a.1 ≠ b.1 := fun h => hadj.ne (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm : (a.1, b.1) ∈ es :=
                (mem_edgesList_iff G a.1 b.1).mpr
                  ⟨a.isLt, b.isLt, hlt, (adjN_eq_true_iff_adj G a.isLt b.isLt).mpr hadj⟩
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
              refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
              · have heq : edgeOfIdx ⟨idx, hidx⟩ = s(a, b) := by
                  simp only [edgeOfIdx, hget]
                rwa [heq]
              · simp only [edgeOfIdx, hget]
            · have hm : (b.1, a.1) ∈ es :=
                (mem_edgesList_iff G b.1 a.1).mpr
                  ⟨b.isLt, a.isLt, hgt, (adjN_eq_true_iff_adj G b.isLt a.isLt).mpr hadj.symm⟩
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
              refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
              · have heq : edgeOfIdx ⟨idx, hidx⟩ = s(a, b) := by
                  simp only [edgeOfIdx, hget]; exact Sym2.eq_swap
                rwa [heq]
              · simp only [edgeOfIdx, hget]; exact Sym2.eq_swap
      rw [hlift]
      have hmin : partialCycleCovers G.graph (min n x.k) x.ℓ =
          partialCycleCovers G.graph x.k x.ℓ := by
        rw [Nat.min_comm]
        simpa [Fintype.card_fin] using partialCycleCovers_min_card G.graph x.k x.ℓ
      rw [hmin]
      exact hC₀
    have _ : NeZero (2 ^ b) := ⟨Nat.ne_of_gt (Nat.two_pow_pos b)⟩
    have hN : 2 * Fintype.card (Fin m) ≤ 2 ^ b := by
      rw [Fintype.card_fin]
      exact Nat.le_of_lt (two_mul_edges_lt_two_pow_edgeBitWidth G)
    have hiso := isolation_lemma_half (U := Fin m) (N := 2 ^ b) hN hF_nonempty
    let goodW : Finset (Fin m → Fin (2 ^ b)) :=
      Finset.univ.filter fun w =>
        (Cslib.Probability.minWeightSets (fun y : Fin (2 ^ b) => y.val + 1) w F).card = 1
    let goodR : Finset (Fin (m * b) → Bool) :=
      Finset.univ.filter fun r => bipartitePccVerifier (x, List.ofFn r) = true
    have hmap_good : ∀ r : Fin (m * b) → Bool, decodeEdgeWeights m b r ∈ goodW → r ∈ goodR := by
      intro r hr
      simp only [goodW, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨Sstar, hSstar_eq⟩ := Finset.card_eq_one.mp hr
      have hSstar_mem : Sstar ∈ Cslib.Probability.minWeightSets
          (fun y : Fin (2 ^ b) => y.val + 1) (decodeEdgeWeights m b r) F := by
        rw [hSstar_eq]; exact Finset.mem_singleton_self Sstar
      have hSstar_F : Sstar ∈ F := (Cslib.Probability.mem_minWeightSets.mp hSstar_mem).1
      have hCstar_mem : liftC Sstar ∈ partialCycleCovers G.graph (min n x.k) x.ℓ :=
        (Finset.mem_filter.mp hSstar_F).2
      let wFn : Sym2 (Fin n) → ℕ :=
        Sym2.lift ⟨fun a c => rawEdgeWeight n (decodedWeights G (List.ofFn r)) a.1 c.1,
          fun a c => rawEdgeWeight_comm n (decodedWeights G (List.ofFn r)) a.1 c.1⟩
      have hw_agree : ∀ idx : Fin m,
          wFn (edgeOfIdx idx) = (decodeEdgeWeights m b r idx).val + 1 := by
        intro idx
        set p := es[idx.1]'idx.isLt
        have hmem := (mem_edgesList_iff G p.1 p.2).mp (List.getElem_mem idx.isLt)
        have hadj : G.graph.Adj ⟨p.1, hmem.1⟩ ⟨p.2, hmem.2.1⟩ :=
          (adjN_eq_true_iff_adj G hmem.1 hmem.2.1).mp hmem.2.2.2
        change rawEdgeWeight n (decodedWeights G (List.ofFn r)) p.1 p.2 = _
        rw [rawEdgeWeight_decodedWeights G (List.ofFn r) hadj,
          edgeIdx_eq_of_getElem G idx.isLt]
        dsimp only [decodeEdgeWeights, b]
        omega
      have hwt_lift : ∀ S : Finset (Fin m),
          edgeWeight wFn (liftC S) = ∑ idx ∈ S, ((decodeEdgeWeights m b r idx).val + 1) := by
        intro S
        rw [edgeWeight_eq_sum, Finset.sum_image (fun a _ b _ h => hedgeOfIdx_inj h)]
        exact Finset.sum_congr rfl fun idx _ => hw_agree idx
      have huniq : ∀ C ∈ partialCycleCovers G.graph (min n x.k) x.ℓ,
          edgeWeight wFn C = edgeWeight wFn (liftC Sstar) → C = liftC Sstar := by
        intro C hC hwtC
        obtain ⟨hCcov, _, _⟩ := mem_partialCycleCovers.mp hC
        let S : Finset (Fin m) := Finset.univ.filter fun idx => edgeOfIdx idx ∈ C
        have hliftS : liftC S = C := by
          ext e
          simp only [liftC, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, hm, rfl⟩; exact hm
          · intro heC
            have heG : e ∈ G.graph.edgeFinset := hCcov.1 heC
            induction e using Sym2.ind with
            | _ a c =>
              have hadj : G.graph.Adj a c := SimpleGraph.mem_edgeFinset.mp heG
              have hne : a.1 ≠ c.1 := fun h => hadj.ne (Fin.ext h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hm : (a.1, c.1) ∈ es :=
                  (mem_edgesList_iff G a.1 c.1).mpr
                    ⟨a.isLt, c.isLt, hlt, (adjN_eq_true_iff_adj G a.isLt c.isLt).mpr hadj⟩
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
                exact ⟨⟨idx, hidx⟩, by simpa [edgeOfIdx, hget] using heC,
                  by simp [edgeOfIdx, hget]⟩
              · have hm : (c.1, a.1) ∈ es :=
                  (mem_edgesList_iff G c.1 a.1).mpr
                    ⟨c.isLt, a.isLt, hgt, (adjN_eq_true_iff_adj G c.isLt a.isLt).mpr hadj.symm⟩
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
                have heq : edgeOfIdx ⟨idx, hidx⟩ = s(a, c) := by
                  simp only [edgeOfIdx, hget]; exact Sym2.eq_swap
                exact ⟨⟨idx, hidx⟩, by rwa [heq], heq⟩
        have hS_F : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hliftS.symm ▸ hC⟩
        have hS_min : S ∈ Cslib.Probability.minWeightSets
            (fun y : Fin (2 ^ b) => y.val + 1) (decodeEdgeWeights m b r) F := by
          rw [Cslib.Probability.mem_minWeightSets]
          refine ⟨hS_F, fun T hT => ?_⟩
          have hSstar_min := (Cslib.Probability.mem_minWeightSets.mp hSstar_mem).2 T hT
          change ∑ idx ∈ S, ((decodeEdgeWeights m b r idx).val + 1) ≤ _
          rw [← hwt_lift S, hliftS, hwtC, hwt_lift Sstar]
          exact hSstar_min
        rw [hSstar_eq, Finset.mem_singleton] at hS_min
        rw [← hliftS, hS_min]
      have hndvd := not_two_pow_dvd_card_consistentMatchingPairs_of_unique_weight
        hBip wFn hCstar_mem huniq
      have hw_lt : edgeWeight wFn (liftC Sstar) < min n x.ℓ * weightCap 4 2 n + 1 := by
        have hle := edgeWeight_le_mul_of_mem_partialCycleCovers
          (w := wFn) (fun e he => decodedWeights_le_weightCap G (List.ofFn r) e he) hCstar_mem
        rw [Nat.min_eq_right hl_le]
        dsimp only [n] at hle ⊢
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff (List.ofFn r)).mpr ⟨hl_le, hl_even, edgeWeight wFn (liftC Sstar), hw_lt, hndvd⟩⟩
    have hcard_le : goodW.card ≤ goodR.card := by
      let e := Equiv.ofBijective (decodeEdgeWeights m b) (decodeEdgeWeights_bijective m b)
      have hsub : goodW.map e.symm.toEmbedding ⊆ goodR := by
        intro r hr
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hr
        apply hmap_good
        change decodeEdgeWeights m b (e.symm w) ∈ goodW
        have happly : decodeEdgeWeights m b (e.symm w) = w := e.apply_symm_apply w
        rwa [happly]
      simpa using Finset.card_le_card hsub
    have hprob : ((Cslib.BitString.uniformList (randBitCount G)).map
        fun w => [bipartitePccVerifier (x, w)]) [true] = (goodR.card : ENNReal) / 2 ^ (m * b) := by
      rw [Cslib.BitString.uniformList_map_apply]
      have hfilt : (Finset.univ.filter fun r : Fin (m * b) → Bool =>
          [bipartitePccVerifier (x, List.ofFn r)] = [true]) = goodR := by
        ext r; simp [goodR]
      change ((Finset.univ.filter fun r : Fin (m * b) → Bool =>
        [bipartitePccVerifier (x, List.ofFn r)] = [true]).card : ENNReal) / 2 ^ (m * b) = _
      rw [hfilt]
    rw [hprob]
    have hdens_eq : (goodW.dens : NNRat) = (goodW.card : NNRat) / (2 ^ (m * b) : NNRat) := by
      rw [Finset.dens, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [← pow_mul, Nat.mul_comm]
    rw [hdens_eq] at hiso
    have h2pos : (0 : NNRat) < (2 ^ (m * b) : NNRat) := by positivity
    have hnat_ineq : 2 ^ (m * b) ≤ 2 * goodW.card := by
      have h1 : (2 ^ (m * b) : NNRat) ≤ 2 * (goodW.card : NNRat) := by
        rw [div_le_div_iff₀ (by positivity) h2pos] at hiso
        simpa [mul_comm] using hiso
      exact_mod_cast h1
    have hnat_R : 2 ^ (m * b) ≤ 2 * goodR.card :=
      hnat_ineq.trans (Nat.mul_le_mul_left 2 hcard_le)
    have hden_ne : (2 ^ (m * b) : ENNReal) ≠ 0 := by positivity
    have hden_top : (2 ^ (m * b) : ENNReal) ≠ ⊤ := by simp
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne) (Or.inl hden_top),
      div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by simp) (by simp)]
    have hcast : ((2 ^ (m * b) : ℕ) : ENNReal) ≤ ((2 * goodR.card : ℕ) : ENNReal) :=
      Nat.cast_le.mpr hnat_R
    simpa [Nat.cast_mul, mul_comm] using hcast

/-- **Theorem `theorem:partialcyclecover:bipartite`** (`main.tex:630-633`):
There is a fair-coin multi-tape probabilistic Turing machine that, given an encoded bipartite graph
`G`, `k, ℓ ∈ ℕ`, and an elimination forest of depth `τ`, halts on every random branch within
`C · 4 ^ τ · (|input| + 1) ^ E` steps, uses workspace at most `C · (|input| + 1) ^ E` on every
prefix of every branch (`toNTM.RunsInSpace`), makes **zero false positives**, and accepts every
YES-instance with probability at least `1 / 2`. -/
theorem theorem_partialcyclecover_bipartite :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : PartialCycleCoverInput),
        let Tbound := C * 4 ^ tauEst x.ef * ((encPartialCycleCoverInput x).length + 1) ^ E
        let Sbound := C * ((encPartialCycleCoverInput x).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom Tbound
          (machine.initialConfig (encPartialCycleCoverInput x)))).support,
            final.tapes.state = none) ∧
        machine.toNTM.RunsInSpace (encPartialCycleCoverInput x) Sbound ∧
        ∀ (hef : x.ef.IsValid), x.ef.graph.graph.IsBipartite →
          tauEst x.ef = (x.ef.elimForest hef).depth ∧
          (¬HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) =
              PMF.pure [false]) ∧
          (HasPartialCycleCover x.ef.graph.graph x.k x.ℓ →
            (1 / 2 : ENNReal) ≤
              ProbComp.eval (machine.runClosed Tbound (encPartialCycleCoverInput x)) [true]) := by
  have hℓ_poly : ComputableInPolyTime (fun x : PartialCycleCoverInput => randBitCount x.ef.graph)
      encPartialCycleCoverInput encUnary :=
    randBitCount_polyTime.comp (elimForestInput_graph_polyTime.comp pccInput_ef_polyTime)
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := fun x : PartialCycleCoverInput => tauEst x.ef)
      hℓ_poly bipartitePccCert_factorTimePolySpace
  refine ⟨C, E, k, State, hFin, machine, fun x => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach x
  refine ⟨hhalt, hspace, fun hef hBip => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hno
    rw [heval]
    have hconst :
        (fun w : List Bool => [bipartitePccVerifier (x, w)]) = Function.const _ [false] := by
      funext w
      rw [(bipartitePccVerifier_sound hef hBip).1 hno w]
      rfl
    rw [hconst, PMF.map_const]
  · intro hyes
    rw [heval]
    exact (bipartitePccVerifier_sound hef hBip).2 hyes

end Papers.arxiv_2603_24492
