module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialDPCertInst
public import Papers.arxiv_2607_13677.RadialPlanar
public import Papers.arxiv_2607_13677.PlanarDegeneracy
public import Papers.arxiv_2607_13677.LowerBound

import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import TauCeti.Combinatorics.SimpleGraph.Connectivity.STNumbering
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: `O(log n)`-Bit Local Certification of `k`-Vertex-Connectivity on Planar Graphs

This module completes the formalization of Section 4.5 (`thm:planar-vc`, `main.tex:209-211`,
`main.tex:1244-1410`) unconditionally under standard Lean axioms:

1. **Codec-backed local verifiers and conditional conjunction combinators**:
   `verifierOfCodec`, `andVerifier`, `certifiesOn_and_of_promise`, and `certifiesOn_card_ge`.
2. **Base vertex-connectivity certifiers (`k = 0, 1, 2`)**:
   - `k = 0`: constant acceptance (`isVertexConnected_zero`).
   - `k = 1`: `|V| ≥ 2` via `SpanSumCert` (`isVertexConnected_one`).
   - `k = 2`: `|V| ≥ 3` plus a 1-round `st`-numbering certifier `STCert` with lexicographic
     tie-breaking (`STNumbering.isVertexConnected_two`, `IsVertexConnected.nonempty_stNumbering`).
3. **Planar treedepth-DP certifiers (`k = 3, 4, 5`) and impossibility (`k ≥ 6`)**:
   - `k = 3`: `k = 2`, `|V| ≥ 4`, and `fourCycleProto`
     (`isVertexConnected_three_iff_no_bad_fourCycle`,
     `IsWagnerPlanar.exists_planarMap_of_isVertexConnected_three`).
   - `k ∈ {4, 5}`: `k = 3`, `|V| ≥ k + 1`, and `tenCycleProto (2 * k)` (`thm_kappa_radial`).
   - `k ≥ 6`: constant rejection (`not_isVertexConnected_six_of_isWagnerPlanar`).
4. **Main theorem and non-degenerate witnesses**:
   `thm_planar_vc`, `witness_thm_kappa_radial`, and `witness_thm_planar_vc`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Codec-Backed Local Verifiers, Logarithm Bounds, and Combinators -/

section VerifierCombinators

/-- Lift a typed 1-round verifier `chk` over a prefix-free codec `c : Codec α` to a bitstring
`LocalVerifier`. -/
def verifierOfCodec {α : Type} [DecidableEq α] (c : Codec α)
    (chk : ℕ → α → Finset (ℕ × α) → Bool) : LocalVerifier where
  decide myId bs nbrs :=
    match c.decFull bs with
    | none => false
    | some a =>
      if h : ∀ p ∈ nbrs, (c.decFull p.2).isSome then
        let decNbrs : Finset (ℕ × α) :=
          nbrs.attach.image fun ⟨p, hp⟩ ↦ (p.1, (c.decFull p.2).get (h p hp))
        chk myId a decNbrs
      else false

/-- Completeness of `verifierOfCodec`: any accepted typed certificate assignment `a : V → α`
encodes to a bitstring assignment accepted by `verifierOfCodec c chk`. -/
theorem verifierOfCodec_accepts_enc {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : Type} [DecidableEq α] (c : Codec α)
    (chk : ℕ → α → Finset (ℕ × α) → Bool) {vid : V → ℕ} {a : V → α}
    (hchk : ∀ v : V, chk (vid v) (a v) ((G.neighborFinset v).image fun u ↦ (vid u, a u)) = true) :
    (verifierOfCodec c chk).Accepts G vid (fun v ↦ c.enc (a v)) := by
  rw [LocalVerifier.accepts_iff]
  intro v
  dsimp only [verifierOfCodec]
  rw [localView_eq_image, Codec.decFull_enc]
  have hall : ∀ p ∈ (G.neighborFinset v).image (fun u ↦ (vid u, c.enc (a u))),
      (c.decFull p.2).isSome := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    simp [Codec.decFull_enc]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hall)]
  have himg : (((G.neighborFinset v).image fun u ↦ (vid u, c.enc (a u))).attach.image
        fun ⟨p, hp⟩ ↦ (p.1, (c.decFull p.2).get (hall p hp))) =
      (G.neighborFinset v).image fun u ↦ (vid u, a u) := by
    ext ⟨i, x⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨u, hu, rfl⟩ := hp
      refine ⟨u, hu, ?_⟩
      simpa [Codec.decFull_enc] using hpair
    · rintro ⟨u, hu, hpair⟩
      refine ⟨(vid u, c.enc (a u)), ⟨u, hu, rfl⟩, ?_⟩
      simpa [Codec.decFull_enc] using hpair
  rw [himg]
  exact hchk v

/-- Soundness of `verifierOfCodec`: any accepted bitstring certificate assignment decodes to a
typed assignment `a : V → α` passing `chk` at every vertex. -/
theorem verifierOfCodec_sound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : Type} [DecidableEq α] (c : Codec α)
    (chk : ℕ → α → Finset (ℕ × α) → Bool) {vid : V → ℕ} {bs : V → List Bool}
    (hacc : (verifierOfCodec c chk).Accepts G vid bs) :
    ∃ a : V → α,
      (∀ v, c.decFull (bs v) = some (a v)) ∧
      (∀ v, chk (vid v) (a v) ((G.neighborFinset v).image fun u ↦ (vid u, a u)) = true) := by
  rw [LocalVerifier.accepts_iff] at hacc
  have hdec_ex : ∀ v : V, ∃ x : α, c.decFull (bs v) = some x := fun v ↦ by
    have hv := hacc v
    dsimp only [verifierOfCodec] at hv
    cases hd : c.decFull (bs v) with
    | none => rw [hd] at hv; simp at hv
    | some x => exact ⟨x, rfl⟩
  let a : V → α := fun v ↦ (hdec_ex v).choose
  have ha : ∀ v : V, c.decFull (bs v) = some (a v) := fun v ↦ (hdec_ex v).choose_spec
  refine ⟨a, ha, fun v ↦ ?_⟩
  have hv := hacc v
  dsimp only [verifierOfCodec] at hv
  rw [localView_eq_image, ha v] at hv
  split_ifs at hv with hall
  have himg : (((G.neighborFinset v).image fun u ↦ (vid u, bs u)).attach.image
        fun ⟨p, hp⟩ ↦ (p.1, (c.decFull p.2).get (hall p hp))) =
      (G.neighborFinset v).image fun u ↦ (vid u, a u) := by
    ext ⟨i, x⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨u, hu, rfl⟩ := hp
      refine ⟨u, hu, ?_⟩
      simpa [ha u] using hpair
    · rintro ⟨u, hu, hpair⟩
      refine ⟨(vid u, bs u), ⟨u, hu, rfl⟩, ?_⟩
      simpa [ha u] using hpair
  rwa [himg] at hv

private lemma nat_log_two_le_self (m : ℕ) : Nat.log 2 m ≤ m := by
  cases m with
  | zero => simp
  | succ k => exact le_of_lt (Nat.log_lt_self 2 (by omega))

private lemma listBoolCodec_length_le (L : List Bool) :
    ((listCodec boolCodec).enc L).length ≤ 3 * L.length + 3 := by
  have h1 := listCodec_length_le boolCodec (L := L) (M := 1) fun _ _ ↦ by simp
  have h2 := natCodec_length_le L.length
  have h3 := nat_log_two_le_self L.length
  omega

/-- Conjunction of two bitstring `LocalVerifier`s via `pairCodec (listCodec boolCodec) _`. -/
def andVerifier (A₁ A₂ : LocalVerifier) : LocalVerifier :=
  verifierOfCodec (pairCodec (listCodec boolCodec) (listCodec boolCodec)) fun myId p nbrs ↦
    A₁.decide myId p.1 (nbrs.image fun q ↦ (q.1, q.2.1)) &&
    A₂.decide myId p.2 (nbrs.image fun q ↦ (q.1, q.2.2))

/-- **Conditional conjunction combinator**: if `A₁` certifies `P₁` on `Dom`, and `A₂` certifies `P₂`
on `Dom ∧ P₁`, then `andVerifier A₁ A₂` certifies `P₁ ∧ P₂` on `Dom` with linear size overhead. -/
theorem certifiesOn_and_of_promise.{u}
    {Dom P₁ P₂ : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {idExp : ℕ}
    {s₁ s₂ : ℕ → ℕ} {A₁ A₂ : LocalVerifier}
    (h₁ : CertifiesOn.{u} Dom P₁ idExp s₁ A₁)
    (h₂ : CertifiesOn.{u} (fun _ G ↦ Dom G ∧ P₁ G) P₂ idExp s₂ A₂) :
    CertifiesOn.{u} Dom (fun _ G ↦ P₁ G ∧ P₂ G) idExp
      (fun n ↦ 3 * s₁ n + 3 * s₂ n + 6) (andVerifier A₁ A₂) := by
  refine certifiesOn_iff.mpr ⟨fun V _ _ G _ hD ⟨hP₁, hP₂⟩ vid hvid ↦ ?_,
    fun V _ _ G _ hD hnot vid hvid bs hacc ↦ ?_⟩
  · obtain ⟨c₁, hlen₁, hacc₁⟩ := (certifiesOn_iff.mp h₁).1 G hD hP₁ vid hvid
    obtain ⟨c₂, hlen₂, hacc₂⟩ := (certifiesOn_iff.mp h₂).1 G ⟨hD, hP₁⟩ hP₂ vid hvid
    let cPair := pairCodec (listCodec boolCodec) (listCodec boolCodec)
    refine ⟨fun v ↦ cPair.enc (c₁ v, c₂ v), fun v ↦ ?_, ?_⟩
    · dsimp only
      rw [pairCodec_length]
      dsimp only
      have hl1 := listBoolCodec_length_le (c₁ v)
      have hl2 := listBoolCodec_length_le (c₂ v)
      have hb1 := hlen₁ v
      have hb2 := hlen₂ v
      omega
    · refine verifierOfCodec_accepts_enc cPair _ fun v ↦ ?_
      have himg1 : ((G.neighborFinset v).image (fun u ↦ (vid u, (c₁ u, c₂ u)))).image
            (fun q ↦ (q.1, q.2.1)) = localView G vid c₁ v := by
        ext p; simp
      have himg2 : ((G.neighborFinset v).image (fun u ↦ (vid u, (c₁ u, c₂ u)))).image
            (fun q ↦ (q.1, q.2.2)) = localView G vid c₂ v := by
        ext p; simp
      rw [Bool.and_eq_true, himg1, himg2]
      exact ⟨(LocalVerifier.accepts_iff A₁ G vid c₁).mp hacc₁ v,
        (LocalVerifier.accepts_iff A₂ G vid c₂).mp hacc₂ v⟩
  · obtain ⟨a, _, hchk⟩ := verifierOfCodec_sound _ _ hacc
    have hacc₁ : A₁.Accepts G vid (fun v ↦ (a v).1) := by
      rw [LocalVerifier.accepts_iff]
      intro v
      have hv := (Bool.and_eq_true _ _).mp (hchk v)
      have himg1 : ((G.neighborFinset v).image (fun u ↦ (vid u, a u))).image
            (fun q ↦ (q.1, q.2.1)) = localView G vid (fun u ↦ (a u).1) v := by
        ext p; simp
      have hv1 := hv.1
      rwa [himg1] at hv1
    have hacc₂ : A₂.Accepts G vid (fun v ↦ (a v).2) := by
      rw [LocalVerifier.accepts_iff]
      intro v
      have hv := (Bool.and_eq_true _ _).mp (hchk v)
      have himg2 : ((G.neighborFinset v).image (fun u ↦ (vid u, a u))).image
            (fun q ↦ (q.1, q.2.2)) = localView G vid (fun u ↦ (a u).2) v := by
        ext p; simp
      have hv2 := hv.2
      rwa [himg2] at hv2
    by_cases hP₁ : P₁ G
    · exact (certifiesOn_iff.mp h₂).2 G ⟨hD, hP₁⟩ (fun hP₂ ↦ hnot ⟨hP₁, hP₂⟩) vid hvid _ hacc₂
    · exact (certifiesOn_iff.mp h₁).2 G hD hP₁ vid hvid _ hacc₁

/-- Logarithmic upper bound on `max (n ^ idExp) (6 * n + 2)` for `1 ≤ n`. -/
theorem nat_log_max_pow_le {n idExp : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 (max (n ^ idExp) (6 * n + 2)) ≤ (idExp + 1) * Nat.log 2 n + (idExp + 5) := by
  have h1 : Nat.log 2 (n ^ idExp) ≤ idExp * (Nat.log 2 n + 1) := nat_log_le_of_le_pow le_rfl
  have h2 : Nat.log 2 (6 * n + 2) ≤ Nat.log 2 n + 4 := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hbound : 6 * n + 2 < 2 ^ (Nat.log 2 n + 5) := by
      have hpow : 2 ^ (Nat.log 2 n + 5) = 16 * 2 ^ (Nat.log 2 n + 1) := by
        rw [show Nat.log 2 n + 5 = (Nat.log 2 n + 1) + 4 by omega, pow_add]; ring
      omega
    have hlog := Nat.log_lt_of_lt_pow (by omega) hbound
    omega
  have hmul : (idExp + 1) * Nat.log 2 n = idExp * Nat.log 2 n + Nat.log 2 n := by ring
  have hmul' : idExp * (Nat.log 2 n + 1) = idExp * Nat.log 2 n + idExp := by ring
  rcases le_total (n ^ idExp) (6 * n + 2) with hle | hle
  · rw [max_eq_right hle]; omega
  · rw [max_eq_left hle]; omega

/-- Certify `m ≤ Fintype.card V` (equivalently `m ≤ Nat.card V`) on connected graphs in
`O(log n)` bits via `SpanSumCert` with unit weights. -/
theorem certifiesOn_card_ge.{u} (m idExp : ℕ) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.Connected) (fun V _ ↦ m ≤ Nat.card V)
        idExp (fun n ↦ C * Nat.log 2 n + D) A := by
  let A : LocalVerifier := verifierOfCodec spanSumCodec fun myId c nbrs ↦
    checkSpanSum myId 1 c nbrs && decide (m ≤ c.totalSum)
  refine ⟨10 * (idExp + 1), 10 * (idExp + 5) + 15, A, certifiesOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro V _ _ G _ hconn hcard vid hvid
    rw [isValidId_iff] at hvid
    obtain ⟨cert, hok, hbd⟩ := exists_spanSumCert hconn hvid.1 (fun _ ↦ 1)
    let n := Fintype.card V
    have hn : 1 ≤ n := Fintype.card_pos
    let B := max (n ^ idExp) (6 * n + 2)
    have hvid_le : ∀ v : V, vid v ≤ B := fun v ↦
      le_trans (le_of_lt (hvid.2 v)) (le_max_left _ _)
    have hn_le : n ≤ B := le_trans (by omega : n ≤ 6 * n + 2) (le_max_right _ _)
    have hsum_eq : (∑ _ : V, (1 : ℕ)) = n := by simp [n]
    refine ⟨fun v ↦ spanSumCodec.enc (cert v), fun v ↦ ?_, ?_⟩
    · obtain ⟨⟨r, hr⟩, ⟨p, hp⟩, hdist, hsub, htot⟩ := hbd v
      have hlen := spanSumCodec_length_le
        (hr ▸ hvid_le r) (le_trans (le_of_lt hdist) hn_le) (hp ▸ hvid_le p)
        (le_trans hsub (by rw [hsum_eq]; exact hn_le)) (by rw [htot, hsum_eq]; exact hn_le)
      have hlog := nat_log_max_pow_le (idExp := idExp) hn
      have hmul : 10 * ((idExp + 1) * Nat.log 2 n + (idExp + 5)) + 15 =
          10 * (idExp + 1) * Nat.log 2 n + (10 * (idExp + 5) + 15) := by ring
      dsimp only [B, n] at hlen hlog hmul ⊢
      omega
    · refine verifierOfCodec_accepts_enc spanSumCodec _ fun v ↦ ?_
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hok v, ?_⟩
      rw [(hbd v).2.2.2.2, hsum_eq]
      rwa [Nat.card_eq_fintype_card] at hcard
  · intro V _ _ G _ hconn hnot vid hvid bs hacc
    rw [isValidId_iff] at hvid
    obtain ⟨cert, _, hchk⟩ := verifierOfCodec_sound spanSumCodec _ hacc
    have hspan : ∀ v : V, checkSpanSum (vid v) 1 (cert v)
        ((G.neighborFinset v).image fun u ↦ (vid u, cert u)) = true := fun v ↦
      ((Bool.and_eq_true _ _).mp (hchk v)).1
    have htot := spanSumCert_sound hconn hvid.1 (fun _ ↦ 1) cert hspan
    let v₀ : V := Classical.arbitrary V
    have hm_le : m ≤ (cert v₀).totalSum :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (hchk v₀)).2
    have hsum : (cert v₀).totalSum = Nat.card V := by
      rw [htot v₀, Nat.card_eq_fintype_card]; simp
    exact hnot (hsum ▸ hm_le)

end VerifierCombinators

/-! ### 2. Base Connectivity Certifiers (`k = 0, 1, 2`) -/

section BaseConnectivityCertifiers

/-- Local 1-round `st`-numbering certificate for `2`-vertex-connectivity (`k = 2`). -/
@[ext]
structure STCert where
  /-- Identifier of the source vertex `s`. -/
  sId : ℕ
  /-- Identifier of the sink vertex `t`. -/
  tId : ℕ
  /-- Broadcast maximum rank `M > 0`. -/
  maxRank : ℕ
  /-- Local rank `0 ≤ rank ≤ maxRank` (`0` at `s`, `maxRank` at `t`). -/
  rank : ℕ
deriving DecidableEq

/-- Prefix-free codec for `STCert`. -/
def stCertCodec : Codec STCert :=
  (pairCodec natCodec (pairCodec natCodec (pairCodec natCodec natCodec))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun c ↦ (c.sId, (c.tId, (c.maxRank, c.rank)))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bit-length bound for `stCertCodec`: `≤ 8 * Nat.log 2 B + 12` when all fields are `≤ B`. -/
theorem stCertCodec_length_le {c : STCert} {B : ℕ}
    (h1 : c.sId ≤ B) (h2 : c.tId ≤ B) (h3 : c.maxRank ≤ B) (h4 : c.rank ≤ B) :
    (stCertCodec.enc c).length ≤ 8 * Nat.log 2 B + 12 := by
  have l1 := natCodec_length_le_of_le h1
  have l2 := natCodec_length_le_of_le h2
  have l3 := natCodec_length_le_of_le h3
  have l4 := natCodec_length_le_of_le h4
  simp only [stCertCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- 1-round local verification predicate for `STCert` with lexicographic `(rank, id)` tie-break. -/
def checkST (myId : ℕ) (c : STCert) (nbrs : Finset (ℕ × STCert)) : Bool :=
  let agree := decide (∀ p ∈ nbrs,
    p.2.sId = c.sId ∧ p.2.tId = c.tId ∧ p.2.maxRank = c.maxRank)
  let basic := decide (c.sId ≠ c.tId ∧ 0 < c.maxRank ∧ c.rank ≤ c.maxRank)
  let role :=
    if myId = c.sId then
      decide (c.rank = 0 ∧ ∃ p ∈ nbrs, p.1 = c.tId)
    else if myId = c.tId then
      decide (c.rank = c.maxRank ∧ ∃ p ∈ nbrs, p.1 = c.sId)
    else
      decide (0 < c.rank ∧ c.rank < c.maxRank ∧
        (∃ p ∈ nbrs, p.2.rank < c.rank ∨ (p.2.rank = c.rank ∧ p.1 < myId)) ∧
        (∃ p ∈ nbrs, c.rank < p.2.rank ∨ (p.2.rank = c.rank ∧ myId < p.1)))
  agree && basic && role

/-- **Soundness of `checkST`**: on a finite connected graph with `3 ≤ |V|` and injective `vid`,
any accepted `STCert` assignment induces an `STNumbering` across an edge `s ~ t`, hence
`G.IsVertexConnected 2`. -/
theorem checkST_sound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {vid : V → ℕ} (hid : Function.Injective vid) (cert : V → STCert)
    (hacc : ∀ v : V,
      checkST (vid v) (cert v) ((G.neighborFinset v).image fun u ↦ (vid u, cert u)) = true) :
    G.IsVertexConnected 2 := by
  classical
  have hunpack : ∀ v : V,
      (∀ u, G.Adj v u → (cert u).sId = (cert v).sId ∧ (cert u).tId = (cert v).tId ∧
        (cert u).maxRank = (cert v).maxRank) ∧
      ((cert v).sId ≠ (cert v).tId ∧ 0 < (cert v).maxRank ∧ (cert v).rank ≤ (cert v).maxRank) ∧
      (if vid v = (cert v).sId then (cert v).rank = 0 ∧ ∃ u, G.Adj v u ∧ vid u = (cert v).tId
       else if vid v = (cert v).tId then
         (cert v).rank = (cert v).maxRank ∧ ∃ u, G.Adj v u ∧ vid u = (cert v).sId
       else
         0 < (cert v).rank ∧ (cert v).rank < (cert v).maxRank ∧
         (∃ u, G.Adj v u ∧ ((cert u).rank < (cert v).rank ∨
           ((cert u).rank = (cert v).rank ∧ vid u < vid v))) ∧
         (∃ w, G.Adj v w ∧ ((cert v).rank < (cert w).rank ∨
           ((cert w).rank = (cert v).rank ∧ vid v < vid w)))) := by
    intro v
    have hv := hacc v
    unfold checkST at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hagree, hbasic⟩, hrole⟩ := hv
    refine ⟨fun u huv ↦ hagree _ (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v u).mpr huv)),
      hbasic, ?_⟩
    split_ifs at hrole ⊢ with hs ht
    · obtain ⟨hr0, p, hp, hpt⟩ := of_decide_eq_true hrole
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hr0, u, (G.mem_neighborFinset v u).mp hu, hpt⟩
    · obtain ⟨hrm, p, hp, hps⟩ := of_decide_eq_true hrole
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hrm, u, (G.mem_neighborFinset v u).mp hu, hps⟩
    · obtain ⟨hlo, hhi, ⟨p, hp, hpl⟩, ⟨q, hq, hqh⟩⟩ := of_decide_eq_true hrole
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hlo, hhi, ⟨u, (G.mem_neighborFinset v u).mp hu, hpl⟩,
        ⟨w, (G.mem_neighborFinset v w).mp hw, hqh⟩⟩
  -- Global constancy of `(sId, tId, maxRank)` along `G.Connected`.
  have hconst : ∀ u v : V, (cert u).sId = (cert v).sId ∧ (cert u).tId = (cert v).tId ∧
      (cert u).maxRank = (cert v).maxRank := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | @cons a b _ hab _ ih =>
      have h1 := (hunpack a).1 b hab
      exact ⟨h1.1.symm.trans ih.1, h1.2.1.symm.trans ih.2.1, h1.2.2.symm.trans ih.2.2⟩
  let v₀ : V := Classical.arbitrary V
  set S := (cert v₀).sId
  set T := (cert v₀).tId
  set M := (cert v₀).maxRank
  have hS : ∀ v, (cert v).sId = S := fun v ↦ (hconst v v₀).1
  have hT : ∀ v, (cert v).tId = T := fun v ↦ (hconst v v₀).2.1
  have hM : ∀ v, (cert v).maxRank = M := fun v ↦ (hconst v v₀).2.2
  have hST : S ≠ T := (hunpack v₀).2.1.1
  have hMpos : 0 < M := (hunpack v₀).2.1.2.1
  -- Strict total ordering on `V` via `f v := toLex ((cert v).rank, vid v)`.
  let f : V → ℕ ×ₗ ℕ := fun v ↦ toLex ((cert v).rank, vid v)
  have hf_inj : Function.Injective f := fun u v h ↦
    hid (congrArg (fun x : ℕ ×ₗ ℕ ↦ (ofLex x).2) h)
  have hf_lt : ∀ u v : V, f u < f v ↔
      (cert u).rank < (cert v).rank ∨ ((cert u).rank = (cert v).rank ∧ vid u < vid v) :=
    fun u v ↦ Prod.Lex.toLex_lt_toLex
  -- Minimum vertex `s` satisfies `vid s = S`.
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hs_id : vid s = S := by
    by_contra hns
    have hr := (hunpack s).2.2
    simp only [hS s, hT s, hM s, hns, ↓reduceIte] at hr
    by_cases hst : vid s = T
    · simp only [hst, ↓reduceIte] at hr
      obtain ⟨hsM, u, _, huS⟩ := hr
      have hur := (hunpack u).2.2
      simp only [hS u, huS, ↓reduceIte] at hur
      have hlt : f u < f s := (hf_lt u s).mpr (Or.inl (by omega))
      exact not_lt_of_ge (hs_min u (Finset.mem_univ u)) hlt
    · simp only [hst, ↓reduceIte] at hr
      obtain ⟨_, _, ⟨u, _, hlt'⟩, _⟩ := hr
      exact not_lt_of_ge (hs_min u (Finset.mem_univ u)) ((hf_lt u s).mpr hlt')
  -- Maximum vertex `t` satisfies `vid t = T`.
  obtain ⟨t, _, ht_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have ht_id : vid t = T := by
    by_contra hnt
    have hr := (hunpack t).2.2
    rw [hS t, hT t, hM t] at hr
    by_cases hts : vid t = S
    · simp only [hts, ↓reduceIte] at hr
      obtain ⟨ht0, u, _, huT⟩ := hr
      have hur := (hunpack u).2.2
      simp only [hS u, hT u, hM u, huT, hST.symm, ↓reduceIte] at hur
      have hlt : f t < f u := (hf_lt t u).mpr (Or.inl (by omega))
      exact not_lt_of_ge (ht_max u (Finset.mem_univ u)) hlt
    · simp only [hts, hnt, ↓reduceIte] at hr
      obtain ⟨_, _, _, ⟨w, _, hgt'⟩⟩ := hr
      have hlt : f t < f w := (hf_lt t w).mpr (hgt'.imp id fun ⟨he, hl⟩ ↦ ⟨he.symm, hl⟩)
      exact not_lt_of_ge (ht_max w (Finset.mem_univ w)) hlt
  -- Edge `G.Adj s t` from `s`'s local check.
  have hst : G.Adj s t := by
    have hr := (hunpack s).2.2
    simp only [hS s, hT s, hs_id, ↓reduceIte] at hr
    obtain ⟨_, u, hsu, huT⟩ := hr
    have hut : u = t := hid (huT.trans ht_id.symm)
    rwa [← hut]
  -- Compress `f : V → ℕ ×ₗ ℕ` order-isomorphically to `V ≃ Fin (Fintype.card V)`.
  let img : Finset (ℕ ×ₗ ℕ) := Finset.univ.image f
  have himg_card : img.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  let eImg : Fin (Fintype.card V) ≃o img := img.orderIsoOfFin himg_card
  let toImg : V ≃ img :=
    { toFun := fun v ↦ ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun v ↦ hf_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ v))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  let num : V ≃ Fin (Fintype.card V) := toImg.trans eImg.symm.toEquiv
  have hnum_lt : ∀ u v : V, num u < num v ↔ f u < f v := fun u v ↦ by
    change eImg.symm (toImg u) < eImg.symm (toImg v) ↔ toImg u < toImg v
    exact eImg.symm.lt_iff_lt
  have hnum_le : ∀ u v : V, num u ≤ num v ↔ f u ≤ f v := fun u v ↦ by
    change eImg.symm (toImg u) ≤ eImg.symm (toImg v) ↔ toImg u ≤ toImg v
    exact eImg.symm.le_iff_le
  let N : G.STNumbering s t :=
    { numbering := num
      source_first := by
        have hle : num s ≤ ⟨0, by omega⟩ := by
          have h1 := (hnum_le s (num.symm ⟨0, by omega⟩)).mpr (hs_min _ (Finset.mem_univ _))
          simpa using h1
        exact Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)
      sink_last := by
        have hge : ⟨Fintype.card V - 1, by omega⟩ ≤ num t := by
          have h1 := (hnum_le (num.symm ⟨Fintype.card V - 1, by omega⟩) t).mpr
            (ht_max _ (Finset.mem_univ _))
          simpa using h1
        have h1 : Fintype.card V - 1 ≤ (num t).1 := Fin.le_def.mp hge
        have h2 := (num t).2
        omega
      lower_neighbor := fun {v} hvs hvt ↦ by
        have hns : vid v ≠ S := fun h ↦ hvs (hid (h.trans hs_id.symm))
        have hnt : vid v ≠ T := fun h ↦ hvt (hid (h.trans ht_id.symm))
        have hr := (hunpack v).2.2
        simp only [hS v, hT v, hM v, hns, hnt, ↓reduceIte] at hr
        obtain ⟨_, _, ⟨u, huv, hlt'⟩, _⟩ := hr
        exact ⟨u, huv.symm, (hnum_lt u v).mpr ((hf_lt u v).mpr hlt')⟩
      higher_neighbor := fun {v} hvs hvt ↦ by
        have hns : vid v ≠ S := fun h ↦ hvs (hid (h.trans hs_id.symm))
        have hnt : vid v ≠ T := fun h ↦ hvt (hid (h.trans ht_id.symm))
        have hr := (hunpack v).2.2
        simp only [hS v, hT v, hM v, hns, hnt, ↓reduceIte] at hr
        obtain ⟨_, _, _, ⟨w, hvw, hgt'⟩⟩ := hr
        exact ⟨w, hvw, (hnum_lt v w).mpr
          ((hf_lt v w).mpr (hgt'.imp id fun ⟨he, hl⟩ ↦ ⟨he.symm, hl⟩))⟩ }
  exact N.isVertexConnected_two hcard hst

/-- Certify `G.IsVertexConnected 2` on connected graphs in `O(log n)` bits. -/
theorem certifiesOn_isVertexConnected_two.{u} (idExp : ℕ) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.Connected) (fun _ G ↦ G.IsVertexConnected 2)
        idExp (fun n ↦ C * Nat.log 2 n + D) A := by
  obtain ⟨C₀, D₀, A₀, hcard3⟩ := certifiesOn_card_ge.{u} 3 idExp
  let A_st : LocalVerifier := verifierOfCodec stCertCodec checkST
  have hst_cert : CertifiesOn.{u} (fun V G ↦ G.Connected ∧ 3 ≤ Nat.card V)
      (fun _ G ↦ G.IsVertexConnected 2) idExp
      (fun n ↦ 8 * (idExp + 1) * Nat.log 2 n + (8 * (idExp + 5) + 12)) A_st := by
    refine certifiesOn_iff.mpr ⟨fun V _ _ G _ ⟨hconn, hcard⟩ h2 vid hvid ↦ ?_,
      fun V _ _ G _ ⟨hconn, hcard⟩ hnot2 vid hvid bs hacc ↦ ?_⟩
    · rw [isValidId_iff] at hvid
      have hcard' : 3 ≤ Fintype.card V := by rwa [Nat.card_eq_fintype_card] at hcard
      let s : V := Classical.arbitrary V
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hws⟩ := exists_ne s
      obtain ⟨t, hst⟩ : ∃ t : V, G.Adj s t := by
        obtain ⟨p⟩ := hconn s w
        cases p with
        | nil => exact (hws rfl).elim
        | @cons _ t _ hst _ => exact ⟨t, hst⟩
      obtain ⟨N⟩ := h2.nonempty_stNumbering hst
      let cert : V → STCert := fun v ↦ ⟨vid s, vid t, Fintype.card V - 1, (N.numbering v).1⟩
      let n := Fintype.card V
      have hn : 1 ≤ n := Fintype.card_pos
      let B := max (n ^ idExp) (6 * n + 2)
      have hvid_le : ∀ v : V, vid v ≤ B := fun v ↦
        le_trans (le_of_lt (hvid.2 v)) (le_max_left _ _)
      have hn_le : n ≤ B := le_trans (by omega : n ≤ 6 * n + 2) (le_max_right _ _)
      refine ⟨fun v ↦ stCertCodec.enc (cert v), fun v ↦ ?_, ?_⟩
      · have hlen := stCertCodec_length_le (c := cert v) (hvid_le s) (hvid_le t)
          (le_trans (Nat.sub_le n 1) hn_le)
          (le_trans (le_of_lt (N.numbering v).2) hn_le)
        have hlog := nat_log_max_pow_le (idExp := idExp) hn
        have hmul : 8 * ((idExp + 1) * Nat.log 2 n + (idExp + 5)) + 12 =
            8 * (idExp + 1) * Nat.log 2 n + (8 * (idExp + 5) + 12) := by ring
        dsimp only [B, n] at hlen hlog hmul ⊢
        omega
      · refine verifierOfCodec_accepts_enc stCertCodec checkST fun v ↦ ?_
        unfold checkST
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        dsimp only [cert]
        refine ⟨⟨fun p hp ↦ ?_, ?_⟩, ?_⟩
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨rfl, rfl, rfl⟩
        · exact ⟨fun h ↦ hst.ne (hvid.1 h), by omega, by have := (N.numbering v).2; omega⟩
        · split_ifs with hvs hvt
          · have hveq : v = s := hvid.1 hvs
            rw [hveq]
            refine decide_eq_true ⟨N.source_first, (vid t, cert t),
              Finset.mem_image_of_mem _ ((G.mem_neighborFinset s t).mpr hst), rfl⟩
          · have hveq : v = t := hvid.1 hvt
            rw [hveq]
            refine decide_eq_true ⟨N.val_numbering_sink, (vid s, cert s),
              Finset.mem_image_of_mem _ ((G.mem_neighborFinset t s).mpr hst.symm), rfl⟩
          · have hns : v ≠ s := fun h ↦ hvs (congrArg vid h)
            have hnt' : v ≠ t := fun h ↦ hvt (congrArg vid h)
            have hlo : 0 < (N.numbering v).1 := by
              have h0 := (N.val_numbering_eq_zero_iff).not.mpr hns; omega
            have hhi : (N.numbering v).1 < Fintype.card V - 1 := by
              have h1 := (N.val_numbering_eq_card_sub_one_iff).not.mpr hnt'
              have h2' := (N.numbering v).2; omega
            obtain ⟨u, huv, hult⟩ := N.lower_neighbor hns hnt'
            obtain ⟨w, hvw, hwgt⟩ := N.higher_neighbor hns hnt'
            exact decide_eq_true ⟨hlo, hhi,
              ⟨(vid u, cert u), Finset.mem_image_of_mem _ ((G.mem_neighborFinset v u).mpr huv.symm),
                Or.inl (Fin.lt_def.mp hult)⟩,
              ⟨(vid w, cert w), Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hvw),
                Or.inl (Fin.lt_def.mp hwgt)⟩⟩
    · rw [isValidId_iff] at hvid
      obtain ⟨cert, _, hchk⟩ := verifierOfCodec_sound stCertCodec checkST hacc
      have hcard' : 3 ≤ Fintype.card V := by rwa [Nat.card_eq_fintype_card] at hcard
      exact hnot2 (checkST_sound hconn hcard' hvid.1 cert hchk)
  have hcomb := certifiesOn_and_of_promise hcard3 hst_cert
  refine ⟨3 * C₀ + 3 * (8 * (idExp + 1)), 3 * D₀ + 3 * (8 * (idExp + 5) + 12) + 6,
    andVerifier A₀ A_st, certifiesOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro V _ _ G _ hconn h2 vid hvid
    have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard
    obtain ⟨cert, hlen, hacc⟩ := (certifiesOn_iff.mp hcomb).1 G hconn ⟨hcard, h2⟩ vid hvid
    refine ⟨cert, fun v ↦ le_trans (hlen v) (le_of_eq (by ring)), hacc⟩
  · intro V _ _ G _ hconn hnot2 vid hvid bs hacc
    exact (certifiesOn_iff.mp hcomb).2 G hconn (fun h ↦ hnot2 h.2) vid hvid bs hacc

end BaseConnectivityCertifiers

/-! ### 3. Planar Treedepth-DP Certifiers (`k = 3, 4, 5, ≥ 6`) and Theorem 2 -/

section PlanarVertexConnectivityCertifiers

/-- Certify `G.IsVertexConnected 3` on connected Wagner-planar graphs in `O(log n)` bits. -/
theorem certifiesOn_isVertexConnected_three.{u} (idExp : ℕ) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected 3) idExp (fun n ↦ C * Nat.log 2 n + D) A := by
  obtain ⟨C₂, D₂, A₂, h2cert⟩ := certifiesOn_isVertexConnected_two.{u} idExp
  obtain ⟨Cc, Dc, Ac, hcard4⟩ := certifiesOn_card_ge.{u} 4 idExp
  have h2_plan : CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
      (fun _ G ↦ G.IsVertexConnected 2) idExp (fun n ↦ C₂ * Nat.log 2 n + D₂) A₂ :=
    h2cert.mono_dom fun _ _ h ↦ h.2
  have hc_plan : CertifiesOn.{u}
      (fun _ G ↦ (G.IsWagnerPlanar ∧ G.Connected) ∧ G.IsVertexConnected 2)
      (fun V _ ↦ 4 ≤ Nat.card V) idExp (fun n ↦ Cc * Nat.log 2 n + Dc) Ac :=
    hcard4.mono_dom fun _ _ h ↦ h.1.2
  have hpre := certifiesOn_and_of_promise h2_plan hc_plan
  let _ : DecidableEq (RadialCert fourCycleProto) := Classical.decEq _
  let A₄ : LocalVerifier :=
    verifierOfCodec (radialCertCodec fourCycleProto) (checkRadialCert fourCycleProto)
  have h4cert : CertifiesOn.{u}
      (fun V G ↦ (G.IsWagnerPlanar ∧ G.Connected) ∧ (G.IsVertexConnected 2 ∧ 4 ≤ Nat.card V))
      (fun _ G ↦ G.IsVertexConnected 3) idExp
      (fun n ↦ fourCycleCertSlope * (idExp + 1) * Nat.log 2 n +
        (fourCycleCertSlope * (idExp + 5) + fourCycleCertConst)) A₄ := by
    refine certifiesOn_iff.mpr ⟨fun V _ _ G _ ⟨⟨hW, hconn⟩, ⟨h2, hcard⟩⟩ h3 vid hvid ↦ ?_,
      fun V _ _ G _ ⟨⟨_, hconn⟩, ⟨h2, hcard⟩⟩ hnot3 vid hvid bs hacc ↦ ?_⟩
    · rw [isValidId_iff] at hvid
      obtain ⟨M⟩ := hW.exists_planarMap_of_isVertexConnected_three h3
      have hnobad : ∀ (a b : V) (f g : Face M), ¬ IsBadFourCycle M a b f g := by
        intro a b f g hbad
        obtain ⟨hab, hfg, haf, hbf, hag, hbg, hne⟩ := isBadFourCycle_iff.mp hbad
        exact hne ((isVertexConnected_three_iff_no_bad_fourCycle h2 M hcard).mp h3
          a b f g hab hfg haf hbf hag hbg)
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Nat.card_eq_fintype_card] at hcard; omega)
      obtain ⟨cert, hok, hlen⟩ := fourCycleCert_complete hW hconn hnt h2 M hnobad hvid.1 hvid.2
      refine ⟨fun v ↦ (radialCertCodec fourCycleProto).enc (cert v), fun v ↦ ?_, ?_⟩
      · have hl := hlen v
        have hlog := nat_log_max_pow_le (n := Fintype.card V) (idExp := idExp) Fintype.card_pos
        have hmul : fourCycleCertSlope * Nat.log 2
              (max (Fintype.card V ^ idExp) (6 * Fintype.card V + 2)) ≤
            fourCycleCertSlope * ((idExp + 1) * Nat.log 2 (Fintype.card V) + (idExp + 5)) :=
          Nat.mul_le_mul_left _ hlog
        have hring :
            fourCycleCertSlope * ((idExp + 1) * Nat.log 2 (Fintype.card V) + (idExp + 5)) +
              fourCycleCertConst =
            fourCycleCertSlope * (idExp + 1) * Nat.log 2 (Fintype.card V) +
              (fourCycleCertSlope * (idExp + 5) + fourCycleCertConst) := by ring
        dsimp only at hl ⊢
        omega
      · exact verifierOfCodec_accepts_enc (radialCertCodec fourCycleProto)
          (checkRadialCert fourCycleProto) fun v ↦ (checkRadialCert_eq_true ..).mpr (hok v)
    · rw [isValidId_iff] at hvid
      obtain ⟨cert, _, hchk⟩ := verifierOfCodec_sound (radialCertCodec fourCycleProto)
        (checkRadialCert fourCycleProto) hacc
      have hok : ∀ v : V, RadialLocalOK fourCycleProto (vid v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u)) := fun v ↦
        (checkRadialCert_eq_true ..).mp (hchk v)
      obtain ⟨M, hnobad⟩ := fourCycleCert_sound hconn hvid.1 cert hok
      apply hnot3
      rw [isVertexConnected_three_iff_no_bad_fourCycle h2 M hcard]
      intro a b f g hab hfg haf hbf hag hbg
      by_contra hne
      exact hnobad a b f g (isBadFourCycle_iff.mpr ⟨hab, hfg, haf, hbf, hag, hbg, hne⟩)
  have hcomb := certifiesOn_and_of_promise hpre h4cert
  refine ⟨3 * (3 * C₂ + 3 * Cc) + 3 * (fourCycleCertSlope * (idExp + 1)),
    3 * (3 * D₂ + 3 * Dc + 6) + 3 * (fourCycleCertSlope * (idExp + 5) + fourCycleCertConst) + 6,
    andVerifier (andVerifier A₂ Ac) A₄, certifiesOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro V _ _ G _ hD h3 vid hvid
    have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
    have hcard : 4 ≤ Nat.card V := h3.add_one_le_natCard
    obtain ⟨cert, hlen, hacc⟩ := (certifiesOn_iff.mp hcomb).1 G hD ⟨⟨h2, hcard⟩, h3⟩ vid hvid
    refine ⟨cert, fun v ↦ le_trans (hlen v) (le_of_eq (by ring)), hacc⟩
  · intro V _ _ G _ hD hnot3 vid hvid bs hacc
    exact (certifiesOn_iff.mp hcomb).2 G hD (fun h ↦ hnot3 h.2) vid hvid bs hacc

/-- Certify `G.IsVertexConnected k` for `k ∈ {4, 5}` on connected Wagner-planar graphs in
`O(log n)` bits using `tenCycleProto (2 * k)` and `thm_kappa_radial`. -/
theorem certifiesOn_isVertexConnected_four_five.{u} {k : ℕ} (hk4 : 4 ≤ k) (hk5 : k ≤ 5)
    (idExp : ℕ) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected k) idExp (fun n ↦ C * Nat.log 2 n + D) A := by
  obtain ⟨C₃, D₃, A₃, h3cert⟩ := certifiesOn_isVertexConnected_three.{u} idExp
  obtain ⟨Cc, Dc, Ac, hcard_k⟩ := certifiesOn_card_ge.{u} (k + 1) idExp
  have hc_plan : CertifiesOn.{u}
      (fun _ G ↦ (G.IsWagnerPlanar ∧ G.Connected) ∧ G.IsVertexConnected 3)
      (fun V _ ↦ k + 1 ≤ Nat.card V) idExp (fun n ↦ Cc * Nat.log 2 n + Dc) Ac :=
    hcard_k.mono_dom fun _ _ h ↦ h.1.2
  have hpre := certifiesOn_and_of_promise h3cert hc_plan
  let _ : DecidableEq (RadialCert (tenCycleProto (2 * k))) := Classical.decEq _
  let A₁₀ : LocalVerifier :=
    verifierOfCodec (radialCertCodec (tenCycleProto (2 * k)))
      (checkRadialCert (tenCycleProto (2 * k)))
  have h10cert : CertifiesOn.{u}
      (fun V G ↦ (G.IsWagnerPlanar ∧ G.Connected) ∧ (G.IsVertexConnected 3 ∧ k + 1 ≤ Nat.card V))
      (fun _ G ↦ G.IsVertexConnected k) idExp
      (fun n ↦ tenCycleCertSlope * (idExp + 1) * Nat.log 2 n +
        (tenCycleCertSlope * (idExp + 5) + tenCycleCertConst)) A₁₀ := by
    refine certifiesOn_iff.mpr ⟨fun V _ _ G _ ⟨⟨hW, _⟩, ⟨h3, hcard⟩⟩ hk vid hvid ↦ ?_,
      fun V _ _ G _ ⟨⟨_, _⟩, ⟨h3, hcard⟩⟩ hnotk vid hvid bs hacc ↦ ?_⟩
    · rw [isValidId_iff] at hvid
      obtain ⟨M⟩ := hW.exists_planarMap_of_isVertexConnected_three h3
      have h5 : 5 ≤ Nat.card V := by omega
      have hκ_eq := (thm_kappa_radial h3 M h5).2
      have hgood : ∀ C : List (V ⊕ Face M), IsGChordlessCycle M C → ¬ IsGFacialCycle M C →
          2 * k ≤ C.length := fun C hch hnfac ↦ by
        have hk_le : (k : ENat) ≤ G.vertexConnectivity :=
          (isVertexConnected_iff_le_vertexConnectivity k).mp hk
        have hle_C : (k : ENat) ≤ ((C.length / 2 : ℕ) : ENat) :=
          le_trans hk_le (hκ_eq ▸ iInf₂_le C ⟨hch, hnfac⟩)
        have hle_nat : k ≤ C.length / 2 := by exact_mod_cast hle_C
        omega
      obtain ⟨cert, hok, hlen⟩ :=
        tenCycleCert_complete hW h3 M (by omega : 2 * k ≤ 10) hgood hvid.1 hvid.2
      refine ⟨fun v ↦ (radialCertCodec (tenCycleProto (2 * k))).enc (cert v), fun v ↦ ?_, ?_⟩
      · have hl := hlen v
        have hlog := nat_log_max_pow_le (n := Fintype.card V) (idExp := idExp) Fintype.card_pos
        have hmul : tenCycleCertSlope * Nat.log 2
              (max (Fintype.card V ^ idExp) (6 * Fintype.card V + 2)) ≤
            tenCycleCertSlope * ((idExp + 1) * Nat.log 2 (Fintype.card V) + (idExp + 5)) :=
          Nat.mul_le_mul_left _ hlog
        have hring :
            tenCycleCertSlope * ((idExp + 1) * Nat.log 2 (Fintype.card V) + (idExp + 5)) +
              tenCycleCertConst =
            tenCycleCertSlope * (idExp + 1) * Nat.log 2 (Fintype.card V) +
              (tenCycleCertSlope * (idExp + 5) + tenCycleCertConst) := by ring
        dsimp only at hl ⊢
        omega
      · exact verifierOfCodec_accepts_enc (radialCertCodec (tenCycleProto (2 * k)))
          (checkRadialCert (tenCycleProto (2 * k))) fun v ↦
            (checkRadialCert_eq_true ..).mpr (hok v)
    · rw [isValidId_iff] at hvid
      obtain ⟨cert, _, hchk⟩ := verifierOfCodec_sound (radialCertCodec (tenCycleProto (2 * k)))
        (checkRadialCert (tenCycleProto (2 * k))) hacc
      have hok : ∀ v : V, RadialLocalOK (tenCycleProto (2 * k)) (vid v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u)) := fun v ↦
        (checkRadialCert_eq_true ..).mp (hchk v)
      obtain ⟨M, hgood⟩ := tenCycleCert_sound h3 hvid.1 (by omega : 2 * k ≤ 10) cert hok
      have h5 : 5 ≤ Nat.card V := by omega
      have hκ_eq := (thm_kappa_radial h3 M h5).2
      apply hnotk
      rw [isVertexConnected_iff_le_vertexConnectivity k, hκ_eq]
      refine le_iInf₂ fun C ⟨hch, hnfac⟩ ↦ ?_
      have hlen := hgood C hch hnfac
      exact_mod_cast (show k ≤ C.length / 2 by omega)
  have hcomb := certifiesOn_and_of_promise hpre h10cert
  refine ⟨3 * (3 * C₃ + 3 * Cc) + 3 * (tenCycleCertSlope * (idExp + 1)),
    3 * (3 * D₃ + 3 * Dc + 6) + 3 * (tenCycleCertSlope * (idExp + 5) + tenCycleCertConst) + 6,
    andVerifier (andVerifier A₃ Ac) A₁₀, certifiesOn_iff.mpr ⟨?_, ?_⟩⟩
  · intro V _ _ G _ hD hk vid hvid
    have h3 : G.IsVertexConnected 3 := hk.anti (by exact_mod_cast (by omega : 3 ≤ k))
    have hcard : k + 1 ≤ Nat.card V := hk.add_one_le_natCard
    obtain ⟨cert, hlen, hacc⟩ := (certifiesOn_iff.mp hcomb).1 G hD ⟨⟨h3, hcard⟩, hk⟩ vid hvid
    refine ⟨cert, fun v ↦ le_trans (hlen v) (le_of_eq (by ring)), hacc⟩
  · intro V _ _ G _ hD hnotk vid hvid bs hacc
    exact (certifiesOn_iff.mp hcomb).2 G hD (fun h ↦ hnotk h.2) vid hvid bs hacc

/-- **Theorem 2 (`thm:planar-vc`, `main.tex:209-211`, `main.tex:1244-1410`)**: for every `k : ℕ`
and every polynomial identifier exponent `idExp : ℕ`, there exists an `O(log n)`-bit 1-round local
certification scheme for `k`-vertex-connectivity on connected Wagner-planar graphs. -/
theorem thm_planar_vc.{u} (k idExp : ℕ) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected k) idExp (fun n ↦ C * Nat.log 2 n + D) A := by
  match k with
  | 0 =>
    refine ⟨0, 0, ⟨fun _ _ _ ↦ true⟩, certifiesOn_iff.mpr
      ⟨fun _ _ _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ [], fun _ ↦ by simp,
        (LocalVerifier.accepts_iff _ _ _ _).mpr fun _ ↦ rfl⟩,
       fun _ _ _ _ _ _ hnot _ _ _ _ ↦ hnot (isVertexConnected_zero.mpr inferInstance)⟩⟩
  | 1 =>
    obtain ⟨C, D, A, hcard2⟩ := certifiesOn_card_ge.{u} 2 idExp
    refine ⟨C, D, A, certifiesOn_iff.mpr
      ⟨fun _ _ _ G _ hD h1 vid hvid ↦
        (certifiesOn_iff.mp hcard2).1 G hD.2 h1.add_one_le_natCard vid hvid,
       fun _ _ _ G _ hD hnot1 vid hvid bs hacc ↦ ?_⟩⟩
    refine (certifiesOn_iff.mp hcard2).2 G hD.2
      (fun h2 ↦ hnot1 (isVertexConnected_one.mpr ⟨hD.2, ?_⟩)) vid hvid bs hacc
    rw [Nat.card_eq_fintype_card] at h2
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  | 2 =>
    obtain ⟨C, D, A, h2⟩ := certifiesOn_isVertexConnected_two.{u} idExp
    exact ⟨C, D, A, h2.mono_dom fun _ _ h ↦ h.2⟩
  | 3 =>
    exact certifiesOn_isVertexConnected_three.{u} idExp
  | 4 =>
    exact certifiesOn_isVertexConnected_four_five.{u} (by omega) (by omega) idExp
  | 5 =>
    exact certifiesOn_isVertexConnected_four_five.{u} (by omega) (by omega) idExp
  | k' + 6 =>
    refine ⟨0, 0, ⟨fun _ _ _ ↦ false⟩, certifiesOn_iff.mpr
      ⟨fun _ _ _ _ _ hD hk _ _ ↦
        (not_isVertexConnected_six_of_isWagnerPlanar hD.1
          (hk.anti (by exact_mod_cast (by omega : 6 ≤ k' + 6)))).elim,
       fun V _ _ G _ _ _ vid _ bs hacc ↦ ?_⟩⟩
    have hv := (LocalVerifier.accepts_iff _ G vid bs).mp hacc (Classical.arbitrary V)
    simp at hv

end PlanarVertexConnectivityCertifiers

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonDegenerateWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_kappa_radial` (`5 ≤ Nat.card V`
with a genuine `3`-vertex-connected planar map `M` on `66` vertices admitting a `G`-chordless
non-`G`-facial cycle of length `10`, matching vertex connectivity `5`). -/
theorem witness_thm_kappa_radial :
    ∃ (M : PlanarMap (yesGraph (by decide : 8 ≤ 8))),
      (yesGraph (by decide : 8 ≤ 8)).IsVertexConnected 3 ∧
      5 ≤ Nat.card (Ring5V 8 ⊕ Bool) ∧
      (∃ C : List ((Ring5V 8 ⊕ Bool) ⊕ Face M), IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C) ∧
      (yesGraph (by decide : 8 ≤ 8)).vertexConnectivity = 5 := by
  obtain ⟨M, _⟩ := exists_planarMap_yesGraph (by decide : 8 ≤ 8)
  have h5 : (yesGraph (by decide : 8 ≤ 8)).IsVertexConnected 5 :=
    yesGraph_isVertexConnected_five (by decide : 8 ≤ 8)
  have h3 : (yesGraph (by decide : 8 ≤ 8)).IsVertexConnected 3 := h5.anti (by decide)
  have hcard : 5 ≤ Nat.card (Ring5V 8 ⊕ Bool) := le_trans (by decide) h5.add_one_le_natCard
  have hW : (yesGraph (by decide : 8 ≤ 8)).IsWagnerPlanar :=
    yesGraph_isWagnerPlanar (by decide : 8 ≤ 8)
  have hnot6 : ¬ (yesGraph (by decide : 8 ≤ 8)).IsVertexConnected 6 :=
    not_isVertexConnected_six_of_isWagnerPlanar hW
  have hκ5 : (yesGraph (by decide : 8 ≤ 8)).vertexConnectivity = 5 := by
    have _ : Nonempty (Ring5V 8 ⊕ Bool) := h5.nonempty
    have hge : (5 : ENat) ≤ (yesGraph (by decide : 8 ≤ 8)).vertexConnectivity :=
      (isVertexConnected_iff_le_vertexConnectivity 5).mp h5
    have hlt : (yesGraph (by decide : 8 ≤ 8)).vertexConnectivity < 6 := by
      by_contra hge6
      push Not at hge6
      exact hnot6 ((isVertexConnected_iff_le_vertexConnectivity 6).mpr hge6)
    cases hκ : (yesGraph (by decide : 8 ≤ 8)).vertexConnectivity with
    | top => rw [hκ] at hlt; simp at hlt
    | coe m =>
      rw [hκ] at hge hlt
      have h1 : 5 ≤ m := by exact_mod_cast hge
      have h2 : m < 6 := by exact_mod_cast hlt
      have : m = 5 := by omega
      exact_mod_cast this
  exact ⟨M, h3, hcard, (thm_kappa_radial h3 M hcard).1, hκ5⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_planar_vc`: for every `k ≤ 5`,
the connected Wagner-planar `66`-vertex graph `yesGraph 8` satisfies both the promise domain and
`IsVertexConnected k`, while `noGraph 8` (`132` vertices) satisfies the promise domain and
`¬ IsVertexConnected 3`. -/
theorem witness_thm_planar_vc {k : ℕ} (hk : k ≤ 5) :
    ((yesGraph (by decide : 8 ≤ 8)).IsWagnerPlanar ∧
      (yesGraph (by decide : 8 ≤ 8)).Connected ∧
      (yesGraph (by decide : 8 ≤ 8)).IsVertexConnected k) ∧
    ((noGraph (by decide : 8 ≤ 8)).IsWagnerPlanar ∧
      (noGraph (by decide : 8 ≤ 8)).Connected ∧
      ¬ (noGraph (by decide : 8 ≤ 8)).IsVertexConnected 3) := by
  have h5 := yesGraph_isVertexConnected_five (by decide : 8 ≤ 8)
  refine ⟨⟨yesGraph_isWagnerPlanar (by decide), h5.connected (by decide),
      h5.anti (by exact_mod_cast hk)⟩,
    ⟨noGraph_isWagnerPlanar (by decide), ?_, noGraph_not_isVertexConnected_three (by decide)⟩⟩
  exact twoSwitchGraph_connected (yesUVDart (by decide : 8 ≤ 8)) (yesUVDart (by decide : 8 ≤ 8))
    (yesGraph_deleteUV_connected (by decide)) (yesGraph_deleteUV_connected (by decide))

/-- Joint non-vacuity and `Θ(log n)`-tightness witness combining Theorem 1
(`thm_k_conn_lower_planar`) and Theorem 2 (`thm_planar_vc`): for any `3 ≤ k ≤ 5` and `2 ≤ idExp`,
Theorem 2 yields a genuine certifier satisfying all hypotheses of Theorem 1, whose certificate size
is bounded both above by `C * Nat.log 2 n + D` and below by `Ω(log n)` on all `8 * L + 2`-vertex
planar instances (`L ≥ 8`). -/
theorem witness_thm_k_conn_lower_planar_and_tightness.{u} {k idExp : ℕ}
    (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (hid : 2 ≤ idExp) :
    ∃ (C D : ℕ) (A : LocalVerifier),
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected k) idExp (fun n ↦ C * Nat.log 2 n + D) A ∧
      (∀ L : ℕ, 8 ≤ L →
        Nat.log 2 (8 * L + 2) ≤ 20 * (C * Nat.log 2 (8 * L + 2) + D) + 22) := by
  obtain ⟨C, D, A, hcert⟩ := thm_planar_vc.{u} k idExp
  exact ⟨C, D, A, hcert, fun _ hL ↦
    thm_k_conn_lower_planar.{u} hk3 hk5 hid A _ (Or.inr hcert) hL⟩

end NonDegenerateWitnesses

end Papers.arxiv_2607_13677
