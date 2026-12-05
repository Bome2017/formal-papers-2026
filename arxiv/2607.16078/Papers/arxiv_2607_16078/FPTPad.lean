module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.Instances
public import Papers.arxiv_2607_16078.TreeLPTime
public import CslibFrontier.Computability.Complexity.Parameterized
import Papers.arxiv_2607_16078.TreeStructure
import CslibFrontier.Computability.GenericRAM.Native.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Unary-Padding FPT Bridge and Polynomial-Time BFS Tree Recognition

This module provides two shared foundations used by the parameterized complexity theorems in
`Pseudopolynomial.lean` (`maxFixedWeight`) and `VisibilityFPT.lean` (`treeVisibility` and LCA `P`):

1. **Unary-padding `FPT` bridge** via `Cslib.GenericRAM.NativeCertificate.iterate`:
   * `computableInFPTTime_pair_unary_of_poly`: attaches a poly-time parameter-bounded value `f a`
     in unary (`encUnary`) in FPT time;
   * `computableInFPTTime_pair_two_pow_unary_of_poly`: attaches `2 ^ E a` in unary in FPT time;
   * `mem_FPT_of_polyTime_padded`: reduces `A ∈ FPT encA κ` to ordinary `ComputableInPolyTime`
     decidability on the unary-padded input `(a, pad a)`.
2. **Polynomial-time BFS ordering, tree recognition, and bottom-up rooting**:
   * `bfsOrder`, `isTreeBool`, and `childrenOf`, each proved `ComputableInPolyTime`;
   * `buildRootedTree` with `buildRootedTree_isRootingOf` and `isTreeBool_eq_true_iff`, bridging
     binary-encoded graphs `Cslib.Complexity.Graph` to `RootedTree {v // v ∈ G.vertices}`.

## Main definitions

* `Papers.arxiv_2607_16078.bfsStep`, `bfsInit`, `bfsOrder`, `parentList`, `isTreeBool`,
  `childrenOf`, `buildRootedTreeAux`, `buildRootedTree`.

## Main results

* `Papers.arxiv_2607_16078.computableInFPTTime_pair_unary_of_poly`.
* `Papers.arxiv_2607_16078.computableInFPTTime_pair_two_pow_unary_of_poly`.
* `Papers.arxiv_2607_16078.mem_FPT_of_polyTime_padded`.
* `Papers.arxiv_2607_16078.computableInPolyTime_bfsOrder`,
  `computableInPolyTime_isTreeBool`, `computableInPolyTime_childrenOf`.
* `Papers.arxiv_2607_16078.buildRootedTree_isRootingOf`, `isTreeBool_eq_true_iff`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

section FPTPadding

/-- General unary-iteration FPT padding bridge: if `n : α → ℕ` is polynomial-time in binary with
`n a ≤ N (κ a)` and `step : ℕ → ℕ` is polynomial-time in unary whose iterates stay bounded by
`B (κ a)` along `0 ≤ j ≤ n a`, then `a ↦ (a, step^[n a] init)` is computable in FPT time with the
second component encoded in unary (`encUnary`). -/
theorem computableInFPTTime_pair_iterate_unary {α : Type} {encA : α ↪ List Bool} {κ : α → ℕ}
    {n : α → ℕ} {init : ℕ} {step : ℕ → ℕ} {N B : ℕ → ℕ}
    (hn : ComputableInPolyTime n encA encNat)
    (hstep : ComputableInPolyTime step encUnary encUnary)
    (hn_le : ∀ a, n a ≤ N (κ a))
    (hB : ∀ a, ∀ j ≤ n a, step^[j] init ≤ B (κ a)) :
    ComputableInFPTTime (fun a => (a, step^[n a] init)) encA (encPair encA encUnary) κ := by
  let cid := NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encA))
  let cn := NativeCertificate.ofPolyTime hn
  let cinit := NativeCertificate.const (ei := encA) (em := encUnary) init
  let cstep := NativeCertificate.ofPolyTime hstep
  let cit := NativeCertificate.iterate cn cinit cstep
  let cpair := cid.prod cit
  obtain ⟨pId, hpId_poly, _, hpId_le⟩ := exists_mono_poly_cert
    (ComputableInPolyTime.id' (encIn := encA))
  obtain ⟨cId, dId, hcId⟩ := Cslib.polynomiallyBounded_iff_le.mp hpId_poly
  obtain ⟨pn, hpn_poly, _, hpn_le⟩ := exists_mono_poly_cert hn
  obtain ⟨cn0, dn0, hcn0⟩ := Cslib.polynomiallyBounded_iff_le.mp hpn_poly
  obtain ⟨pStep, _, hpStep_mono, hpStep_le⟩ := exists_mono_poly_cert hstep
  let c : ℕ := max (max dId dn0) 1
  let F : ℕ → ℕ := fun k =>
    cId + cn0 + 2 +
      (N k + 1) * (pStep (B k) + B k + (Nat.log2 (N k) + 2) ^ 2) +
      (pStep (B k) + B k + Nat.log2 (N k) + 1)
  have hLpow (L d : ℕ) (hd : d ≤ c) : (L + 1) ^ d ≤ (L + 1) ^ c :=
    Nat.pow_le_pow_right (Nat.succ_pos L) hd
  have h1pow (L : ℕ) : 1 ≤ (L + 1) ^ c := Nat.one_le_pow c _ (Nat.succ_pos L)
  have htime : ∀ a, cpair.time a ≤ F (κ a) * ((encA a).length + 1) ^ c := by
    intro a
    set L := (encA a).length
    have hIdT : cid.time a ≤ cId * (L + 1) ^ c :=
      (hpId_le a).1.trans ((hcId L).trans (Nat.mul_le_mul_left cId (hLpow L dId (by omega))))
    have hnT : cn.time a ≤ cn0 * (L + 1) ^ c :=
      (hpn_le a).1.trans ((hcn0 L).trans (Nat.mul_le_mul_left cn0 (hLpow L dn0 (by omega))))
    have hinitT : cinit.time a ≤ (L + 1) ^ c := by
      rw [NativeCertificate.const_time]
      exact (Nat.le_succ L).trans (by simpa only [pow_one] using hLpow L 1 (by omega))
    have hR : NativeCertificate.maxRoundTime cstep (n a) init ≤ pStep (B (κ a)) := by
      refine NativeCertificate.maxRoundTime_le cstep (n a) init fun j hj => ?_
      refine (hpStep_le (step^[j] init)).1.trans (hpStep_mono ?_)
      simpa only [encUnary_apply, List.length_replicate] using hB a j hj
    have hS : NativeCertificate.maxStateLength encUnary step (n a) init ≤ B (κ a) := by
      refine NativeCertificate.maxStateLength_le encUnary step (n a) init fun j hj => ?_
      simpa only [encUnary_apply, List.length_replicate] using hB a j hj
    have hlog : (encNat (n a)).length ≤ Nat.log2 (N (κ a)) + 1 :=
      length_encNat_le_log2 (hn_le a)
    have hsq : ((encNat (n a)).length + 1) ^ 2 ≤ (Nat.log2 (N (κ a)) + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hloop : (n a + 1) * (NativeCertificate.maxRoundTime cstep (n a) init +
        NativeCertificate.maxStateLength encUnary step (n a) init +
        ((encNat (n a)).length + 1) ^ 2) ≤
        (N (κ a) + 1) * (pStep (B (κ a)) + B (κ a) + (Nat.log2 (N (κ a)) + 2) ^ 2) :=
      Nat.mul_le_mul (Nat.add_le_add_right (hn_le a) 1) (by omega)
    have h1 := h1pow L
    have hloopP := Nat.mul_le_mul_left
      ((N (κ a) + 1) * (pStep (B (κ a)) + B (κ a) + (Nat.log2 (N (κ a)) + 2) ^ 2)) h1
    have hcp : cpair.time a = cid.time a + (cn.time a + cinit.time a +
        (n a + 1) * (NativeCertificate.maxRoundTime cstep (n a) init +
          NativeCertificate.maxStateLength encUnary step (n a) init +
          ((encNat (n a)).length + 1) ^ 2)) := rfl
    rw [hcp]
    dsimp only [F]
    nlinarith
  have hspace : ∀ a, cpair.space a ≤ F (κ a) * ((encA a).length + 1) ^ c := by
    intro a
    set L := (encA a).length
    have hIdS : cid.space a ≤ cId * (L + 1) ^ c :=
      (hpId_le a).2.trans ((hcId L).trans (Nat.mul_le_mul_left cId (hLpow L dId (by omega))))
    have hnS : cn.space a ≤ cn0 * (L + 1) ^ c :=
      (hpn_le a).2.trans ((hcn0 L).trans (Nat.mul_le_mul_left cn0 (hLpow L dn0 (by omega))))
    have hinitS : cinit.space a ≤ (L + 1) ^ c := by
      rw [NativeCertificate.const_space]
      exact (Nat.le_succ L).trans (by simpa only [pow_one] using hLpow L 1 (by omega))
    have hR : NativeCertificate.maxRoundSpace cstep (n a) init ≤ pStep (B (κ a)) := by
      refine NativeCertificate.maxRoundSpace_le cstep (n a) init fun j hj => ?_
      refine (hpStep_le (step^[j] init)).2.trans (hpStep_mono ?_)
      simpa only [encUnary_apply, List.length_replicate] using hB a j hj
    have hS : NativeCertificate.maxStateLength encUnary step (n a) init ≤ B (κ a) := by
      refine NativeCertificate.maxStateLength_le encUnary step (n a) init fun j hj => ?_
      simpa only [encUnary_apply, List.length_replicate] using hB a j hj
    have hlog : (encNat (n a)).length ≤ Nat.log2 (N (κ a)) + 1 :=
      length_encNat_le_log2 (hn_le a)
    have hcp : cpair.space a = cid.space a + (cn.space a + cinit.space a +
        NativeCertificate.maxRoundSpace cstep (n a) init +
        NativeCertificate.maxStateLength encUnary step (n a) init +
        (encNat (n a)).length) := rfl
    rw [hcp]
    have h1 := h1pow L
    have htail : pStep (B (κ a)) + B (κ a) + Nat.log2 (N (κ a)) + 1 ≤
        (pStep (B (κ a)) + B (κ a) + Nat.log2 (N (κ a)) + 1) * (L + 1) ^ c :=
      Nat.le_mul_of_pos_right _ h1
    have hsub : cId + cn0 + 1 + (pStep (B (κ a)) + B (κ a) + Nat.log2 (N (κ a)) + 1) ≤ F (κ a) := by
      dsimp only [F]; omega
    calc cid.space a + (cn.space a + cinit.space a +
          NativeCertificate.maxRoundSpace cstep (n a) init +
          NativeCertificate.maxStateLength encUnary step (n a) init + (encNat (n a)).length)
        ≤ cId * (L + 1) ^ c + cn0 * (L + 1) ^ c + 1 * (L + 1) ^ c +
          (pStep (B (κ a)) + B (κ a) + Nat.log2 (N (κ a)) + 1) * (L + 1) ^ c := by omega
      _ = (cId + cn0 + 1 + (pStep (B (κ a)) + B (κ a) + Nat.log2 (N (κ a)) + 1)) * (L + 1) ^ c := by
          ring
      _ ≤ F (κ a) * (L + 1) ^ c := Nat.mul_le_mul_right _ hsub
  exact ComputableInO.computableInFPTTime (F := F) (c := c) (cpair.computes.mono_le htime hspace)

private lemma iterate_succ_zero (m : ℕ) : ((· + 1) : ℕ → ℕ)^[m] 0 = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]

private lemma iterate_double_one (m : ℕ) : (fun x : ℕ => x + x)^[m] 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    omega

/-- Attach a poly-time parameter-bounded natural number `f a` in unary (`encUnary`) in FPT time. -/
theorem computableInFPTTime_pair_unary_of_poly {α : Type} {encA : α ↪ List Bool} {κ : α → ℕ}
    {f : α → ℕ} {F : ℕ → ℕ}
    (hf : ComputableInPolyTime f encA encNat) (hbound : ∀ a, f a ≤ F (κ a)) :
    ComputableInFPTTime (fun a => (a, f a)) encA (encPair encA encUnary) κ := by
  have h := computableInFPTTime_pair_iterate_unary (encA := encA) (κ := κ)
    (n := f) (init := 0) (step := (· + 1)) (N := F) (B := F)
    hf ComputableInPolyTime.unary_succ hbound
    (fun a j hj => by rw [iterate_succ_zero]; exact hj.trans (hbound a))
  have heq : (fun a => (a, ((· + 1) : ℕ → ℕ)^[f a] 0)) = fun a => (a, f a) :=
    funext fun a => by rw [iterate_succ_zero]
  rwa [heq] at h

/-- Attach `2 ^ E a` in unary (`encUnary`) in FPT time whenever `E : α → ℕ` is poly-time in binary
and bounded by `G (κ a)`. -/
theorem computableInFPTTime_pair_two_pow_unary_of_poly {α : Type} {encA : α ↪ List Bool}
    {κ : α → ℕ} {E : α → ℕ} {G : ℕ → ℕ}
    (hE : ComputableInPolyTime E encA encNat) (hbound : ∀ a, E a ≤ G (κ a)) :
    ComputableInFPTTime (fun a => (a, 2 ^ E a)) encA (encPair encA encUnary) κ := by
  have hdouble : ComputableInPolyTime (fun x : ℕ => x + x) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod
        (ComputableInPolyTime.id' (encIn := encUnary)))
  have h := computableInFPTTime_pair_iterate_unary (encA := encA) (κ := κ)
    (n := E) (init := 1) (step := fun x => x + x) (N := G) (B := fun k => 2 ^ G k)
    hE hdouble hbound
    (fun a j hj => by
      rw [iterate_double_one]
      exact Nat.pow_le_pow_right (by omega) (hj.trans (hbound a)))
  have heq : (fun a => (a, (fun x : ℕ => x + x)^[E a] 1)) = fun a => (a, 2 ^ E a) :=
    funext fun a => by rw [iterate_double_one]
  rwa [heq] at h

/-- Reduce `A ∈ FPT encA κ` to ordinary `ComputableInPolyTime` decidability on a unary-padded pair
`pad a = (a, padVal a)`. -/
theorem mem_FPT_of_polyTime_padded {α : Type} {encA : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    {pad : α → α × ℕ} {dec : α × ℕ → Bool}
    (hpad : ComputableInFPTTime pad encA (encPair encA encUnary) κ)
    (hdec : ComputableInPolyTime dec (encPair encA encUnary) encBool)
    (hiff : ∀ a, a ∈ A ↔ dec (pad a) = true) :
    A ∈ FPT encA κ := by
  rw [mem_FPT_iff_computableInFPTTime]
  refine ⟨dec ∘ pad, ?_, hiff⟩
  exact (hdec.computableInFPTTime (fun _ => 0)).comp hpad (h := fun _ => 0) (fun _ => le_rfl)

end FPTPadding

section BFSTreeRecognizer

/-- One breadth-first expansion layer on `G` with distinct vertex list `V` and visited list
`vis`. -/
def bfsStep (G : Graph) (V vis : List ℕ) : List ℕ :=
  vis ++ V.filter fun v => !(vis.contains v) && vis.any fun u => G.adjBool u v

/-- Initial visited list for BFS: empty if `G` has no vertices, `[r]` for the first vertex `r`
otherwise. -/
def bfsInit (G : Graph) : List ℕ :=
  if G.distinctVertices.isEmpty then [] else [G.distinctVertices.headD 0]

/-- Breadth-first traversal order of `G` starting from the first vertex in `G.distinctVertices`. -/
def bfsOrder (G : Graph) : List ℕ :=
  (bfsStep G G.distinctVertices)^[G.distinctVertices.length] (bfsInit G)

/-- Neighbors of `v` appearing strictly before index `idx` in `ord`. -/
def parentList (G : Graph) (ord : List ℕ) (idx v : ℕ) : List ℕ :=
  (ord.take idx).filter fun u => G.adjBool u v

/-- Polynomial-time tree recognizer on binary-encoded `Graph`s: `G` is non-empty, BFS visits every
distinct vertex, and every non-root vertex in `bfsOrder G` has a unique earlier neighbor. -/
def isTreeBool (G : Graph) : Bool :=
  let V := G.distinctVertices
  let ord := bfsOrder G
  !(V.isEmpty) && (ord.length == V.length) &&
    ord.zipIdx.all fun p =>
      (p.2 == 0) || ((parentList G ord p.2 p.1).length == 1)

/-- Children of `u` in the BFS rooting `ord` of `G`: neighbors of `u` appearing strictly after `u`
in `ord`. -/
def childrenOf (G : Graph) (ord : List ℕ) (u : ℕ) : List ℕ :=
  (ord.drop (ord.idxOf u + 1)).filter fun v => G.adjBool u v

private lemma bfsStep_nodup_subset {G : Graph} {V vis : List ℕ}
    (hV : V.Nodup) (hvis : vis.Nodup) (hsub : ∀ v ∈ vis, v ∈ V) :
    (bfsStep G V vis).Nodup ∧ ∀ v ∈ bfsStep G V vis, v ∈ V := by
  dsimp only [bfsStep]
  refine ⟨List.nodup_append.mpr ⟨hvis, hV.filter _, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hy
    exact hy.2.1 hx
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hsub v hv
    · exact (List.mem_filter.mp hv).1

private lemma bfsInit_nodup_subset (G : Graph) :
    (bfsInit G).Nodup ∧ ∀ v ∈ bfsInit G, v ∈ G.distinctVertices := by
  dsimp only [bfsInit]
  cases hV : G.distinctVertices with
  | nil => simp
  | cons r rest => simp

private lemma bfsOrder_iter_nodup_subset (G : Graph) (k : ℕ) :
    ((bfsStep G G.distinctVertices)^[k] (bfsInit G)).Nodup ∧
      ∀ v ∈ (bfsStep G G.distinctVertices)^[k] (bfsInit G), v ∈ G.distinctVertices := by
  induction k with
  | zero => exact bfsInit_nodup_subset G
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bfsStep_nodup_subset G.nodup_distinctVertices ih.1 ih.2

theorem bfsOrder_nodup (G : Graph) : (bfsOrder G).Nodup :=
  (bfsOrder_iter_nodup_subset G G.distinctVertices.length).1

theorem bfsOrder_subset_distinctVertices (G : Graph) :
    ∀ v ∈ bfsOrder G, v ∈ G.distinctVertices :=
  (bfsOrder_iter_nodup_subset G G.distinctVertices.length).2

private lemma nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have hcard : l₁.toFinset.card ≤ l₂.toFinset.card :=
    Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup h1] at hcard
  exact hcard.trans (List.toFinset_card_le l₂)

theorem bfsOrder_length_le (G : Graph) : (bfsOrder G).length ≤ G.distinctVertices.length :=
  nodup_length_le_of_subset (bfsOrder_nodup G) (bfsOrder_subset_distinctVertices G)

private lemma encNat_length_le_of_mem_list {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    (encNat v).length ≤ (encList encNat l).length := by
  have hmem : (encNat v).length ∈ l.map (fun a => (encNat a).length) :=
    List.mem_map.mpr ⟨v, hv, rfl⟩
  exact (List.le_sum_of_mem hmem).trans (sum_length_le_length_encList encNat l)

private lemma polyTime_not {α : Type} {ei : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f ei encBool) :
    ComputableInPolyTime (fun x => !f x) ei encBool :=
  (hf.ite (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).of_enc_eq
    fun x => by cases f x <;> rfl

private lemma polyTime_and {α : Type} {ei : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f ei encBool) (hg : ComputableInPolyTime g ei encBool) :
    ComputableInPolyTime (fun x => f x && g x) ei encBool :=
  (hf.ite hg (ComputableInPolyTime.const false)).of_enc_eq fun x => by cases f x <;> rfl

private lemma polyTime_or {α : Type} {ei : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f ei encBool) (hg : ComputableInPolyTime g ei encBool) :
    ComputableInPolyTime (fun x => f x || g x) ei encBool :=
  (hf.ite (ComputableInPolyTime.const true) hg).of_enc_eq fun x => by cases f x <;> rfl

private lemma computableInPolyTime_bfsStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => bfsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold bfsStep
  let encP := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.1) encP encGraph :=
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) (encList encNat))
  have hV : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) (encList encNat))
  have hvis : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd (encPair encGraph (encList encNat)) (encList encNat)
  have hnotMem : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => !(q.1.2.contains q.2))
      (encPair encP encNat) encBool :=
    polyTime_not (ComputableInPolyTime.contains
      (hvis.comp (ComputableInPolyTime.fst encP encNat))
      (ComputableInPolyTime.snd encP encNat))
  have hany : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => q.1.2.any fun u => q.1.1.1.adjBool u q.2)
      (encPair encP encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput
      (list := fun q : ((Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
      (test := fun q u => q.1.1.1.adjBool u q.2)
      (hvis.comp (ComputableInPolyTime.fst encP encNat)) ?_
    exact Graph.computableInPolyTime_adjBool_comp
      (hG.comp ((ComputableInPolyTime.fst encP encNat).comp
        (ComputableInPolyTime.fst (encPair encP encNat) encNat)))
      (ComputableInPolyTime.snd (encPair encP encNat) encNat)
      ((ComputableInPolyTime.snd encP encNat).comp
        (ComputableInPolyTime.fst (encPair encP encNat) encNat))
  have hpred : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ =>
        !(q.1.2.contains q.2) && q.1.2.any fun u => q.1.1.1.adjBool u q.2)
      (encPair encP encNat) encBool :=
    polyTime_and hnotMem hany
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun p v => !(p.2.contains v) && p.2.any fun u => p.1.1.adjBool u v) hV hpred
  exact (ComputableInPolyTime.listAppend encNat).comp (hvis.prod hfilt)

/-- `bfsOrder` is computable in polynomial time. -/
theorem computableInPolyTime_bfsOrder :
    ComputableInPolyTime bfsOrder encGraph (encList encNat) := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hpar : ComputableInPolyTime (fun G : Graph => (G, G.distinctVertices))
      encGraph (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.id' (encIn := encGraph)).prod hV
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hinit : ComputableInPolyTime bfsInit encGraph (encList encNat) := by
    unfold bfsInit
    exact ((ComputableInPolyTime.listIsEmpty' encNat).comp hV).ite
      (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.listHeadDWithInput hV (ComputableInPolyTime.const 0)).cons'
        (ComputableInPolyTime.const []))
  obtain ⟨cV, dV, hcV⟩ := hV.polyBounded_length.exists_le
  let size : Graph → ℕ := fun G =>
    (encGraph G).length * (2 * (cV * ((encGraph G).length + 1) ^ dV) + 1)
  have hsize : PolyBounded (fun G => (encGraph G).length) size := by
    have hp : Cslib.PolynomiallyBounded (fun n => n * (2 * (cV * (n + 1) ^ dV) + 1)) := by
      fun_prop
    obtain ⟨C, D, hCD⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
    exact PolyBounded.of_forall_le C D fun G => hCD (encGraph G).length
  have hspec := ComputableInPolyTime.iterateWith_spec
    (par := fun G => (G, G.distinctVertices))
    (count := fun G => G.distinctVertices.length)
    (init := bfsInit)
    (step := fun p vis => bfsStep p.1 p.2 vis)
    hpar hcount hinit computableInPolyTime_bfsStep
    (invariant := fun G _ vis => vis.Nodup ∧ ∀ v ∈ vis, v ∈ G.distinctVertices)
    (fun G => bfsInit_nodup_subset G)
    (fun G _ _ _ h => bfsStep_nodup_subset G.nodup_distinctVertices h.1 h.2)
    hsize
    (fun G _ vis _ ⟨hnd, hsub⟩ => by
      have hlen : vis.length ≤ (encGraph G).length :=
        (nodup_length_le_of_subset hnd hsub).trans G.length_distinctVertices_le
      have hboundElem : ∀ v ∈ vis, (encNat v).length ≤ cV * ((encGraph G).length + 1) ^ dV :=
        fun v hv => (encNat_length_le_of_mem_list (hsub v hv)).trans (hcV G)
      exact (length_encList_le encNat vis hboundElem).trans
        (Nat.mul_le_mul_right _ hlen))
  exact hspec.1

/-- `isTreeBool` is computable in polynomial time. -/
theorem computableInPolyTime_isTreeBool :
    ComputableInPolyTime isTreeBool encGraph encBool := by
  unfold isTreeBool
  have hV := Graph.computableInPolyTime_distinctVertices
  have hord := computableInPolyTime_bfsOrder
  have hnonempty : ComputableInPolyTime (fun G : Graph => !G.distinctVertices.isEmpty)
      encGraph encBool :=
    polyTime_not ((ComputableInPolyTime.listIsEmpty' encNat).comp hV)
  have hlenEq : ComputableInPolyTime
      (fun G : Graph => (bfsOrder G).length == G.distinctVertices.length)
      encGraph encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encNat).comp hord)
      ((ComputableInPolyTime.length_list encNat).comp hV)
  have hzip : ComputableInPolyTime (fun G : Graph => (bfsOrder G).zipIdx)
      encGraph (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hord
  let encQ := encPair encGraph (encPair encNat encUnary)
  have hparLen : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) => (parentList q.1 (bfsOrder q.1) q.2.2 q.2.1).length)
      encQ encUnary := by
    unfold parentList
    have htake : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => (bfsOrder q.1).take q.2.2) encQ (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput
        (hord.comp (ComputableInPolyTime.fst encGraph (encPair encNat encUnary)))
        ((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.snd encGraph (encPair encNat encUnary)))
    have hadj : ComputableInPolyTime
        (fun r : (Graph × (ℕ × ℕ)) × ℕ => r.1.1.adjBool r.2 r.1.2.1)
        (encPair encQ encNat) encBool :=
      Graph.computableInPolyTime_adjBool_comp
        ((ComputableInPolyTime.fst encGraph (encPair encNat encUnary)).comp
          (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.snd encQ encNat)
        ((ComputableInPolyTime.fst encNat encUnary).comp
          ((ComputableInPolyTime.snd encGraph (encPair encNat encUnary)).comp
            (ComputableInPolyTime.fst encQ encNat)))
    exact (ComputableInPolyTime.length_list encNat).comp
      (ComputableInPolyTime.filterWithInput (test := fun q u => q.1.adjBool u q.2.1) htake hadj)
  have hcheck : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) =>
        (q.2.2 == 0) || ((parentList q.1 (bfsOrder q.1) q.2.2 q.2.1).length == 1))
      encQ encBool :=
    polyTime_or
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.snd encGraph (encPair encNat encUnary)))
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.unary_beq hparLen (ComputableInPolyTime.const 1))
  have hall : ComputableInPolyTime
      (fun G : Graph => (bfsOrder G).zipIdx.all fun p =>
        (p.2 == 0) || ((parentList G (bfsOrder G) p.2 p.1).length == 1))
      encGraph encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun G p => (p.2 == 0) || ((parentList G (bfsOrder G) p.2 p.1).length == 1))
      hzip hcheck
  exact polyTime_and (polyTime_and hnonempty hlenEq) hall

/-- `childrenOf` is computable in polynomial time in `(G, ord, u)`. -/
theorem computableInPolyTime_childrenOf :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => childrenOf p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold childrenOf
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encP encGraph :=
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)
  have hord : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)
  have hu : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
  have hidx : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.idxOf p.2 + 1)
      encP encUnary :=
    ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.idxOfWithInput hord hu)
  have hdrop : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.2.drop (p.1.2.idxOf p.2 + 1))
      encP (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hord hidx
  have hadj : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1.adjBool q.1.2 q.2)
      (encPair encP encNat) encBool :=
    Graph.computableInPolyTime_adjBool_comp
      (hG.comp (ComputableInPolyTime.fst encP encNat))
      (hu.comp (ComputableInPolyTime.fst encP encNat))
      (ComputableInPolyTime.snd encP encNat)
  exact ComputableInPolyTime.filterWithInput
    (test := fun p v => p.1.1.adjBool p.2 v) hdrop hadj

/-! ### Correctness of `isTreeBool` and `buildRootedTree` -/

theorem mem_bfsOrder_of_isTreeBool {G : Graph} (ht : isTreeBool G = true) (v : ℕ) :
    v ∈ bfsOrder G ↔ v ∈ G.vertices := by
  dsimp only [isTreeBool] at ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
  have hlen : (bfsOrder G).length = G.distinctVertices.length := ht.1.2
  rw [← Graph.mem_distinctVertices]
  constructor
  · exact bfsOrder_subset_distinctVertices G v
  · intro hv
    by_contra hnot
    have hsub : (bfsOrder G).toFinset ⊂ G.distinctVertices.toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨v, List.mem_toFinset.mpr hv, by simpa using hnot⟩
      · intro x hx
        exact List.mem_toFinset.mpr (bfsOrder_subset_distinctVertices G x (List.mem_toFinset.mp hx))
    have hlt := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup (bfsOrder_nodup G),
      List.toFinset_card_of_nodup G.nodup_distinctVertices] at hlt
    omega

theorem bfsOrder_ne_nil_of_isTreeBool {G : Graph} (ht : isTreeBool G = true) :
    bfsOrder G ≠ [] := by
  dsimp only [isTreeBool] at ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
  intro hnil
  rw [hnil, List.length_nil] at ht
  have hnilV : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero ht.1.2.symm
  rw [hnilV] at ht
  simp at ht

private lemma parentList_length_eq_one_of_isTreeBool {G : Graph} (ht : isTreeBool G = true)
    {v : ℕ} (hv : v ∈ bfsOrder G) (hpos : 0 < (bfsOrder G).idxOf v) :
    (parentList G (bfsOrder G) ((bfsOrder G).idxOf v) v).length = 1 := by
  dsimp only [isTreeBool] at ht
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  have hlt : (bfsOrder G).idxOf v < (bfsOrder G).length := List.idxOf_lt_length_of_mem hv
  have hmemZip : (v, (bfsOrder G).idxOf v) ∈ (bfsOrder G).zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨(bfsOrder G).idxOf v, by simpa using hlt, ?_⟩
    simp [List.getElem_zipIdx]
  rcases ht.2 _ hmemZip with h0 | h1
  · omega
  · exact h1

private lemma mem_parentList_iff {G : Graph} {ord : List ℕ} (hnd : ord.Nodup)
    {u v : ℕ} :
    u ∈ parentList G ord (ord.idxOf v) v ↔
      u ∈ ord ∧ ord.idxOf u < ord.idxOf v ∧ G.toSimpleGraph.Adj u v := by
  dsimp only [parentList]
  rw [List.mem_filter, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨htake, hadj⟩
    have hu : u ∈ ord := List.mem_of_mem_take htake
    rw [List.mem_iff_getElem] at htake
    obtain ⟨j, hj, rfl⟩ := htake
    simp only [List.length_take, lt_min_iff] at hj
    rw [List.getElem_take] at hu hadj ⊢
    rw [List.Nodup.idxOf_getElem hnd _ hj.2]
    exact ⟨hu, hj.1, hadj⟩
  · rintro ⟨hu, hlt, hadj⟩
    refine ⟨?_, hadj⟩
    rw [List.mem_iff_getElem]
    have hlen : ord.idxOf u < (ord.take (ord.idxOf v)).length := by
      rw [List.length_take]
      exact lt_min hlt (List.idxOf_lt_length_of_mem hu)
    refine ⟨ord.idxOf u, hlen, ?_⟩
    rw [List.getElem_take]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)

theorem mem_childrenOf_iff {G : Graph} {ord : List ℕ} (hnd : ord.Nodup)
    {u v : ℕ} :
    v ∈ childrenOf G ord u ↔
      v ∈ ord ∧ ord.idxOf u < ord.idxOf v ∧ G.toSimpleGraph.Adj u v := by
  dsimp only [childrenOf]
  rw [List.mem_filter, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hdrop, hadj⟩
    have hv : v ∈ ord := List.mem_of_mem_drop hdrop
    rw [List.mem_iff_getElem] at hdrop
    obtain ⟨j, hj, rfl⟩ := hdrop
    simp only [List.length_drop] at hj
    have hlt : ord.idxOf u + 1 + j < ord.length := by omega
    rw [List.getElem_drop] at hv hadj ⊢
    rw [List.Nodup.idxOf_getElem hnd _ hlt]
    exact ⟨hv, by omega, hadj⟩
  · rintro ⟨hv, hlt, hadj⟩
    refine ⟨?_, hadj⟩
    rw [List.mem_iff_getElem]
    have hvlen : ord.idxOf v < ord.length := List.idxOf_lt_length_of_mem hv
    refine ⟨ord.idxOf v - (ord.idxOf u + 1), by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have hidx : ord.idxOf u + 1 + (ord.idxOf v - (ord.idxOf u + 1)) = ord.idxOf v := by omega
    simp only [hidx]
    exact List.getElem_idxOf hvlen

private lemma childrenOf_subset (G : Graph) (ord : List ℕ) (u : ℕ) :
    ∀ c ∈ childrenOf G ord u, c ∈ ord := fun _ hc =>
  List.mem_of_mem_drop (List.mem_filter.mp hc).1

private lemma existsUnique_parent_of_isTreeBool {G : Graph} (ht : isTreeBool G = true)
    {v : ℕ} (hv : v ∈ bfsOrder G) (hpos : 0 < (bfsOrder G).idxOf v) :
    ∃! p, p ∈ bfsOrder G ∧ (bfsOrder G).idxOf p < (bfsOrder G).idxOf v ∧
      G.toSimpleGraph.Adj p v := by
  have hlen := parentList_length_eq_one_of_isTreeBool ht hv hpos
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨p, (mem_parentList_iff (bfsOrder_nodup G)).mp (by rw [hp]; simp), ?_⟩
  intro q hq
  have hqmem : q ∈ parentList G (bfsOrder G) ((bfsOrder G).idxOf v) v :=
    (mem_parentList_iff (bfsOrder_nodup G)).mpr hq
  rw [hp, List.mem_singleton] at hqmem
  exact hqmem

/-- Recursive construction of the `RootedTree` induced by `bfsOrder G` with depth `fuel`. -/
def buildRootedTreeAux (G : Graph) (ord : List ℕ) (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ℕ → {v // v ∈ G.vertices} → RootedTree {v // v ∈ G.vertices}
  | 0, u => .node u []
  | fuel + 1, u =>
      .node u ((childrenOf G ord u.1).pmap
        (fun c hc => buildRootedTreeAux G ord hsub fuel ⟨c, hc⟩)
        (fun c hc => hsub c (childrenOf_subset G ord u.1 c hc)))

/-- Explicit `RootedTree` rooting of `G.induced` when `isTreeBool G = true`. -/
def buildRootedTree (G : Graph) (ht : isTreeBool G = true) :
    RootedTree {v // v ∈ G.vertices} :=
  let ord := bfsOrder G
  let hsub : ∀ v ∈ ord, v ∈ G.vertices := fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv
  let r : {v // v ∈ G.vertices} :=
    ⟨ord.head (bfsOrder_ne_nil_of_isTreeBool ht), hsub _ (List.head_mem _)⟩
  buildRootedTreeAux G ord hsub ord.length r

theorem childrenOf_subset_ord (G : Graph) (ord : List ℕ) (u : ℕ) :
    ∀ c ∈ childrenOf G ord u, c ∈ ord := childrenOf_subset G ord u

theorem buildRootedTreeAux_succ (G : Graph) (ord : List ℕ) (hsub : ∀ v ∈ ord, v ∈ G.vertices)
    (fuel : ℕ) (u : {v // v ∈ G.vertices}) :
    buildRootedTreeAux G ord hsub (fuel + 1) u =
      .node u ((childrenOf G ord u.1).pmap
        (fun c hc => buildRootedTreeAux G ord hsub fuel ⟨c, hc⟩)
        (fun c hc => hsub c (childrenOf_subset_ord G ord u.1 c hc))) := by rfl

theorem buildRootedTree_eq (G : Graph) (ht : isTreeBool G = true) :
    buildRootedTree G ht =
      buildRootedTreeAux G (bfsOrder G) (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv)
        (bfsOrder G).length
        ⟨(bfsOrder G).head (bfsOrder_ne_nil_of_isTreeBool ht),
          (mem_bfsOrder_of_isTreeBool ht _).mp (List.head_mem _)⟩ := by rfl

theorem buildRootedTreeAux_root (G : Graph) (ord : List ℕ) (hsub : ∀ v ∈ ord, v ∈ G.vertices)
    (fuel : ℕ) (u : {v // v ∈ G.vertices}) :
    (buildRootedTreeAux G ord hsub fuel u).root = u := by
  cases fuel <;> simp [buildRootedTreeAux, RootedTree.root_node]

private lemma idxOf_le_of_mem_buildRootedTreeAux_verts {G : Graph} {ord : List ℕ}
    (hnd : ord.Nodup) (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u : {v // v ∈ G.vertices}), u.1 ∈ ord →
      ∀ w ∈ (buildRootedTreeAux G ord hsub fuel u).verts,
        ord.idxOf u.1 ≤ ord.idxOf w.1 ∧ (w ≠ u → ord.idxOf u.1 < ord.idxOf w.1)
  | 0, u, _, w, hw => by
      simp only [buildRootedTreeAux, RootedTree.verts_node, List.flatMap_nil, List.mem_singleton]
        at hw
      subst hw
      exact ⟨le_rfl, fun h => absurd rfl h⟩
  | fuel + 1, u, hu, w, hw => by
      rw [buildRootedTreeAux, RootedTree.verts_node, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨le_rfl, fun h => absurd rfl h⟩
      · rw [List.mem_flatMap] at hw
        obtain ⟨t, ht, hwt⟩ := hw
        rw [List.mem_pmap] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        have ⟨hcMem, hlt, _⟩ := (mem_childrenOf_iff hnd).mp hc
        have ⟨hle, _⟩ := idxOf_le_of_mem_buildRootedTreeAux_verts hnd hsub fuel ⟨c, _⟩ hcMem w hwt
        exact ⟨le_of_lt (lt_of_lt_of_le hlt hle), fun _ => lt_of_lt_of_le hlt hle⟩

private lemma exists_child_parent_in_buildRootedTreeAux {G : Graph} {ord : List ℕ}
    (hnd : ord.Nodup) (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u : {v // v ∈ G.vertices}), u.1 ∈ ord →
      ∀ w ∈ (buildRootedTreeAux G ord hsub fuel u).verts, w ≠ u →
        ∃ p ∈ (buildRootedTreeAux G ord hsub fuel u).verts,
          w.1 ∈ childrenOf G ord p.1 ∧ p.1 ∈ ord ∧ ord.idxOf p.1 < ord.idxOf w.1 ∧
          G.toSimpleGraph.Adj p.1 w.1
  | 0, u, _, w, hw, hne => by
      simp only [buildRootedTreeAux, RootedTree.verts_node, List.flatMap_nil, List.mem_singleton]
        at hw
      exact absurd hw hne
  | fuel + 1, u, hu, w, hw, hne => by
      rw [buildRootedTreeAux, RootedTree.verts_node, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact absurd rfl hne
      · rw [List.mem_flatMap] at hw
        obtain ⟨t, ht, hwt⟩ := hw
        rw [List.mem_pmap] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        have ⟨hcMem, hlt, hadj⟩ := (mem_childrenOf_iff hnd).mp hc
        by_cases hwc : w = ⟨c, hsub c (childrenOf_subset G ord u.1 c hc)⟩
        · subst hwc
          refine ⟨u, ?_, hc, hu, hlt, hadj⟩
          rw [buildRootedTreeAux, RootedTree.verts_node]
          exact List.mem_cons_self
        · obtain ⟨p, hpVerts, hpc, hpOrd, hplt, hpadj⟩ :=
            exists_child_parent_in_buildRootedTreeAux hnd hsub fuel ⟨c, _⟩ hcMem w hwt hwc
          refine ⟨p, ?_, hpc, hpOrd, hplt, hpadj⟩
          rw [buildRootedTreeAux, RootedTree.verts_node]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ?_, hpVerts⟩)
          exact List.mem_pmap.mpr ⟨c, hc, rfl⟩

private lemma disjoint_buildRootedTreeAux_verts {G : Graph} (ht : isTreeBool G = true)
    (hsub : ∀ v ∈ bfsOrder G, v ∈ G.vertices) (fuel : ℕ)
    {u₁ u₂ : {v // v ∈ G.vertices}} (hu₁ : u₁.1 ∈ bfsOrder G) (hu₂ : u₂.1 ∈ bfsOrder G)
    (hne : u₁ ≠ u₂)
    (hparent : ∀ p : ℕ, p ∈ bfsOrder G → (bfsOrder G).idxOf p < (bfsOrder G).idxOf u₁.1 →
      G.toSimpleGraph.Adj p u₁.1 → (bfsOrder G).idxOf p < (bfsOrder G).idxOf u₂.1)
    (hparent2 : ∀ p : ℕ, p ∈ bfsOrder G → (bfsOrder G).idxOf p < (bfsOrder G).idxOf u₂.1 →
      G.toSimpleGraph.Adj p u₂.1 → (bfsOrder G).idxOf p < (bfsOrder G).idxOf u₁.1) :
    List.Disjoint (buildRootedTreeAux G (bfsOrder G) hsub fuel u₁).verts
      (buildRootedTreeAux G (bfsOrder G) hsub fuel u₂).verts := by
  intro w hw₁ hw₂
  have key : ∀ k (x : {v // v ∈ G.vertices}), (bfsOrder G).idxOf x.1 ≤ k →
      x ∈ (buildRootedTreeAux G (bfsOrder G) hsub fuel u₁).verts →
      x ∈ (buildRootedTreeAux G (bfsOrder G) hsub fuel u₂).verts → False := by
    intro k
    induction k with
    | zero =>
      intro x hx0 hx₁ hx₂
      have h1 := (idxOf_le_of_mem_buildRootedTreeAux_verts (bfsOrder_nodup G) hsub fuel u₁ hu₁
        x hx₁).2
      have h2 := (idxOf_le_of_mem_buildRootedTreeAux_verts (bfsOrder_nodup G) hsub fuel u₂ hu₂
        x hx₂).2
      by_cases hxu₁ : x = u₁
      · subst hxu₁
        have := h2 hne
        omega
      · have := h1 hxu₁
        omega
    | succ k ih =>
      intro x hxk hx₁ hx₂
      by_cases hxu₁ : x = u₁
      · rcases hxu₁ with rfl
        obtain ⟨p, hpVerts, _, hpOrd, hplt, hpadj⟩ :=
          exists_child_parent_in_buildRootedTreeAux (bfsOrder_nodup G) hsub fuel u₂ hu₂ x hx₂ hne
        have hpge := (idxOf_le_of_mem_buildRootedTreeAux_verts (bfsOrder_nodup G) hsub fuel u₂ hu₂
          p hpVerts).1
        have hlt := hparent p hpOrd hplt hpadj
        omega
      · by_cases hxu₂ : x = u₂
        · rcases hxu₂ with rfl
          obtain ⟨p, hpVerts, _, hpOrd, hplt, hpadj⟩ :=
            exists_child_parent_in_buildRootedTreeAux (bfsOrder_nodup G) hsub fuel u₁ hu₁ x hx₁
              hne.symm
          have hpge := (idxOf_le_of_mem_buildRootedTreeAux_verts (bfsOrder_nodup G) hsub fuel u₁ hu₁
            p hpVerts).1
          have hlt := hparent2 p hpOrd hplt hpadj
          omega
        · obtain ⟨p₁, hp₁Verts, _, hp₁Ord, hp₁lt, hp₁adj⟩ :=
            exists_child_parent_in_buildRootedTreeAux (bfsOrder_nodup G) hsub fuel u₁ hu₁ x hx₁ hxu₁
          obtain ⟨p₂, hp₂Verts, _, hp₂Ord, hp₂lt, hp₂adj⟩ :=
            exists_child_parent_in_buildRootedTreeAux (bfsOrder_nodup G) hsub fuel u₂ hu₂ x hx₂ hxu₂
          have hxOrd : x.1 ∈ bfsOrder G := (mem_bfsOrder_of_isTreeBool ht x.1).mpr x.2
          obtain ⟨p, _, hpuniq⟩ := existsUnique_parent_of_isTreeBool ht hxOrd (by omega)
          have hp12 : p₁ = p₂ := Subtype.ext
            ((hpuniq p₁.1 ⟨hp₁Ord, hp₁lt, hp₁adj⟩).trans
              (hpuniq p₂.1 ⟨hp₂Ord, hp₂lt, hp₂adj⟩).symm)
          subst hp12
          exact ih p₁ (by omega) hp₁Verts hp₂Verts
  exact key ((bfsOrder G).idxOf w.1) w le_rfl hw₁ hw₂

theorem nodup_buildRootedTreeAux_verts {G : Graph} (ht : isTreeBool G = true)
    (hsub : ∀ v ∈ bfsOrder G, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u : {v // v ∈ G.vertices}), u.1 ∈ bfsOrder G →
      (buildRootedTreeAux G (bfsOrder G) hsub fuel u).verts.Nodup
  | 0, u, _ => by
      simp [buildRootedTreeAux, RootedTree.verts_node]
  | fuel + 1, u, hu => by
      rw [buildRootedTreeAux, RootedTree.verts_node, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨t, ht', hut⟩ := hmem
        rw [List.mem_pmap] at ht'
        obtain ⟨c, hc, rfl⟩ := ht'
        have ⟨hcMem, hlt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup G)).mp hc
        have hle := (idxOf_le_of_mem_buildRootedTreeAux_verts (bfsOrder_nodup G) hsub fuel
          ⟨c, _⟩ hcMem u hut).1
        dsimp only at hle
        omega
      · rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro t ht'
          rw [List.mem_pmap] at ht'
          obtain ⟨c, hc, rfl⟩ := ht'
          exact nodup_buildRootedTreeAux_verts ht hsub fuel ⟨c, _⟩
            (childrenOf_subset G (bfsOrder G) u.1 c hc)
        · have hndChild : (childrenOf G (bfsOrder G) u.1).Nodup :=
            (bfsOrder_nodup G).drop.filter _
          rw [List.pairwise_pmap]
          refine hndChild.imp_of_mem ?_
          intro c₁ c₂ hc₁ hc₂ hne _ _
          have ⟨hc₁Ord, hc₁lt, hc₁adj⟩ := (mem_childrenOf_iff (bfsOrder_nodup G)).mp hc₁
          have ⟨hc₂Ord, hc₂lt, hc₂adj⟩ := (mem_childrenOf_iff (bfsOrder_nodup G)).mp hc₂
          refine disjoint_buildRootedTreeAux_verts ht hsub fuel hc₁Ord hc₂Ord
            (fun heq => hne (congrArg Subtype.val heq)) ?_ ?_
          · intro p hpOrd hplt hpadj
            obtain ⟨_, _, huniq⟩ := existsUnique_parent_of_isTreeBool ht hc₁Ord (by omega)
            have hpu : p = u.1 := (huniq p ⟨hpOrd, hplt, hpadj⟩).trans
              (huniq u.1 ⟨hu, hc₁lt, hc₁adj⟩).symm
            subst hpu; exact hc₂lt
          · intro p hpOrd hplt hpadj
            obtain ⟨_, _, huniq⟩ := existsUnique_parent_of_isTreeBool ht hc₂Ord (by omega)
            have hpu : p = u.1 := (huniq p ⟨hpOrd, hplt, hpadj⟩).trans
              (huniq u.1 ⟨hu, hc₂lt, hc₂adj⟩).symm
            subst hpu; exact hc₁lt

private lemma buildRootedTreeAux_fuel_indep {G : Graph} {ord : List ℕ} (hnd : ord.Nodup)
    (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (f₁ f₂ : ℕ) (u : {v // v ∈ G.vertices}), u.1 ∈ ord →
      ord.length - ord.idxOf u.1 ≤ f₁ → ord.length - ord.idxOf u.1 ≤ f₂ →
      buildRootedTreeAux G ord hsub f₁ u = buildRootedTreeAux G ord hsub f₂ u
  | 0, _, u, hu, hf₁, _ => by
      have := List.idxOf_lt_length_of_mem hu
      omega
  | _, 0, u, hu, _, hf₂ => by
      have := List.idxOf_lt_length_of_mem hu
      omega
  | f₁ + 1, f₂ + 1, u, hu, hf₁, hf₂ => by
      simp only [buildRootedTreeAux]
      congr 1
      refine List.pmap_congr_left _ fun c hc _ _ => ?_
      have ⟨hcOrd, hlt, _⟩ := (mem_childrenOf_iff hnd).mp hc
      exact buildRootedTreeAux_fuel_indep hnd hsub f₁ f₂ ⟨c, _⟩ hcOrd (by dsimp only; omega)
        (by dsimp only; omega)

private lemma mem_buildRootedTreeAux_of_child {G : Graph} {ord : List ℕ} (hnd : ord.Nodup)
    (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u p c : {v // v ∈ G.vertices}), u.1 ∈ ord →
      ord.length - ord.idxOf u.1 ≤ fuel →
      p ∈ (buildRootedTreeAux G ord hsub fuel u).verts →
      c.1 ∈ childrenOf G ord p.1 →
      c ∈ (buildRootedTreeAux G ord hsub fuel u).verts ∧
        (buildRootedTreeAux G ord hsub fuel u).AdjRel p c
  | 0, u, _, _, hu, hfuel, _, _ => by
      have := List.idxOf_lt_length_of_mem hu
      omega
  | fuel + 1, u, p, c, hu, hfuel, hp, hc => by
      rw [buildRootedTreeAux, RootedTree.verts_node, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have hmemChild : buildRootedTreeAux G ord hsub fuel c ∈
            (childrenOf G ord p.1).pmap
              (fun x hx => buildRootedTreeAux G ord hsub fuel ⟨x, hx⟩)
              (fun x hx => hsub x (childrenOf_subset G ord p.1 x hx)) :=
          List.mem_pmap.mpr ⟨c.1, hc, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [buildRootedTreeAux, RootedTree.verts_node]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hmemChild, ?_⟩)
          simpa only [buildRootedTreeAux_root] using
            RootedTree.root_mem_verts (buildRootedTreeAux G ord hsub fuel c)
        · rw [buildRootedTreeAux, RootedTree.adjRel_node_iff]
          exact Or.inl ⟨_, hmemChild, Or.inl ⟨rfl, (buildRootedTreeAux_root ..).symm⟩⟩
      · rw [List.mem_flatMap] at hp
        obtain ⟨t, ht, hpt⟩ := hp
        rw [List.mem_pmap] at ht
        obtain ⟨ch, hch, rfl⟩ := ht
        have ⟨hchOrd, hlt, _⟩ := (mem_childrenOf_iff hnd).mp hch
        have ⟨hcMem, hcAdj⟩ := mem_buildRootedTreeAux_of_child hnd hsub fuel ⟨ch, _⟩ p c hchOrd
          (by dsimp only; omega) hpt hc
        have htMem : buildRootedTreeAux G ord hsub fuel ⟨ch, _⟩ ∈
            (childrenOf G ord u.1).pmap
              (fun x hx => buildRootedTreeAux G ord hsub fuel ⟨x, hx⟩)
              (fun x hx => hsub x (childrenOf_subset G ord u.1 x hx)) :=
          List.mem_pmap.mpr ⟨ch, hch, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [buildRootedTreeAux, RootedTree.verts_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, htMem, hcMem⟩)
        · rw [buildRootedTreeAux, RootedTree.adjRel_node_iff]
          exact Or.inr ⟨_, htMem, hcAdj⟩

private lemma adj_of_buildRootedTreeAux_adjRel {G : Graph} {ord : List ℕ} (hnd : ord.Nodup)
    (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u x y : {v // v ∈ G.vertices}), u.1 ∈ ord →
      (buildRootedTreeAux G ord hsub fuel u).AdjRel x y → G.induced.Adj x y
  | 0, u, x, y, _, h => by
      simp [buildRootedTreeAux, RootedTree.adjRel_node_iff] at h
  | fuel + 1, u, x, y, hu, h => by
      rw [buildRootedTreeAux, RootedTree.adjRel_node_iff] at h
      rcases h with ⟨t, ht, hxy⟩ | ⟨t, ht, hxy⟩
      · rw [List.mem_pmap] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        rw [buildRootedTreeAux_root] at hxy
        have ⟨_, _, hadj⟩ := (mem_childrenOf_iff hnd).mp hc
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Graph.induced_adj.mpr hadj
        · exact (Graph.induced_adj.mpr hadj).symm
      · rw [List.mem_pmap] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        exact adj_of_buildRootedTreeAux_adjRel hnd hsub fuel ⟨c, _⟩ x y
          (childrenOf_subset G ord u.1 c hc) hxy

private lemma rootedTree_adjRel_symm {V : Type*} (t : RootedTree V) {x y : V}
    (h : t.AdjRel x y) : t.AdjRel y x := by
  induction t using RootedTree.recOn' with
  | h r cs ih =>
    rw [RootedTree.adjRel_node_iff] at h ⊢
    rcases h with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, hxy⟩
    · exact Or.inl ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨c, hc, ih c hc hxy⟩

/-- When `isTreeBool G = true`, `buildRootedTree G ht` is an `IsRootingOf G.induced`. -/
theorem buildRootedTree_isRootingOf (G : Graph) (ht : isTreeBool G = true) :
    (buildRootedTree G ht).IsRootingOf G.induced := by
  set ord := bfsOrder G with hordDef
  have hsub : ∀ v ∈ ord, v ∈ G.vertices := fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv
  have hnd : ord.Nodup := bfsOrder_nodup G
  have hne : ord ≠ [] := bfsOrder_ne_nil_of_isTreeBool ht
  let r : {v // v ∈ G.vertices} := ⟨ord.head hne, hsub _ (List.head_mem hne)⟩
  have hrOrd : r.1 ∈ ord := List.head_mem hne
  have hrIdx : ord.idxOf r.1 = 0 := by
    cases h : ord with
    | nil => exact absurd h hne
    | cons a rest => simp [r, h]
  have hmemAll : ∀ v : {x // x ∈ G.vertices}, v ∈ (buildRootedTree G ht).verts := by
    have key : ∀ k (v : {x // x ∈ G.vertices}), ord.idxOf v.1 ≤ k →
        v ∈ (buildRootedTree G ht).verts := by
      intro k
      induction k with
      | zero =>
        intro v hv0
        have hvOrd : v.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht v.1).mpr v.2
        have hidx0 : ord.idxOf v.1 = 0 := Nat.eq_zero_of_le_zero hv0
        have hvr : v = r := by
          apply Subtype.ext
          have hpos : 0 < ord.length := by
            have := List.idxOf_lt_length_of_mem hvOrd; omega
          have hget : ord[0]'hpos = v.1 := by
            have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvOrd)
            simpa [hidx0] using this
          simpa [r, List.head_eq_getElem_zero] using hget.symm
        subst hvr
        simpa only [buildRootedTree, buildRootedTreeAux_root] using
          RootedTree.root_mem_verts (buildRootedTree G ht)
      | succ k ih =>
        intro v hvk
        by_cases hv0 : ord.idxOf v.1 = 0
        · exact ih v (by omega)
        · have hvOrd : v.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht v.1).mpr v.2
          have hvPos : 0 < (bfsOrder G).idxOf v.1 := by rw [← hordDef]; omega
          obtain ⟨p, ⟨hpOrd, hplt, hpadj⟩, _⟩ := existsUnique_parent_of_isTreeBool ht hvOrd hvPos
          rw [← hordDef] at hpOrd hplt
          have hpVerts : ⟨p, hsub p hpOrd⟩ ∈ (buildRootedTree G ht).verts := ih ⟨p, hsub p hpOrd⟩
            (by dsimp only; omega)
          have hvChild : v.1 ∈ childrenOf G ord p :=
            (mem_childrenOf_iff hnd).mpr ⟨hvOrd, hplt, hpadj⟩
          exact (mem_buildRootedTreeAux_of_child hnd hsub ord.length r ⟨p, hsub p hpOrd⟩ v
            hrOrd (by omega) hpVerts hvChild).1
    exact fun v => key (ord.idxOf v.1) v le_rfl
  refine ⟨nodup_buildRootedTreeAux_verts ht hsub ord.length r hrOrd, hmemAll, fun x y => ?_⟩
  constructor
  · exact adj_of_buildRootedTreeAux_adjRel hnd hsub ord.length r x y hrOrd
  · intro hadj
    have hadjG : G.toSimpleGraph.Adj x.1 y.1 := Graph.induced_adj.mp hadj
    have hxOrd : x.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht x.1).mpr x.2
    have hyOrd : y.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht y.1).mpr y.2
    have hxyNe : ord.idxOf x.1 ≠ ord.idxOf y.1 := fun heq => by
      have hxy : x.1 = y.1 := by
        have hx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hxOrd)
        have hy := List.getElem_idxOf (List.idxOf_lt_length_of_mem hyOrd)
        rw [← hx, ← hy]
        congr 1
      exact hadjG.ne hxy
    rcases lt_or_gt_of_ne hxyNe with hlt | hgt
    · have hyChild : y.1 ∈ childrenOf G ord x.1 :=
        (mem_childrenOf_iff hnd).mpr ⟨hyOrd, hlt, hadjG⟩
      exact (mem_buildRootedTreeAux_of_child hnd hsub ord.length r x y hrOrd (by omega)
        (hmemAll x) hyChild).2
    · have hxChild : x.1 ∈ childrenOf G ord y.1 :=
        (mem_childrenOf_iff hnd).mpr ⟨hxOrd, hgt, hadjG.symm⟩
      exact rootedTree_adjRel_symm _
        (mem_buildRootedTreeAux_of_child hnd hsub ord.length r y x hrOrd (by omega)
          (hmemAll y) hxChild).2

/-! #### Converse: every tree satisfies `isTreeBool G = true` -/

private lemma mem_bfsStep_of_mem {G : Graph} {V vis : List ℕ} {x : ℕ} (hx : x ∈ vis) :
    x ∈ bfsStep G V vis := List.mem_append_left _ hx

private lemma mem_bfsStep_of_adj {G : Graph} {V vis : List ℕ} {u v : ℕ}
    (hv : v ∈ V) (hu : u ∈ vis) (hadj : G.toSimpleGraph.Adj u v) :
    v ∈ bfsStep G V vis := by
  by_cases h : v ∈ vis
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hv, ?_⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.any_eq_true, Graph.adjBool_eq_true_iff]
    exact ⟨h, u, hu, hadj⟩

private lemma mem_bfsIter_of_walk {G : Graph} {r v : {x // x ∈ G.vertices}}
    (w : G.induced.Walk r v) :
    v.1 ∈ (bfsStep G G.distinctVertices)^[w.length] [r.1] := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    -- Prove by induction on `w.reverse` via `Walk.concat` instead; use length monotonicity
    have hmono : ∀ (k : ℕ) (xs ys : List ℕ), (∀ z ∈ xs, z ∈ ys) →
        ∀ z ∈ (bfsStep G G.distinctVertices)^[k] xs,
          z ∈ (bfsStep G G.distinctVertices)^[k] ys := by
      intro k
      induction k with
      | zero => intro xs ys h z hz; exact h z hz
      | succ k ihk =>
        intro xs ys h z hz
        rw [Function.iterate_succ_apply'] at hz ⊢
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (ihk xs ys h z hz)
        · simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true,
            Graph.adjBool_eq_true_iff] at hz
          obtain ⟨hzV, _, u, hu, hadj⟩ := hz
          exact mem_bfsStep_of_adj hzV (ihk xs ys h u hu) hadj
    have hstep1 : b.1 ∈ bfsStep G G.distinctVertices [a.1] :=
      mem_bfsStep_of_adj (Graph.mem_distinctVertices.mpr b.2) (List.mem_singleton_self _)
        (Graph.induced_adj.mp hab)
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply]
    exact hmono p.length [b.1] (bfsStep G G.distinctVertices [a.1])
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hstep1) c.1 ih

private lemma mem_bfsIter_mono {G : Graph} {V vis : List ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {x : ℕ} (hx : x ∈ (bfsStep G V)^[k₁] vis) :
    x ∈ (bfsStep G V)^[k₂] vis := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact mem_bfsStep_of_mem ih

private lemma bfsIter_prefix_connected {G : Graph} (r : {x // x ∈ G.vertices}) (k : ℕ) :
    ∀ (idx : ℕ) (hidx : idx < ((bfsStep G G.distinctVertices)^[k] [r.1]).length),
      (0 < idx → ∃ u ∈ ((bfsStep G G.distinctVertices)^[k] [r.1]).take idx,
        G.toSimpleGraph.Adj u ((bfsStep G G.distinctVertices)^[k] [r.1])[idx]) ∧
      ∃ (hv : ((bfsStep G G.distinctVertices)^[k] [r.1])[idx] ∈ G.vertices)
        (p : G.induced.Walk r ⟨((bfsStep G G.distinctVertices)^[k] [r.1])[idx], hv⟩),
        ∀ z ∈ p.support, z.1 ∈ ((bfsStep G G.distinctVertices)^[k] [r.1]).take (idx + 1) := by
  induction k with
  | zero =>
    intro idx hidx
    have hidx0 : idx = 0 := by simp at hidx; omega
    subst hidx0
    refine ⟨fun h => by omega, r.2, .nil, fun z hz => ?_⟩
    change z ∈ [r] at hz
    rw [List.mem_singleton] at hz
    subst hz
    simp
  | succ k ih =>
    set prev := (bfsStep G G.distinctVertices)^[k] [r.1]
    set added := G.distinctVertices.filter fun v =>
      !(prev.contains v) && prev.any fun u => G.adjBool u v
    have hcur : (bfsStep G G.distinctVertices)^[k + 1] [r.1] = prev ++ added := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hcur]
    intro idx hidx
    by_cases hlt : idx < prev.length
    · have hget : (prev ++ added)[idx] = prev[idx] := List.getElem_append_left hlt
      have htake : (prev ++ added).take idx = prev.take idx :=
        List.take_append_of_le_length (le_of_lt hlt)
      have htake1 : (prev ++ added).take (idx + 1) = prev.take (idx + 1) :=
        List.take_append_of_le_length (Nat.succ_le_of_lt hlt)
      obtain ⟨hpar, hv, p, hp⟩ := ih idx hlt
      have hv' : (prev ++ added)[idx] ∈ G.vertices := hget ▸ hv
      refine ⟨fun hpos => ?_, hv', p.copy rfl (Subtype.ext hget.symm), ?_⟩
      · rw [htake, hget]; exact hpar hpos
      · intro z hz
        rw [htake1]
        rw [SimpleGraph.Walk.support_copy] at hz
        exact hp z hz
    · have hge : prev.length ≤ idx := Nat.le_of_not_lt hlt
      have hget : (prev ++ added)[idx] = added[idx - prev.length]'(by
          rw [List.length_append] at hidx; omega) :=
        List.getElem_append_right hge
      have hmemAdd : (prev ++ added)[idx] ∈ added := by
        rw [hget]; exact List.getElem_mem _
      simp only [added, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
        Graph.adjBool_eq_true_iff] at hmemAdd
      obtain ⟨hvDist, _, u, huPrev, hadj⟩ := hmemAdd
      have hvVert : (prev ++ added)[idx] ∈ G.vertices := Graph.mem_distinctVertices.mp hvDist
      have hprevSub : ∀ x ∈ prev, x ∈ (prev ++ added).take idx := by
        intro x hx
        rw [List.take_append, List.take_of_length_le hge]
        exact List.mem_append_left _ hx
      have hprevSub1 : ∀ x ∈ prev, x ∈ (prev ++ added).take (idx + 1) := by
        intro x hx
        exact List.mem_of_mem_take (by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ idx)]
          exact hprevSub x hx)
      refine ⟨fun _ => ⟨u, hprevSub u huPrev, hadj⟩, hvVert, ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huPrev
      obtain ⟨_, huVert, p, hp⟩ := ih j hj
      refine ⟨p.concat (Graph.induced_adj.mpr hadj), fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hprevSub1 z.1 (List.mem_of_mem_take (hp z hz))
      · rw [List.mem_iff_getElem]
        refine ⟨idx, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩

/-- **Tree recognition soundness and completeness**: `isTreeBool G = true` if and only if
`G.induced.IsTree`. -/
theorem isTreeBool_eq_true_iff (G : Graph) : isTreeBool G = true ↔ G.induced.IsTree := by
  constructor
  · intro ht
    exact RootedTree.IsRootingOf.isTree (buildRootedTree_isRootingOf G ht)
  · intro hTree
    obtain ⟨hNonempty, hUniqPath⟩ := SimpleGraph.isTree_iff_existsUnique_path.mp hTree
    have hVne : G.distinctVertices ≠ [] := by
      intro hnil
      obtain ⟨⟨v, hv⟩⟩ := hNonempty
      have := Graph.mem_distinctVertices.mpr hv
      rw [hnil] at this
      exact List.not_mem_nil this
    cases hVcons : G.distinctVertices with
    | nil => exact absurd hVcons hVne
    | cons r0 rest =>
      have hr0Vert : r0 ∈ G.vertices := Graph.mem_distinctVertices.mp (by rw [hVcons]; simp)
      let r : {v // v ∈ G.vertices} := ⟨r0, hr0Vert⟩
      have hinit : bfsInit G = [r.1] := by simp [bfsInit, hVcons, r]
      have hordEq : bfsOrder G =
          (bfsStep G G.distinctVertices)^[G.distinctVertices.length] [r.1] := by
        rw [bfsOrder, hinit]
      have hAllMem : ∀ v ∈ G.distinctVertices, v ∈ bfsOrder G := by
        intro v hv
        have hvVert : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
        obtain ⟨p, hp, _⟩ := hUniqPath r ⟨v, hvVert⟩
        have hpLen : p.length ≤ G.distinctVertices.length := by
          have hcard : p.support.length ≤ Fintype.card {x // x ∈ G.vertices} :=
            hp.support_nodup.length_le_card
          rw [SimpleGraph.Walk.length_support, Graph.card_vertexSubtype,
            ← Graph.length_distinctVertices] at hcard
          omega
        rw [hordEq]
        exact mem_bfsIter_mono hpLen (mem_bfsIter_of_walk p)
      have hlenEq : (bfsOrder G).length = G.distinctVertices.length := by
        apply le_antisymm (bfsOrder_length_le G)
        exact nodup_length_le_of_subset G.nodup_distinctVertices hAllMem
      dsimp only [isTreeBool]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true]
      have hNotEmpty : G.distinctVertices.isEmpty = false := by simp [hVcons]
      refine ⟨⟨hNotEmpty, hlenEq⟩, ?_⟩
      rintro ⟨v, idx⟩ hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hpair⟩ := hmem
      simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hj hpair
      rcases hpair with ⟨rfl, rfl⟩
      by_cases hidx0 : j = 0
      · exact Or.inl hidx0
      · right
        have hcon : ∀ (idx : ℕ) (hidx : idx < (bfsOrder G).length),
            (0 < idx → ∃ u ∈ (bfsOrder G).take idx, G.toSimpleGraph.Adj u (bfsOrder G)[idx]) ∧
            ∃ (hv : (bfsOrder G)[idx] ∈ G.vertices)
              (p : G.induced.Walk r ⟨(bfsOrder G)[idx], hv⟩),
              ∀ z ∈ p.support, z.1 ∈ (bfsOrder G).take (idx + 1) := by
          have h0 := bfsIter_prefix_connected r G.distinctVertices.length
          rwa [← hordEq] at h0
        obtain ⟨hparEx, hvVert, _, _⟩ := hcon j hj
        obtain ⟨u0, hu0Take, hu0Adj⟩ := hparEx (by omega)
        have hu0Mem : u0 ∈ parentList G (bfsOrder G) j (bfsOrder G)[j] := by
          dsimp only [parentList]
          rw [List.mem_filter, Graph.adjBool_eq_true_iff]
          exact ⟨hu0Take, hu0Adj⟩
        have hndPar : (parentList G (bfsOrder G) j (bfsOrder G)[j]).Nodup :=
          (bfsOrder_nodup G).take.filter _
        have huniq : ∀ u ∈ parentList G (bfsOrder G) j (bfsOrder G)[j], u = u0 := by
          intro u hu
          by_contra hne
          dsimp only [parentList] at hu hu0Mem
          rw [List.mem_filter, Graph.adjBool_eq_true_iff] at hu hu0Mem
          have hgetIdx (x : ℕ) (hx : x ∈ (bfsOrder G).take j) :
              ∃ i < j, ∃ hi : i < (bfsOrder G).length, (bfsOrder G)[i] = x := by
            rw [List.mem_iff_getElem] at hx
            obtain ⟨i, hi, hxi⟩ := hx
            rw [List.length_take] at hi
            refine ⟨i, lt_of_lt_of_le hi (Nat.min_le_left _ _),
              lt_of_lt_of_le hi (Nat.min_le_right _ _), ?_⟩
            rw [List.getElem_take] at hxi
            exact hxi
          obtain ⟨i1, hi1lt, hi1, hu1Eq⟩ := hgetIdx u hu.1
          obtain ⟨i2, hi2lt, hi2, hu2Eq⟩ := hgetIdx u0 hu0Mem.1
          obtain ⟨_, hu1Vert, w1, hw1⟩ := hcon i1 hi1
          obtain ⟨_, hu2Vert, w2, hw2⟩ := hcon i2 hi2
          have hvNotIn (i : ℕ) (hilt : i < j) :
              (bfsOrder G)[j] ∉ (bfsOrder G).take (i + 1) := by
            intro hmemTake
            rw [List.mem_iff_getElem] at hmemTake
            obtain ⟨m, hm, hmeq⟩ := hmemTake
            rw [List.length_take] at hm
            rw [List.getElem_take] at hmeq
            have hmlt : m < (bfsOrder G).length := lt_of_lt_of_le hm (Nat.min_le_right _ _)
            have := (List.Nodup.getElem_inj_iff (bfsOrder_nodup G)).mp hmeq
            omega
          let p1 := w1.toPath
          let p2 := w2.toPath
          have hvNotP1 : ⟨(bfsOrder G)[j], hvVert⟩ ∉ p1.1.support := fun hmemP1 =>
            hvNotIn i1 hi1lt (hw1 _ (SimpleGraph.Walk.support_toPath_subset_support w1 hmemP1))
          have hvNotP2 : ⟨(bfsOrder G)[j], hvVert⟩ ∉ p2.1.support := fun hmemP2 =>
            hvNotIn i2 hi2lt (hw2 _ (SimpleGraph.Walk.support_toPath_subset_support w2 hmemP2))
          have hadj1 : G.induced.Adj ⟨(bfsOrder G)[i1], hu1Vert⟩ ⟨(bfsOrder G)[j], hvVert⟩ :=
            Graph.induced_adj.mpr (hu1Eq ▸ hu.2)
          have hadj2 : G.induced.Adj ⟨(bfsOrder G)[i2], hu2Vert⟩ ⟨(bfsOrder G)[j], hvVert⟩ :=
            Graph.induced_adj.mpr (hu2Eq ▸ hu0Mem.2)
          have hq1Path : (p1.1.concat hadj1).IsPath :=
            SimpleGraph.Walk.IsPath.concat p1.2 hvNotP1 hadj1
          have hq2Path : (p2.1.concat hadj2).IsPath :=
            SimpleGraph.Walk.IsPath.concat p2.2 hvNotP2 hadj2
          obtain ⟨q, _, hqUniq⟩ := hUniqPath r ⟨(bfsOrder G)[j], hvVert⟩
          have h12 : p1.1.concat hadj1 = p2.1.concat hadj2 :=
            (hqUniq _ hq1Path).trans (hqUniq _ hq2Path).symm
          have hsupp := congrArg SimpleGraph.Walk.support h12
          simp only [SimpleGraph.Walk.support_concat] at hsupp
          have h12' : p1.1.support = p2.1.support := List.append_inj_left' hsupp rfl
          have hlast := congrArg List.getLast? h12'
          simp only [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
            SimpleGraph.Walk.getLast_support, Option.some.injEq, Subtype.mk.injEq] at hlast
          rw [hu1Eq, hu2Eq] at hlast
          exact hne hlast
        have hEqList : parentList G (bfsOrder G) j (bfsOrder G)[j] = [u0] := by
          cases hL : parentList G (bfsOrder G) j (bfsOrder G)[j] with
          | nil => rw [hL] at hu0Mem; exact absurd hu0Mem List.not_mem_nil
          | cons a rest =>
            have ha : a = u0 := huniq a (by rw [hL]; exact List.mem_cons_self)
            cases rest with
            | nil => rw [ha]
            | cons b rest' =>
              have hb : b = u0 := huniq b (by rw [hL]; simp)
              rw [hL, List.nodup_cons] at hndPar
              exact absurd (by rw [ha, ← hb]; exact List.mem_cons_self) hndPar.1
        rw [hEqList, List.length_singleton]

end BFSTreeRecognizer

end Papers.arxiv_2607_16078
