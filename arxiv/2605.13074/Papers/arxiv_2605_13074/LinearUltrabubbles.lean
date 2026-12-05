module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.Reduction
public import Papers.arxiv_2605_13074.LinearSuperbubbles
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Ultrabubble Enumeration (`main.tex:709-719`)

Formalizes the main algorithmic theorem of `arXiv:2605.13074` (`main.tex:709-719`): given any
finite bidirected graph `G = (V, E)` encoded as `G.encode`, all ultrabubbles of `G` can be
enumerated without duplicates in `O(|V| + |E|)` Word-RAM instructions by a single uniform,
width-blind, rand-free `Program .standard r`.

Composes:
1. Graph doubling (`doubleToCSRProg`, following Observation `obs:doubling`): constructs the CSR
   representation of `G.doubleGraph` in `O(n + m)` time.
2. Weak superbubble enumeration (`weakSuperbubblesCoreProg`, Lemma `lem:linear-superbubbles`):
   computes all weak superbubbles of `toDigraph G.doubleGraph` without duplicates in `O(n + m)`.
3. Filtering and sign-flip translation (`filterTranslateProg`, Theorem `thm:equivalence` and
   `ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble`): keeps pairs `(x, y)` with
   `x / 2 < y / 2` and emits `(x, y ^^^ 1)` in `O(n)` time.

## Main definitions

* `Papers.«arxiv-2605.13074».ultrabubblesWordBound`: linear word-size envelope for ultrabubble
  enumeration on `G : BidirectedInstance`.
* `Papers.«arxiv-2605.13074».encodeUltrabubblePairs`: flat integer list encoding of signed-node
  ultrabubble pairs via `encodeSignedNode`.
* `Papers.«arxiv-2605.13074».ultrabubblesProg`: `Unit → Memory.Prog ℕ` pipeline.

## Main results

* `Papers.«arxiv-2605.13074».isWeakSuperbubbleSimplified_doubleGraph_iff`: isomorphism transfer
  between `toDigraph G.doubleGraph` and `G.toBidirectedGraph.double`.
* `Papers.«arxiv-2605.13074».exists_ultrabubbles_program` (**Main Theorem**, `main.tex:709-719`):
  uniform, width-blind, rand-free `Program .standard r` enumerating all ultrabubbles of `G`
  without duplicates in `O(G.n + G.m)` instructions.
* `Papers.«arxiv-2605.13074».exists_ultrabubbles_program_original`: restatement directly in terms
  of the original Paten–Sena ultrabubble definition (`IsUltrabubbleComplex`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Digraph isomorphism invariance of `IsWeakSuperbubbleSimplified` -/

private theorem isDiwalk_map_of_iso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : V ≃ W) (hadj : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v))
    {s t : V} {p : List V} (hp : IsDiwalk D₁ s t p) :
    IsDiwalk D₂ (e s) (e t) (p.map e) := by
  refine ⟨?_, ?_, ?_⟩
  · cases p with
    | nil => simp [isDiwalk_iff] at hp
    | cons a r => simpa using congrArg (Option.map e) hp.1
  · rw [List.getLast?_map, hp.2.1]; rfl
  · refine Digraph.isChain_iff_forall_mem_zip_tail.mpr fun ab hab => ?_
    obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hab
    rw [List.length_map] at hi
    rw [List.getElem_map] at h1 h2
    rw [← h1, ← h2]
    exact (hadj _ _).mp ((Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2) _
      (mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, rfl, rfl⟩))

private theorem isDipath_map_of_iso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : V ≃ W) (hadj : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v))
    {s t : V} {p : List V} (hp : D₁.IsDipath s t p) :
    D₂.IsDipath (e s) (e t) (p.map e) :=
  isDipath_iff_nodup_isDiwalk.mpr
    ⟨hp.1.map e.injective, isDiwalk_map_of_iso e hadj (isDiwalk_of_isDipath hp)⟩

private theorem weakSuperbubbleComponent_iso {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : V ≃ W) (hadj : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v)) (s t : V) :
    (∀ x, x ∈ (weakSuperbubbleComponent D₁ s t).verts ↔
      e x ∈ (weakSuperbubbleComponent D₂ (e s) (e t)).verts) ∧
    (∀ x y, (weakSuperbubbleComponent D₁ s t).Adj x y ↔
      (weakSuperbubbleComponent D₂ (e s) (e t)).Adj (e x) (e y)) := by
  have hadj_symm : ∀ a b, D₂.Adj a b ↔ D₁.Adj (e.symm a) (e.symm b) := fun a b => by
    simpa using (hadj (e.symm a) (e.symm b)).symm
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · constructor
    · rintro (rfl | rfl | ⟨p, hp, hxp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨p.map e, isDipath_map_of_iso e hadj hp,
          List.mem_map_of_mem hxp⟩)
    · rintro (h1 | h2 | ⟨p, hp, hxp⟩)
      · exact Or.inl (e.injective h1)
      · exact Or.inr (Or.inl (e.injective h2))
      · refine Or.inr (Or.inr ⟨p.map e.symm, ?_, ?_⟩)
        · simpa using isDipath_map_of_iso e.symm hadj_symm hp
        · simpa using List.mem_map_of_mem (f := e.symm) hxp
  · constructor
    · rintro ⟨hxy, p, hp, hmem⟩
      refine ⟨(hadj x y).mp hxy, p.map e, isDipath_map_of_iso e hadj hp, ?_⟩
      obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      exact mem_zip_tail_iff_exists_getElem.mpr
        ⟨i, by simpa using hi, by simp [h1], by simp [h2]⟩
    · rintro ⟨hxy, p, hp, hmem⟩
      refine ⟨(hadj x y).mpr hxy, p.map e.symm,
        by simpa using isDipath_map_of_iso e.symm hadj_symm hp, ?_⟩
      obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      exact mem_zip_tail_iff_exists_getElem.mpr
        ⟨i, by simpa using hi, by simp [h1], by simp [h2]⟩

private theorem isWeakSuperbubbleSimplifiedAB_of_iso {V W : Type*} {D₁ : Digraph V}
    {D₂ : Digraph W} (e : V ≃ W) (hadj : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v))
    {s t : V} (h : IsWeakSuperbubbleSimplifiedAB D₁ s t) :
    IsWeakSuperbubbleSimplifiedAB D₂ (e s) (e t) := by
  obtain ⟨hne, ⟨p, hp⟩, hsep, hacyc⟩ := h
  have hc := weakSuperbubbleComponent_iso e hadj s t
  refine ⟨fun heq => hne (e.injective heq), ⟨p.map e, isDipath_map_of_iso e hadj hp⟩, ?_, ?_⟩
  · intro x y hxy hnot
    have hxy' : D₁.Adj (e.symm x) (e.symm y) := (hadj _ _).mpr (by simpa using hxy)
    have hnot' : ¬(weakSuperbubbleComponent D₁ s t).Adj (e.symm x) (e.symm y) := fun h1 =>
      hnot (by simpa using (hc.2 (e.symm x) (e.symm y)).mp h1)
    have hsep' := hsep (e.symm x) (e.symm y) hxy' hnot'
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · have h1 := hsep'.1 ((hc.1 (e.symm x)).mpr (by simpa using hx))
      simpa using congrArg e h1
    · have h1 := hsep'.2 ((hc.1 (e.symm y)).mpr (by simpa using hy))
      simpa using congrArg e h1
  · intro w c ⟨hc_w, hc_l⟩
    have hc_iso : ∀ a b, (weakSuperbubbleComponent D₂ (e s) (e t)).Adj a b ↔
        (weakSuperbubbleComponent D₁ s t).Adj (e.symm a) (e.symm b) := fun a b => by
      simpa using (hc.2 (e.symm a) (e.symm b)).symm
    exact hacyc (e.symm w) (c.map e.symm)
      ⟨isDiwalk_map_of_iso e.symm hc_iso hc_w, by simpa using hc_l⟩

private theorem isWeakSuperbubbleSimplified_of_iso {V W : Type*} {D₁ : Digraph V}
    {D₂ : Digraph W} (e : V ≃ W) (hadj : ∀ u v, D₁.Adj u v ↔ D₂.Adj (e u) (e v))
    {s t : V} (h : IsWeakSuperbubbleSimplified D₁ s t) :
    IsWeakSuperbubbleSimplified D₂ (e s) (e t) := by
  have hadj_symm : ∀ a b, D₂.Adj a b ↔ D₁.Adj (e.symm a) (e.symm b) := fun a b => by
    simpa using (hadj (e.symm a) (e.symm b)).symm
  have hc := weakSuperbubbleComponent_iso e hadj s t
  refine ⟨isWeakSuperbubbleSimplifiedAB_of_iso e hadj h.1, ?_⟩
  intro w hw hws hwt ⟨h1, h2⟩
  refine h.2 (e.symm w) ((hc.1 (e.symm w)).mpr (by simpa using hw))
    (fun heq => hws (by simpa using congrArg e heq))
    (fun heq => hwt (by simpa using congrArg e heq))
    ⟨by simpa using isWeakSuperbubbleSimplifiedAB_of_iso e.symm hadj_symm h1,
     by simpa using isWeakSuperbubbleSimplifiedAB_of_iso e.symm hadj_symm h2⟩

/-- Isomorphism equivalence for `IsWeakSuperbubbleSimplified` between `toDigraph G.doubleGraph`
and `G.toBidirectedGraph.double` via `decodeSignedNode` / `encodeSignedNode`. -/
theorem isWeakSuperbubbleSimplified_doubleGraph_iff (G : BidirectedInstance)
    (x y : Fin (2 * G.n)) :
    IsWeakSuperbubbleSimplified (toDigraph G.doubleGraph) x y ↔
      IsWeakSuperbubbleSimplified G.toBidirectedGraph.double
        (decodeSignedNode x) (decodeSignedNode y) := by
  let e : SignedNode (Fin G.n) ≃ Fin (2 * G.n) :=
    ⟨encodeSignedNode, decodeSignedNode, decode_encodeSignedNode, encode_decodeSignedNode⟩
  have hadj : ∀ a b, G.toBidirectedGraph.double.Adj a b ↔
      (toDigraph G.doubleGraph).Adj (e a) (e b) := fun a b => (G.doubleGraph_adj_iff a b).symm
  have hadj' : ∀ a b : Fin (2 * G.n), (toDigraph G.doubleGraph).Adj a b ↔
      G.toBidirectedGraph.double.Adj (e.symm a) (e.symm b) := fun a b => by
    have h := (hadj (e.symm a) (e.symm b)).symm
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  exact ⟨fun h => isWeakSuperbubbleSimplified_of_iso e.symm hadj' h,
    fun h => by
      have h' := isWeakSuperbubbleSimplified_of_iso e hadj h
      dsimp only [e, Equiv.coe_fn_mk] at h'
      rwa [encode_decodeSignedNode, encode_decodeSignedNode] at h'⟩

/-! ### Pure output encoding & filtering bijection -/

/-- Linear word-size envelope for `ultrabubblesProg` on a bidirected graph `G`. -/
@[expose] def ultrabubblesWordBound (G : BidirectedInstance) : ℕ :=
  920 * G.n + 310 * G.m + 180

/-- Flat integer list encoding `[c₀, d₀, c₁, d₁, …]` of signed-node ultrabubble pairs using
`encodeSignedNode`. -/
@[expose] def encodeUltrabubblePairs {n : ℕ}
    (pairs : List (SignedNode (Fin n) × SignedNode (Fin n))) : List ℕ :=
  pairs.flatMap fun p => [(encodeSignedNode p.1).val, (encodeSignedNode p.2).val]

private theorem ultrabubble_filter_bijection (G : BidirectedInstance)
    (outL : List (Fin (2 * G.n) × Fin (2 * G.n)))
    (hnd : outL.Nodup)
    (hmem : ∀ u v : Fin (2 * G.n),
      (u, v) ∈ outL ↔ IsWeakSuperbubbleSimplified (toDigraph G.doubleGraph) u v) :
    let filt := outL.filter fun p => decide (p.1.val / 2 < p.2.val / 2)
    let pairs := filt.map fun p => (decodeSignedNode p.1, (decodeSignedNode p.2).flip)
    encodeUltrabubblePairs pairs = filterTranslateList outL ∧
    (pairs.map fun p => s(p.1, p.2)).Nodup ∧
    (∀ e : Sym2 (SignedNode (Fin G.n)),
      e ∈ (pairs.map fun p => s(p.1, p.2)) ↔ IsUltrabubblePair G.toBidirectedGraph e) := by
  intro filt pairs
  have hfilt_iff : ∀ p : Fin (2 * G.n) × Fin (2 * G.n),
      p ∈ filt ↔ IsFilteredWeakSuperbubble G.toBidirectedGraph
        (decodeSignedNode p.1) (decodeSignedNode p.2) := by
    intro ⟨u, v⟩
    simp only [filt, List.mem_filter, decide_eq_true_eq, isFilteredWeakSuperbubble_iff,
      decodeSignedNode_fst]
    rw [hmem u v, isWeakSuperbubbleSimplified_doubleGraph_iff G u v]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [encodeUltrabubblePairs, pairs]
    rw [filterTranslateList_eq, List.flatMap_map]
    congr 1; funext p
    simp only [encodeSignedNode_flip, encode_decodeSignedNode]
  · have hnd_f : filt.Nodup := hnd.filter _
    dsimp only [pairs]
    rw [List.map_map]
    refine hnd_f.map_on ?_
    intro a ha b hb heq
    have ha' := (hfilt_iff a).mp ha
    have hb' := (hfilt_iff b).mp hb
    have hU : IsUltrabubblePair G.toBidirectedGraph
        s(decodeSignedNode a.1, (decodeSignedNode a.2).flip) :=
      (ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble G.toBidirectedGraph _).mpr
        ⟨(decodeSignedNode a.1, decodeSignedNode a.2), ⟨ha', rfl⟩, ?_⟩
    · obtain ⟨q, _, huniq⟩ :=
        (ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble G.toBidirectedGraph _).mp hU
      have h1 : (decodeSignedNode a.1, decodeSignedNode a.2) = q := huniq _ ⟨ha', rfl⟩
      have h2 : (decodeSignedNode b.1, decodeSignedNode b.2) = q :=
        huniq _ ⟨hb', heq.symm⟩
      have hpair := h1.trans h2.symm
      have hf1 : a.1 = b.1 := by
        have := congrArg encodeSignedNode (congrArg Prod.fst hpair)
        simpa [encode_decodeSignedNode] using this
      have hf2 : a.2 = b.2 := by
        have := congrArg encodeSignedNode (congrArg Prod.snd hpair)
        simpa [encode_decodeSignedNode] using this
      exact Prod.ext hf1 hf2
    · rintro ⟨x, y⟩ ⟨⟨hlt, _⟩, heq'⟩
      have ha_lt := ha'.1
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (by rw [← SignedNode.flip_flip y, h2, SignedNode.flip_flip])
      · have hxa : y.1 = (decodeSignedNode a.1).1 := by simpa using congrArg Prod.fst h2
        have hya : x.1 = (decodeSignedNode a.2).1 := by simpa using congrArg Prod.fst h1
        exact absurd (hya ▸ hxa ▸ hlt) (lt_asymm ha_lt)
  · intro e
    rw [ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble]
    dsimp only [pairs]
    rw [List.map_map]
    simp only [List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (hfilt_iff p).mp hp
      refine ⟨(decodeSignedNode p.1, decodeSignedNode p.2), ⟨hp', rfl⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨⟨hlt, _⟩, heq'⟩
      have hp_lt := hp'.1
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (by rw [← SignedNode.flip_flip y, h2, SignedNode.flip_flip])
      · have hxp : y.1 = (decodeSignedNode p.1).1 := by simpa using congrArg Prod.fst h2
        have hyp : x.1 = (decodeSignedNode p.2).1 := by simpa using congrArg Prod.fst h1
        exact absurd (hyp ▸ hxp ▸ hlt) (lt_asymm hp_lt)
    · rintro ⟨⟨x, y⟩, ⟨hf, rfl⟩, -⟩
      refine ⟨(encodeSignedNode x, encodeSignedNode y), ?_, by simp [decode_encodeSignedNode]⟩
      rw [hfilt_iff]
      simpa [decode_encodeSignedNode] using hf

/-! ### Phase 1: `doubleToCSRProg` (in-memory graph doubling to CSR) -/

private def expandDoubleStepU : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((srcBase, pairBase), k) => do
    let a ← Memory.read (srcBase + k + k)
    let b ← Memory.read (srcBase + k + k + 1)
    let fb := b ^^^ 1
    let fa := a ^^^ 1
    let dst := pairBase + k + k + k + k
    Memory.write dst a
    Memory.write (dst + 1) fb
    Memory.write (dst + 2) b
    Memory.write (dst + 3) fa
    pure (k + 1)

private theorem expandDoubleStepU_realizes :
    Realizes .exact expandDoubleStepU (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((srcBase, pairBase), k) := d
        let a := s.mem (srcBase + k + k)
        let b := s.mem (srcBase + k + k + 1)
        Fits w 1 ∧
        Fits w (srcBase + k + k + 1) ∧
        Fits w (a ^^^ 1) ∧ Fits w (b ^^^ 1) ∧
        Fits w (pairBase + k + k + k + k + 3) ∧
        Fits w (k + 1))
      (fun _ _ => 0) := by
  unfold expandDoubleStepU
  realize
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.1.of_le (by omega)
  · exact h.2.1
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.2.2.1
  · exact h.1
  · rcases d with ⟨⟨sB, pB⟩, k⟩; dsimp only at h ⊢; exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.2.2.2.1
  · exact h.2.2.1
  · exact h.2.2.2.2.2

private theorem expandDoubleStepU_exec (srcBase pairBase k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (expandDoubleStepU ((srcBase, pairBase), k)) = k + 1 ∧
    (Memory.spec 0).clientState t (expandDoubleStepU ((srcBase, pairBase), k)) =
      let a := t.mem (srcBase + k + k)
      let b := t.mem (srcBase + k + k + 1)
      let dst := pairBase + k + k + k + k
      ⟨Function.update (Function.update (Function.update (Function.update t.mem
        dst a) (dst + 1) (b ^^^ 1)) (dst + 2) b) (dst + 3) (a ^^^ 1), t.frontier⟩ := by
  unfold expandDoubleStepU
  constructor
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_pure]

private theorem expandDoubleU_spec (G : BidirectedInstance) {pairBase : ℕ}
    (hdisj : 3 + 2 * G.m ≤ pairBase) {s : Memory.State}
    (hsrc : ∀ k (hk : k < G.m),
      s.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val ∧
      s.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val) :
    let t := (Memory.spec 0).clientState s (iterate expandDoubleStepU (3, pairBase) G.m 0)
    t.frontier = s.frontier ∧
    PairsAt G.doublePairs pairBase t.mem ∧
    (∀ a, a < pairBase ∨ pairBase + 4 * G.m ≤ a → t.mem a = s.mem a) := by
  have hinv := iterate_invariant_of expandDoubleStepU (3, pairBase)
    (fun rem (k : ℕ) t =>
      k + rem = G.m ∧ t.frontier = s.frontier ∧
      (∀ j (hj : j < 2 * k) (hj' : j < G.doublePairs.length),
        t.mem (pairBase + j + j) = (G.doublePairs[j]'hj').1.val ∧
        t.mem (pairBase + j + j + 1) = (G.doublePairs[j]'hj').2.val) ∧
      (∀ a, a < pairBase ∨ pairBase + 4 * k ≤ a → t.mem a = s.mem a))
    (fun rem k t ⟨hsum, hfr, hp, hout⟩ => by
      obtain ⟨hr_e, hs_e⟩ := expandDoubleStepU_exec 3 pairBase k t
      rw [hr_e, hs_e]
      dsimp only
      have hk : k < G.m := by omega
      have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
        (hout _ (Or.inl (by omega))).trans (hsrc k hk).1
      have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
        (hout _ (Or.inl (by omega))).trans (hsrc k hk).2
      have hdp := G.getElem_doublePairs k hk
      refine ⟨by omega, hfr, fun j hj hj' => ?_, fun a hrange => ?_⟩
      · by_cases hj0 : j < 2 * k
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hp j hj0 hj'
        · by_cases hjeq : j = 2 * k
          · subst hjeq
            have had0 : pairBase + 2 * k + 2 * k = pairBase + k + k + k + k := by omega
            rw [had0, hdp.1, ha, hb, ← encodeSignedNode_flip, ← encodeSignedNode_flip]
            refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_self]
          · have hj1 : j = 2 * k + 1 := by omega
            subst hj1
            have had2 : pairBase + (2 * k + 1) + (2 * k + 1) =
                pairBase + k + k + k + k + 2 := by omega
            have had3 : pairBase + k + k + k + k + 2 + 1 =
                pairBase + k + k + k + k + 3 := by omega
            rw [had2, had3, hdp.2, ha, hb, ← encodeSignedNode_flip, ← encodeSignedNode_flip]
            refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne (by omega), Function.update_self]
            · rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout a (by omega))
    (n := G.m) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  have hlen := G.length_doublePairs
  refine ⟨hinv.2.1, fun j hj => hinv.2.2.1 j (by omega) hj, fun a ha => hinv.2.2.2 a (by omega)⟩

/-- Construct `G.doubleGraph` in CSR format directly in workspace memory and return
`((offBase, edgeBase), (2 * n, 2 * m))`. -/
private def doubleToCSRProg : Unit → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | () => do
    let n ← Memory.read 1
    let m ← Memory.read 2
    let n2 := n + n
    let m2 := m + m
    let wsSize := m2 + m2 + n2 + n2 + 1 + m2
    let ws ← Memory.allocDirty wsSize
    let pairBase := ws
    let cntBase := pairBase + m2 + m2
    let offBase := cntBase + n2
    let edgeBase := offBase + n2 + 1
    let _ ← iterate expandDoubleStepU (3, pairBase) m 0
    buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (n2, m2))
    pure ((offBase, edgeBase), (n2, m2))

private theorem doubleToCSRProg_realizes :
    Realizes .exact doubleToCSRProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w _ s => ∃ G : BidirectedInstance,
        s = Memory.State.init G.encode ∧ Fits w G.doubleWordBound)
      (fun _ _ => 0) := by
  unfold doubleToCSRProg
  realize [expandDoubleStepU_realizes, buildCSRFromPairs_realizes]
  all_goals try (
    obtain ⟨G, rfl, hfit⟩ := h
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    try rw [hm1]
    try rw [hm2]
    try rw [hfr]
    exact hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega))
  · obtain ⟨G, rfl, hfit⟩ := h
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    rw [hm1, hm2]
    set s0 := Memory.State.init G.encode
    set s1 : Memory.State := ⟨s0.mem, s0.frontier + (G.m + G.m + (G.m + G.m) + (G.n + G.n) +
      (G.n + G.n) + 1 + (G.m + G.m))⟩
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (k : ℕ) t =>
        k + rem = G.m ∧ (∀ a, a < s0.frontier → t.mem a = s0.mem a))
      ?_ (n := G.m) (a := 0) (s := s1) ⟨Nat.zero_add _, fun _ _ => rfl⟩
    intro rem k t ⟨hsum, hlow⟩
    dsimp only
    obtain ⟨hr_e, hs_e⟩ := expandDoubleStepU_exec 3 s0.frontier k t
    rw [hr_e, hs_e]
    dsimp only
    have hk : k < G.m := by omega
    have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
      (hlow _ (by omega)).trans (G.init_mem_edge k hk).1
    have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
      (hlow _ (by omega)).trans (G.init_mem_edge k hk).2
    refine ⟨⟨hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by
          rw [ha]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).1).isLt
          rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by
          rw [hb]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).2).isLt
          rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega),
        hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega)⟩,
      by omega, fun a ha_lt => ?_⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hlow a ha_lt
  · obtain ⟨G, rfl, hfit⟩ := h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨G, rfl, hfit⟩ := h
    have hfr : (Memory.State.init G.encode).frontier = 3 + 2 * G.m := by
      simp only [Memory.State.init, G.length_encode]; omega
    have hm1 : (Memory.State.init G.encode).mem 1 = G.n := rfl
    have hm2 : (Memory.State.init G.encode).mem 2 = G.m := rfl
    rw [hm1, hm2]
    have h2n : G.n + G.n = 2 * G.n := by omega
    refine ⟨G.doublePairs.map (fun e => (e.1.cast h2n.symm, e.2.cast h2n.symm)),
      by simp [G.length_doublePairs]; omega, ?_⟩
    have hexp := expandDoubleU_spec G (pairBase := (Memory.State.init G.encode).frontier)
      (by omega)
      (s := ⟨(Memory.State.init G.encode).mem,
        (Memory.State.init G.encode).frontier + (G.m + G.m + (G.m + G.m) + (G.n + G.n) +
          (G.n + G.n) + 1 + (G.m + G.m))⟩)
      G.init_mem_edge
    intro k hk
    have hk' : k < G.doublePairs.length := by simpa using hk
    obtain ⟨h1, h2⟩ := hexp.2.1 k hk'
    exact ⟨by simpa using h1, by simpa using h2⟩

private theorem doubleToCSRProg_spec (G : BidirectedInstance) {w : ℕ}
    (hfit : Fits w G.doubleWordBound) :
    let s0 := Memory.State.init G.encode
    let res := (Memory.spec 0).clientResult s0 (doubleToCSRProg ())
    let st := (Memory.spec 0).clientState s0 (doubleToCSRProg ())
    (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0 (doubleToCSRProg ())) ∧
    res = ((3 + 2 * G.n + 6 * G.m, 4 + 4 * G.n + 6 * G.m), (2 * G.n, 2 * G.m)) ∧
    st.frontier = 4 + 4 * G.n + 8 * G.m ∧
    CSRAt G.doubleGraph.adj (3 + 2 * G.n + 6 * G.m) (4 + 4 * G.n + 6 * G.m) st.mem ∧
    memoryCost (doubleToCSRProg ()) s0 ≤ 10 * G.n + 22 * G.m + 4 := by
  dsimp only
  set s0 := Memory.State.init G.encode
  have hm1 : s0.mem 1 = G.n := rfl
  have hm2 : s0.mem 2 = G.m := rfl
  have hfr0 : s0.frontier = 3 + 2 * G.m := by
    simp only [s0, Memory.State.init, G.length_encode]; omega
  have h2n : G.n + G.n = 2 * G.n := by omega
  have h2m : G.m + G.m = 2 * G.m := by omega
  set wsSize := (G.m + G.m) + (G.m + G.m) + (G.n + G.n) + (G.n + G.n) + 1 + (G.m + G.m)
  set pairBase := s0.frontier
  set cntBase := pairBase + (G.m + G.m) + (G.m + G.m)
  set offBase := cntBase + (G.n + G.n)
  set edgeBase := offBase + (G.n + G.n) + 1
  set s1 : Memory.State := ⟨s0.mem, s0.frontier + wsSize⟩
  have hexp := expandDoubleU_spec G (pairBase := pairBase) (by omega) (s := s1) G.init_mem_edge
  set s2 := (Memory.spec 0).clientState s1 (iterate expandDoubleStepU (3, pairBase) G.m 0)
  have hlay : BuildCSRLayout pairBase cntBase offBase edgeBase (2 * G.n) G.doublePairs.length := by
    rw [G.length_doublePairs]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hcsr := buildCSRFromPairs_spec G.doublePairs hlay hexp.2.1
  set s3 := (Memory.spec 0).clientState s2
    (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)),
      (2 * G.n, G.doublePairs.length)))
  have hlen_dp : G.m + G.m = G.doublePairs.length := by rw [G.length_doublePairs]; omega
  have hs3_eq : (Memory.spec 0).clientState s2
      (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (G.n + G.n, G.m + G.m))) =
      s3 := by
    congr 2; exact Prod.ext rfl (Prod.ext h2n hlen_dp)
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init (G.inputFits_encode hfit)
      (hfit.of_le (by rw [G.length_encode]; rw [BidirectedInstance.doubleWordBound_eq]; omega))
  have hwf1 : Memory.WellFormed w s1 :=
    ⟨hfit.of_le (by dsimp only [s1]; rw [BidirectedInstance.doubleWordBound_eq]; omega),
      hwf0.mem_fits⟩
  have hv_exp : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate expandDoubleStepU (3, pairBase) G.m 0)) := by
    have hgo : ∀ (rem k : ℕ) (t : Memory.State),
        k + rem = G.m → t.frontier = s1.frontier →
        (∀ a, a < pairBase → t.mem a = s0.mem a) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate expandDoubleStepU (3, pairBase) rem k)) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro k t hsum hfr hlow
        have hk : k < G.m := by omega
        have ha : t.mem (3 + k + k) = (encodeSignedNode (G.edges[k]).1).val :=
          (hlow _ (by omega)).trans (G.init_mem_edge k hk).1
        have hb : t.mem (3 + k + k + 1) = (encodeSignedNode (G.edges[k]).2).val :=
          (hlow _ (by omega)).trans (G.init_mem_edge k hk).2
        refine validHistory_bind_step ?_ ?_
        · exact validHistory_read_bind (by dsimp only [s1] at hfr; omega)
            (validHistory_read_bind (by dsimp only [s1] at hfr; omega)
              (validHistory_write_bind (by dsimp only [s1] at hfr; omega)
                (hfit.of_le (by
                  rw [ha]; have := (encodeSignedNode (G.edges[k]).1).isLt
                  rw [BidirectedInstance.doubleWordBound_eq]; omega))
                (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                  (hfit.of_le (by
                    rw [hb]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).2).isLt
                    rw [BidirectedInstance.doubleWordBound_eq]; omega))
                  (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                    (hfit.of_le (by
                      rw [hb]; have := (encodeSignedNode (G.edges[k]).2).isLt
                      rw [BidirectedInstance.doubleWordBound_eq]; omega))
                    (validHistory_write_bind (by dsimp only [s1] at hfr ⊢; omega)
                      (hfit.of_le (by
                        rw [ha]; have := xor_one_lt_two_mul (encodeSignedNode (G.edges[k]).1).isLt
                        rw [BidirectedInstance.doubleWordBound_eq]; omega))
                      (validHistory_pure _ _ _))))))
        · obtain ⟨hr_e, hs_e⟩ := expandDoubleStepU_exec 3 pairBase k t
          rw [hr_e, hs_e]
          refine ih (k + 1) _ (by omega) hfr fun a ha_lt => ?_
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlow a ha_lt
    exact hgo G.m 0 s1 (Nat.zero_add _) rfl (fun _ _ => rfl)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv_exp
  have hv_csr : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2
        (buildCSRFromPairs
          (((pairBase, cntBase), (offBase, edgeBase)), (G.n + G.n, G.m + G.m)))) := by
    rw [h2n, hlen_dp]
    exact validHistory_buildCSRFromPairs G.doublePairs hwf2 hlay hexp.2.1
      (by rw [hexp.1, G.length_doublePairs]; dsimp only [s1]; omega)
      (by rw [hexp.1]; dsimp only [s1]; omega)
      (by rw [hexp.1]; dsimp only [s1]; omega)
      (by rw [hexp.1, G.length_doublePairs]; dsimp only [s1]; omega)
      (hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega))
      (hfit.of_le (by rw [G.length_doublePairs]; rw [BidirectedInstance.doubleWordBound_eq]; omega))
  have hres_eq : (Memory.spec 0).clientResult s0 (doubleToCSRProg ()) =
      ((offBase, edgeBase), (G.n + G.n, G.m + G.m)) := by
    unfold doubleToCSRProg
    rw [clientResult_bind_read, hm1, clientResult_bind_read, hm2,
      clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
      clientResult_bind, clientResult_bind, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s0 (doubleToCSRProg ()) = s3 := by
    unfold doubleToCSRProg
    rw [clientState_bind_read, hm1, clientState_bind_read, hm2,
      clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind, clientState_bind, hs3_eq, clientState_pure]
  have hoff_eq : offBase = 3 + 2 * G.n + 6 * G.m := by omega
  have hedge_eq : edgeBase = 4 + 4 * G.n + 6 * G.m := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold doubleToCSRProg
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    rw [hm1, hm2]; dsimp only
    refine validHistory_allocDirty_bind
      (hfit.of_le (by rw [BidirectedInstance.doubleWordBound_eq]; omega)) ?_
    exact validHistory_bind_step hv_exp (validHistory_bind_step hv_csr (validHistory_pure _ _ _))
  · rw [hres_eq, hoff_eq, hedge_eq, h2n, h2m]
  · rw [hst_eq, hcsr.1, hexp.1]; dsimp only [s1]; omega
  · rw [hst_eq, ← hoff_eq, ← hedge_eq]; exact hcsr.2.1
  · unfold doubleToCSRProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hm1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hm2,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have h1 := memoryCost_iterate_le_of expandDoubleStepU 6 (3, pairBase)
      (fun _ _ => by
        unfold expandDoubleStepU
        exact le_trans (memoryCost_read_bind_le fun _ _ =>
          memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ =>
              memoryCost_write_bind_le fun _ _ =>
                memoryCost_write_bind_le fun _ _ =>
                  memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
      G.m 0 s1
    have h2 := memoryCost_buildCSRFromPairs pairBase cntBase offBase edgeBase (G.n + G.n)
      (G.m + G.m) s2
    change 1 + (1 + (1 + (memoryCost (iterate expandDoubleStepU (3, pairBase) G.m 0) s1 +
      (memoryCost (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)),
        (G.n + G.n, G.m + G.m))) s2 + 0)))) ≤ _
    omega

/-! ### Top-level ultrabubble enumeration program (`ultrabubblesProg`) & Main Theorem -/

/-- Full linear-time ultrabubble enumeration routine: doubles `G` to CSR (`doubleToCSRProg`),
computes all weak superbubbles (`weakSuperbubblesCoreProg`), allocates the output buffer, filters
by `u < v` and flips the second sign (`filterTranslateProg`), and returns the output list header
address. -/
def ultrabubblesProg : Unit → Memory.Prog ℕ
  | () => do
    let csr ← doubleToCSRProg ()
    let out ← weakSuperbubblesCoreProg csr
    let filtOutB ← Memory.allocDirty (out.2 + out.2 + 1)
    filterTranslateProg ((out.1 + 1, filtOutB), out.2)

/-- Exact-basis realization certificate for `ultrabubblesProg`. -/
theorem ultrabubblesProg_realizes :
    Realizes .exact ultrabubblesProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s => ∃ G : BidirectedInstance,
        s = Memory.State.init G.encode ∧ Fits w (ultrabubblesWordBound G))
      (fun _ _ => 0) := by
  unfold ultrabubblesProg
  realize [doubleToCSRProg_realizes, weakSuperbubblesCoreProg_realizes,
    filterTranslateProg_realizes]
  all_goals (
    obtain ⟨G, rfl, hfit⟩ := h
    have hfitD : Fits w G.doubleWordBound :=
      hfit.of_le (by
        dsimp [ultrabubblesWordBound]; rw [BidirectedInstance.doubleWordBound_eq]; omega)
    have hd := doubleToCSRProg_spec G hfitD
    set s0 := Memory.State.init G.encode
    set s1 := (Memory.spec 0).clientState s0 (doubleToCSRProg ())
    have hwf0 : Memory.WellFormed w s0 :=
      Memory.wellFormed_init (G.inputFits_encode hfitD)
        (hfit.of_le (by rw [G.length_encode]; dsimp [ultrabubblesWordBound]; omega))
    have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 hd.1
    have hcore := weakSuperbubblesCoreProg_spec G.doubleGraph (w := w)
      (offB := 3 + 2 * G.n + 6 * G.m) (edgeB := 4 + 4 * G.n + 6 * G.m) (s := s1)
      (by rw [hd.2.2.1, G.doubleGraph_n]; omega)
      (by rw [hd.2.2.1, G.doubleGraph_m]; omega)
      hwf1
      (hfit.of_le (by
        rw [hd.2.2.1, G.doubleGraph_n, G.doubleGraph_m]
        dsimp [ultrabubblesWordBound]; omega))
      hd.2.2.2.1
    have hpCore_eq : weakSuperbubblesCoreProg
        ((3 + 2 * G.n + 6 * G.m, 4 + 4 * G.n + 6 * G.m), (G.doubleGraph.n, G.doubleGraph.m)) =
        weakSuperbubblesCoreProg
          ((3 + 2 * G.n + 6 * G.m, 4 + 4 * G.n + 6 * G.m), (2 * G.n, 2 * G.m)) := by
      rw [G.doubleGraph_n, G.doubleGraph_m]
    have hn2 := G.doubleGraph_n
    have hm2 := G.doubleGraph_m
    have hfr1 : s1.frontier = 4 + 4 * G.n + 8 * G.m := hd.2.2.1
    obtain ⟨outL, _, hlen, hres, hp, _⟩ := hcore.2.2.2.2.2.2.1
    have hr1 := hcore.2.2.2.1
    have hfr_lo := hcore.2.2.2.2.1
    have hfr_hi := hcore.2.2.2.2.2.1
    first
    | exact ⟨G, rfl, hfitD⟩
    | (rw [hd.2.1, ← G.doubleGraph_n, ← G.doubleGraph_m]; exact hcore.1)
    | exact hfit.of_le (by dsimp [ultrabubblesWordBound]; omega)
    | (rw [hd.2.1, ← hpCore_eq]
       try rw [hr1]
       try rw [hres]
       first
       | exact Or.inl (by omega)
       | exact hfit.of_le (by dsimp [ultrabubblesWordBound]; omega)
       | (intro k hk
          have hy := (hp k hk).2
          have hlt : ((outL[k]'hk).2.val) ^^^ 1 < 2 * G.n :=
            xor_one_lt_two_mul (outL[k]'hk).2.isLt
          rw [hy]
          exact hfit.of_le (by dsimp [ultrabubblesWordBound]; omega))))

/-- **Main Theorem (`main.tex:709-719`):**
There exists a single uniform, width-blind, rand-free standard-basis Word-RAM program that,
given any finite bidirected graph `G` encoded as `G.encode`, enumerates precisely all
ultrabubbles of `G.toBidirectedGraph` without duplicates in `O(G.n + G.m)` instructions. -/
theorem exists_ultrabubbles_program :
    ∃ r C : ℕ, 0 < C ∧ ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (G : BidirectedInstance) (w : ℕ),
        Fits w (ultrabubblesWordBound G) →
        ∃ (pairs : List (SignedNode (Fin G.n) × SignedNode (Fin G.n))) (steps : ℕ),
          (pairs.map fun p => s(p.1, p.2)).Nodup ∧
          (∀ e : Sym2 (SignedNode (Fin G.n)),
            e ∈ (pairs.map fun p => s(p.1, p.2)) ↔ IsUltrabubblePair G.toBidirectedGraph e) ∧
          ExecutesList w prog (State.init G.encode) (encodeUltrabubblePairs pairs) steps ∧
          steps ≤ C * (G.n + G.m + 1) := by
  obtain ⟨r, C₀, hC₀, prog, hnw, hrf, hprog⟩ :=
    exists_standard_list_program ultrabubblesProg_realizes
  refine ⟨r, 2380 * C₀, by omega, prog, hnw, hrf, ?_⟩
  intro G w hfit
  have hfitD : Fits w G.doubleWordBound :=
    hfit.of_le (by dsimp [ultrabubblesWordBound]; rw [BidirectedInstance.doubleWordBound_eq]; omega)
  have hin : InputFits w G.encode := G.inputFits_encode hfitD
  set s0 := Memory.State.init G.encode
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init hin
      (hfit.of_le (by rw [G.length_encode]; dsimp [ultrabubblesWordBound]; omega))
  have hd := doubleToCSRProg_spec G hfitD
  set s1 := (Memory.spec 0).clientState s0 (doubleToCSRProg ())
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 hd.1
  set pCore := weakSuperbubblesCoreProg
    ((3 + 2 * G.n + 6 * G.m, 4 + 4 * G.n + 6 * G.m), (2 * G.n, 2 * G.m))
  have hcore := weakSuperbubblesCoreProg_spec G.doubleGraph (w := w)
    (offB := 3 + 2 * G.n + 6 * G.m) (edgeB := 4 + 4 * G.n + 6 * G.m) (s := s1)
    (by rw [hd.2.2.1, G.doubleGraph_n]; omega)
    (by rw [hd.2.2.1, G.doubleGraph_m]; omega)
    hwf1
    (hfit.of_le (by
      rw [hd.2.2.1, G.doubleGraph_n, G.doubleGraph_m]
      dsimp [ultrabubblesWordBound]; omega))
    hd.2.2.2.1
  obtain ⟨outL, hnd_o, hlen_o, hres_o, hp_o, hmem_o⟩ := hcore.2.2.2.2.2.2.1
  let outL' : List (Fin (2 * G.n) × Fin (2 * G.n)) := outL
  have houtL_len : outL'.length = outL.length := rfl
  have hpCore_eq : weakSuperbubblesCoreProg
      ((3 + 2 * G.n + 6 * G.m, 4 + 4 * G.n + 6 * G.m), (G.doubleGraph.n, G.doubleGraph.m)) =
      pCore := by dsimp only [pCore]; rw [G.doubleGraph_n, G.doubleGraph_m]
  have hn2 := G.doubleGraph_n
  have hm2 := G.doubleGraph_m
  have hfr1 : s1.frontier = 4 + 4 * G.n + 8 * G.m := hd.2.2.1
  set s2 := (Memory.spec 0).clientState s1 pCore
  have hs2_def : ((Memory.spec 0).clientState s1 pCore).frontier = s2.frontier := rfl
  set s3 : Memory.State := ⟨s2.mem, s2.frontier + (outL'.length + outL'.length + 1)⟩
  have hr1 : ((Memory.spec 0).clientResult s1 pCore).1 = s1.frontier := by
    rw [← hpCore_eq]; exact hcore.2.2.2.1
  have hr2 : ((Memory.spec 0).clientResult s1 pCore).2 = outL'.length := by
    rw [houtL_len, ← hpCore_eq]; exact hres_o
  have hfr_lo : s1.frontier + 30 * G.n + 6 * G.m + 3 ≤ s2.frontier := by
    have h1 : s1.frontier + 15 * G.doubleGraph.n + 3 * G.doubleGraph.m + 3 ≤ s2.frontier := by
      dsimp only [s2]; rw [← hpCore_eq]; exact hcore.2.2.2.2.1
    omega
  have hfr_hi : s2.frontier ≤ s1.frontier + 534 * G.n + 146 * G.m + 36 := by
    have h1 : s2.frontier ≤ s1.frontier + 267 * G.doubleGraph.n + 73 * G.doubleGraph.m + 36 := by
      dsimp only [s2]; rw [← hpCore_eq]; exact hcore.2.2.2.2.2.1
    omega
  have hlen_o' : outL'.length ≤ 4 * G.n := by omega
  have hp_o' : PairsAt outL' (s1.frontier + 1) s2.mem := by
    dsimp only [s2, outL']; rw [← hpCore_eq]; exact hp_o
  have hfilt_sp := filterTranslateProg_spec (n := G.n) outL' (inBase := s1.frontier + 1)
    (outBase := s2.frontier) (Or.inl (by omega)) (s := s3) hp_o'
  have hfilt_vh := validHistory_filterTranslateProg (w := w) (n := G.n) outL'
    (inBase := s1.frontier + 1) (outBase := s2.frontier) (s := s3)
    (Or.inl (by omega)) hp_o'
    (by dsimp only [s3]; omega) (by dsimp only [s3]; omega)
    (hfit.of_le (by dsimp [ultrabubblesWordBound]; omega))
    (hfit.of_le (by dsimp [ultrabubblesWordBound]; omega))
  have hfilt_mc := memoryCost_filterTranslateProg (s1.frontier + 1) s2.frontier outL'.length s3
  have hres_all : (Memory.spec 0).clientResult s0 (ultrabubblesProg ()) = s2.frontier := by
    unfold ultrabubblesProg
    rw [clientResult_bind, hd.2.1]
    change (Memory.spec 0).clientResult s1 (pCore >>= _) = _
    rw [clientResult_bind, hr1, hr2, clientResult_bind, clientResult_allocDirty,
      clientState_allocDirty]
    exact hfilt_sp.1
  have hst_all : (Memory.spec 0).clientState s0 (ultrabubblesProg ()) =
      (Memory.spec 0).clientState s3
        (filterTranslateProg ((s1.frontier + 1, s2.frontier), outL'.length)) := by
    unfold ultrabubblesProg
    rw [clientState_bind, hd.2.1]
    change (Memory.spec 0).clientState s1 (pCore >>= _) = _
    rw [clientState_bind, hr1, hr2, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty]
  have hvh_all : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (ultrabubblesProg ())) := by
    unfold ultrabubblesProg
    refine validHistory_bind_step hd.1 ?_
    rw [hd.2.1]
    change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 (pCore >>= _))
    have hvh_core : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 pCore) := by
      rw [← hpCore_eq]; exact hcore.2.1
    refine validHistory_bind_step hvh_core ?_
    rw [hr1, hr2]
    exact validHistory_allocDirty_bind
      (hfit.of_le (by dsimp [ultrabubblesWordBound]; omega)) hfilt_vh
  have hmc_all : memoryCost (ultrabubblesProg ()) s0 ≤ 2370 * G.n + 1005 * G.m + 160 := by
    unfold ultrabubblesProg
    rw [memoryCost_bind', hd.2.1]
    change memoryCost (doubleToCSRProg ()) s0 + memoryCost (pCore >>= _) s1 ≤ _
    rw [memoryCost_bind', hr1, hr2, memoryCost_bind', memoryCost_allocDirty,
      clientResult_allocDirty, clientState_allocDirty]
    have h1 : memoryCost (doubleToCSRProg ()) s0 ≤ 10 * G.n + 22 * G.m + 4 := hd.2.2.2.2
    have h2 : memoryCost pCore s1 ≤ 1170 * G.doubleGraph.n + 490 * G.doubleGraph.m + 150 := by
      rw [← hpCore_eq]; exact hcore.2.2.1
    change memoryCost (doubleToCSRProg ()) s0 + (memoryCost pCore s1 +
      (1 + memoryCost (filterTranslateProg ((s1.frontier + 1, s2.frontier), outL'.length)) s3)) ≤ _
    omega
  obtain ⟨hEnc, hNodup, hBij⟩ := ultrabubble_filter_bijection G outL' hnd_o hmem_o
  set pairs := (outL'.filter fun p => decide (p.1.val / 2 < p.2.val / 2)).map fun p =>
    (decodeSignedNode p.1, (decodeSignedNode p.2).flip)
  have hout : outputList ((Memory.spec 0).clientState s0 (ultrabubblesProg ())).mem
      ((Memory.spec 0).clientResult s0 (ultrabubblesProg ())) = encodeUltrabubblePairs pairs := by
    rw [hres_all, hst_all]; exact hfilt_sp.2.2.1.trans hEnc.symm
  have helen : (encodeUltrabubblePairs pairs).length ≤ 2 * outL'.length := by
    have hEqLen : (encodeUltrabubblePairs pairs).length = (filterTranslateList outL').length :=
      congrArg List.length hEnc
    rw [hEqLen, filterTranslateList_eq]
    have hflat : ∀ l : List (Fin (2 * G.n) × Fin (2 * G.n)),
        (l.flatMap fun p => [p.1.val, p.2.val ^^^ 1]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [hflat]
    have := List.length_filter_le (fun p : Fin (2 * G.n) × Fin (2 * G.n) =>
      decide (p.1.val / 2 < p.2.val / 2)) outL'
    omega
  obtain ⟨steps, hexec, hbound⟩ := hprog w G.encode (encodeUltrabubblePairs pairs)
    (hfit.of_le (by rw [G.length_encode]; dsimp [ultrabubblesWordBound]; omega))
    hin ⟨G, rfl, hfit⟩ hvh_all hout
    (by
      rw [hres_all]
      exact hfit.of_le (by rw [hd.2.2.1] at *; dsimp [ultrabubblesWordBound]; omega))
  refine ⟨pairs, steps, hNodup, hBij, hexec, ?_⟩
  calc steps
      ≤ C₀ * (memoryCost (ultrabubblesProg ()) s0 + 1) := hbound
    _ ≤ C₀ * (2370 * G.n + 1005 * G.m + 161) := Nat.mul_le_mul_left C₀ (by omega)
    _ ≤ 2380 * C₀ * (G.n + G.m + 1) := by nlinarith

/-- Corollary of `exists_ultrabubbles_program` stated directly in terms of the original Paten–Sena
ultrabubble definition (`IsUltrabubbleComplex`, `def:ultrabubble-complex`). -/
theorem exists_ultrabubbles_program_original :
    ∃ r C : ℕ, 0 < C ∧ ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (G : BidirectedInstance) (w : ℕ),
        Fits w (ultrabubblesWordBound G) →
        ∃ (pairs : List (SignedNode (Fin G.n) × SignedNode (Fin G.n))) (steps : ℕ),
          (pairs.map fun p => s(p.1, p.2)).Nodup ∧
          (∀ e : Sym2 (SignedNode (Fin G.n)),
            e ∈ (pairs.map fun p => s(p.1, p.2)) ↔
              ∃ x y : SignedNode (Fin G.n),
                e = s(x, y) ∧ IsUltrabubbleComplex G.toBidirectedGraph x y) ∧
          ExecutesList w prog (State.init G.encode) (encodeUltrabubblePairs pairs) steps ∧
          steps ≤ C * (G.n + G.m + 1) := by
  obtain ⟨r, C, hC, prog, hnw, hrf, hmain⟩ := exists_ultrabubbles_program
  refine ⟨r, C, hC, prog, hnw, hrf, fun G w hfit => ?_⟩
  obtain ⟨pairs, steps, hnd, hbij, hexec, htime⟩ := hmain G w hfit
  refine ⟨pairs, steps, hnd, fun e => ?_, hexec, htime⟩
  rw [hbij e]
  constructor
  · rintro ⟨x, y, rfl, hU⟩
    exact ⟨x, y, rfl,
      (isUltrabubbleComplex_iff_isUltrabubbleSimplified G.toBidirectedGraph x y).mpr hU⟩
  · rintro ⟨x, y, rfl, hU⟩
    exact ⟨x, y, rfl,
      (isUltrabubbleComplex_iff_isUltrabubbleSimplified G.toBidirectedGraph x y).mp hU⟩

end Papers.arxiv_2605_13074
