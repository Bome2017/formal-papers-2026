module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.SubsetConv

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-block streaming combinators and Cartesian-product rotation

This module provides fixed-block-size streaming combinators (`chunkEmit`, `stride`,
`deinterleave`) on deterministic multi-tape Turing machines, together with right-innermost
Cartesian-product lists (`cartProdR`) and nonempty block patterns (`nonemptyPatterns`).
These combinators power the block-product upward-closed inclusion-exclusion engine used in the
proof of `Theorem thm:zamir`.

## Main definitions

* `Papers.arxiv_2607_27159.chunkEmit`: single-pass streaming processor on fixed-size chunks.
* `Papers.arxiv_2607_27159.stride`, `Papers.arxiv_2607_27159.deinterleave`: fixed-stride
  subsequence extraction and block-to-MSB transposition.
* `Papers.arxiv_2607_27159.cartProdR`: right-innermost Cartesian product of block lists.
* `Papers.arxiv_2607_27159.nonemptyPatterns`: all `2 ^ d - 1` nonempty bitvectors of length `d`.

## Main results

* `Papers.arxiv_2607_27159.chunkEmit_flatMap_eq`: exact action of `chunkEmit` on chunks.
* `Papers.arxiv_2607_27159.computableInO_chunkEmit`: linear-pass complexity of `chunkEmit`.
* `Papers.arxiv_2607_27159.deinterleave_flatMap_map`: exact transposition identity.
* `Papers.arxiv_2607_27159.computableInO_deinterleave`: linear-pass complexity of `deinterleave`.
* `Papers.arxiv_2607_27159.cartProdR_append_singleton`,
  `Papers.arxiv_2607_27159.length_nonemptyPatterns`: structural identities for block products.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Fixed-size streaming chunking (`chunkEmit`) -/

private def chunkNext {α π : Type} (B : ℕ) (q : (π × List α) × α) : π × List α :=
  if decide (B ≤ q.1.2.length + 1) then (q.1.1, []) else (q.1.1, q.1.2 ++ [q.2])

private def chunkEmitFn {α π β : Type} (B : ℕ) (f : π × List α → List β)
    (q : (π × List α) × α) : List β :=
  if decide (B ≤ q.1.2.length + 1) then f (q.1.1, q.1.2 ++ [q.2]) else []

/-- Process a list in contiguous chunks of fixed size `B`, applying `f (p, chunk)` to each
completed chunk in a single streaming pass. -/
def chunkEmit {α π β : Type} (B : ℕ) (f : π × List α → List β) (p : π) (L : List α) : List β :=
  streamFoldEmit (chunkNext B) (chunkEmitFn B f) (p, []) L

private theorem chunkEmit_block {α π β : Type} (B : ℕ) (f : π × List α → List β) (p : π)
    (blk : List α) (buf : List α) (hB : buf.length + blk.length = B) (hpos : 0 < blk.length) :
    streamFoldEmit (chunkNext B) (chunkEmitFn B f) (p, buf) blk = f (p, buf ++ blk) ∧
    blk.foldl (fun st a => chunkNext B (st, a)) (p, buf) = (p, []) := by
  induction blk generalizing buf with
  | nil => simp at hpos
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hle : B ≤ buf.length + 1 := by simp at hB; omega
      simp [chunkEmitFn, chunkNext, hle]
    | cons b rest' =>
      have hlt : ¬ B ≤ buf.length + 1 := by simp at hB; omega
      rw [streamFoldEmit_cons, List.foldl_cons]
      have hn : chunkNext B ((p, buf), a) = (p, buf ++ [a]) := by
        simp [chunkNext, hlt]
      have he : chunkEmitFn B f ((p, buf), a) = [] := by
        simp [chunkEmitFn, hlt]
      rw [hn, he, List.nil_append]
      have hih := ih (buf ++ [a]) (by simp; simp at hB; omega) (by simp)
      simpa [List.append_assoc] using hih

/-- Exact behavior of `chunkEmit B` on a concatenation of chunks of exact length `B > 0`. -/
theorem chunkEmit_flatMap_eq {α π β γ : Type} {B : ℕ} (hB : 0 < B)
    (f : π × List α → List β) (p : π) (outer : List γ) (h : γ → List α)
    (hlen : ∀ u ∈ outer, (h u).length = B) :
    chunkEmit B f p (outer.flatMap h) = outer.flatMap fun u => f (p, h u) := by
  unfold chunkEmit
  induction outer with
  | nil => simp
  | cons u outer ih =>
    simp only [List.flatMap_cons, streamFoldEmit_append]
    have hu := hlen u List.mem_cons_self
    obtain ⟨he, hs⟩ := chunkEmit_block B f p (h u) [] (by simp [hu]) (by omega)
    rw [he, hs, List.nil_append, ih fun v hv => hlen v (List.mem_cons_of_mem _ hv)]

private theorem length_le_encList_self {α : Type} (encA : α ↪ List Bool) (L : List α) :
    L.length ≤ (encList encA L).length := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]; omega

private theorem mem_enc_le_encList {α : Type} (encA : α ↪ List Bool) {a : α} {L : List α}
    (ha : a ∈ L) : (encA a).length ≤ (encList encA L).length := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Output length, total encoded length, and elementwise encoded-length bounds for `chunkEmit`. -/
theorem chunkEmit_bounds {α π β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {B : ℕ} (hB : 0 < B) {f : π × List α → List β} {cap : ℕ} (p : π) (L : List α)
    (hcap : ∀ buf : List α, buf.length ≤ B →
      (∀ a ∈ buf, (encA a).length ≤ listMax (fun a => (encA a).length) L) →
      (encList encB (f (p, buf))).length ≤ cap) :
    (chunkEmit B f p L).length ≤ L.length * cap ∧
    (encList encB (chunkEmit B f p L)).length ≤ L.length * cap ∧
    listMax (fun b => (encB b).length) (chunkEmit B f p L) ≤ cap := by
  have haux : ∀ (xs buf : List α), buf.length < B →
      (∀ a ∈ xs, (encA a).length ≤ listMax (fun a => (encA a).length) L) →
      (∀ a ∈ buf, (encA a).length ≤ listMax (fun a => (encA a).length) L) →
      let out := streamFoldEmit (chunkNext B) (chunkEmitFn B f) (p, buf) xs
      out.length ≤ xs.length * cap ∧
      (encList encB out).length ≤ xs.length * cap ∧
      ∀ b ∈ out, (encB b).length ≤ cap := by
    intro xs
    induction xs with
    | nil => intro buf _ _ _; simp
    | cons a xs ih =>
      intro buf hbl hxs hbuf
      simp only [streamFoldEmit_cons, chunkEmitFn, chunkNext]
      have ha := hxs a List.mem_cons_self
      have hxs' : ∀ z ∈ xs, (encA z).length ≤ listMax (fun a => (encA a).length) L :=
        fun z hz => hxs z (List.mem_cons_of_mem _ hz)
      have hba : ∀ z ∈ buf ++ [a], (encA z).length ≤ listMax (fun a => (encA a).length) L :=
        fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact hbuf z h1
          · rw [List.mem_singleton.mp h2]; exact ha
      split_ifs with hge
      · obtain ⟨hl, he, hm⟩ := ih [] hB hxs' (fun _ h => absurd h List.not_mem_nil)
        have hf_enc := hcap (buf ++ [a]) (by simp; omega) hba
        have hf_len := (length_le_encList_self encB _).trans hf_enc
        refine ⟨?_, ?_, fun b hb => ?_⟩
        · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
        · rw [encList_append, List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
        · rcases List.mem_append.mp hb with h1 | h2
          · exact (mem_enc_le_encList encB h1).trans hf_enc
          · exact hm b h2
      · simp only [decide_eq_true_eq] at hge
        obtain ⟨hl, he, hm⟩ := ih (buf ++ [a]) (by simp; omega) hxs' hba
        refine ⟨?_, ?_, by simpa using hm⟩
        · rw [List.nil_append, List.length_cons, Nat.add_mul, one_mul]; omega
        · rw [List.nil_append, List.length_cons, Nat.add_mul, one_mul]; omega
  obtain ⟨hl, he, hm⟩ := haux L [] hB (fun _ h => le_listMax (f := fun a => (encA a).length) h)
    (fun _ h => absurd h List.not_mem_nil)
  exact ⟨hl, he, listMax_le hm⟩

private theorem polyLeUnary {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have heq : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x
    by_cases h : f x ≤ g x
    · have h' : ¬ g x < f x := by omega
      simp [h, h']
    · have h' : g x < f x := by omega
      simp [h, h']
  rw [heq]
  exact polyBoolNot (binary_lt' (unary_to_binary.comp hg) (unary_to_binary.comp hf))

private theorem chunkNext_foldl_inv {α π : Type} {B : ℕ} (hB : 0 < B)
    (p : π) (initBuf L : List α) (xs : List α) (hxs : xs ⊆ L) :
    ∀ buf : List α,
      (buf = initBuf ∨ (buf.length < B ∧ ∀ a ∈ buf, a ∈ initBuf ++ L)) →
      let st := xs.foldl (fun s a => chunkNext B (s, a)) (p, buf)
      st.1 = p ∧ (st.2 = initBuf ∨ (st.2.length < B ∧ ∀ a ∈ st.2, a ∈ initBuf ++ L)) := by
  induction xs with
  | nil => intro buf hbuf; exact ⟨rfl, hbuf⟩
  | cons a xs ih =>
    intro buf hbuf
    simp only [List.foldl_cons, chunkNext]
    have haL : a ∈ initBuf ++ L := List.mem_append.mpr (Or.inr (hxs List.mem_cons_self))
    have hsub : xs ⊆ L := fun z hz => hxs (List.mem_cons_of_mem _ hz)
    split_ifs with hge
    · exact ih hsub [] (Or.inr ⟨hB, fun _ h => absurd h List.not_mem_nil⟩)
    · simp only [decide_eq_true_eq, not_le] at hge
      refine ih hsub (buf ++ [a]) (Or.inr ⟨by simp; omega, fun z hz => ?_⟩)
      rcases List.mem_append.mp hz with hz | hz
      · rcases hbuf with rfl | ⟨_, hbm⟩
        · exact List.mem_append.mpr (Or.inl hz)
        · exact hbm z hz
      · rw [List.mem_singleton.mp hz]; exact haL

/-- Fixed-size `chunkEmit B` is computable in linear pass count times polynomial in
`|(p, maxElem)|` for every fixed `B > 0`. -/
theorem computableInO_chunkEmit {α π β : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool} {encB : β ↪ List Bool}
    {B : ℕ} (hB : 0 < B) {f : π × List α → List β}
    (hf : ComputableInPolyTime f (encPair encP (encList encA)) (encList encB)) :
    ∃ d, ComputableInO (fun q : π × List α => chunkEmit B f q.1 q.2)
      (encPair encP (encList encA)) (encList encB)
      (fun q => (encPair encP (encList encA) q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encPair encP (encList encA) q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  let encS : (π × List α) ↪ List Bool := encPair encP (encList encA)
  have hcond : ComputableInPolyTime
      (fun q : (π × List α) × α => decide (B ≤ q.1.2.length + 1))
      (encPair encS encA) encBool :=
    polyLeUnary (const B)
      (unary_succ.comp ((ComputableInPolyTime.length_list encA).comp
        ((snd encP (encList encA)).comp (fst encS encA))))
  have happ : ComputableInPolyTime
      (fun q : (π × List α) × α => q.1.2 ++ [q.2])
      (encPair encS encA) (encList encA) :=
    (ComputableInPolyTime.listAppend encA).comp
      (((snd encP (encList encA)).comp (fst encS encA)).prod
        ((snd encS encA).cons' (const [])))
  have hpar : ComputableInPolyTime (fun q : (π × List α) × α => q.1.1)
      (encPair encS encA) encP := (fst encP (encList encA)).comp (fst encS encA)
  have hnext : ComputableInPolyTime (chunkNext B) (encPair encS encA) encS :=
    hcond.ite (hpar.prod (const [])) (hpar.prod happ)
  have hemit : ComputableInPolyTime (chunkEmitFn B f) (encPair encS encA) (encList encB) :=
    hcond.ite (hf.comp (hpar.prod happ)) (const [])
  let M : (π × List α) × List α → ℕ := fun q =>
    2 * (encP q.1.1).length + 1 + (encList encA q.1.2).length +
      B * (2 * (listMax (fun a => (encA a).length) q.1.2 +
        listMax (fun a => (encA a).length) q.2) + 1) + 1
  obtain ⟨dsf, hsf⟩ := computableInO_streamFoldEmit (encA := encA) (encS := encS) (encB := encB)
    hnext hemit M
    (fun q j _ => by
      have hinv := chunkNext_foldl_inv hB q.1.1 q.1.2 q.2 (q.2.take j) (List.take_subset j q.2)
        q.1.2 (Or.inl rfl)
      change (encPair encP (encList encA) (streamState q.1 (chunkNext B) q.2 j)).length ≤ M q
      have hst_eq : streamState q.1 (chunkNext B) q.2 j =
          (q.2.take j).foldl (fun s a => chunkNext B (s, a)) (q.1.1, q.1.2) := rfl
      rw [hst_eq, length_encPair, hinv.1]
      dsimp only [M]
      rcases hinv.2 with heq | ⟨hlt, hmem⟩
      · rw [heq]; omega
      · have hle_elem : ∀ a ∈ ((q.2.take j).foldl (fun s a => chunkNext B (s, a)) (q.1.1, q.1.2)).2,
            (encA a).length ≤ listMax (fun a => (encA a).length) q.1.2 +
              listMax (fun a => (encA a).length) q.2 := by
          intro a ha
          rcases List.mem_append.mp (hmem a ha) with h1 | h2
          · have := le_listMax (f := fun a => (encA a).length) h1; omega
          · have := le_listMax (f := fun a => (encA a).length) h2; omega
        have hlen_enc := length_encList_le encA _ hle_elem
        have hmul := Nat.mul_le_mul_right
          (2 * (listMax (fun a => (encA a).length) q.1.2 +
            listMax (fun a => (encA a).length) q.2) + 1) hlt.le
        omega)
    (fun q j hj => by
      have h1 := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      have h2 : listMax (fun a => (encA a).length) q.2 ≤
          B * (2 * (listMax (fun a => (encA a).length) q.1.2 +
            listMax (fun a => (encA a).length) q.2) + 1) := by
        have h3 : listMax (fun a => (encA a).length) q.2 ≤
            2 * (listMax (fun a => (encA a).length) q.1.2 +
              listMax (fun a => (encA a).length) q.2) + 1 := by omega
        exact h3.trans (Nat.le_mul_of_pos_left _ hB)
      dsimp only [M]; omega)
  have hprep : ComputableInO (fun q : π × List α => ((q.1, ([] : List α)), q.2))
      (encPair encP (encList encA)) (encPair encS (encList encA))
      (fun q => (encPair encP (encList encA) q).length)
      (fun q => (encPair encP (encList encA) q).length) := by
    have h1 := (ComputableInO.fst encP (encList encA)).prod
      (ComputableInO.const (encIn := encPair encP (encList encA)) (encMid := encList encA)
        ([] : List α))
    have h2 := h1.prod (ComputableInO.snd encP (encList encA))
    exact h2.mono 4 (fun _ => by omega) (fun _ => by omega)
  refine ⟨dsf, ((hsf.comp hprep).of_enc_eq fun _ => rfl).mono ((2 * B + 4) ^ dsf + 8)
    (fun q => ?_) (fun q => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply, M]
    have hnil_enc : (encList encA ([] : List α)).length = 0 := by simp
    have hnil_max : listMax (fun a => (encA a).length) ([] : List α) = 0 := by simp [listMax]
    have hpair_s : (encPair encS (encList encA) ((q.1, ([] : List α)), q.2)).length =
        2 * (2 * (encP q.1).length + 1) + 1 + (encList encA q.2).length := by
      simp [encS]
    rw [hpair_s, hnil_enc, hnil_max, zero_add, add_zero]
    have hp_le : 2 * (encP q.1).length + 1 ≤ (encPair encP (encList encA) q).length := by
      rw [length_encPair]; omega
    have hL_le : (encList encA q.2).length ≤ (encPair encP (encList encA) q).length := by
      rw [length_encPair]; omega
    have harg : 2 * (encP q.1).length + 1 +
        B * (2 * listMax (fun a => (encA a).length) q.2 + 1) + 1 + 1 ≤
        (2 * B + 4) * ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) := by
      have h1 : B * (2 * listMax (fun a => (encA a).length) q.2 + 1) =
          2 * B * listMax (fun a => (encA a).length) q.2 + B := by ring
      have h2 : (2 * B + 4) * ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) =
          (2 * B + 4) * (encP q.1).length +
            (2 * B + 4) * listMax (fun a => (encA a).length) q.2 + (2 * B + 4) := by ring
      have h3 : 2 * (encP q.1).length ≤ (2 * B + 4) * (encP q.1).length :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : 2 * B * listMax (fun a => (encA a).length) q.2 ≤
          (2 * B + 4) * listMax (fun a => (encA a).length) q.2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow : (2 * (encP q.1).length + 1 +
        B * (2 * listMax (fun a => (encA a).length) q.2 + 1) + 1 + 1) ^ dsf ≤
        (2 * B + 4) ^ dsf *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ dsf :=
      (Nat.pow_le_pow_left harg dsf).trans_eq (Nat.mul_pow _ _ _)
    have hterm := Nat.mul_le_mul_left (q.2.length + 1) hpow
    set K := (2 * B + 4) ^ dsf + 8
    set P := (encPair encP (encList encA) q).length
    set T := (q.2.length + 1) *
      ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ dsf
    have hKP : 5 * P ≤ K * P :=
      Nat.mul_le_mul_right P ((by decide : 5 ≤ 8).trans (Nat.le_add_left 8 _))
    have hKT : (2 * B + 4) ^ dsf * T ≤ K * T := Nat.mul_le_mul_right T (by dsimp [K]; omega)
    have hK1 : 2 ≤ K := (by decide : 2 ≤ 8).trans (Nat.le_add_left 8 _)
    have hdist : K * (P + T + 1) = K * P + K * T + K := by ring
    have hterm' : (q.2.length + 1) * ((2 * B + 4) ^ dsf *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ dsf) =
        (2 * B + 4) ^ dsf * T := by dsimp [T]; ring
    omega

/-! ### Fixed-stride extraction (`stride`) and transposition (`deinterleave`) -/

/-- Extract the `r`-th element of each contiguous chunk of length `B`. -/
def stride {α : Type} (B r : ℕ) (L : List α) : List α :=
  chunkEmit B (fun q : Unit × List α => (q.2.drop r).take 1) () L

/-- Prefix of `deinterleave B` collecting strides `0, ..., m - 1`. -/
private def deinterleavePrefix {α : Type} (B m : ℕ) (L : List α) : List α :=
  (List.range m).flatMap fun r => stride B r L

/-- Transpose a list of contiguous chunks of size `B` so that the intra-chunk index becomes the
outermost (MSB) index. -/
def deinterleave {α : Type} (B : ℕ) (L : List α) : List α :=
  deinterleavePrefix B B L

private theorem take_one_drop_eq_getElem?_toList {α : Type} (l : List α) (r : ℕ) :
    (l.drop r).take 1 = (l[r]?).toList := by
  induction l generalizing r with
  | nil => simp
  | cons a xs ih =>
    cases r with
    | zero => simp
    | succ r => simpa using ih r

/-- Exact action of `deinterleave` on a nested map `outer.flatMap (fun u => Q.map (g u))`. -/
theorem deinterleave_flatMap_map {α β γ : Type} {Q : List β} (hQ : 0 < Q.length)
    (outer : List γ) (g : γ → β → α) :
    deinterleave Q.length (outer.flatMap fun u => Q.map (g u)) =
      Q.flatMap fun y => outer.map fun u => g u y := by
  unfold deinterleave deinterleavePrefix
  have hstep : ∀ (r : ℕ) (hr : r < Q.length),
      stride Q.length r (outer.flatMap fun u => Q.map (g u)) =
        outer.map fun u => g u Q[r] := by
    intro r hr
    unfold stride
    rw [chunkEmit_flatMap_eq hQ _ () outer (fun u => Q.map (g u)) (fun u _ => by simp)]
    have hfn : (fun u => ((Q.map (g u)).drop r).take 1) = fun u => [g u Q[r]] := by
      funext u
      rw [take_one_drop_eq_getElem?_toList, List.getElem?_map, List.getElem?_eq_getElem hr]
      rfl
    rw [hfn]
    induction outer with
    | nil => rfl
    | cons a xs ih => simp [ih]
  have hr_eq : ∀ (k : ℕ) (hk : k ≤ Q.length),
      ((List.range k).flatMap fun r => stride Q.length r (outer.flatMap fun u => Q.map (g u))) =
        (Q.take k).flatMap fun y => outer.map fun u => g u y := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega),
        List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton]
      congr 1
      exact hstep k (by omega)
  simpa using hr_eq Q.length le_rfl

private theorem stride_length_and_mem {α : Type} (B r : ℕ) (L : List α) :
    (stride B r L).length ≤ L.length ∧ ∀ a ∈ stride B r L, a ∈ L := by
  have haux : ∀ (xs buf : List α), xs ⊆ L → (∀ a ∈ buf, a ∈ L) →
      let out := streamFoldEmit (chunkNext B)
        (chunkEmitFn B (fun q : Unit × List α => (q.2.drop r).take 1)) ((), buf) xs
      out.length ≤ xs.length ∧ ∀ a ∈ out, a ∈ L := by
    intro xs
    induction xs with
    | nil => intro buf _ _; simp
    | cons a xs ih =>
      intro buf hsub hbuf
      simp only [streamFoldEmit_cons, chunkEmitFn, chunkNext]
      have hsub' : xs ⊆ L := fun z hz => hsub (List.mem_cons_of_mem _ hz)
      have haL : a ∈ L := hsub List.mem_cons_self
      split_ifs with hge
      · obtain ⟨hl, hm⟩ := ih [] hsub' (fun _ h => absurd h List.not_mem_nil)
        have he_len : (((buf ++ [a]).drop r).take 1).length ≤ 1 := by simp
        have he_mem : ∀ z ∈ ((buf ++ [a]).drop r).take 1, z ∈ L := fun z hz => by
          have hz1 := List.mem_of_mem_drop (List.mem_of_mem_take hz)
          rcases List.mem_append.mp hz1 with h1 | h2
          · exact hbuf z h1
          · rw [List.mem_singleton.mp h2]; exact haL
        refine ⟨by rw [List.length_append, List.length_cons]; omega, fun z hz => ?_⟩
        rcases List.mem_append.mp hz with h1 | h2
        · exact he_mem z h1
        · exact hm z h2
      · obtain ⟨hl, hm⟩ := ih (buf ++ [a]) hsub' (fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact hbuf z h1
          · rw [List.mem_singleton.mp h2]; exact haL)
        refine ⟨by simp; omega, by simpa using hm⟩
  exact haux L [] (fun _ h => h) (fun _ h => absurd h List.not_mem_nil)

private theorem computableInO_stride {α : Type} {encA : α ↪ List Bool}
    {B : ℕ} (hB : 0 < B) (r : ℕ) :
    ∃ d, ComputableInO (stride B r) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hcb : ComputableInPolyTime (fun q : Unit × List α => (q.2.drop r).take 1)
      (encPair encUnit (encList encA)) (encList encA) :=
    listTakeWithInput (listDropWithInput (snd encUnit (encList encA)) (const r)) (const 1)
  obtain ⟨d, hch⟩ := computableInO_chunkEmit (encA := encA) (encP := encUnit) (encB := encA) hB hcb
  have hwrap : ComputableInO (fun L : List α => ((), L))
      (encList encA) (encPair encUnit (encList encA))
      (fun L => (encList encA L).length) (fun L => (encList encA L).length) := by
    have hp := (ComputableInO.const (encIn := encList encA) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encA))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  refine ⟨d, ((hch.comp hwrap).of_enc_eq fun _ => rfl).mono 4 (fun L => ?_) (fun L => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
    dsimp only [Prod.snd]
    omega

private theorem deinterleavePrefix_bounds {α : Type} (B m : ℕ) (L : List α) :
    (deinterleavePrefix B m L).length ≤ m * L.length ∧
    ∀ a ∈ deinterleavePrefix B m L, a ∈ L := by
  induction m with
  | zero => simp [deinterleavePrefix]
  | succ m ih =>
    have hstep : deinterleavePrefix B (m + 1) L = deinterleavePrefix B m L ++ stride B m L := by
      simp [deinterleavePrefix, List.range_succ]
    rw [hstep]
    obtain ⟨hl, hm⟩ := stride_length_and_mem B m L
    refine ⟨?_, fun a ha => ?_⟩
    · rw [List.length_append, Nat.add_mul, one_mul]; omega
    · rcases List.mem_append.mp ha with h1 | h2
      · exact ih.2 a h1
      · exact hm a h2

private theorem computableInO_deinterleavePrefix {α : Type} {encA : α ↪ List Bool}
    {B : ℕ} (hB : 0 < B) (m : ℕ) :
    ∃ d, ComputableInO (deinterleavePrefix B m) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) := by
  induction m with
  | zero =>
    refine ⟨1, ((ComputableInO.const (encIn := encList encA) (encMid := encList encA)
      ([] : List α)).of_enc_eq fun _ => by simp [deinterleavePrefix]).mono 2
      (fun _ => by omega) (fun _ => by omega)⟩
  | succ m ih =>
    obtain ⟨d1, h1⟩ := ih
    obtain ⟨d2, h2⟩ := computableInO_stride (encA := encA) hB m
    have happ := ComputableInO.listAppend' h1 h2
    let d := max (max d1 d2) 1
    refine ⟨d, (happ.of_enc_eq fun L => by
      simp [deinterleavePrefix, List.range_succ]).mono (2 * m + 16)
      (fun L => ?_) (fun L => ?_)⟩
    all_goals
      set A := (encList encA L).length
      set M := listMax (fun a => (encA a).length) L
      have hM1 : 1 ≤ M + 1 := Nat.succ_pos _
      have hp1 : (M + 1) ^ d1 ≤ (M + 1) ^ d := Nat.pow_le_pow_right hM1 (by omega)
      have hp2 : (M + 1) ^ d2 ≤ (M + 1) ^ d := Nat.pow_le_pow_right hM1 (by omega)
      have hlin : M + 1 ≤ (M + 1) ^ d := Nat.le_self_pow (by omega) _
      have ht1 : (L.length + 1) * (M + 1) ^ d1 ≤ (L.length + 1) * (M + 1) ^ d :=
        Nat.mul_le_mul_left _ hp1
      have ht2 : (L.length + 1) * (M + 1) ^ d2 ≤ (L.length + 1) * (M + 1) ^ d :=
        Nat.mul_le_mul_left _ hp2
      obtain ⟨hpl, hpm⟩ := deinterleavePrefix_bounds B m L
      obtain ⟨hsl, hsm⟩ := stride_length_and_mem B m L
      have henc_p : (encList encA (deinterleavePrefix B m L)).length ≤
          2 * m * ((L.length + 1) * (M + 1) ^ d) := by
        have hlen := length_encList_le encA (deinterleavePrefix B m L) (b := M) fun a ha =>
          le_listMax (f := fun a => (encA a).length) (hpm a ha)
        have h2M : 2 * M + 1 ≤ 2 * (M + 1) ^ d := by omega
        calc _ ≤ (m * L.length) * (2 * (M + 1) ^ d) := hlen.trans (Nat.mul_le_mul hpl h2M)
          _ ≤ (m * (L.length + 1)) * (2 * (M + 1) ^ d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m (Nat.le_succ _))
          _ = 2 * m * ((L.length + 1) * (M + 1) ^ d) := by ring
      have henc_s : (encList encA (stride B m L)).length ≤
          2 * ((L.length + 1) * (M + 1) ^ d) := by
        have hlen := length_encList_le encA (stride B m L) (b := M) fun a ha =>
          le_listMax (f := fun a => (encA a).length) (hsm a ha)
        have h2M : 2 * M + 1 ≤ 2 * (M + 1) ^ d := by omega
        calc _ ≤ L.length * (2 * (M + 1) ^ d) := hlen.trans (Nat.mul_le_mul hsl h2M)
          _ ≤ (L.length + 1) * (2 * (M + 1) ^ d) := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ = 2 * ((L.length + 1) * (M + 1) ^ d) := by ring
      set T := (L.length + 1) * (M + 1) ^ d
      set K := 2 * m + 16
      have hKA : 2 * A ≤ K * A := Nat.mul_le_mul_right A (by dsimp [K]; omega)
      have hKT : (2 * m + 4) * T ≤ K * T := Nat.mul_le_mul_right T (by dsimp [K]; omega)
      have hexp : (2 * m + 4) * T = 2 * m * T + 4 * T := by ring
      have hdist : K * (A + T + 1) = K * A + K * T + K := by ring
      omega

/-- Fixed-block `deinterleave B` is computable in linear pass count times polynomial in the
maximum element encoding length for every fixed `B > 0`. -/
theorem computableInO_deinterleave {α : Type} {encA : α ↪ List Bool}
    {B : ℕ} (hB : 0 < B) :
    ∃ d, ComputableInO (deinterleave B) (encList encA) (encList encA)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ d) :=
  computableInO_deinterleavePrefix hB B

/-! ### Cartesian products (`cartProdR`) and nonempty block patterns (`nonemptyPatterns`) -/

/-- Right-innermost Cartesian product of a list of factor lists. -/
def cartProdR {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | P :: Ps => P.flatMap fun x => (cartProdR Ps).map (x :: ·)

@[simp] theorem cartProdR_nil {α : Type} : cartProdR ([] : List (List α)) = [[]] := by rfl

@[simp] theorem cartProdR_cons {α : Type} (P : List α) (Ps : List (List α)) :
    cartProdR (P :: Ps) = P.flatMap fun x => (cartProdR Ps).map (x :: ·) := by rfl

/-- Appending a rightmost factor `Q` corresponds to extending every tuple in `cartProdR Ps` on the
right by elements of `Q`. -/
theorem cartProdR_append_singleton {α : Type} (Ps : List (List α)) (Q : List α) :
    cartProdR (Ps ++ [Q]) = (cartProdR Ps).flatMap fun u => Q.map fun y => u ++ [y] := by
  induction Ps with
  | nil =>
    simp only [List.nil_append, cartProdR_cons, cartProdR_nil, List.map_cons, List.map_nil,
      List.flatMap_cons, List.nil_append, List.flatMap_nil, List.append_nil]
    induction Q with
    | nil => rfl
    | cons a xs ih => simp [ih]
  | cons P Ps ih =>
    simp only [List.cons_append, cartProdR_cons, ih, List.map_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun x _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun u _ => ?_
    rw [List.map_map]; rfl

/-- Length of `cartProdR Ps` is the product of factor lengths. -/
theorem length_cartProdR {α : Type} (Ps : List (List α)) :
    (cartProdR Ps).length = (Ps.map List.length).prod := by
  induction Ps with
  | nil => simp [cartProdR]
  | cons P Ps ih =>
    simp only [cartProdR_cons, List.map_cons, List.prod_cons, List.length_flatMap,
      List.length_map, ih]
    rw [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Membership characterization for `cartProdR`. -/
theorem mem_cartProdR_iff {α : Type} {Ps : List (List α)} {w : List α} :
    w ∈ cartProdR Ps ↔
      ∃ h : w.length = Ps.length, ∀ (i : ℕ) (hi : i < Ps.length), w[i]'(h ▸ hi) ∈ Ps[i] := by
  induction Ps generalizing w with
  | nil =>
    simp only [cartProdR_nil, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | cons P Ps ih =>
    simp only [cartProdR_cons, List.mem_flatMap, List.mem_map, List.length_cons]
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      obtain ⟨hu_len, hu_mem⟩ := ih.mp hu
      refine ⟨by simp [hu_len], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hu_mem i (by omega)
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons x u =>
        refine ⟨x, by simpa using hmem 0 (Nat.succ_pos _), u, ih.mpr ⟨by simp at hlen; omega,
          fun i hi => by simpa using hmem (i + 1) (Nat.succ_lt_succ hi)⟩, rfl⟩

/-- `cartProdR Ps` is duplicate-free when every factor list is duplicate-free. -/
theorem nodup_cartProdR {α : Type} {Ps : List (List α)} (hnd : ∀ P ∈ Ps, P.Nodup) :
    (cartProdR Ps).Nodup := by
  induction Ps with
  | nil => simp [cartProdR]
  | cons P Ps ih =>
    rw [cartProdR_cons, List.nodup_flatMap]
    refine ⟨fun x _ => (ih fun Q hQ => hnd Q (List.mem_cons_of_mem _ hQ)).map
      (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (hnd P List.mem_cons_self).imp fun hne w hw1 hw2 => by
      rcases List.mem_map.mp hw1 with ⟨u1, _, rfl⟩
      rcases List.mem_map.mp hw2 with ⟨u2, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Exact rotation of a `cartProdR` table via `chunkEmit` followed by `deinterleave`. -/
theorem deinterleave_chunkEmit_cartProdR {α β π : Type} {Ps : List (List β)} {Q : List β}
    (hQ : 0 < Q.length) (p : π) (f : π × List α → List α)
    (g : List β → α) (g' : List β → α)
    (hf : ∀ u ∈ cartProdR Ps,
      f (p, Q.map fun y => g (u ++ [y])) = Q.map fun y => g' (y :: u)) :
    deinterleave Q.length (chunkEmit Q.length f p ((cartProdR (Ps ++ [Q])).map g)) =
      (cartProdR (Q :: Ps)).map g' := by
  rw [cartProdR_append_singleton, List.map_flatMap]
  have h1 : (cartProdR Ps).flatMap (fun u => (Q.map fun y => u ++ [y]).map g) =
      (cartProdR Ps).flatMap (fun u => Q.map fun y => g (u ++ [y])) := by
    refine List.flatMap_congr fun u _ => ?_
    rw [List.map_map]; rfl
  rw [h1, chunkEmit_flatMap_eq hQ f p (cartProdR Ps) (fun u => Q.map fun y => g (u ++ [y]))
    (fun u _ => by simp)]
  have h2 : (cartProdR Ps).flatMap (fun u => f (p, Q.map fun y => g (u ++ [y]))) =
      (cartProdR Ps).flatMap (fun u => Q.map fun y => g' (y :: u)) :=
    List.flatMap_congr hf
  rw [h2, deinterleave_flatMap_map hQ (cartProdR Ps) (fun u y => g' (y :: u)), cartProdR_cons,
    List.map_flatMap]
  refine List.flatMap_congr fun y _ => ?_
  rw [List.map_map]; rfl

/-- All `2 ^ d - 1` nonempty bitvectors of length `d`. -/
def nonemptyPatterns (d : ℕ) : List (List Bool) :=
  (lexBounded d d).filter fun bs => bs.any id

/-- Membership characterization of `nonemptyPatterns d`. -/
theorem mem_nonemptyPatterns_iff {d : ℕ} {bs : List Bool} :
    bs ∈ nonemptyPatterns d ↔ bs.length = d ∧ bs ≠ List.replicate d false := by
  simp only [nonemptyPatterns, List.mem_filter, mem_lexBounded_iff, List.any_eq_true, id_eq]
  constructor
  · rintro ⟨⟨hlen, _⟩, ⟨b, hb, rfl⟩⟩
    refine ⟨hlen, fun heq => ?_⟩
    rw [heq] at hb
    exact absurd (List.eq_of_mem_replicate hb) (by decide)
  · rintro ⟨hlen, hne⟩
    have hwt : bitWeight bs ≤ d := by
      rw [bitWeight_eq_card_setOfBits hlen]
      simpa using (setOfBits d bs).card_le_univ
    refine ⟨⟨hlen, hwt⟩, ?_⟩
    by_contra hall
    push Not at hall
    apply hne
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    rw [List.getElem_replicate]
    have hbi := hall bs[i] (List.getElem_mem hi₁)
    cases h : bs[i]
    · rfl
    · exact absurd h hbi

/-- `nonemptyPatterns d` is duplicate-free. -/
theorem nodup_nonemptyPatterns (d : ℕ) : (nonemptyPatterns d).Nodup :=
  (nodup_lexBounded d d).filter _

/-- Exact cardinality `(nonemptyPatterns d).length = 2 ^ d - 1`. -/
theorem length_nonemptyPatterns (d : ℕ) : (nonemptyPatterns d).length = 2 ^ d - 1 := by
  have hzero_mem : List.replicate d false ∈ lexBounded d d := by
    rw [mem_lexBounded_iff]
    refine ⟨List.length_replicate, ?_⟩
    have : bitWeight (List.replicate d false) = 0 := by
      induction d with
      | zero => exact bitWeight_nil
      | succ d ih => simp [List.replicate_succ, bitWeight_cons, ih]
    omega
  have hpart : (lexBounded d d).length =
      ((lexBounded d d).filter fun bs => bs.any id).length +
      ((lexBounded d d).filter fun bs => !(bs.any id)).length := by
    have := List.length_eq_length_filter_add (l := lexBounded d d) (f := fun bs => bs.any id)
    omega
  have hneg : ((lexBounded d d).filter fun bs => !(bs.any id)) = [List.replicate d false] := by
    have hnd := (nodup_lexBounded d d).filter (fun bs => !(bs.any id))
    have hmem : ∀ bs, bs ∈ ((lexBounded d d).filter fun bs => !(bs.any id)) ↔
        bs = List.replicate d false := by
      intro bs
      simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, id_eq]
      constructor
      · rintro ⟨hbs, hfalse⟩
        have hlen := (mem_lexBounded_iff.mp hbs).1
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ => ?_
        rw [List.getElem_replicate]
        have := hfalse bs[i] (List.getElem_mem hi₁)
        cases h : bs[i]
        · rfl
        · exact absurd h this
      · rintro rfl
        exact ⟨hzero_mem, fun b hb => by rw [List.eq_of_mem_replicate hb]; decide⟩
    cases hL : ((lexBounded d d).filter fun bs => !(bs.any id)) with
    | nil => exact absurd ((hmem _).mpr rfl) (by rw [hL]; simp)
    | cons a rest =>
      have ha : a = List.replicate d false := (hmem a).mp (by rw [hL]; exact List.mem_cons_self)
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hb : b = List.replicate d false := (hmem b).mp (by rw [hL]; simp)
        subst hb
        rw [hL] at hnd
        simp at hnd
  have hlex : (lexBounded d d).length = 2 ^ d := by
    rw [length_lexBounded, Nat.sum_range_choose]
  rw [hneg, List.length_singleton] at hpart
  dsimp only [nonemptyPatterns]
  omega

/-- Every bitvector in `nonemptyPatterns d` has length `d`. -/
theorem length_of_mem_nonemptyPatterns {d : ℕ} {bs : List Bool}
    (hbs : bs ∈ nonemptyPatterns d) : bs.length = d :=
  (mem_nonemptyPatterns_iff.mp hbs).1

end Papers.arxiv_2607_27159
