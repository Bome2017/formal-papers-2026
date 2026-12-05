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

public import Papers.arxiv_2607_27159.DegenWalk

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Case 2 (`k ^ w` Coloring Enumerator + Zamir) for `Lemma lem:degen` (`main.tex:282-283`)

This module implements Base Case 2 of `Lemma lem:degen`: enumerating all `k ^ |W|` colorings of
the assigned vertices `W`, building the residual `k`-list-coloring instance on `U = V \ W`, and
invoking Zamir's algorithm `alg_z`, together with soundness, completeness, and multi-tape TM
complexity certificates.

## Main definitions

* `Papers.arxiv_2607_27159.decodeBaseK`, `Papers.arxiv_2607_27159.encodeBaseK`:
  little-endian base-`k` encoding and decoding of colorings on `W`.
* `Papers.arxiv_2607_27159.base2CheckAssign`, `Papers.arxiv_2607_27159.degenBase2Step`,
  `Papers.arxiv_2607_27159.degenBase2`: Base Case 2 algorithm.

## Main results

* `Papers.arxiv_2607_27159.degenBase2_sound`, `Papers.arxiv_2607_27159.degenBase2_complete`,
  `Papers.arxiv_2607_27159.computableInO_degenBase2`: soundness, completeness, and multi-tape TM
  complexity of Base Case 2.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Base Case 2: `k ^ w` coloring enumerator + Zamir's algorithm -/

/-- Decode a base-`k` integer `idx` into `w` color digits in `0 .. k - 1` (for `1 ≤ k`). -/
def decodeBaseK (k w idx : ℕ) : List ℕ :=
  ((List.range w).foldl
    (fun (st : List ℕ × ℕ) _ => (st.1 ++ [min k (st.2 % k)], st.2 / k))
    ([], idx)).1

/-- Encode a list of digits `< k` in base `k` (little-endian). -/
def encodeBaseK (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + k * encodeBaseK k cs

/-- Equation lemma for `encodeBaseK` on `c :: cs`. -/
theorem encodeBaseK_cons (k c : ℕ) (cs : List ℕ) :
    encodeBaseK k (c :: cs) = c + k * encodeBaseK k cs := by
  simp [encodeBaseK]

theorem encodeBaseK_lt {k : ℕ} (hk : 1 ≤ k) :
    ∀ cs : List ℕ, (∀ c ∈ cs, c < k) → encodeBaseK k cs < k ^ cs.length
  | [], _ => by simp [encodeBaseK]
  | c :: cs, hcs => by
    have hc : c < k := hcs c (List.mem_cons_self ..)
    have hih := encodeBaseK_lt hk cs fun x hx => hcs x (List.mem_cons_of_mem c hx)
    simp only [encodeBaseK, List.length_cons, pow_succ']
    nlinarith

theorem decodeBaseK_props {k : ℕ} (hk : 1 ≤ k) (w idx : ℕ) :
    (decodeBaseK k w idx).length = w ∧ ∀ c ∈ decodeBaseK k w idx, c < k := by
  dsimp only [decodeBaseK]
  have hgen : ∀ (l : List ℕ) (acc : List ℕ) (x : ℕ), (∀ c ∈ acc, c < k) →
      let res := l.foldl
        (fun (st : List ℕ × ℕ) _ => (st.1 ++ [min k (st.2 % k)], st.2 / k)) (acc, x)
      res.1.length = acc.length + l.length ∧ ∀ c ∈ res.1, c < k := by
    intro l; induction l with
    | nil => intro acc x hacc; exact ⟨by simp, hacc⟩
    | cons a l ih =>
      intro acc x hacc; rw [List.foldl_cons]
      have hmod : min k (x % k) < k := by
        have hlt : x % k < k := Nat.mod_lt x (by omega)
        rw [Nat.min_eq_right hlt.le]; exact hlt
      have hacc' : ∀ c ∈ acc ++ [min k (x % k)], c < k := fun c hc => by
        rcases List.mem_append.mp hc with h | h
        · exact hacc c h
        · rw [List.mem_singleton.mp h]; exact hmod
      obtain ⟨hl, hm⟩ := ih _ _ hacc'
      exact ⟨by simp at hl ⊢; omega, hm⟩
  simpa using hgen (List.range w) [] idx fun _ h => absurd h List.not_mem_nil

theorem decodeBaseK_encodeBaseK {k : ℕ} (hk : 1 ≤ k) (cs : List ℕ) (hcs : ∀ c ∈ cs, c < k) :
    decodeBaseK k cs.length (encodeBaseK k cs) = cs := by
  dsimp only [decodeBaseK]
  have hgen : ∀ (ds acc : List ℕ), (∀ c ∈ ds, c < k) →
      ((List.range ds.length).foldl
        (fun (st : List ℕ × ℕ) _ => (st.1 ++ [min k (st.2 % k)], st.2 / k))
        (acc, encodeBaseK k ds)).1 = acc ++ ds := by
    intro ds; induction ds with
    | nil => intro acc _; simp
    | cons c ds ih =>
      intro acc hds
      have hc : c < k := hds c (List.mem_cons_self ..)
      have hmod : (c + k * encodeBaseK k ds) % k = c := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      have hdiv : (c + k * encodeBaseK k ds) / k = encodeBaseK k ds := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [encodeBaseK, hmod, hdiv, Nat.min_eq_right hc.le]
      have hfn : (List.range ds.length).foldl
          (fun (st : List ℕ × ℕ) (_ : ℕ) => (st.1 ++ [min k (st.2 % k)], st.2 / k))
          (acc ++ [c], encodeBaseK k ds) =
          (List.range ds.length).foldl
          (fun (st : List ℕ × ℕ) (_ : ℕ) => (st.1 ++ [min k (st.2 % k)], st.2 / k))
          (acc ++ [c], encodeBaseK k ds) := rfl
      rw [ih (acc ++ [c]) fun x hx => hds x (List.mem_cons_of_mem c hx)]
      simp
  simpa using hgen cs [] hcs

theorem computableInPolyTime_decodeBaseK (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => decodeBaseK k p.1 p.2)
      (encPair encUnary encNat) (encList encUnary) := by
  let encIn := encPair encUnary encNat
  let encSt := encPair (encList encUnary) encNat
  let stepFn (_ : Unit) (st : List ℕ × ℕ) (_ : ℕ) : List ℕ × ℕ :=
    (st.1 ++ [min k (st.2 % k)], st.2 / k)
  have hstep : ComputableInPolyTime
      (fun q : (Unit × (List ℕ × ℕ)) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit encSt) encUnary) encSt := by
    let encQ := encPair (encPair encUnit encSt) encUnary
    have hL : ComputableInPolyTime _ encQ (encList encUnary) :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hx : ComputableInPolyTime _ encQ encNat :=
      (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hdig := binary_min_unary' (const k) (binary_mod' hx (const k))
    have hL' := (listAppend encUnary).comp (hL.prod (hdig.cons' (const [])))
    have hx' := binary_div' hx (const k)
    exact (hL'.prod hx').of_enc_eq fun _ => rfl
  have hinv : ∀ (l : List ℕ) (acc : List ℕ) (x : ℕ), (∀ c ∈ acc, c ≤ k) →
      let res := l.foldl (stepFn ()) (acc, x)
      res.1.length = acc.length + l.length ∧ (∀ c ∈ res.1, c ≤ k) ∧ res.2 ≤ x := by
    intro l; induction l with
    | nil => intro acc x h; exact ⟨by simp, h, le_rfl⟩
    | cons a l ih =>
      intro acc x h; rw [List.foldl_cons]
      have h' : ∀ c ∈ acc ++ [min k (x % k)], c ≤ k := fun c hc => by
        rcases List.mem_append.mp hc with h1 | h1
        · exact h c h1
        · rw [List.mem_singleton.mp h1]; exact Nat.min_le_left _ _
      obtain ⟨hl, hm, hd⟩ := ih _ _ h'
      refine ⟨?_, hm, hd.trans (Nat.div_le_self x k)⟩
      dsimp only [stepFn] at hl ⊢
      rw [List.length_append, List.length_singleton] at hl
      rw [List.length_cons]
      omega
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encUnit)
    (encB := encSt) (step := stepFn)
    (const ()) (unary_range' (fst encUnary encNat)) ((const []).prod (snd encUnary encNat)) hstep
    (B := fun p => 2 * (p.1 * (2 * k + 1)) + (encNat p.2).length + 4)
    (PolyBounded.of_forall_le (4 * k + 8) 1 fun p => by
      have h1 : p.1 ≤ (encIn p).length := by
        dsimp only [encIn]; rw [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h2 : (encNat p.2).length ≤ (encIn p).length := by
        dsimp only [encIn]; rw [length_encPair]; omega
      simp only [pow_one]
      nlinarith)
    (fun p i _ => by
      obtain ⟨hl, hm, hd⟩ := hinv ((List.range p.1).take i) [] p.2
        fun _ h => absurd h List.not_mem_nil
      rw [length_encPair]
      have hlen_l : (((List.range p.1).take i).foldl (stepFn ()) ([], p.2)).1.length ≤ p.1 := by
        rw [hl, List.length_nil, zero_add, List.length_take, List.length_range]
        exact Nat.min_le_right _ _
      have henc1 :
          (encList encUnary (((List.range p.1).take i).foldl (stepFn ()) ([], p.2)).1).length ≤
          p.1 * (2 * k + 1) := by
        have h := length_encList_le encUnary _ (b := k) fun c hc => by
          rw [encUnary_apply, List.length_replicate]; exact hm c hc
        exact h.trans (Nat.mul_le_mul_right _ hlen_l)
      have henc2 : (encNat (((List.range p.1).take i).foldl (stepFn ()) ([], p.2)).2).length ≤
          (encNat p.2).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hd
      omega)
  exact ((fst (encList encUnary) encNat).comp hfold).of_enc_eq fun _ => rfl

/-- Given a partial coloring `col_W` of `W_verts`, verify that it is proper on `G[W_verts]` and
construct the residual `k`-list-coloring instance on `U_verts`. -/
def base2CheckAssign (k : ℕ) (G : AdjGraph) (W_verts U_verts col_W : List ℕ) :
    Bool × ListColorInstance :=
  let valid := (List.range W_verts.length).all fun i =>
    (List.range W_verts.length).all fun j =>
      !(adjBit G (W_verts.getD i 0) (W_verts.getD j 0) &&
        (col_W.getD i 0 == col_W.getD j 0))
  let lists_U := U_verts.map fun u =>
    (List.range k).map fun col =>
      !(List.range W_verts.length).any fun i =>
        adjBit G u (W_verts.getD i 0) && (col_W.getD i 0 == col)
  (valid, ⟨induceAdjGraph G U_verts, lists_U⟩)

theorem base2CheckAssign_wf (k : ℕ) (G : AdjGraph) (W_verts U_verts col_W : List ℕ) :
    let inst := (base2CheckAssign k G W_verts U_verts col_W).2
    inst.G = induceAdjGraph G U_verts ∧
    inst.lists.length = inst.G.n ∧
    ∀ l ∈ inst.lists, l.length = k := by
  refine ⟨rfl, by simp [base2CheckAssign], fun l hl => ?_⟩
  dsimp only [base2CheckAssign] at hl
  rw [List.mem_map] at hl
  rcases hl with ⟨_, _, rfl⟩
  simp

theorem computableInPolyTime_base2CheckAssign (k : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ =>
        base2CheckAssign k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary)))
        (encList encUnary))
      (encPair encBool encListColorInstance) := by
  let enc := encPair (encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary)))
    (encList encUnary)
  have hG : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ => p.1.1)
      enc AdjGraph.encAdjGraph := (fst _ _).comp (fst _ _)
  have hWv : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ => p.1.2.1)
      enc (encList encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hUv : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ => p.1.2.2)
      enc (encList encUnary) := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hcol : ComputableInPolyTime (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ => p.2)
      enc (encList encUnary) := snd _ _
  have hwlen := (ComputableInPolyTime.length (enc := encUnary)).comp hWv
  let innerV (p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ) (i : ℕ) : Bool :=
    (List.range p.1.2.1.length).all fun j =>
      !(adjBit p.1.1 (p.1.2.1.getD i 0) (p.1.2.1.getD j 0) &&
        (p.2.getD i 0 == p.2.getD j 0))
  have hinner_v : ComputableInPolyTime
      (fun q : ((AdjGraph × (List ℕ × List ℕ)) × List ℕ) × ℕ => innerV q.1 q.2)
      (encPair enc encUnary) encBool :=
    allWithInput (unary_range' (hwlen.comp (fst _ _)))
      (bool_not.comp (bool_and'
        (computableInPolyTime_adjBit.comp
          ((hG.comp ((fst _ _).comp (fst _ _))).prod
            ((listGetDWithInput (hWv.comp ((fst _ _).comp (fst _ _)))
              ((snd _ _).comp (fst _ _)) 0).prod
             (listGetDWithInput (hWv.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0))))
        (unary_beq
          (listGetDWithInput (hcol.comp ((fst _ _).comp (fst _ _)))
            ((snd _ _).comp (fst _ _)) 0)
          (listGetDWithInput (hcol.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0))))
  have hvalid := allWithInput (unary_range' hwlen) hinner_v
  have hcell_u : ComputableInPolyTime
      (fun r : (((AdjGraph × (List ℕ × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        !(List.range r.1.1.1.2.1.length).any fun i =>
          adjBit r.1.1.1.1 r.1.2 (r.1.1.1.2.1.getD i 0) && (r.1.1.2.getD i 0 == r.2))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    bool_not.comp (anyWithInput (unary_range' (hwlen.comp ((fst _ _).comp (fst _ _))))
      (bool_and'
        (computableInPolyTime_adjBit.comp
          ((hG.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
            (((snd _ _).comp ((fst _ _).comp (fst _ _))).prod
              (listGetDWithInput (hWv.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
                (snd _ _) 0))))
        (unary_beq
          (listGetDWithInput (hcol.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
            (snd _ _) 0)
          ((snd _ _).comp (fst _ _)))))
  let rowU (p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ) (u : ℕ) : List Bool :=
    (List.range k).map fun col =>
      !(List.range p.1.2.1.length).any fun i =>
        adjBit p.1.1 u (p.1.2.1.getD i 0) && (p.2.getD i 0 == col)
  have hrow_u : ComputableInPolyTime
      (fun q : ((AdjGraph × (List ℕ × List ℕ)) × List ℕ) × ℕ => rowU q.1 q.2)
      (encPair enc encUnary) encBits :=
    mapToBitsWithInput (const (List.range k)) hcell_u
  have hlists := mapWithInput hUv hrow_u
  have hHU := computableInPolyTime_induceAdjGraph_pub.comp (hG.prod hUv)
  have hinst : ComputableInPolyTime
      (fun p : (AdjGraph × (List ℕ × List ℕ)) × List ℕ =>
        (base2CheckAssign k p.1.1 p.1.2.1 p.1.2.2 p.2).2) enc encListColorInstance :=
    (hHU.prod hlists).of_enc_eq fun p => by rw [encListColorInstance_apply]; rfl
  exact (hvalid.prod hinst).of_enc_eq fun _ => rfl

/-- One iteration step of Base Case 2 (`k ^ w` loop calling `alg_z`). -/
def degenBase2Step (k : ℕ) (alg_z : ListColorInstance → Bool)
    (st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool)) :
    (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) :=
  let G := st.1.1
  let W_verts := st.1.2.1
  let U_verts := st.1.2.2
  let idx := st.2.1
  let found := st.2.2
  if found then (st.1, (idx + 1, true))
  else
    let col_W := decodeBaseK k W_verts.length idx
    let res := base2CheckAssign k G W_verts U_verts col_W
    let hit := if res.1 then alg_z res.2 else false
    (st.1, (idx + 1, hit))

/-- Base Case 2 of `Lemma lem:degen` (`main.tex:282-283`): enumerate all `k ^ |W|` colorings of
`W` and run Zamir's algorithm `alg_z` on the residual list-coloring instance on `U`. -/
def degenBase2 (k : ℕ) (alg_z : ListColorInstance → Bool) (G : AdjGraph)
    (W_sets : List (List Bool)) : Bool :=
  let W_verts := assignedVerts G.n W_sets
  let U_verts := unassignedVerts G.n W_sets
  ((degenBase2Step k alg_z)^[k ^ W_verts.length] ((G, (W_verts, U_verts)), (0, false))).2.2

private theorem degenBase2Step_iter_spec (k : ℕ) (alg_z : ListColorInstance → Bool)
    (ctx : AdjGraph × (List ℕ × List ℕ)) :
    ∀ t : ℕ,
      let res := (degenBase2Step k alg_z)^[t] (ctx, (0, false))
      res.1 = ctx ∧ res.2.1 = t ∧
      (res.2.2 = true ↔ ∃ idx < t,
        let r := base2CheckAssign k ctx.1 ctx.2.1 ctx.2.2 (decodeBaseK k ctx.2.1.length idx)
        r.1 = true ∧ alg_z r.2 = true) := by
  intro t; induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    set st := (degenBase2Step k alg_z)^[t] (ctx, (0, false))
    dsimp only [degenBase2Step]
    rw [h1, h2]
    cases hf : st.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      have hnone : ¬ ∃ idx < t,
          let r := base2CheckAssign k ctx.1 ctx.2.1 ctx.2.2 (decodeBaseK k ctx.2.1.length idx)
          r.1 = true ∧ alg_z r.2 = true := by
        intro h; rw [h3.mpr h] at hf; exact absurd hf (by decide)
      constructor
      · intro hhit
        split_ifs at hhit with hval
        exact ⟨t, Nat.lt_succ_self t, hval, hhit⟩
      · rintro ⟨idx, hlt, hv, ha⟩
        have heq : idx = t := by
          by_contra hne
          exact hnone ⟨idx, by omega, hv, ha⟩
        subst heq; simp [hv, ha]
    · simp only [↓reduceIte, true_and, true_iff]
      obtain ⟨idx, hlt, hv, ha⟩ := h3.mp hf
      exact ⟨idx, Nat.lt_succ_of_lt hlt, hv, ha⟩

/-- Unconditional soundness of `degenBase2`: if `alg_z` is sound for `HasListColoringAdj k` and
`degenBase2 k alg_z G W_sets = true`, then `G` is `k`-colorable. -/
theorem degenBase2_sound {k : ℕ} (hk : 1 ≤ k) {alg_z : ListColorInstance → Bool}
    (hsound : ∀ inst, alg_z inst = true → HasListColoringAdj k inst)
    {G : AdjGraph} {W_sets : List (List Bool)}
    (hacc : degenBase2 k alg_z G W_sets = true) :
    Nonempty (G.toSimpleGraph.Coloring (Fin k)) := by
  dsimp only [degenBase2] at hacc
  obtain ⟨_, _, hiff⟩ := degenBase2Step_iter_spec k alg_z
    (G, (assignedVerts G.n W_sets, unassignedVerts G.n W_sets))
    (k ^ (assignedVerts G.n W_sets).length)
  obtain ⟨idx, _, hval, halg⟩ := hiff.mp hacc
  set Wv := assignedVerts G.n W_sets
  set Uv := unassignedVerts G.n W_sets
  set col_W := decodeBaseK k Wv.length idx
  obtain ⟨hcol_len, hcol_lt⟩ := decodeBaseK_props hk Wv.length idx
  have hlist_col := hasListColoringAdj_iff.mp (hsound _ halg)
  rw [hasListColoring_iff] at hlist_col
  obtain ⟨colU, hcolU⟩ := hlist_col
  dsimp only [base2CheckAssign] at hval hcolU
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at hval
  have hmem_W : ∀ v : Fin G.n, (unassignedMask G.n W_sets).getD v.val false = false →
      ∃ i : Fin Wv.length, Wv[i.val] = v.val := fun v hv => by
    rcases List.mem_iff_getElem.mp (mem_assignedVerts_iff.mpr ⟨v.isLt, hv⟩) with ⟨i, hi, heq⟩
    exact ⟨⟨i, hi⟩, heq⟩
  have hmem_U : ∀ v : Fin G.n, (unassignedMask G.n W_sets).getD v.val false = true →
      ∃ j : Fin Uv.length, Uv[j.val] = v.val := fun v hv => by
    rcases List.mem_iff_getElem.mp (mem_unassignedVerts_iff.mpr ⟨v.isLt, hv⟩) with ⟨j, hj, heq⟩
    exact ⟨⟨j, hj⟩, heq⟩
  classical
  let f : Fin G.n → Fin k := fun v =>
    if h : (unassignedMask G.n W_sets).getD v.val false = true then
      colU ⟨(Classical.choose (hmem_U v h)).val, by simp [base2CheckAssign]⟩
    else
      let i := Classical.choose (hmem_W v (Bool.eq_false_iff.mpr h))
      ⟨col_W.getD i.val 0, by
        have hi : i.val < col_W.length := hcol_len.symm ▸ i.isLt
        rw [List.getD_eq_getElem _ _ hi]
        exact hcol_lt _ (List.getElem_mem hi)⟩
  refine ⟨SimpleGraph.Coloring.mk f fun {u v} hadj heq => ?_⟩
  have hadj_bit : adjBit G u.val v.val = true :=
    (adjBit_eq_true_iff G u.val v.val).mpr ⟨u.isLt, v.isLt, hadj⟩
  dsimp only [f] at heq
  split_ifs at heq with hu hv hv
  · set ju := Classical.choose (hmem_U u hu)
    set jv := Classical.choose (hmem_U v hv)
    have hju : Uv[ju.val] = u.val := Classical.choose_spec (hmem_U u hu)
    have hjv : Uv[jv.val] = v.val := Classical.choose_spec (hmem_U v hv)
    have hadj_U : (induceAdjGraph G Uv).toSimpleGraph.Adj
        ⟨ju.val, by simp [induceAdjGraph_n, ju.isLt]⟩
        ⟨jv.val, by simp [induceAdjGraph_n, jv.isLt]⟩ := by
      rw [induceAdjGraph_adj_iff, List.getD_eq_getElem Uv 0 ju.isLt,
        List.getD_eq_getElem Uv 0 jv.isLt, hju, hjv]
      exact hadj_bit
    exact colU.valid hadj_U heq
  · set ju := Classical.choose (hmem_U u hu)
    set iv := Classical.choose (hmem_W v (Bool.eq_false_iff.mpr hv))
    have hju : Uv[ju.val] = u.val := Classical.choose_spec (hmem_U u hu)
    have hiv : Wv[iv.val] = v.val := Classical.choose_spec (hmem_W v (Bool.eq_false_iff.mpr hv))
    have hju_lt : ju.val < (induceAdjGraph G Uv).n := by simp [induceAdjGraph_n, ju.isLt]
    have hmem_c := mem_colorListOf_iff.mp (hcolU ⟨ju.val, hju_lt⟩)
    change ((Uv.map fun w => (List.range k).map fun col =>
      !(List.range Wv.length).any fun i => adjBit G w (Wv.getD i 0) &&
        (col_W.getD i 0 == col)).getD ju.val []).getD (colU ⟨ju.val, hju_lt⟩).val false = true
      at hmem_c
    have hcol_val : (colU ⟨ju.val, hju_lt⟩).val = col_W.getD iv.val 0 := congrArg Fin.val heq
    rw [hcol_val] at hmem_c
    have hcv_lt : col_W.getD iv.val 0 < k := by
      have hiv' : iv.val < col_W.length := hcol_len.symm ▸ iv.isLt
      rw [List.getD_eq_getElem _ _ hiv']; exact hcol_lt _ (List.getElem_mem hiv')
    have hrow_eq : (Uv.map fun w => (List.range k).map fun col =>
        !(List.range Wv.length).any fun i => adjBit G w (Wv.getD i 0) &&
          (col_W.getD i 0 == col)).getD ju.val [] =
        (List.range k).map fun col =>
          !(List.range Wv.length).any fun i => adjBit G (Uv[ju.val]'ju.isLt) (Wv.getD i 0) &&
            (col_W.getD i 0 == col) := by
      rw [List.getD_eq_getElem _ _ (by simp [ju.isLt]), List.getElem_map]
    rw [hrow_eq,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hcv_lt),
      List.getElem_map, List.getElem_range] at hmem_c
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at hmem_c
    exact hmem_c iv.val iv.isLt
      ⟨by rw [hju, List.getD_eq_getElem Wv 0 iv.isLt, hiv]; exact hadj_bit, rfl⟩
  · set iu := Classical.choose (hmem_W u (Bool.eq_false_iff.mpr hu))
    set jv := Classical.choose (hmem_U v hv)
    have hiu : Wv[iu.val] = u.val := Classical.choose_spec (hmem_W u (Bool.eq_false_iff.mpr hu))
    have hjv : Uv[jv.val] = v.val := Classical.choose_spec (hmem_U v hv)
    have hjv_lt : jv.val < (induceAdjGraph G Uv).n := by simp [induceAdjGraph_n, jv.isLt]
    have hmem_c := mem_colorListOf_iff.mp (hcolU ⟨jv.val, hjv_lt⟩)
    change ((Uv.map fun w => (List.range k).map fun col =>
      !(List.range Wv.length).any fun i => adjBit G w (Wv.getD i 0) &&
        (col_W.getD i 0 == col)).getD jv.val []).getD (colU ⟨jv.val, hjv_lt⟩).val false = true
      at hmem_c
    have hcol_val : (colU ⟨jv.val, hjv_lt⟩).val = col_W.getD iu.val 0 :=
      (congrArg Fin.val heq).symm
    rw [hcol_val] at hmem_c
    have hcu_lt : col_W.getD iu.val 0 < k := by
      have hiu' : iu.val < col_W.length := hcol_len.symm ▸ iu.isLt
      rw [List.getD_eq_getElem _ _ hiu']; exact hcol_lt _ (List.getElem_mem hiu')
    have hrow_eq : (Uv.map fun w => (List.range k).map fun col =>
        !(List.range Wv.length).any fun i => adjBit G w (Wv.getD i 0) &&
          (col_W.getD i 0 == col)).getD jv.val [] =
        (List.range k).map fun col =>
          !(List.range Wv.length).any fun i => adjBit G (Uv[jv.val]'jv.isLt) (Wv.getD i 0) &&
            (col_W.getD i 0 == col) := by
      rw [List.getD_eq_getElem _ _ (by simp [jv.isLt]), List.getElem_map]
    rw [hrow_eq,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hcu_lt),
      List.getElem_map, List.getElem_range] at hmem_c
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at hmem_c
    exact hmem_c iu.val iu.isLt ⟨by
      rw [hjv, List.getD_eq_getElem Wv 0 iu.isLt, hiu, adjBit_symm]; exact hadj_bit, rfl⟩
  · set iu := Classical.choose (hmem_W u (Bool.eq_false_iff.mpr hu))
    set iv := Classical.choose (hmem_W v (Bool.eq_false_iff.mpr hv))
    have hiu : Wv[iu.val] = u.val := Classical.choose_spec (hmem_W u (Bool.eq_false_iff.mpr hu))
    have hiv : Wv[iv.val] = v.val := Classical.choose_spec (hmem_W v (Bool.eq_false_iff.mpr hv))
    rcases hval iu.val iu.isLt iv.val iv.isLt with hno | hne
    · rw [List.getD_eq_getElem Wv 0 iu.isLt, List.getD_eq_getElem Wv 0 iv.isLt, hiu, hiv,
        hadj_bit] at hno
      exact absurd hno (by decide)
    · exact hne (congrArg Fin.val heq)

/-- Completeness of `degenBase2`: if `G` is `k`-colorable, `isDegenBase2 d G W_sets = true`, and
`alg_z` decides `HasListColoringAdj k` on `(1 / 2, d)`-bounded graphs, then `degenBase2` accepts. -/
theorem degenBase2_complete {k d : ℕ} (hk : 1 ≤ k) {alg_z : ListColorInstance → Bool}
    (hcorr : ∀ inst, isFracBounded 2 d inst.G = true →
      (alg_z inst = true ↔ HasListColoringAdj k inst))
    {G : AdjGraph} {W_sets : List (List Bool)}
    (hb2 : isDegenBase2 d G W_sets = true) (col : G.toSimpleGraph.Coloring (Fin k)) :
    degenBase2 k alg_z G W_sets = true := by
  dsimp only [degenBase2]
  set Wv := assignedVerts G.n W_sets
  set Uv := unassignedVerts G.n W_sets
  obtain ⟨_, _, hiff⟩ := degenBase2Step_iter_spec k alg_z (G, (Wv, Uv)) (k ^ Wv.length)
  rw [hiff]
  let cs : List ℕ := Wv.map fun v => if hv : v < G.n then (col ⟨v, hv⟩).val else 0
  have hcs_len : cs.length = Wv.length := by simp [cs]
  have hcs_lt : ∀ c ∈ cs, c < k := fun c hc => by
    rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
    split_ifs with hv
    · exact (col ⟨v, hv⟩).isLt
    · omega
  let idx := encodeBaseK k cs
  have hidx_lt : idx < k ^ Wv.length := hcs_len ▸ encodeBaseK_lt hk cs hcs_lt
  have hdec : decodeBaseK k Wv.length idx = cs := hcs_len ▸ decodeBaseK_encodeBaseK hk cs hcs_lt
  refine ⟨idx, hidx_lt, ?_, ?_⟩
  · rw [hdec]
    dsimp only [base2CheckAssign]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    intro i hi j hj
    by_cases hadj : adjBit G (Wv.getD i 0) (Wv.getD j 0) = true
    · right
      have hgi : Wv.getD i 0 = Wv[i]'hi := List.getD_eq_getElem Wv 0 hi
      have hgj : Wv.getD j 0 = Wv[j]'hj := List.getD_eq_getElem Wv 0 hj
      rw [hgi, hgj] at hadj
      obtain ⟨hvi, hvj, hadjG⟩ := (adjBit_eq_true_iff G _ _).mp hadj
      rw [List.getD_eq_getElem cs 0 (by simp [cs, hi]),
        List.getD_eq_getElem cs 0 (by simp [cs, hj])]
      simp only [cs, List.getElem_map, hvi, hvj, ↓reduceDIte]
      intro heq
      exact col.valid hadjG (Fin.ext heq)
    · exact Or.inl (Bool.eq_false_iff.mpr hadj)
  · rw [hdec]
    have hfb : isFracBounded 2 d (base2CheckAssign k G Wv Uv cs).2.G = true := by
      dsimp only [base2CheckAssign]
      exact (isDegenBase2_eq d G W_sets).symm ▸ hb2
    rw [hcorr _ hfb, hasListColoringAdj_iff, hasListColoring_iff]
    dsimp only [base2CheckAssign]
    have hUv_lt : ∀ j : Fin (induceAdjGraph G Uv).n,
        Uv[j.val]'(by rw [← induceAdjGraph_n G Uv]; exact j.isLt) < G.n :=
      fun j => (mem_unassignedVerts_iff.mp
        (List.getElem_mem (by rw [← induceAdjGraph_n G Uv]; exact j.isLt))).1
    refine ⟨SimpleGraph.Coloring.mk
      (fun j => col ⟨Uv[j.val]'(by rw [← induceAdjGraph_n G Uv]; exact j.isLt), hUv_lt j⟩)
      fun {j₁ j₂} hadj heq => ?_, fun j => ?_⟩
    · have hj₁ : j₁.val < Uv.length := by rw [← induceAdjGraph_n G Uv]; exact j₁.isLt
      have hj₂ : j₂.val < Uv.length := by rw [← induceAdjGraph_n G Uv]; exact j₂.isLt
      rw [induceAdjGraph_adj_iff, List.getD_eq_getElem Uv 0 hj₁,
        List.getD_eq_getElem Uv 0 hj₂, adjBit_eq_true_iff] at hadj
      exact col.valid hadj.2.2 heq
    · rw [mem_colorListOf_iff]
      have hj : j.val < Uv.length := by rw [← induceAdjGraph_n G Uv]; exact j.isLt
      set c_j := col ⟨Uv[j.val]'hj, hUv_lt j⟩
      have hc_lt : c_j.val < k := c_j.isLt
      change ((Uv.map fun u => (List.range k).map fun c =>
        !(List.range Wv.length).any fun i => adjBit G u (Wv.getD i 0) &&
          (cs.getD i 0 == c)).getD j.val []).getD c_j.val false = true
      have hrow_eq : (Uv.map fun u => (List.range k).map fun c =>
          !(List.range Wv.length).any fun i => adjBit G u (Wv.getD i 0) &&
            (cs.getD i 0 == c)).getD j.val [] =
          (List.range k).map fun c =>
            !(List.range Wv.length).any fun i => adjBit G (Uv[j.val]'hj) (Wv.getD i 0) &&
              (cs.getD i 0 == c) := by
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
      rw [hrow_eq, List.getD_eq_getElem _ _ (by simp [hc_lt]), List.getElem_map,
        List.getElem_range]
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
        beq_iff_eq]
      rintro i hi ⟨hadj, hceq⟩
      have hgi : Wv.getD i 0 = Wv[i]'hi := List.getD_eq_getElem Wv 0 hi
      rw [hgi] at hadj
      obtain ⟨_, hwi, hadjG⟩ := (adjBit_eq_true_iff G _ _).mp hadj
      rw [List.getD_eq_getElem cs 0 (by simp [cs, hi])] at hceq
      simp only [cs, List.getElem_map, hwi, ↓reduceDIte] at hceq
      exact col.valid hadjG (Fin.ext hceq.symm)

private theorem computableInO_degenBase2Step (k : ℕ) (alg_z : ListColorInstance → Bool)
    (Tz Sz : ListColorInstance → ℕ)
    (halg : ComputableInO alg_z encListColorInstance encBool Tz Sz) :
    let encCtx := encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary))
    let encSt := encPair encCtx (encPair encNat encBool)
    ∃ d_s, ComputableInO (degenBase2Step k alg_z) encSt encSt
      (fun st => Tz (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2 + ((encSt st).length + 1) ^ d_s)
      (fun st => Sz (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2 + ((encSt st).length + 1) ^ d_s) := by
  intro encCtx encSt
  have hfound_p : ComputableInPolyTime
      (fun st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) => st.2.2) encSt encBool :=
    (snd _ _).comp (snd _ _)
  have hctx_p : ComputableInPolyTime
      (fun st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) => st.1) encSt encCtx := fst _ _
  have hidx1_p : ComputableInPolyTime
      (fun st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) => st.2.1 + 1) encSt encNat :=
    binary_add' ((fst _ _).comp (snd _ _)) (const 1)
  have hcol_p : ComputableInPolyTime
      (fun st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) =>
        decodeBaseK k st.1.2.1.length st.2.1) encSt (encList encUnary) :=
    (computableInPolyTime_decodeBaseK k).comp
      (((ComputableInPolyTime.length (enc := encUnary)).comp
        ((fst _ _).comp ((snd _ _).comp hctx_p))).prod ((fst _ _).comp (snd _ _)))
  have hchk_p := (computableInPolyTime_base2CheckAssign k).comp (hctx_p.prod hcol_p)
  have hval_p := (fst encBool encListColorInstance).comp hchk_p
  have hinst_p := (snd encBool encListColorInstance).comp hchk_p
  obtain ⟨d_f, _, hf_deg⟩ := hfound_p.exists_degree
  obtain ⟨d_v, _, hv_deg⟩ := hval_p.exists_degree
  obtain ⟨d_i, _, hi_deg⟩ := hinst_p.exists_degree
  obtain ⟨d_c, _, hc_deg⟩ := hctx_p.exists_degree
  obtain ⟨d_a, _, ha_deg⟩ := hidx1_p.exists_degree
  have hhit_o := ComputableInO.ite hv_deg.inO (halg.comp hi_deg.inO)
    (ComputableInO.const (α := (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool))
      (encIn := encSt) (encMid := encBool) false)
  have hbrT := hc_deg.inO.prod (ha_deg.inO.prod
    (ComputableInO.const (encIn := encSt) (encMid := encBool) true))
  have hbrF := hc_deg.inO.prod (ha_deg.inO.prod hhit_o)
  have hstep_raw : ComputableInO (degenBase2Step k alg_z) encSt encSt _ _ :=
    (ComputableInO.ite hf_deg.inO hbrT hbrF).of_enc_eq fun _ => rfl
  let d_s := max (max (max d_f d_v) (max d_i d_c)) (max d_a 2)
  refine ⟨d_s, hstep_raw.mono 8 (fun st => ?_) (fun st => ?_)⟩
  all_goals
    set L := (encSt st).length + 1
    have hL1 : 1 ≤ L := by omega
    have hself : L ≤ L ^ d_s := Nat.le_self_pow (by omega) L
    have hpow : ∀ q, q ≤ d_s → L ^ q ≤ L ^ d_s := fun q hq => Nat.pow_le_pow_right hL1 hq
    have hf := hpow d_f (by omega)
    have hv := hpow d_v (by omega)
    have hi := hpow d_i (by omega)
    have hc := hpow d_c (by omega)
    have ha := hpow d_a (by omega)
    dsimp only [Function.comp_apply, L] at hf hv hi hc ha hself ⊢
    split_ifs <;> omega

/-- Multi-tape TM complexity of `degenBase2` parameterized by any `Nat` resource envelope `R_z`
on well-formed `k`-list-coloring instances. -/
theorem computableInO_degenBase2 (k : ℕ) (alg_z : ListColorInstance → Bool)
    (Tz Sz : ListColorInstance → ℕ) (R_z : ℕ → ℕ)
    (halg : ComputableInO alg_z encListColorInstance encBool Tz Sz)
    (hRz : ∀ inst, inst.lists.length = inst.G.n → (∀ l ∈ inst.lists, l.length = k) →
      Tz inst ≤ R_z inst.G.n ∧ Sz inst ≤ R_z inst.G.n) :
    ∃ d_b, ComputableInO (fun p : AdjGraph × List (List Bool) => degenBase2 k alg_z p.1 p.2)
      (encPair AdjGraph.encAdjGraph (encList encBits)) encBool
      (fun p => (k ^ (assignedVerts p.1.n p.2).length + 1) *
        (R_z (p.1.n - (assignedVerts p.1.n p.2).length) +
          (p.1.n + p.2.length + listMax List.length p.2 + 1) ^ d_b))
      (fun p => (k ^ (assignedVerts p.1.n p.2).length + 1) *
        (R_z (p.1.n - (assignedVerts p.1.n p.2).length) +
          (p.1.n + p.2.length + listMax List.length p.2 + 1) ^ d_b)) := by
  let encIn := encPair AdjGraph.encAdjGraph (encList encBits)
  let encCtx := encPair AdjGraph.encAdjGraph (encPair (encList encUnary) (encList encUnary))
  let encSt := encPair encCtx (encPair encNat encBool)
  have hG_in : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.1)
      encIn AdjGraph.encAdjGraph := fst _ _
  have hW_in : ComputableInPolyTime (fun p : AdjGraph × List (List Bool) => p.2)
      encIn (encList encBits) := snd _ _
  have hn_in := computableInPolyTime_adjGraph_n_unary.comp hG_in
  have hWv_in := computableInPolyTime_assignedVerts.comp (hn_in.prod hW_in)
  have hUv_in := computableInPolyTime_unassignedVerts.comp (hn_in.prod hW_in)
  have hcount : ComputableInPolyTime
      (fun p : AdjGraph × List (List Bool) => k ^ (assignedVerts p.1.n p.2).length)
      encIn encNat :=
    binary_pow' (const k) ((ComputableInPolyTime.length (enc := encUnary)).comp hWv_in)
  have hinit : ComputableInPolyTime
      (fun p : AdjGraph × List (List Bool) =>
        ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false)))
      encIn encSt :=
    (hG_in.prod (hWv_in.prod hUv_in)).prod (const (0, false))
  obtain ⟨d_cnt, _, hcnt_deg⟩ := hcount.exists_degree
  obtain ⟨d_ini, _, hini_deg⟩ := hinit.exists_degree
  obtain ⟨d_s, hstep_o⟩ := computableInO_degenBase2Step k alg_z Tz Sz halg
  -- Apply `ComputableInO.iterate`
  have _ : Inhabited AdjGraph :=
    ⟨⟨0, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)⟩⟩
  let K_st := 4 * k + 64
  have hst_len : ∀ (p : AdjGraph × List (List Bool)) (j : ℕ),
      j ≤ k ^ (assignedVerts p.1.n p.2).length →
      (encSt ((degenBase2Step k alg_z)^[j]
        ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false)))).length ≤
        K_st * (p.1.n + 1) ^ 2 := by
    intro p j hj
    obtain ⟨h1, h2, _⟩ := degenBase2Step_iter_spec k alg_z
      (p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)) j
    set st := (degenBase2Step k alg_z)^[j]
      ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false))
    dsimp only [encSt, encCtx]
    rw [length_encPair, length_encPair, length_encPair, length_encPair, h1, h2]
    dsimp only
    rw [encBool_apply, List.length_singleton]
    have hG := AdjGraph.length_encAdjGraph_le p.1
    have hW_len : (assignedVerts p.1.n p.2).length ≤ p.1.n := by
      have := length_assignedVerts_add_unassignedVerts p.1.n p.2; omega
    have hU_len : (unassignedVerts p.1.n p.2).length ≤ p.1.n := by
      have := length_assignedVerts_add_unassignedVerts p.1.n p.2; omega
    have hW_enc :
        (encList encUnary (assignedVerts p.1.n p.2)).length ≤ p.1.n * (2 * p.1.n + 1) := by
      have h := length_encList_le encUnary (assignedVerts p.1.n p.2) (b := p.1.n) fun v hv => by
        rw [encUnary_apply, List.length_replicate]; exact (mem_assignedVerts_iff.mp hv).1.le
      exact h.trans (Nat.mul_le_mul_right _ hW_len)
    have hU_enc :
        (encList encUnary (unassignedVerts p.1.n p.2)).length ≤ p.1.n * (2 * p.1.n + 1) := by
      have h := length_encList_le encUnary (unassignedVerts p.1.n p.2) (b := p.1.n) fun v hv => by
        rw [encUnary_apply, List.length_replicate]; exact (mem_unassignedVerts_iff.mp hv).1.le
      exact h.trans (Nat.mul_le_mul_right _ hU_len)
    have hj_enc : (encNat j).length ≤ k * p.1.n + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hsz : j.size ≤ (k ^ (assignedVerts p.1.n p.2).length).size := Nat.size_le_size hj
      have hpow_le : k ^ (assignedVerts p.1.n p.2).length < 2 ^ (k * p.1.n + 1) := by
        calc k ^ (assignedVerts p.1.n p.2).length ≤ (2 ^ k) ^ (assignedVerts p.1.n p.2).length :=
              Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
          _ = 2 ^ (k * (assignedVerts p.1.n p.2).length) := by rw [← pow_mul]
          _ ≤ 2 ^ (k * p.1.n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hW_len)
          _ < 2 ^ (k * p.1.n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact hsz.trans (Nat.size_le.mpr hpow_le)
    have hK : K_st * (p.1.n + 1) ^ 2 =
        (4 * k + 64) * p.1.n ^ 2 + (8 * k + 128) * p.1.n + (4 * k + 64) := by
      dsimp only [K_st]; ring
    nlinarith
  let R_it (p : AdjGraph × List (List Bool)) : ℕ :=
    8 * R_z (p.1.n - (assignedVerts p.1.n p.2).length) +
    16 * (K_st * (p.1.n + 1) ^ 2 + 1) ^ d_s
  have hstep_uni : ∀ (p : AdjGraph × List (List Bool)) (j : ℕ),
      j ≤ k ^ (assignedVerts p.1.n p.2).length →
      let st := (degenBase2Step k alg_z)^[j]
        ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false))
      (encSt st).length + 1 ≤ K_st * (p.1.n + 1) ^ 2 + 1 ∧
      (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2.G.n = p.1.n - (assignedVerts p.1.n p.2).length ∧
      (Tz (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2 ≤
          R_z (p.1.n - (assignedVerts p.1.n p.2).length) ∧
       Sz (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2 ≤
          R_z (p.1.n - (assignedVerts p.1.n p.2).length)) := by
    intro p j hj
    obtain ⟨h1, _, _⟩ := degenBase2Step_iter_spec k alg_z
      (p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)) j
    set st := (degenBase2Step k alg_z)^[j]
      ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false))
    obtain ⟨hG_eq, hll, hlw⟩ := base2CheckAssign_wf k st.1.1 st.1.2.1 st.1.2.2
      (decodeBaseK k st.1.2.1.length st.2.1)
    have hGn : (base2CheckAssign k st.1.1 st.1.2.1 st.1.2.2
        (decodeBaseK k st.1.2.1.length st.2.1)).2.G.n =
        p.1.n - (assignedVerts p.1.n p.2).length := by
      rw [hG_eq, induceAdjGraph_n, h1]; dsimp only
      have hpart := length_assignedVerts_add_unassignedVerts p.1.n p.2
      omega
    have hrz := hRz _ hll hlw
    rw [hGn] at hrz
    exact ⟨Nat.succ_le_succ (hst_len p j hj), hGn, hrz⟩
  have hiter := ComputableInO.iterate hcnt_deg.inO hini_deg.inO hstep_o
    (R := R_it) (Q := R_it) (B := fun p => K_st * (p.1.n + 1) ^ 2)
    (fun p j hj => by
      obtain ⟨hL, _, hTz, _⟩ := hstep_uni p j hj
      have hpow := Nat.pow_le_pow_left hL d_s
      dsimp only [R_it, encSt, encCtx] at hpow ⊢; omega)
    (fun p j hj => by
      obtain ⟨hL, _, _, hSz⟩ := hstep_uni p j hj
      have hpow := Nat.pow_le_pow_left hL d_s
      dsimp only [R_it, encSt, encCtx] at hpow ⊢; omega)
    hst_len
  have hext : ComputableInPolyTime
      (fun st : (AdjGraph × (List ℕ × List ℕ)) × (ℕ × Bool) => st.2.2) encSt encBool :=
    (snd _ _).comp (snd _ _)
  obtain ⟨d_ex, _, hex_deg⟩ := hext.exists_degree
  have hfinal := (hex_deg.inO.comp hiter).of_enc_eq fun _ => rfl
  let d_b := max (max (2 * d_cnt + 2) (2 * d_ini + 2)) (max (2 * d_s + 2) (2 * d_ex + 2))
  let K_fin := (4 * k + 128) ^ (d_cnt + d_ini + d_s + d_ex + 2) * 128 + 256
  have hbd_both : ∀ p : AdjGraph × List (List Bool),
      let W := p.1.n + p.2.length + listMax List.length p.2 + 1
      let kw := k ^ (assignedVerts p.1.n p.2).length
      let Rz := R_z (p.1.n - (assignedVerts p.1.n p.2).length)
      let U := (kw + 1) * (Rz + W ^ d_b)
      let stF := (degenBase2Step k alg_z)^[kw]
        ((p.1, (assignedVerts p.1.n p.2, unassignedVerts p.1.n p.2)), (0, false))
      ((encIn p).length + 1) ^ d_cnt + ((encIn p).length + 1) ^ d_ini +
        (kw + 1) * (R_it p + K_st * (p.1.n + 1) ^ 2 + ((encNat kw).length + 1) ^ 2) +
        ((encSt stF).length + 1) ^ d_ex ≤ K_fin * (U + 1) := by
    intro p W kw Rz U stF
    have hW1 : 1 ≤ W := by omega
    have hG_enc := AdjGraph.length_encAdjGraph_le p.1
    have hW_enc : (encList encBits p.2).length ≤ p.2.length * (2 * listMax List.length p.2 + 1) :=
      length_encList_le encBits p.2 (b := listMax List.length p.2) fun bs hbs => by
        rw [encBits_apply]; exact le_listMax hbs
    have hin_le : (encIn p).length + 1 ≤ 16 * W ^ 2 := by
      dsimp only [encIn]; rw [length_encPair]
      have hsq : W ^ 2 ≥ p.1.n ^ 2 + p.2.length * listMax List.length p.2 + W := by
        dsimp only [W]; nlinarith
      dsimp only [W] at hsq ⊢
      nlinarith
    have hL_pow : ∀ q, 2 * q + 2 ≤ d_b → q ≤ d_cnt + d_ini + d_s + d_ex + 2 →
        ((encIn p).length + 1) ^ q ≤ 16 ^ (d_cnt + d_ini + d_s + d_ex + 2) * W ^ d_b :=
      fun q hq1 hq2 => by
      calc _ ≤ (16 * W ^ 2) ^ q := Nat.pow_le_pow_left hin_le q
        _ = 16 ^ q * W ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ 16 ^ (d_cnt + d_ini + d_s + d_ex + 2) * W ^ d_b :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hq2)
              (Nat.pow_le_pow_right hW1 (by omega))
    have hcnt_b := (hL_pow d_cnt (by omega) (by omega)).trans
      ((Nat.mul_le_mul_left _ (by omega : W ^ d_b ≤ Rz + W ^ d_b)).trans
        ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < kw + 1)))))
    have hini_b := (hL_pow d_ini (by omega) (by omega)).trans
      ((Nat.mul_le_mul_left _ (by omega : W ^ d_b ≤ Rz + W ^ d_b)).trans
        ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < kw + 1)))))
    have hM_le : K_st * (p.1.n + 1) ^ 2 + 1 ≤ (K_st + 1) * W ^ 2 := by
      have h1 : p.1.n + 1 ≤ W := by dsimp only [W]; omega
      have h2 := Nat.pow_le_pow_left h1 2
      have hW2 : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW1
      nlinarith
    have hMd : (K_st * (p.1.n + 1) ^ 2 + 1) ^ d_s ≤ (K_st + 1) ^ d_s * W ^ d_b := by
      calc _ ≤ ((K_st + 1) * W ^ 2) ^ d_s := Nat.pow_le_pow_left hM_le d_s
        _ = (K_st + 1) ^ d_s * W ^ (2 * d_s) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (K_st + 1) ^ d_s * W ^ d_b :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have hB_le : K_st * (p.1.n + 1) ^ 2 ≤ (K_st + 1) * W ^ d_b :=
      (Nat.le_succ _).trans
        (hM_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))))
    have hkw_enc : (encNat kw).length ≤ (k + 1) * W := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hW_len : (assignedVerts p.1.n p.2).length ≤ p.1.n := by
        have := length_assignedVerts_add_unassignedVerts p.1.n p.2; omega
      have hlt : kw < 2 ^ (k * p.1.n + 1) := by
        calc kw ≤ (2 ^ k) ^ (assignedVerts p.1.n p.2).length :=
              Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = 2 ^ (k * (assignedVerts p.1.n p.2).length) := by rw [← pow_mul]
          _ ≤ 2 ^ (k * p.1.n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k hW_len)
          _ < 2 ^ (k * p.1.n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      have hsz := Nat.size_le.mpr hlt
      dsimp only [W]; nlinarith
    have hkw_sq : ((encNat kw).length + 1) ^ 2 ≤ (k + 2) ^ 2 * W ^ d_b := by
      have h1 : (encNat kw).length + 1 ≤ (k + 2) * W := by nlinarith
      calc _ ≤ ((k + 2) * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (k + 2) ^ 2 * W ^ 2 := Nat.mul_pow _ _ _
        _ ≤ (k + 2) ^ 2 * W ^ d_b :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have hfin_st := hst_len p kw le_rfl
    have hex_b : ((encSt stF).length + 1) ^ d_ex ≤ (K_st + 1) ^ d_ex * U := by
      have h1 : ((encSt stF).length + 1) ^ d_ex ≤ (K_st + 1) ^ d_ex * W ^ d_b := by
        calc _ ≤ ((K_st + 1) * W ^ 2) ^ d_ex :=
              Nat.pow_le_pow_left ((Nat.succ_le_succ hfin_st).trans hM_le) d_ex
          _ = (K_st + 1) ^ d_ex * W ^ (2 * d_ex) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (K_st + 1) ^ d_ex * W ^ d_b :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      exact h1.trans (Nat.mul_le_mul_left _
        ((by omega : W ^ d_b ≤ Rz + W ^ d_b).trans (Nat.le_mul_of_pos_left _ (by omega))))
    set Q := (4 * k + 128) ^ (d_cnt + d_ini + d_s + d_ex + 2)
    have hQ_ge : 16 ^ (d_cnt + d_ini + d_s + d_ex + 2) ≤ Q ∧
        (K_st + 1) ^ d_s ≤ Q ∧ (K_st + 1) ^ d_ex ≤ Q ∧ K_st + 1 ≤ Q ∧ (k + 2) ^ 2 ≤ Q := by
      refine ⟨Nat.pow_le_pow_left (by omega) _,
        (Nat.pow_le_pow_left (by dsimp only [K_st]; omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)),
        (Nat.pow_le_pow_left (by dsimp only [K_st]; omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)),
        (by dsimp only [K_st]; omega : K_st + 1 ≤ 4 * k + 128).trans (Nat.le_self_pow (by omega) _),
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
    have hbody_le : R_it p + K_st * (p.1.n + 1) ^ 2 + ((encNat kw).length + 1) ^ 2 ≤
        20 * Q * (Rz + W ^ d_b) := by
      dsimp only [R_it]
      have h1 : (K_st + 1) ^ d_s * W ^ d_b ≤ Q * W ^ d_b := Nat.mul_le_mul_right _ hQ_ge.2.1
      have h2 : (K_st + 1) * W ^ d_b ≤ Q * W ^ d_b := Nat.mul_le_mul_right _ hQ_ge.2.2.2.1
      have h3 : (k + 2) ^ 2 * W ^ d_b ≤ Q * W ^ d_b := Nat.mul_le_mul_right _ hQ_ge.2.2.2.2
      have h4 : 8 * Rz ≤ 20 * Q * Rz := by
        have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hdist : 20 * Q * (Rz + W ^ d_b) = 20 * Q * Rz + 20 * (Q * W ^ d_b) := by ring
      omega
    have hloop_le : (kw + 1) * (R_it p + K_st * (p.1.n + 1) ^ 2 + ((encNat kw).length + 1) ^ 2) ≤
        20 * (Q * U) := by
      calc _ ≤ (kw + 1) * (20 * Q * (Rz + W ^ d_b)) := Nat.mul_le_mul_left _ hbody_le
        _ = 20 * (Q * U) := by dsimp only [U]; ring
    have hcnt' : ((encIn p).length + 1) ^ d_cnt ≤ Q * U :=
      hcnt_b.trans (Nat.mul_le_mul_right U hQ_ge.1)
    have hini' : ((encIn p).length + 1) ^ d_ini ≤ Q * U :=
      hini_b.trans (Nat.mul_le_mul_right U hQ_ge.1)
    have hex' : ((encSt stF).length + 1) ^ d_ex ≤ Q * U :=
      hex_b.trans (Nat.mul_le_mul_right U hQ_ge.2.2.1)
    have hK_fin : 32 * (Q * U) ≤ K_fin * (U + 1) := by
      have h1 : 32 * Q ≤ K_fin := by dsimp only [K_fin, Q]; omega
      calc _ = (32 * Q) * U := by ring
        _ ≤ K_fin * U := Nat.mul_le_mul_right U h1
        _ ≤ K_fin * (U + 1) := Nat.mul_le_mul_left K_fin (Nat.le_succ U)
    omega
  refine ⟨d_b, hfinal.mono K_fin (fun p => hbd_both p) (fun p => ?_)⟩
  have h := hbd_both p
  have hkw_enc_le : (encNat (k ^ (assignedVerts p.1.n p.2).length)).length ≤
      ((encNat (k ^ (assignedVerts p.1.n p.2).length)).length + 1) ^ 2 := by
    rw [sq]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hbody_sub : R_it p + K_st * (p.1.n + 1) ^ 2 +
      (encNat (k ^ (assignedVerts p.1.n p.2).length)).length ≤
      (k ^ (assignedVerts p.1.n p.2).length + 1) *
        (R_it p + K_st * (p.1.n + 1) ^ 2 +
          ((encNat (k ^ (assignedVerts p.1.n p.2).length)).length + 1) ^ 2) :=
    (by omega : _ ≤ R_it p + K_st * (p.1.n + 1) ^ 2 +
        ((encNat (k ^ (assignedVerts p.1.n p.2).length)).length + 1) ^ 2).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  omega

end Papers.arxiv_2607_27159
