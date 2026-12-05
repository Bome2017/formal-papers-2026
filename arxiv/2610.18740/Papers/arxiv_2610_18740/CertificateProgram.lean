module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Order.Monotone.Basic

/-!
# Selection DAG Certificate Programs and Explicit Comparison Trees

Representation and operational semantics of selection DAG certificate programs, rank invariance
across linear orders, subproblem rank preservation under discarded elements, and explicit binary
comparison decision trees from Section 3 of `arXiv:2610.18740v1`.

## Main declarations

- `Papers.arxiv_2610_18740.PosTrie`, `Papers.arxiv_2610_18740.CertFn`: binary-trie DAG
  representation of selection certificates with worst-case cost, leaf count, and preconditions.
- `Papers.arxiv_2610_18740.evalCertTrie`, `Papers.arxiv_2610_18740.SelectsWithin`,
  `Papers.arxiv_2610_18740.evalCertTrie_map_strictMonoOn`,
  `Papers.arxiv_2610_18740.selectsWithin_forall_linearOrder`: operational execution and
  order-isomorphism rank invariance from `ℕ` to arbitrary linear orders.
- `Papers.arxiv_2610_18740.rank_preserved_of_discard`: rank preservation when discarding elements
  provably below or above the target rank.
- `Papers.arxiv_2610_18740.RawCompTree`, `Papers.arxiv_2610_18740.unfoldRawCompTree`: explicit
  binary comparison decision trees over `Fin n` and recursive unfolding of DAG programs.

## Source correspondence

`selection-7-of-16.tex` (`arXiv:2610.18740v1`): Section 3
(`\label{sec:cert}`, Sections 3.1 and 3.3).
-/

@[expose] public section

namespace Papers.arxiv_2610_18740

/-! ### Binary Trie Container and List Primitives -/

/-- Binary trie storing optional values at heap-like binary indices (`0` at the root, odd indices
`2 * k + 1` in the left child at `k`, and positive even indices `2 * k + 2` in the right child at
`k`). -/
inductive PosTrie (α : Type*) where
  /-- Empty subtrie containing no entries. -/
  | leaf : PosTrie α
  /-- Internal node storing an optional entry at local index `0` and two child subtries. -/
  | node (val : Option α) (left right : PosTrie α) : PosTrie α

/-- Look up index `i` in a `PosTrie`. -/
def PosTrie.get {α : Type*} : PosTrie α → ℕ → Option α
  | .leaf, _ => none
  | .node v l r, i =>
    if Nat.beq i 0 then v
    else
      let i1 := Nat.pred i
      if Nat.beq (Nat.mod i1 2) 0 then l.get (Nat.div i1 2) else r.get (Nat.div i1 2)

@[simp] lemma PosTrie.get_leaf {α : Type*} (i : ℕ) : (PosTrie.leaf : PosTrie α).get i = none := rfl

@[simp] lemma PosTrie.get_node {α : Type*} (v : Option α) (l r : PosTrie α) (i : ℕ) :
    (PosTrie.node v l r).get i =
      if Nat.beq i 0 then v
      else if Nat.beq (Nat.mod (Nat.pred i) 2) 0 then l.get (Nat.div (Nat.pred i) 2)
      else r.get (Nat.div (Nat.pred i) 2) := rfl

/-- Boolean membership check on `List ℕ` optimized for kernel reduction. -/
def memNat (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => Nat.beq v a || memNat v as

/-- Equivalence between `memNat v l = true` and `v ∈ l`. -/
lemma memNat_eq_true {v : ℕ} : ∀ {l : List ℕ}, memNat v l = true ↔ v ∈ l
  | [] => by simp [memNat]
  | _ :: _ => by simp only [memNat, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memNat_eq_true]

/-- Equivalence between `memNat v l = false` and `v ∉ l`. -/
lemma memNat_eq_false {v : ℕ} {l : List ℕ} : memNat v l = false ↔ v ∉ l := by
  rw [← Bool.not_eq_true, memNat_eq_true]

/-- Retrieve row `i` of a list of successor lists, defaulting to `[]`. -/
def rowAt : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => rowAt rs i

@[simp] lemma rowAt_nil (u : ℕ) : rowAt [] u = [] := by cases u <;> rfl
@[simp] lemma rowAt_cons_zero (r : List ℕ) (rs : List (List ℕ)) : rowAt (r :: rs) 0 = r := rfl
@[simp] lemma rowAt_cons_succ (r : List ℕ) (rs : List (List ℕ)) (i : ℕ) :
    rowAt (r :: rs) (i + 1) = rowAt rs i := rfl

/-- Test whether `(u, v)` is recorded as `u < v` in `ps`. -/
def hasRel (ps : List (List ℕ)) (u v : ℕ) : Bool :=
  memNat v (rowAt ps u)

@[simp] lemma hasRel_iff {ps : List (List ℕ)} {u v : ℕ} :
    hasRel ps u v = true ↔ v ∈ rowAt ps u := memNat_eq_true

/-- Retrieve index `i` of `args`, defaulting to `0`. -/
def argAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i + 1 => argAt as i

/-- Agreement of `argAt` with bounded list indexing `args[i]`. -/
lemma argAt_eq_getElem :
    ∀ (args : List ℕ) (i : ℕ) (hi : i < args.length), argAt args i = args[i]
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => argAt_eq_getElem as i (Nat.lt_of_succ_lt_succ hi)

/-! ### Selection DAG Program Representation and Semantics -/

/-- A function node in a selection DAG certificate.
`preRows` encodes the entry precondition $P_f$: `v ∈ rowAt preRows u` asserts that parameter `u` is
strictly smaller than parameter `v` at every call site of this function. -/
inductive CertFn where
  /-- Direct return of parameter `retIdx` for a subproblem of size `arity` and 0-based `rank`. -/
  | ret (arity rank retIdx : ℕ) (preRows : List (List ℕ)) : CertFn
  /-- Pairwise comparison of parameters `lhs` and `rhs`, branching to `calleeLt` with `argsLt` when
  `xs[lhs] < xs[rhs]` and to `calleeGt` with `argsGt` otherwise, annotated with worst-case
  comparison `costBound`, unfolded syntactic `leafCount`, and precondition `preRows`. -/
  | cmp (arity rank lhs rhs : ℕ)
      (calleeLt : ℕ) (argsLt : List ℕ)
      (calleeGt : ℕ) (argsGt : List ℕ)
      (costBound leafCount : ℕ) (preRows : List (List ℕ)) : CertFn

/-- Declared number of input arguments of a certificate function. -/
def CertFn.arity : CertFn → ℕ
  | .ret m _ _ _ => m
  | .cmp m _ _ _ _ _ _ _ _ _ _ => m

@[simp] lemma CertFn.arity_ret (m r idx : ℕ) (ps : List (List ℕ)) :
    (CertFn.ret m r idx ps).arity = m := rfl
@[simp] lemma CertFn.arity_cmp (m r x y clt : ℕ) (alt : List ℕ) (cgt : ℕ) (agt : List ℕ)
    (c l : ℕ) (ps : List (List ℕ)) :
    (CertFn.cmp m r x y clt alt cgt agt c l ps).arity = m := rfl

/-- Declared 0-based target rank of a certificate function. -/
def CertFn.rank : CertFn → ℕ
  | .ret _ r _ _ => r
  | .cmp _ r _ _ _ _ _ _ _ _ _ => r

@[simp] lemma CertFn.rank_ret (m r idx : ℕ) (ps : List (List ℕ)) :
    (CertFn.ret m r idx ps).rank = r := rfl
@[simp] lemma CertFn.rank_cmp (m r x y clt : ℕ) (alt : List ℕ) (cgt : ℕ) (agt : List ℕ)
    (c l : ℕ) (ps : List (List ℕ)) :
    (CertFn.cmp m r x y clt alt cgt agt c l ps).rank = r := rfl

/-- Declared worst-case comparison bound from this certificate function onward. -/
def CertFn.costBound : CertFn → ℕ
  | .ret _ _ _ _ => 0
  | .cmp _ _ _ _ _ _ _ _ c _ _ => c

@[simp] lemma CertFn.costBound_ret (m r idx : ℕ) (ps : List (List ℕ)) :
    (CertFn.ret m r idx ps).costBound = 0 := rfl
@[simp] lemma CertFn.costBound_cmp (m r x y clt : ℕ) (alt : List ℕ) (cgt : ℕ) (agt : List ℕ)
    (c l : ℕ) (ps : List (List ℕ)) :
    (CertFn.cmp m r x y clt alt cgt agt c l ps).costBound = c := rfl

/-- Declared syntactic leaf count of the unfolded binary comparison tree rooted at this function. -/
def CertFn.leafCount : CertFn → ℕ
  | .ret _ _ _ _ => 1
  | .cmp _ _ _ _ _ _ _ _ _ l _ => l

@[simp] lemma CertFn.leafCount_ret (m r idx : ℕ) (ps : List (List ℕ)) :
    (CertFn.ret m r idx ps).leafCount = 1 := rfl
@[simp] lemma CertFn.leafCount_cmp (m r x y clt : ℕ) (alt : List ℕ) (cgt : ℕ) (agt : List ℕ)
    (c l : ℕ) (ps : List (List ℕ)) :
    (CertFn.cmp m r x y clt alt cgt agt c l ps).leafCount = l := rfl

/-- Declared known-successor lists $P_f$ at entry to a certificate function. -/
def CertFn.preRows : CertFn → List (List ℕ)
  | .ret _ _ _ ps => ps
  | .cmp _ _ _ _ _ _ _ _ _ _ ps => ps

@[simp] lemma CertFn.preRows_ret (m r idx : ℕ) (ps : List (List ℕ)) :
    (CertFn.ret m r idx ps).preRows = ps := rfl
@[simp] lemma CertFn.preRows_cmp (m r x y clt : ℕ) (alt : List ℕ) (cgt : ℕ) (agt : List ℕ)
    (c l : ℕ) (ps : List (List ℕ)) :
    (CertFn.cmp m r x y clt alt cgt agt c l ps).preRows = ps := rfl

/-- Project a list of argument indices from an input list `xs`, returning `none` if any index is
out of bounds. -/
def selectArgs {β : Type*} (xs : List β) : List ℕ → Option (List β)
  | [] => some []
  | i :: is =>
    match xs[i]?, selectArgs xs is with
    | some x, some rest => some (x :: rest)
    | _, _ => none

/-- Naturality of `selectArgs` under `List.map`. -/
lemma selectArgs_map {α β : Type*} (f : α → β) (xs : List α) :
    ∀ args : List ℕ, selectArgs (xs.map f) args = (selectArgs xs args).map (List.map f)
  | [] => rfl
  | i :: is => by
    simp only [selectArgs, List.getElem?_map, selectArgs_map f xs is]
    cases xs[i]? <;> cases selectArgs xs is <;> rfl

/-- Every element of a projected argument list `subXs` belongs to the source list `xs`. -/
lemma mem_of_selectArgs {β : Type*} {xs subXs : List β} :
    ∀ {args : List ℕ}, selectArgs xs args = some subXs → ∀ z ∈ subXs, z ∈ xs
  | [], h, _, hz => by simp only [selectArgs, Option.some.injEq] at h; subst h; nomatch hz
  | i :: is, h, z, hz => by
    simp only [selectArgs] at h
    cases hxi : xs[i]? with
    | none => simp [hxi] at h
    | some x =>
      cases hrest : selectArgs xs is with
      | none => simp [hxi, hrest] at h
      | some rest =>
        simp only [hxi, hrest, Option.some.injEq] at h; subst h
        exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ List.mem_of_getElem? hxi)
          (mem_of_selectArgs hrest z)

/-- Totalized evaluation of `selectArgs` when all argument indices are in bounds. -/
lemma selectArgs_of_bounds {β : Type*} (xs : List β) :
    ∀ (args : List ℕ) (h : ∀ a ∈ args, a < xs.length),
      ∃ (ys : List β) (hl : ys.length = args.length),
        selectArgs xs args = some ys ∧
        ∀ (k : ℕ) (hk : k < args.length),
          ys[k]'(by omega) = xs[args[k]]'(h args[k] (List.getElem_mem hk))
  | [], _ => ⟨[], rfl, rfl, fun _ hk ↦ nomatch hk⟩
  | a :: as, h => by
    have ha : a < xs.length := h a List.mem_cons_self
    rcases selectArgs_of_bounds xs as (fun b hb ↦ h b (List.mem_cons_of_mem a hb)) with
      ⟨ys, hlen, hsel, hget⟩
    refine ⟨xs[a] :: ys, by simp [hlen], ?_, fun k hk ↦ ?_⟩
    · simp [selectArgs, List.getElem?_eq_getElem ha, hsel]
    · cases k with | zero => rfl | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)

/-- Express the length of `xs.filter p` as the cardinality of matching indices in `Fin m`. -/
lemma length_filter_eq_card {β : Type*} (xs : List β) (m : ℕ) (hxs : xs.length = m)
    (p : β → Bool) :
    (xs.filter p).length =
      (Finset.univ.filter (fun i : Fin m ↦ p (xs[i.1]'(by omega)) = true)).card := by
  subst hxs
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  have h1 : ((List.finRange xs.length).filter (p ∘ fun i : Fin xs.length ↦ xs[i.1])).length =
      ((List.finRange xs.length).toFinset.filter
        (fun i : Fin xs.length ↦ p xs[i.1] = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange xs.length).filter _)]
    congr 1; ext i; simp
  rw [h1]; congr 2; ext i; simp

/-- Operational execution of a selection DAG program `prog` starting from function `idx` on input
list `xs` with recursion `fuel`, returning the selected element together with the exact number of
pairwise comparisons performed along the execution path. -/
def evalCertTrie {β : Type*} [LinearOrder β] (prog : PosTrie CertFn) :
    ℕ → ℕ → List β → Option (β × ℕ)
  | 0, _, _ => none
  | fuel + 1, idx, xs =>
    match prog.get idx with
    | none => none
    | some (.ret m _ retIdx _) =>
      if xs.length == m then
        match xs[retIdx]? with
        | some ans => some (ans, 0)
        | none => none
      else
        none
    | some (.cmp m _ lhs rhs clt alt cgt agt _ _ _) =>
      if xs.length == m then
        match xs[lhs]?, xs[rhs]? with
        | some xl, some xr =>
          let next := if xl < xr then (clt, alt) else (cgt, agt)
          match selectArgs xs next.2 with
          | none => none
          | some subXs =>
            match evalCertTrie prog fuel next.1 subXs with
            | none => none
            | some (ans, subCost) => some (ans, 1 + subCost)
        | _, _ => none
      else
        none

@[simp] lemma evalCertTrie_zero {β : Type*} [LinearOrder β] (prog : PosTrie CertFn)
    (idx : ℕ) (xs : List β) : evalCertTrie prog 0 idx xs = none := rfl

/-- Unfolding `evalCertTrie` when `prog.get idx = none`. -/
lemma evalCertTrie_succ_of_get_none {β : Type*} [LinearOrder β] {prog : PosTrie CertFn}
    {idx : ℕ} (h : prog.get idx = none) (fuel : ℕ) (xs : List β) :
    evalCertTrie prog (fuel + 1) idx xs = none := by simp [evalCertTrie, h]

/-- Unfolding `evalCertTrie` at a `.ret` node. -/
lemma evalCertTrie_succ_of_get_ret {β : Type*} [LinearOrder β] {prog : PosTrie CertFn}
    {idx m rk retIdx : ℕ} {ps : List (List ℕ)}
    (h : prog.get idx = some (.ret m rk retIdx ps)) (fuel : ℕ) (xs : List β) :
    evalCertTrie prog (fuel + 1) idx xs =
      if xs.length == m then
        match xs[retIdx]? with
        | some ans => some (ans, 0)
        | none => none
      else none := by simp [evalCertTrie, h]

/-- Unfolding `evalCertTrie` at a `.cmp` node. -/
lemma evalCertTrie_succ_of_get_cmp {β : Type*} [LinearOrder β] {prog : PosTrie CertFn}
    {idx m rk lhs rhs clt cgt cb lc : ℕ} {alt agt : List ℕ} {ps : List (List ℕ)}
    (h : prog.get idx = some (.cmp m rk lhs rhs clt alt cgt agt cb lc ps))
    (fuel : ℕ) (xs : List β) :
    evalCertTrie prog (fuel + 1) idx xs =
      if xs.length == m then
        match xs[lhs]?, xs[rhs]? with
        | some xl, some xr =>
          let next := if xl < xr then (clt, alt) else (cgt, agt)
          match selectArgs xs next.2 with
          | none => none
          | some subXs =>
            match evalCertTrie prog fuel next.1 subXs with
            | none => none
            | some (ans, subCost) => some (ans, 1 + subCost)
        | _, _ => none
      else none := by simp [evalCertTrie, h]

/-- `SelectsWithin prog n r w` holds when there exists a fuel bound under which `prog` (started at
root function `0`) terminates on every list of `n` pairwise distinct natural numbers, returning an
input element having exactly `r` strictly smaller inputs and performing at most `w` comparisons. -/
def SelectsWithin (prog : PosTrie CertFn) (n r w : ℕ) : Prop :=
  ∃ fuel : ℕ, ∀ xs : List ℕ, xs.length = n → xs.Nodup →
    ∃ ans cost, evalCertTrie prog fuel 0 xs = some (ans, cost) ∧
      ans ∈ xs ∧ (xs.filter (· < ans)).length = r ∧ cost ≤ w

@[simp] lemma selectsWithin_iff {prog : PosTrie CertFn} {n r w : ℕ} :
    SelectsWithin prog n r w ↔
      ∃ fuel : ℕ, ∀ xs : List ℕ, xs.length = n → xs.Nodup →
        ∃ ans cost, evalCertTrie prog fuel 0 xs = some (ans, cost) ∧
          ans ∈ xs ∧ (xs.filter (· < ans)).length = r ∧ cost ≤ w := Iff.rfl

/-! ### Rank Invariance Across Linear Orders and Subproblem Discard -/

private lemma evalCertTrie_mem {β : Type*} [LinearOrder β] (prog : PosTrie CertFn) :
    ∀ (fuel idx : ℕ) (xs : List β) (ans : β) (cost : ℕ),
      evalCertTrie prog fuel idx xs = some (ans, cost) → ans ∈ xs
  | 0, _, _, _, _, h => by simp [evalCertTrie] at h
  | fuel + 1, idx, xs, ans, cost, h => by
    simp only [evalCertTrie] at h
    cases hget : prog.get idx with
    | none => simp [hget] at h
    | some fn =>
      rw [hget] at h
      cases fn with
      | ret m _ retIdx _ =>
        dsimp only at h; split_ifs at h
        cases hret : xs[retIdx]? with
        | none => simp [hret] at h
        | some a =>
          rw [hret] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.1 ▸ List.mem_of_getElem? hret
      | cmp m _ lhs rhs clt alt cgt agt _ _ _ =>
        dsimp only at h; split_ifs at h
        cases hl : xs[lhs]? with
        | none => simp [hl] at h
        | some xl =>
          cases hr : xs[rhs]? with
          | none => simp [hl, hr] at h
          | some xr =>
            rw [hl, hr] at h; dsimp only at h
            set next := if xl < xr then (clt, alt) else (cgt, agt)
            cases hsel : selectArgs xs next.2 with
            | none => simp [hsel] at h
            | some subXs =>
              rw [hsel] at h; dsimp only at h
              cases hev : evalCertTrie prog fuel next.1 subXs with
              | none => simp [hev] at h
              | some res =>
                rw [hev] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                exact h.1 ▸ mem_of_selectArgs hsel res.1
                  (evalCertTrie_mem prog fuel next.1 subXs res.1 res.2 hev)

/-- Mapping inputs through any function `f` strictly monotone on `{z | z ∈ xs}` commutes with
`evalCertTrie`, preserving the exact comparison count and mapping the returned answer by `f`. -/
theorem evalCertTrie_map_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    (prog : PosTrie CertFn) :
    ∀ (fuel idx : ℕ) (xs : List α) (f : α → β),
      StrictMonoOn f {z | z ∈ xs} →
      evalCertTrie prog fuel idx (xs.map f) =
        (evalCertTrie prog fuel idx xs).map (fun p ↦ (f p.1, p.2))
  | 0, _, _, _, _ => rfl
  | fuel + 1, idx, xs, f, hf => by
    simp only [evalCertTrie, List.length_map]
    cases prog.get idx with
    | none => rfl
    | some fn =>
      cases fn with
      | ret m _ retIdx _ =>
        by_cases hlen : (xs.length == m) = true
        · simp only [hlen, ↓reduceIte, List.getElem?_map]; cases xs[retIdx]? <;> rfl
        · simp [hlen]
      | cmp m _ lhs rhs clt alt cgt agt _ _ _ =>
        by_cases hlen : (xs.length == m) = true
        · simp only [hlen, ↓reduceIte, List.getElem?_map]
          cases hl : xs[lhs]? with
          | none => rfl
          | some xl =>
            cases hr : xs[rhs]? with
            | none => rfl
            | some xr =>
              dsimp only [Option.map]
              have hxl : xl ∈ xs := List.mem_of_getElem? hl
              have hxr : xr ∈ xs := List.mem_of_getElem? hr
              have hcmp : (f xl < f xr) ↔ (xl < xr) :=
                ⟨fun hlt ↦ by
                  rcases lt_trichotomy xl xr with h | rfl | h
                  · exact h
                  · exact False.elim (lt_irrefl (f xl) hlt)
                  · exact False.elim (lt_asymm hlt (hf hxr hxl h)), hf hxl hxr⟩
              have hnext :
                  (if f xl < f xr then (clt, alt) else (cgt, agt)) =
                    (if xl < xr then (clt, alt) else (cgt, agt)) := by
                by_cases h : xl < xr
                · simp only [h, hcmp.mpr h, ↓reduceIte]
                · simp only [h, mt hcmp.mp h, ↓reduceIte]
              rw [hnext, selectArgs_map]
              set next := if xl < xr then (clt, alt) else (cgt, agt)
              cases hsel : selectArgs xs next.2 with
              | none => rfl
              | some subXs =>
                dsimp only [Option.map]
                rw [evalCertTrie_map_strictMonoOn prog fuel next.1 subXs f
                  (fun _ ha _ hb hab ↦
                    hf (mem_of_selectArgs hsel _ ha) (mem_of_selectArgs hsel _ hb) hab)]
                cases evalCertTrie prog fuel next.1 subXs <;> rfl
        · simp [hlen]

private lemma filter_length_le_of_imp {β : Type*} (p q : β → Bool) :
    ∀ (ys : List β), (∀ z ∈ ys, p z = true → q z = true) →
      (ys.filter p).length ≤ (ys.filter q).length
  | [], _ => Nat.le_refl 0
  | y :: ys, h => by
    have ih := filter_length_le_of_imp p q ys (fun z hz ↦ h z (List.mem_cons_of_mem y hz))
    cases hpy : p y <;> cases hqy : q y <;> simp only [List.filter, hpy, hqy]
    exacts [ih, Nat.le_succ_of_le ih, False.elim (by simpa [hqy] using h y List.mem_cons_self hpy),
      Nat.succ_le_succ ih]

private lemma filter_length_lt_of_imp {β : Type*} (p q : β → Bool) :
    ∀ (ys : List β), (∀ z ∈ ys, p z = true → q z = true) →
      (∃ a ∈ ys, p a = false ∧ q a = true) →
      (ys.filter p).length < (ys.filter q).length
  | [], _, ⟨_, ha, _⟩ => nomatch ha
  | y :: ys, himp, ⟨a, ha, hpa, hqa⟩ => by
    have himp' : ∀ z ∈ ys, p z = true → q z = true :=
      fun z hz ↦ himp z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [List.filter, hpa, hqa, List.length_cons]
      exact Nat.lt_succ_of_le (filter_length_le_of_imp p q ys himp')
    · have ih := filter_length_lt_of_imp p q ys himp' ⟨a, ha', hpa, hqa⟩
      cases hpy : p y <;> cases hqy : q y <;> simp only [List.filter, hpy, hqy]
      exacts [ih, Nat.lt_succ_of_lt ih,
        False.elim (by simpa [hqy] using himp y List.mem_cons_self hpy), Nat.succ_lt_succ ih]

private lemma rankFn_strictMonoOn {β : Type*} [LinearOrder β] (ys : List β) :
    StrictMonoOn (fun y ↦ (ys.filter (· < y)).length) {z | z ∈ ys} := by
  intro a ha b _ hab
  apply filter_length_lt_of_imp (fun z ↦ decide (z < a)) (fun z ↦ decide (z < b)) ys
  · intro z _ hza; simp only [decide_eq_true_eq] at hza ⊢; exact lt_trans hza hab
  · exact ⟨a, ha, decide_eq_false (lt_irrefl a), decide_eq_true hab⟩

/-- If `SelectsWithin prog n r w` holds (defined on `ℕ` inputs), then `prog` selects the element of
0-based rank `r` within `w` comparisons on every list of `n` distinct elements from any linear
order `β`. -/
theorem selectsWithin_forall_linearOrder {prog : PosTrie CertFn} {n r w : ℕ}
    (h : SelectsWithin prog n r w) :
    ∃ fuel : ℕ, ∀ {β : Type*} [LinearOrder β] (ys : List β), ys.length = n → ys.Nodup →
      ∃ ans cost, evalCertTrie prog fuel 0 ys = some (ans, cost) ∧
        ans ∈ ys ∧ (ys.filter (· < ans)).length = r ∧ cost ≤ w := by
  rcases h with ⟨fuel, hfuel⟩
  refine ⟨fuel, fun {β} _ ys hlen hnodup ↦ ?_⟩
  let rk : β → ℕ := fun y ↦ (ys.filter (· < y)).length
  have hrk : StrictMonoOn rk {z | z ∈ ys} := rankFn_strictMonoOn ys
  have hinj : ∀ a ∈ ys, ∀ b ∈ ys, rk a = rk b → a = b := fun a ha b hb heq ↦ hrk.injOn ha hb heq
  rcases hfuel (ys.map rk) (by simp [hlen]) (List.Nodup.map_on hinj hnodup) with
    ⟨ansN, cost, hevN, _, hrkAns, hcost⟩
  rw [evalCertTrie_map_strictMonoOn prog fuel 0 ys rk hrk] at hevN
  cases hevY : evalCertTrie prog fuel 0 ys with
  | none => simp [hevY] at hevN
  | some p =>
    rw [hevY] at hevN; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hevN
    rcases p with ⟨ansY, costY⟩; rcases hevN with ⟨hrkEq, rfl⟩
    have hansMem : ansY ∈ ys := evalCertTrie_mem prog fuel 0 ys ansY costY hevY
    refine ⟨ansY, costY, rfl, hansMem, ?_, hcost⟩
    rw [← hrkAns, ← hrkEq, List.filter_map]
    have hcongr : ys.filter ((fun x ↦ decide (x < rk ansY)) ∘ rk) = ys.filter (· < ansY) := by
      apply List.filter_congr; intro z hz
      simp only [Function.comp_apply, decide_eq_decide]
      exact ⟨fun hlt ↦ by
        rcases lt_trichotomy z ansY with h | rfl | h
        · exact h
        · exact False.elim (lt_irrefl (rk z) hlt)
        · exact False.elim (lt_asymm hlt (hrk hansMem hz h)), hrk hz hansMem⟩
    rw [hcongr, List.length_map]

/-- Subproblem rank preservation: if `Fin m` is partitioned into kept indices `emb`, `db` discarded
indices `D_below` of 0-based rank `< r`, and discarded indices `D_above` of 0-based rank `≥ r + 1`,
then the element of 0-based rank `cr` among kept indices (`cr + db = r`) has 0-based rank `r` in
`Fin m`. -/
theorem rank_preserved_of_discard {β : Type*} [LinearOrder β] {m r cm cr db : ℕ}
    (hr : r < m) (hdb : cr + db = r) (f : Fin m → β) (hf : Function.Injective f)
    (emb : Fin cm ↪ Fin m) (k₀ : Fin cm)
    (hKeptBelow : (Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀))).card = cr)
    (D_below D_above : Finset (Fin m))
    (hDisj1 : Disjoint (Finset.univ.map emb) D_below)
    (hDisj2 : Disjoint (Finset.univ.map emb) D_above)
    (hDisj3 : Disjoint D_below D_above)
    (hUnion : Finset.univ.map emb ∪ D_below ∪ D_above = Finset.univ)
    (hCardBelow : D_below.card = db)
    (hBelowRank : ∀ u ∈ D_below, (Finset.univ.filter (fun v : Fin m ↦ f v < f u)).card < r)
    (hAboveRank : ∀ u ∈ D_above, r + 1 ≤ (Finset.univ.filter (fun v : Fin m ↦ f v < f u)).card) :
    (Finset.univ.filter (fun v : Fin m ↦ f v < f (emb k₀))).card = r := by
  have hCardUniv : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
  have hPartitionCard : cm + db + D_above.card = m := by
    have h1 := Finset.card_union_of_disjoint hDisj1
    have h3 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj2, hDisj3⟩)
    rw [hUnion, hCardUniv, h1, Finset.card_map, Finset.card_univ, Fintype.card_fin, hCardBelow]
      at h3
    exact h3.symm
  let KeptBelow : Finset (Fin m) :=
    (Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀))).map emb
  have hKB_sub : KeptBelow ⊆ Finset.univ.map emb :=
    Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hDisjKB_u0 : Disjoint KeptBelow {emb k₀} :=
    Finset.disjoint_singleton_right.mpr (by simp [KeptBelow])
  let L : Finset (Fin m) := KeptBelow ∪ {emb k₀} ∪ D_below
  have hDisjL : Disjoint (KeptBelow ∪ {emb k₀}) D_below :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hKB_sub hDisj1,
      Finset.disjoint_singleton_left.mpr
        (Finset.disjoint_left.mp hDisj1 (Finset.mem_map_of_mem emb (Finset.mem_univ k₀)))⟩
  have hCardL : L.card = r + 1 := by
    simp only [L, Finset.card_union_of_disjoint hDisjL, Finset.card_union_of_disjoint hDisjKB_u0,
      KeptBelow, Finset.card_map, hKeptBelow, Finset.card_singleton, hCardBelow]; omega
  rcases Finset.exists_max_image L f (Finset.card_pos.mp (by omega)) with ⟨wMax, hwMaxL, hwMaxGe⟩
  have hrkMax : r ≤ (Finset.univ.filter (fun v : Fin m ↦ f v < f wMax)).card := by
    have hc := Finset.card_le_card (s := L.erase wMax) (t := Finset.univ.filter (f · < f wMax))
      fun v hv ↦ by
        rcases Finset.mem_erase.mp hv with ⟨hvne, hvL⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne (hwMaxGe v hvL) (fun heq ↦ hvne (hf heq))
    rwa [Finset.card_erase_of_mem hwMaxL, hCardL] at hc
  have hwMax_eq : wMax = emb k₀ := by
    rcases Finset.mem_union.mp hwMaxL with hw1 | hwDb
    · rcases Finset.mem_union.mp hw1 with hwKB | hwu0
      · rcases Finset.mem_map.mp hwKB with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hu0L : emb k₀ ∈ L := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        exact False.elim (not_le_of_gt hk (hwMaxGe (emb k₀) hu0L))
      · exact Finset.mem_singleton.mp hwu0
    · exact False.elim (not_lt_of_ge hrkMax (hBelowRank wMax hwDb))
  have hGe : r ≤ (Finset.univ.filter (fun v : Fin m ↦ f v < f (emb k₀))).card := hwMax_eq ▸ hrkMax
  let KeptAbove : Finset (Fin m) :=
    (Finset.univ.filter (fun k : Fin cm ↦ f (emb k₀) < f (emb k))).map emb
  have hCardKA : KeptAbove.card + cr + 1 = cm := by
    have hPartK :
        (Finset.univ : Finset (Fin cm)) =
          Finset.univ.filter (fun k : Fin cm ↦ f (emb k₀) < f (emb k)) ∪
            Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀)) ∪ {k₀} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy (f (emb k)) (f (emb k₀)) with hlt | heq | hgt
      exacts [Or.inl (Or.inr hlt), Or.inr (emb.injective (hf heq)), Or.inl (Or.inl hgt)]
    have hd1 : Disjoint (Finset.univ.filter (fun k : Fin cm ↦ f (emb k₀) < f (emb k)))
        (Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint
        (Finset.univ.filter (fun k : Fin cm ↦ f (emb k₀) < f (emb k)) ∪
          Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀))) {k₀} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ lt_irrefl _ h1) (fun ⟨_, h2⟩ ↦ lt_irrefl _ h2)
    have hcU : (Finset.univ : Finset (Fin cm)).card = cm := Fintype.card_fin cm
    rw [hPartK, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, hKeptBelow] at hcU
    dsimp only [KeptAbove]; rwa [Finset.card_map]
  have hKA_sub : KeptAbove ⊆ Finset.univ.map emb :=
    Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hDisjKA_u0 : Disjoint KeptAbove {emb k₀} :=
    Finset.disjoint_singleton_right.mpr (by simp [KeptAbove])
  let U : Finset (Fin m) := KeptAbove ∪ {emb k₀} ∪ D_above
  have hDisjU : Disjoint (KeptAbove ∪ {emb k₀}) D_above :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hKA_sub hDisj2,
      Finset.disjoint_singleton_left.mpr
        (Finset.disjoint_left.mp hDisj2 (Finset.mem_map_of_mem emb (Finset.mem_univ k₀)))⟩
  have hCardU : U.card = m - r := by
    simp only [U, Finset.card_union_of_disjoint hDisjU, Finset.card_union_of_disjoint hDisjKA_u0,
      Finset.card_singleton]; omega
  rcases Finset.exists_min_image U f (Finset.card_pos.mp (by omega)) with ⟨wMin, hwMinU, hwMinLe⟩
  have hrkMin : (Finset.univ.filter (fun v : Fin m ↦ f v < f wMin)).card ≤ r := by
    have hDisjMin : Disjoint (Finset.univ.filter (fun v : Fin m ↦ f v < f wMin)) U :=
      Finset.disjoint_left.mpr fun v hv1 hvU ↦
        not_le_of_gt (Finset.mem_filter.mp hv1).2 (hwMinLe v hvU)
    have hc2 : (Finset.univ.filter (fun v : Fin m ↦ f v < f wMin) ∪ U).card ≤ m := by
      simpa [hCardUniv] using
        Finset.card_le_card (Finset.subset_univ (Finset.univ.filter (fun v ↦ f v < f wMin) ∪ U))
    rw [Finset.card_union_of_disjoint hDisjMin, hCardU] at hc2; omega
  have hwMin_eq : wMin = emb k₀ := by
    rcases Finset.mem_union.mp hwMinU with hw1 | hwDa
    · rcases Finset.mem_union.mp hw1 with hwKA | hwu0
      · rcases Finset.mem_map.mp hwKA with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hu0U : emb k₀ ∈ U := Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        exact False.elim (not_le_of_gt hk (hwMinLe (emb k₀) hu0U))
      · exact Finset.mem_singleton.mp hwu0
    · exact False.elim (by have := hAboveRank wMin hwDa; omega)
  have hLe : (Finset.univ.filter (fun v : Fin m ↦ f v < f (emb k₀))).card ≤ r := hwMin_eq ▸ hrkMin
  omega

/-! ### Explicit Binary Comparison Decision Trees (`RawCompTree`) -/

/-- Explicit binary comparison decision tree over `n` input positions `Fin n`. -/
inductive RawCompTree (n : ℕ) where
  /-- Leaf returning input position `ans`. -/
  | leaf (ans : Fin n) : RawCompTree n
  /-- Internal comparison node testing `xs lhs < xs rhs` and branching to `ltTree` or `gtTree`. -/
  | node (lhs rhs : Fin n) (ltTree gtTree : RawCompTree n) : RawCompTree n

/-- Worst-case comparison depth of a `RawCompTree`. -/
def RawCompTree.depth {n : ℕ} : RawCompTree n → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

@[simp, grind =] lemma RawCompTree.depth_leaf {n : ℕ} (i : Fin n) :
    (RawCompTree.leaf i).depth = 0 := rfl
@[simp, grind =] lemma RawCompTree.depth_node {n : ℕ} (x y : Fin n) (l r : RawCompTree n) :
    (RawCompTree.node x y l r).depth = 1 + max l.depth r.depth := rfl

/-- Total number of syntactic leaves of a `RawCompTree`. -/
def RawCompTree.leafCount {n : ℕ} : RawCompTree n → ℕ
  | .leaf _ => 1
  | .node _ _ l r => l.leafCount + r.leafCount

@[simp, grind =] lemma RawCompTree.leafCount_leaf {n : ℕ} (i : Fin n) :
    (RawCompTree.leaf i).leafCount = 1 := rfl
@[simp, grind =] lemma RawCompTree.leafCount_node {n : ℕ} (x y : Fin n) (l r : RawCompTree n) :
    (RawCompTree.node x y l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Evaluate a `RawCompTree` on an input assignment `xs : Fin n → β`, returning the chosen index. -/
def RawCompTree.eval {n : ℕ} {β : Type*} [LinearOrder β] : RawCompTree n → (Fin n → β) → Fin n
  | .leaf i, _ => i
  | .node x y l r, xs => if xs x < xs y then l.eval xs else r.eval xs

@[simp, grind =] lemma RawCompTree.eval_leaf {n : ℕ} {β : Type*} [LinearOrder β]
    (i : Fin n) (xs : Fin n → β) : (RawCompTree.leaf i).eval xs = i := rfl
@[simp, grind =] lemma RawCompTree.eval_node {n : ℕ} {β : Type*} [LinearOrder β]
    (x y : Fin n) (l r : RawCompTree n) (xs : Fin n → β) :
    (RawCompTree.node x y l r).eval xs = if xs x < xs y then l.eval xs else r.eval xs := rfl

/-- Number of comparisons performed by a `RawCompTree` along the path followed by `xs`. -/
def RawCompTree.evalCost {n : ℕ} {β : Type*} [LinearOrder β] : RawCompTree n → (Fin n → β) → ℕ
  | .leaf _, _ => 0
  | .node x y l r, xs => 1 + if xs x < xs y then l.evalCost xs else r.evalCost xs

@[simp, grind =] lemma RawCompTree.evalCost_leaf {n : ℕ} {β : Type*} [LinearOrder β]
    (i : Fin n) (xs : Fin n → β) : (RawCompTree.leaf i).evalCost xs = 0 := rfl
@[simp, grind =] lemma RawCompTree.evalCost_node {n : ℕ} {β : Type*} [LinearOrder β]
    (x y : Fin n) (l r : RawCompTree n) (xs : Fin n → β) :
    (RawCompTree.node x y l r).evalCost xs =
      1 + if xs x < xs y then l.evalCost xs else r.evalCost xs := rfl

/-- Along every input assignment, the path comparison count is bounded by `t.depth`. -/
theorem RawCompTree.evalCost_le_depth {n : ℕ} {β : Type*} [LinearOrder β]
    (t : RawCompTree n) (xs : Fin n → β) : t.evalCost xs ≤ t.depth := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | node _ _ _ _ _ _ => simp only [RawCompTree.evalCost, RawCompTree.depth]; split_ifs <;> omega

/-- `t.SelectsRank r` states that on every injective assignment `xs : Fin n → ℕ`, `t.eval xs`
returns the index with exactly `r` strictly smaller elements. -/
def RawCompTree.SelectsRank {n : ℕ} (t : RawCompTree n) (r : ℕ) : Prop :=
  ∀ xs : Fin n → ℕ, Function.Injective xs →
    (Finset.univ.filter (fun j : Fin n ↦ xs j < xs (t.eval xs))).card = r

@[simp] lemma RawCompTree.selectsRank_iff {n : ℕ} {t : RawCompTree n} {r : ℕ} :
    t.SelectsRank r ↔ ∀ xs : Fin n → ℕ, Function.Injective xs →
      (Finset.univ.filter (fun j : Fin n ↦ xs j < xs (t.eval xs))).card = r := Iff.rfl

private lemma rawCompTree_eval_comp_strictMono {n : ℕ} {α β : Type*} [LinearOrder α]
    [LinearOrder β] (t : RawCompTree n) (xs : Fin n → α) (f : α → β)
    (hf : StrictMonoOn f (Set.range xs)) :
    t.eval (f ∘ xs) = t.eval xs := by
  induction t with
  | leaf _ => rfl
  | node x y _ _ ihl ihr =>
    simp only [RawCompTree.eval, Function.comp_apply]
    have hx : xs x ∈ Set.range xs := ⟨x, rfl⟩
    have hy : xs y ∈ Set.range xs := ⟨y, rfl⟩
    have hcmp : (f (xs x) < f (xs y)) ↔ (xs x < xs y) :=
      ⟨fun hlt ↦ by
        rcases lt_trichotomy (xs x) (xs y) with h | heq | h
        · exact h
        · rw [heq] at hlt; exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (lt_asymm hlt (hf hy hx h)), hf hx hy⟩
    by_cases h : xs x < xs y <;> simp [h, hcmp.mpr, mt hcmp.mp, ihl, ihr]

/-- Rank invariance for `RawCompTree.SelectsRank`: any tree selecting 0-based rank `r` on injective
`ℕ`-assignments selects 0-based rank `r` on injective assignments into any `LinearOrder β`. -/
theorem RawCompTree.card_filter_lt_eval_of_selectsRank {n r : ℕ} {t : RawCompTree n}
    (ht : t.SelectsRank r) {β : Type*} [LinearOrder β] (xs : Fin n → β)
    (hxs : Function.Injective xs) :
    (Finset.univ.filter (fun j : Fin n ↦ xs j < xs (t.eval xs))).card = r := by
  let rk : β → ℕ := fun b ↦ (Finset.univ.filter (fun j : Fin n ↦ xs j < b)).card
  have hrk : StrictMonoOn rk (Set.range xs) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hij], by simp⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk hij
  have hinj : Function.Injective (rk ∘ xs) := fun i j hij ↦ hxs (hrk.injOn ⟨i, rfl⟩ ⟨j, rfl⟩ hij)
  have h1 := ht (rk ∘ xs) hinj
  rw [rawCompTree_eval_comp_strictMono t xs rk hrk] at h1
  rw [← h1]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨hrk ⟨j, rfl⟩ ⟨t.eval xs, rfl⟩, fun hlt ↦ by
    rcases lt_trichotomy (xs j) (xs (t.eval xs)) with h | heq | h
    · exact h
    · rw [heq] at hlt; exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (lt_asymm hlt (hrk ⟨t.eval xs, rfl⟩ ⟨j, rfl⟩ h))⟩

/-- Unfold a DAG certificate `prog` from node `idx` under parameter environment
`env : Fin m → Fin n` into an explicit binary comparison decision tree `RawCompTree n`. -/
def unfoldRawCompTree {n : ℕ} (prog : PosTrie CertFn) (hn : 0 < n) :
    ℕ → ℕ → (m : ℕ) → (Fin m → Fin n) → RawCompTree n
  | 0, _, _, _ => .leaf ⟨0, hn⟩
  | fuel + 1, idx, m, env =>
    match prog.get idx with
    | none => .leaf ⟨0, hn⟩
    | some (.ret _ _ retIdx _) =>
      if h : retIdx < m then .leaf (env ⟨retIdx, h⟩) else .leaf ⟨0, hn⟩
    | some (.cmp _ _ x y clt alt cgt agt _ _ _) =>
      if hxy : x < m ∧ y < m then
        .node (env ⟨x, hxy.1⟩) (env ⟨y, hxy.2⟩)
          (unfoldRawCompTree prog hn fuel clt alt.length fun i ↦
            if ha : argAt alt i.1 < m then env ⟨argAt alt i.1, ha⟩ else ⟨0, hn⟩)
          (unfoldRawCompTree prog hn fuel cgt agt.length fun i ↦
            if ha : argAt agt i.1 < m then env ⟨argAt agt i.1, ha⟩ else ⟨0, hn⟩)
      else
        .leaf ⟨0, hn⟩

/-- Unfolding `unfoldRawCompTree` at a `.ret` node. -/
lemma unfoldRawCompTree_succ_of_get_ret {n : ℕ} {prog : PosTrie CertFn} (hn : 0 < n)
    {idx m' rk retIdx : ℕ} {ps : List (List ℕ)}
    (h : prog.get idx = some (.ret m' rk retIdx ps)) (fuel m : ℕ) (env : Fin m → Fin n) :
    unfoldRawCompTree prog hn (fuel + 1) idx m env =
      if hr : retIdx < m then .leaf (env ⟨retIdx, hr⟩) else .leaf ⟨0, hn⟩ := by
  simp [unfoldRawCompTree, h]

/-- Unfolding `unfoldRawCompTree` at a `.cmp` node. -/
lemma unfoldRawCompTree_succ_of_get_cmp {n : ℕ} {prog : PosTrie CertFn} (hn : 0 < n)
    {idx m' rk x y clt cgt cb lc : ℕ} {alt agt : List ℕ} {ps : List (List ℕ)}
    (h : prog.get idx = some (.cmp m' rk x y clt alt cgt agt cb lc ps))
    (fuel m : ℕ) (env : Fin m → Fin n) :
    unfoldRawCompTree prog hn (fuel + 1) idx m env =
      if hxy : x < m ∧ y < m then
        .node (env ⟨x, hxy.1⟩) (env ⟨y, hxy.2⟩)
          (unfoldRawCompTree prog hn fuel clt alt.length fun i ↦
            if ha : argAt alt i.1 < m then env ⟨argAt alt i.1, ha⟩ else ⟨0, hn⟩)
          (unfoldRawCompTree prog hn fuel cgt agt.length fun i ↦
            if ha : argAt agt i.1 < m then env ⟨argAt agt i.1, ha⟩ else ⟨0, hn⟩)
      else .leaf ⟨0, hn⟩ := by
  simp [unfoldRawCompTree, h]

/-- Compatibility of `selectArgs` with `List.ofFn (xs ∘ env)`. -/
lemma selectArgs_ofFn_env {n m cm : ℕ} {β : Type*} (hn : 0 < n) (xs : Fin n → β)
    (env : Fin m → Fin n) (args : List ℕ) (hLen : args.length = cm) (hLt : ∀ a ∈ args, a < m) :
    selectArgs (List.ofFn (xs ∘ env)) args =
      some (List.ofFn (xs ∘ fun i : Fin cm ↦
        if ha : argAt args i.1 < m then env ⟨argAt args i.1, ha⟩ else ⟨0, hn⟩)) := by
  rcases selectArgs_of_bounds (List.ofFn (xs ∘ env)) args
    (fun a ha ↦ by simp [hLt a ha]) with ⟨ys, hysLen, hsel, hysGet⟩
  rw [hsel, Option.some.injEq]
  apply List.ext_getElem
  · simp [hysLen, hLen]
  · intro i _ _
    have hiArgs : i < args.length := by omega
    rw [hysGet i hiArgs, List.getElem_ofFn, List.getElem_ofFn]
    dsimp only [Function.comp_apply]
    simp [argAt_eq_getElem args i hiArgs, hLt args[i] (List.getElem_mem hiArgs)]

end Papers.arxiv_2610_18740
