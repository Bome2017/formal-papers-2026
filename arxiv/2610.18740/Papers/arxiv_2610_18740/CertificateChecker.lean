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

public import Papers.arxiv_2610_18740.CertificateProgram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-!
# Verified Static Checker for Selection DAG Certificates

Executable static checker for selection DAG certificates and its soundness, worst-case comparison
bound, and explicit binary comparison-tree unfolding theorems (with syntactic leaf-count tracking)
from Section 3 and Section 5 of `arXiv:2610.18740v1`.

## Main declarations

- `Papers.arxiv_2610_18740.checkNode`, `Papers.arxiv_2610_18740.checkSubtrie`,
  `Papers.arxiv_2610_18740.checkCertTrie`, `Papers.arxiv_2610_18740.checkCertTrieLeaves`:
  executable static checker for selection DAG certificates and unfolded syntactic leaf counts.
- `Papers.arxiv_2610_18740.selectsWithin_of_checkCertTrie`: soundness and worst-case comparison
  bound for accepted selection DAG certificates.
- `Papers.arxiv_2610_18740.exists_rawCompTree_of_checkCertTrie`,
  `Papers.arxiv_2610_18740.exists_rawCompTree_leaves_of_checkCertTrieLeaves`: unfolding of
  accepted DAG certificates into explicit `RawCompTree`s with bounded depth and leaf count.

## Source correspondence

`selection-7-of-16.tex` (`arXiv:2610.18740v1`): Section 3
(`\label{sec:cert}`, `\label{sec:static}`, Rules 1–5) and Section 5 (`\label{rem:leafcount}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_18740

/-! ### Executable Static Checker -/

/-- Test whether `u < v` follows from `ps` together with `x < y` (where `ry = rowAt ps y`). -/
def ltAfterFast (ps : List (List ℕ)) (ry : List ℕ) (x y u v : ℕ) : Bool :=
  let ru := rowAt ps u
  memNat v ru || ((Nat.beq u x || memNat x ru) && (Nat.beq y v || memNat v ry))

/-- Count `k < m` satisfying `p k = true`. -/
def countRange : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, p => cond (p k) (1 + countRange k p) (countRange k p)

/-- Check that all entries of `args` are `< m` and pairwise distinct. -/
def argsValid (m : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => Nat.blt a m && !memNat a as && argsValid m as

/-- Verify safe discarding on elements `< k` not in `args`, returning `some droppedBelow` (or `none`
if any discarded element fails to have at least `m - r` successors or `r + 1` predecessors). -/
def chkDrop (ps : List (List ℕ)) (ry : List ℕ) (m r x y : ℕ) (args : List ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | u + 1 =>
    match chkDrop ps ry m r x y args u with
    | none => none
    | some db =>
      if memNat u args then some db
      else
        let ru := rowAt ps u
        let uLeX := Nat.beq u x || memNat x ru
        let ns := countRange m (fun v ↦ memNat v ru || (uLeX && (Nat.beq y v || memNat v ry)))
        if Nat.ble m (ns + r) then some (db + 1)
        else
          let yLeU := Nat.beq y u || memNat u ry
          let np := countRange m (fun v ↦
            let rv := rowAt ps v
            memNat u rv || ((Nat.beq v x || memNat x rv) && yLeU))
          if Nat.ble (r + 1) np then some db
          else none

/-- Verify one row of a callee's precondition against `ltAfterFast`. -/
def chkPreRow (ps : List (List ℕ)) (ry : List ℕ) (x y cm au : ℕ) (args : List ℕ) : List ℕ → Bool
  | [] => true
  | cv :: cvs =>
    Nat.blt cv cm && ltAfterFast ps ry x y au (argAt args cv) &&
      chkPreRow ps ry x y cm au args cvs

/-- Verify all rows of a callee's precondition `cPreRows` under argument mapping `args`. -/
def chkPreRows (ps : List (List ℕ)) (ry : List ℕ) (x y cm : ℕ) (args : List ℕ) :
    List ℕ → List (List ℕ) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | au :: aus, row :: rows =>
    chkPreRow ps ry x y cm au args row && chkPreRows ps ry x y cm args aus rows

/-- Verify one comparison outcome branch (`x < y` calling `callee` with `args`), returning
`(calleeCost, calleeLeaves)` on acceptance (checking topological acyclicity `idx < callee <
maxNodes`, distinct in-bounds arguments, safe discarding, rank adjustment, and precondition
entailment). -/
def chkBranch (prog : PosTrie CertFn) (maxNodes idx m r x y callee : ℕ) (args : List ℕ)
    (ps : List (List ℕ)) : Option (ℕ × ℕ) :=
  if !(Nat.blt idx callee && Nat.blt callee maxNodes) then none
  else
    match prog.get callee with
    | none => none
    | some cfn =>
      let cm := cfn.arity
      if !(Nat.beq args.length cm && argsValid m args) then none
      else
        let ry := rowAt ps y
        match chkDrop ps ry m r x y args m with
        | none => none
        | some db =>
          if !(Nat.beq (cfn.rank + db) r &&
              chkPreRows ps ry x y cm args args cfn.preRows) then
            none
          else some (cfn.costBound, cfn.leafCount)

/-- Check return/comparison validity, cost recurrence, and leaf-count recurrence at `idx`. -/
def checkNode (prog : PosTrie CertFn) (maxNodes idx : ℕ) : CertFn → Bool
  | .ret m r retIdx ps =>
    Nat.blt retIdx m && Nat.blt r m &&
    Nat.beq (countRange m (fun v ↦ hasRel ps v retIdx)) r &&
    Nat.beq (countRange m (fun v ↦ hasRel ps retIdx v) + 1 + r) m
  | .cmp m r x y clt alt cgt agt cost leaves ps =>
    Nat.blt r m && Nat.blt x m && Nat.blt y m && !Nat.beq x y &&
    !hasRel ps x y && !hasRel ps y x &&
    match chkBranch prog maxNodes idx m r x y clt alt ps,
          chkBranch prog maxNodes idx m r y x cgt agt ps with
    | some (c1, l1), some (c2, l2) =>
      Nat.beq cost (1 + max c1 c2) && Nat.beq leaves (l1 + l2)
    | _, _ => false

/-- Recursively check all entries in a subtrie located at global index `offset + stride * k`.
Supports modular subtree `rfl` lemmas on large certificates. -/
def checkSubtrie (prog : PosTrie CertFn) (maxNodes offset stride : ℕ) : PosTrie CertFn → Bool
  | .leaf => true
  | .node val l r =>
    let okVal := match val with
      | none => true
      | some fn => Nat.blt offset maxNodes && checkNode prog maxNodes offset fn
    okVal &&
      checkSubtrie prog maxNodes (offset + stride) (2 * stride) l &&
      checkSubtrie prog maxNodes (offset + 2 * stride) (2 * stride) r

/-- Equation lemma for `checkSubtrie` on an empty leaf. -/
@[simp] theorem checkSubtrie_leaf (prog : PosTrie CertFn) (maxNodes offset stride : ℕ) :
    checkSubtrie prog maxNodes offset stride .leaf = true := rfl

/-- Equation lemma for `checkSubtrie` on a populated internal node. -/
@[simp] theorem checkSubtrie_node_some (prog : PosTrie CertFn) (maxNodes offset stride : ℕ)
    (fn : CertFn) (l r : PosTrie CertFn) :
    checkSubtrie prog maxNodes offset stride (.node (some fn) l r) =
      ((Nat.blt offset maxNodes && checkNode prog maxNodes offset fn) &&
        checkSubtrie prog maxNodes (offset + stride) (2 * stride) l &&
        checkSubtrie prog maxNodes (offset + 2 * stride) (2 * stride) r) := rfl

/-- Top-level static certificate checker for problem `(rootN, rootR)` within budget `maxW`. -/
def checkCertTrie (prog : PosTrie CertFn) (maxNodes rootN rootR maxW : ℕ) : Bool :=
  Nat.blt 0 rootN &&
  match prog.get 0 with
  | none => false
  | some fn0 =>
    Nat.beq fn0.arity rootN && Nat.beq fn0.rank rootR && Nat.ble fn0.costBound maxW &&
    fn0.preRows.isEmpty && checkSubtrie prog maxNodes 0 1 prog

/-- Establish `checkCertTrie` from a verified `checkSubtrie` certificate and root header check. -/
theorem checkCertTrie_of_subtrie {prog : PosTrie CertFn} {maxNodes rootN rootR maxW : ℕ}
    {fn0 : CertFn} (h0 : prog.get 0 = some fn0)
    (hsub : checkSubtrie prog maxNodes 0 1 prog = true)
    (hhdr : (Nat.blt 0 rootN && Nat.beq fn0.arity rootN && Nat.beq fn0.rank rootR &&
      Nat.ble fn0.costBound maxW && fn0.preRows.isEmpty) = true) :
    checkCertTrie prog maxNodes rootN rootR maxW = true := by
  simpa only [checkCertTrie, h0, hsub, Bool.and_true, Bool.and_assoc] using hhdr

/-- Static checker additionally certifying that the unfolded syntactic leaf count is at most
`maxLeaves`. -/
def checkCertTrieLeaves (prog : PosTrie CertFn) (maxNodes rootN rootR maxW maxLeaves : ℕ) : Bool :=
  checkCertTrie prog maxNodes rootN rootR maxW &&
  match prog.get 0 with | none => false | some fn0 => Nat.ble fn0.leafCount maxLeaves

/-- Establish `checkCertTrieLeaves` from `checkCertTrie` and a root leaf-count bound. -/
theorem checkCertTrieLeaves_of_checkCertTrie {prog : PosTrie CertFn}
    {maxNodes rootN rootR maxW maxLeaves : ℕ} {fn0 : CertFn}
    (hc : checkCertTrie prog maxNodes rootN rootR maxW = true)
    (h0 : prog.get 0 = some fn0) (hl : Nat.ble fn0.leafCount maxLeaves = true) :
    checkCertTrieLeaves prog maxNodes rootN rootR maxW maxLeaves = true := by
  simp [checkCertTrieLeaves, hc, h0, hl]

/-! ### Proof of Soundness and Comparison Bound -/

private lemma countRange_eq_range_card :
    ∀ (m : ℕ) (p : ℕ → Bool),
      countRange m p = ((Finset.range m).filter (fun k ↦ p k = true)).card
  | 0, _ => by simp [countRange]
  | m + 1, p => by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [countRange, countRange_eq_range_card m p]
    cases hp : p m
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.cond_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]; omega

private lemma countRange_eq_card (m : ℕ) (p : ℕ → Bool) :
    countRange m p = (Finset.univ.filter (fun i : Fin m ↦ p i.1 = true)).card := by
  rw [countRange_eq_range_card]
  have hmap :
      (Finset.univ.filter (fun i : Fin m ↦ p i.1 = true)).map
        ⟨Fin.val, Fin.val_injective⟩ = (Finset.range m).filter (fun k ↦ p k = true) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨i.isLt, hi⟩, fun ⟨hk, hpk⟩ ↦ ⟨⟨k, hk⟩, hpk, rfl⟩⟩
  rw [← hmap, Finset.card_map]

private lemma checkNode_of_checkSubtrie (prog : PosTrie CertFn) (maxNodes : ℕ) :
    ∀ (t : PosTrie CertFn) (offset stride k : ℕ) (fn : CertFn),
      checkSubtrie prog maxNodes offset stride t = true →
      t.get k = some fn →
      offset + stride * k < maxNodes ∧ checkNode prog maxNodes (offset + stride * k) fn = true
  | .leaf, _, _, _, _, _, hget => by simp at hget
  | .node val l r, offset, stride, k, fn, hsub, hget => by
    simp only [checkSubtrie, Bool.and_eq_true] at hsub
    rcases hsub with ⟨⟨hokVal, hsubL⟩, hsubR⟩
    simp only [PosTrie.get_node] at hget
    by_cases hk0 : Nat.beq k 0 = true
    · simp only [hk0, ↓reduceIte] at hget
      have hk : k = 0 := Nat.beq_eq.mp hk0
      subst hk; subst hget
      simp only [Nat.blt_eq, Bool.and_eq_true] at hokVal
      simpa using hokVal
    · simp only [hk0] at hget
      have hkpos : k ≠ 0 := fun h ↦ hk0 (Nat.beq_eq.mpr h)
      change (if (Nat.beq ((k - 1) % 2) 0) = true then l.get ((k - 1) / 2)
        else r.get ((k - 1) / 2)) = some fn at hget
      by_cases hmod : Nat.beq ((k - 1) % 2) 0 = true
      · simp only [hmod, ↓reduceIte] at hget
        have hm0 : (k - 1) % 2 = 0 := Nat.beq_eq.mp hmod
        have ih := checkNode_of_checkSubtrie prog maxNodes l (offset + stride) (2 * stride)
          ((k - 1) / 2) fn hsubL hget
        have hk_eq : 1 + 2 * ((k - 1) / 2) = k := by omega
        have heq : offset + stride + 2 * stride * ((k - 1) / 2) = offset + stride * k := by
          conv_rhs => rw [← hk_eq]
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm stride 2, Nat.add_assoc]
        rwa [heq] at ih
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hget
        have hm1 : (k - 1) % 2 ≠ 0 := fun h ↦ hmod (Nat.beq_eq.mpr h)
        have ih := checkNode_of_checkSubtrie prog maxNodes r (offset + 2 * stride) (2 * stride)
          ((k - 1) / 2) fn hsubR hget
        have hk_eq : 2 + 2 * ((k - 1) / 2) = k := by omega
        have heq : offset + 2 * stride + 2 * stride * ((k - 1) / 2) = offset + stride * k := by
          conv_rhs => rw [← hk_eq]
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm stride 2, Nat.add_assoc]
        rwa [heq] at ih

private def PreconditionHolds {β : Type*} [LinearOrder β] (xs : List β) (ps : List (List ℕ)) :
    Prop :=
  ∀ u v : ℕ, (hu : u < xs.length) → (hv : v < xs.length) → hasRel ps u v = true → xs[u] < xs[v]

private lemma ltAfterFast_sound {β : Type*} [LinearOrder β] {xs : List β} {ps : List (List ℕ)}
    {x y : ℕ} (hx : x < xs.length) (hy : y < xs.length)
    (hPre : PreconditionHolds xs ps) (hxy : xs[x] < xs[y])
    {u v : ℕ} (hu : u < xs.length) (hv : v < xs.length)
    (hlt : ltAfterFast ps (rowAt ps y) x y u v = true) :
    xs[u] < xs[v] := by
  simp only [ltAfterFast, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ← hasRel_iff,
    memNat_eq_true] at hlt
  rcases hlt with huv | ⟨hux, hyv⟩
  · exact hPre u v hu hv huv
  · have h1 : xs[u] ≤ xs[x] := hux.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ le_of_lt (hPre u x hu hx h))
    have h2 : xs[y] ≤ xs[v] := hyv.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ le_of_lt (hPre y v hy hv h))
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hxy h2)

private lemma argsValid_iff {m : ℕ} :
    ∀ {args : List ℕ}, argsValid m args = true ↔ (∀ a ∈ args, a < m) ∧ args.Nodup
  | [] => by simp [argsValid]
  | a :: as => by
    simp only [argsValid, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', memNat_eq_false,
      argsValid_iff, List.mem_cons, List.nodup_cons]
    exact ⟨fun ⟨⟨ha, hnot⟩, has, hnodup⟩ ↦
      ⟨fun x hx ↦ hx.elim (· ▸ ha) (has x), hnot, hnodup⟩,
      fun ⟨hall, hnot, hnodup⟩ ↦
      ⟨⟨hall a (Or.inl rfl), hnot⟩, fun x hx ↦ hall x (Or.inr hx), hnodup⟩⟩

private lemma chkPreRow_sound {ps : List (List ℕ)} {ry : List ℕ} {x y cm au : ℕ} {args : List ℕ} :
    ∀ {row : List ℕ},
      chkPreRow ps ry x y cm au args row = true →
      ∀ v ∈ row, v < cm ∧ ltAfterFast ps ry x y au (argAt args v) = true
  | [], _, _, hv => nomatch hv
  | _ :: _, h, v, hv => by
    simp only [chkPreRow, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hv with rfl | hv'
    exacts [h.1, chkPreRow_sound h.2 v hv']

private lemma chkPreRows_sound {ps : List (List ℕ)} {ry : List ℕ} {x y cm : ℕ} {args : List ℕ} :
    ∀ {remArgs : List ℕ} {rows : List (List ℕ)} {u v : ℕ},
      chkPreRows ps ry x y cm args remArgs rows = true →
      hasRel rows u v = true →
      u < remArgs.length ∧ v < cm ∧
        ltAfterFast ps ry x y (argAt remArgs u) (argAt args v) = true
  | _, [], _, _, _, hrel => by simp at hrel
  | [], _ :: _, _, _, hchk, _ => by simp [chkPreRows] at hchk
  | _ :: _, row :: _, 0, v, hchk, hrel => by
    simp only [chkPreRows, Bool.and_eq_true] at hchk
    rw [hasRel_iff, rowAt_cons_zero] at hrel
    rcases chkPreRow_sound hchk.1 v hrel with ⟨hv, hlt⟩
    exact ⟨Nat.zero_lt_succ _, hv, hlt⟩
  | _ :: _, _ :: _, u + 1, _, hchk, hrel => by
    simp only [chkPreRows, Bool.and_eq_true] at hchk
    rw [hasRel_iff, rowAt_cons_succ, ← hasRel_iff] at hrel
    rcases chkPreRows_sound hchk.2 hrel with ⟨hu, hv, hlt⟩
    exact ⟨Nat.succ_lt_succ hu, hv, hlt⟩

private lemma chkBranch_eq_some {prog : PosTrie CertFn} {maxNodes idx m r a b callee : ℕ}
    {args : List ℕ} {ps : List (List ℕ)} {cCost cLeaves : ℕ}
    (h : chkBranch prog maxNodes idx m r a b callee args ps = some (cCost, cLeaves)) :
    idx < callee ∧ callee < maxNodes ∧ ∃ cfn db,
      prog.get callee = some cfn ∧
      args.length = cfn.arity ∧ (∀ z ∈ args, z < m) ∧ args.Nodup ∧
      chkDrop ps (rowAt ps b) m r a b args m = some db ∧
      cfn.rank + db = r ∧
      chkPreRows ps (rowAt ps b) a b cfn.arity args args cfn.preRows = true ∧
      cCost = cfn.costBound ∧ cLeaves = cfn.leafCount := by
  simp only [chkBranch] at h
  split_ifs at h with h1
  cases hg : prog.get callee with
  | none => simp [hg] at h
  | some cfn =>
    rw [hg] at h; dsimp only at h
    split_ifs at h with h2
    cases hd : chkDrop ps (rowAt ps b) m r a b args m with
    | none => simp [hd] at h
    | some db =>
      rw [hd] at h; dsimp only at h
      split_ifs at h with h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hb1 : (Nat.blt idx callee && Nat.blt callee maxNodes) = true := by
        revert h1; cases Nat.blt idx callee && Nat.blt callee maxNodes <;> simp
      have hb2 : (Nat.beq args.length cfn.arity && argsValid m args) = true := by
        revert h2; cases Nat.beq args.length cfn.arity && argsValid m args <;> simp
      have hb3 : (Nat.beq (cfn.rank + db) r &&
          chkPreRows ps (rowAt ps b) a b cfn.arity args args cfn.preRows) = true := by
        revert h3
        cases Nat.beq (cfn.rank + db) r &&
          chkPreRows ps (rowAt ps b) a b cfn.arity args args cfn.preRows <;> simp
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, argsValid_iff] at hb1 hb2 hb3
      exact ⟨hb1.1, hb1.2, cfn, db, rfl, hb2.1, hb2.2.1, hb2.2.2, rfl, hb3.1, hb3.2,
        h.1.symm, h.2.symm⟩

private lemma chkDrop_spec {ps : List (List ℕ)} {m r x y : ℕ} {args : List ℕ} :
    ∀ (k : ℕ), k ≤ m → ∀ {db : ℕ},
      chkDrop ps (rowAt ps y) m r x y args k = some db →
      (Finset.univ.filter (fun u : Fin m ↦
        u.1 < k ∧ ¬ (u.1 ∈ args) ∧
          m ≤ countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y u.1 v) + r)).card = db ∧
      ∀ u : Fin m, u.1 < k → u.1 ∉ args →
        m ≤ countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y u.1 v) + r ∨
        r + 1 ≤ countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y v u.1)
  | 0, _, db, h => by
    simp only [chkDrop, Option.some.injEq] at h; subst h
    exact ⟨by convert Finset.card_empty; ext u; simp, fun _ hu ↦ nomatch hu⟩
  | k + 1, hk, db, h => by
    simp only [chkDrop] at h
    cases hprev : chkDrop ps (rowAt ps y) m r x y args k with
    | none => simp [hprev] at h
    | some db0 =>
      rw [hprev] at h; dsimp only at h
      rcases chkDrop_spec k (by omega) hprev with ⟨hcard0, hall0⟩
      let pBelow : Fin m → Prop := fun u ↦
        ¬ (u.1 ∈ args) ∧ m ≤ countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y u.1 v) + r
      have hcard0' : (Finset.univ.filter (fun u : Fin m ↦ u.1 < k ∧ pBelow u)).card = db0 := hcard0
      have hsplit :
          Finset.univ.filter (fun u : Fin m ↦ u.1 < k + 1 ∧ pBelow u) =
            Finset.univ.filter (fun u : Fin m ↦ u.1 < k ∧ pBelow u) ∪
              if pBelow ⟨k, hk⟩ then {⟨k, hk⟩} else ∅ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨huk, hpu⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp huk).elim
          (fun hlt ↦ Or.inl ⟨hlt, hpu⟩)
          (fun heq ↦ Or.inr (by have hu_eq : u = ⟨k, hk⟩ := Fin.ext heq; subst hu_eq; simp [hpu])),
          fun h ↦ h.elim (fun ⟨hlt, hpu⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hpu⟩) fun hmem ↦ ?_⟩
        split_ifs at hmem with hpk
        · rw [Finset.mem_singleton.mp hmem]; exact ⟨Nat.lt_succ_self k, hpk⟩
        · nomatch hmem
      have hdisj : Disjoint (Finset.univ.filter (fun u : Fin m ↦ u.1 < k ∧ pBelow u))
          (if pBelow ⟨k, hk⟩ then ({⟨k, hk⟩} : Finset (Fin m)) else ∅) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2; split_ifs at hu2
        · rw [Finset.mem_singleton] at hu2; subst hu2
          exact Nat.lt_irrefl k (Finset.mem_filter.mp hu1).2.1
        · nomatch hu2
      by_cases hmem : memNat k args = true
      · simp only [hmem, ↓reduceIte, Option.some.injEq] at h; subst h
        have hkin : k ∈ args := memNat_eq_true.mp hmem
        have hnpk : ¬ pBelow ⟨k, hk⟩ := fun hp ↦ hp.1 hkin
        refine ⟨?_, fun u huk hnot ↦ (Nat.lt_succ_iff_lt_or_eq.mp huk).elim
          (fun hlt ↦ hall0 u hlt hnot) (fun heq ↦ False.elim (hnot (heq ▸ hkin)))⟩
        change (Finset.univ.filter (fun u : Fin m ↦ u.1 < k + 1 ∧ pBelow u)).card = db0
        simp only [hsplit, hnpk, ↓reduceIte, Finset.union_empty]; exact hcard0'
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
        have hknot : k ∉ args := memNat_eq_false.mp (Bool.eq_false_iff.mpr hmem)
        set ns := countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y k v)
        change (if Nat.ble m (ns + r) = true then some (db0 + 1) else _) = some db at h
        by_cases hns : Nat.ble m (ns + r) = true
        · simp only [hns, ↓reduceIte, Option.some.injEq] at h; subst h
          have hns' : m ≤ ns + r := Nat.ble_eq.mp hns
          have hpk : pBelow ⟨k, hk⟩ := ⟨hknot, hns'⟩
          refine ⟨?_, fun u huk hnot ↦ (Nat.lt_succ_iff_lt_or_eq.mp huk).elim
            (fun hlt ↦ hall0 u hlt hnot) (fun heq ↦ heq ▸ Or.inl hns')⟩
          change (Finset.univ.filter (fun u : Fin m ↦ u.1 < k + 1 ∧ pBelow u)).card = db0 + 1
          rw [hsplit, Finset.card_union_of_disjoint hdisj]
          simp only [hpk, ↓reduceIte, Finset.card_singleton]; omega
        · simp only [hns, Bool.false_eq_true, ↓reduceIte] at h
          have hnpk : ¬ pBelow ⟨k, hk⟩ := fun hp ↦ hns (Nat.ble_eq.mpr hp.2)
          set np := countRange m (fun v ↦ ltAfterFast ps (rowAt ps y) x y v k)
          change (if Nat.ble (r + 1) np = true then some db0 else none) = some db at h
          split_ifs at h with hnp
          simp only [Option.some.injEq] at h; subst h
          have hnp' : r + 1 ≤ np := Nat.ble_eq.mp hnp
          refine ⟨?_, fun u huk hnot ↦ (Nat.lt_succ_iff_lt_or_eq.mp huk).elim
            (fun hlt ↦ hall0 u hlt hnot) (fun heq ↦ heq ▸ Or.inr hnp')⟩
          change (Finset.univ.filter (fun u : Fin m ↦ u.1 < k + 1 ∧ pBelow u)).card = db0
          simp only [hsplit, hnpk, ↓reduceIte, Finset.union_empty]; exact hcard0'

private lemma branch_sound {β : Type*} [LinearOrder β] {prog : PosTrie CertFn} {maxNodes : ℕ}
    {idx m r a b callee cCost cLeaves : ℕ} {args : List ℕ} {ps : List (List ℕ)}
    (hr : r < m) (ha : a < m) (hb : b < m)
    (hBranch : chkBranch prog maxNodes idx m r a b callee args ps = some (cCost, cLeaves))
    (ih : ∀ cIdx < maxNodes, ∀ cfn, prog.get cIdx = some cfn → cfn.costBound ≤ cCost →
      ∀ (ys : List β) (fuel : ℕ),
        ys.length = cfn.arity → ys.Nodup → PreconditionHolds ys cfn.preRows →
        cfn.costBound + 1 ≤ fuel →
        ∃ ans subCost, evalCertTrie prog fuel cIdx ys = some (ans, subCost) ∧
          ans ∈ ys ∧ (ys.filter (· < ans)).length = cfn.rank ∧ subCost ≤ cfn.costBound)
    (xs : List β) (fuel : ℕ)
    (hLen : xs.length = m) (hNodup : xs.Nodup) (hPre : PreconditionHolds xs ps)
    (hab : xs[a]'(by omega) < xs[b]'(by omega)) (hFuel : cCost + 1 ≤ fuel) :
    ∃ subXs ans subCost,
      selectArgs xs args = some subXs ∧
      evalCertTrie prog fuel callee subXs = some (ans, subCost) ∧
      ans ∈ xs ∧ (xs.filter (· < ans)).length = r ∧ subCost ≤ cCost := by
  rcases chkBranch_eq_some hBranch with
    ⟨_, hcalleeLt, cfn, db, hget, hargLen, hargLt, hargNodup, hdrop, hdbEq, hchkPre, rfl, _⟩
  set cm := cfn.arity
  rcases selectArgs_of_bounds xs args (fun z hz ↦ by have := hargLt z hz; omega) with
    ⟨ys, hysLen, hsel, hysGet⟩
  have hysLen' : ys.length = cm := by omega
  let emb : Fin cm ↪ Fin m :=
    ⟨fun k ↦ ⟨args[k.1]'(by omega), hargLt _ (List.getElem_mem _)⟩, fun _ _ heq ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hargNodup).mp (Fin.mk.inj heq))⟩
  have hysNodup : ys.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    dsimp only at hij; rw [hysGet i.1 (by omega), hysGet j.1 (by omega)] at hij
    have hembEq : emb ⟨i.1, by omega⟩ = emb ⟨j.1, by omega⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hij)
    exact Fin.ext (Fin.mk.inj (emb.injective hembEq))
  have hysPre : PreconditionHolds ys cfn.preRows := by
    intro cu cv hcu hcv hrel
    rcases chkPreRows_sound hchkPre hrel with ⟨_, _, hltFast⟩
    rw [argAt_eq_getElem args cu (by omega), argAt_eq_getElem args cv (by omega)] at hltFast
    simpa [hysGet cu (by omega), hysGet cv (by omega)] using
      ltAfterFast_sound (by omega) (by omega) hPre hab
        (by have := hargLt args[cu] (List.getElem_mem _); omega)
        (by have := hargLt args[cv] (List.getElem_mem _); omega) hltFast
  rcases ih callee hcalleeLt cfn hget le_rfl ys fuel hysLen' hysNodup hysPre hFuel with
    ⟨ans, subCost, hev, hansYs, hrkYs, hsubCost⟩
  rcases List.mem_iff_getElem.mp hansYs with ⟨k0Nat, hk0Lt, hansEq⟩
  let k₀ : Fin cm := ⟨k0Nat, by omega⟩
  have hansEmb : xs[(emb k₀).1]'(by have := (emb k₀).2; omega) = ans := by
    dsimp only [k₀, emb, Function.Embedding.coeFn_mk]
    exact (hysGet k0Nat (by omega)).symm.trans hansEq
  refine ⟨ys, ans, subCost, hsel, hev, mem_of_selectArgs hsel ans hansYs, ?_, hsubCost⟩
  rw [length_filter_eq_card xs m hLen]
  rw [length_filter_eq_card ys cm hysLen'] at hrkYs
  simp only [decide_eq_true_eq] at hrkYs ⊢
  let f : Fin m → β := fun u ↦ xs[u.1]'(by omega)
  have hfInj : Function.Injective f := fun _ _ huv ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp huv)
  have hKeptBelow :
      (Finset.univ.filter (fun k : Fin cm ↦ f (emb k) < f (emb k₀))).card = cfn.rank := by
    rw [← hrkYs]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hansEmb]
    rw [hysGet k.1 (by omega)]; rfl
  rcases chkDrop_spec m le_rfl hdrop with ⟨hCardDb, hAllDrop⟩
  let pB : Fin m → Prop := fun u ↦
    m ≤ countRange m (fun v ↦ ltAfterFast ps (rowAt ps b) a b u.1 v) + r
  let D_below : Finset (Fin m) := Finset.univ.filter (fun u : Fin m ↦ u.1 ∉ args ∧ pB u)
  let D_above : Finset (Fin m) := Finset.univ.filter (fun u : Fin m ↦ u.1 ∉ args ∧ ¬ pB u)
  have hMemMapEmb : ∀ u : Fin m, u ∈ Finset.univ.map emb ↔ u.1 ∈ args := fun u ↦ by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun ⟨_, h⟩ ↦ h ▸ List.getElem_mem _, fun hu ↦
      let ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp hu; ⟨⟨k, by omega⟩, Fin.ext hkeq⟩⟩
  have hDisj1 : Disjoint (Finset.univ.map emb) D_below :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_filter.mp hu2).2.1 ((hMemMapEmb u).mp hu1)
  have hDisj2 : Disjoint (Finset.univ.map emb) D_above :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_filter.mp hu2).2.1 ((hMemMapEmb u).mp hu1)
  have hDisj3 : Disjoint D_below D_above :=
    Finset.disjoint_left.mpr fun _ hu1 hu2 ↦
      (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2.2
  have hUnion : Finset.univ.map emb ∪ D_below ∪ D_above = Finset.univ := by
    ext u
    simp only [Finset.mem_union, hMemMapEmb, D_below, D_above, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact if hin : u.1 ∈ args then Or.inl (Or.inl hin)
      else if hpb : pB u then Or.inl (Or.inr ⟨hin, hpb⟩) else Or.inr ⟨hin, hpb⟩
  have hCardDb' : D_below.card = db := by rw [← hCardDb]; congr 1; ext u; simp [D_below, pB]
  have hBelowRank :
      ∀ u ∈ D_below, (Finset.univ.filter (fun v : Fin m ↦ f v < f u)).card < r := by
    intro u hu
    simp only [D_below, pB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hnsLe :
        countRange m (fun v ↦ ltAfterFast ps (rowAt ps b) a b u.1 v) ≤
          (Finset.univ.filter (fun v : Fin m ↦ f u < f v)).card := by
      rw [countRange_eq_card]
      exact Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ltAfterFast_sound (by omega) (by omega) hPre hab (by omega) (by omega) hv
    have hDisjBA :
        Disjoint (Finset.univ.filter (fun v : Fin m ↦ f v < f u))
          (Finset.univ.filter (fun v : Fin m ↦ f u < f v)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hDisjU :
        Disjoint (Finset.univ.filter (fun v : Fin m ↦ f v < f u) ∪
          Finset.univ.filter (fun v : Fin m ↦ f u < f v)) {u} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ lt_irrefl _ h1) (fun ⟨_, h2⟩ ↦ lt_irrefl _ h2)
    have hc := Finset.card_le_card (Finset.subset_univ
      (Finset.univ.filter (fun v : Fin m ↦ f v < f u) ∪
        Finset.univ.filter (fun v : Fin m ↦ f u < f v) ∪ {u}))
    rw [Finset.card_union_of_disjoint hDisjU, Finset.card_union_of_disjoint hDisjBA,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    have := hu.2; omega
  have hAboveRank :
      ∀ u ∈ D_above, r + 1 ≤ (Finset.univ.filter (fun v : Fin m ↦ f v < f u)).card := by
    intro u hu
    simp only [D_above, pB, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hAllDrop u u.isLt hu.1 with hns | hnp
    · exact False.elim (hu.2 hns)
    · refine le_trans hnp ?_
      rw [countRange_eq_card]
      exact Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ltAfterFast_sound (by omega) (by omega) hPre hab (by omega) (by omega) hv
  simpa [f, hansEmb] using rank_preserved_of_discard hr hdbEq f hfInj emb k₀ hKeptBelow
    D_below D_above hDisj1 hDisj2 hDisj3 hUnion hCardDb' hBelowRank hAboveRank

private lemma node_sound_by_cost {β : Type*} [LinearOrder β] {prog : PosTrie CertFn} {maxNodes : ℕ}
    (hAll : ∀ idx < maxNodes, ∀ fn, prog.get idx = some fn →
      checkNode prog maxNodes idx fn = true) :
    ∀ (bound idx : ℕ), idx < maxNodes → ∀ fn, prog.get idx = some fn →
      fn.costBound ≤ bound →
      ∀ (xs : List β) (fuel : ℕ),
        xs.length = fn.arity → xs.Nodup → PreconditionHolds xs fn.preRows →
        fn.costBound + 1 ≤ fuel →
        ∃ ans cost, evalCertTrie prog fuel idx xs = some (ans, cost) ∧
          ans ∈ xs ∧ (xs.filter (· < ans)).length = fn.rank ∧ cost ≤ fn.costBound
  | bound, idx, hidx, fn, hget, hbound, xs, fuel, hLen, hNodup, hPre, hFuel => by
    have hNode := hAll idx hidx fn hget
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases fn with
      | ret m r retIdx ps =>
        simp only [CertFn.arity_ret, CertFn.rank_ret, CertFn.costBound_ret,
          CertFn.preRows_ret] at hLen hPre ⊢
        simp only [checkNode, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hNode
        rcases hNode with ⟨⟨⟨hretLt, _⟩, hpredEq⟩, hsuccEq⟩
        let ans := xs[retIdx]'(by omega)
        refine ⟨ans, 0, by
            rw [evalCertTrie_succ_of_get_ret hget]
            simp [hLen, List.getElem?_eq_getElem (by omega : retIdx < xs.length), ans],
          List.getElem_mem _, ?_, Nat.zero_le 0⟩
        rw [length_filter_eq_card xs m hLen]; simp only [decide_eq_true_eq]
        let Below : Finset (Fin m) := Finset.univ.filter (fun v : Fin m ↦ xs[v.1]'(by omega) < ans)
        let Above : Finset (Fin m) := Finset.univ.filter (fun v : Fin m ↦ ans < xs[v.1]'(by omega))
        have hrLe : r ≤ Below.card := by
          rw [← hpredEq, countRange_eq_card]
          exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, hPre v.1 retIdx (by omega) (by omega) (Finset.mem_filter.mp hv).2⟩
        have hsLe : countRange m (fun v ↦ hasRel ps retIdx v) ≤ Above.card := by
          rw [countRange_eq_card]
          exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, hPre retIdx v.1 (by omega) (by omega) (Finset.mem_filter.mp hv).2⟩
        have hDisjBA : Disjoint Below Above :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hDisjIdx : Disjoint (Below ∪ Above) {⟨retIdx, hretLt⟩} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter,
            Finset.mem_filter]
          exact fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ lt_irrefl ans h1) (fun ⟨_, h2⟩ ↦ lt_irrefl ans h2)
        have hc := Finset.card_le_card (Finset.subset_univ (Below ∪ Above ∪ {⟨retIdx, hretLt⟩}))
        rw [Finset.card_union_of_disjoint hDisjIdx, Finset.card_union_of_disjoint hDisjBA,
          Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
        change Below.card = r; omega
      | cmp m r x y clt alt cgt agt cost leaves ps =>
        simp only [CertFn.arity_cmp, CertFn.rank_cmp, CertFn.costBound_cmp,
          CertFn.preRows_cmp] at hbound hLen hPre hFuel ⊢
        simp only [checkNode, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hNode
        rcases hNode with ⟨⟨⟨⟨⟨⟨hrLt, hxLt⟩, hyLt⟩, hxyNeB⟩, _⟩, _⟩, hbr⟩
        have hxyNe : x ≠ y := fun h ↦ by subst h; simp at hxyNeB
        cases hb1 : chkBranch prog maxNodes idx m r x y clt alt ps with
        | none => simp [hb1] at hbr
        | some p1 =>
          cases hb2 : chkBranch prog maxNodes idx m r y x cgt agt ps with
          | none => simp [hb1, hb2] at hbr
          | some p2 =>
            rw [hb1, hb2] at hbr
            rcases p1 with ⟨c1, _⟩; rcases p2 with ⟨c2, _⟩
            simp only [Bool.and_eq_true, Nat.beq_eq] at hbr
            rcases hbr with ⟨hcostEq, _⟩
            cases bound with
            | zero => omega
            | succ bound' =>
              by_cases hcmp : xs[x]'(by omega) < xs[y]'(by omega)
              · rcases branch_sound hrLt hxLt hyLt hb1
                  (fun cIdx hcIdx cfn hcget _ ↦
                    node_sound_by_cost hAll bound' cIdx hcIdx cfn hcget (by omega))
                  xs fuel' hLen hNodup hPre hcmp (by omega) with
                  ⟨subXs, ans, subCost, hsel, hev, hansXs, hrkXs, hsubCost⟩
                refine ⟨ans, 1 + subCost, ?_, hansXs, hrkXs, by omega⟩
                rw [evalCertTrie_succ_of_get_cmp hget]
                simp [hLen, List.getElem?_eq_getElem (by omega : x < xs.length),
                  List.getElem?_eq_getElem (by omega : y < xs.length), hcmp, hsel, hev]
              · have hneVal : xs[x]'(by omega) ≠ xs[y]'(by omega) := fun heq ↦
                  hxyNe ((List.Nodup.getElem_inj_iff hNodup).mp heq)
                have hcmpGt : xs[y]'(by omega) < xs[x]'(by omega) :=
                  (lt_trichotomy (xs[x]'(by omega)) (xs[y]'(by omega))).resolve_left hcmp
                    |>.resolve_left hneVal
                rcases branch_sound hrLt hyLt hxLt hb2
                  (fun cIdx hcIdx cfn hcget _ ↦
                    node_sound_by_cost hAll bound' cIdx hcIdx cfn hcget (by omega))
                  xs fuel' hLen hNodup hPre hcmpGt (by omega) with
                  ⟨subXs, ans, subCost, hsel, hev, hansXs, hrkXs, hsubCost⟩
                refine ⟨ans, 1 + subCost, ?_, hansXs, hrkXs, by omega⟩
                rw [evalCertTrie_succ_of_get_cmp hget]
                simp [hLen, List.getElem?_eq_getElem (by omega : x < xs.length),
                  List.getElem?_eq_getElem (by omega : y < xs.length), hcmp, hsel, hev]

/-- Soundness and worst-case comparison bound for `checkCertTrie`: if the static checker accepts
`prog` for `(n, r, w)`, then `SelectsWithin prog n r w` holds. -/
theorem selectsWithin_of_checkCertTrie {prog : PosTrie CertFn} {maxNodes n r w : ℕ}
    (h : checkCertTrie prog maxNodes n r w = true) :
    SelectsWithin prog n r w := by
  simp only [checkCertTrie, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨_, h0⟩
  cases hget0 : prog.get 0 with
  | none => simp [hget0] at h0
  | some fn0 =>
    rw [hget0] at h0
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.isEmpty_iff] at h0
    rcases h0 with ⟨⟨⟨⟨har0, hrk0⟩, hcost0⟩, hpre0⟩, hsub⟩
    have hAll : ∀ idx < maxNodes, ∀ fn, prog.get idx = some fn →
        checkNode prog maxNodes idx fn = true := fun idx _ fn hget ↦ by
      simpa using (checkNode_of_checkSubtrie prog maxNodes prog 0 1 idx fn hsub hget).2
    have h0Lt : 0 < maxNodes := by
      simpa using (checkNode_of_checkSubtrie prog maxNodes prog 0 1 0 fn0 hsub hget0).1
    refine ⟨w + 1, fun xs hLen hNodup ↦ ?_⟩
    have hPre0 : PreconditionHolds xs fn0.preRows := by
      rw [hpre0]; intro u v _ _ hrel; simp at hrel
    rcases node_sound_by_cost hAll fn0.costBound 0 h0Lt fn0 hget0 le_rfl xs (w + 1)
      (by omega) hNodup hPre0 (by omega) with ⟨ans, cost, hev, hans, hrk, hcost⟩
    exact ⟨ans, cost, hev, hans, by omega, by omega⟩

/-! ### Unfolding Accepted DAG Programs into Explicit `RawCompTree`s -/

private lemma unfoldRawCompTree_spec {n : ℕ} {prog : PosTrie CertFn} {maxNodes : ℕ} (hn : 0 < n)
    (hAll : ∀ idx < maxNodes, ∀ fn, prog.get idx = some fn →
      checkNode prog maxNodes idx fn = true) :
    ∀ (bound idx : ℕ), idx < maxNodes → ∀ fn, prog.get idx = some fn → fn.costBound ≤ bound →
      ∀ (fuel m : ℕ), m = fn.arity → ∀ (env : Fin m → Fin n), fn.costBound + 1 ≤ fuel →
        (unfoldRawCompTree prog hn fuel idx m env).depth ≤ fn.costBound ∧
        (unfoldRawCompTree prog hn fuel idx m env).leafCount = fn.leafCount ∧
        ∀ (xs : Fin n → ℕ),
          evalCertTrie prog fuel idx (List.ofFn (xs ∘ env)) =
            some (xs ((unfoldRawCompTree prog hn fuel idx m env).eval xs),
              (unfoldRawCompTree prog hn fuel idx m env).evalCost xs)
  | bound, idx, hidx, fn, hget, hbound, fuel, m, hm, env, hFuel => by
    have hNode := hAll idx hidx fn hget
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases fn with
      | ret m' r retIdx ps =>
        simp only [CertFn.arity_ret, CertFn.costBound_ret, CertFn.leafCount_ret] at hm hFuel ⊢
        subst hm
        simp only [checkNode, Bool.and_eq_true, Nat.blt_eq] at hNode
        have hretLt : retIdx < m := hNode.1.1.1
        rw [unfoldRawCompTree_succ_of_get_ret hn hget]
        simp only [hretLt, ↓reduceDIte, RawCompTree.depth_leaf, RawCompTree.leafCount_leaf,
          le_refl, true_and]
        intro xs
        rw [evalCertTrie_succ_of_get_ret hget]
        simp [hretLt]
      | cmp m' r x y clt alt cgt agt cost leaves ps =>
        simp only [CertFn.arity_cmp, CertFn.costBound_cmp,
          CertFn.leafCount_cmp] at hm hbound hFuel ⊢
        subst hm
        simp only [checkNode, Bool.and_eq_true, Nat.blt_eq] at hNode
        rcases hNode with ⟨⟨⟨⟨⟨⟨_, hxLt⟩, hyLt⟩, _⟩, _⟩, _⟩, hbr⟩
        cases hb1 : chkBranch prog maxNodes idx m r x y clt alt ps with
        | none => simp [hb1] at hbr
        | some p1 =>
          cases hb2 : chkBranch prog maxNodes idx m r y x cgt agt ps with
          | none => simp [hb1, hb2] at hbr
          | some p2 =>
            rw [hb1, hb2] at hbr; rcases p1 with ⟨c1, l1⟩; rcases p2 with ⟨c2, l2⟩
            simp only [Bool.and_eq_true, Nat.beq_eq] at hbr; rcases hbr with ⟨hcostEq, hleavesEq⟩
            cases bound with
            | zero => omega
            | succ bound' =>
              rcases chkBranch_eq_some hb1 with
                ⟨_, hcltLt, flt, _, hg1, haltLen, haltLt, _, _, _, _, rfl, rfl⟩
              rcases chkBranch_eq_some hb2 with
                ⟨_, hcgtLt, fgt, _, hg2, hagtLen, hagtLt, _, _, _, _, rfl, rfl⟩
              rw [unfoldRawCompTree_succ_of_get_cmp hn hget]
              simp only [hxLt, hyLt, and_self, ↓reduceDIte]
              set envLt : Fin alt.length → Fin n := fun i ↦
                if ha : argAt alt i.1 < m then env ⟨argAt alt i.1, ha⟩ else ⟨0, hn⟩
              set envGt : Fin agt.length → Fin n := fun i ↦
                if ha : argAt agt i.1 < m then env ⟨argAt agt i.1, ha⟩ else ⟨0, hn⟩
              rcases unfoldRawCompTree_spec hn hAll bound' clt hcltLt flt hg1 (by omega)
                fuel' alt.length haltLen envLt (by omega) with ⟨hldepth, hlleaves, hlev⟩
              rcases unfoldRawCompTree_spec hn hAll bound' cgt hcgtLt fgt hg2 (by omega)
                fuel' agt.length hagtLen envGt (by omega) with ⟨hrdepth, hrleaves, hrev⟩
              refine ⟨by simp only [RawCompTree.depth_node]; omega,
                by simp only [RawCompTree.leafCount_node]; omega, fun xs ↦ ?_⟩
              rw [evalCertTrie_succ_of_get_cmp hget]
              simp only [List.length_ofFn, beq_self_eq_true, ↓reduceIte,
                List.getElem?_ofFn, hxLt, hyLt, ↓reduceDIte, Function.comp_apply]
              by_cases hcmp : xs (env ⟨x, hxLt⟩) < xs (env ⟨y, hyLt⟩)
              · simp only [hcmp, ↓reduceIte, RawCompTree.eval_node, RawCompTree.evalCost_node]
                rw [selectArgs_ofFn_env hn xs env alt rfl haltLt]; dsimp only; rw [hlev xs]
              · simp only [hcmp, ↓reduceIte, RawCompTree.eval_node, RawCompTree.evalCost_node]
                rw [selectArgs_ofFn_env hn xs env agt rfl hagtLt]; dsimp only; rw [hrev xs]

private lemma exists_rawCompTree_aux {prog : PosTrie CertFn} {maxNodes n r w : ℕ}
    (h : checkCertTrie prog maxNodes n r w = true) :
    ∃ (fn0 : CertFn) (t : RawCompTree n),
      prog.get 0 = some fn0 ∧ t.SelectsRank r ∧ t.depth ≤ w ∧ t.leafCount = fn0.leafCount := by
  simp only [checkCertTrie, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨hnPos, h0⟩
  cases hget0 : prog.get 0 with
  | none => simp [hget0] at h0
  | some fn0 =>
    rw [hget0] at h0
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.isEmpty_iff] at h0
    rcases h0 with ⟨⟨⟨⟨har0, hrk0⟩, hcost0⟩, hpre0⟩, hsub⟩
    have hAll : ∀ idx < maxNodes, ∀ fn, prog.get idx = some fn →
        checkNode prog maxNodes idx fn = true := fun idx _ fn hget ↦ by
      simpa using (checkNode_of_checkSubtrie prog maxNodes prog 0 1 idx fn hsub hget).2
    have h0Lt : 0 < maxNodes := by
      simpa using (checkNode_of_checkSubtrie prog maxNodes prog 0 1 0 fn0 hsub hget0).1
    rcases unfoldRawCompTree_spec hnPos hAll fn0.costBound 0 h0Lt fn0 hget0 le_rfl (w + 1) n
      har0.symm id (by omega) with ⟨htDepth, htLeaves, htEval⟩
    refine ⟨fn0, unfoldRawCompTree prog hnPos (w + 1) 0 n id, rfl, fun xs hxsInj ↦ ?_,
      by omega, htLeaves⟩
    have hPre0 : PreconditionHolds (List.ofFn xs) fn0.preRows := by
      rw [hpre0]; intro u v _ _ hrel; simp at hrel
    rcases node_sound_by_cost hAll fn0.costBound 0 h0Lt fn0 hget0 le_rfl (List.ofFn xs) (w + 1)
      (by simp [har0]) (List.nodup_ofFn.mpr hxsInj) hPre0 (by omega) with
      ⟨ans, cost, hev, _, hrk, _⟩
    have htEv := htEval xs; simp only [Function.comp_id] at htEv
    rw [htEv, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, _⟩
    rw [length_filter_eq_card (List.ofFn xs) n List.length_ofFn] at hrk
    rw [← hrk0, ← hrk]; congr 1; ext j; simp

/-- Every DAG certificate accepted by `checkCertTrie prog maxNodes n r w` unfolds into an explicit
binary comparison decision tree `RawCompTree n` selecting 0-based rank `r` with depth at most
`w`. -/
theorem exists_rawCompTree_of_checkCertTrie {prog : PosTrie CertFn} {maxNodes n r w : ℕ}
    (h : checkCertTrie prog maxNodes n r w = true) :
    ∃ t : RawCompTree n, t.SelectsRank r ∧ t.depth ≤ w :=
  let ⟨_, t, _, hSel, hDep, _⟩ := exists_rawCompTree_aux h; ⟨t, hSel, hDep⟩

/-- Every DAG certificate accepted by `checkCertTrieLeaves prog maxNodes n r w maxLeaves` unfolds
into an explicit `RawCompTree n` selecting 0-based rank `r` with depth at most `w` and syntactic
leaf count at most `maxLeaves`. -/
theorem exists_rawCompTree_leaves_of_checkCertTrieLeaves {prog : PosTrie CertFn}
    {maxNodes n r w maxLeaves : ℕ}
    (h : checkCertTrieLeaves prog maxNodes n r w maxLeaves = true) :
    ∃ t : RawCompTree n, t.SelectsRank r ∧ t.depth ≤ w ∧ t.leafCount ≤ maxLeaves := by
  simp only [checkCertTrieLeaves, Bool.and_eq_true] at h
  rcases exists_rawCompTree_aux h.1 with ⟨fn0, t, hget0, hSel, hDep, hLeaves⟩
  rw [hget0, Nat.ble_eq] at h
  exact ⟨t, hSel, hDep, hLeaves ▸ h.2⟩

end Papers.arxiv_2610_18740
