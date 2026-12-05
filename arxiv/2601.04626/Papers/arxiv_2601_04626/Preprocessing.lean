module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2601_04626.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Preprocessing: Coordinate Computation, Bucket Sort, and Nice Conversion

This module formalizes the $O(|T|)$ and $O(|T| + n)$ preprocessing steps of Biedl and Gokhale
(`arXiv:2601.04626`, `main.tex:172, 280, 315-324, 536, 663-665, 846-848`) in the `TimeM ℕ`
step-counting monad from `Cslib.Algorithms.Lean.TimeM`:

- **DFS coordinate computation (`ExplicitOrderedTree`, `dfsCoordsAux`, `time_dfsCoordsAux_le`)**:
  computing `(x(ν), xMax(ν), y(ν))` for all nodes of an ordered host tree $T$ in at most
  `2 * subtreeSize T u` steps (`O(|T|)`).
- **Bucket sorting (`bucketSortDescTime`, `bucketSortDescTime_spec`)**: sorting `n` vertices by
  decreasing integer keys in `0 .. maxKey` in exact time `2 * n + maxKey + 1` (`O(|T| + n)`),
  producing both the bottom-up enumeration $z_1, \dots, z_n$ (`exists_bottomUpOrder`) and the
  bottom-sorted list $L$.
- **Nice representation top-rank grouping (`niceTopRanksTime`, `niceTopRanksTime_spec`)**:
  $O(|T| + n)$ bucket-sort grouping assigning distinct per-top-node ranks used in Lemma `lem:nice`
  (`main.tex:315-324`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.Algorithms.Lean

/-! ### 1. Linear-Time DFS Coordinate Computation (`main.tex:280`) -/

section DFSCoords

/-- Explicit array-indexed rooted tree (children lists for `Fin m`) with depth bound for
computable DFS coordinate computation (`main.tex:280`). -/
structure ExplicitOrderedTree (m : ℕ) where
  /-- Root node index. -/
  root : Fin m
  /-- Ordered child list of each node. -/
  children : Fin m → List (Fin m)
  /-- Acyclicity / height witness: every child has strictly smaller height bound. -/
  height : Fin m → ℕ
  /-- Every child has strictly smaller `height` than its parent. -/
  height_child_lt : ∀ u : Fin m, ∀ c ∈ children u, height c < height u

/-- Recursive DFS computing `(x, xMax, y)` for a subtree starting from leaf counter `nextLeaf`,
charged in `TimeM ℕ` (1 tick per node visit and 1 tick per child edge). -/
def dfsCoordsAux {m : ℕ} (T : ExplicitOrderedTree m) (u : Fin m) (d nextLeaf : ℕ) :
    TimeM ℕ (List (Fin m × ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  match T.children u with
  | [] => do
    TimeM.tick 1
    pure ([(u, nextLeaf, nextLeaf, d)], nextLeaf, nextLeaf + 1)
  | _ :: _ => do
    TimeM.tick 1
    let (sub, mx, nxt) ← (T.children u).attach.foldlM
      (fun (st : List (Fin m × ℕ × ℕ × ℕ) × ℕ × ℕ) (x : {x : Fin m // x ∈ T.children u}) => do
        have : T.height x.1 < T.height u := T.height_child_lt u x.1 x.2
        let r ← dfsCoordsAux T x.1 (d + 1) st.2.2
        TimeM.tick 1
        pure (st.1 ++ r.1, r.2.1, r.2.2))
      ([], nextLeaf, nextLeaf)
    pure ((u, nextLeaf, mx, d) :: sub, mx, nxt)
termination_by T.height u

/-- Number of nodes visited in the subtree rooted at `u`. -/
def subtreeSize {m : ℕ} (T : ExplicitOrderedTree m) (u : Fin m) : ℕ :=
  1 + (T.children u).attach.foldl (fun acc ⟨c, hc⟩ =>
    have : T.height c < T.height u := T.height_child_lt u c hc
    acc + subtreeSize T c) 0
termination_by T.height u

private theorem subtreeSize_eq {m : ℕ} (T : ExplicitOrderedTree m) (u : Fin m) :
    subtreeSize T u = 1 + ((T.children u).map (subtreeSize T)).sum := by
  rw [subtreeSize]
  congr 1
  have hfold : ∀ (l : List (Fin m)) (hl : ∀ c ∈ l, c ∈ T.children u) (init : ℕ),
      (l.attachWith (fun x => x ∈ T.children u) hl).foldl
        (fun acc x => acc + subtreeSize T x.1) init =
        init + (l.map (subtreeSize T)).sum := by
    intro l hl init
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.attachWith_cons, List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      omega
  simpa [List.attach] using hfold (T.children u) (fun _ h => h) 0

private theorem time_foldlM_timeM {α β : Type*} (f : β → α → TimeM ℕ β) (l : List α) (init : β)
    (bound : α → ℕ) (hb : ∀ b a, a ∈ l → (f b a).time ≤ bound a) :
    (l.foldlM f init).time ≤ (l.map bound).sum := by
  induction l generalizing init with
  | nil => simp [TimeM.time_pure]
  | cons a t ih =>
    simp only [List.foldlM_cons, TimeM.time_bind, List.map_cons, List.sum_cons]
    have h1 := hb init a List.mem_cons_self
    have h2 := ih (f init a).ret (fun b x hx => hb b x (List.mem_cons_of_mem a hx))
    omega

/-- Exact inductive bound: `dfsCoordsAux` takes at most `2 * subtreeSize T u - 1` ticks. -/
theorem time_dfsCoordsAux_le_two_mul_sub_one {m : ℕ} (T : ExplicitOrderedTree m) (u : Fin m)
    (d nextLeaf : ℕ) :
    (dfsCoordsAux T u d nextLeaf).time + 1 ≤ 2 * subtreeSize T u := by
  induction hk : T.height u using Nat.strong_induction_on generalizing u d nextLeaf with
  | ind k ih =>
    rw [dfsCoordsAux]
    split
    · rename_i hc
      rw [subtreeSize_eq, hc]
      simp [TimeM.time_tick]
    · rename_i c cs hc
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hfold :
          ((T.children u).attach.foldlM
            (fun (st : List (Fin m × ℕ × ℕ × ℕ) × ℕ × ℕ) (x : {x : Fin m // x ∈ T.children u}) => do
              let r ← dfsCoordsAux T x.1 (d + 1) st.2.2
              TimeM.tick 1
              pure (st.1 ++ r.1, r.2.1, r.2.2))
            ([], nextLeaf, nextLeaf)).time ≤
          ((T.children u).attach.map (fun x => 2 * subtreeSize T x.1)).sum :=
        time_foldlM_timeM _ (T.children u).attach ([], nextLeaf, nextLeaf)
          (fun x => 2 * subtreeSize T x.1)
          (fun st x _ => by
            simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
            have hlt : T.height x.1 < k := hk ▸ T.height_child_lt u x.1 x.2
            have hsub := ih (T.height x.1) hlt x.1 (d + 1) st.2.2 rfl
            omega)
      have hsum : ((T.children u).attach.map (fun x => 2 * subtreeSize T x.1)).sum =
          2 * ((T.children u).map (subtreeSize T)).sum := by
        have h1 : (T.children u).attach.map (fun x => 2 * subtreeSize T x.1) =
            (T.children u).map (fun x => 2 * subtreeSize T x) := by
          have hgen : ∀ (l : List (Fin m)) (hl : ∀ c ∈ l, c ∈ T.children u),
              (l.attachWith (fun x => x ∈ T.children u) hl).map
                (fun x => 2 * subtreeSize T x.1) =
              l.map (fun x => 2 * subtreeSize T x) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ihs =>
              simp only [List.attachWith_cons, List.map_cons]
              rw [ihs]
          exact hgen (T.children u) (fun _ h => h)
        rw [h1]
        induction T.children u with
        | nil => simp
        | cons x xs ihs => simp [ihs]; omega
      rw [subtreeSize_eq]
      omega

/-- **Linear-time DFS coordinate computation (`main.tex:280`)**: computing coordinates for a
subtree of size `s` takes at most `2 * s` steps. -/
theorem time_dfsCoordsAux_le {m : ℕ} (T : ExplicitOrderedTree m) (u : Fin m) (d nextLeaf : ℕ) :
    (dfsCoordsAux T u d nextLeaf).time ≤ 2 * subtreeSize T u := by
  have := time_dfsCoordsAux_le_two_mul_sub_one T u d nextLeaf
  omega

end DFSCoords

/-! ### 2. Linear-Time Bucket Sort (`main.tex:172, 536, 664-665, 847-848`) -/

section BucketSort

/-- Bucket collection helper for `bucketSortDescTime`, collecting buckets `k, k - 1, ..., 0`. -/
def bucketCollectDesc {n : ℕ} (key : Fin n → ℕ) : ℕ → TimeM ℕ (List (Fin n))
  | 0 => do
    let b := (List.finRange n).filter (fun i => decide (key i = 0))
    TimeM.tick (1 + b.length)
    pure b
  | k + 1 => do
    let b := (List.finRange n).filter (fun i => decide (key i = k + 1))
    TimeM.tick (1 + b.length)
    let rest ← bucketCollectDesc key k
    pure (b ++ rest)

/-- Bucket-sorting `n` items with keys in `0 .. maxKey` into **decreasing** key order
(`main.tex:172, 536, 664-665, 847-848`), charged in `TimeM ℕ`:
`n` ticks to scatter items into buckets + `1 + |bucket_k|` ticks to collect each bucket. -/
def bucketSortDescTime {n : ℕ} (maxKey : ℕ) (key : Fin n → ℕ) : TimeM ℕ (List (Fin n)) := do
  TimeM.tick n
  bucketCollectDesc key maxKey

private theorem bucketCollectDesc_spec {n : ℕ} (key : Fin n → ℕ) (k : ℕ) :
    let res := bucketCollectDesc key k
    (∀ x ∈ res.ret, key x ≤ k) ∧
    res.ret.Pairwise (fun a b => key b ≤ key a) ∧
    res.ret.Perm ((List.finRange n).filter (fun i => decide (key i ≤ k))) ∧
    res.time = (k + 1) + res.ret.length := by
  induction k with
  | zero =>
    simp only [bucketCollectDesc, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      omega
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
      have hi' : key ((List.finRange n).filter (fun x => decide (key x = 0)))[i] = 0 := by
        have hm := List.getElem_mem hi
        simp only [List.mem_filter, decide_eq_true_eq] at hm
        exact hm.2
      have hj' : key ((List.finRange n).filter (fun x => decide (key x = 0)))[j] = 0 := by
        have hm := List.getElem_mem hj
        simp only [List.mem_filter, decide_eq_true_eq] at hm
        exact hm.2
      omega
    · have hfeq : (List.finRange n).filter (fun i => decide (key i = 0)) =
          (List.finRange n).filter (fun i => decide (key i ≤ 0)) := by
        congr 1; ext i; simp
      rw [hfeq]
  | succ k ih =>
    obtain ⟨hle, hpw, hperm, htime⟩ := ih
    simp only [bucketCollectDesc, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    set b := (List.finRange n).filter (fun i => decide (key i = k + 1))
    have hb_eq : ∀ x ∈ b, key x = k + 1 := fun x hx => by
      simp only [b, List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hxb | hxr
      · rw [hb_eq x hxb]
      · exact (hle x hxr).trans (Nat.le_succ k)
    · rw [List.pairwise_append]
      refine ⟨?_, hpw, fun x hxb y hyr => ?_⟩
      · refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
        rw [hb_eq _ (List.getElem_mem hi), hb_eq _ (List.getElem_mem hj)]
      · rw [hb_eq x hxb]
        exact (hle y hyr).trans (Nat.le_succ k)
    · have hpart : ((List.finRange n).filter (fun i => decide (key i ≤ k + 1))).Perm
          (b ++ (List.finRange n).filter (fun i => decide (key i ≤ k))) := by
        have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
        refine (List.perm_ext_iff_of_nodup (hnodup.filter _) ?_).mpr fun x => ?_
        · rw [List.nodup_append]
          refine ⟨hnodup.filter _, hnodup.filter _, fun y hy1 z hy2 h => ?_⟩
          subst h
          simp only [b, List.mem_filter, decide_eq_true_eq] at hy1 hy2
          omega
        · simp only [b, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          omega
      exact (List.Perm.append_left b hperm).trans hpart.symm
    · rw [htime, List.length_append]
      omega

/-- **Bucket-sort correctness and `O(maxKey + n)` time bound (`main.tex:172, 536, 664-665`)**:
sorting `n` vertices with keys `≤ maxKey` in decreasing order takes exact time `2 * n + maxKey + 1`
and returns a permutation of `List.finRange n` sorted in non-increasing key order. -/
theorem bucketSortDescTime_spec {n : ℕ} (maxKey : ℕ) (key : Fin n → ℕ)
    (hbound : ∀ i : Fin n, key i ≤ maxKey) :
    let res := bucketSortDescTime maxKey key
    res.ret.Perm (List.finRange n) ∧
    res.ret.Pairwise (fun a b => key b ≤ key a) ∧
    res.time = 2 * n + maxKey + 1 := by
  obtain ⟨_, hpw, hperm, htime⟩ := bucketCollectDesc_spec key maxKey
  have hfilt : (List.finRange n).filter (fun i => decide (key i ≤ maxKey)) = List.finRange n := by
    rw [List.filter_eq_self]
    intro i _
    exact decide_eq_true (hbound i)
  have hperm' : (bucketCollectDesc key maxKey).ret.Perm (List.finRange n) :=
    hfilt ▸ hperm
  have hlen : (bucketCollectDesc key maxKey).ret.length = n := by
    rw [hperm'.length_eq, List.length_finRange]
  simp only [bucketSortDescTime, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  exact ⟨hperm', hpw, by omega⟩

/-- Converting a permutation of `List.finRange n` into an equivalence `Fin n ≃ Fin n`. -/
noncomputable def permToEquiv {n : ℕ} (l : List (Fin n)) (hperm : l.Perm (List.finRange n)) :
    Fin n ≃ Fin n :=
  let hlen : l.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  Equiv.ofBijective (fun i : Fin n => l[i.val]'(hlen.symm ▸ i.isLt)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext this)

/-- **Bottom-up enumeration existence and `O(|T| + n)` bucket-sort construction (`main.tex:172`)**:
every finite RDV representation admits a bottom-up vertex enumeration `order : Fin n ≃ V`,
computable via `bucketSortDescTime` in time `2 * n + |W| + 1 = O(|T| + n)`. -/
theorem exists_bottomUpOrder {V W : Type*} [Fintype V] [Finite W] {G : SimpleGraph V}
    (R : RDVRep G W) :
    ∃ order : Fin (Fintype.card V) ≃ V, R.IsBottomUpOrder order := by
  classical
  let _ := Fintype.ofFinite W
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let key : Fin n → ℕ := fun i => R.depth (R.top (eV.symm i))
  have hbound : ∀ i : Fin n, key i ≤ Fintype.card W := fun i => by
    have hnodup := (R.isTree.isPath_pathTo R.root (R.top (eV.symm i))).support_nodup
    have hlen : (R.isTree.pathTo R.root (R.top (eV.symm i))).support.length =
        R.depth (R.top (eV.symm i)) + 1 := by
      rw [R.depth_eq, treeDepth_eq_length]
      exact SimpleGraph.Walk.length_support _
    have hcard := hnodup.length_le_card
    dsimp only [key]
    omega
  obtain ⟨hperm, hpw, _⟩ := bucketSortDescTime_spec (Fintype.card W) key hbound
  let l := (bucketSortDescTime (Fintype.card W) key).ret
  let σ : Fin n ≃ Fin n := permToEquiv l hperm
  refine ⟨σ.trans eV.symm, (R.isBottomUpOrder_iff).mpr fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hlen : l.length = n := by rw [hperm.length_eq, List.length_finRange]
    have hpw_ij := (List.pairwise_iff_getElem.mp hpw) i.val j.val (hlen.symm ▸ i.isLt)
      (hlen.symm ▸ j.isLt) hlt
    exact hpw_ij

end BucketSort

/-! ### 3. Linear-Time Top-Rank Grouping for Nice Conversion (`main.tex:315-324`) -/

section NicePreprocess

/-- Linear scan assigning consecutive ranks `0, 1, ...` to vertices sharing the same `topIdx`
in a list already sorted by decreasing `(topIdx z).val`. -/
def assignTopRanksAux {m n : ℕ} (topIdx : Fin n → Fin m) :
    List (Fin n) → Option (Fin m) → ℕ → (Fin n → ℕ) → TimeM ℕ (Fin n → ℕ)
  | [], _, _, acc => pure acc
  | z :: zs, prev, curRank, acc => do
    TimeM.tick 1
    let r := if prev = some (topIdx z) then curRank + 1 else 0
    assignTopRanksAux topIdx zs (some (topIdx z)) r (Function.update acc z r)

private theorem assignTopRanksAux_spec {m n : ℕ} (topIdx : Fin n → Fin m)
    (l : List (Fin n)) (prev : Option (Fin m)) (curRank : ℕ) (acc : Fin n → ℕ)
    (hnodup : l.Nodup)
    (hpw : l.Pairwise (fun a b => (topIdx b).val ≤ (topIdx a).val))
    (hprev : ∀ u, prev = some u → ∀ z ∈ l, (topIdx z).val ≤ u.val) :
    let res := assignTopRanksAux topIdx l prev curRank acc
    (∀ z, z ∉ l → res.ret z = acc z) ∧
    (∀ z ∈ l, ∀ u, prev = some u → topIdx z = u → curRank < res.ret z) ∧
    (∀ z ∈ l, ∀ w ∈ l, topIdx z = topIdx w → res.ret z = res.ret w → z = w) ∧
    res.time = l.length := by
  induction l generalizing prev curRank acc with
  | nil =>
    simp [assignTopRanksAux, TimeM.ret_pure, TimeM.time_pure]
  | cons x xs ih =>
    simp only [List.nodup_cons, List.pairwise_cons] at hnodup hpw
    set r := if prev = some (topIdx x) then curRank + 1 else 0 with hr_def
    have hprev' : ∀ u, some (topIdx x) = some u → ∀ z ∈ xs, (topIdx z).val ≤ u.val := by
      intro u hu z hz
      cases hu
      exact hpw.1 z hz
    obtain ⟨hunch, hgt, hinj, htime⟩ :=
      ih (some (topIdx x)) r (Function.update acc x r) hnodup.2 hpw.2 hprev'
    simp only [assignTopRanksAux, TimeM.ret_bind, TimeM.time_bind,
      TimeM.time_tick, List.length_cons, ← hr_def]
    have hrx : (assignTopRanksAux topIdx xs (some (topIdx x)) r
        (Function.update acc x r)).ret x = r := by
      rw [hunch x hnodup.1, Function.update_self]
    refine ⟨?_, ?_, ?_, by omega⟩
    · intro z hz
      simp only [List.mem_cons, not_or] at hz
      rw [hunch z hz.2, Function.update_of_ne hz.1]
    · intro z hz u hpu hzu
      rcases List.mem_cons.mp hz with rfl | hzx
      · rw [hrx]
        simp only [hr_def, hpu, hzu, ↓reduceIte]
        omega
      · have hle_x : (topIdx x).val ≤ u.val := hprev u hpu x List.mem_cons_self
        have hle_z : (topIdx z).val ≤ (topIdx x).val := hpw.1 z hzx
        have htop_eq : topIdx x = u := Fin.ext (by rw [hzu] at hle_z; omega)
        have hlt := hgt z hzx (topIdx x) rfl (hzu.trans htop_eq.symm)
        have hr_eq : r = curRank + 1 := by simp only [hr_def, hpu, htop_eq, ↓reduceIte]
        omega
    · intro z hz w hw htop hreq
      rcases List.mem_cons.mp hz with rfl | hzx <;> rcases List.mem_cons.mp hw with rfl | hwx
      · rfl
      · have hlt := hgt w hwx (topIdx z) rfl htop.symm
        rw [hrx] at hreq
        omega
      · have hlt := hgt z hzx (topIdx w) rfl htop
        rw [hrx] at hreq
        omega
      · exact hinj z hzx w hwx htop hreq

/-- **Linear-time top-rank grouping for Lemma `lem:nice` (`main.tex:315-324`)**: bucket-sorts `n`
vertices by their top node in `Fin m` and assigns injective per-top ranks in `3 * n + m + 1`
steps (`O(|T| + n)`). -/
def niceTopRanksTime {m n : ℕ} (topIdx : Fin n → Fin m) : TimeM ℕ (Fin n → ℕ) := do
  let sorted ← bucketSortDescTime m (fun z => (topIdx z).val)
  assignTopRanksAux topIdx sorted none 0 (fun _ => 0)

/-- Correctness and exact `3 * n + m + 1 = O(|T| + n)` runtime bound for `niceTopRanksTime`. -/
theorem niceTopRanksTime_spec {m n : ℕ} (topIdx : Fin n → Fin m) :
    let res := niceTopRanksTime topIdx
    (∀ z w : Fin n, topIdx z = topIdx w → res.ret z = res.ret w → z = w) ∧
    res.time = 3 * n + m + 1 := by
  obtain ⟨hperm, hpw, htime_bs⟩ := bucketSortDescTime_spec m (fun z => (topIdx z).val)
    (fun z => Nat.le_of_lt (topIdx z).isLt)
  let sorted := (bucketSortDescTime m (fun z => (topIdx z).val)).ret
  have hnodup : sorted.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hlen : sorted.length = n := by rw [hperm.length_eq, List.length_finRange]
  obtain ⟨_, _, hinj, htime_as⟩ := assignTopRanksAux_spec topIdx sorted none 0 (fun _ => 0)
    hnodup hpw (fun _ h => by cases h)
  simp only [niceTopRanksTime, TimeM.ret_bind, TimeM.time_bind]
  refine ⟨fun z w htop hreq => hinj z (hperm.mem_iff.mpr (List.mem_finRange z))
      w (hperm.mem_iff.mpr (List.mem_finRange w)) htop hreq, ?_⟩
  change (bucketSortDescTime m (fun z => (topIdx z).val)).time +
    (assignTopRanksAux topIdx sorted none 0 (fun _ => 0)).time = 3 * n + m + 1
  omega

end NicePreprocess

end Papers.arxiv_2601_04626
