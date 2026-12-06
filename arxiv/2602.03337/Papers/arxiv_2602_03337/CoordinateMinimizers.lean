module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.VigeminBasics

import Mathlib.Data.Finset.Card

/-!
# Coordinatewise Word Minimizers and Complexity Conjecture (Section 6)

This module formalizes the coordinatewise word-map minimizer generalization and open complexity
conjecture in Section 6 (`future.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and
Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
(`arXiv:2602.03337v1`):

1. **Coordinatewise word maps and minimizers**: `coordList`, `coordWordMap`, `coordVigemin`
   ($\min_g(x)$), and `coordPiCount` ($\pi_k^g(w)$), together with specialization to `vigemin` and
   `piCount` on XOR translations (`coordVigemin_xor_eq_vigemin`, `coordPiCount_xor_eq_piCount`) and
   order-isomorphism invariance (`coordVigemin_congr_order`, `coordPiCount_orderIso`).
2. **Bounds-checked unit-cost oracle RAM and complexity conjecture**: `RamStmt`, `RamMachine`,
   `ramExec` (enforcing explicit allocation bounds on every array load and store), and
   `CoordinateVigeminComplexityConjecture : Prop` stating that $\pi_k^g(w)$ is computable in
   $O(|\Sigma| \cdot k m^2)$ time and $O(k m)$ space.

## Main declarations

- `Papers.arxiv_2602_03337.coordWordMap`, `Papers.arxiv_2602_03337.coordVigemin`,
  `Papers.arxiv_2602_03337.coordPiCount`: coordinatewise word maps, leftmost minimizers, and
  counting function $\pi_k^g(w)$.
- `Papers.arxiv_2602_03337.coordVigemin_xor_eq_vigemin`,
  `Papers.arxiv_2602_03337.coordPiCount_xor_eq_piCount`,
  `Papers.arxiv_2602_03337.coordVigemin_congr_order`,
  `Papers.arxiv_2602_03337.coordPiCount_orderIso`: specialization to XOR keys and order
  invariance.
- `Papers.arxiv_2602_03337.RamStmt`, `Papers.arxiv_2602_03337.RamMachine`,
  `Papers.arxiv_2602_03337.ramExec`,
  `Papers.arxiv_2602_03337.CoordinateVigeminComplexityConjecture`: bounds-checked oracle RAM and
  Section 6 complexity conjecture.

## Source correspondence

- `future.tex` (Section 6, lines 1–9):
  - Conjecture (lines 3–7): `coordWordMap`, `coordVigemin`, `coordPiCount`,
    `CoordinateVigeminComplexityConjecture`.
-/

public section

namespace Papers.arxiv_2602_03337

section CoordinateMinimizers

variable {α : Type*} {m : ℕ}

/-- Coordinatewise application of `g : Fin m → α → α` to a word `u : List α`. -/
@[expose] def coordList (g : Fin m → α → α) (u : List α) : List α :=
  List.zipWith (fun f a ↦ f a) (List.ofFn g) u

/-- Coordinatewise word map $g(a_1 \cdots a_m) = g_1(a_1) \cdots g_m(a_m)$. -/
@[expose] def coordWordMap (g : Fin m → α → α) (w : List.Vector α m) : List.Vector α m :=
  List.Vector.ofFn fun i ↦ g i (w.get i)

@[simp]
theorem coordList_xor [Add α] (γ : List.Vector α m) (u : List α) :
    coordList (fun i a ↦ a + γ.get i) u = wordXor u γ.toList := by
  rw [coordList, wordXor_def]
  have hof : (List.ofFn fun i : Fin m ↦ fun a : α ↦ a + γ.get i) =
      γ.toList.map (fun c a ↦ a + c) := by
    apply List.ext_getElem
    · simp [vec_len γ]
    · intro i hi1 hi2
      simp [List.Vector.get]
      rfl
  rw [hof, List.zipWith_map_left, List.zipWith_comm]

/-- Generalized coordinatewise minimizer $\min_g(x)$: the leftmost contiguous `m`-mer `w` of `x`
minimizing `g(w)` in standard lexicographical order. -/
@[expose] def coordVigemin [LinearOrder α] (g : Fin m → α → α) (x : List α) (hx : m ≤ x.length) :
    List.Vector α m :=
  let j₀ :=
    ((List.range (x.length - m + 1)).argmin
      fun j ↦ coordList g (factorAt x j m)).get
      (by
        have hne : List.range (x.length - m + 1) ≠ [] := by simp
        exact Option.isSome_iff_ne_none.mpr (mt List.argmin_eq_none.mp hne))
  ⟨factorAt x j₀ m, by
    apply length_factorAt
    have hj₀ : j₀ ∈ List.range (x.length - m + 1) :=
      List.argmin_mem (Option.get_mem _)
    rw [List.mem_range] at hj₀
    omega⟩

/-- On XOR translations `g i a = a + γ.get i`, `coordVigemin` coincides with `vigemin`. -/
@[simp]
theorem coordVigemin_xor_eq_vigemin [Add α] [LinearOrder α] (γ : List.Vector α m)
    (x : List α) (hx : m ≤ x.length) :
    coordVigemin (fun i a ↦ a + γ.get i) x hx = vigemin γ x hx := by
  apply List.Vector.toList_injective
  change factorAt x
      (((List.range (x.length - m + 1)).argmin
        fun j ↦ coordList (fun i a ↦ a + γ.get i) (factorAt x j m)).get _) m =
    factorAt x
      (((List.range (x.length - m + 1)).argmin
        fun j ↦ wordXor (factorAt x j m) γ.toList).get _) m
  simp only [coordList_xor]

/-- Generalized counting function $\pi_k^g(w) = |\{x \in \Sigma^k : \min_g(x) = w\}|$. -/
@[expose] def coordPiCount [LinearOrder α] [Fintype α] (k : ℕ) (g : Fin m → α → α)
    (w : List.Vector α m) : ℕ :=
  (Finset.univ.filter fun x : List.Vector α k ↦
    ∃ hx : m ≤ x.toList.length, coordVigemin g x.toList hx = w).card

/-- Definitional unfolding of `coordPiCount`. -/
theorem coordPiCount_def [LinearOrder α] [Fintype α] (k : ℕ) (g : Fin m → α → α)
    (w : List.Vector α m) :
    coordPiCount k g w =
      (Finset.univ.filter fun x : List.Vector α k ↦
        ∃ hx : m ≤ x.toList.length, coordVigemin g x.toList hx = w).card :=
  rfl

/-- On XOR translations `g i a = a + γ.get i`, `coordPiCount k g w` equals `piCount k γ w`. -/
theorem coordPiCount_xor_eq_piCount [Add α] [LinearOrder α] [Fintype α]
    (k : ℕ) (γ w : List.Vector α m) :
    coordPiCount k (fun i a ↦ a + γ.get i) w = piCount k γ w := by
  rw [coordPiCount_def, piCount_def]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, hasVigemin_def]
  simp only [Finset.mem_univ, true_and, coordVigemin_xor_eq_vigemin]

private theorem eq_iff_of_lt_iff {α : Type*} [LinearOrder α] {x y x' y' : α}
    (h1 : x < y ↔ x' < y') (h2 : y < x ↔ y' < x') : x = y ↔ x' = y' := by
  have hxy : x = y ↔ ¬ (x < y) ∧ ¬ (y < x) :=
    ⟨fun h ↦ h ▸ ⟨lt_irrefl _, lt_irrefl _⟩,
     fun ⟨h1', h2'⟩ ↦ le_antisymm (not_lt.mp h2') (not_lt.mp h1')⟩
  have hxy' : x' = y' ↔ ¬ (x' < y') ∧ ¬ (y' < x') :=
    ⟨fun h ↦ h ▸ ⟨lt_irrefl _, lt_irrefl _⟩,
     fun ⟨h1', h2'⟩ ↦ le_antisymm (not_lt.mp h2') (not_lt.mp h1')⟩
  rw [hxy, hxy', h1, h2]

private theorem zipWith_apply_lex_iff [LinearOrder α] :
    ∀ (fs gs : List (α → α)), fs.length = gs.length →
      (∀ (k : ℕ) (hk1 : k < fs.length) (hk2 : k < gs.length) (a b : α),
        (fs[k]'hk1) a < (fs[k]'hk1) b ↔ (gs[k]'hk2) a < (gs[k]'hk2) b) →
      ∀ (u v : List α),
        List.zipWith (fun f a ↦ f a) fs u < List.zipWith (fun f a ↦ f a) fs v ↔
        List.zipWith (fun f a ↦ f a) gs u < List.zipWith (fun f a ↦ f a) gs v
  | [], [], _, _, u, v => by simp
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | f :: fs', g :: gs', hlen, hord, [], [] => by simp
  | f :: fs', g :: gs', hlen, hord, [], b :: v' => by
    simp only [List.zipWith_nil_right, List.zipWith_cons_cons]
    exact iff_of_true (List.nil_lt_cons _ _) (List.nil_lt_cons _ _)
  | f :: fs', g :: gs', hlen, hord, a :: u', [] => by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right]
    exact iff_of_false (not_lt_of_gt (List.nil_lt_cons _ _))
      (not_lt_of_gt (List.nil_lt_cons _ _))
  | f :: fs', g :: gs', hlen, hord, a :: u', b :: v' => by
    simp only [List.zipWith_cons_cons]
    have h0 : ∀ x y : α, f x < f y ↔ g x < g y :=
      hord 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have htail :
        List.zipWith (fun fn x ↦ fn x) fs' u' < List.zipWith (fun fn x ↦ fn x) fs' v' ↔
        List.zipWith (fun fn x ↦ fn x) gs' u' < List.zipWith (fun fn x ↦ fn x) gs' v' :=
      zipWith_apply_lex_iff fs' gs' (Nat.succ.inj hlen)
        (fun k hk1 hk2 x y ↦ hord (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2) x y) u' v'
    rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
    · have hlt' : g a < g b := (h0 a b).mp hlt
      exact iff_of_true (List.Lex.rel hlt) (List.Lex.rel hlt')
    · have heq' : g a = g b := (eq_iff_of_lt_iff (h0 a b) (h0 b a)).mp heq
      rw [heq, heq']
      constructor
      · intro h
        cases h with
        | rel hlt => exact False.elim (lt_irrefl _ hlt)
        | cons htl => exact List.Lex.cons (htail.mp htl)
      · intro h
        cases h with
        | rel hlt => exact False.elim (lt_irrefl _ hlt)
        | cons htl => exact List.Lex.cons (htail.mpr htl)
    · have hgt' : g b < g a := (h0 b a).mp hgt
      have hn1 : ¬ (f a :: List.zipWith (fun fn x ↦ fn x) fs' u' <
          f b :: List.zipWith (fun fn x ↦ fn x) fs' v') :=
        not_lt_of_gt (List.Lex.rel hgt)
      have hn2 : ¬ (g a :: List.zipWith (fun fn x ↦ fn x) gs' u' <
          g b :: List.zipWith (fun fn x ↦ fn x) gs' v') :=
        not_lt_of_gt (List.Lex.rel hgt')
      exact iff_of_false hn1 hn2

private theorem coordList_lex_iff [LinearOrder α] (g h : Fin m → α → α)
    (hord : ∀ (i : Fin m) (a b : α), g i a < g i b ↔ h i a < h i b) (u v : List α) :
    coordList g u < coordList g v ↔ coordList h u < coordList h v := by
  rw [coordList, coordList]
  exact zipWith_apply_lex_iff (List.ofFn g) (List.ofFn h) (by simp)
    (fun k hk1 _ a b ↦ by
      simp only [List.length_ofFn] at hk1
      simp only [List.getElem_ofFn]
      exact hord ⟨k, hk1⟩ a b)
    u v

private theorem argmin_congr_lt {β γ : Type*} [Preorder γ] [DecidableLT γ]
    (l : List β) (f1 f2 : β → γ) (hord : ∀ x y, f1 x < f1 y ↔ f2 x < f2 y) :
    l.argmin f1 = l.argmin f2 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton tl a ih =>
    rw [List.argmin_concat, List.argmin_concat, ih]
    cases tl.argmin f2 with
    | none => rfl
    | some c => simp only [hord a c]

/-- Order-isomorphism invariance of `coordVigemin`: if two coordinatewise word maps
`g, h : Fin m → α → α` induce the same strict coordinate orders, they select the exact same
minimizer `m`-mer on every `x`. -/
theorem coordVigemin_congr_order [LinearOrder α] (g h : Fin m → α → α)
    (hord : ∀ (i : Fin m) (a b : α), g i a < g i b ↔ h i a < h i b)
    (x : List α) (hx : m ≤ x.length) :
    coordVigemin g x hx = coordVigemin h x hx := by
  apply List.Vector.toList_injective
  change factorAt x
      (((List.range (x.length - m + 1)).argmin
        fun j ↦ coordList g (factorAt x j m)).get _) m =
    factorAt x
      (((List.range (x.length - m + 1)).argmin
        fun j ↦ coordList h (factorAt x j m)).get _) m
  simp only [argmin_congr_lt _ _ _ fun j1 j2 ↦ coordList_lex_iff g h hord _ _]

/-- Order-isomorphism invariance of `coordPiCount`: if `g, h : Fin m → α → α` satisfy
`∀ i a b, g i a < g i b ↔ h i a < h i b`, then `coordPiCount k g w = coordPiCount k h w`. -/
theorem coordPiCount_orderIso [LinearOrder α] [Fintype α] (k : ℕ) (g h : Fin m → α → α)
    (hord : ∀ (i : Fin m) (a b : α), g i a < g i b ↔ h i a < h i b)
    (w : List.Vector α m) :
    coordPiCount k g w = coordPiCount k h w := by
  rw [coordPiCount_def, coordPiCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun hx ↦ by rw [coordVigemin_congr_order g h hord]

/-- Unit-cost oracle RAM instruction set used to state asymptotic time and space complexity over
finite ordered alphabets `Fin sigma`. -/
inductive RamStmt : Type
  | halt (reg : ℕ) : RamStmt
  | loadConst (dst val : ℕ) (next : RamStmt) : RamStmt
  | add (dst a b : ℕ) (next : RamStmt) : RamStmt
  | sub (dst a b : ℕ) (next : RamStmt) : RamStmt
  | mul (dst a b : ℕ) (next : RamStmt) : RamStmt
  | oracle (dst i a : ℕ) (next : RamStmt) : RamStmt
  | cmpLt (dst a b : ℕ) (next : RamStmt) : RamStmt
  | alloc (arrId lenReg : ℕ) (next : RamStmt) : RamStmt
  | loadArr (dst arrId idxReg : ℕ) (next : RamStmt) : RamStmt
  | storeArr (arrId idxReg valReg : ℕ) (next : RamStmt) : RamStmt
  | seqLoop (idxReg boundReg : ℕ) (body next : RamStmt) : RamStmt
  | ifZero (condReg : ℕ) (tBranch fBranch : RamStmt) : RamStmt

/-- Execution state of the bounds-checked unit-cost oracle RAM, tracking registers, allocated array
contents and lengths, output register value, elapsed unit-cost steps, and total allocated array
cells. -/
@[ext]
structure RamMachine where
  /-- Scalar register file. -/
  regs : ℕ → ℕ
  /-- Heap arrays indexed by array identifier and cell offset. -/
  arrs : ℕ → ℕ → ℕ
  /-- Allocated length of each heap array (`arrLens 0 = m` for the read-only input `w`). -/
  arrLens : ℕ → ℕ
  /-- Halting output value. -/
  out : ℕ
  /-- Total unit-cost instructions executed. -/
  time : ℕ
  /-- Total heap cells allocated via `RamStmt.alloc`. -/
  space : ℕ

/-- Initial RAM state with parameters `(k, m, sigma)` in registers `0, 1, 2`, read-only input
`m`-mer `w` of length `m` in array `0`, and zero allocated working space. -/
@[expose] def RamMachine.init (k m sigma : ℕ) (w0 : ℕ → ℕ) : RamMachine where
  regs
    | 0 => k
    | 1 => m
    | 2 => sigma
    | _ => 0
  arrs
    | 0 => w0
    | _ => fun _ ↦ 0
  arrLens
    | 0 => m
    | _ => 0
  out := 0
  time := 0
  space := 0

/-- Fuel-bounded operational semantics of `RamStmt`, trapping (`none`) on any out-of-bounds array
read/write or attempt to overwrite the read-only input array `0`. -/
@[expose] def ramExec (fuel : ℕ) (g : ℕ → ℕ → ℕ) (st : RamMachine) : RamStmt → Option RamMachine
  | .halt r => some { st with out := st.regs r, time := st.time + 1 }
  | .loadConst dst val next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then val else st.regs j,
          time := st.time + 1 } next
  | .add dst a b next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then st.regs a + st.regs b else st.regs j,
          time := st.time + 1 } next
  | .sub dst a b next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then st.regs a - st.regs b else st.regs j,
          time := st.time + 1 } next
  | .mul dst a b next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then st.regs a * st.regs b else st.regs j,
          time := st.time + 1 } next
  | .oracle dst i a next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then g (st.regs i) (st.regs a) else st.regs j,
          time := st.time + 1 } next
  | .cmpLt dst a b next =>
    match fuel with
    | 0 => none
    | f + 1 => ramExec f g
        { st with
          regs := fun j ↦ if j = dst then (if st.regs a < st.regs b then 1 else 0) else st.regs j,
          time := st.time + 1 } next
  | .alloc arrId lenReg next =>
    match fuel with
    | 0 => none
    | f + 1 =>
      if arrId = 0 then none
      else ramExec f g
        { st with
          arrs := fun id ↦ if id = arrId then (fun _ ↦ 0) else st.arrs id,
          arrLens := fun id ↦ if id = arrId then st.regs lenReg else st.arrLens id,
          time := st.time + 1,
          space := st.space + st.regs lenReg } next
  | .loadArr dst arrId idxReg next =>
    match fuel with
    | 0 => none
    | f + 1 =>
      if st.regs idxReg < st.arrLens arrId then
        ramExec f g
          { st with
            regs := fun j ↦ if j = dst then st.arrs arrId (st.regs idxReg) else st.regs j,
            time := st.time + 1 } next
      else none
  | .storeArr arrId idxReg valReg next =>
    match fuel with
    | 0 => none
    | f + 1 =>
      if arrId ≠ 0 ∧ st.regs idxReg < st.arrLens arrId then
        ramExec f g
          { st with
            arrs := fun id j ↦
              if id = arrId then (if j = st.regs idxReg then st.regs valReg else st.arrs id j)
              else st.arrs id j,
            time := st.time + 1 } next
      else none
  | .seqLoop idxReg boundReg body next =>
    match fuel with
    | 0 => none
    | f + 1 =>
      let execSub := ramExec f g
      let n := st.regs boundReg
      match (List.range n).foldlM
          (fun cur idx ↦
            execSub
              { cur with
                regs := fun j ↦ if j = idxReg then idx else cur.regs j,
                time := cur.time + 1 }
              body)
          { st with time := st.time + 1 } with
      | none => none
      | some cur' => execSub cur' next
  | .ifZero condReg tBranch fBranch =>
    match fuel with
    | 0 => none
    | f + 1 =>
      if st.regs condReg = 0 then ramExec f g { st with time := st.time + 1 } tBranch
      else ramExec f g { st with time := st.time + 1 } fBranch

/-- Deterministic execution sanity check for `RamMachine.init` and `ramExec`, verifying both halting
and strict trapping on unallocated heap writes. -/
theorem ramExec_halt_and_bounds (k m sigma : ℕ) (w0 : ℕ → ℕ) :
    (∃ st, ramExec 1 (fun _ a ↦ a) (RamMachine.init k m sigma w0) (.halt 0) = some st ∧
      st.out = k ∧ st.time = 1 ∧ st.space = 0) ∧
    ramExec 2 (fun _ a ↦ a) (RamMachine.init k m sigma w0) (.storeArr 1 0 0 (.halt 0)) = none := by
  simp [ramExec, RamMachine.init]

/-- Open complexity conjecture for coordinatewise word maps: for any coordinatewise word map
$g(a_1 \cdots a_m) = g_1(a_1) \cdots g_m(a_m)$ with $g_i : \Sigma \to \Sigma$, the counting
function $\pi_k^g(w)$ can be computed in $O(|\Sigma| \cdot k m^2)$ time and $O(k m)$ space on a
unit-cost oracle RAM. -/
@[expose] def CoordinateVigeminComplexityConjecture : Prop :=
  ∃ (prog : RamStmt) (Ct Cs : ℕ),
    ∀ (k m sigma : ℕ), 1 ≤ m → m ≤ k → (hsigma : 1 ≤ sigma) →
      ∀ (g : Fin m → Fin sigma → Fin sigma) (w : List.Vector (Fin sigma) m),
        ∃ st : RamMachine,
          ramExec (Ct * (sigma * k * m ^ 2) + Ct)
            (fun i a ↦
              if hi : i < m then (g ⟨i, hi⟩ ⟨a % sigma, Nat.mod_lt a (by omega)⟩).1 else 0)
            (RamMachine.init k m sigma
              (fun i ↦ if hi : i < m then (w.get ⟨i, hi⟩).1 else 0))
            prog = some st ∧
          st.out = coordPiCount k g w ∧
          st.time ≤ Ct * (sigma * k * m ^ 2) ∧
          st.space ≤ Cs * (k * m)

/-- Definitional unfolding of `CoordinateVigeminComplexityConjecture`. -/
theorem CoordinateVigeminComplexityConjecture_def :
    CoordinateVigeminComplexityConjecture =
      (∃ (prog : RamStmt) (Ct Cs : ℕ),
        ∀ (k m sigma : ℕ), 1 ≤ m → m ≤ k → (hsigma : 1 ≤ sigma) →
          ∀ (g : Fin m → Fin sigma → Fin sigma) (w : List.Vector (Fin sigma) m),
            ∃ st : RamMachine,
              ramExec (Ct * (sigma * k * m ^ 2) + Ct)
                (fun i a ↦
                  if hi : i < m then (g ⟨i, hi⟩ ⟨a % sigma, Nat.mod_lt a (by omega)⟩).1 else 0)
                (RamMachine.init k m sigma
                  (fun i ↦ if hi : i < m then (w.get ⟨i, hi⟩).1 else 0))
                prog = some st ∧
              st.out = coordPiCount k g w ∧
              st.time ≤ Ct * (sigma * k * m ^ 2) ∧
              st.space ≤ Cs * (k * m)) :=
  rfl

end CoordinateMinimizers

end Papers.arxiv_2602_03337
