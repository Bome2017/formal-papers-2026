module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Kelly, Victoria S. Ordonez, Michael
   R. Geller, Yohannes Abate, "Quantum algorithm for Valiant-Vazirani reduction",
   arXiv:2606.18428, https://arxiv.org/abs/2606.18428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18428.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Writing the Hash Constraint in 3-CNF (Section 3.1)

Formalization of Section 3.1 ("Writing the hash constraint in CNF", `main.tex:336-409`) of
Kelly, Ordonez, Geller, and Abate, *Quantum algorithm for Valiant-Vazirani reduction*
(`arXiv:2606.18428`).

## Main definitions

* `Papers.arxiv_2606_18428.rowSupport`: ordered list of nonzero column indices `{j : A_{ij} = 1}`
  for a row of `A ∈ {0,1}^{k × n}` (`main.tex:347-352`).
* `Papers.arxiv_2606_18428.xorClauses`: the 4-clause exact 3-CNF representation of `[a ⊕ b = c]`
  (`main.tex:384-398`).
* `Papers.arxiv_2606_18428.hashThreeCNF`, `Papers.arxiv_2606_18428.filteredThreeCNF`,
  `Papers.arxiv_2606_18428.canonicalAux`: full 3-CNF unraveling of `h(x) = 0^k` with auxiliary
  variables `z₁, ..., z_{t - 1}` and its conjunction with `f(x)` (Eq. `filtered cnf`,
  `main.tex:405`, Eq. `filtered cnf alt`, `main.tex:425`).

## Main results

* `Papers.arxiv_2606_18428.hashEval_eq_zero_iff_rowSupport`: equivalence between `h(x) = 0^k`
  and the rowwise parity system `⨁_{j : A_{ij} = 1} x_j = b_i` (`main.tex:341-345`).
* `Papers.arxiv_2606_18428.eval_xorClauses_iff`: semantic equivalence of the 4-clause 3-CNF
  encoding of `[a ⊕ b = c]` (`main.tex:385-397`).
* `Papers.arxiv_2606_18428.eval_filteredThreeCNF_iff`,
  `Papers.arxiv_2606_18428.numSolutions_filteredThreeCNF_eq`: every satisfying assignment of
  `filteredThreeCNF φ seed` is uniquely determined on auxiliary variables by `canonicalAux`, so
  the extended 3-CNF preserves the exact solution count `X = |{x ∈ S : h(x) = 0^k}|`.
* `Papers.arxiv_2606_18428.hashThreeCNF_length_le_of_nonzero`,
  `Papers.arxiv_2606_18428.hashThreeCNF_length_le`: `O(n^2)` 3-CNF clause count bounds
  (`main.tex:400-402`), together with `zeroRow_unsat_no_empty_cnf` documenting the `t_i = 0,
  b_i = 1` empty-CNF boundary case.
-/

public section

namespace Papers.arxiv_2606_18428

open Finset
open Cslib
open Cslib.BitString
open scoped BigOperators

/-! ### Row Linear Equations over `𝔽₂` (`main.tex:341-352`) -/

/-- Ordered list of column indices `j₁, ..., j_t` where `row j = true` (`main.tex:352`). -/
def rowSupport {n : ℕ} (row : BitString n) : List (Fin n) :=
  (List.finRange n).filter fun j => row j

/-- Membership characterization for `rowSupport`. -/
@[simp]
theorem mem_rowSupport {n : ℕ} (row : BitString n) (j : Fin n) :
    j ∈ rowSupport row ↔ row j = true := by
  simp [rowSupport]

/-- `rowSupport row` has no duplicate column indices. -/
theorem rowSupport_nodup {n : ℕ} (row : BitString n) : (rowSupport row).Nodup := by
  exact List.Nodup.filter _ (List.nodup_finRange n)

/-- Each row has at most `n` nonzero entries (`t_i ≤ n`, `main.tex:383`). -/
theorem rowSupport_length_le {n : ℕ} (row : BitString n) : (rowSupport row).length ≤ n := by
  calc (rowSupport row).length ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

private theorem foldl_xor_init (l : List Bool) (b : Bool) :
    l.foldl xor b = (b ^^ l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ a), ih a, Bool.xor_assoc]

private theorem list_sum_mul_eq_foldl_xor {n : ℕ} (l : List (Fin n)) (row x : BitString n) :
    (l.map fun j => row j * x j).sum = ((l.filter fun j => row j).map x).foldl xor false := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h : row j
    · simp only [Bool.false_eq_true, ↓reduceIte, ← ih]
      change ((false && x j) ^^ _) = _
      simp
    · simp only [↓reduceIte, List.map_cons, List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init, ← ih]
      change ((true && x j) ^^ _) = _
      simp

/-- The Boolean dot product `row ⬝ᵥ x` equals the XOR of `x j` over `j ∈ rowSupport row`. -/
theorem foldl_xor_rowSupport {n : ℕ} (row x : BitString n) :
    ((rowSupport row).map x).foldl xor false = row ⬝ᵥ x := by
  rw [rowSupport, ← list_sum_mul_eq_foldl_xor]
  unfold dotProduct
  change ((List.finRange n).map fun j => row j * x j).sum = ∑ j : Fin n, row j * x j
  rw [← Fin.sum_univ_def]

/-- Equivalence between `h(x) = 0^k` and the `𝔽₂` linear system
`⨁_{j : A_{ij} = 1} x_j = b_i` for `i = 1, ..., k` (`main.tex:341-345`). -/
theorem hashEval_eq_zero_iff_rowSupport {k n : ℕ} (seed : HashSeed k n) (x : BitString n) :
    hashEval seed x = 0 ↔
      ∀ i : Fin k, ((rowSupport (seed.1 i)).map x).foldl xor false = seed.2 i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [foldl_xor_rowSupport]
  change (seed.1 i ⬝ᵥ x ^^ seed.2 i) = false ↔ seed.1 i ⬝ᵥ x = seed.2 i
  cases seed.1 i ⬝ᵥ x <;> cases seed.2 i <;> decide

/-! ### 4-Clause 3-CNF Encoding of `[a ⊕ b = c]` (`main.tex:384-398`) -/

/-- The four 3-literal clauses encoding the XOR constraint `[a ⊕ b = c]` (`main.tex:390-397`):
`(¬a ∨ ¬b ∨ ¬c) ∧ (a ∨ b ∨ ¬c) ∧ (a ∨ ¬b ∨ c) ∧ (¬a ∨ b ∨ c)`. -/
def xorClauses {N : ℕ} (a b c : Fin N) : ThreeCNF N :=
  [ ⟨(a, false), (b, false), (c, false)⟩,
    ⟨(a, true), (b, true), (c, false)⟩,
    ⟨(a, true), (b, false), (c, true)⟩,
    ⟨(a, false), (b, true), (c, true)⟩ ]

/-- `xorClauses` has exactly 4 clauses (`main.tex:398`). -/
@[simp]
theorem xorClauses_length {N : ℕ} (a b c : Fin N) : (xorClauses a b c).length = 4 := by
  rfl

/-- Semantic equivalence: the 4-clause 3-CNF holds iff `σ a ⊕ σ b = σ c` (`main.tex:385-397`). -/
theorem eval_xorClauses_iff {N : ℕ} (a b c : Fin N) (σ : BitString N) :
    ThreeCNF.eval (xorClauses a b c) σ = true ↔ (σ a ^^ σ b) = σ c := by
  simp only [xorClauses, ThreeCNF.eval_cons, ThreeCNF.eval_nil, ThreeClause.eval_eq,
    Bool.and_true]
  cases σ a <;> cases σ b <;> cases σ c <;> decide

/-- A padded 3-literal unit clause `(v = b) ∨ (v = b) ∨ (v = b)` forcing `σ v = b`. -/
def unitThreeClause {N : ℕ} (v : Fin N) (b : Bool) : ThreeClause N :=
  ⟨(v, b), (v, b), (v, b)⟩

/-- Evaluation of `unitThreeClause v b` on `σ`. -/
@[simp]
theorem eval_unitThreeClause {N : ℕ} (v : Fin N) (b : Bool) (σ : BitString N) :
    (unitThreeClause v b).eval σ = (σ v == b) := by
  simp only [unitThreeClause, ThreeClause.eval_eq, Bool.or_self]

/-- `unitThreeClause v b` evaluates to `true` iff `σ v = b`. -/
theorem eval_unitThreeClause_eq_true_iff {N : ℕ} (v : Fin N) (b : Bool) (σ : BitString N) :
    (unitThreeClause v b).eval σ = true ↔ σ v = b := by
  simp

/-! ### XOR Chain Unraveling and Row Clauses (`main.tex:353-372, 399-408`) -/

/-- Auxiliary variable count for a single hash row with support `js` and offset `bi`:
`t - 1` for `t ≥ 2` (`main.tex:353`), `0` for `t = 1` or `(t = 0, bi = false)`, and `1` for
an unsatisfiable all-zero row `(t = 0, bi = true)`. -/
def chainAuxCount {n : ℕ} (js : List (Fin n)) (bi : Bool) : ℕ :=
  match js with
  | [] => if bi then 1 else 0
  | [_] => 0
  | _ :: _ :: rest => rest.length + 1

@[simp]
theorem chainAuxCount_nil_false {n : ℕ} : chainAuxCount ([] : List (Fin n)) false = 0 := by
  rfl

@[simp]
theorem chainAuxCount_nil_true {n : ℕ} : chainAuxCount ([] : List (Fin n)) true = 1 := by
  rfl

@[simp]
theorem chainAuxCount_singleton {n : ℕ} (j : Fin n) (bi : Bool) :
    chainAuxCount [j] bi = 0 := by
  rfl

@[simp]
theorem chainAuxCount_cons_cons {n : ℕ} (j₁ j₂ : Fin n) (rest : List (Fin n)) (bi : Bool) :
    chainAuxCount (j₁ :: j₂ :: rest) bi = rest.length + 1 := by
  rfl

/-- Upper bound `chainAuxCount js bi ≤ js.length` whenever no all-zero row has `bi = true`. -/
theorem chainAuxCount_le_of_nonzero {n : ℕ} (js : List (Fin n)) (bi : Bool)
    (h : js = [] → bi = false) : chainAuxCount js bi ≤ js.length := by
  cases js with
  | nil => simp [chainAuxCount, h rfl]
  | cons a rest =>
    cases rest with
    | nil => simp [chainAuxCount]
    | cons b rest' => simp [chainAuxCount]

/-- Unconditional upper bound `chainAuxCount js bi ≤ js.length + 1`. -/
theorem chainAuxCount_le {n : ℕ} (js : List (Fin n)) (bi : Bool) :
    chainAuxCount js bi ≤ js.length + 1 := by
  cases js with
  | nil => cases bi <;> simp [chainAuxCount]
  | cons a rest =>
    cases rest with
    | nil => simp [chainAuxCount]
    | cons b rest' => simp [chainAuxCount]

/-- Canonical prefix-XOR auxiliary bits for unraveling `prev ⊕ j₁ ⊕ ... ⊕ j_r`. -/
def xorChainAux {n : ℕ} (init : Bool) : List (Fin n) → BitString n → List Bool
  | [], _ => []
  | j :: tail, x =>
    let next := init ^^ x j
    next :: xorChainAux next tail x

@[simp]
theorem xorChainAux_nil {n : ℕ} (init : Bool) (x : BitString n) :
    xorChainAux init [] x = [] := by
  rfl

@[simp]
theorem xorChainAux_cons {n : ℕ} (init : Bool) (j : Fin n) (tail : List (Fin n))
    (x : BitString n) :
    xorChainAux init (j :: tail) x = (init ^^ x j) :: xorChainAux (init ^^ x j) tail x := by
  rfl

@[simp]
theorem xorChainAux_length {n : ℕ} (init : Bool) (tail : List (Fin n)) (x : BitString n) :
    (xorChainAux init tail x).length = tail.length := by
  induction tail generalizing init with
  | nil => rfl
  | cons j tail ih => simp [xorChainAux, ih]

/-- The final element of `xorChainAux init (j :: tail) x` equals the full XOR fold. -/
theorem xorChainAux_getLast {n : ℕ} (init : Bool) (j : Fin n) (tail : List (Fin n))
    (x : BitString n) :
    (xorChainAux init (j :: tail) x)[tail.length]'(by simp) =
      ((j :: tail).map x).foldl xor init := by
  induction tail generalizing init j with
  | nil => simp [xorChainAux]
  | cons j' tail ih =>
    simp only [xorChainAux, List.length_cons, List.getElem_cons_succ, List.map_cons,
      List.foldl_cons]
    exact ih (init ^^ x j) j'

/-- Recursive 3-CNF clauses for the XOR unraveling chain (`main.tex:358-362`):
`z_0 = prev ⊕ x_{j_1}`, `z_1 = z_0 ⊕ x_{j_2}`, ..., placing `z_r` on wire `off + r`. -/
def xorChainClauses {n N : ℕ} (hN : n ≤ N) :
    Fin N → (tail : List (Fin n)) → (off : ℕ) → (off + tail.length ≤ N) → ThreeCNF N
  | _, [], _, _ => []
  | prev, j :: tail, off, hoff =>
    let z : Fin N := ⟨off, by simp at hoff; omega⟩
    xorClauses prev (Fin.castLE hN j) z ++
      xorChainClauses hN z tail (off + 1) (by simp at hoff; omega)

/-- `xorChainClauses` emits exactly `4 * tail.length` 3-literal clauses. -/
theorem xorChainClauses_length {n N : ℕ} (hN : n ≤ N) (prev : Fin N) (tail : List (Fin n))
    (off : ℕ) (hoff : off + tail.length ≤ N) :
    (xorChainClauses hN prev tail off hoff).length = 4 * tail.length := by
  induction tail generalizing prev off with
  | nil => simp [xorChainClauses]
  | cons j tail ih =>
    simp only [xorChainClauses, List.length_append, xorClauses_length, List.length_cons]
    rw [ih]
    omega

/-- Semantic characterization of `xorChainClauses`: the chain holds iff every auxiliary wire
`off + r` equals the corresponding canonical prefix-XOR bit. -/
theorem eval_xorChainClauses_iff {n N : ℕ} (hN : n ≤ N) (prev : Fin N) (tail : List (Fin n))
    (off : ℕ) (hoff : off + tail.length ≤ N) (x : BitString n) (σ : BitString N)
    (hσ : ∀ i : Fin n, σ (Fin.castLE hN i) = x i) :
    ThreeCNF.eval (xorChainClauses hN prev tail off hoff) σ = true ↔
      ∀ (r : ℕ) (hr : r < tail.length),
        σ ⟨off + r, by omega⟩ = (xorChainAux (σ prev) tail x)[r]'(by simp [hr]) := by
  induction tail generalizing prev off with
  | nil => simp [xorChainClauses]
  | cons j tail ih =>
    simp only [xorChainClauses, ThreeCNF.eval_append, Bool.and_eq_true, eval_xorClauses_iff,
      hσ j]
    rw [ih ⟨off, by simp at hoff; omega⟩ (off + 1) (by simp at hoff; omega)]
    constructor
    · rintro ⟨hz, hrest⟩ r hr
      cases r with
      | zero =>
        simpa [xorChainAux] using hz.symm
      | succ r' =>
        have hr' : r' < tail.length := Nat.lt_of_succ_lt_succ hr
        have hstep := hrest r' hr'
        have heq : (⟨off + (r' + 1), by simp at hoff; omega⟩ : Fin N) =
            ⟨off + 1 + r', by simp at hoff; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hstep]
        simp only [xorChainAux_cons, List.getElem_cons_succ, ← hz]
    · intro hall
      have h0 : σ ⟨off, by simp at hoff; omega⟩ = (σ prev ^^ x j) := by
        have := hall 0 (Nat.zero_lt_succ _)
        simpa only [Nat.add_zero, xorChainAux_cons, List.getElem_cons_zero] using this
      refine ⟨h0.symm, fun r hr => ?_⟩
      have hsr := hall (r + 1) (Nat.succ_lt_succ hr)
      have heq : (⟨off + 1 + r, by simp at hoff; omega⟩ : Fin N) =
          ⟨off + (r + 1), by simp at hoff; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, hsr]
      simp only [xorChainAux_cons, List.getElem_cons_succ]
      congr 1
      rw [h0]

/-- Canonical auxiliary bit list for a single row `(js, bi)` on input `x`. -/
def rowCanonicalAux {n : ℕ} (js : List (Fin n)) (bi : Bool) (x : BitString n) : List Bool :=
  match js with
  | [] => if bi then [false] else []
  | [_] => []
  | j₁ :: j₂ :: rest => xorChainAux (x j₁) (j₂ :: rest) x

@[simp]
theorem rowCanonicalAux_nil_false {n : ℕ} (x : BitString n) :
    rowCanonicalAux ([] : List (Fin n)) false x = [] := by
  rfl

@[simp]
theorem rowCanonicalAux_nil_true {n : ℕ} (x : BitString n) :
    rowCanonicalAux ([] : List (Fin n)) true x = [false] := by
  rfl

@[simp]
theorem rowCanonicalAux_singleton {n : ℕ} (j : Fin n) (bi : Bool) (x : BitString n) :
    rowCanonicalAux [j] bi x = [] := by
  rfl

@[simp]
theorem rowCanonicalAux_cons_cons {n : ℕ} (j₁ j₂ : Fin n) (rest : List (Fin n)) (bi : Bool)
    (x : BitString n) :
    rowCanonicalAux (j₁ :: j₂ :: rest) bi x = xorChainAux (x j₁) (j₂ :: rest) x := by
  rfl

@[simp]
theorem rowCanonicalAux_length {n : ℕ} (js : List (Fin n)) (bi : Bool) (x : BitString n) :
    (rowCanonicalAux js bi x).length = chainAuxCount js bi := by
  cases js with
  | nil => cases bi <;> rfl
  | cons j₁ rest =>
    cases rest with
    | nil => rfl
    | cons j₂ rest' => simp [rowCanonicalAux, chainAuxCount]

/-- 3-CNF clauses encoding a single row `⨁_{j ∈ js} x_j = bi`, allocating auxiliary variables
starting at wire `off` (`main.tex:353-372, 384-402`). -/
def rowThreeCNF {n N : ℕ} (hN : n ≤ N) (js : List (Fin n)) (bi : Bool)
    (off : ℕ) (hoff : off + chainAuxCount js bi ≤ N) : ThreeCNF N :=
  match js, hoff with
  | [], hoff =>
    if hbi : bi = true then
      let w : Fin N := ⟨off, by simp [chainAuxCount, hbi] at hoff; omega⟩
      [unitThreeClause w true, unitThreeClause w false]
    else []
  | [j₁], _ => [unitThreeClause (Fin.castLE hN j₁) bi]
  | j₁ :: j₂ :: rest, hoff =>
    xorChainClauses hN (Fin.castLE hN j₁) (j₂ :: rest) off
      (by simpa [chainAuxCount] using hoff) ++
      [unitThreeClause ⟨off + rest.length, by simp [chainAuxCount] at hoff; omega⟩ bi]

/-- Clause count bound for a single row when no unsatisfiable all-zero row occurs:
`(rowThreeCNF ...).length ≤ 4 * js.length` (`main.tex:401`). -/
theorem rowThreeCNF_length_le_of_nonzero {n N : ℕ} (hN : n ≤ N) (js : List (Fin n)) (bi : Bool)
    (off : ℕ) (hoff : off + chainAuxCount js bi ≤ N) (h : js = [] → bi = false) :
    (rowThreeCNF hN js bi off hoff).length ≤ 4 * js.length := by
  cases js with
  | nil =>
    have hb : bi = false := h rfl
    simp [rowThreeCNF, hb]
  | cons j₁ rest =>
    cases rest with
    | nil => simp [rowThreeCNF]
    | cons j₂ rest' =>
      simp only [rowThreeCNF, List.length_append, xorChainClauses_length, List.length_cons,
        List.length_nil]
      omega

/-- Unconditional clause count bound for any single row:
`(rowThreeCNF ...).length ≤ 4 * js.length + 2`. -/
theorem rowThreeCNF_length_le {n N : ℕ} (hN : n ≤ N) (js : List (Fin n)) (bi : Bool)
    (off : ℕ) (hoff : off + chainAuxCount js bi ≤ N) :
    (rowThreeCNF hN js bi off hoff).length ≤ 4 * js.length + 2 := by
  cases js with
  | nil =>
    cases bi <;> simp [rowThreeCNF]
  | cons j₁ rest =>
    cases rest with
    | nil => simp [rowThreeCNF]
    | cons j₂ rest' =>
      simp only [rowThreeCNF, List.length_append, xorChainClauses_length, List.length_cons,
        List.length_nil]
      omega

/-- Semantic equivalence for a single row's 3-CNF encoding. -/
theorem eval_rowThreeCNF_iff {n N : ℕ} (hN : n ≤ N) (js : List (Fin n)) (bi : Bool)
    (off : ℕ) (hoff : off + chainAuxCount js bi ≤ N) (x : BitString n) (σ : BitString N)
    (hσ : ∀ i : Fin n, σ (Fin.castLE hN i) = x i) :
    ThreeCNF.eval (rowThreeCNF hN js bi off hoff) σ = true ↔
      (js.map x).foldl xor false = bi ∧
      ∀ (r : ℕ) (hr : r < chainAuxCount js bi),
        σ ⟨off + r, by omega⟩ = (rowCanonicalAux js bi x)[r]'(by simp [hr]) := by
  cases js with
  | nil =>
    cases bi
    · simp [rowThreeCNF, chainAuxCount]
    · simp only [rowThreeCNF, ↓reduceDIte, ThreeCNF.eval_cons, ThreeCNF.eval_nil,
        eval_unitThreeClause, Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.map_nil,
        List.foldl_nil, Bool.false_eq_true, false_and, iff_false, not_and]
      intro htrue hfalse
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
  | cons j₁ rest =>
    cases rest with
    | nil =>
      simp [rowThreeCNF, chainAuxCount, hσ j₁]
    | cons j₂ rest' =>
      simp only [rowThreeCNF, ThreeCNF.eval_append, ThreeCNF.eval_cons, ThreeCNF.eval_nil,
        eval_unitThreeClause, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
      rw [eval_xorChainClauses_iff hN (Fin.castLE hN j₁) (j₂ :: rest') off _ x σ hσ]
      have hprev : σ (Fin.castLE hN j₁) = x j₁ := hσ j₁
      constructor
      · rintro ⟨hchain, hlast⟩
        have hval := hchain rest'.length (by simp)
        rw [xorChainAux_getLast, hprev] at hval
        have hfold : ((j₁ :: j₂ :: rest').map x).foldl xor false = bi := by
          rw [List.map_cons, List.foldl_cons, Bool.false_xor, ← hval]
          exact hlast
        refine ⟨hfold, fun r hr => ?_⟩
        have hc := hchain r (by simpa [chainAuxCount] using hr)
        simp only [rowCanonicalAux_cons_cons, ← hprev]
        exact hc
      · rintro ⟨hfold, haux⟩
        refine ⟨fun r hr => ?_, ?_⟩
        · have hc := haux r (by simpa [chainAuxCount] using hr)
          simp only [rowCanonicalAux_cons_cons, ← hprev] at hc
          exact hc
        · have hval := haux rest'.length (by simp [chainAuxCount])
          simp only [rowCanonicalAux_cons_cons, xorChainAux_getLast] at hval
          rw [hval]
          simpa [List.map_cons, List.foldl_cons, Bool.false_xor] using hfold

/-! ### Multi-Row Hash System and Filtered 3-CNF (`main.tex:399-408, 423-429`) -/

/-- Total auxiliary variables allocated across a list of hash rows `(row, bi)`. -/
def rowsAuxCount {n : ℕ} : List (BitString n × Bool) → ℕ
  | [] => 0
  | (row, bi) :: rest => chainAuxCount (rowSupport row) bi + rowsAuxCount rest

@[simp]
theorem rowsAuxCount_nil {n : ℕ} : rowsAuxCount ([] : List (BitString n × Bool)) = 0 := by
  rfl

@[simp]
theorem rowsAuxCount_cons {n : ℕ} (row : BitString n) (bi : Bool)
    (rest : List (BitString n × Bool)) :
    rowsAuxCount ((row, bi) :: rest) =
      chainAuxCount (rowSupport row) bi + rowsAuxCount rest := by
  rfl

/-- Concatenated canonical auxiliary bits across a list of hash rows. -/
def rowsCanonicalAux {n : ℕ} : List (BitString n × Bool) → BitString n → List Bool
  | [], _ => []
  | (row, bi) :: rest, x => rowCanonicalAux (rowSupport row) bi x ++ rowsCanonicalAux rest x

@[simp]
theorem rowsCanonicalAux_nil {n : ℕ} (x : BitString n) :
    rowsCanonicalAux ([] : List (BitString n × Bool)) x = [] := by
  rfl

@[simp]
theorem rowsCanonicalAux_cons {n : ℕ} (row : BitString n) (bi : Bool)
    (rest : List (BitString n × Bool)) (x : BitString n) :
    rowsCanonicalAux ((row, bi) :: rest) x =
      rowCanonicalAux (rowSupport row) bi x ++ rowsCanonicalAux rest x := by
  rfl

@[simp]
theorem rowsCanonicalAux_length {n : ℕ} (rows : List (BitString n × Bool)) (x : BitString n) :
    (rowsCanonicalAux rows x).length = rowsAuxCount rows := by
  induction rows with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp [rowsCanonicalAux, rowsAuxCount, ih]

/-- 3-CNF clauses for a list of hash rows `(row, bi)`, placing auxiliary wires starting at `off`. -/
def rowsThreeCNF {n N : ℕ} (hN : n ≤ N) :
    (rows : List (BitString n × Bool)) → (off : ℕ) → (off + rowsAuxCount rows ≤ N) → ThreeCNF N
  | [], _, _ => []
  | (row, bi) :: rest, off, hoff =>
    rowThreeCNF hN (rowSupport row) bi off (by simp [rowsAuxCount] at hoff; omega) ++
      rowsThreeCNF hN rest (off + chainAuxCount (rowSupport row) bi)
        (by simp [rowsAuxCount] at hoff; omega)

/-- Semantic characterization of `rowsThreeCNF`. -/
theorem eval_rowsThreeCNF_iff {n N : ℕ} (hN : n ≤ N) (rows : List (BitString n × Bool))
    (off : ℕ) (hoff : off + rowsAuxCount rows ≤ N) (x : BitString n) (σ : BitString N)
    (hσ : ∀ i : Fin n, σ (Fin.castLE hN i) = x i) :
    ThreeCNF.eval (rowsThreeCNF hN rows off hoff) σ = true ↔
      (∀ p ∈ rows, ((rowSupport p.1).map x).foldl xor false = p.2) ∧
      ∀ (r : ℕ) (hr : r < rowsAuxCount rows),
        σ ⟨off + r, by omega⟩ = (rowsCanonicalAux rows x)[r]'(by simp [hr]) := by
  induction rows generalizing off with
  | nil => simp [rowsThreeCNF, rowsAuxCount]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    set c := chainAuxCount (rowSupport row) bi
    simp only [rowsThreeCNF, ThreeCNF.eval_append, Bool.and_eq_true]
    rw [eval_rowThreeCNF_iff hN (rowSupport row) bi off _ x σ hσ,
      ih (off + c) (by simp only [rowsAuxCount_cons] at hoff; omega)]
    constructor
    · rintro ⟨⟨hrow, haux1⟩, ⟨hrest, haux2⟩⟩
      refine ⟨?_, fun r hr => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hrow
        · exact hrest q hq
      · simp only [rowsCanonicalAux_cons]
        by_cases hrc : r < c
        · rw [List.getElem_append_left (by simp [c, hrc])]
          exact haux1 r hrc
        · have hge : c ≤ r := Nat.le_of_not_lt hrc
          have hr' : r - c < rowsAuxCount rest := by
            simp only [rowsAuxCount_cons] at hr; omega
          rw [List.getElem_append_right (by simp [c, hge])]
          have hstep := haux2 (r - c) hr'
          have hidx : (⟨off + r, by omega⟩ : Fin N) = ⟨off + c + (r - c), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, hstep]
          simp [c]
    · rintro ⟨hall, haux⟩
      refine ⟨⟨hall (row, bi) (List.mem_cons_self ..), fun r hr => ?_⟩,
        ⟨fun q hq => hall q (List.mem_cons_of_mem _ hq), fun r hr => ?_⟩⟩
      · have htot : r < rowsAuxCount ((row, bi) :: rest) := by
          simp only [rowsAuxCount_cons]; omega
        have hstep := haux r htot
        simp only [rowsCanonicalAux_cons] at hstep
        rwa [List.getElem_append_left (by simp [hr])] at hstep
      · have htot : c + r < rowsAuxCount ((row, bi) :: rest) := by
          simp only [rowsAuxCount_cons]; omega
        have hstep := haux (c + r) htot
        have hidx : (⟨off + c + r, by simp only [rowsAuxCount_cons] at hoff; omega⟩ : Fin N) =
            ⟨off + (c + r), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hstep]
        simp only [rowsCanonicalAux_cons]
        rw [List.getElem_append_right (by simp [c])]
        congr 1
        simp [c]

/-- List of `(A_i, b_i)` pairs extracted from a `HashSeed k n`. -/
def hashRowsList {k n : ℕ} (seed : HashSeed k n) : List (BitString n × Bool) :=
  (List.finRange k).map fun i => (seed.1 i, seed.2 i)

/-- Total number of auxiliary variables used to convert `h(x) = 0^k` to 3-CNF. -/
def hashAuxCount {k n : ℕ} (seed : HashSeed k n) : ℕ :=
  rowsAuxCount (hashRowsList seed)

/-- `hashAuxCount seed` equals `rowsAuxCount (hashRowsList seed)`. -/
theorem hashAuxCount_eq_rowsAuxCount {k n : ℕ} (seed : HashSeed k n) :
    hashAuxCount seed = rowsAuxCount (hashRowsList seed) := by
  rfl

/-- Express `hashAuxCount` as the sum over all `k` rows of `chainAuxCount`. -/
theorem hashAuxCount_eq_sum {k n : ℕ} (seed : HashSeed k n) :
    hashAuxCount seed = ∑ i : Fin k, chainAuxCount (rowSupport (seed.1 i)) (seed.2 i) := by
  have haux : ∀ l : List (BitString n × Bool),
      rowsAuxCount l = (l.map fun p => chainAuxCount (rowSupport p.1) p.2).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨row, bi⟩
      simp [rowsAuxCount, ih]
  rw [hashAuxCount, haux, hashRowsList, List.map_map, ← Fin.sum_univ_def]
  rfl

/-- Canonical auxiliary bit assignment `z(x)` uniquely forced by the XOR unraveling of `seed`. -/
def canonicalAux {k n : ℕ} (seed : HashSeed k n) (x : BitString n) :
    BitString (hashAuxCount seed) :=
  fun r => (rowsCanonicalAux (hashRowsList seed) x)[r.1]'(by
    rw [rowsCanonicalAux_length]; exact r.2)

/-- Evaluating `canonicalAux seed x` at index `r` reads the `r`-th bit of `rowsCanonicalAux`. -/
theorem canonicalAux_apply {k n : ℕ} (seed : HashSeed k n) (x : BitString n)
    (r : Fin (hashAuxCount seed)) :
    canonicalAux seed x r =
      (rowsCanonicalAux (hashRowsList seed) x)[r.1]'(by
        rw [rowsCanonicalAux_length]; exact r.2) := by
  rfl

/-- The 3-CNF clauses `C^h_1 ∧ ... ∧ C^h_{m'}` encoding the linear hash constraint
`h(x) = 0^k` (`main.tex:399-408`). -/
def hashThreeCNF {k n : ℕ} (seed : HashSeed k n) : ThreeCNF (n + hashAuxCount seed) :=
  rowsThreeCNF (Nat.le_add_right n (hashAuxCount seed)) (hashRowsList seed) n
    (Nat.le_refl (n + hashAuxCount seed))

/-- The complete filtered 3-CNF formula `Φ(x, z) = f(x) ∧ C^h_1 ∧ ... ∧ C^h_{m'}`
(Eq. `filtered cnf`, `main.tex:405`, Eq. `filtered cnf alt`, `main.tex:425`). -/
def filteredThreeCNF {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    ThreeCNF (n + hashAuxCount seed) :=
  ThreeCNF.relabel (Fin.castAdd (hashAuxCount seed)) φ ++ hashThreeCNF seed

/-- Number of clauses in `filteredThreeCNF φ seed` is `M = m + m'` (`main.tex:423`). -/
@[simp]
theorem filteredThreeCNF_length {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    (filteredThreeCNF φ seed).length = φ.length + (hashThreeCNF seed).length := by
  simp [filteredThreeCNF]

/-- Exact characterization of satisfying assignments of `hashThreeCNF seed`:
`(x, z)` satisfies the hash clauses iff `h(x) = 0^k` and `z = canonicalAux seed x`. -/
theorem eval_hashThreeCNF_iff {k n : ℕ} (seed : HashSeed k n)
    (x : BitString n) (z : BitString (hashAuxCount seed)) :
    ThreeCNF.eval (hashThreeCNF seed) (Fin.append x z) = true ↔
      hashEval seed x = 0 ∧ z = canonicalAux seed x := by
  have hσ : ∀ i : Fin n, Fin.append x z (Fin.castLE (Nat.le_add_right n _) i) = x i := fun i =>
    Fin.append_left x z i
  have hev := eval_rowsThreeCNF_iff (Nat.le_add_right n (hashAuxCount seed)) (hashRowsList seed)
    n (Nat.le_refl (n + hashAuxCount seed)) x (Fin.append x z) hσ
  change ThreeCNF.eval (rowsThreeCNF _ _ _ _) _ = true ↔ _
  rw [hev, hashEval_eq_zero_iff_rowSupport]
  constructor
  · rintro ⟨hrows, haux⟩
    refine ⟨fun i => hrows (seed.1 i, seed.2 i)
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), funext fun r => ?_⟩
    have hstep := haux r.1 r.2
    have hfin : (⟨n + r.1, by omega⟩ : Fin (n + hashAuxCount seed)) = Fin.natAdd n r := rfl
    rw [hfin, Fin.append_right] at hstep
    exact hstep
  · rintro ⟨hhash, rfl⟩
    refine ⟨?_, fun r hr => ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact hhash i
    · have hr' : r < hashAuxCount seed := hr
      have hfin : (⟨n + r, by omega⟩ : Fin (n + hashAuxCount seed)) =
          Fin.natAdd n ⟨r, hr'⟩ := rfl
      rw [hfin, Fin.append_right]
      rfl

/-- Exact characterization of satisfying assignments of the filtered 3-CNF `Φ(x, z)`:
`Φ(x, z) = true` iff `φ(x) = f(x) ∧ [h(x) = 0^k] = true` AND `z = canonicalAux seed x`. -/
theorem eval_filteredThreeCNF_iff {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n)
    (x : BitString n) (z : BitString (hashAuxCount seed)) :
    ThreeCNF.eval (filteredThreeCNF φ seed) (Fin.append x z) = true ↔
      filteredEval (ThreeCNF.eval φ) seed x = true ∧ z = canonicalAux seed x := by
  have hcomp : Fin.append x z ∘ Fin.castAdd (hashAuxCount seed) = x :=
    funext fun i => Fin.append_left x z i
  simp only [filteredThreeCNF, ThreeCNF.eval_append, ThreeCNF.eval_relabel, hcomp,
    Bool.and_eq_true, eval_hashThreeCNF_iff, filteredEval_eq_true_iff, and_assoc]

/-- Evaluating `filteredThreeCNF φ seed` at the canonical auxiliary bits `canonicalAux seed x`
reproduces the filtered Boolean function `φ(x) = f(x) ∧ [h(x) = 0^k]` identically for all `x`. -/
theorem eval_filteredThreeCNF_canonicalAux {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n)
    (x : BitString n) :
    ThreeCNF.eval (filteredThreeCNF φ seed) (Fin.append x (canonicalAux seed x)) =
      filteredEval (ThreeCNF.eval φ) seed x := by
  rw [Bool.eq_iff_iff, eval_filteredThreeCNF_iff]
  simp

/-- **Exact solution-count preservation**: the extended 3-CNF `filteredThreeCNF φ seed` has the
exact same number of satisfying assignments as `{x ∈ S : h(x) = 0^k}`, preserving both UNSAT
(`X = 0`) and UNIQUE-SAT (`X = 1`). -/
theorem numSolutions_filteredThreeCNF_eq {k n : ℕ} (φ : ThreeCNF n) (seed : HashSeed k n) :
    numSolutions (filteredThreeCNF φ seed) = filteredCount (satisfyingSet φ) seed := by
  rw [numSolutions_eq_card, filteredCount_eq_card]
  refine Finset.card_bij
    (fun w _ => fstBits w)
    (fun w hw => ?_)
    (fun w₁ hw₁ w₂ hw₂ h => ?_)
    (fun x hx => ?_)
  · rw [mem_satisfyingSet] at hw
    rw [← append_fstBits_sndBits w, eval_filteredThreeCNF_iff, filteredEval_eq_true_iff] at hw
    simp [hw.1.1, hw.1.2]
  · rw [mem_satisfyingSet] at hw₁ hw₂
    rw [← append_fstBits_sndBits w₁, eval_filteredThreeCNF_iff] at hw₁
    rw [← append_fstBits_sndBits w₂, eval_filteredThreeCNF_iff] at hw₂
    rw [← append_fstBits_sndBits w₁, ← append_fstBits_sndBits w₂, h, hw₁.2, hw₂.2, h]
  · refine ⟨Fin.append x (canonicalAux seed x), ?_, fstBits_append x _⟩
    rw [mem_satisfyingSet, eval_filteredThreeCNF_iff, filteredEval_eq_true_iff]
    rw [mem_filteredSolutions, mem_satisfyingSet] at hx
    exact ⟨hx, rfl⟩

/-! ### Polynomial Clause and Auxiliary-Variable Count Bounds (`main.tex:400-402`) -/

private theorem rowsAuxCount_le_of_nonzero {n : ℕ} (rows : List (BitString n × Bool))
    (h : ∀ p ∈ rows, rowSupport p.1 = [] → p.2 = false) :
    rowsAuxCount rows ≤ (rows.map fun p => (rowSupport p.1).length).sum := by
  induction rows with
  | nil => simp [rowsAuxCount]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp only [rowsAuxCount, List.map_cons, List.sum_cons]
    have h1 := chainAuxCount_le_of_nonzero (rowSupport row) bi (h (row, bi) (List.mem_cons_self ..))
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    omega

private theorem rowsAuxCount_le {n : ℕ} (rows : List (BitString n × Bool)) :
    rowsAuxCount rows ≤ (rows.map fun p => (rowSupport p.1).length).sum + rows.length := by
  induction rows with
  | nil => simp [rowsAuxCount]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp only [rowsAuxCount, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := chainAuxCount_le (rowSupport row) bi
    omega

private theorem rowsThreeCNF_length_le_of_nonzero {n N : ℕ} (hN : n ≤ N)
    (rows : List (BitString n × Bool)) (off : ℕ) (hoff : off + rowsAuxCount rows ≤ N)
    (h : ∀ p ∈ rows, rowSupport p.1 = [] → p.2 = false) :
    (rowsThreeCNF hN rows off hoff).length ≤
      4 * (rows.map fun p => (rowSupport p.1).length).sum := by
  induction rows generalizing off with
  | nil => simp [rowsThreeCNF]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp only [rowsThreeCNF, List.length_append, List.map_cons, List.sum_cons]
    have h1 := rowThreeCNF_length_le_of_nonzero hN (rowSupport row) bi off
      (by simp [rowsAuxCount] at hoff; omega) (h (row, bi) (List.mem_cons_self ..))
    have h2 := ih (off + chainAuxCount (rowSupport row) bi)
      (by simp [rowsAuxCount] at hoff; omega) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    omega

private theorem rowsThreeCNF_length_le {n N : ℕ} (hN : n ≤ N)
    (rows : List (BitString n × Bool)) (off : ℕ) (hoff : off + rowsAuxCount rows ≤ N) :
    (rowsThreeCNF hN rows off hoff).length ≤
      4 * (rows.map fun p => (rowSupport p.1).length).sum + 2 * rows.length := by
  induction rows generalizing off with
  | nil => simp [rowsThreeCNF]
  | cons p rest ih =>
    rcases p with ⟨row, bi⟩
    simp only [rowsThreeCNF, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := rowThreeCNF_length_le hN (rowSupport row) bi off
      (by simp [rowsAuxCount] at hoff; omega)
    have h2 := ih (off + chainAuxCount (rowSupport row) bi)
      (by simp [rowsAuxCount] at hoff; omega)
    omega

private theorem sum_rowSupport_hashRowsList {k n : ℕ} (seed : HashSeed k n) :
    ((hashRowsList seed).map fun p => (rowSupport p.1).length).sum =
      ∑ i : Fin k, (rowSupport (seed.1 i)).length := by
  unfold hashRowsList
  rw [List.map_map, ← Fin.sum_univ_def]
  rfl

private theorem sum_rowSupport_le_mul {k n : ℕ} (seed : HashSeed k n) :
    ∑ i : Fin k, (rowSupport (seed.1 i)).length ≤ k * n := by
  calc ∑ i : Fin k, (rowSupport (seed.1 i)).length
      ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => rowSupport_length_le (seed.1 i)
    _ = k * n := by simp

/-- Clause count bound when every row with `b_i = 1` is nonzero:
`m' ≤ 4 ∑ t_i ≤ 4 k n` (`main.tex:401`). -/
theorem hashThreeCNF_length_le_of_nonzero {k n : ℕ} (seed : HashSeed k n)
    (h : ∀ i : Fin k, rowSupport (seed.1 i) = [] → seed.2 i = false) :
    (hashThreeCNF seed).length ≤ 4 * ∑ i : Fin k, (rowSupport (seed.1 i)).length ∧
      (hashThreeCNF seed).length ≤ 4 * k * n := by
  have h1 : (hashThreeCNF seed).length ≤
      4 * ∑ i : Fin k, (rowSupport (seed.1 i)).length := by
    rw [← sum_rowSupport_hashRowsList]
    refine rowsThreeCNF_length_le_of_nonzero _ _ _ _ fun p hp => ?_
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact h i
  have h2 := sum_rowSupport_le_mul seed
  exact ⟨h1, by rw [Nat.mul_assoc]; omega⟩

/-- Unconditional quadratic clause count bound for arbitrary `(A, b)` including all-zero rows:
`m' ≤ 4 ∑ t_i + 2 k ≤ 4 k n + 2 k` (`main.tex:401`, repaired for `t_i = 0, b_i = 1`). -/
theorem hashThreeCNF_length_le {k n : ℕ} (seed : HashSeed k n) :
    (hashThreeCNF seed).length ≤ 4 * ∑ i : Fin k, (rowSupport (seed.1 i)).length + 2 * k ∧
      (hashThreeCNF seed).length ≤ 4 * k * n + 2 * k := by
  have hlen : (hashRowsList seed).length = k := by simp [hashRowsList]
  have h1 : (hashThreeCNF seed).length ≤
      4 * ∑ i : Fin k, (rowSupport (seed.1 i)).length + 2 * k := by
    have hraw := rowsThreeCNF_length_le (Nat.le_add_right n (hashAuxCount seed))
      (hashRowsList seed) n (Nat.le_refl (n + hashAuxCount seed))
    rwa [sum_rowSupport_hashRowsList, hlen] at hraw
  have h2 := sum_rowSupport_le_mul seed
  exact ⟨h1, by rw [Nat.mul_assoc]; omega⟩

/-- For `k ≤ n + 3`, the hash 3-CNF uses at most `(4n + 2)(n + 3) = O(n^2)` clauses
(and `≤ 4n(n + 3)` whenever no row has `t_i = 0` and `b_i = 1`, `main.tex:401`). -/
theorem hashThreeCNF_length_le_quad {k n : ℕ} (seed : HashSeed k n) (hk : k ≤ n + 3) :
    (hashThreeCNF seed).length ≤ (4 * n + 2) * (n + 3) := by
  have h := (hashThreeCNF_length_le seed).2
  have hmul : k * n ≤ (n + 3) * n := Nat.mul_le_mul_right n hk
  nlinarith

/-- Unconditional auxiliary-variable count bound `hashAuxCount seed ≤ k * n + k`. -/
theorem hashAuxCount_le {k n : ℕ} (seed : HashSeed k n) :
    hashAuxCount seed ≤ k * n + k := by
  have hlen : (hashRowsList seed).length = k := by simp [hashRowsList]
  have h1 := rowsAuxCount_le (hashRowsList seed)
  rw [sum_rowSupport_hashRowsList, hlen] at h1
  have h2 := sum_rowSupport_le_mul seed
  exact le_trans h1 (by omega)

/-- Auxiliary-variable count bound `hashAuxCount seed ≤ k * n` when no row has
`t_i = 0` and `b_i = 1`. -/
theorem hashAuxCount_le_of_nonzero {k n : ℕ} (seed : HashSeed k n)
    (h : ∀ i : Fin k, rowSupport (seed.1 i) = [] → seed.2 i = false) :
    hashAuxCount seed ≤ k * n := by
  have h1 : hashAuxCount seed ≤ ∑ i : Fin k, (rowSupport (seed.1 i)).length := by
    rw [hashAuxCount, ← sum_rowSupport_hashRowsList]
    refine rowsAuxCount_le_of_nonzero _ fun p hp => ?_
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact h i
  exact le_trans h1 (sum_rowSupport_le_mul seed)

/-- **Formalization Note witness (`main.tex:353-372, 400-401`)**: when `A = 0` (`t_i = 0`) and
`b_i = 1`, the formula `m' = 4 ∑ t_i` evaluates to `0`, yet the hash constraint `h(x) = 0` is
unsatisfiable while every 0-clause 3-CNF is satisfied by every assignment. -/
theorem zeroRow_unsat_no_empty_cnf :
    let seed : HashSeed 1 1 := (fun _ _ => false, fun _ => true)
    4 * ∑ i : Fin 1, (rowSupport (seed.1 i)).length = 0 ∧
      (∀ x : BitString 1, hashEval seed x ≠ 0) ∧
      (∀ (N : ℕ) (ψ : ThreeCNF N), ψ.length = 0 →
        ∀ σ : BitString N, ThreeCNF.eval ψ σ = true) := by
  intro seed
  refine ⟨by decide, fun x h => ?_, fun N ψ hlen σ => ?_⟩
  · have h0 := congrFun h 0
    have hdot : (seed.1 0 ⬝ᵥ x) = false := by
      simp [seed, dotProduct, Bool.mul_eq_and]
    change (seed.1 0 ⬝ᵥ x ^^ seed.2 0) = false at h0
    rw [hdot] at h0
    simp [seed] at h0
  · rw [List.length_eq_zero_iff.mp hlen]
    exact ThreeCNF.eval_nil σ

end Papers.arxiv_2606_18428

end
