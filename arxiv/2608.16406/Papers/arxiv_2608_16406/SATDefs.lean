module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2608_16406.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT Encoding Definitions and Structural Clause Counts

Propositional variables, the six CNF clause families, and exact integer length formulas for the
Section 3 SAT encoding of arXiv:2608.16406 (*SATisfying the High School Identities but not
Wilkie's Identity*, `main.tex:277–487`), built on `Cslib.Logic.PL.CNF`.

## Main definitions

* `UpperPair`, `WilkieTerm`, `WilkieVar`, `wilkieVarToNat`: propositional variables for
  commutative `+` and `×` (`i ≤ j`), `exp`, and the `26` memoized Wilkie DAG terms
  (`main.tex:295–303, 405–418, 444–452`).
* `funcClauses`, `hsiClauses`, `termDAGClauses`, `wilkieNeqClauses`, `pruningClauses`,
  `canonIntClauses`, `wilkieCNF`, `wilkieCNFNat`: the six clause families and complete CNF
  (`main.tex:305–442`).

## Main results

* `card_wilkieVar`: `V(n) = 2n^3 + n^2 + 26n` (`main.tex:451`).
* `length_funcClauses_mul_two`, `length_hsiClauses`, `length_termDAGClauses`,
  `length_wilkieNeqClauses`, `length_pruningClauses`, `length_canonIntClauses`,
  `length_wilkieCNF_mul_two`: exact clause counts (`main.tex:453–487`).
-/

public section

namespace Papers.arxiv_2608_16406

open Cslib.Logic.PL

/-! ### Indexed Pair Enumerations and Multi-Index Clause Builders -/

/-- An ordered pair `(fst, snd)` in `Fin n` with `fst ≤ snd`, indexing commutative operation
entries (`main.tex:300–301, 444–446`). -/
@[ext]
public structure UpperPair (n : ℕ) where
  /-- First index. -/
  fst : Fin n
  /-- Second index. -/
  snd : Fin n
  /-- Ordering invariant `fst ≤ snd`. -/
  le : fst ≤ snd
  deriving DecidableEq

/-- Canonical ordered pair for `{i, j}` enforcing commutativity by variable identification
(`main.tex:300–301`). -/
@[expose] public def mkUpperPair {n : ℕ} (i j : Fin n) : UpperPair n :=
  if h : i ≤ j then ⟨i, j, h⟩ else ⟨j, i, le_of_not_ge h⟩

/-- `mkUpperPair` is symmetric in `i` and `j`. -/
public theorem mkUpperPair_comm {n : ℕ} (i j : Fin n) :
    mkUpperPair i j = mkUpperPair j i := by
  unfold mkUpperPair
  by_cases h₁ : i ≤ j
  · by_cases h₂ : j ≤ i
    · have hij : i = j := le_antisymm h₁ h₂
      subst hij
      simp
    · simp [h₁, h₂]
  · have h₂ : j ≤ i := le_of_not_ge h₁
    simp [h₁, h₂]

/-- `mkUpperPair p.fst p.snd = p` for any `p : UpperPair n`. -/
public theorem mkUpperPair_self {n : ℕ} (p : UpperPair n) :
    mkUpperPair p.fst p.snd = p := by
  unfold mkUpperPair
  simp [p.le]

/-- Applying any commutative binary function to `(mkUpperPair i j).fst` and `(mkUpperPair i j).snd`
equals `f i j`. -/
public theorem apply_mkUpperPair_of_comm {n : ℕ} {α : Type*} (f : Fin n → Fin n → α)
    (hcomm : ∀ i j, f i j = f j i) (i j : Fin n) :
    f (mkUpperPair i j).fst (mkUpperPair i j).snd = f i j := by
  unfold mkUpperPair
  split_ifs with hij
  · rfl
  · exact hcomm j i

/-- Complete duplicate-free enumeration of `UpperPair n` in lexicographic order. -/
@[expose] public def upperPairs (n : ℕ) : List (UpperPair n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange (n - i.val)).map fun d ↦
      ⟨i, ⟨i.val + d.val, by omega⟩, by simp [Fin.le_def]⟩

/-- Every `UpperPair n` appears in `upperPairs n`. -/
public theorem mem_upperPairs {n : ℕ} (p : UpperPair n) : p ∈ upperPairs n := by
  unfold upperPairs
  rw [List.mem_flatMap]
  refine ⟨p.fst, List.mem_finRange _, ?_⟩
  rw [List.mem_map]
  have hle : p.fst.val ≤ p.snd.val := p.le
  refine ⟨⟨p.snd.val - p.fst.val, by omega⟩, List.mem_finRange _, ?_⟩
  ext
  · rfl
  · change p.fst.val + (p.snd.val - p.fst.val) = p.snd.val
    omega

/-- `upperPairs n` has no duplicate entries. -/
public theorem nodup_upperPairs (n : ℕ) : (upperPairs n).Nodup := by
  unfold upperPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    refine (List.nodup_finRange (n - i.val)).map ?_
    intro d₁ d₂ h
    have hv := congrArg (fun p : UpperPair n ↦ p.snd.val) h
    dsimp only at hv
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange n).pairwise_of_forall_ne ?_
    intro i _ j _ hij
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp₁ hp₂
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    exact hij (congrArg UpperPair.fst hEq).symm

/-- Complete duplicate-free enumeration of strict pairs `(k, k')` with `k < k'` in `Fin n`. -/
@[expose] public def strictPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun k ↦
    (List.finRange (n - k.val - 1)).map fun d ↦
      (k, ⟨k.val + 1 + d.val, by omega⟩)

/-- Membership in `strictPairs n` is equivalent to `k < k'`. -/
public theorem mem_strictPairs_iff {n : ℕ} {k k' : Fin n} :
    (k, k') ∈ strictPairs n ↔ k < k' := by
  unfold strictPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨d, _, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    change a.val < a.val + 1 + d.val
    omega
  · intro hlt
    refine ⟨k, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    have hltv : k.val < k'.val := hlt
    refine ⟨⟨k'.val - k.val - 1, by omega⟩, List.mem_finRange _, ?_⟩
    ext
    · rfl
    · change k.val + 1 + (k'.val - k.val - 1) = k'.val
      omega

/-- Build `n` clauses indexed by `Fin n`. -/
@[expose] public def clauses1 {V : Type*} (n : ℕ) (f : Fin n → Clause V) : CNF V :=
  (List.finRange n).map f

/-- Build `n^2` clauses indexed by `(Fin n)^2`. -/
@[expose] public def clauses2 {V : Type*} (n : ℕ) (f : Fin n → Fin n → Clause V) : CNF V :=
  (List.finRange n).flatMap fun a ↦ clauses1 n (f a)

/-- Build `n^3` clauses indexed by `(Fin n)^3`. -/
@[expose] public def clauses3 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Clause V) : CNF V :=
  (List.finRange n).flatMap fun a ↦ clauses2 n (f a)

/-- Build `n^6` clauses indexed by `(Fin n)^6`. -/
@[expose] public def clauses6 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) : CNF V :=
  (List.finRange n).flatMap fun a ↦
    (List.finRange n).flatMap fun b ↦
      (List.finRange n).flatMap fun c ↦
        clauses3 n (f a b c)

/-- Build `n^7` clauses indexed by `(Fin n)^7`. -/
@[expose] public def clauses7 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) : CNF V :=
  (List.finRange n).flatMap fun a ↦ clauses6 n (f a)

/-- Evaluation characterization for `clauses1`. -/
public theorem eval_clauses1_iff {V : Type*} (σ : V → Bool) (n : ℕ) (f : Fin n → Clause V) :
    (clauses1 n f).eval σ = true ↔ ∀ a : Fin n, (f a).eval σ = true := by
  simp [clauses1, CNF.eval_map_eq_true_iff]

/-- Evaluation characterization for `clauses2`. -/
public theorem eval_clauses2_iff {V : Type*} (σ : V → Bool) (n : ℕ)
    (f : Fin n → Fin n → Clause V) :
    (clauses2 n f).eval σ = true ↔ ∀ a b : Fin n, (f a b).eval σ = true := by
  simp [clauses2, CNF.eval_flatMap_eq_true_iff, eval_clauses1_iff]

/-- Evaluation characterization for `clauses3`. -/
public theorem eval_clauses3_iff {V : Type*} (σ : V → Bool) (n : ℕ)
    (f : Fin n → Fin n → Fin n → Clause V) :
    (clauses3 n f).eval σ = true ↔ ∀ a b c : Fin n, (f a b c).eval σ = true := by
  simp [clauses3, CNF.eval_flatMap_eq_true_iff, eval_clauses2_iff]

/-- Evaluation characterization for `clauses6`. -/
public theorem eval_clauses6_iff {V : Type*} (σ : V → Bool) (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) :
    (clauses6 n f).eval σ = true ↔
      ∀ a b c d e g : Fin n, (f a b c d e g).eval σ = true := by
  simp [clauses6, CNF.eval_flatMap_eq_true_iff, eval_clauses3_iff]

/-- Evaluation characterization for `clauses7`. -/
public theorem eval_clauses7_iff {V : Type*} (σ : V → Bool) (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) :
    (clauses7 n f).eval σ = true ↔
      ∀ a b c d e g h : Fin n, (f a b c d e g h).eval σ = true := by
  simp [clauses7, CNF.eval_flatMap_eq_true_iff, eval_clauses6_iff]

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf x (by simp), ih (fun y hy ↦ hf y (by simp [hy]))]
    ring

/-- Length of `clauses1` is `n`. -/
public theorem length_clauses1 {V : Type*} (n : ℕ) (f : Fin n → Clause V) :
    (clauses1 n f).length = n := by
  simp [clauses1]

/-- Length of `clauses2` is `n^2`. -/
public theorem length_clauses2 {V : Type*} (n : ℕ) (f : Fin n → Fin n → Clause V) :
    (clauses2 n f).length = n ^ 2 := by
  unfold clauses2
  rw [length_flatMap_const _ _ n (fun _ _ ↦ length_clauses1 n _)]
  simp [pow_two]

/-- Length of `clauses3` is `n^3`. -/
public theorem length_clauses3 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Clause V) :
    (clauses3 n f).length = n ^ 3 := by
  unfold clauses3
  rw [length_flatMap_const _ _ (n ^ 2) (fun _ _ ↦ length_clauses2 n _)]
  simp [pow_succ, mul_comm]

/-- Length of `clauses6` is `n^6`. -/
public theorem length_clauses6 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) :
    (clauses6 n f).length = n ^ 6 := by
  unfold clauses6
  rw [length_flatMap_const _ _ (n ^ 5) fun a _ ↦ ?_]
  · simp [pow_succ, mul_comm]
  · rw [length_flatMap_const _ _ (n ^ 4) fun b _ ↦ ?_]
    · simp [pow_succ, mul_comm]
    · rw [length_flatMap_const _ _ (n ^ 3) fun c _ ↦ length_clauses3 n _]
      simp [pow_succ, mul_comm]

/-- Length of `clauses7` is `n^7`. -/
public theorem length_clauses7 {V : Type*} (n : ℕ)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Clause V) :
    (clauses7 n f).length = n ^ 7 := by
  unfold clauses7
  rw [length_flatMap_const _ _ (n ^ 6) (fun _ _ ↦ length_clauses6 n _)]
  simp [pow_succ, mul_comm]

private theorem sum_sub_finRange (n : ℕ) :
    2 * ((List.finRange n).map fun i : Fin n ↦ n - i.val).sum = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hmap : ((List.finRange n).map ((fun i : Fin (n + 1) ↦ n + 1 - i.val) ∘ Fin.succ)) =
        (List.finRange n).map (fun i : Fin n ↦ n - i.val) := by
      congr 1; funext i; simp [Function.comp]
    rw [hmap]
    simp only [Fin.val_zero, Nat.sub_zero]
    linarith

private theorem sum_sub_one_finRange (n : ℕ) :
    2 * ((List.finRange n).map fun i : Fin n ↦ n - i.val - 1).sum = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hmap : ((List.finRange n).map ((fun i : Fin (n + 1) ↦ n + 1 - i.val - 1) ∘ Fin.succ)) =
        (List.finRange n).map (fun i : Fin n ↦ n - i.val - 1) := by
      congr 1; funext i; simp [Function.comp]
    rw [hmap]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ m =>
      have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := rfl
      rw [h1] at ih
      linarith

/-- Twice the number of upper-triangular pairs `(i ≤ j)` in `Fin n` equals `n(n + 1)`. -/
public theorem length_upperPairs_mul_two (n : ℕ) :
    2 * (upperPairs n).length = n * (n + 1) := by
  unfold upperPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i ↦
      ((List.finRange (n - i.val)).map fun d ↦
        (⟨i, ⟨i.val + d.val, by omega⟩, by simp [Fin.le_def]⟩ : UpperPair n)).length) =
      (List.finRange n).map fun i ↦ n - i.val := by
    congr 1; funext i; simp
  rw [hmap]
  exact sum_sub_finRange n

/-- The number of upper-triangular pairs `(i ≤ j)` in `Fin n` is `n(n + 1)/2` (`main.tex:445`). -/
public theorem length_upperPairs (n : ℕ) : (upperPairs n).length = n * (n + 1) / 2 := by
  have h := length_upperPairs_mul_two n
  omega

/-- Twice the number of strict pairs `(k < k')` in `Fin n` equals `n(n - 1)`. -/
public theorem length_strictPairs_mul_two (n : ℕ) :
    2 * (strictPairs n).length = n * (n - 1) := by
  unfold strictPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun k ↦
      ((List.finRange (n - k.val - 1)).map fun d ↦
        (k, (⟨k.val + 1 + d.val, by omega⟩ : Fin n))).length) =
      (List.finRange n).map fun k ↦ n - k.val - 1 := by
    congr 1; funext k; simp
  rw [hmap]
  exact sum_sub_one_finRange n

/-- The number of strict pairs `(k < k')` in `Fin n` is `n(n - 1)/2` (`main.tex:454`). -/
public theorem length_strictPairs (n : ℕ) : (strictPairs n).length = n * (n - 1) / 2 := by
  have h := length_strictPairs_mul_two n
  omega

/-! ### The 26 Composite Terms of the Wilkie DAG and Propositional Variables -/

/-- The `26` memoized composite terms in Wilkie's expression (`main.tex:405–418, 448`). -/
public inductive WilkieTerm : Type
  | a2
  | P
  | Q
  | a3
  | R
  | a4
  | oneA2
  | S
  | Pa
  | Qa
  | T1
  | T1b
  | Rb
  | Sb
  | T2
  | T2a
  | LHS
  | Pb
  | Qb
  | U1
  | U1a
  | Ra
  | Sa
  | U2
  | U2b
  | RHS
  deriving DecidableEq, Repr

/-- Explicit list of all `26` Wilkie composite terms. -/
@[expose] public def WilkieTerm.all : List WilkieTerm :=
  [ .a2, .P, .Q, .a3, .R, .a4, .oneA2, .S,
    .Pa, .Qa, .T1, .T1b, .Rb, .Sb, .T2, .T2a, .LHS,
    .Pb, .Qb, .U1, .U1a, .Ra, .Sa, .U2, .U2b, .RHS ]

/-- Every `WilkieTerm` belongs to `WilkieTerm.all`. -/
public theorem WilkieTerm.mem_all (t : WilkieTerm) : t ∈ WilkieTerm.all := by
  cases t <;> decide

/-- `WilkieTerm.all` has no duplicates. -/
public theorem WilkieTerm.nodup_all : WilkieTerm.all.Nodup := by
  decide

/-- There are exactly `26` composite terms (`main.tex:448`). -/
public theorem WilkieTerm.length_all : WilkieTerm.all.length = 26 := rfl

/-- Canonical `Fintype` instance on `WilkieTerm`. -/
public instance instFintypeWilkieTerm : Fintype WilkieTerm where
  elems := ⟨WilkieTerm.all, WilkieTerm.nodup_all⟩
  complete := WilkieTerm.mem_all

/-- Exact cardinality of `WilkieTerm`: `26` (`main.tex:448`). -/
public theorem card_wilkieTerm : Fintype.card WilkieTerm = 26 := rfl

/-- Index of a `WilkieTerm` in `Fin 26`. -/
@[expose] public def WilkieTerm.idx : WilkieTerm → Fin 26
  | .a2 => 0 | .P => 1 | .Q => 2 | .a3 => 3 | .R => 4 | .a4 => 5 | .oneA2 => 6 | .S => 7
  | .Pa => 8 | .Qa => 9 | .T1 => 10 | .T1b => 11 | .Rb => 12 | .Sb => 13 | .T2 => 14
  | .T2a => 15 | .LHS => 16 | .Pb => 17 | .Qb => 18 | .U1 => 19 | .U1a => 20 | .Ra => 21
  | .Sa => 22 | .U2 => 23 | .U2b => 24 | .RHS => 25

/-- `WilkieTerm.idx` is injective. -/
public theorem WilkieTerm.idx_injective : Function.Injective WilkieTerm.idx := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

/-- Semantic evaluation of each of the `26` composite Wilkie terms in an algebra `ops` at `(a, b)`
(`main.tex:405–418`). -/
@[expose] public def WilkieTerm.eval {A : Type*} (ops : HSIOps A) (a b : A) (t : WilkieTerm) : A :=
  let a2 := ops.mul a a
  let P := ops.add ops.one a
  let Q := ops.add P a2
  let a3 := ops.mul a2 a
  let R := ops.add ops.one a3
  let a4 := ops.mul a2 a2
  let oneA2 := ops.add ops.one a2
  let S := ops.add oneA2 a4
  let Pa := ops.exp P a
  let Qa := ops.exp Q a
  let T1 := ops.add Pa Qa
  let T1b := ops.exp T1 b
  let Rb := ops.exp R b
  let Sb := ops.exp S b
  let T2 := ops.add Rb Sb
  let T2a := ops.exp T2 a
  let LHS := ops.mul T1b T2a
  let Pb := ops.exp P b
  let Qb := ops.exp Q b
  let U1 := ops.add Pb Qb
  let U1a := ops.exp U1 a
  let Ra := ops.exp R a
  let Sa := ops.exp S a
  let U2 := ops.add Ra Sa
  let U2b := ops.exp U2 b
  let RHS := ops.mul U1a U2b
  match t with
  | .a2 => a2 | .P => P | .Q => Q | .a3 => a3 | .R => R | .a4 => a4
  | .oneA2 => oneA2 | .S => S | .Pa => Pa | .Qa => Qa | .T1 => T1 | .T1b => T1b
  | .Rb => Rb | .Sb => Sb | .T2 => T2 | .T2a => T2a | .LHS => LHS
  | .Pb => Pb | .Qb => Qb | .U1 => U1 | .U1a => U1a | .Ra => Ra | .Sa => Sa
  | .U2 => U2 | .U2b => U2b | .RHS => RHS

/-- Propositional variables of the Section 3 SAT encoding (`main.tex:295–303, 444–452`). -/
public inductive WilkieVar (n : ℕ) : Type
  /-- `v^+_{i,j,k}` for `i ≤ j`. -/
  | add (p : UpperPair n) (k : Fin n)
  /-- `v^×_{i,j,k}` for `i ≤ j`. -/
  | mul (p : UpperPair n) (k : Fin n)
  /-- `v^{exp}_{i,j,k}` for arbitrary `i, j, k`. -/
  | exp (i j k : Fin n)
  /-- `v_{t=k}` for each of the `26` composite terms `t`. -/
  | term (t : WilkieTerm) (k : Fin n)
  deriving DecidableEq

/-- Canonical `Fintype` instance on `UpperPair n`. -/
public instance instFintypeUpperPair (n : ℕ) : Fintype (UpperPair n) where
  elems := ⟨upperPairs n, nodup_upperPairs n⟩
  complete := mem_upperPairs

/-- Exact cardinality of `UpperPair n`: `n(n + 1)/2`. -/
public theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n * (n + 1) / 2 := by
  change (upperPairs n).length = _
  exact length_upperPairs n

/-- Complete list of all `WilkieVar n` variables. -/
@[expose] public def wilkieVars (n : ℕ) : List (WilkieVar n) :=
  ((upperPairs n).flatMap fun p ↦ (List.finRange n).map fun k ↦ WilkieVar.add p k) ++
  ((upperPairs n).flatMap fun p ↦ (List.finRange n).map fun k ↦ WilkieVar.mul p k) ++
  ((List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (List.finRange n).map fun k ↦ WilkieVar.exp i j k) ++
  (WilkieTerm.all.flatMap fun t ↦ (List.finRange n).map fun k ↦ WilkieVar.term t k)

/-- Every variable belongs to `wilkieVars n`. -/
public theorem mem_wilkieVars {n : ℕ} (v : WilkieVar n) : v ∈ wilkieVars n := by
  cases v with
  | add p k =>
    simp only [wilkieVars, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨p, mem_upperPairs p, k, List.mem_finRange k, rfl⟩))
  | mul p k =>
    simp only [wilkieVars, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨p, mem_upperPairs p, k, List.mem_finRange k, rfl⟩))
  | exp i j k =>
    simp only [wilkieVars, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨i, List.mem_finRange i, j, List.mem_finRange j, k,
      List.mem_finRange k, rfl⟩)
  | term t k =>
    simp only [wilkieVars, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨t, WilkieTerm.mem_all t, k, List.mem_finRange k, rfl⟩

/-- `wilkieVars n` is duplicate-free. -/
public theorem nodup_wilkieVars (n : ℕ) : (wilkieVars n).Nodup := by
  have hadd : ((upperPairs n).flatMap fun p ↦
      (List.finRange n).map fun k ↦ WilkieVar.add p k).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl),
      (nodup_upperPairs n).pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦ ?_⟩
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro v h₁ h₂
    rw [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hEq⟩
    cases hEq
    exact hne rfl
  have hmul : ((upperPairs n).flatMap fun p ↦
      (List.finRange n).map fun k ↦ WilkieVar.mul p k).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl),
      (nodup_upperPairs n).pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦ ?_⟩
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro v h₁ h₂
    rw [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hEq⟩
    cases hEq
    exact hne rfl
  have hexp : ((List.finRange n).flatMap fun i ↦
      (List.finRange n).flatMap fun j ↦
        (List.finRange n).map fun k ↦ WilkieVar.exp i j k).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl),
        (List.nodup_finRange n).pairwise_of_forall_ne fun j₁ _ j₂ _ hjne ↦ ?_⟩
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro v h₁ h₂
      rw [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, _, rfl⟩
      rcases h₂ with ⟨_, _, hEq⟩
      cases hEq
      exact hjne rfl
    · change List.Disjoint _ _
      rw [List.disjoint_left]
      intro v h₁ h₂
      simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, _, _, _, rfl⟩
      rcases h₂ with ⟨_, _, _, _, hEq⟩
      cases hEq
      exact hne rfl
  have hterm : (WilkieTerm.all.flatMap fun t ↦
      (List.finRange n).map fun k ↦ WilkieVar.term t k).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl),
      WilkieTerm.nodup_all.pairwise_of_forall_ne fun t₁ _ t₂ _ hne ↦ ?_⟩
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro v h₁ h₂
    rw [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hEq⟩
    cases hEq
    exact hne rfl
  unfold wilkieVars
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hadd, hmul, ?_⟩,
    hexp, ?_⟩, hterm, ?_⟩
  · intro v₁ h₁ v₂ h₂ heq
    subst heq
    simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, _, _, rfl⟩
    rcases h₂ with ⟨_, _, _, _, h⟩
    cases h
  · intro v₁ h₁ v₂ h₂ heq
    subst heq
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h₁ h₂
    rcases h₂ with ⟨_, _, _, _, _, _, rfl⟩
    rcases h₁ with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  · intro v₁ h₁ v₂ h₂ heq
    subst heq
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h₁ h₂
    rcases h₂ with ⟨_, _, _, _, rfl⟩
    rcases h₁ with (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, _, _, h⟩ <;> cases h

/-- Canonical `Fintype` instance on `WilkieVar n`. -/
public instance instFintypeWilkieVar (n : ℕ) : Fintype (WilkieVar n) where
  elems := ⟨wilkieVars n, nodup_wilkieVars n⟩
  complete := mem_wilkieVars

/-- **Variable count formula** (`main.tex:451`): `V(n) = 2n^3 + n^2 + 26n`. -/
public theorem card_wilkieVar (n : ℕ) :
    Fintype.card (WilkieVar n) = 2 * n ^ 3 + n ^ 2 + 26 * n := by
  change (wilkieVars n).length = _
  unfold wilkieVars
  simp only [List.length_append]
  have h1 : ((upperPairs n).flatMap fun p ↦
      (List.finRange n).map fun k ↦ WilkieVar.add p k).length = (upperPairs n).length * n := by
    rw [length_flatMap_const _ _ n (fun _ _ ↦ by simp)]
  have h2 : ((upperPairs n).flatMap fun p ↦
      (List.finRange n).map fun k ↦ WilkieVar.mul p k).length = (upperPairs n).length * n := by
    rw [length_flatMap_const _ _ n (fun _ _ ↦ by simp)]
  have h3 : ((List.finRange n).flatMap fun i ↦
      (List.finRange n).flatMap fun j ↦
        (List.finRange n).map fun k ↦ WilkieVar.exp i j k).length = n ^ 3 := by
    rw [length_flatMap_const _ _ (n ^ 2) fun i _ ↦ ?_]
    · simp [pow_succ, mul_comm]
    · rw [length_flatMap_const _ _ n (fun _ _ ↦ by simp)]
      simp [pow_two]
  have h4 : (WilkieTerm.all.flatMap fun t ↦
      (List.finRange n).map fun k ↦ WilkieVar.term t k).length = 26 * n := by
    rw [length_flatMap_const _ _ n (fun _ _ ↦ by simp), WilkieTerm.length_all]
  rw [h1, h2, h3, h4]
  have hup := length_upperPairs_mul_two n
  calc
    (upperPairs n).length * n + (upperPairs n).length * n + n ^ 3 + 26 * n
      = (2 * (upperPairs n).length) * n + n ^ 3 + 26 * n := by ring
    _ = (n * (n + 1)) * n + n ^ 3 + 26 * n := by rw [hup]
    _ = 2 * n ^ 3 + n ^ 2 + 26 * n := by ring

/-- Injective encoding of `WilkieVar n` into `ℕ` for DIMACS/LRAT compatibility. -/
@[expose] public def wilkieVarToNat (n : ℕ) : WilkieVar n → ℕ
  | .add p k => 4 * ((p.fst.val * n + p.snd.val) * n + k.val)
  | .mul p k => 4 * ((p.fst.val * n + p.snd.val) * n + k.val) + 1
  | .exp i j k => 4 * ((i.val * n + j.val) * n + k.val) + 2
  | .term t k => 4 * (t.idx.val * n + k.val) + 3

private theorem pair_encode_inj {n : ℕ} {a₁ a₂ : ℕ} {b₁ b₂ : Fin n}
    (h : a₁ * n + b₁.val = a₂ * n + b₂.val) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 b₁)
  have hb : b₁.val = b₂.val := by
    have hm := congrArg (· % n) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b₁.isLt, Nat.mod_eq_of_lt b₂.isLt] using hm
  exact ⟨Nat.eq_of_mul_eq_mul_right hn (by omega), Fin.ext hb⟩

private theorem triple_encode_inj {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (h : (i₁.val * n + j₁.val) * n + k₁.val = (i₂.val * n + j₂.val) * n + k₂.val) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  rcases pair_encode_inj h with ⟨h12, hk⟩
  rcases pair_encode_inj h12 with ⟨hi, hj⟩
  exact ⟨Fin.ext hi, hj, hk⟩

/-- `wilkieVarToNat n` is injective. -/
public theorem wilkieVarToNat_injective (n : ℕ) : Function.Injective (wilkieVarToNat n) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;> simp only [wilkieVarToNat] at h
  · rename_i p₁ k₁ p₂ k₂
    have h' : (p₁.fst.val * n + p₁.snd.val) * n + k₁.val =
        (p₂.fst.val * n + p₂.snd.val) * n + k₂.val := by omega
    rcases triple_encode_inj h' with ⟨h1, h2, h3⟩
    have hp : p₁ = p₂ := UpperPair.ext h1 h2
    rw [hp, h3]
  · omega
  · omega
  · omega
  · omega
  · rename_i p₁ k₁ p₂ k₂
    have h' : (p₁.fst.val * n + p₁.snd.val) * n + k₁.val =
        (p₂.fst.val * n + p₂.snd.val) * n + k₂.val := by omega
    rcases triple_encode_inj h' with ⟨h1, h2, h3⟩
    have hp : p₁ = p₂ := UpperPair.ext h1 h2
    rw [hp, h3]
  · omega
  · omega
  · omega
  · omega
  · rename_i i₁ j₁ k₁ i₂ j₂ k₂
    have h' : (i₁.val * n + j₁.val) * n + k₁.val = (i₂.val * n + j₂.val) * n + k₂.val := by omega
    rcases triple_encode_inj h' with ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
  · omega
  · omega
  · omega
  · omega
  · rename_i t₁ k₁ t₂ k₂
    have h' : t₁.idx.val * n + k₁.val = t₂.idx.val * n + k₂.val := by omega
    rcases pair_encode_inj h' with ⟨ht, hk⟩
    rw [WilkieTerm.idx_injective (Fin.ext ht), hk]

/-- Variable `v^+_{i,j,k}` (symmetric in `i, j`; `main.tex:300–301`). -/
@[expose] public def addVar {n : ℕ} (i j k : Fin n) : WilkieVar n :=
  .add (mkUpperPair i j) k

/-- Variable `v^×_{i,j,k}` (symmetric in `i, j`; `main.tex:300–301`). -/
@[expose] public def mulVar {n : ℕ} (i j k : Fin n) : WilkieVar n :=
  .mul (mkUpperPair i j) k

/-- Variable `v^{exp}_{i,j,k}` (`main.tex:296`). -/
@[expose] public def expVar {n : ℕ} (i j k : Fin n) : WilkieVar n :=
  .exp i j k

/-- Variable `v_{t=k}` (`main.tex:302`). -/
@[expose] public def termVar {n : ℕ} (t : WilkieTerm) (k : Fin n) : WilkieVar n :=
  .term t k

/-- Equation characterizing `addVar`. -/
public theorem addVar_eq {n : ℕ} (i j k : Fin n) : addVar i j k = .add (mkUpperPair i j) k := rfl

/-- Equation characterizing `mulVar`. -/
public theorem mulVar_eq {n : ℕ} (i j k : Fin n) : mulVar i j k = .mul (mkUpperPair i j) k := rfl

/-- Equation characterizing `expVar`. -/
public theorem expVar_eq {n : ℕ} (i j k : Fin n) : expVar i j k = .exp i j k := rfl

/-- Equation characterizing `termVar`. -/
public theorem termVar_eq {n : ℕ} (t : WilkieTerm) (k : Fin n) : termVar t k = .term t k := rfl

/-- Commutativity identification `v^+_{i,j,k} = v^+_{j,i,k}` (`main.tex:301`). -/
public theorem addVar_comm {n : ℕ} (i j k : Fin n) : addVar i j k = addVar j i k := by
  simp only [addVar, mkUpperPair_comm]

/-- Commutativity identification `v^×_{i,j,k} = v^×_{j,i,k}` (`main.tex:301`). -/
public theorem mulVar_comm {n : ℕ} (i j k : Fin n) : mulVar i j k = mulVar j i k := by
  simp only [mulVar, mkUpperPair_comm]

/-! ### Exactly-One Constraints and the Six CNF Clause Families -/

/-- Exactly-one constraint on a `Fin n`-indexed family of variables: one `n`-literal at-least-one
clause and `n(n - 1)/2` binary at-most-one clauses (`main.tex:307–311, 391–395, 453–454`). -/
@[expose] public def exactlyOne {V : Type*} (n : ℕ) (vars : Fin n → V) : CNF V :=
  ((List.finRange n).map fun k ↦ (vars k, true)) ::
    (strictPairs n).map fun p ↦ [(vars p.1, false), (vars p.2, false)]

/-- `exactlyOne n vars` holds under `σ` iff a unique `k : Fin n` satisfies `σ (vars k) = true`. -/
public theorem eval_exactlyOne_iff {V : Type*} (σ : V → Bool) (n : ℕ) (vars : Fin n → V) :
    (exactlyOne n vars).eval σ = true ↔ ∃ k : Fin n, ∀ k' : Fin n, σ (vars k') = true ↔ k' = k := by
  unfold exactlyOne
  rw [CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff, CNF.eval_map_eq_true_iff]
  constructor
  · rintro ⟨⟨l, hl, hσl⟩, hamo⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨k, _, rfl⟩
    refine ⟨k, fun k' ↦ ⟨fun hk' ↦ ?_, fun heq ↦ heq ▸ hσl⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := hamo (k', k) (mem_strictPairs_iff.2 hlt)
      rw [Clause.eval_eq_true_iff] at hc
      rcases hc with ⟨m, hm, hσm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp_all
    · have hc := hamo (k, k') (mem_strictPairs_iff.2 hgt)
      rw [Clause.eval_eq_true_iff] at hc
      rcases hc with ⟨m, hm, hσm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp_all
  · rintro ⟨k, hk⟩
    refine ⟨⟨(vars k, true), List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, (hk k).2 rfl⟩, ?_⟩
    intro p hp
    have hlt : p.1 < p.2 := mem_strictPairs_iff.1 hp
    rw [Clause.eval_eq_true_iff]
    by_cases h1 : σ (vars p.1) = true
    · have hp1 : p.1 = k := (hk p.1).1 h1
      have h2 : σ (vars p.2) ≠ true := fun h2 ↦ ne_of_lt hlt (hp1.trans ((hk p.2).1 h2).symm)
      refine ⟨(vars p.2, false), by simp, ?_⟩
      cases hval : σ (vars p.2) <;> simp_all
    · refine ⟨(vars p.1, false), by simp, ?_⟩
      cases hval : σ (vars p.1) <;> simp_all

/-- Exact clause count of an exactly-one constraint: `1 + n(n - 1)/2` (`main.tex:454`). -/
public theorem length_exactlyOne {V : Type*} (n : ℕ) (vars : Fin n → V) :
    (exactlyOne n vars).length = 1 + n * (n - 1) / 2 := by
  unfold exactlyOne
  rw [List.length_cons, List.length_map, length_strictPairs, add_comm]

/-- Functionality clauses `F(n)`: every entry of `+` (`i ≤ j`), `×` (`i ≤ j`), and `exp` (`i, j`)
has a unique output in `Fin n` (`main.tex:305–313, 453–460`). -/
@[expose] public def funcClauses (n : ℕ) : CNF (WilkieVar n) :=
  ((upperPairs n).flatMap fun p ↦ exactlyOne n fun k ↦ .add p k) ++
  ((upperPairs n).flatMap fun p ↦ exactlyOne n fun k ↦ .mul p k) ++
  ((List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦ exactlyOne n fun k ↦ .exp i j k)

/-- Evaluation characterization of `funcClauses`. -/
public theorem eval_funcClauses_iff {n : ℕ} (σ : WilkieVar n → Bool) :
    (funcClauses n).eval σ = true ↔
      (∀ p : UpperPair n, (exactlyOne n fun k ↦ .add p k).eval σ = true) ∧
      (∀ p : UpperPair n, (exactlyOne n fun k ↦ .mul p k).eval σ = true) ∧
      (∀ i j : Fin n, (exactlyOne n fun k ↦ .exp i j k).eval σ = true) := by
  unfold funcClauses
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun p ↦ h1 p (mem_upperPairs p), fun p ↦ h2 p (mem_upperPairs p), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun p _ ↦ h1 p, fun p _ ↦ h2 p⟩, h3⟩

/-- Canonical integer unit clauses `U(n) = 2`: `1 + 1 = 2` and `2 + 1 = 3`
(`main.tex:314–319, 482`). -/
@[expose] public def canonIntClauses (n : ℕ) (hn : 5 ≤ n) : CNF (WilkieVar n) :=
  let c1 : Fin n := ⟨0, by omega⟩
  let c2 : Fin n := ⟨1, by omega⟩
  let c3 : Fin n := ⟨2, by omega⟩
  [ [(addVar c1 c1 c2, true)], [(addVar c2 c1 c3, true)] ]

/-- Evaluation characterization of `canonIntClauses`. -/
public theorem eval_canonIntClauses_iff {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool) :
    (canonIntClauses n hn).eval σ = true ↔
      σ (addVar ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) = true ∧
      σ (addVar ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) = true := by
  unfold canonIntClauses
  simp [CNF.eval_cons]

/-- HSI axiom clauses `H(n) = 3n^7 + 3n^6 + 3n` (`main.tex:321–387, 461–466`). -/
@[expose] public def hsiClauses (n : ℕ) (hn : 5 ≤ n) : CNF (WilkieVar n) :=
  let c1 : Fin n := ⟨0, by omega⟩
  clauses6 n (fun x y z u v w ↦
    [(addVar x y u, false), (addVar u z w, false), (addVar y z v, false), (addVar x v w, true)]) ++
  clauses6 n (fun x y z u v w ↦
    [(mulVar x y u, false), (mulVar u z w, false), (mulVar y z v, false), (mulVar x v w, true)]) ++
  clauses7 n (fun x y z u p q w ↦
    [(addVar y z u, false), (mulVar x u w, false), (mulVar x y p, false),
      (mulVar x z q, false), (addVar p q w, true)]) ++
  clauses7 n (fun x y z u p q w ↦
    [(addVar y z u, false), (expVar x u w, false), (expVar x y p, false),
      (expVar x z q, false), (mulVar p q w, true)]) ++
  clauses7 n (fun x y z u p q w ↦
    [(mulVar x y u, false), (expVar u z w, false), (expVar x z p, false),
      (expVar y z q, false), (mulVar p q w, true)]) ++
  clauses6 n (fun x y z u p w ↦
    [(mulVar y z u, false), (expVar x u w, false), (expVar x y p, false),
      (expVar p z w, true)]) ++
  clauses1 n (fun x ↦ [(mulVar x c1 x, true)]) ++
  clauses1 n (fun x ↦ [(expVar c1 x c1, true)]) ++
  clauses1 n (fun x ↦ [(expVar x c1 x, true)])

/-- Forward evaluation clauses for `t = op(c₁, c₂)` with both operands constant (`n` clauses). -/
@[expose] public def fwdCC {n : ℕ} (opVar : Fin n → Fin n → Fin n → WilkieVar n)
    (c₁ c₂ : Fin n) (t : WilkieTerm) : CNF (WilkieVar n) :=
  clauses1 n fun k ↦ [(opVar c₁ c₂ k, false), (termVar t k, true)]

/-- Forward evaluation clauses for `t = op(t₁, c₂)` with right operand constant (`n^2` clauses). -/
@[expose] public def fwdVC {n : ℕ} (opVar : Fin n → Fin n → Fin n → WilkieVar n)
    (t₁ : WilkieTerm) (c₂ : Fin n) (t : WilkieTerm) : CNF (WilkieVar n) :=
  clauses2 n fun i k ↦ [(termVar t₁ i, false), (opVar i c₂ k, false), (termVar t k, true)]

/-- Forward evaluation clauses for `t = op(c₁, t₂)` with left operand constant (`n^2` clauses). -/
@[expose] public def fwdCV {n : ℕ} (opVar : Fin n → Fin n → Fin n → WilkieVar n)
    (c₁ : Fin n) (t₂ : WilkieTerm) (t : WilkieTerm) : CNF (WilkieVar n) :=
  clauses2 n fun j k ↦ [(termVar t₂ j, false), (opVar c₁ j k, false), (termVar t k, true)]

/-- Forward evaluation clauses for `t = op(t₁, t₂)` with both operands composite (`n^3` clauses). -/
@[expose] public def fwdVV {n : ℕ} (opVar : Fin n → Fin n → Fin n → WilkieVar n)
    (t₁ t₂ t : WilkieTerm) : CNF (WilkieVar n) :=
  clauses3 n fun i j k ↦
    [(termVar t₁ i, false), (termVar t₂ j, false), (opVar i j k, false), (termVar t k, true)]

/-- Evaluation characterization of `fwdCC`. -/
public theorem eval_fwdCC_iff {n : ℕ} (σ : WilkieVar n → Bool)
    (opVar : Fin n → Fin n → Fin n → WilkieVar n) (c₁ c₂ : Fin n) (t : WilkieTerm) :
    (fwdCC opVar c₁ c₂ t).eval σ = true ↔
      ∀ k : Fin n, σ (opVar c₁ c₂ k) = true → σ (termVar t k) = true := by
  rw [fwdCC, eval_clauses1_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ (opVar c₁ c₂ k) <;> cases h2 : σ (termVar t k) <;> simp_all

/-- Evaluation characterization of `fwdVC`. -/
public theorem eval_fwdVC_iff {n : ℕ} (σ : WilkieVar n → Bool)
    (opVar : Fin n → Fin n → Fin n → WilkieVar n) (t₁ : WilkieTerm) (c₂ : Fin n) (t : WilkieTerm) :
    (fwdVC opVar t₁ c₂ t).eval σ = true ↔
      ∀ i k : Fin n, σ (termVar t₁ i) = true → σ (opVar i c₂ k) = true →
        σ (termVar t k) = true := by
  rw [fwdVC, eval_clauses2_iff]
  refine forall_congr' fun i ↦ forall_congr' fun k ↦ ?_
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ (termVar t₁ i) <;> cases h2 : σ (opVar i c₂ k) <;>
    cases h3 : σ (termVar t k) <;> simp_all

/-- Evaluation characterization of `fwdCV`. -/
public theorem eval_fwdCV_iff {n : ℕ} (σ : WilkieVar n → Bool)
    (opVar : Fin n → Fin n → Fin n → WilkieVar n) (c₁ : Fin n) (t₂ t : WilkieTerm) :
    (fwdCV opVar c₁ t₂ t).eval σ = true ↔
      ∀ j k : Fin n, σ (termVar t₂ j) = true → σ (opVar c₁ j k) = true →
        σ (termVar t k) = true := by
  rw [fwdCV, eval_clauses2_iff]
  refine forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ (termVar t₂ j) <;> cases h2 : σ (opVar c₁ j k) <;>
    cases h3 : σ (termVar t k) <;> simp_all

/-- Evaluation characterization of `fwdVV`. -/
public theorem eval_fwdVV_iff {n : ℕ} (σ : WilkieVar n → Bool)
    (opVar : Fin n → Fin n → Fin n → WilkieVar n) (t₁ t₂ t : WilkieTerm) :
    (fwdVV opVar t₁ t₂ t).eval σ = true ↔
      ∀ i j k : Fin n, σ (termVar t₁ i) = true → σ (termVar t₂ j) = true →
        σ (opVar i j k) = true → σ (termVar t k) = true := by
  rw [fwdVV, eval_clauses3_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ (termVar t₁ i) <;> cases h2 : σ (termVar t₂ j) <;>
    cases h3 : σ (opVar i j k) <;> cases h4 : σ (termVar t k) <;> simp_all

/-- Wilkie term DAG clauses `T(n) = 9n^3 + 28n^2 - 11n + 26`: `26` one-hot constraints plus
memoized forward evaluation clauses (`2` two-constant, `15` one-constant, `9` two-composite;
`main.tex:389–419, 467–473`). -/
@[expose] public def termDAGClauses (n : ℕ) (hn : 5 ≤ n) : CNF (WilkieVar n) :=
  let c1 : Fin n := ⟨0, by omega⟩
  let cA : Fin n := ⟨3, by omega⟩
  let cB : Fin n := ⟨4, by omega⟩
  (WilkieTerm.all.flatMap fun t ↦ exactlyOne n fun k ↦ termVar t k) ++
  fwdCC mulVar cA cA .a2 ++
  fwdCC addVar c1 cA .P ++
  fwdVV addVar .P .a2 .Q ++
  fwdVC mulVar .a2 cA .a3 ++
  fwdCV addVar c1 .a3 .R ++
  fwdVV mulVar .a2 .a2 .a4 ++
  fwdCV addVar c1 .a2 .oneA2 ++
  fwdVV addVar .oneA2 .a4 .S ++
  fwdVC expVar .P cA .Pa ++
  fwdVC expVar .Q cA .Qa ++
  fwdVV addVar .Pa .Qa .T1 ++
  fwdVC expVar .T1 cB .T1b ++
  fwdVC expVar .R cB .Rb ++
  fwdVC expVar .S cB .Sb ++
  fwdVV addVar .Rb .Sb .T2 ++
  fwdVC expVar .T2 cA .T2a ++
  fwdVV mulVar .T1b .T2a .LHS ++
  fwdVC expVar .P cB .Pb ++
  fwdVC expVar .Q cB .Qb ++
  fwdVV addVar .Pb .Qb .U1 ++
  fwdVC expVar .U1 cA .U1a ++
  fwdVC expVar .R cA .Ra ++
  fwdVC expVar .S cA .Sa ++
  fwdVV addVar .Ra .Sa .U2 ++
  fwdVC expVar .U2 cB .U2b ++
  fwdVV mulVar .U1a .U2b .RHS

/-- Inequality clauses `I(n) = n` enforcing `LHS ≠ RHS` (`main.tex:420–423, 474–475`). -/
@[expose] public def wilkieNeqClauses (n : ℕ) : CNF (WilkieVar n) :=
  clauses1 n fun k ↦ [(termVar .LHS k, false), (termVar .RHS k, false)]

/-- Evaluation characterization of `wilkieNeqClauses`. -/
public theorem eval_wilkieNeqClauses_iff {n : ℕ} (σ : WilkieVar n → Bool) :
    (wilkieNeqClauses n).eval σ = true ↔
      ∀ k : Fin n, σ (termVar .LHS k) = false ∨ σ (termVar .RHS k) = false := by
  rw [wilkieNeqClauses, eval_clauses1_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Clause.eval_eq_true_iff]
  simp

/-- Pruning clauses `P(n) = 4n^3 + n^2 + 9n + 8`: divisibility lemmas (L1–L5) (`4n^3 + n`) and
integer-collapse lemmas (M01–M17) (`n^2 + 8n + 8`) (`main.tex:424–440, 476–481`). -/
@[expose] public def pruningClauses (n : ℕ) (hn : 5 ≤ n) : CNF (WilkieVar n) :=
  let c1 : Fin n := ⟨0, by omega⟩
  let c2 : Fin n := ⟨1, by omega⟩
  let cA : Fin n := ⟨3, by omega⟩
  let cB : Fin n := ⟨4, by omega⟩
  clauses1 n (fun x ↦ [(mulVar cA x cB, false)]) ++
  clauses3 n (fun i x j ↦ [(termVar .P i, false), (mulVar i x j, false), (termVar .Q j, false)]) ++
  clauses3 n (fun i x j ↦ [(termVar .Q i, false), (mulVar i x j, false), (termVar .P j, false)]) ++
  clauses3 n (fun i x j ↦ [(termVar .R i, false), (mulVar i x j, false), (termVar .S j, false)]) ++
  clauses3 n (fun i x j ↦ [(termVar .S i, false), (mulVar i x j, false), (termVar .R j, false)]) ++
  [ [(addVar c1 cA c1, false)],
    [(addVar c2 cA c1, false)],
    [(addVar cA cA c1, false)],
    [(mulVar cA cA c1, false)],
    [(addVar c1 cA cA, false)],
    [(addVar c2 cA cA, false)],
    [(addVar cA cA cA, false)],
    [(mulVar cA cA cA, false)]
  ] ++
  clauses1 n (fun k ↦ [(termVar .a2 k, false), (addVar c1 k c1, false)]) ++
  clauses1 n (fun k ↦ [(termVar .a2 k, false), (mulVar k cA c1, false)]) ++
  clauses1 n (fun k ↦ [(termVar .a2 k, false), (addVar c1 k cA, false)]) ++
  clauses1 n (fun k ↦ [(addVar c2 cA k, false), (addVar c1 cA k, false)]) ++
  clauses1 n (fun k ↦ [(mulVar cA cA k, false), (addVar c1 cA k, false)]) ++
  clauses1 n (fun k ↦ [(mulVar cA cA k, false), (addVar c2 cA k, false)]) ++
  clauses1 n (fun k ↦ [(mulVar cA cA k, false), (addVar cA cA k, false)]) ++
  clauses1 n (fun k ↦ [(termVar .a2 k, false), (addVar c1 k k, false)]) ++
  clauses2 n (fun j k ↦ [(termVar .a2 j, false), (mulVar j cA k, false),
    (addVar c1 cA k, false)])

/-- Complete CNF encoding `Φ(n)` of the existence of an `n`-element HSI countermodel to Wilkie's
identity (`main.tex:277–442, 485`). -/
@[expose] public def wilkieCNF (n : ℕ) (hn : 5 ≤ n) : CNF (WilkieVar n) :=
  funcClauses n ++ hsiClauses n hn ++ termDAGClauses n hn ++
    wilkieNeqClauses n ++ pruningClauses n hn ++ canonIntClauses n hn

/-- `ℕ`-indexed CNF encoding obtained from `wilkieCNF n hn` by injective relabeling via
`wilkieVarToNat n`, compatible directly with `Cslib.Logic.PL.CNF.checkLRAT`. -/
@[expose] public def wilkieCNFNat (n : ℕ) (hn : 5 ≤ n) : CNF ℕ :=
  (wilkieCNF n hn).relabel (wilkieVarToNat n)

/-- Decomposition of `wilkieCNF` evaluation into its six clause families. -/
public theorem eval_wilkieCNF_iff {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool) :
    (wilkieCNF n hn).eval σ = true ↔
      (funcClauses n).eval σ = true ∧
      (hsiClauses n hn).eval σ = true ∧
      (termDAGClauses n hn).eval σ = true ∧
      (wilkieNeqClauses n).eval σ = true ∧
      (pruningClauses n hn).eval σ = true ∧
      (canonIntClauses n hn).eval σ = true := by
  unfold wilkieCNF
  simp only [CNF.eval_append, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩

/-- Relabeling equation for `wilkieCNFNat`. -/
public theorem wilkieCNFNat_eq_relabel (n : ℕ) (hn : 5 ≤ n) :
    wilkieCNFNat n hn = (wilkieCNF n hn).relabel (wilkieVarToNat n) := rfl

private theorem eval_pos1_clause_iff {V : Type*} (σ : V → Bool) (a : V) :
    Clause.eval σ [(a, true)] = true ↔ σ a = true := by
  rw [Clause.eval_eq_true_iff]
  cases h : σ a <;> simp_all

private theorem eval_not1_clause_iff {V : Type*} (σ : V → Bool) (a : V) :
    Clause.eval σ [(a, false)] = true ↔ σ a ≠ true := by
  rw [Clause.eval_eq_true_iff]
  cases h : σ a <;> simp_all

private theorem eval_not2_clause_iff {V : Type*} (σ : V → Bool) (a b : V) :
    Clause.eval σ [(a, false), (b, false)] = true ↔ ¬ (σ a = true ∧ σ b = true) := by
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ a <;> cases h2 : σ b <;> simp_all

private theorem eval_not3_clause_iff {V : Type*} (σ : V → Bool) (a b c : V) :
    Clause.eval σ [(a, false), (b, false), (c, false)] = true ↔
      ¬ (σ a = true ∧ σ b = true ∧ σ c = true) := by
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ a <;> cases h2 : σ b <;> cases h3 : σ c <;> simp_all

private theorem eval_imp3_clause_iff {V : Type*} (σ : V → Bool) (a b c d : V) :
    Clause.eval σ [(a, false), (b, false), (c, false), (d, true)] = true ↔
      (σ a = true → σ b = true → σ c = true → σ d = true) := by
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ a <;> cases h2 : σ b <;> cases h3 : σ c <;> cases h4 : σ d <;> simp_all

private theorem eval_imp4_clause_iff {V : Type*} (σ : V → Bool) (a b c d e : V) :
    Clause.eval σ [(a, false), (b, false), (c, false), (d, false), (e, true)] = true ↔
      (σ a = true → σ b = true → σ c = true → σ d = true → σ e = true) := by
  rw [Clause.eval_eq_true_iff]
  cases h1 : σ a <;> cases h2 : σ b <;> cases h3 : σ c <;> cases h4 : σ d <;>
    cases h5 : σ e <;> simp_all

/-- Evaluation of `hsiClauses` given functional correspondence with `ops`. -/
public theorem isHSIAlgebra_of_hsiClauses_eval {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool)
    (ops : HSIOps (Fin n)) (hone : ops.one = ⟨0, by omega⟩)
    (hadd_iff : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k)
    (hmul_iff : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k)
    (hexp_iff : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k)
    (hhsi : (hsiClauses n hn).eval σ = true) : IsHSIAlgebra ops := by
  unfold hsiClauses at hhsi
  simp only [CNF.eval_append, Bool.and_eq_true, eval_clauses6_iff, eval_clauses7_iff,
    eval_clauses1_iff, eval_imp3_clause_iff, eval_imp4_clause_iff, eval_pos1_clause_iff] at hhsi
  rcases hhsi with ⟨⟨⟨⟨⟨⟨⟨⟨hAassoc, hMassoc⟩, hDist⟩, hExpAdd⟩, hMulExp⟩, hExpExp⟩, hMulOne⟩,
    hOneExp⟩, hExpOne⟩
  refine
    { add_comm := fun x y ↦ (hadd_iff x y (ops.add y x)).1 (by
        rw [addVar_comm]; exact (hadd_iff y x _).2 rfl)
      add_assoc := fun x y z ↦ ((hadd_iff _ _ _).1 <| hAassoc x y z _ _ _
        ((hadd_iff _ _ _).2 rfl) ((hadd_iff _ _ _).2 rfl) ((hadd_iff _ _ _).2 rfl)).symm
      mul_add := fun x y z ↦ ((hadd_iff _ _ _).1 <| hDist x y z _ _ _ _
        ((hadd_iff _ _ _).2 rfl) ((hmul_iff _ _ _).2 rfl) ((hmul_iff _ _ _).2 rfl)
        ((hmul_iff _ _ _).2 rfl)).symm
      mul_comm := fun x y ↦ (hmul_iff x y (ops.mul y x)).1 (by
        rw [mulVar_comm]; exact (hmul_iff y x _).2 rfl)
      mul_assoc := fun x y z ↦ ((hmul_iff _ _ _).1 <| hMassoc x y z _ _ _
        ((hmul_iff _ _ _).2 rfl) ((hmul_iff _ _ _).2 rfl) ((hmul_iff _ _ _).2 rfl)).symm
      mul_one := fun x ↦ by rw [hone]; exact (hmul_iff _ _ _).1 (hMulOne x)
      exp_add := fun x y z ↦ ((hmul_iff _ _ _).1 <| hExpAdd x y z _ _ _ _
        ((hadd_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl)
        ((hexp_iff _ _ _).2 rfl)).symm
      mul_exp := fun x y z ↦ ((hmul_iff _ _ _).1 <| hMulExp x y z _ _ _ _
        ((hmul_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl)
        ((hexp_iff _ _ _).2 rfl)).symm
      exp_exp := fun x y z ↦ (hexp_iff _ _ _).1 <| hExpExp x y z _ _ _
        ((hmul_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl) ((hexp_iff _ _ _).2 rfl)
      one_exp := fun x ↦ by rw [hone]; exact (hexp_iff _ _ _).1 (hOneExp x)
      exp_one := fun x ↦ by rw [hone]; exact (hexp_iff _ _ _).1 (hExpOne x) }

/-- Satisfaction of `hsiClauses` from an HSI-algebra `ops`. -/
public theorem hsiClauses_eval_of_isHSIAlgebra {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool)
    (ops : HSIOps (Fin n)) (h : IsHSIAlgebra ops) (hone : ops.one = ⟨0, by omega⟩)
    (hσ_add : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k)
    (hσ_mul : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k)
    (hσ_exp : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k) :
    (hsiClauses n hn).eval σ = true := by
  unfold hsiClauses
  simp only [CNF.eval_append, Bool.and_eq_true, eval_clauses6_iff, eval_clauses7_iff,
    eval_clauses1_iff, eval_imp3_clause_iff, eval_imp4_clause_iff, eval_pos1_clause_iff,
    hσ_add, hσ_mul, hσ_exp]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x y z u v w h1 h2 h3; rw [← h3, ← h.add_assoc, h1, h2]
  · intro x y z u v w h1 h2 h3; rw [← h3, ← h.mul_assoc, h1, h2]
  · intro x y z u p q w h1 h2 h3 h4; rw [← h3, ← h4, ← h.mul_add, h1, h2]
  · intro x y z u p q w h1 h2 h3 h4; rw [← h3, ← h4, ← h.exp_add, h1, h2]
  · intro x y z u p q w h1 h2 h3 h4; rw [← h3, ← h4, ← h.mul_exp, h1, h2]
  · intro x y z u p w h1 h2 h3; rw [← h3, h.exp_exp, h1, h2]
  · intro x; rw [← hone]; exact h.mul_one x
  · intro x; rw [← hone]; exact h.one_exp x
  · intro x; rw [← hone]; exact h.exp_one x

/-- Forward propagation through `termDAGClauses`: `LHS` and `RHS` term variables are true at
`wilkieLHS` and `wilkieRHS`. -/
public theorem termDAGClauses_eval_lhs_rhs {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool)
    (ops : HSIOps (Fin n)) (hone : ops.one = ⟨0, by omega⟩)
    (hadd_iff : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k)
    (hmul_iff : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k)
    (hexp_iff : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k)
    (hdag : (termDAGClauses n hn).eval σ = true) :
    σ (termVar .LHS (wilkieLHS ops ⟨3, by omega⟩ ⟨4, by omega⟩)) = true ∧
    σ (termVar .RHS (wilkieRHS ops ⟨3, by omega⟩ ⟨4, by omega⟩)) = true := by
  let c1 : Fin n := ⟨0, by omega⟩
  let cA : Fin n := ⟨3, by omega⟩
  let cB : Fin n := ⟨4, by omega⟩
  unfold termDAGClauses at hdag
  simp only [CNF.eval_append, Bool.and_eq_true] at hdag
  rcases hdag with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, fa2⟩, fP⟩, fQ⟩, fa3⟩, fR⟩, fa4⟩, f1a2⟩, fS⟩,
    fPa⟩, fQa⟩, fT1⟩, fT1b⟩, fRb⟩, fSb⟩, fT2⟩, fT2a⟩, fLHS⟩,
    fPb⟩, fQb⟩, fU1⟩, fU1a⟩, fRa⟩, fSa⟩, fU2⟩, fU2b⟩, fRHS⟩
  have ta2 : σ (termVar .a2 (WilkieTerm.a2.eval ops cA cB)) = true :=
    (eval_fwdCC_iff σ mulVar cA cA .a2).1 fa2 _ ((hmul_iff _ _ _).2 rfl)
  have tP : σ (termVar .P (WilkieTerm.P.eval ops cA cB)) = true :=
    (eval_fwdCC_iff σ addVar c1 cA .P).1 fP _ ((hadd_iff _ _ _).2 (by
      change ops.add c1 cA = ops.add ops.one cA; rw [hone]))
  have tQ : σ (termVar .Q (WilkieTerm.Q.eval ops cA cB)) = true :=
    (eval_fwdVV_iff σ addVar .P .a2 .Q).1 fQ _ _ _ tP ta2 ((hadd_iff _ _ _).2 rfl)
  have ta3 : σ (termVar .a3 (WilkieTerm.a3.eval ops cA cB)) = true :=
    (eval_fwdVC_iff σ mulVar .a2 cA .a3).1 fa3 _ _ ta2 ((hmul_iff _ _ _).2 rfl)
  have tR : σ (termVar .R (WilkieTerm.R.eval ops cA cB)) = true :=
    (eval_fwdCV_iff σ addVar c1 .a3 .R).1 fR _ _ ta3 ((hadd_iff _ _ _).2 (by
      change ops.add c1 _ = ops.add ops.one _; rw [hone]; rfl))
  have ta4 : σ (termVar .a4 (WilkieTerm.a4.eval ops cA cB)) = true :=
    (eval_fwdVV_iff σ mulVar .a2 .a2 .a4).1 fa4 _ _ _ ta2 ta2 ((hmul_iff _ _ _).2 rfl)
  have t1a2 : σ (termVar .oneA2 (WilkieTerm.oneA2.eval ops cA cB)) = true :=
    (eval_fwdCV_iff σ addVar c1 .a2 .oneA2).1 f1a2 _ _ ta2 ((hadd_iff _ _ _).2 (by
      change ops.add c1 _ = ops.add ops.one _; rw [hone]; rfl))
  have tS : σ (termVar .S (WilkieTerm.S.eval ops cA cB)) = true :=
    (eval_fwdVV_iff σ addVar .oneA2 .a4 .S).1 fS _ _ _ t1a2 ta4 ((hadd_iff _ _ _).2 rfl)
  have tPa := (eval_fwdVC_iff σ expVar .P cA .Pa).1 fPa _ _ tP ((hexp_iff _ _ _).2 rfl)
  have tQa := (eval_fwdVC_iff σ expVar .Q cA .Qa).1 fQa _ _ tQ ((hexp_iff _ _ _).2 rfl)
  have tT1 := (eval_fwdVV_iff σ addVar .Pa .Qa .T1).1 fT1 _ _ _ tPa tQa ((hadd_iff _ _ _).2 rfl)
  have tT1b := (eval_fwdVC_iff σ expVar .T1 cB .T1b).1 fT1b _ _ tT1 ((hexp_iff _ _ _).2 rfl)
  have tRb := (eval_fwdVC_iff σ expVar .R cB .Rb).1 fRb _ _ tR ((hexp_iff _ _ _).2 rfl)
  have tSb := (eval_fwdVC_iff σ expVar .S cB .Sb).1 fSb _ _ tS ((hexp_iff _ _ _).2 rfl)
  have tT2 := (eval_fwdVV_iff σ addVar .Rb .Sb .T2).1 fT2 _ _ _ tRb tSb ((hadd_iff _ _ _).2 rfl)
  have tT2a := (eval_fwdVC_iff σ expVar .T2 cA .T2a).1 fT2a _ _ tT2 ((hexp_iff _ _ _).2 rfl)
  have tLHS : σ (termVar .LHS (wilkieLHS ops cA cB)) = true :=
    (eval_fwdVV_iff σ mulVar .T1b .T2a .LHS).1 fLHS _ _ _ tT1b tT2a ((hmul_iff _ _ _).2 rfl)
  have tPb := (eval_fwdVC_iff σ expVar .P cB .Pb).1 fPb _ _ tP ((hexp_iff _ _ _).2 rfl)
  have tQb := (eval_fwdVC_iff σ expVar .Q cB .Qb).1 fQb _ _ tQ ((hexp_iff _ _ _).2 rfl)
  have tU1 := (eval_fwdVV_iff σ addVar .Pb .Qb .U1).1 fU1 _ _ _ tPb tQb ((hadd_iff _ _ _).2 rfl)
  have tU1a := (eval_fwdVC_iff σ expVar .U1 cA .U1a).1 fU1a _ _ tU1 ((hexp_iff _ _ _).2 rfl)
  have tRa := (eval_fwdVC_iff σ expVar .R cA .Ra).1 fRa _ _ tR ((hexp_iff _ _ _).2 rfl)
  have tSa := (eval_fwdVC_iff σ expVar .S cA .Sa).1 fSa _ _ tS ((hexp_iff _ _ _).2 rfl)
  have tU2 := (eval_fwdVV_iff σ addVar .Ra .Sa .U2).1 fU2 _ _ _ tRa tSa ((hadd_iff _ _ _).2 rfl)
  have tU2b := (eval_fwdVC_iff σ expVar .U2 cB .U2b).1 fU2b _ _ tU2 ((hexp_iff _ _ _).2 rfl)
  have tRHS : σ (termVar .RHS (wilkieRHS ops cA cB)) = true :=
    (eval_fwdVV_iff σ mulVar .U1a .U2b .RHS).1 fRHS _ _ _ tU1a tU2b ((hmul_iff _ _ _).2 rfl)
  exact ⟨tLHS, tRHS⟩

/-- Satisfaction of `termDAGClauses` from an algebra `ops`. -/
public theorem termDAGClauses_eval_of_ops {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool)
    (ops : HSIOps (Fin n)) (hone : ops.one = ⟨0, by omega⟩)
    (hσ_add : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k)
    (hσ_mul : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k)
    (hσ_exp : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k)
    (hσ_term : ∀ t k, σ (termVar t k) = true ↔ t.eval ops ⟨3, by omega⟩ ⟨4, by omega⟩ = k) :
    (termDAGClauses n hn).eval σ = true := by
  unfold termDAGClauses
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_fwdCC_iff, eval_fwdVC_iff, eval_fwdCV_iff, eval_fwdVV_iff,
    hσ_add, hσ_mul, hσ_exp, hσ_term]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro t _
    exact (eval_exactlyOne_iff σ n _).2 ⟨t.eval ops ⟨3, by omega⟩ ⟨4, by omega⟩,
      fun k ↦ by rw [hσ_term, eq_comm]⟩
  · rintro k rfl; rfl
  · rintro k rfl; change ops.add ops.one _ = _; rw [hone]
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro j k rfl rfl; change ops.add ops.one _ = _; rw [hone]; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro j k rfl rfl; change ops.add ops.one _ = _; rw [hone]; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl
  · rintro i k rfl rfl; rfl
  · rintro i j k rfl rfl rfl; rfl

/-- Satisfaction of `pruningClauses` given (L1–L5) and (M01–M17) on an algebra `ops`. -/
public theorem pruningClauses_eval_of_ineqs {n : ℕ} (hn : 5 ≤ n) (σ : WilkieVar n → Bool)
    (ops : HSIOps (Fin n)) (hone : ops.one = ⟨0, by omega⟩) (htwo : ops.two = ⟨1, by omega⟩)
    (hσ_add : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k)
    (hσ_mul : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k)
    (hσ_term : ∀ t k, σ (termVar t k) = true ↔ t.eval ops ⟨3, by omega⟩ ⟨4, by omega⟩ = k)
    (hL1 : ∀ x, ⟨4, by omega⟩ ≠ ops.mul ⟨3, by omega⟩ x)
    (hL2 : ∀ x, wilkieQ ops ⟨3, by omega⟩ ≠ ops.mul (wilkieP ops ⟨3, by omega⟩) x)
    (hL3 : ∀ x, wilkieP ops ⟨3, by omega⟩ ≠ ops.mul (wilkieQ ops ⟨3, by omega⟩) x)
    (hL4 : ∀ x, wilkieS ops ⟨3, by omega⟩ ≠ ops.mul (wilkieR ops ⟨3, by omega⟩) x)
    (hL5 : ∀ x, wilkieR ops ⟨3, by omega⟩ ≠ ops.mul (wilkieS ops ⟨3, by omega⟩) x)
    (hM01 : ops.add ops.one ⟨3, by omega⟩ ≠ ops.one)
    (hM02 : ops.add ops.two ⟨3, by omega⟩ ≠ ops.one)
    (hM03 : ops.add ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ops.one)
    (hM04 : ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ops.one)
    (hM05 : ops.add ops.one (ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) ≠ ops.one)
    (hM06 : ops.mul (ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ ≠ ops.one)
    (hM07 : ops.add ops.one ⟨3, by omega⟩ ≠ ⟨3, by omega⟩)
    (hM08 : ops.add ops.two ⟨3, by omega⟩ ≠ ⟨3, by omega⟩)
    (hM09 : ops.add ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ⟨3, by omega⟩)
    (hM10 : ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ⟨3, by omega⟩)
    (hM11 : ops.add ops.one (ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) ≠ ⟨3, by omega⟩)
    (hM12 : ops.add ops.two ⟨3, by omega⟩ ≠ ops.add ops.one ⟨3, by omega⟩)
    (hM13 : ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ops.add ops.one ⟨3, by omega⟩)
    (hM14 : ops.mul (ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ ≠
      ops.add ops.one ⟨3, by omega⟩)
    (hM15 : ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ops.add ops.two ⟨3, by omega⟩)
    (hM16 : ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩ ≠ ops.add ⟨3, by omega⟩ ⟨3, by omega⟩)
    (hM17 : ops.add ops.one (ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) ≠
      ops.mul ⟨3, by omega⟩ ⟨3, by omega⟩) :
    (pruningClauses n hn).eval σ = true := by
  unfold pruningClauses
  simp only [CNF.eval_append, Bool.and_eq_true, eval_clauses1_iff, eval_clauses2_iff,
    eval_clauses3_iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    eval_not1_clause_iff, eval_not2_clause_iff, eval_not3_clause_iff, ne_eq,
    hσ_add, hσ_mul, hσ_term]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x h; exact hL1 x h.symm
  · rintro i x j ⟨rfl, rfl, h3⟩; exact hL2 x h3
  · rintro i x j ⟨rfl, rfl, h3⟩; exact hL3 x h3
  · rintro i x j ⟨rfl, rfl, h3⟩; exact hL4 x h3
  · rintro i x j ⟨rfl, rfl, h3⟩; exact hL5 x h3
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hone]; exact hM01
    · rw [← htwo, ← hone]; exact hM02
    · rw [← hone]; exact hM03
    · rw [← hone]; exact hM04
    · rw [← hone]; exact hM07
    · rw [← htwo]; exact hM08
    · exact hM09
    · exact hM10
  · rintro k ⟨rfl, h2⟩; exact hM05 (by rw [hone]; exact h2)
  · rintro k ⟨rfl, h2⟩; exact hM06 (by rw [hone]; exact h2)
  · rintro k ⟨rfl, h2⟩; exact hM11 (by rw [hone]; exact h2)
  · rintro k ⟨rfl, h2⟩; exact hM12 (by rw [htwo, hone]; exact h2.symm)
  · rintro k ⟨rfl, h2⟩; exact hM13 (by rw [hone]; exact h2.symm)
  · rintro k ⟨rfl, h2⟩; exact hM15 (by rw [htwo]; exact h2.symm)
  · rintro k ⟨rfl, h2⟩; exact hM16 h2.symm
  · rintro k ⟨rfl, h2⟩; exact hM17 (by rw [hone]; exact h2)
  · rintro j k ⟨rfl, rfl, h3⟩; exact hM14 (by rw [hone]; exact h3.symm)

/-! ### Exact Structural Clause Counts (`main.tex:453–487`) -/

/-- Functionality clause count at `n = 0` is `0`. -/
public theorem length_funcClauses_zero : (funcClauses 0).length = 0 := rfl

/-- Twice the functionality clause count `F(n)` equals `(2n^2 + n)(n(n - 1) + 2)`
(`main.tex:458–459`). -/
public theorem length_funcClauses_mul_two (n : ℕ) :
    2 * (funcClauses n).length = (2 * n ^ 2 + n) * (n * (n - 1) + 2) := by
  unfold funcClauses
  simp only [List.length_append]
  have h1 : ((upperPairs n).flatMap fun p ↦ exactlyOne n fun k ↦ WilkieVar.add p k).length =
      (upperPairs n).length * (1 + n * (n - 1) / 2) :=
    length_flatMap_const _ _ _ (fun _ _ ↦ length_exactlyOne n _)
  have h2 : ((upperPairs n).flatMap fun p ↦ exactlyOne n fun k ↦ WilkieVar.mul p k).length =
      (upperPairs n).length * (1 + n * (n - 1) / 2) :=
    length_flatMap_const _ _ _ (fun _ _ ↦ length_exactlyOne n _)
  have h3 : ((List.finRange n).flatMap fun i ↦
      (List.finRange n).flatMap fun j ↦ exactlyOne n fun k ↦ WilkieVar.exp i j k).length =
      n ^ 2 * (1 + n * (n - 1) / 2) := by
    rw [length_flatMap_const _ _ (n * (1 + n * (n - 1) / 2)) fun i _ ↦ ?_]
    · simp only [List.length_finRange]; ring
    · rw [length_flatMap_const _ _ (1 + n * (n - 1) / 2) (fun _ _ ↦ length_exactlyOne n _)]
      simp
  rw [h1, h2, h3]
  have hup := length_upperPairs_mul_two n
  have hsp := length_strictPairs_mul_two n
  have hsp' := length_strictPairs n
  have htwo : 2 * (1 + n * (n - 1) / 2) = n * (n - 1) + 2 := by omega
  calc
    2 * ((upperPairs n).length * (1 + n * (n - 1) / 2) +
        (upperPairs n).length * (1 + n * (n - 1) / 2) + n ^ 2 * (1 + n * (n - 1) / 2))
      = (2 * (upperPairs n).length + n ^ 2) * (2 * (1 + n * (n - 1) / 2)) := by ring
    _ = (n * (n + 1) + n ^ 2) * (n * (n - 1) + 2) := by rw [hup, htwo]
    _ = (2 * n ^ 2 + n) * (n * (n - 1) + 2) := by ring

/-- HSI axiom clause count: `H(n) = 3n^7 + 3n^6 + 3n` (`main.tex:465`). -/
public theorem length_hsiClauses (n : ℕ) (hn : 5 ≤ n) :
    (hsiClauses n hn).length = 3 * n ^ 7 + 3 * n ^ 6 + 3 * n := by
  unfold hsiClauses
  simp only [List.length_append, length_clauses6, length_clauses7, length_clauses1]
  ring

/-- Wilkie term DAG clause count: `T(n) = 9n^3 + 28n^2 - 11n + 26` (`main.tex:472`). -/
public theorem length_termDAGClauses (n : ℕ) (hn : 5 ≤ n) :
    (termDAGClauses n hn).length = 9 * n ^ 3 + 28 * n ^ 2 - 11 * n + 26 := by
  unfold termDAGClauses fwdCC fwdVC fwdCV fwdVV
  simp only [List.length_append, length_clauses1, length_clauses2, length_clauses3]
  have hoh : (WilkieTerm.all.flatMap fun t ↦ exactlyOne n fun k ↦ termVar t k).length =
      26 * (1 + n * (n - 1) / 2) := by
    rw [length_flatMap_const _ _ (1 + n * (n - 1) / 2) (fun _ _ ↦ length_exactlyOne n _),
      WilkieTerm.length_all]
  rw [hoh]
  have htwo : 2 * (1 + n * (n - 1) / 2) = n * (n - 1) + 2 := by
    have h := length_strictPairs_mul_two n
    have h' := length_strictPairs n
    omega
  have h26 : 26 * (1 + n * (n - 1) / 2) = 13 * (n * (n - 1) + 2) := by omega
  rw [h26]
  have hsub : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
      have : m + 1 - 1 = m := rfl
      rw [this]; ring
  have h11 : 11 * n ≤ 9 * n ^ 3 + 28 * n ^ 2 := by nlinarith
  have h13 : 13 * (n * (n - 1) + 2) + 13 * n = 13 * n ^ 2 + 26 := by
    calc
      13 * (n * (n - 1) + 2) + 13 * n = 13 * (n * (n - 1) + n) + 26 := by ring
      _ = 13 * n ^ 2 + 26 := by rw [hsub]
  omega

/-- Inequality clause count: `I(n) = n` (`main.tex:474`). -/
public theorem length_wilkieNeqClauses (n : ℕ) : (wilkieNeqClauses n).length = n :=
  length_clauses1 n _

/-- Pruning clause count: `P(n) = 4n^3 + n^2 + 9n + 8` (`main.tex:480`). -/
public theorem length_pruningClauses (n : ℕ) (hn : 5 ≤ n) :
    (pruningClauses n hn).length = 4 * n ^ 3 + n ^ 2 + 9 * n + 8 := by
  unfold pruningClauses
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_clauses1, length_clauses2, length_clauses3]
  ring

/-- Canonical integer unit clause count: `U(n) = 2` (`main.tex:482`). -/
public theorem length_canonIntClauses (n : ℕ) (hn : 5 ≤ n) :
    (canonIntClauses n hn).length = 2 := rfl

/-- Twice the total clause count `C(n)` as an exact integer polynomial (`main.tex:485–486`). -/
public theorem length_wilkieCNF_mul_two (n : ℕ) (hn : 5 ≤ n) :
    2 * (wilkieCNF n hn).length =
      6 * n ^ 7 + 6 * n ^ 6 + 2 * n ^ 4 + 25 * n ^ 3 + 61 * n ^ 2 + 6 * n + 72 := by
  unfold wilkieCNF
  simp only [List.length_append]
  have hF := length_funcClauses_mul_two n
  have hH := length_hsiClauses n hn
  have hT := length_termDAGClauses n hn
  have hI := length_wilkieNeqClauses n
  have hP := length_pruningClauses n hn
  have hU := length_canonIntClauses n hn
  have hsub : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
      have : m + 1 - 1 = m := rfl
      rw [this]; ring
  have hF' : 2 * (funcClauses n).length = 2 * n ^ 4 - n ^ 3 + 3 * n ^ 2 + 2 * n := by
    have hmul : (2 * n ^ 2 + n) * (n * (n - 1) + 2) + n ^ 3 =
        2 * n ^ 4 + 3 * n ^ 2 + 2 * n := by
      have h1 : (2 * n ^ 2 + n) * (n * (n - 1) + n + 2) =
          (2 * n ^ 2 + n) * (n * (n - 1) + 2) + (2 * n ^ 2 + n) * n := by ring
      rw [hsub] at h1
      nlinarith
    have hle : n ^ 3 ≤ 2 * n ^ 4 := by nlinarith
    omega
  have h11 : 11 * n ≤ 9 * n ^ 3 + 28 * n ^ 2 := by nlinarith
  have hn3 : n ^ 3 ≤ 2 * n ^ 4 := by nlinarith
  omega

/-- Relabeling preserves clause count: `(wilkieCNFNat n hn).length = (wilkieCNF n hn).length`. -/
public theorem length_wilkieCNFNat (n : ℕ) (hn : 5 ≤ n) :
    (wilkieCNFNat n hn).length = (wilkieCNF n hn).length := by
  simp [wilkieCNFNat, CNF.relabel]

end Papers.arxiv_2608_16406
