module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Papers.arxiv_2604_16489.FixedPoint

/-!
# Binary-Comparison and Tseitin CNF Encodings with Unit-Propagation Collapse

This module formalizes the two numerical-comparison CNF encodings of Section 4.1
(`main.tex:454-496`) of Zhao, Huang, Fu, and Hao (`arXiv:2604.16489`) directly on `CslibFrontier`'s
canonical `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.unitPropagate`, and
`Cslib.Logic.PL.Proposition.tseitinCNF` carriers:

1. **Proposed binary-comparison CNF (`eq:compare-opt-1`–`eq:compare-opt-15`, `main.tex:477-495`)**:
   exact clause construction, clause count `8 * L - 1` (for `L ≥ 1`), unique determination of
   auxiliary variables `T_i` and `E_i`, exact equivalence with strict fixed-point comparison
   `X > Y`, and complete unit-propagation elimination (`unitPropagate = []` on any positive deciding
   MSB prefix; `[] ∈ unitPropagate` on any negative deciding prefix or equal inputs).
2. **Tseitin comparison encoding (`eq:compare-tseitin-1`–`eq:compare-tseitin-end`,
   `main.tex:454-474`)**: propositional AST connected to `Cslib.Logic.PL.Proposition.tseitinCNF`,
   exact 2-bit Tseitin CNF with active residual clauses after `unitPropagate` when `x_1 = 1, y_1 =
   0`, and formal disproof of the paper's literal 4-clause `a ↔ (b ∧ c)` rule (`main.tex:469`).

## Main definitions

- `Papers.arxiv_2604_16489.CompVar`: variable type for `x_i, y_i, T_i, E_i`.
- `Papers.arxiv_2604_16489.compareGtDefsCNF`, `compareGtCNF`: Formulas `eq:compare-opt-1`–`14` and
  `eq:compare-opt-1`–`15`.
- `Papers.arxiv_2604_16489.canonE`, `canonT`: intended semantics of `E_i` and `T_i`
  (`main.tex:494`).
- `Papers.arxiv_2604_16489.lexGtProp`: propositional formula `eq:compare-tseitin-1` as a
  `Cslib.Logic.PL.Proposition`.
- `Papers.arxiv_2604_16489.tseitinCompare2CNF`, `paperLiteralTseitinCompare2CNF`: corrected and
  literal 2-bit Tseitin CNF encodings (`eq:compare-tseitin-start`–`eq:compare-tseitin-end`).

## Main results

- `Papers.arxiv_2604_16489.eval_compareGtDefsCNF_iff`: unique auxiliary determination by
  `eq:compare-opt-1`–`14`.
- `Papers.arxiv_2604_16489.satisfiable_compareGtCNF_iff`: exact equivalence of `compareGtCNF`
  with fixed-point `X > Y`.
- `Papers.arxiv_2604_16489.length_compareGtCNF`: exact clause count `8 * L - 1` for `L ≥ 1`.
- `Papers.arxiv_2604_16489.compareGtCNF_unitPropagate_eq_nil_of_pos_prefix` and
  `compareGtCNF_nil_mem_unitPropagate_of_neg_prefix`: full unit-propagation collapse and conflict
  detection (`main.tex:474, 495`).
- `Papers.arxiv_2604_16489.tseitinCompare2CNF_unitPropagate_vs_compareGtCNF`: active residual
  clauses under unit propagation in the 2-bit Tseitin encoding (`main.tex:472-474`).
- `Papers.arxiv_2604_16489.not_equiv_paperLiteralAndIffClauses` and
  `not_satisfiable_paperLiteralTseitinCompare2CNF`: disproof of the literal 4-clause `∧`-iff rule
  at `main.tex:469`.
-/

public section

namespace Papers.arxiv_2604_16489

open Cslib.Logic.PL

/-! ### Exact membership characterization of `CNF.restrictList` -/

/-- Exact clause characterization of `φ.restrictList assign` when `assign` assigns each variable at
most once. -/
theorem mem_restrictList_iff {V : Type*} [DecidableEq V] {φ : CNF V}
    {assign : List (Literal V)} (hnd : (assign.map Prod.fst).Nodup) {c' : Clause V} :
    c' ∈ φ.restrictList assign ↔
      ∃ c ∈ φ, (∀ l ∈ c, l ∉ assign) ∧
        c' = c.filter (fun l => decide ((l.1, !l.2) ∉ assign)) := by
  induction assign generalizing φ with
  | nil =>
    simp [CNF.restrictList_nil]
  | cons a ls ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨haNotMem, hlsNd⟩
    rw [CNF.restrictList_cons, ih hlsNd]
    constructor
    · rintro ⟨c1, hc1, hno1, rfl⟩
      obtain ⟨c, hc, haNotInC, rfl⟩ := CNF.mem_restrict.mp hc1
      refine ⟨c, hc, ?_, ?_⟩
      · intro l hl hmem
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hls
        · exact haNotInC hl
        · by_cases hneg : l = (a.1, !a.2)
          · subst hneg
            exact haNotMem (List.mem_map.mpr ⟨(a.1, !a.2), hls, rfl⟩)
          · exact hno1 l (List.mem_filter.mpr ⟨hl, decide_eq_true hneg⟩) hls
      · rw [List.filter_filter]
        refine List.filter_congr fun l _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_iff, List.mem_cons, not_or]
        constructor
        · rintro ⟨hls, hne⟩
          refine ⟨fun heq => hne ?_, hls⟩
          rcases a with ⟨va, ba⟩
          rcases l with ⟨vl, bl⟩
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨heq.1, by cases ba <;> cases bl <;> simp_all⟩
        · rintro ⟨hne, hls⟩
          refine ⟨hls, fun heq => hne ?_⟩
          subst heq
          simp
    · rintro ⟨c, hc, hno, rfl⟩
      have haNotInC : a ∉ c := fun h => hno a h List.mem_cons_self
      refine ⟨c.filter (· ≠ (a.1, !a.2)), CNF.mem_restrict.mpr ⟨c, hc, haNotInC, rfl⟩, ?_, ?_⟩
      · intro l hl hls
        exact hno l (List.mem_filter.mp hl).1 (List.mem_cons_of_mem a hls)
      · rw [List.filter_filter]
        refine List.filter_congr fun l _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_iff, List.mem_cons, not_or]
        constructor
        · rintro ⟨hne, hls⟩
          refine ⟨hls, fun heq => hne ?_⟩
          subst heq
          simp
        · rintro ⟨hls, hne⟩
          refine ⟨fun heq => hne ?_, hls⟩
          rcases a with ⟨va, ba⟩
          rcases l with ⟨vl, bl⟩
          simp only [Prod.mk.injEq] at heq ⊢
          exact ⟨heq.1, by cases ba <;> cases bl <;> simp_all⟩

/-- Sequential `restrictList` appends literal lists. -/
theorem restrictList_append {V : Type*} [DecidableEq V] (φ : CNF V)
    (a b : List (Literal V)) :
    (φ.restrictList a).restrictList b = φ.restrictList (a ++ b) := by
  induction a generalizing φ with
  | nil => simp [CNF.restrictList_nil]
  | cons l ls ih => simp [CNF.restrictList_cons, ih]

/-- Core order-independent unit-propagation forcing lemma: if `assign` has distinct variables,
`ψ = φ.restrictList assign` has no empty clause after `unitPropagate`, and `c ∈ φ` is a clause
with unique literal `l` whose other literals are all falsified by `assign ++ ψ.unitTrail`, then
`l ∈ assign ++ ψ.unitTrail`. -/
private theorem mem_trail_of_clause_forced {V : Type*} [DecidableEq V] {φ : CNF V}
    {assign : List (Literal V)} (hndAssign : (assign.map Prod.fst).Nodup)
    (hnoNil : [] ∉ (φ.restrictList assign).unitPropagate)
    {c : Clause V} (hc : c ∈ φ) {l : Literal V} (hl : l ∈ c) (huniq : c.count l = 1)
    (hothers : ∀ m ∈ c, m ≠ l → (m.1, !m.2) ∈ assign ++ (φ.restrictList assign).unitTrail) :
    l ∈ assign ++ (φ.restrictList assign).unitTrail := by
  set ψ := φ.restrictList assign
  set trail := assign ++ ψ.unitTrail
  have hndTrail : (trail.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndAssign, CNF.unitTrail_nodup_vars ψ, ?_⟩
    intro v hv1 u hu2 heq
    subst heq
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu2
    have hmVars := CNF.mem_vars_of_mem_unitTrail ψ hm
    have hsub := CNF.vars_restrictList_subset φ assign (List.mem_toFinset.mpr hmVars)
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hsub
    exact hsub.2 hv1
  have hupEq : ψ.unitPropagate = φ.restrictList trail := by
    rw [CNF.unitPropagate_eq_restrictList, restrictList_append]
  have hnoSatOther : ∀ m ∈ c, m ≠ l → m ∉ trail := by
    intro m hm hne hmIn
    have hnegIn := hothers m hm hne
    have hvars : ∀ a ∈ trail, ∀ b ∈ trail, a.1 = b.1 → a = b := by
      intro a ha b hb heq
      rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
      have hij : i = j := by
        have hnd := List.nodup_iff_injective_getElem.mp hndTrail
        have := @hnd ⟨i, by simp [hi]⟩ ⟨j, by simp [hj]⟩ (by simpa using heq)
        exact Fin.ext_iff.mp this
      subst hij
      rfl
    have heq := hvars m hmIn (m.1, !m.2) hnegIn rfl
    have : m.2 = !m.2 := congrArg Prod.snd heq
    cases m.2 <;> simp at this
  by_contra hlNotIn
  have hnoSat : ∀ m ∈ c, m ∉ trail := by
    intro m hm
    by_cases hml : m = l
    · subst hml; exact hlNotIn
    · exact hnoSatOther m hm hml
  have hcSurv : c.filter (fun m => decide ((m.1, !m.2) ∉ trail)) ∈ ψ.unitPropagate := by
    rw [hupEq, mem_restrictList_iff hndTrail]
    exact ⟨c, hc, hnoSat, rfl⟩
  by_cases hlNeg : (l.1, !l.2) ∈ trail
  · have hemp : c.filter (fun m => decide ((m.1, !m.2) ∉ trail)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro m hm
      by_cases hml : m = l
      · subst hml; simp [hlNeg]
      · simp [hothers m hm hml]
    rw [hemp] at hcSurv
    exact hnoNil hcSurv
  · have hlen1 : (c.filter (fun m => decide ((m.1, !m.2) ∉ trail))).length = 1 := by
      have hpred : c.filter (fun m => decide ((m.1, !m.2) ∉ trail)) =
          c.filter (fun m => decide (m = l)) := by
        refine List.filter_congr fun m hm => ?_
        by_cases hml : m = l
        · subst hml; simp [hlNeg]
        · simp [hothers m hm hml, hml]
      rw [hpred]
      have hcnt : (c.filter (fun m => decide (m = l))).length = c.count l := by
        rw [List.count_eq_length_filter]
        refine congrArg List.length (List.filter_congr fun m _ => ?_)
        exact Bool.eq_iff_iff.mpr (by simp)
      rw [hcnt, huniq]
    exact CNF.length_ne_one_of_mem_unitPropagate hcSurv hlen1

/-! ### Binary-comparison CNF encoding (`eq:compare-opt-1`–`eq:compare-opt-15`) -/

/-- Variable universe for comparing two `L`-bit fixed-point numbers `X` and `Y` via the
binary-comparison reduction rule (`main.tex:477-495`). -/
inductive CompVar (L : ℕ) where
  /-- Bit `x_i` of the left operand `X` (`0`-based MSB-first). -/
  | x (i : Fin L)
  /-- Bit `y_i` of the right operand `Y` (`0`-based MSB-first). -/
  | y (i : Fin L)
  /-- Auxiliary strictly-greater indicator `T_i` at bit `i`. -/
  | t (i : Fin L)
  /-- Auxiliary prefix-equality indicator `E_i` at bit `i`. -/
  | e (i : Fin L)
  deriving DecidableEq, Repr

/-- Intended Boolean value of auxiliary variable `E_i`: all bits `j ≤ i` agree (`main.tex:494`). -/
def canonE {L : ℕ} (x y : Fin L → Bool) (i : Fin L) : Bool :=
  decide (∀ j : Fin L, j ≤ i → x j = y j)

/-- Intended Boolean value of auxiliary variable `T_i`: bit `i` is the first position where `x` and
`y` differ, and `x_i = 1, y_i = 0` (`main.tex:494`). -/
def canonT {L : ℕ} (x y : Fin L → Bool) (i : Fin L) : Bool :=
  (x i && !y i) && decide (∀ j : Fin L, j < i → x j = y j)

/-- Base clauses `eq:compare-opt-1`–`eq:compare-opt-6` (`main.tex:478-483`) for bit `0`
(1-based `i = 1`). -/
def compareGtBaseClauses (L : ℕ) (h0 : 0 < L) : CNF (CompVar L) :=
  let i0 : Fin L := ⟨0, h0⟩
  [ -- (35) (x_1 ∧ ¬y_1) → T_1
    [(.x i0, false), (.y i0, true), (.t i0, true)],
    -- (36) (x_1 ∧ y_1) → E_1
    [(.x i0, false), (.y i0, false), (.e i0, true)],
    -- (37) (¬x_1 ∧ ¬y_1) → E_1
    [(.x i0, true), (.y i0, true), (.e i0, true)],
    -- (38) (¬x_1 ∧ y_1) → ¬E_1
    [(.x i0, true), (.y i0, false), (.e i0, false)],
    -- (39) (¬x_1 ∧ y_1) → ¬T_1
    [(.x i0, true), (.y i0, false), (.t i0, false)],
    -- (40) ¬(T_1 ∧ E_1)
    [(.t i0, false), (.e i0, false)] ]

/-- Inductive step clauses `eq:compare-opt-7`–`eq:compare-opt-14` (`main.tex:484-491`) for bit
`k + 1` (1-based `i = k + 2 ≥ 2`). -/
def compareGtStepClauses (L : ℕ) (k : ℕ) (hk : k + 1 < L) : CNF (CompVar L) :=
  let ip : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
  let ic : Fin L := ⟨k + 1, hk⟩
  [ -- (41) ¬E_{i-1} → ¬E_i
    [(.e ip, true), (.e ic, false)],
    -- (42) ¬E_{i-1} → ¬T_i
    [(.e ip, true), (.t ic, false)],
    -- (43) (E_{i-1} ∧ x_i ∧ ¬y_i) → T_i
    [(.e ip, false), (.x ic, false), (.y ic, true), (.t ic, true)],
    -- (44) (E_{i-1} ∧ x_i ∧ y_i) → E_i
    [(.e ip, false), (.x ic, false), (.y ic, false), (.e ic, true)],
    -- (45) (E_{i-1} ∧ ¬x_i ∧ ¬y_i) → E_i
    [(.e ip, false), (.x ic, true), (.y ic, true), (.e ic, true)],
    -- (46) (E_{i-1} ∧ ¬x_i ∧ y_i) → ¬E_i
    [(.e ip, false), (.x ic, true), (.y ic, false), (.e ic, false)],
    -- (47) (E_{i-1} ∧ ¬x_i ∧ y_i) → ¬T_i
    [(.e ip, false), (.x ic, true), (.y ic, false), (.t ic, false)],
    -- (48) ¬(E_{i-1} ∧ T_i ∧ E_i)
    [(.e ip, false), (.t ic, false), (.e ic, false)] ]

/-- Defining clauses `eq:compare-opt-1`–`eq:compare-opt-14` (`main.tex:478-491`) across all bit
positions `0, ..., L - 1`. -/
def compareGtDefsCNF : (L : ℕ) → CNF (CompVar L)
  | 0 => []
  | L + 1 =>
      compareGtBaseClauses (L + 1) (Nat.zero_lt_succ L) ++
        (List.finRange L).flatMap
          (fun k => compareGtStepClauses (L + 1) k.val (Nat.succ_lt_succ k.isLt))

/-- Final disjunction clause `eq:compare-opt-15` (`main.tex:492`): `⋁_{i=1}^L T_i`. -/
def compareGtDisjClause (L : ℕ) : Clause (CompVar L) :=
  (List.finRange L).map (fun i => (.t i, true))

/-- Full binary-comparison CNF encoding `X > Y` (`eq:compare-opt-1`–`eq:compare-opt-15`,
`main.tex:477-493`). -/
def compareGtCNF (L : ℕ) : CNF (CompVar L) :=
  compareGtDefsCNF L ++ [compareGtDisjClause L]

/-- Relabeled binary-comparison CNF embedded into an arbitrary variable universe `V`. -/
def compareGtCNFOn {V : Type*} {L : ℕ} (x y t e : Fin L → V) : CNF V :=
  (compareGtCNF L).relabel fun
    | .x i => x i
    | .y i => y i
    | .t i => t i
    | .e i => e i

/-- Exact clause count of `compareGtDefsCNF`: `6 + 8 * k` clauses for `L = k + 1`. -/
theorem length_compareGtDefsCNF (k : ℕ) :
    (compareGtDefsCNF (k + 1)).length = 6 + 8 * k := by
  unfold compareGtDefsCNF
  rw [List.length_append]
  have hbase : (compareGtBaseClauses (k + 1) (Nat.zero_lt_succ k)).length = 6 := rfl
  have hsteps :
      ((List.finRange k).flatMap (fun j =>
        compareGtStepClauses (k + 1) j.val (Nat.succ_lt_succ j.isLt))).length = 8 * k := by
    rw [List.length_flatMap]
    have hmap :
        (List.finRange k).map (fun j =>
          (compareGtStepClauses (k + 1) j.val (Nat.succ_lt_succ j.isLt)).length) =
          List.replicate k 8 := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi1 hi2
        simp [compareGtStepClauses]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  omega

/-- Exact clause count of `compareGtCNF L`: `8 * L - 1` clauses for every `L ≥ 1`. -/
theorem length_compareGtCNF {L : ℕ} (hL : 1 ≤ L) :
    (compareGtCNF L).length = 8 * L - 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0) with ⟨k, rfl⟩
  unfold compareGtCNF
  rw [List.length_append, length_compareGtDefsCNF, List.length_singleton]
  omega

/-- Every clause in `compareGtDefsCNF L` has width at most `4`. -/
theorem length_le_four_of_mem_compareGtDefsCNF {L : ℕ} {c : Clause (CompVar L)}
    (hc : c ∈ compareGtDefsCNF L) : c.length ≤ 4 := by
  cases L with
  | zero => simp [compareGtDefsCNF] at hc
  | succ k =>
    simp only [compareGtDefsCNF, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and] at hc
    rcases hc with hbase | ⟨j, hstep⟩
    · simp only [compareGtBaseClauses, List.mem_cons, List.not_mem_nil, or_false] at hbase
      rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [compareGtStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hstep
      rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Canonical evaluation recurrence for `canonE` at bit `0`. -/
theorem canonE_zero {L : ℕ} (x y : Fin L → Bool) (h0 : 0 < L) :
    canonE x y ⟨0, h0⟩ = (x ⟨0, h0⟩ == y ⟨0, h0⟩) := by
  unfold canonE
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; exact h ⟨0, h0⟩ le_rfl
  · intro h j hj
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    exact h

/-- Canonical evaluation recurrence for `canonE` at bit `k + 1`. -/
theorem canonE_succ {L : ℕ} (x y : Fin L → Bool) {k : ℕ} (hk : k + 1 < L) :
    canonE x y ⟨k + 1, hk⟩ =
      (canonE x y ⟨k, Nat.lt_of_succ_lt hk⟩ && (x ⟨k + 1, hk⟩ == y ⟨k + 1, hk⟩)) := by
  unfold canonE
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun j hj => h j (le_trans hj (Nat.le_succ k)), h ⟨k + 1, hk⟩ le_rfl⟩
  · rintro ⟨hpre, hcur⟩ j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact hpre j (Nat.lt_succ_iff.mp hlt)
    · have : j = ⟨k + 1, hk⟩ := Fin.ext heq
      subst this
      exact hcur

/-- Canonical evaluation recurrence for `canonT` at bit `0`. -/
theorem canonT_zero {L : ℕ} (x y : Fin L → Bool) (h0 : 0 < L) :
    canonT x y ⟨0, h0⟩ = (x ⟨0, h0⟩ && !y ⟨0, h0⟩) := by
  unfold canonT
  have hdec : decide (∀ j : Fin L, j < ⟨0, h0⟩ → x j = y j) = true :=
    decide_eq_true fun j hj => (Nat.not_lt_zero j.val hj).elim
  rw [hdec, Bool.and_true]

/-- Canonical evaluation recurrence for `canonT` at bit `k + 1`. -/
theorem canonT_succ {L : ℕ} (x y : Fin L → Bool) {k : ℕ} (hk : k + 1 < L) :
    canonT x y ⟨k + 1, hk⟩ =
      (canonE x y ⟨k, Nat.lt_of_succ_lt hk⟩ && (x ⟨k + 1, hk⟩ && !y ⟨k + 1, hk⟩)) := by
  unfold canonT canonE
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hpre⟩
    exact ⟨fun j hj => hpre j (Nat.lt_succ_of_le hj), hxy⟩
  · rintro ⟨hpre, hxy⟩
    exact ⟨hxy, fun j hj => hpre j (Nat.lt_succ_iff.mp hj)⟩

/-- Base clauses `eq:compare-opt-1`–`6` hold iff `T_0 = canonT x y 0` and `E_0 = canonE x y 0`. -/
private theorem eval_compareGtBaseClauses_iff {L : ℕ} (h0 : 0 < L) (σ : CompVar L → Bool) :
    (compareGtBaseClauses L h0).eval σ = true ↔
      σ (.t ⟨0, h0⟩) = canonT (σ ∘ .x) (σ ∘ .y) ⟨0, h0⟩ ∧
        σ (.e ⟨0, h0⟩) = canonE (σ ∘ .x) (σ ∘ .y) ⟨0, h0⟩ := by
  rw [canonT_zero, canonE_zero]
  simp only [compareGtBaseClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false, Function.comp_apply]
  cases σ (.x ⟨0, h0⟩) <;> cases σ (.y ⟨0, h0⟩) <;>
    cases σ (.t ⟨0, h0⟩) <;> cases σ (.e ⟨0, h0⟩) <;> decide

/-- Step clauses `eq:compare-opt-7`–`14` hold iff `T_{k+1}` and `E_{k+1}` satisfy the one-step
recurrence given `E_k`. -/
private theorem eval_compareGtStepClauses_iff {L : ℕ} {k : ℕ} (hk : k + 1 < L)
    (σ : CompVar L → Bool) :
    (compareGtStepClauses L k hk).eval σ = true ↔
      σ (.t ⟨k + 1, hk⟩) =
          (σ (.e ⟨k, Nat.lt_of_succ_lt hk⟩) &&
            (σ (.x ⟨k + 1, hk⟩) && !σ (.y ⟨k + 1, hk⟩))) ∧
        σ (.e ⟨k + 1, hk⟩) =
          (σ (.e ⟨k, Nat.lt_of_succ_lt hk⟩) &&
            (σ (.x ⟨k + 1, hk⟩) == σ (.y ⟨k + 1, hk⟩))) := by
  simp only [compareGtStepClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ (.e ⟨k, Nat.lt_of_succ_lt hk⟩) <;>
    cases σ (.x ⟨k + 1, hk⟩) <;> cases σ (.y ⟨k + 1, hk⟩) <;>
    cases σ (.t ⟨k + 1, hk⟩) <;> cases σ (.e ⟨k + 1, hk⟩) <;> decide

/-- Unique determination of all auxiliary variables `T_i` and `E_i` by Formulas
`eq:compare-opt-1`–`eq:compare-opt-14` (`main.tex:478-494`). -/
theorem eval_compareGtDefsCNF_iff {L : ℕ} (σ : CompVar L → Bool) :
    (compareGtDefsCNF L).eval σ = true ↔
      ∀ i : Fin L,
        σ (.t i) = canonT (σ ∘ .x) (σ ∘ .y) i ∧
        σ (.e i) = canonE (σ ∘ .x) (σ ∘ .y) i := by
  cases L with
  | zero =>
    simp [compareGtDefsCNF]
  | succ k =>
    unfold compareGtDefsCNF
    rw [CNF.eval_append, Bool.and_eq_true, eval_compareGtBaseClauses_iff,
      CNF.eval_flatMap_eq_true_iff]
    constructor
    · rintro ⟨hbase, hsteps⟩ i
      rcases i with ⟨m, hm⟩
      induction m with
      | zero => exact hbase
      | succ m ih =>
        have hstep := (eval_compareGtStepClauses_iff hm σ).mp
          (hsteps ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (List.mem_finRange _))
        have hprev := ih (Nat.lt_of_succ_lt hm)
        rw [hprev.2] at hstep
        rw [canonT_succ, canonE_succ]
        exact hstep
    · intro hall
      refine ⟨hall ⟨0, Nat.zero_lt_succ k⟩, fun j _ => ?_⟩
      rw [eval_compareGtStepClauses_iff]
      have hcur := hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have hprev := hall ⟨j.val, Nat.lt_of_succ_lt (Nat.succ_lt_succ j.isLt)⟩
      rw [canonT_succ, canonE_succ] at hcur
      rw [hprev.2]
      exact hcur

/-- Evaluation of the final disjunction `eq:compare-opt-15` (`⋁_{i=1}^L T_i`). -/
theorem eval_compareGtDisjClause_iff {L : ℕ} (σ : CompVar L → Bool) :
    (compareGtDisjClause L).eval σ = true ↔ ∃ i : Fin L, σ (.t i) = true := by
  rw [Clause.eval_eq_true_iff]
  unfold compareGtDisjClause
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hl⟩; exact ⟨i, hl⟩
  · rintro ⟨i, hi⟩; exact ⟨(.t i, true), ⟨i, rfl⟩, hi⟩

/-- Exact evaluation characterization of the full binary-comparison CNF `compareGtCNF`
(`eq:compare-opt-1`–`eq:compare-opt-15`): an assignment satisfies `compareGtCNF L` iff its
auxiliaries match `canonT`/`canonE` and `fixedPointNat (σ ∘ .x) > fixedPointNat (σ ∘ .y)`. -/
theorem eval_compareGtCNF_iff {L : ℕ} (σ : CompVar L → Bool) :
    (compareGtCNF L).eval σ = true ↔
      (∀ i : Fin L,
        σ (.t i) = canonT (σ ∘ .x) (σ ∘ .y) i ∧
        σ (.e i) = canonE (σ ∘ .x) (σ ∘ .y) i) ∧
      fixedPointNat (σ ∘ .y) < fixedPointNat (σ ∘ .x) := by
  unfold compareGtCNF
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    eval_compareGtDefsCNF_iff, eval_compareGtDisjClause_iff, fixedPointNat_gt_iff_lexGt, lexGt_iff]
  constructor
  · rintro ⟨hdefs, ⟨i, hi⟩⟩
    refine ⟨hdefs, i, ?_⟩
    rw [(hdefs i).1] at hi
    unfold canonT at hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hi
    exact hi
  · rintro ⟨hdefs, ⟨i, hxy, hpre⟩⟩
    refine ⟨hdefs, i, ?_⟩
    rw [(hdefs i).1]
    unfold canonT
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨hxy, hpre⟩

/-- Exact evaluation characterization of the relabeled binary-comparison CNF `compareGtCNFOn`. -/
theorem eval_compareGtCNFOn_iff {V : Type*} {L : ℕ} (x y t e : Fin L → V) (σ : V → Bool) :
    (compareGtCNFOn x y t e).eval σ = true ↔
      (∀ i : Fin L,
        σ (t i) = canonT (fun j => σ (x j)) (fun j => σ (y j)) i ∧
        σ (e i) = canonE (fun j => σ (x j)) (fun j => σ (y j)) i) ∧
      fixedPointNat (fun i => σ (y i)) < fixedPointNat (fun i => σ (x i)) := by
  unfold compareGtCNFOn
  rw [CNF.eval_relabel, eval_compareGtCNF_iff]
  rfl

/-- Canonical total assignment to `CompVar L` determined by input bit vectors
`x, y : Fin L → Bool`. -/
def canonCompAssign {L : ℕ} (x y : Fin L → Bool) : CompVar L → Bool
  | .x i => x i
  | .y i => y i
  | .t i => canonT x y i
  | .e i => canonE x y i

/-- Soundness and completeness of the binary-comparison CNF (`eq:compare-opt-1`–`eq:compare-opt-15`,
`main.tex:477-494`) for `(n, m)`-bit fixed-point numbers `X > Y`: input vectors `(x, y)` extend to
a model of `compareGtCNF (n + m)` iff `fixedPointVal n m x > fixedPointVal n m y` (and the
extension is unique). -/
theorem satisfiable_compareGtCNF_iff (n m : ℕ) (x y : Fin (n + m) → Bool) :
    (∃ σ : CompVar (n + m) → Bool,
      (∀ i, σ (.x i) = x i) ∧ (∀ i, σ (.y i) = y i) ∧
      (compareGtCNF (n + m)).eval σ = true) ↔
    fixedPointVal n m y < fixedPointVal n m x := by
  rw [fixedPointVal_lt_iff_nat]
  constructor
  · rintro ⟨σ, hx, hy, hsat⟩
    have h := (eval_compareGtCNF_iff σ).mp hsat
    have hfx : σ ∘ CompVar.x = x := funext hx
    have hfy : σ ∘ CompVar.y = y := funext hy
    rw [hfx, hfy] at h
    exact h.2
  · intro hlt
    refine ⟨canonCompAssign x y, fun _ => rfl, fun _ => rfl, ?_⟩
    rw [eval_compareGtCNF_iff]
    exact ⟨fun _ => ⟨rfl, rfl⟩, hlt⟩

/-! ### Unit-propagation elimination theorems (`main.tex:474, 495`) -/

/-- Prefix partial assignment fixing bits `x_0, y_0, ..., x_k, y_k` (for `k < L`), leaving all
lower bits `j > k` and all auxiliary variables `T_i, E_i` completely unassigned. -/
def prefixInputAssign {L : ℕ} (k : Fin L) (x y : Fin L → Bool) : List (Literal (CompVar L)) :=
  (List.finRange (k.val + 1)).flatMap fun j =>
    let idx : Fin L := ⟨j.val, by omega⟩
    [(.x idx, x idx), (.y idx, y idx)]

private theorem mem_prefixInputAssign_x {L : ℕ} (k : Fin L) (x y : Fin L → Bool)
    {j : Fin L} (hj : j ≤ k) : (.x j, x j) ∈ prefixInputAssign k x y := by
  unfold prefixInputAssign
  rw [List.mem_flatMap]
  refine ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, List.mem_finRange _, ?_⟩
  simp

private theorem mem_prefixInputAssign_y {L : ℕ} (k : Fin L) (x y : Fin L → Bool)
    {j : Fin L} (hj : j ≤ k) : (.y j, y j) ∈ prefixInputAssign k x y := by
  unfold prefixInputAssign
  rw [List.mem_flatMap]
  refine ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, List.mem_finRange _, ?_⟩
  simp

private theorem prefixInputAssign_nodup_vars {L : ℕ} (k : Fin L) (x y : Fin L → Bool) :
    ((prefixInputAssign k x y).map Prod.fst).Nodup := by
  unfold prefixInputAssign
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro j _
    simp
  · refine (List.nodup_finRange (k.val + 1)).pairwise_of_forall_ne fun a _ b _ hab v hva hvb => ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
    rcases hva with rfl | rfl <;> rcases hvb with h | h
    · exact hab (Fin.ext (by simpa using congrArg Fin.val (CompVar.x.inj h)))
    · cases h
    · cases h
    · exact hab (Fin.ext (by simpa using congrArg Fin.val (CompVar.y.inj h)))

/-- Auxiliary lemma: if `prefixInputAssign k x y` has `x_j = y_j` for all `j < k`, and
`[] ∉ ((compareGtCNF L).restrictList (prefixInputAssign k x y)).unitPropagate`, then unit
propagation forces every auxiliary variable `E_j, T_j` (`0 ≤ j < L`) to its canonical value
(specifically, for `j < k`: `E_j = true, T_j = false`; at `j = k` when `x_k ≠ y_k`:
`E_k = false, T_k = x_k`; and for all `j > k`: `E_j = false, T_j = false`). -/
private theorem prefix_forces_aux_in_trail {L : ℕ} (k : Fin L) (x y : Fin L → Bool)
    (heqPre : ∀ j : Fin L, j < k → x j = y j)
    (hneK : x k ≠ y k)
    (hnoNil : [] ∉ ((compareGtCNF L).restrictList (prefixInputAssign k x y)).unitPropagate) :
    let trail := prefixInputAssign k x y ++
      ((compareGtCNF L).restrictList (prefixInputAssign k x y)).unitTrail
    (∀ j : Fin L, j < k → (.e j, true) ∈ trail ∧ (.t j, false) ∈ trail) ∧
    ((.e k, false) ∈ trail ∧ (.t k, x k) ∈ trail) ∧
    (∀ j : Fin L, k < j → (.e j, false) ∈ trail ∧ (.t j, false) ∈ trail) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)) with ⟨m, rfl⟩
  set assign := prefixInputAssign k x y
  set trail := assign ++ ((compareGtCNF (m + 1)).restrictList assign).unitTrail
  have hnd := prefixInputAssign_nodup_vars k x y
  have hbaseMem : ∀ c ∈ compareGtBaseClauses (m + 1) (Nat.zero_lt_succ m),
      c ∈ compareGtCNF (m + 1) := fun c hc =>
    List.mem_append_left _ (List.mem_append_left _ hc)
  have hstepMem : ∀ (j : ℕ) (hj : j + 1 < m + 1),
      ∀ c ∈ compareGtStepClauses (m + 1) j hj, c ∈ compareGtCNF (m + 1) := fun j hj c hc => by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [List.mem_flatMap]
    exact ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, List.mem_finRange _, hc⟩
  have hxIn : ∀ j : Fin (m + 1), j ≤ k → (.x j, x j) ∈ trail := fun j hj =>
    List.mem_append_left _ (mem_prefixInputAssign_x k x y hj)
  have hyIn : ∀ j : Fin (m + 1), j ≤ k → (.y j, y j) ∈ trail := fun j hj =>
    List.mem_append_left _ (mem_prefixInputAssign_y k x y hj)
  have hforce : ∀ {c : Clause (CompVar (m + 1))}, c ∈ compareGtCNF (m + 1) →
      ∀ {l : Literal (CompVar (m + 1))}, l ∈ c → c.count l = 1 →
      (∀ lit ∈ c, lit ≠ l → (lit.1, !lit.2) ∈ trail) → l ∈ trail :=
    fun {_} hc {_} hl hu ho => mem_trail_of_clause_forced hnd hnoNil hc hl hu ho
  have hforce2 : ∀ {a l : Literal (CompVar (m + 1))}, [a, l] ∈ compareGtCNF (m + 1) →
      a ≠ l → (a.1, !a.2) ∈ trail → l ∈ trail := fun {a l} hc hne ha =>
    hforce hc (by simp) (by simp [hne]) fun lit hlit h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · exact ha
      · exact absurd rfl h
  have hforce2' : ∀ {l a : Literal (CompVar (m + 1))}, [l, a] ∈ compareGtCNF (m + 1) →
      a ≠ l → (a.1, !a.2) ∈ trail → l ∈ trail := fun {l a} hc hne ha =>
    hforce hc (by simp) (by simp [hne]) fun lit hlit h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · exact absurd rfl h
      · exact ha
  have hforce3 : ∀ {a b l : Literal (CompVar (m + 1))}, [a, b, l] ∈ compareGtCNF (m + 1) →
      a ≠ l → b ≠ l → (a.1, !a.2) ∈ trail → (b.1, !b.2) ∈ trail → l ∈ trail :=
    fun {a b l} hc h1 h2 ha hb =>
      hforce hc (by simp) (by simp [h1, h2]) fun lit hlit h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact absurd rfl h
  have hforce3mid : ∀ {a l b : Literal (CompVar (m + 1))}, [a, l, b] ∈ compareGtCNF (m + 1) →
      a ≠ l → b ≠ l → (a.1, !a.2) ∈ trail → (b.1, !b.2) ∈ trail → l ∈ trail :=
    fun {a l b} hc h1 h2 ha hb =>
      hforce hc (by simp) (by simp [h1, h2]) fun lit hlit h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl
        · exact ha
        · exact absurd rfl h
        · exact hb
  have hforce4 : ∀ {a b c l : Literal (CompVar (m + 1))}, [a, b, c, l] ∈ compareGtCNF (m + 1) →
      a ≠ l → b ≠ l → c ≠ l →
      (a.1, !a.2) ∈ trail → (b.1, !b.2) ∈ trail → (c.1, !c.2) ∈ trail → l ∈ trail :=
    fun {a b c l} hc h1 h2 h3 ha hb hc' =>
      hforce hc (by simp) (by simp [h1, h2, h3]) fun lit hlit h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        rcases hlit with rfl | rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc'
        · exact absurd rfl h
  have hbase1 : [(.x ⟨0, Nat.zero_lt_succ m⟩, false), (.y ⟨0, Nat.zero_lt_succ m⟩, true),
      (.t ⟨0, Nat.zero_lt_succ m⟩, true)] ∈ compareGtCNF (m + 1) :=
    hbaseMem _ List.mem_cons_self
  have hbase2 : [(.x ⟨0, Nat.zero_lt_succ m⟩, false), (.y ⟨0, Nat.zero_lt_succ m⟩, false),
      (.e ⟨0, Nat.zero_lt_succ m⟩, true)] ∈ compareGtCNF (m + 1) :=
    hbaseMem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbase3 : [(.x ⟨0, Nat.zero_lt_succ m⟩, true), (.y ⟨0, Nat.zero_lt_succ m⟩, true),
      (.e ⟨0, Nat.zero_lt_succ m⟩, true)] ∈ compareGtCNF (m + 1) :=
    hbaseMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hbase4 : [(.x ⟨0, Nat.zero_lt_succ m⟩, true), (.y ⟨0, Nat.zero_lt_succ m⟩, false),
      (.e ⟨0, Nat.zero_lt_succ m⟩, false)] ∈ compareGtCNF (m + 1) :=
    hbaseMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hbase5 : [(.x ⟨0, Nat.zero_lt_succ m⟩, true), (.y ⟨0, Nat.zero_lt_succ m⟩, false),
      (.t ⟨0, Nat.zero_lt_succ m⟩, false)] ∈ compareGtCNF (m + 1) :=
    hbaseMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hbase6 : [(.t ⟨0, Nat.zero_lt_succ m⟩, false), (.e ⟨0, Nat.zero_lt_succ m⟩, false)] ∈
      compareGtCNF (m + 1) :=
    hbaseMem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hstep1 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, true), (.e ⟨r + 1, hr⟩, false)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ List.mem_cons_self
  have hstep2 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, true), (.t ⟨r + 1, hr⟩, false)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hstep3 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.x ⟨r + 1, hr⟩, false),
        (.y ⟨r + 1, hr⟩, true), (.t ⟨r + 1, hr⟩, true)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hstep4 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.x ⟨r + 1, hr⟩, false),
        (.y ⟨r + 1, hr⟩, false), (.e ⟨r + 1, hr⟩, true)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hstep5 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.x ⟨r + 1, hr⟩, true),
        (.y ⟨r + 1, hr⟩, true), (.e ⟨r + 1, hr⟩, true)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hstep6 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.x ⟨r + 1, hr⟩, true),
        (.y ⟨r + 1, hr⟩, false), (.e ⟨r + 1, hr⟩, false)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hstep7 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.x ⟨r + 1, hr⟩, true),
        (.y ⟨r + 1, hr⟩, false), (.t ⟨r + 1, hr⟩, false)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hstep8 : ∀ (r : ℕ) (hr : r + 1 < m + 1),
      [(.e ⟨r, Nat.lt_of_succ_lt hr⟩, false), (.t ⟨r + 1, hr⟩, false),
        (.e ⟨r + 1, hr⟩, false)] ∈ compareGtCNF (m + 1) :=
    fun r hr => hstepMem r hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hlt : ∀ j : Fin (m + 1), j < k → (.e j, true) ∈ trail ∧ (.t j, false) ∈ trail := by
    intro j
    rcases j with ⟨r, hr⟩
    induction r with
    | zero =>
      intro hlt0
      have h0le : (⟨0, hr⟩ : Fin (m + 1)) ≤ k := le_of_lt hlt0
      have hxy := heqPre ⟨0, hr⟩ hlt0
      have hx0 := hxIn ⟨0, hr⟩ h0le
      have hy0 := hyIn ⟨0, hr⟩ h0le
      have he0 : (.e ⟨0, hr⟩, true) ∈ trail := by
        cases hxv : x ⟨0, hr⟩
        · have hyv : y ⟨0, hr⟩ = false := by rw [← hxy, hxv]
          exact hforce3 hbase3 (by simp) (by simp)
            (by rw [hxv] at hx0; exact hx0) (by rw [hyv] at hy0; exact hy0)
        · have hyv : y ⟨0, hr⟩ = true := by rw [← hxy, hxv]
          exact hforce3 hbase2 (by simp) (by simp)
            (by rw [hxv] at hx0; exact hx0) (by rw [hyv] at hy0; exact hy0)
      have ht0 : (.t ⟨0, hr⟩, false) ∈ trail :=
        hforce2' hbase6 (by simp) he0
      exact ⟨he0, ht0⟩
    | succ r ih =>
      intro hltr
      have hrle : (⟨r + 1, hr⟩ : Fin (m + 1)) ≤ k := le_of_lt hltr
      have hprevE : (.e ⟨r, Nat.lt_of_succ_lt hr⟩, true) ∈ trail :=
        (ih (Nat.lt_of_succ_lt hr) (lt_trans (Nat.lt_succ_self r) hltr)).1
      have hxy := heqPre ⟨r + 1, hr⟩ hltr
      have hxr := hxIn ⟨r + 1, hr⟩ hrle
      have hyr := hyIn ⟨r + 1, hr⟩ hrle
      have heR : (.e ⟨r + 1, hr⟩, true) ∈ trail := by
        cases hxv : x ⟨r + 1, hr⟩
        · have hyv : y ⟨r + 1, hr⟩ = false := by rw [← hxy, hxv]
          exact hforce4 (hstep5 r hr) (by simp) (by simp) (by simp)
            hprevE (by rw [hxv] at hxr; exact hxr) (by rw [hyv] at hyr; exact hyr)
        · have hyv : y ⟨r + 1, hr⟩ = true := by rw [← hxy, hxv]
          exact hforce4 (hstep4 r hr) (by simp) (by simp) (by simp)
            hprevE (by rw [hxv] at hxr; exact hxr) (by rw [hyv] at hyr; exact hyr)
      have htR : (.t ⟨r + 1, hr⟩, false) ∈ trail :=
        hforce3mid (hstep8 r hr) (by simp) (by simp) hprevE heR
      exact ⟨heR, htR⟩
  have hatK : (.e k, false) ∈ trail ∧ (.t k, x k) ∈ trail := by
    have hxk := hxIn k le_rfl
    have hyk := hyIn k le_rfl
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      cases hxv : x ⟨0, hkv⟩
      · have hyv : y ⟨0, hkv⟩ = true := by
          cases h : y ⟨0, hkv⟩
          · exact absurd (hxv.trans h.symm) hneK
          · rfl
        have he0 : (.e ⟨0, hkv⟩, false) ∈ trail :=
          hforce3 hbase4 (by simp) (by simp)
            (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        have ht0 : (.t ⟨0, hkv⟩, false) ∈ trail :=
          hforce3 hbase5 (by simp) (by simp)
            (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        exact ⟨he0, ht0⟩
      · have hyv : y ⟨0, hkv⟩ = false := by
          cases h : y ⟨0, hkv⟩
          · rfl
          · exact absurd (hxv.trans h.symm) hneK
        have ht0 : (.t ⟨0, hkv⟩, true) ∈ trail :=
          hforce3 hbase1 (by simp) (by simp)
            (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        have he0 : (.e ⟨0, hkv⟩, false) ∈ trail :=
          hforce2 hbase6 (by simp) ht0
        exact ⟨he0, ht0⟩
    | succ r =>
      have hprevE : (.e ⟨r, Nat.lt_of_succ_lt hkv⟩, true) ∈ trail :=
        (hlt ⟨r, Nat.lt_of_succ_lt hkv⟩ (Nat.lt_succ_self r)).1
      have hneIdx : (⟨r, Nat.lt_of_succ_lt hkv⟩ : Fin (m + 1)) ≠ ⟨r + 1, hkv⟩ := by
        intro h; exact Nat.ne_of_lt (Nat.lt_succ_self r) (congrArg Fin.val h)
      cases hxv : x ⟨r + 1, hkv⟩
      · have hyv : y ⟨r + 1, hkv⟩ = true := by
          cases h : y ⟨r + 1, hkv⟩
          · exact absurd (hxv.trans h.symm) hneK
          · rfl
        have heK : (.e ⟨r + 1, hkv⟩, false) ∈ trail :=
          hforce4 (hstep6 r hkv) (by simp [hneIdx]) (by simp) (by simp)
            hprevE (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        have htK : (.t ⟨r + 1, hkv⟩, false) ∈ trail :=
          hforce4 (hstep7 r hkv) (by simp) (by simp) (by simp)
            hprevE (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        exact ⟨heK, htK⟩
      · have hyv : y ⟨r + 1, hkv⟩ = false := by
          cases h : y ⟨r + 1, hkv⟩
          · rfl
          · exact absurd (hxv.trans h.symm) hneK
        have htK : (.t ⟨r + 1, hkv⟩, true) ∈ trail :=
          hforce4 (hstep3 r hkv) (by simp) (by simp) (by simp)
            hprevE (by rw [hxv] at hxk; exact hxk) (by rw [hyv] at hyk; exact hyk)
        have heK : (.e ⟨r + 1, hkv⟩, false) ∈ trail :=
          hforce3 (hstep8 r hkv) (by simp [hneIdx]) (by simp) hprevE htK
        exact ⟨heK, htK⟩
  have hgt : ∀ j : Fin (m + 1), k < j → (.e j, false) ∈ trail ∧ (.t j, false) ∈ trail := by
    intro j
    rcases j with ⟨r, hr⟩
    induction r with
    | zero => intro h; exact (Nat.not_lt_zero k.val h).elim
    | succ r ih =>
      intro hkr
      have hprevE : (.e ⟨r, Nat.lt_of_succ_lt hr⟩, false) ∈ trail := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkr) with hlt' | heq'
        · exact (ih (Nat.lt_of_succ_lt hr) hlt').1
        · have : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (m + 1)) = k := Fin.ext heq'.symm
          rw [this]
          exact hatK.1
      have heR : (.e ⟨r + 1, hr⟩, false) ∈ trail :=
        hforce2 (hstep1 r hr) (by simp) hprevE
      have htR : (.t ⟨r + 1, hr⟩, false) ∈ trail :=
        hforce2 (hstep2 r hr) (by simp) hprevE
      exact ⟨heR, htR⟩
  exact ⟨hlt, hatK, hgt⟩

/-- **Unit-Propagation Elimination Theorem (Positive Prefix)** (`main.tex:474, 495`):
if bits `0, ..., k - 1` of `X` and `Y` agree and bit `k` decides `X > Y` (`x_k = 1, y_k = 0`), then
restricting `compareGtCNF L` to the prefix `(x_0, y_0), ..., (x_k, y_k)` and running
`Cslib.Logic.PL.CNF.unitPropagate` eliminates **every single clause** (`unitPropagate = []`),
leaving zero active clauses or variables for any lower bits `j > k`. -/
theorem compareGtCNF_unitPropagate_eq_nil_of_pos_prefix {L : ℕ} (k : Fin L)
    (x y : Fin L → Bool)
    (heqPre : ∀ j : Fin L, j < k → x j = y j)
    (hxk : x k = true) (hyk : y k = false) :
    ((compareGtCNF L).restrictList (prefixInputAssign k x y)).unitPropagate = [] := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)) with ⟨m, rfl⟩
  set assign := prefixInputAssign k x y
  set ψ := (compareGtCNF (m + 1)).restrictList assign
  set trail := assign ++ ψ.unitTrail
  have hnd := prefixInputAssign_nodup_vars k x y
  have hsat : ψ.Satisfiable := by
    rw [CNF.satisfiable_restrictList_iff _ hnd]
    refine ⟨canonCompAssign x y, ?_, ?_⟩
    · intro l hl
      change l ∈ prefixInputAssign k x y at hl
      unfold prefixInputAssign at hl
      rw [List.mem_flatMap] at hl
      rcases hl with ⟨j, _, hlj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlj
      rcases hlj with rfl | rfl <;> rfl
    · rw [eval_compareGtCNF_iff]
      refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
      rw [fixedPointNat_gt_iff_lexGt, lexGt_iff]
      exact ⟨k, ⟨hxk, hyk⟩, heqPre⟩
  have hnoNil : [] ∉ ψ.unitPropagate :=
    fun h => CNF.not_satisfiable_of_nil_mem_unitPropagate h hsat
  have hneK : x k ≠ y k := by rw [hxk, hyk]; decide
  obtain ⟨hlt, hatK, hgt⟩ := prefix_forces_aux_in_trail k x y heqPre hneK hnoNil
  have hndTrail : (trail.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, CNF.unitTrail_nodup_vars ψ, ?_⟩
    intro v hv1 u hu2 heq
    subst heq
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hu2
    have hsub := CNF.vars_restrictList_subset _ assign
      (List.mem_toFinset.mpr (CNF.mem_vars_of_mem_unitTrail ψ hlit))
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hsub
    exact hsub.2 hv1
  have hupEq : ψ.unitPropagate = (compareGtCNF (m + 1)).restrictList trail := by
    rw [CNF.unitPropagate_eq_restrictList, restrictList_append]
  rw [List.eq_nil_iff_forall_not_mem]
  intro c' hc'
  rw [hupEq, mem_restrictList_iff hndTrail] at hc'
  obtain ⟨c, hc, hnoSat, rfl⟩ := hc'
  have hxIn : ∀ j : Fin (m + 1), j ≤ k → (.x j, x j) ∈ trail := fun j hj =>
    List.mem_append_left _ (mem_prefixInputAssign_x k x y hj)
  have hyIn : ∀ j : Fin (m + 1), j ≤ k → (.y j, y j) ∈ trail := fun j hj =>
    List.mem_append_left _ (mem_prefixInputAssign_y k x y hj)
  simp only [compareGtCNF, compareGtDefsCNF, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_singleton] at hc
  rcases hc with (hbase | ⟨j, hstep⟩) | rfl
  · -- Base clauses (31)-(36) at bit 0
    have h0le : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≤ k := Nat.zero_le k.val
    have hx0 := hxIn ⟨0, Nat.zero_lt_succ m⟩ h0le
    have hy0 := hyIn ⟨0, Nat.zero_lt_succ m⟩ h0le
    simp only [compareGtBaseClauses, List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hkEq : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk0
      subst hkEq
      have htk' : (.t ⟨0, Nat.zero_lt_succ m⟩, true) ∈ trail := by
        have ht := hatK.2; rw [hxk] at ht; exact ht
      have hxk' : (.x ⟨0, Nat.zero_lt_succ m⟩, true) ∈ trail := by rw [hxk] at hx0; exact hx0
      have hyk' : (.y ⟨0, Nat.zero_lt_succ m⟩, false) ∈ trail := by rw [hyk] at hy0; exact hy0
      rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnoSat (.t ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) htk'
      · exact hnoSat (.y ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) hyk'
      · exact hnoSat (.x ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) hxk'
      · exact hnoSat (.x ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) hxk'
      · exact hnoSat (.x ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) hxk'
      · exact hnoSat (.e ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) hatK.1
    · have h0lt : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) < k := hkpos
      have hxy := heqPre ⟨0, Nat.zero_lt_succ m⟩ h0lt
      obtain ⟨he0, ht0⟩ := hlt ⟨0, Nat.zero_lt_succ m⟩ h0lt
      rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl
      · cases hxv : x ⟨0, Nat.zero_lt_succ m⟩
        · exact hnoSat (.x ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) (by rw [hxv] at hx0; exact hx0)
        · have hyv : y ⟨0, Nat.zero_lt_succ m⟩ = true := by rw [← hxy, hxv]
          exact hnoSat (.y ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) (by rw [hyv] at hy0; exact hy0)
      · exact hnoSat (.e ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) he0
      · exact hnoSat (.e ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) he0
      · cases hxv : x ⟨0, Nat.zero_lt_succ m⟩
        · have hyv : y ⟨0, Nat.zero_lt_succ m⟩ = false := by rw [← hxy, hxv]
          exact hnoSat (.y ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) (by rw [hyv] at hy0; exact hy0)
        · exact hnoSat (.x ⟨0, Nat.zero_lt_succ m⟩, true) (by simp) (by rw [hxv] at hx0; exact hx0)
      · exact hnoSat (.t ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) ht0
      · exact hnoSat (.t ⟨0, Nat.zero_lt_succ m⟩, false) (by simp) ht0
  · -- Step clauses (37)-(44) at bit j + 1
    let ip : Fin (m + 1) := ⟨j.val, Nat.lt_of_succ_lt (Nat.succ_lt_succ j.isLt)⟩
    let ic : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    simp only [compareGtStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases lt_trichotomy ic k with hltc | heqc | hgtc
    · -- j + 1 < k: E_{j} = true, E_{j+1} = true, T_{j+1} = false, x_{j+1} = y_{j+1}
      have hpreE : (.e ip, true) ∈ trail := (hlt ip (lt_trans (Nat.lt_succ_self j.val) hltc)).1
      obtain ⟨heC, htC⟩ := hlt ic hltc
      have hxy := heqPre ic hltc
      have hxC := hxIn ic (le_of_lt hltc)
      have hyC := hyIn ic (le_of_lt hltc)
      rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnoSat (.e ip, true) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, true) (by simp [ip]) hpreE
      · cases hxv : x ic
        · exact hnoSat (.x ic, false) (by simp [ic]) (by rw [hxv] at hxC; exact hxC)
        · have hyv : y ic = true := by rw [← hxy, hxv]
          exact hnoSat (.y ic, true) (by simp [ic]) (by rw [hyv] at hyC; exact hyC)
      · exact hnoSat (.e ic, true) (by simp [ic]) heC
      · exact hnoSat (.e ic, true) (by simp [ic]) heC
      · cases hxv : x ic
        · have hyv : y ic = false := by rw [← hxy, hxv]
          exact hnoSat (.y ic, false) (by simp [ic]) (by rw [hyv] at hyC; exact hyC)
        · exact hnoSat (.x ic, true) (by simp [ic]) (by rw [hxv] at hxC; exact hxC)
      · exact hnoSat (.t ic, false) (by simp [ic]) htC
      · exact hnoSat (.t ic, false) (by simp [ic]) htC
    · -- j + 1 = k: E_{j} = true, x_k = true, y_k = false, T_k = true, E_k = false
      have hpreE : (.e ip, true) ∈ trail :=
        (hlt ip (by rw [← heqc]; exact Nat.lt_succ_self j.val)).1
      have hxC : (.x ic, true) ∈ trail := by
        rw [heqc]; have h := hxIn k le_rfl; rw [hxk] at h; exact h
      have hyC : (.y ic, false) ∈ trail := by
        rw [heqc]; have h := hyIn k le_rfl; rw [hyk] at h; exact h
      have htC : (.t ic, true) ∈ trail := by
        rw [heqc]; have h := hatK.2; rw [hxk] at h; exact h
      have heC : (.e ic, false) ∈ trail := by
        rw [heqc]; exact hatK.1
      rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnoSat (.e ip, true) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, true) (by simp [ip]) hpreE
      · exact hnoSat (.t ic, true) (by simp [ic]) htC
      · exact hnoSat (.y ic, false) (by simp [ic]) hyC
      · exact hnoSat (.x ic, true) (by simp [ic]) hxC
      · exact hnoSat (.e ic, false) (by simp [ic]) heC
      · exact hnoSat (.x ic, true) (by simp [ic]) hxC
      · exact hnoSat (.e ic, false) (by simp [ic]) heC
    · -- j + 1 > k: E_j = false, E_{j+1} = false, T_{j+1} = false (lower bits x, y untouched!)
      have hpreE : (.e ip, false) ∈ trail := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hgtc) with hlt' | heq'
        · exact (hgt ip hlt').1
        · have : ip = k := Fin.ext heq'.symm
          rw [this]
          exact hatK.1
      obtain ⟨heC, htC⟩ := hgt ic hgtc
      rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnoSat (.e ic, false) (by simp [ic]) heC
      · exact hnoSat (.t ic, false) (by simp [ic]) htC
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
      · exact hnoSat (.e ip, false) (by simp [ip]) hpreE
  · -- Final disjunction clause (45): satisfied by (.t k, true) ∈ trail
    have htk' : (.t k, true) ∈ trail := by have h := hatK.2; rw [hxk] at h; exact h
    refine hnoSat (.t k, true) ?_ htk'
    unfold compareGtDisjClause
    exact List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩

/-- **Unit-Propagation Conflict Detection (Negative Prefix)** (`main.tex:495`):
if bits `0, ..., k - 1` of `X` and `Y` agree and bit `k` decides `X < Y` (`x_k = 0, y_k = 1`), then
`unitPropagate` derives the empty clause `[]` without inspecting any lower bits `j > k`. -/
theorem compareGtCNF_nil_mem_unitPropagate_of_neg_prefix {L : ℕ} (k : Fin L)
    (x y : Fin L → Bool)
    (heqPre : ∀ j : Fin L, j < k → x j = y j)
    (hxk : x k = false) (hyk : y k = true) :
    [] ∈ ((compareGtCNF L).restrictList (prefixInputAssign k x y)).unitPropagate := by
  by_contra hnoNil
  have hneK : x k ≠ y k := by rw [hxk, hyk]; decide
  obtain ⟨hlt, hatK, hgt⟩ := prefix_forces_aux_in_trail k x y heqPre hneK hnoNil
  set assign := prefixInputAssign k x y
  set ψ := (compareGtCNF L).restrictList assign
  set trail := assign ++ ψ.unitTrail
  have hnd := prefixInputAssign_nodup_vars k x y
  have hndTrail : (trail.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, CNF.unitTrail_nodup_vars ψ, ?_⟩
    intro v hv1 u hu2 heq
    subst heq
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hu2
    have hsub := CNF.vars_restrictList_subset _ assign
      (List.mem_toFinset.mpr (CNF.mem_vars_of_mem_unitTrail ψ hlit))
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hsub
    exact hsub.2 hv1
  have hallTFalse : ∀ i : Fin L, (.t i, false) ∈ trail := by
    intro i
    rcases lt_trichotomy i k with h1 | rfl | h2
    · exact (hlt i h1).2
    · have h := hatK.2; rw [hxk] at h; exact h
    · exact (hgt i h2).2
  have hnoTTrue : ∀ i : Fin L, (.t i, true) ∉ trail := by
    intro i htrue
    have hfalse := hallTFalse i
    rcases List.getElem_of_mem htrue with ⟨a, ha, haEq⟩
    rcases List.getElem_of_mem hfalse with ⟨b, hb, hbEq⟩
    have hab : a = b := by
      have hnd' := List.nodup_iff_injective_getElem.mp hndTrail
      have := @hnd' ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ (by simp [haEq, hbEq])
      exact Fin.ext_iff.mp this
    subst hab
    rw [haEq] at hbEq
    cases hbEq
  have hnilMem : [] ∈ ψ.unitPropagate := by
    rw [CNF.unitPropagate_eq_restrictList, restrictList_append, mem_restrictList_iff hndTrail]
    refine ⟨compareGtDisjClause L, List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
    · intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact hnoTTrue i
    · symm
      rw [List.filter_eq_nil_iff]
      intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      simpa using hallTFalse i
  exact hnoNil hnilMem

/-! ### Tseitin comparison encoding (`eq:compare-tseitin-1`–`eq:compare-tseitin-end`) -/

/-- Input variable type for propositional comparison formulas (`x_i` and `y_i`). -/
inductive CompInputVar (L : ℕ) where
  /-- Bit `x_i` of `X`. -/
  | x (i : Fin L)
  /-- Bit `y_i` of `Y`. -/
  | y (i : Fin L)
  deriving DecidableEq, Repr

/-- Propositional biconditional `A ↔ B` encoded in `Cslib.Logic.PL.Proposition`. -/
def propIff {Atom : Type*} (A B : Proposition Atom) : Proposition Atom :=
  Proposition.and (Proposition.imp A B) (Proposition.imp B A)

/-- Propositional conjunction of a list of propositions. -/
def propAndList {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => ⊤
  | [A] => A
  | A :: As => Proposition.and A (propAndList As)

/-- Propositional disjunction of a list of propositions. -/
def propOrList {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => ⊥
  | [A] => A
  | A :: As => Proposition.or A (propOrList As)

/-- Propositional formula `eq:compare-tseitin-1` (`main.tex:456`) as a `Cslib.Logic.PL.Proposition`:
`⋁_{i=0}^{L-1} ((x_i ∧ ¬y_i) ∧ ⋀_{j < i} (x_j ↔ y_j))`. -/
def lexGtProp (L : ℕ) : Proposition (CompInputVar L) :=
  propOrList <| (List.finRange L).map fun i =>
    let cur :=
      Proposition.and (Proposition.atom (.x i)) (Proposition.neg (Proposition.atom (.y i)))
    let pre := ((List.finRange L).filter (· < i)).map fun j =>
      propIff (Proposition.atom (.x j)) (Proposition.atom (.y j))
    Proposition.and cur (propAndList pre)

private theorem eval_propAndList {Atom : Type*} (v : Atom → Bool) (l : List (Proposition Atom)) :
    (propAndList l).eval v = true ↔ ∀ A ∈ l, A.eval v = true := by
  induction l with
  | nil =>
    simp only [propAndList, List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    change (Proposition.imp .falsum .falsum).eval v = true
    rw [Proposition.eval_imp_bool, Proposition.eval_falsum_bool]
    rfl
  | cons A As ih =>
    cases As with
    | nil => simp [propAndList]
    | cons B Bs =>
      simp only [propAndList, Proposition.eval_and_bool, Bool.and_eq_true, List.mem_cons,
        forall_eq_or_imp, ih]

private theorem eval_propOrList {Atom : Type*} (v : Atom → Bool) (l : List (Proposition Atom)) :
    (propOrList l).eval v = true ↔ ∃ A ∈ l, A.eval v = true := by
  induction l with
  | nil => simp [propOrList, Proposition.eval_bot_bool]
  | cons A As ih =>
    cases As with
    | nil => simp [propOrList]
    | cons B Bs =>
      simp only [propOrList, Proposition.eval_or_bool, Bool.or_eq_true, List.mem_cons,
        exists_eq_or_imp, ih]

/-- `lexGtProp L` evaluates to `true` iff `fixedPointNat x > fixedPointNat y`
(`eq:compare-tseitin-1`, `main.tex:456`). -/
theorem eval_lexGtProp_iff {L : ℕ} (v : CompInputVar L → Bool) :
    (lexGtProp L).eval v = true ↔
      fixedPointNat (fun i => v (.y i)) < fixedPointNat (fun i => v (.x i)) := by
  rw [fixedPointNat_gt_iff_lexGt, lexGt_iff]
  unfold lexGtProp
  rw [eval_propOrList]
  simp only [List.mem_map, List.mem_finRange, true_and]
  have hstep : ∀ i : Fin L,
      ((Proposition.and (Proposition.atom (.x i)) (Proposition.neg (Proposition.atom (.y i)))).and
        (propAndList (((List.finRange L).filter (· < i)).map fun j =>
          propIff (Proposition.atom (.x j)) (Proposition.atom (.y j))))).eval v = true ↔
      (v (.x i) = true ∧ v (.y i) = false) ∧ ∀ j : Fin L, j < i → v (.x j) = v (.y j) := by
    intro i
    rw [Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool, Bool.and_eq_true,
      Proposition.eval_atom_bool, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
      Proposition.eval_bot_bool, Bool.or_false, Bool.not_eq_true', eval_propAndList]
    refine and_congr_right fun _ => ?_
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    unfold propIff
    rw [Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_imp_bool,
      Proposition.eval_imp_bool, Proposition.eval_atom_bool, Proposition.eval_atom_bool]
    cases v (.x j) <;> cases v (.y j) <;> decide
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, (hstep i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, (hstep i).mpr hi⟩

/-- Soundness and completeness of `CslibFrontier`'s canonical `Proposition.tseitinCNF` applied to
Formula `eq:compare-tseitin-1` (`lexGtProp L`). -/
theorem satisfiable_tseitinCNF_lexGtProp_iff (L : ℕ) :
    (lexGtProp L).tseitinCNF.Satisfiable ↔
      ∃ x y : Fin L → Bool, fixedPointNat y < fixedPointNat x := by
  rw [Proposition.satisfiable_tseitinCNF_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i => v (.x i), fun i => v (.y i), (eval_lexGtProp_iff v).mp hv⟩
  · rintro ⟨x, y, hlt⟩
    let v : CompInputVar L → Bool := fun
      | .x i => x i
      | .y i => y i
    exact ⟨v, (eval_lexGtProp_iff v).mpr hlt⟩

/-! ### Concrete 2-bit Tseitin CNF (`eq:compare-tseitin-start`–`eq:compare-tseitin-end`) and
`main.tex:469` disproof -/

/-- Variable type for the 2-bit (`n + m = 2`) Tseitin example `eq:compare-tseitin-start`–`end`
(`main.tex:460-468`). -/
inductive Tseitin2Var where
  /-- Input bit `x_1` (MSB). -/ | x1
  /-- Input bit `x_2` (LSB). -/ | x2
  /-- Input bit `y_1` (MSB). -/ | y1
  /-- Input bit `y_2` (LSB). -/ | y2
  /-- Tseitin variable `u_1`. -/ | u1
  /-- Tseitin variable `u_2`. -/ | u2
  /-- Tseitin variable `u_3`. -/ | u3
  /-- Tseitin variable `u_4`. -/ | u4
  /-- Tseitin variable `u_5`. -/ | u5
  /-- Tseitin variable `u_6`. -/ | u6
  /-- Tseitin variable `u_7`. -/ | u7
  deriving DecidableEq, Repr

/-- Standard 3-clause CNF encoding of `a ↔ (b ∨ c)` (`main.tex:469`):
`(¬a ∨ b ∨ c) ∧ (¬b ∨ a) ∧ (¬c ∨ a)`. -/
def orIffClauses {V : Type*} (a : V) (b c : Literal V) : CNF V :=
  [ [(a, false), b, c],
    [b.negate, (a, true)],
    [c.negate, (a, true)] ]

/-- Standard 3-clause CNF encoding of `a ↔ (b ∧ c)`:
`(¬a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ ¬c ∨ a)`. -/
def andIffClauses {V : Type*} (a : V) (b c : Literal V) : CNF V :=
  [ [(a, false), b],
    [(a, false), c],
    [b.negate, c.negate, (a, true)] ]

/-- Literal 4-clause CNF for `a ↔ (b ∧ c)` stated in `main.tex:469`:
`(¬a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ a) ∧ (¬c ∨ a)`. -/
def paperLiteralAndIffClauses {V : Type*} (a : V) (b c : Literal V) : CNF V :=
  [ [(a, false), b],
    [(a, false), c],
    [b.negate, (a, true)],
    [c.negate, (a, true)] ]

/-- `orIffClauses a b c` is logically equivalent to `a ↔ (b ∨ c)`. -/
theorem eval_orIffClauses_iff {V : Type*} (σ : V → Bool) (a : V) (b c : Literal V) :
    (orIffClauses a b c).eval σ = true ↔ σ a = (b.eval σ || c.eval σ) := by
  simp only [orIffClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_negate, Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ a <;> cases b.eval σ <;> cases c.eval σ <;> decide

/-- `andIffClauses a b c` is logically equivalent to `a ↔ (b ∧ c)`. -/
theorem eval_andIffClauses_iff {V : Type*} (σ : V → Bool) (a : V) (b c : Literal V) :
    (andIffClauses a b c).eval σ = true ↔ σ a = (b.eval σ && c.eval σ) := by
  simp only [andIffClauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_negate, Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ a <;> cases b.eval σ <;> cases c.eval σ <;> decide

/-- Formalization Note (`main.tex:469`): the literal 4-clause conjunction
`(¬a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ a) ∧ (¬c ∨ a)` forces `a = b = c` and is therefore **not** logically
equivalent to `a ↔ (b ∧ c)` (refuted at `a = false, b = true, c = false`). -/
theorem not_equiv_paperLiteralAndIffClauses :
    ∃ (σ : Fin 3 → Bool),
      (σ 0 = (Literal.eval σ (1, true) && Literal.eval σ (2, true))) ∧
      (paperLiteralAndIffClauses (0 : Fin 3) (1, true) (2, true)).eval σ = false := by
  refine ⟨fun i => i == 1, ?_, ?_⟩ <;> decide

/-- Corrected 2-bit Tseitin CNF for `eq:compare-tseitin-start`–`eq:compare-tseitin-end`
(`main.tex:460-468`), using `orIffClauses` and the sound 3-clause `andIffClauses`. -/
def tseitinCompare2CNF : CNF Tseitin2Var :=
  [[(.u1, true)]] ++
    orIffClauses .u1 (.u2, true) (.u3, true) ++
    andIffClauses .u2 (.x1, true) (.y1, false) ++
    andIffClauses .u3 (.u4, true) (.u5, true) ++
    orIffClauses .u4 (.u6, true) (.u7, true) ++
    andIffClauses .u5 (.x2, true) (.y2, false) ++
    andIffClauses .u6 (.x1, true) (.y1, true) ++
    andIffClauses .u7 (.x1, false) (.y1, false)

/-- Literal 2-bit Tseitin CNF obtained by applying the paper's verbatim 4-clause `a ↔ (b ∧ c)` rule
(`main.tex:469`) to Formulas `eq:compare-tseitin-start`–`eq:compare-tseitin-end`. -/
def paperLiteralTseitinCompare2CNF : CNF Tseitin2Var :=
  [[(.u1, true)]] ++
    orIffClauses .u1 (.u2, true) (.u3, true) ++
    paperLiteralAndIffClauses .u2 (.x1, true) (.y1, false) ++
    paperLiteralAndIffClauses .u3 (.u4, true) (.u5, true) ++
    orIffClauses .u4 (.u6, true) (.u7, true) ++
    paperLiteralAndIffClauses .u5 (.x2, true) (.y2, false) ++
    paperLiteralAndIffClauses .u6 (.x1, true) (.y1, true) ++
    paperLiteralAndIffClauses .u7 (.x1, false) (.y1, false)

/-- Formalization Note (`main.tex:469`): applying the literal 4-clause `a ↔ (b ∧ c)` rule to the
2-bit Tseitin system `eq:compare-tseitin-start`–`end` produces an unsatisfiable CNF (every
assignment violates either `u_2`, `u_6`, or `u_7`). -/
theorem not_satisfiable_paperLiteralTseitinCompare2CNF :
    ¬ paperLiteralTseitinCompare2CNF.Satisfiable := by
  rintro ⟨σ, hsat⟩
  simp only [paperLiteralTseitinCompare2CNF, paperLiteralAndIffClauses, orIffClauses,
    CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Std.Sat.Literal.negate, Bool.and_eq_true, Bool.or_false] at hsat
  rcases hsat with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hu2⟩, _⟩, _⟩, _⟩, hu6⟩, hu7⟩
  cases hx : σ .x1 <;> cases hy : σ .y1 <;>
    cases h2 : σ .u2 <;> cases h6 : σ .u6 <;> cases h7 : σ .u7 <;>
    simp_all

/-- Soundness and completeness of the corrected 2-bit Tseitin CNF `tseitinCompare2CNF`:
an input pair `(x_1, x_2), (y_1, y_2)` extends to a model of `tseitinCompare2CNF` iff `X > Y`. -/
theorem satisfiable_tseitinCompare2CNF_iff (x1 x2 y1 y2 : Bool) :
    (∃ σ : Tseitin2Var → Bool,
      σ .x1 = x1 ∧ σ .x2 = x2 ∧ σ .y1 = y1 ∧ σ .y2 = y2 ∧
      tseitinCompare2CNF.eval σ = true) ↔
    fixedPointNat (fun i : Fin 2 => if i = 0 then y1 else y2) <
      fixedPointNat (fun i : Fin 2 => if i = 0 then x1 else x2) := by
  have hnat :
      (fixedPointNat (fun i : Fin 2 => if i = 0 then y1 else y2) <
        fixedPointNat (fun i : Fin 2 => if i = 0 then x1 else x2)) ↔
      ((x1 && !y1) || ((x1 == y1) && (x2 && !y2))) = true := by
    rw [fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_succ, fixedPointNat_succ,
      fixedPointNat_zero_len, fixedPointNat_zero_len]
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide
  rw [hnat]
  constructor
  · rintro ⟨σ, hx1, hx2, hy1, hy2, hsat⟩
    simp only [tseitinCompare2CNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_cons,
      CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_true,
      eval_orIffClauses_iff, eval_andIffClauses_iff, Literal.eval_mk] at hsat
    rcases hsat with ⟨⟨⟨⟨⟨⟨⟨hu1, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    have hu1' : σ .u1 = true := by simpa using hu1
    rw [hu1', h2, h3, h4, h5, h6, h7, hx1, hx2, hy1, hy2] at h1
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp at h1 ⊢
  · intro hgt
    let σ : Tseitin2Var → Bool := fun
      | .x1 => x1
      | .x2 => x2
      | .y1 => y1
      | .y2 => y2
      | .u6 => x1 && y1
      | .u7 => !x1 && !y1
      | .u4 => (x1 && y1) || (!x1 && !y1)
      | .u5 => x2 && !y2
      | .u3 => ((x1 && y1) || (!x1 && !y1)) && (x2 && !y2)
      | .u2 => x1 && !y1
      | .u1 => (x1 && !y1) || (((x1 && y1) || (!x1 && !y1)) && (x2 && !y2))
    refine ⟨σ, rfl, rfl, rfl, rfl, ?_⟩
    simp only [tseitinCompare2CNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_cons,
      CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_true,
      eval_orIffClauses_iff, eval_andIffClauses_iff, Literal.eval_mk]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [σ] at hgt ⊢

/-- **Unit-Propagation Separation (Tseitin vs. Binary-Comparison)** (`main.tex:472-474, 495`):
when `x_1 = 1` and `y_1 = 0`, `Cslib.Logic.PL.CNF.unitPropagate` on `tseitinCompare2CNF` leaves
the 3 clauses encoding `u_5 ↔ (x_2 ∧ ¬y_2)` active (`unitPropagate ≠ []`), whereas
`unitPropagate` on `compareGtCNF 2` reduces completely to `[]`. -/
theorem tseitinCompare2CNF_unitPropagate_vs_compareGtCNF :
    (tseitinCompare2CNF.restrictList [(.x1, true), (.y1, false)]).unitPropagate =
      andIffClauses .u5 (.x2, true) (.y2, false) ∧
    ((compareGtCNF 2).restrictList [(.x 0, true), (.y 0, false)]).unitPropagate = [] := by
  refine ⟨by decide, ?_⟩
  have hpref :
      prefixInputAssign (L := 2) 0 (fun i => if i = 0 then true else false) (fun _ => false) =
        [(.x 0, true), (.y 0, false)] := by
    decide
  rw [← hpref]
  exact compareGtCNF_unitPropagate_eq_nil_of_pos_prefix (L := 2) (k := 0)
    (x := fun i => if i = 0 then true else false)
    (y := fun _ => false)
    (fun j hj => (Fin.not_lt_zero j hj).elim) rfl rfl

end Papers.arxiv_2604_16489
