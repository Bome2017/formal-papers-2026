module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Sym.Sym2

/-!
# Rankings, Counterexamples, and Interactive Oracles

This module defines the rankings, unordered item pairs, truthfulness predicates, counterexample
oracles, and bounded-fuel deterministic execution semantics for Noga Alon, Shay Moran, and
Shlomo Moran, *Sorting from Counterexamples* (`arXiv:2608.21579v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.Precedes`: strict linear-order relation `i ≺_π j` induced by a
  ranking `π : Equiv.Perm (Fin n)` (`π.symm i < π.symm j`).
* `Papers.arxiv_2608_21579.rankingEquivLinearOrder`: canonical bijection between rankings
  `Equiv.Perm (Fin n)` and `LinearOrder (Fin n)`.
* `Papers.arxiv_2608_21579.ItemPair`: unordered pairs `{i, j}` of distinct items in `Fin n`.
* `Papers.arxiv_2608_21579.AgreesOnPair`, `Papers.arxiv_2608_21579.IsTruthfulPair`,
  `Papers.arxiv_2608_21579.IsUntruthfulPair`: agreement, truthfulness, and untruthfulness of a
  returned counterexample pair with respect to a proposed ranking `π` and target ranking `π⋆`.
* `Papers.arxiv_2608_21579.OracleReply`, `Papers.arxiv_2608_21579.CounterexampleOracle`,
  `Papers.arxiv_2608_21579.DetLearner`, `Papers.arxiv_2608_21579.IsAdmissibleOracle`:
  interactive counterexample oracle with at most `k` untruthful counterexamples and truthful
  confirmation.
* `Papers.arxiv_2608_21579.queryCountUpTo`: bounded-fuel execution of a deterministic proper
  learner against a counterexample oracle.

## Source correspondence

* Ranking-from-counterexamples interaction model: `main.tex`
  (Section 1 model box, lines 139–161).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

/-! ### Rankings and linear orders on `Fin n` -/

/-- Item `i` precedes item `j` in the ranking `π : Equiv.Perm (Fin n)` (`i ≺_π j`), where
`π 0, π 1, ..., π (n - 1)` lists items from first to last, so `i` precedes `j` iff
`π.symm i < π.symm j`. -/
def Precedes {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  π.symm i < π.symm j

theorem precedes_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    Precedes π i j ↔ π.symm i < π.symm j := by rfl

@[simp, grind =]
theorem precedes_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    Precedes π i j ↔ π.symm i < π.symm j := by rfl

theorem precedes_irrefl {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ¬ Precedes π i i :=
  lt_irrefl _

theorem ne_of_precedes {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : Precedes π i j) : i ≠ j := by
  rintro rfl
  exact precedes_irrefl π i h

theorem precedes_asymm {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : Precedes π i j) : ¬ Precedes π j i :=
  lt_asymm h

theorem precedes_trans {n : ℕ} {π : Equiv.Perm (Fin n)} {i j m : Fin n}
    (hij : Precedes π i j) (hjm : Precedes π j m) : Precedes π i m :=
  lt_trans hij hjm

theorem precedes_total_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hne : i ≠ j) : Precedes π i j ∨ Precedes π j i :=
  lt_or_gt_of_ne (π.symm.injective.ne hne)

theorem not_precedes_iff_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n}
    (hne : i ≠ j) : ¬ Precedes π i j ↔ Precedes π j i := by
  simp only [precedes_iff, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h (π.symm.injective.ne hne.symm), le_of_lt⟩

private lemma id_le_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (a : Fin n) : a ≤ f a := by
  obtain ⟨k, hk⟩ := a
  induction k with
  | zero => exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hlt : (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ := Fin.lt_def.mpr (Nat.lt_succ_self k)
    have h1 : k ≤ (f ⟨k, hk'⟩).1 := Fin.le_iff_val_le_val.mp (ih hk')
    have h2 : (f ⟨k, hk'⟩).1 < (f ⟨k + 1, hk⟩).1 := Fin.lt_def.mp (hf hlt)
    exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))

private lemma strictMono_eq_id_fin {n : ℕ} {e : Equiv.Perm (Fin n)} (he : StrictMono e) :
    e = Equiv.refl (Fin n) := by
  have hsymm : StrictMono e.symm := fun x y hxy ↦ by
    by_contra hnot
    have hle : e.symm y ≤ e.symm x := not_lt.mp hnot
    have hyx : y ≤ x := by simpa using he.monotone hle
    exact not_le_of_gt hxy hyx
  ext a
  have h1 : a ≤ e a := id_le_of_strictMono_fin he a
  have h2 : e a ≤ a := by simpa using id_le_of_strictMono_fin hsymm (e a)
  exact congrArg Fin.val (le_antisymm h2 h1)

/-- Two rankings on `Fin n` are equal if and only if they orient every pair identically. -/
theorem eq_of_forall_precedes_iff {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, Precedes π i j ↔ Precedes σ i j) : π = σ := by
  have hmono : StrictMono (π.symm * σ) := fun a b hab ↦ by
    have hp : Precedes σ (σ a) (σ b) := by simp [hab]
    have hq : Precedes π (σ a) (σ b) := (h (σ a) (σ b)).mpr hp
    simpa [Equiv.Perm.mul_apply, Precedes] using hq
  have hid : π.symm * σ = 1 := strictMono_eq_id_fin hmono
  apply Equiv.ext
  intro x
  have hx := Equiv.Perm.ext_iff.mp hid x
  simpa [Equiv.Perm.mul_apply] using congrArg π hx.symm

/-- The `LinearOrder` on `Fin n` induced by a ranking `π : Equiv.Perm (Fin n)`. -/
@[instance_reducible]
def rankingToLinearOrder {n : ℕ} (π : Equiv.Perm (Fin n)) : LinearOrder (Fin n) :=
  LinearOrder.lift' π.symm π.symm.injective

theorem rankingToLinearOrder_lt_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    @LT.lt (Fin n) (rankingToLinearOrder π).toLT i j ↔ Precedes π i j := by rfl

/-- Canonical bijection between permutations `Equiv.Perm (Fin n)` and `LinearOrder (Fin n)`. -/
def rankingEquivLinearOrder (n : ℕ) : Equiv.Perm (Fin n) ≃ LinearOrder (Fin n) where
  toFun := rankingToLinearOrder
  invFun l := @Tuple.sort n (Fin n) l id
  left_inv π := by
    change @Tuple.sort n (Fin n) (rankingToLinearOrder π) id = π
    apply eq_of_forall_precedes_iff
    intro i j
    set σ := @Tuple.sort n (Fin n) (rankingToLinearOrder π) id
    have hmono : ∀ ⦃a b : Fin n⦄, a ≤ b →
        @LE.le (Fin n) (rankingToLinearOrder π).toLE (σ a) (σ b) :=
      @Tuple.monotone_sort n (Fin n) (rankingToLinearOrder π) id
    have hstrict : ∀ ⦃a b : Fin n⦄, a < b → Precedes π (σ a) (σ b) := fun a b hab ↦ by
      have hle : π.symm (σ a) ≤ π.symm (σ b) := hmono (le_of_lt hab)
      exact lt_of_le_of_ne hle (π.symm.injective.ne (σ.injective.ne (ne_of_lt hab)))
    simp only [precedes_iff]
    constructor
    · intro hij
      have hp := hstrict hij
      rw [precedes_iff] at hp
      simpa using hp
    · intro hij
      rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
      · exact hlt
      · exfalso
        exact ne_of_lt hij (congrArg π.symm (σ.symm.injective heq))
      · exfalso
        have hp := hstrict hgt
        rw [precedes_iff] at hp
        have hji : π.symm j < π.symm i := by simpa using hp
        exact lt_asymm hij hji
  right_inv l := by
    change rankingToLinearOrder (@Tuple.sort n (Fin n) l id) = l
    set σ := @Tuple.sort n (Fin n) l id
    have hmono : ∀ ⦃a b : Fin n⦄, a ≤ b → @LE.le (Fin n) l.toLE (σ a) (σ b) :=
      @Tuple.monotone_sort n (Fin n) l id
    apply LinearOrder.ext_lt
    intro i j
    rw [rankingToLinearOrder_lt_iff, precedes_iff]
    constructor
    · intro hab
      have hle : @LE.le (Fin n) l.toLE (σ (σ.symm i)) (σ (σ.symm j)) := hmono (le_of_lt hab)
      have hle' : @LE.le (Fin n) l.toLE i j := by simpa using hle
      have hne : i ≠ j := fun h ↦ ne_of_lt hab (congrArg σ.symm h)
      exact @lt_of_le_of_ne (Fin n) l.toPartialOrder i j hle' hne
    · intro hij
      rcases @lt_trichotomy (Fin n) Fin.instLinearOrder (σ.symm i) (σ.symm j) with hlt | heq | hgt
      · exact hlt
      · exfalso
        have heq' : i = j := σ.symm.injective heq
        subst heq'
        exact @lt_irrefl (Fin n) l.toPartialOrder.toPreorder i hij
      · exfalso
        have hle : @LE.le (Fin n) l.toLE (σ (σ.symm j)) (σ (σ.symm i)) :=
          hmono (@le_of_lt (Fin n) Fin.instPartialOrder.toPreorder _ _ hgt)
        have hle' : @LE.le (Fin n) l.toLE j i := by simpa using hle
        exact @not_le_of_gt (Fin n) l.toPartialOrder.toPreorder i j hij hle'

/-! ### Unordered item pairs and counterexample truthfulness -/

/-- An unordered pair `{i, j}` of distinct items in `Fin n`. -/
abbrev ItemPair (n : ℕ) : Type := {p : Sym2 (Fin n) // ¬ p.IsDiag}

/-- Construct an `ItemPair n` from two distinct items `i ≠ j`. -/
def mkItemPair {n : ℕ} {i j : Fin n} (hne : i ≠ j) : ItemPair n :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩

theorem mkItemPair_def {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    mkItemPair hne = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by rfl

theorem mkItemPair_symm {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    mkItemPair hne.symm = mkItemPair hne :=
  Subtype.ext Sym2.eq_swap

private lemma precedes_iff_comm_eq {n : ℕ} (π σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (Precedes π i j ↔ Precedes σ i j) = (Precedes π j i ↔ Precedes σ j i) := by
  by_cases h : i = j
  · subst h; rfl
  · apply propext
    rw [← not_precedes_iff_of_ne h, ← not_precedes_iff_of_ne h]
    exact not_iff_not.symm

/-- Two rankings `π` and `σ` agree on the relative order of an unordered item pair `p`. -/
def AgreesOnPair {n : ℕ} (π σ : Equiv.Perm (Fin n)) (p : ItemPair n) : Prop :=
  Sym2.lift ⟨fun i j ↦ (Precedes π i j ↔ Precedes σ i j), precedes_iff_comm_eq π σ⟩ p.1

@[simp, grind =]
theorem agreesOnPair_mkItemPair {n : ℕ} {π σ : Equiv.Perm (Fin n)} {i j : Fin n} (hne : i ≠ j) :
    AgreesOnPair π σ (mkItemPair hne) ↔ (Precedes π i j ↔ Precedes σ i j) := by rfl

@[simp]
theorem agreesOnPair_refl {n : ℕ} (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    AgreesOnPair π π p := by
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.ind with
  | _ i j =>
    have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp hp
    change AgreesOnPair π π (mkItemPair hne)
    simp

theorem agreesOnPair_symm {n : ℕ} {π σ : Equiv.Perm (Fin n)} {p : ItemPair n} :
    AgreesOnPair π σ p ↔ AgreesOnPair σ π p := by
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.ind with
  | _ i j =>
    have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp hp
    change AgreesOnPair π σ (mkItemPair hne) ↔ AgreesOnPair σ π (mkItemPair hne)
    simp [Iff.comm]

/-- A returned counterexample pair `p = {i, j}` is truthful for proposal `π` and target `target`
if `π` and `target` disagree on the relative order of `p`. -/
def IsTruthfulPair {n : ℕ} (π target : Equiv.Perm (Fin n)) (p : ItemPair n) : Prop :=
  ¬ AgreesOnPair π target p

theorem isTruthfulPair_def {n : ℕ} (π target : Equiv.Perm (Fin n)) (p : ItemPair n) :
    IsTruthfulPair π target p ↔ ¬ AgreesOnPair π target p := by rfl

@[simp, grind =]
theorem isTruthfulPair_iff {n : ℕ} {π target : Equiv.Perm (Fin n)} {p : ItemPair n} :
    IsTruthfulPair π target p ↔ ¬ AgreesOnPair π target p := by rfl

/-- A returned counterexample pair `p = {i, j}` is untruthful for proposal `π` and target `target`
if `π` and `target` in fact agree on the relative order of `p`. -/
def IsUntruthfulPair {n : ℕ} (π target : Equiv.Perm (Fin n)) (p : ItemPair n) : Prop :=
  AgreesOnPair π target p

theorem isUntruthfulPair_def {n : ℕ} (π target : Equiv.Perm (Fin n)) (p : ItemPair n) :
    IsUntruthfulPair π target p ↔ AgreesOnPair π target p := by rfl

@[simp, grind =]
theorem isUntruthfulPair_iff {n : ℕ} {π target : Equiv.Perm (Fin n)} {p : ItemPair n} :
    IsUntruthfulPair π target p ↔ AgreesOnPair π target p := by rfl

theorem not_isTruthfulPair_iff {n : ℕ} {π target : Equiv.Perm (Fin n)} {p : ItemPair n} :
    ¬ IsTruthfulPair π target p ↔ IsUntruthfulPair π target p := by
  classical
  simp

theorem not_isUntruthfulPair_iff {n : ℕ} {π target : Equiv.Perm (Fin n)} {p : ItemPair n} :
    ¬ IsUntruthfulPair π target p ↔ IsTruthfulPair π target p := by
  simp

/-- Any counterexample returned when the learner proposes the target itself is untruthful. -/
theorem isUntruthfulPair_self {n : ℕ} (target : Equiv.Perm (Fin n)) (p : ItemPair n) :
    IsUntruthfulPair target target p :=
  agreesOnPair_refl target p

/-- Every pair of distinct rankings disagrees on at least one unordered item pair. -/
theorem exists_isTruthfulPair_of_ne {n : ℕ} {π target : Equiv.Perm (Fin n)}
    (hne : π ≠ target) : ∃ p : ItemPair n, IsTruthfulPair π target p := by
  classical
  by_contra hall
  push Not at hall
  apply hne
  apply eq_of_forall_precedes_iff
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have hp := not_not.mp (hall (mkItemPair hij))
    simpa using hp

/-! ### Interactive counterexample oracles and proper learners -/

/-- Oracle feedback on a single round: either confirmation that the proposed ranking is correct
(terminating the interaction), or an unordered counterexample pair. -/
inductive OracleReply (n : ℕ) : Type where
  /-- Confirmation that the proposed ranking equals the target ranking. -/
  | correct : OracleReply n
  /-- An unordered pair of distinct items returned as a counterexample. -/
  | counterexample (pair : ItemPair n) : OracleReply n
  deriving DecidableEq

/-- Adaptive counterexample oracle mapping `(pastQueries, currentQuery)` to an `OracleReply n`. -/
abbrev CounterexampleOracle (n : ℕ) : Type :=
  List (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) → OracleReply n

/-- Deterministic proper learner mapping the sequence of counterexamples received so far to the
next proposed linear order `Equiv.Perm (Fin n)` (without receiving the lie budget `k`). -/
abbrev DetLearner (n : ℕ) : Type :=
  List (ItemPair n) → Equiv.Perm (Fin n)

/-- Active round-by-round trace of `(query, reply)` pairs produced by `O` on a query sequence,
halting immediately upon the first `OracleReply.correct`. -/
def activeReplies {n : ℕ} (O : CounterexampleOracle n) :
    List (Equiv.Perm (Fin n)) → List (Equiv.Perm (Fin n)) →
      List (Equiv.Perm (Fin n) × OracleReply n)
  | _, [] => []
  | past, π :: rest =>
      match O past π with
      | .correct => [(π, .correct)]
      | .counterexample p => (π, .counterexample p) :: activeReplies O (past ++ [π]) rest

@[simp]
theorem activeReplies_nil {n : ℕ} (O : CounterexampleOracle n)
    (past : List (Equiv.Perm (Fin n))) :
    activeReplies O past [] = [] := by rfl

@[simp]
theorem activeReplies_cons_of_correct {n : ℕ} {O : CounterexampleOracle n}
    {past rest : List (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)}
    (h : O past π = .correct) :
    activeReplies O past (π :: rest) = [(π, .correct)] := by
  simp [activeReplies, h]

@[simp]
theorem activeReplies_cons_of_counterexample {n : ℕ} {O : CounterexampleOracle n}
    {past rest : List (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)} {p : ItemPair n}
    (h : O past π = .counterexample p) :
    activeReplies O past (π :: rest) =
      (π, .counterexample p) :: activeReplies O (past ++ [π]) rest := by
  simp [activeReplies, h]

/-- Number of untruthful counterexamples in a `(query, reply)` trace with respect to `target`. -/
noncomputable def untruthfulCount {n : ℕ} (target : Equiv.Perm (Fin n)) :
    List (Equiv.Perm (Fin n) × OracleReply n) → ℕ
  | [] => 0
  | (_, .correct) :: rest => untruthfulCount target rest
  | (π, .counterexample p) :: rest =>
      (by classical exact if IsUntruthfulPair π target p then 1 else 0) +
        untruthfulCount target rest

@[simp]
theorem untruthfulCount_nil {n : ℕ} (target : Equiv.Perm (Fin n)) :
    untruthfulCount target [] = 0 := by rfl

@[simp]
theorem untruthfulCount_cons_correct {n : ℕ} (target : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin n)) (rest : List (Equiv.Perm (Fin n) × OracleReply n)) :
    untruthfulCount target ((π, .correct) :: rest) = untruthfulCount target rest := by rfl

theorem untruthfulCount_cons_of_isUntruthfulPair {n : ℕ} {target π : Equiv.Perm (Fin n)}
    {p : ItemPair n} (h : IsUntruthfulPair π target p)
    (rest : List (Equiv.Perm (Fin n) × OracleReply n)) :
    untruthfulCount target ((π, .counterexample p) :: rest) =
      1 + untruthfulCount target rest := by
  classical
  have h' : AgreesOnPair π target p := isUntruthfulPair_iff.mp h
  simp [untruthfulCount, h']

theorem untruthfulCount_cons_of_isTruthfulPair {n : ℕ} {target π : Equiv.Perm (Fin n)}
    {p : ItemPair n} (h : IsTruthfulPair π target p)
    (rest : List (Equiv.Perm (Fin n) × OracleReply n)) :
    untruthfulCount target ((π, .counterexample p) :: rest) =
      untruthfulCount target rest := by
  classical
  have h' : ¬ AgreesOnPair π target p := isTruthfulPair_iff.mp h
  simp [untruthfulCount, h']

theorem untruthfulCount_append {n : ℕ} (target : Equiv.Perm (Fin n))
    (l₁ l₂ : List (Equiv.Perm (Fin n) × OracleReply n)) :
    untruthfulCount target (l₁ ++ l₂) =
      untruthfulCount target l₁ + untruthfulCount target l₂ := by
  induction l₁ with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨π, _ | p⟩
    · simp [ih]
    · simp only [List.cons_append, untruthfulCount, ih, add_assoc]

/-- An interactive oracle `O` is admissible for target ranking `target` under lie budget `k` if:
1. every confirmation `OracleReply.correct` is truthful (`π = target`); and
2. along every query sequence, at most `k` counterexamples returned prior to termination are
   untruthful with respect to `target`. -/
def IsAdmissibleOracle {n : ℕ} (k : ℕ) (target : Equiv.Perm (Fin n))
    (O : CounterexampleOracle n) : Prop :=
  (∀ past π, O past π = .correct → π = target) ∧
    ∀ qs : List (Equiv.Perm (Fin n)), untruthfulCount target (activeReplies O [] qs) ≤ k

theorem isAdmissibleOracle_def {n : ℕ} (k : ℕ) (target : Equiv.Perm (Fin n))
    (O : CounterexampleOracle n) :
    IsAdmissibleOracle k target O ↔
      (∀ past π, O past π = .correct → π = target) ∧
        ∀ qs : List (Equiv.Perm (Fin n)),
          untruthfulCount target (activeReplies O [] qs) ≤ k := by rfl

theorem IsAdmissibleOracle.eq_target_of_correct {n k : ℕ} {target : Equiv.Perm (Fin n)}
    {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O)
    {past : List (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)}
    (hc : O past π = .correct) : π = target :=
  hO.1 past π hc

theorem IsAdmissibleOracle.mono {n k₁ k₂ : ℕ} {target : Equiv.Perm (Fin n)}
    {O : CounterexampleOracle n} (hk : k₁ ≤ k₂) (hO : IsAdmissibleOracle k₁ target O) :
    IsAdmissibleOracle k₂ target O :=
  ⟨hO.1, fun qs ↦ (hO.2 qs).trans hk⟩

/-- Any oracle whose counterexamples are always truthful and whose confirmations occur only on
`target` is admissible for `0` lies (and hence for every lie budget `k`). -/
theorem isAdmissibleOracle_zero_of_truthful {n : ℕ} {target : Equiv.Perm (Fin n)}
    {O : CounterexampleOracle n}
    (hcorr : ∀ past π, O past π = .correct → π = target)
    (htruth : ∀ past π p, O past π = .counterexample p → IsTruthfulPair π target p) :
    IsAdmissibleOracle 0 target O := by
  refine ⟨hcorr, fun qs ↦ Nat.le_zero.mpr ?_⟩
  suffices ∀ past, untruthfulCount target (activeReplies O past qs) = 0 from this []
  induction qs with
  | nil => intro _; rfl
  | cons π rest ih =>
    intro past
    cases h : O past π with
    | correct => simp [h]
    | counterexample p =>
      rw [activeReplies_cons_of_counterexample h,
        untruthfulCount_cons_of_isTruthfulPair (htruth past π p h)]
      exact ih (past ++ [π])

/-- Canonical memoryless truthful oracle for `target`: declares `correct` on `target` and returns
a truthful disagreement pair on any `π ≠ target`. -/
noncomputable def canonicalTruthfulOracle {n : ℕ} (target : Equiv.Perm (Fin n)) :
    CounterexampleOracle n := fun _ π ↦ by
  classical
  exact if h : π = target then .correct
    else .counterexample (exists_isTruthfulPair_of_ne h).choose

theorem isAdmissibleOracle_canonicalTruthfulOracle {n : ℕ} (k : ℕ)
    (target : Equiv.Perm (Fin n)) :
    IsAdmissibleOracle k target (canonicalTruthfulOracle target) := by
  apply (isAdmissibleOracle_zero_of_truthful ?_ ?_).mono (Nat.zero_le k)
  · intro _ π hc
    classical
    by_contra hne
    simp only [canonicalTruthfulOracle] at hc
    split_ifs at hc
  · intro _ π p hp
    classical
    simp only [canonicalTruthfulOracle] at hp
    split_ifs at hp with h
    injection hp with hp'
    subst hp'
    exact (exists_isTruthfulPair_of_ne h).choose_spec

/-! ### Bounded-fuel deterministic execution -/

/-- Bounded-fuel execution of deterministic learner `L` against oracle `O` starting from
accumulated history `(pastQ, pastC)`: returns `some q` if `O` confirms correctness on the `q`-th
subsequent query (`1 ≤ q ≤ fuel`), and `none` otherwise. -/
def queryCountUpTo {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n) :
    ℕ → List (Equiv.Perm (Fin n)) → List (ItemPair n) → Option ℕ
  | 0, _, _ => none
  | fuel + 1, pastQ, pastC =>
      let π := L pastC
      match O pastQ π with
      | .correct => some 1
      | .counterexample p =>
          (queryCountUpTo L O fuel (pastQ ++ [π]) (pastC ++ [p])).map (· + 1)

@[simp]
theorem queryCountUpTo_zero {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n)
    (pastQ : List (Equiv.Perm (Fin n))) (pastC : List (ItemPair n)) :
    queryCountUpTo L O 0 pastQ pastC = none := by rfl

@[simp]
theorem queryCountUpTo_succ {n : ℕ} (L : DetLearner n) (O : CounterexampleOracle n)
    (fuel : ℕ) (pastQ : List (Equiv.Perm (Fin n))) (pastC : List (ItemPair n)) :
    queryCountUpTo L O (fuel + 1) pastQ pastC =
      match O pastQ (L pastC) with
      | .correct => some 1
      | .counterexample p =>
          (queryCountUpTo L O fuel (pastQ ++ [L pastC]) (pastC ++ [p])).map (· + 1) := by rfl

theorem queryCountUpTo_pos_and_le {n : ℕ} {L : DetLearner n} {O : CounterexampleOracle n}
    {fuel q : ℕ} {pastQ : List (Equiv.Perm (Fin n))} {pastC : List (ItemPair n)}
    (h : queryCountUpTo L O fuel pastQ pastC = some q) : 1 ≤ q ∧ q ≤ fuel := by
  induction fuel generalizing q pastQ pastC with
  | zero => simp at h
  | succ fuel ih =>
    simp only [queryCountUpTo_succ] at h
    cases hO : O pastQ (L pastC) with
    | correct =>
      rw [hO] at h
      injection h with hq
      omega
    | counterexample p =>
      rw [hO, Option.map_eq_some_iff] at h
      obtain ⟨q', hq', rfl⟩ := h
      have ⟨h1, h2⟩ := ih hq'
      omega

theorem queryCountUpTo_stable {n : ℕ} {L : DetLearner n} {O : CounterexampleOracle n}
    {fuel fuel' q : ℕ} {pastQ : List (Equiv.Perm (Fin n))} {pastC : List (ItemPair n)}
    (h : queryCountUpTo L O fuel pastQ pastC = some q) (hle : q ≤ fuel') :
    queryCountUpTo L O fuel' pastQ pastC = some q := by
  induction fuel generalizing fuel' q pastQ pastC with
  | zero => simp at h
  | succ fuel ih =>
    obtain ⟨hq1, _⟩ := queryCountUpTo_pos_and_le h
    obtain ⟨m, rfl⟩ : ∃ m, fuel' = m + 1 := ⟨fuel' - 1, by omega⟩
    simp only [queryCountUpTo_succ] at h ⊢
    cases hO : O pastQ (L pastC) with
    | correct =>
      rw [hO] at h
      exact h
    | counterexample p =>
      rw [hO, Option.map_eq_some_iff] at h
      simp only [Option.map_eq_some_iff]
      obtain ⟨q', hq', rfl⟩ := h
      exact ⟨q', ih hq' (by omega), rfl⟩

end Papers.arxiv_2608_21579
