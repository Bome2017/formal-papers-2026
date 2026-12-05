module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Stable Marriage with Ties (`SMT`) and `Min-Cost-SMT` in `NP`

Core definitions, encodings, cost characterizations, and `NP` membership for the decision problem
`Min-Cost-SMT`, used in Section 5 of *Beyond Stability: Improved Efficiency Guarantees for
$\alpha$-Stable Matchings* (`arXiv:2607.17949`, `main.tex:555-570`).

## Main definitions

* `SMTData`: finite SMT instance represented by left and right tier matrices.
* `encSMTData`, `MinCostSMTInstance`, `encMinCostSMTInstance`: binary-matrix encodings.
* `SMTData.IsWellFormed`, `SMTData.leftCost`, `SMTData.rightCost`, `SMTData.IsStablePerm`,
  `SMTData.matchingWeight`: rank costs, weak stability, and egalitarian matching weight.
* `MinCostSMT`: the decision problem `Min-Cost-SMT` (`main.tex:566-570`).

## Main results

* `SMTData.leftCost_lt_iff`, `SMTData.rightCost_lt_iff`: order equivalence of costs and tiers.
* `SMTData.leftCost_bounds`, `SMTData.rightCost_bounds`: costs lie in $[1, n]$ (`main.tex:591`).
* `MinCostSMT_mem_NP`: `MinCostSMT ∈ NP encMinCostSMTInstance`.
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-- A finite instance of Stable Marriage with Ties and Complete preference lists (`SMT`,
`main.tex:557-561`), given by left and right tier matrices (`smaller tier = strictly preferred`,
`equal tier = tied`). -/
@[ext]
structure SMTData where
  /-- Left agents' preference tier matrix: `leftTier[i][j]` is the tier of right agent `j` for
  left agent `i`. -/
  leftTier : List (List ℕ)
  /-- Right agents' preference tier matrix: `rightTier[j][i]` is the tier of left agent `i` for
  right agent `j`. -/
  rightTier : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary-matrix encoding of `SMTData` as a framed pair of lists of lists of binary naturals. -/
def encSMTData : SMTData ↪ List Bool where
  toFun I := encPair (encList (encList encNat)) (encList (encList encNat)) (I.leftTier, I.rightTier)
  inj' a b h := by
    have hp := (encPair (encList (encList encNat)) (encList (encList encNat))).injective h
    exact SMTData.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- An instance `(smt, K)` of the decision problem `Min-Cost-SMT` (`main.tex:566-570`). -/
@[ext]
structure MinCostSMTInstance where
  /-- The underlying SMT instance. -/
  smt : SMTData
  /-- The positive rational weight threshold `K`. -/
  K : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MinCostSMTInstance` as a framed pair `(encSMTData x.smt, encRat x.K)`. -/
def encMinCostSMTInstance : MinCostSMTInstance ↪ List Bool where
  toFun x := encPair encSMTData encRat (x.smt, x.K)
  inj' a b h := by
    have hp := (encPair encSMTData encRat).injective h
    exact MinCostSMTInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

private theorem computableInPolyTime_smtData_pair :
    ComputableInPolyTime (fun I : SMTData => (I.leftTier, I.rightTier)) encSMTData
      (encPair (encList (encList encNat)) (encList (encList encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_smtData_leftTier :
    ComputableInPolyTime SMTData.leftTier encSMTData (encList (encList encNat)) :=
  computableInPolyTime_smtData_pair.fst'

@[fun_prop]
theorem computableInPolyTime_smtData_rightTier :
    ComputableInPolyTime SMTData.rightTier encSMTData (encList (encList encNat)) :=
  computableInPolyTime_smtData_pair.snd'

@[fun_prop]
theorem computableInPolyTime_smtData_mk {α : Type} {enc : α ↪ List Bool}
    {f g : α → List (List ℕ)}
    (hf : ComputableInPolyTime f enc (encList (encList encNat)))
    (hg : ComputableInPolyTime g enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => SMTData.mk (f a) (g a)) enc encSMTData :=
  (hf.prod hg).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_minCostSMT_pair :
    ComputableInPolyTime (fun x : MinCostSMTInstance => (x.smt, x.K))
      encMinCostSMTInstance (encPair encSMTData encRat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_minCostSMT_smt :
    ComputableInPolyTime MinCostSMTInstance.smt encMinCostSMTInstance encSMTData :=
  computableInPolyTime_minCostSMT_pair.fst'

@[fun_prop]
theorem computableInPolyTime_minCostSMT_K :
    ComputableInPolyTime MinCostSMTInstance.K encMinCostSMTInstance encRat :=
  computableInPolyTime_minCostSMT_pair.snd'

@[fun_prop]
theorem computableInPolyTime_minCostSMT_mk {α : Type} {enc : α ↪ List Bool}
    {f : α → SMTData} {g : α → ℚ}
    (hf : ComputableInPolyTime f enc encSMTData)
    (hg : ComputableInPolyTime g enc encRat) :
    ComputableInPolyTime (fun a => MinCostSMTInstance.mk (f a) (g a)) enc encMinCostSMTInstance :=
  (hf.prod hg).of_enc_eq fun _ => rfl

namespace SMTData

/-- Well-formedness of an `SMTData` instance: $n \ge 1$ agents per side and square $n \times n$
left and right tier matrices. -/
def IsWellFormed (I : SMTData) : Prop :=
  0 < I.leftTier.length ∧
  I.rightTier.length = I.leftTier.length ∧
  (∀ row ∈ I.leftTier, row.length = I.leftTier.length) ∧
  (∀ row ∈ I.rightTier, row.length = I.leftTier.length)

/-- Characterization of `SMTData.IsWellFormed`. -/
theorem isWellFormed_iff {I : SMTData} :
    I.IsWellFormed ↔
      0 < I.leftTier.length ∧
      I.rightTier.length = I.leftTier.length ∧
      (∀ row ∈ I.leftTier, row.length = I.leftTier.length) ∧
      (∀ row ∈ I.rightTier, row.length = I.leftTier.length) := by
  rfl

/-- Computable well-formedness check for `SMTData`. -/
def wellFormedBool (I : SMTData) : Bool :=
  decide (0 < I.leftTier.length) &&
  (I.rightTier.length == I.leftTier.length) &&
  I.leftTier.all (fun row => row.length == I.leftTier.length) &&
  I.rightTier.all (fun row => row.length == I.leftTier.length)

theorem wellFormedBool_eq_true_iff (I : SMTData) :
    I.wellFormedBool = true ↔ I.IsWellFormed := by
  rw [isWellFormed_iff]
  simp only [wellFormedBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  tauto

/-- Left tier value assigned by left agent `i` to right agent `j`. -/
def leftTierAt (I : SMTData) (i j : ℕ) : ℕ :=
  (I.leftTier.getD i []).getD j 0

/-- Right tier value assigned by right agent `j` to left agent `i`. -/
def rightTierAt (I : SMTData) (j i : ℕ) : ℕ :=
  (I.rightTier.getD j []).getD i 0

/-- Cost $c_{ij}$ of left agent `i` for right agent `j`: number of right agents strictly preferred
to `j` by `i`, plus one (`main.tex:560`). -/
def leftCost (I : SMTData) (i j : ℕ) : ℕ :=
  (I.leftTier.getD i []).countP (fun t => decide (t < I.leftTierAt i j)) + 1

/-- Cost $c_{ji}$ of right agent `j` for left agent `i`: number of left agents strictly preferred
to `i` by `j`, plus one (`main.tex:560`). -/
def rightCost (I : SMTData) (j i : ℕ) : ℕ :=
  (I.rightTier.getD j []).countP (fun t => decide (t < I.rightTierAt j i)) + 1

/-- Unfolding `leftTierAt` as nested `List.getD` lookup. -/
theorem leftTierAt_eq (I : SMTData) (i j : ℕ) :
    I.leftTierAt i j = (I.leftTier.getD i []).getD j 0 := by rfl

/-- Unfolding `rightTierAt` as nested `List.getD` lookup. -/
theorem rightTierAt_eq (I : SMTData) (j i : ℕ) :
    I.rightTierAt j i = (I.rightTier.getD j []).getD i 0 := by rfl

/-- Unfolding `leftCost` as a `List.countP` rank plus one. -/
theorem leftCost_eq (I : SMTData) (i j : ℕ) :
    I.leftCost i j =
      (I.leftTier.getD i []).countP (fun t => decide (t < I.leftTierAt i j)) + 1 := by rfl

/-- Unfolding `rightCost` as a `List.countP` rank plus one. -/
theorem rightCost_eq (I : SMTData) (j i : ℕ) :
    I.rightCost j i =
      (I.rightTier.getD j []).countP (fun t => decide (t < I.rightTierAt j i)) + 1 := by rfl

private theorem countP_lt_countP {α : Type*} (l : List α) (p q : α → Bool)
    (hle : ∀ x ∈ l, p x = true → q x = true)
    (hex : ∃ x ∈ l, p x = false ∧ q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons a as ih =>
    have hle' : ∀ x ∈ as, p x = true → q x = true := fun x hx => hle x (List.mem_cons_of_mem a hx)
    have hle_as : as.countP p ≤ as.countP q := by
      clear ih hex hle
      induction as with
      | nil => simp
      | cons b bs ihb =>
        have hb := hle' b (List.mem_cons_self ..)
        have hbs := ihb fun x hx => hle' x (List.mem_cons_of_mem b hx)
        simp only [List.countP_cons]
        cases hpb : p b <;> cases hqb : q b
        · simp [hbs]
        · simp; omega
        · exact absurd (hb hpb) (by simp [hqb])
        · simp [hbs]
    obtain ⟨x, hx, hpx, hqx⟩ := hex
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hpx, hqx]; simp; omega
    · have hih := ih hle' ⟨x, hmem, hpx, hqx⟩
      cases hpa : p a <;> cases hqa : q a
      · simp [hih]
      · simp; omega
      · exact absurd (hle a (List.mem_cons_self ..) hpa) (by simp [hqa])
      · simp; omega

private theorem countP_lt_length_of_exists_false {α : Type*} (l : List α) (p : α → Bool)
    (hex : ∃ x ∈ l, p x = false) : l.countP p < l.length := by
  have hq : l.countP (fun _ => true) = l.length := by simp
  rw [← hq]
  exact countP_lt_countP l p (fun _ => true) (fun _ _ _ => rfl)
    (let ⟨x, hx, hpx⟩ := hex; ⟨x, hx, hpx, rfl⟩)

private theorem countP_lt_lt_of_lt {l : List ℕ} {a b : ℕ} (ha : a < l.length)
    (hlt : l.getD a 0 < l.getD b 0) :
    l.countP (fun t => decide (t < l.getD a 0)) < l.countP (fun t => decide (t < l.getD b 0)) := by
  refine countP_lt_countP l _ _ (fun t _ ht => ?_) ?_
  · simp only [decide_eq_true_eq] at ht ⊢; omega
  · refine ⟨l[a], List.getElem_mem ha, ?_, ?_⟩
    · rw [List.getD_eq_getElem l 0 ha]; simp
    · rw [← List.getD_eq_getElem l 0 ha, decide_eq_true_eq]; exact hlt

private theorem countP_lt_lt_iff {l : List ℕ} {a b : ℕ} (ha : a < l.length) (hb : b < l.length) :
    l.countP (fun t => decide (t < l.getD a 0)) < l.countP (fun t => decide (t < l.getD b 0)) ↔
      l.getD a 0 < l.getD b 0 := by
  constructor
  · intro hlt
    rcases lt_trichotomy (l.getD a 0) (l.getD b 0) with h | h | h
    · exact h
    · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (countP_lt_lt_of_lt hb h)) (lt_irrefl _)
  · exact countP_lt_lt_of_lt ha

/-- Strict preference by cost is equivalent to strict inequality of left tiers. -/
theorem leftCost_lt_iff {I : SMTData} (hI : I.IsWellFormed) {i j₁ j₂ : ℕ}
    (hi : i < I.leftTier.length) (hj₁ : j₁ < I.leftTier.length) (hj₂ : j₂ < I.leftTier.length) :
    I.leftCost i j₁ < I.leftCost i j₂ ↔ I.leftTierAt i j₁ < I.leftTierAt i j₂ := by
  have hrow : (I.leftTier.getD i []).length = I.leftTier.length := by
    rw [List.getD_eq_getElem _ _ hi]
    exact (isWellFormed_iff.mp hI).2.2.1 _ (List.getElem_mem hi)
  unfold leftCost leftTierAt
  rw [Nat.add_lt_add_iff_right]
  exact countP_lt_lt_iff (hrow.symm ▸ hj₁) (hrow.symm ▸ hj₂)

/-- Strict preference by cost is equivalent to strict inequality of right tiers. -/
theorem rightCost_lt_iff {I : SMTData} (hI : I.IsWellFormed) {j i₁ i₂ : ℕ}
    (hj : j < I.leftTier.length) (hi₁ : i₁ < I.leftTier.length) (hi₂ : i₂ < I.leftTier.length) :
    I.rightCost j i₁ < I.rightCost j i₂ ↔ I.rightTierAt j i₁ < I.rightTierAt j i₂ := by
  have hj' : j < I.rightTier.length := (isWellFormed_iff.mp hI).2.1.symm ▸ hj
  have hrow : (I.rightTier.getD j []).length = I.leftTier.length := by
    rw [List.getD_eq_getElem _ _ hj']
    exact (isWellFormed_iff.mp hI).2.2.2 _ (List.getElem_mem hj')
  unfold rightCost rightTierAt
  rw [Nat.add_lt_add_iff_right]
  exact countP_lt_lt_iff (hrow.symm ▸ hi₁) (hrow.symm ▸ hi₂)

/-- For a well-formed SMT instance of size `n`, every left cost lies in `[1, n]`
(`main.tex:591`). -/
theorem leftCost_bounds {I : SMTData} (hI : I.IsWellFormed) {i j : ℕ}
    (hi : i < I.leftTier.length) (hj : j < I.leftTier.length) :
    1 ≤ I.leftCost i j ∧ I.leftCost i j ≤ I.leftTier.length := by
  have hrow : (I.leftTier.getD i []).length = I.leftTier.length := by
    rw [List.getD_eq_getElem _ _ hi]
    exact (isWellFormed_iff.mp hI).2.2.1 _ (List.getElem_mem hi)
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  unfold leftCost leftTierAt
  have hj' : j < (I.leftTier.getD i []).length := hrow.symm ▸ hj
  have hlt := countP_lt_length_of_exists_false (I.leftTier.getD i [])
    (fun t => decide (t < (I.leftTier.getD i []).getD j 0))
    ⟨(I.leftTier.getD i [])[j], List.getElem_mem hj', by rw [List.getD_eq_getElem _ 0 hj']; simp⟩
  omega

/-- For a well-formed SMT instance of size `n`, every right cost lies in `[1, n]`
(`main.tex:591`). -/
theorem rightCost_bounds {I : SMTData} (hI : I.IsWellFormed) {j i : ℕ}
    (hj : j < I.leftTier.length) (hi : i < I.leftTier.length) :
    1 ≤ I.rightCost j i ∧ I.rightCost j i ≤ I.leftTier.length := by
  have hj' : j < I.rightTier.length := (isWellFormed_iff.mp hI).2.1.symm ▸ hj
  have hrow : (I.rightTier.getD j []).length = I.leftTier.length := by
    rw [List.getD_eq_getElem _ _ hj']
    exact (isWellFormed_iff.mp hI).2.2.2 _ (List.getElem_mem hj')
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  unfold rightCost rightTierAt
  have hi' : i < (I.rightTier.getD j []).length := hrow.symm ▸ hi
  have hlt := countP_lt_length_of_exists_false (I.rightTier.getD j [])
    (fun t => decide (t < (I.rightTier.getD j []).getD i 0))
    ⟨(I.rightTier.getD j [])[i], List.getElem_mem hi', by rw [List.getD_eq_getElem _ 0 hi']; simp⟩
  omega

/-- A perfect matching `σ : Equiv.Perm (Fin n)` is weakly stable for `I` when no pair `(i, j)`
strictly prefers each other to their assigned partners (`main.tex:558-561`). -/
def IsStablePerm (I : SMTData) (σ : Equiv.Perm (Fin I.leftTier.length)) : Prop :=
  ∀ i j : Fin I.leftTier.length,
    ¬ (I.leftCost i.val j.val < I.leftCost i.val (σ i).val ∧
       I.rightCost j.val i.val < I.rightCost j.val (σ.symm j).val)

/-- Characterization of `IsStablePerm`. -/
theorem isStablePerm_iff {I : SMTData} {σ : Equiv.Perm (Fin I.leftTier.length)} :
    I.IsStablePerm σ ↔
      ∀ i j : Fin I.leftTier.length,
        ¬ (I.leftCost i.val j.val < I.leftCost i.val (σ i).val ∧
           I.rightCost j.val i.val < I.rightCost j.val (σ.symm j).val) := by
  rfl

/-- Stability of a permutation is equivalent to no pair strictly improving in tier. -/
theorem isStablePerm_iff_tier {I : SMTData} (hI : I.IsWellFormed)
    (σ : Equiv.Perm (Fin I.leftTier.length)) :
    I.IsStablePerm σ ↔
      ∀ i j : Fin I.leftTier.length,
        ¬ (I.leftTierAt i.val j.val < I.leftTierAt i.val (σ i).val ∧
           I.rightTierAt j.val i.val < I.rightTierAt j.val (σ.symm j).val) := by
  rw [isStablePerm_iff]
  refine forall₂_congr fun i j => ?_
  rw [I.leftCost_lt_iff hI i.isLt j.isLt (σ i).isLt,
      I.rightCost_lt_iff hI j.isLt i.isLt (σ.symm j).isLt]

/-- The egalitarian weight $w(M) = \sum_{(i, j) \in M} (c_{ij} + c_{ji})$ of a perfect matching
`σ` (`main.tex:560`). -/
def matchingWeight (I : SMTData) (σ : Equiv.Perm (Fin I.leftTier.length)) : ℕ :=
  ∑ i : Fin I.leftTier.length, (I.leftCost i.val (σ i).val + I.rightCost (σ i).val i.val)

/-- Unfolding `matchingWeight` as a `Finset` sum. -/
theorem matchingWeight_eq_sum (I : SMTData) (σ : Equiv.Perm (Fin I.leftTier.length)) :
    I.matchingWeight σ =
      ∑ i : Fin I.leftTier.length, (I.leftCost i.val (σ i).val + I.rightCost (σ i).val i.val) := by
  rfl

end SMTData

/-- The decision problem **Min-Cost-SMT** (`main.tex:566-570`): given a well-formed SMT instance
`I` and threshold `K > 0`, does there exist a stable (necessarily perfect) matching `σ` with
weight `w(σ) ≤ K`? -/
def MinCostSMT : Set MinCostSMTInstance :=
  {x | x.smt.IsWellFormed ∧ 0 < x.K ∧
    ∃ σ : Equiv.Perm (Fin x.smt.leftTier.length),
      x.smt.IsStablePerm σ ∧ (x.smt.matchingWeight σ : ℚ) ≤ x.K}

theorem mem_MinCostSMT_iff {x : MinCostSMTInstance} :
    x ∈ MinCostSMT ↔
      x.smt.IsWellFormed ∧ 0 < x.K ∧
      ∃ σ : Equiv.Perm (Fin x.smt.leftTier.length),
        x.smt.IsStablePerm σ ∧ (x.smt.matchingWeight σ : ℚ) ≤ x.K := by
  rfl

/-! ### Reusable Permutation-Witness and `SMTData` Polynomial-Time Helpers -/

/-- Checks whether `perm : List ℕ` represents a bijection on `Fin n`. -/
def isPermListBool (n : ℕ) (perm : List ℕ) : Bool :=
  (perm.length == n) &&
  perm.all (fun y => decide (y < n)) &&
  (List.range n).all (fun j => perm.any (fun y => y == j))

theorem isPermListBool_eq_true_iff (n : ℕ) (perm : List ℕ) :
    isPermListBool n perm = true ↔
      perm.length = n ∧ (∀ y ∈ perm, y < n) ∧ (∀ j < n, j ∈ perm) := by
  simp only [isPermListBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.any_eq_true, exists_eq_right]
  tauto

private theorem nodup_of_length_le_toFinset_card {α : Type*} [DecidableEq α] (l : List α)
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons]
    by_cases ha : a ∈ as
    · exfalso
      have heq : (a :: as).toFinset = as.toFinset := by
        ext x; simp [List.mem_toFinset, ha]
      have hcard := List.toFinset_card_le as
      rw [heq, List.length_cons] at h
      omega
    · refine ⟨ha, ih ?_⟩
      have hnot : a ∉ as.toFinset := by simpa [List.mem_toFinset] using ha
      have hcard : (a :: as).toFinset.card = as.toFinset.card + 1 := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot]
      rw [List.length_cons, hcard] at h
      omega

/-- Reconstruct an `Equiv.Perm (Fin n)` from a verified permutation list. -/
noncomputable def permOfList {n : ℕ} (perm : List ℕ)
    (hlen : perm.length = n) (hlt : ∀ y ∈ perm, y < n) (hsurj : ∀ j < n, j ∈ perm) :
    Equiv.Perm (Fin n) := by
  have hnodup : perm.Nodup := by
    have hsub : (List.range n).toFinset ⊆ perm.toFinset := fun j hj =>
      List.mem_toFinset.mpr (hsurj j (List.mem_range.mp (List.mem_toFinset.mp hj)))
    have hcard_le : n ≤ perm.toFinset.card := by
      have h1 := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at h1
    exact nodup_of_length_le_toFinset_card perm (hlen.symm ▸ hcard_le)
  let f : Fin n → Fin n := fun i => ⟨perm.getD i.val 0, by
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ i.isLt)]
    exact hlt _ (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : perm.getD a.val 0 = perm.getD b.val 0 := congrArg Fin.val hab
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ a.isLt),
        List.getD_eq_getElem _ _ (hlen.symm ▸ b.isLt)] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

theorem permOfList_apply {n : ℕ} (perm : List ℕ)
    (hlen : perm.length = n) (hlt : ∀ y ∈ perm, y < n) (hsurj : ∀ j < n, j ∈ perm)
    (i : Fin n) : (permOfList perm hlen hlt hsurj i).val = perm.getD i.val 0 := by rfl

theorem permOfList_symm_val {n : ℕ} (perm : List ℕ)
    (hlen : perm.length = n) (hlt : ∀ y ∈ perm, y < n) (hsurj : ∀ j < n, j ∈ perm)
    (j : Fin n) : (permOfList perm hlen hlt hsurj |>.symm j).val = perm.idxOf j.val := by
  let σ := permOfList perm hlen hlt hsurj
  have hmem : j.val ∈ perm := hsurj j.val j.isLt
  have hidx_lt : perm.idxOf j.val < n := hlen ▸ List.idxOf_lt_length_iff.mpr hmem
  have happly : σ ⟨perm.idxOf j.val, hidx_lt⟩ = j := by
    apply Fin.ext
    rw [permOfList_apply, List.getD_eq_getElem _ _ (hlen.symm ▸ hidx_lt)]
    exact List.getElem_idxOf (hlen.symm ▸ hidx_lt)
  have hsymm := (Equiv.symm_apply_eq σ).mpr happly.symm
  exact congrArg Fin.val hsymm

/-- Polynomial-time check for `isPermListBool`. -/
theorem computableInPolyTime_isPermListBool :
    ComputableInPolyTime (fun p : ℕ × List ℕ => isPermListBool p.1 p.2)
      (encPair encUnary (encList encUnary)) encBool := by
  unfold isPermListBool
  fun_prop

/-- Polynomial-time evaluation of `SMTData.leftTierAt`. -/
theorem computableInPolyTime_leftTierAt {α : Type} {enc : α ↪ List Bool}
    {f : α → SMTData} {gi gj : α → ℕ}
    (hf : ComputableInPolyTime f enc encSMTData)
    (hi : ComputableInPolyTime gi enc encUnary)
    (hj : ComputableInPolyTime gj enc encUnary) :
    ComputableInPolyTime (fun a => (f a).leftTierAt (gi a) (gj a)) enc encNat := by
  unfold SMTData.leftTierAt
  have hrow : ComputableInPolyTime (fun a => (f a).leftTier.getD (gi a) []) enc (encList encNat) :=
    listGetDWithInput (computableInPolyTime_smtData_leftTier.comp hf) hi []
  exact listGetDWithInput hrow hj 0

/-- Polynomial-time evaluation of `SMTData.rightTierAt`. -/
theorem computableInPolyTime_rightTierAt {α : Type} {enc : α ↪ List Bool}
    {f : α → SMTData} {gj gi : α → ℕ}
    (hf : ComputableInPolyTime f enc encSMTData)
    (hj : ComputableInPolyTime gj enc encUnary)
    (hi : ComputableInPolyTime gi enc encUnary) :
    ComputableInPolyTime (fun a => (f a).rightTierAt (gj a) (gi a)) enc encNat := by
  unfold SMTData.rightTierAt
  have hrow : ComputableInPolyTime (fun a => (f a).rightTier.getD (gj a) []) enc (encList encNat) :=
    listGetDWithInput (computableInPolyTime_smtData_rightTier.comp hf) hj []
  exact listGetDWithInput hrow hi 0

/-- Polynomial-time evaluation of `SMTData.leftCost` (output in unary). -/
theorem computableInPolyTime_leftCost {α : Type} {enc : α ↪ List Bool}
    {f : α → SMTData} {gi gj : α → ℕ}
    (hf : ComputableInPolyTime f enc encSMTData)
    (hi : ComputableInPolyTime gi enc encUnary)
    (hj : ComputableInPolyTime gj enc encUnary) :
    ComputableInPolyTime (fun a => (f a).leftCost (gi a) (gj a)) enc encUnary := by
  unfold SMTData.leftCost
  have hrow : ComputableInPolyTime (fun a => (f a).leftTier.getD (gi a) []) enc (encList encNat) :=
    listGetDWithInput (computableInPolyTime_smtData_leftTier.comp hf) hi []
  have hpred : ComputableInPolyTime
      (fun p : α × ℕ => decide (p.2 < (f p.1).leftTierAt (gi p.1) (gj p.1)))
      (encPair enc encNat) encBool :=
    binary_lt' (snd enc encNat)
      (computableInPolyTime_leftTierAt (hf.comp (fst enc encNat))
        (hi.comp (fst enc encNat)) (hj.comp (fst enc encNat)))
  exact unary_add' (countPWithInput hrow hpred) (const 1)

/-- Polynomial-time evaluation of `SMTData.rightCost` (output in unary). -/
theorem computableInPolyTime_rightCost {α : Type} {enc : α ↪ List Bool}
    {f : α → SMTData} {gj gi : α → ℕ}
    (hf : ComputableInPolyTime f enc encSMTData)
    (hj : ComputableInPolyTime gj enc encUnary)
    (hi : ComputableInPolyTime gi enc encUnary) :
    ComputableInPolyTime (fun a => (f a).rightCost (gj a) (gi a)) enc encUnary := by
  unfold SMTData.rightCost
  have hrow : ComputableInPolyTime (fun a => (f a).rightTier.getD (gj a) []) enc (encList encNat) :=
    listGetDWithInput (computableInPolyTime_smtData_rightTier.comp hf) hj []
  have hpred : ComputableInPolyTime
      (fun p : α × ℕ => decide (p.2 < (f p.1).rightTierAt (gj p.1) (gi p.1)))
      (encPair enc encNat) encBool :=
    binary_lt' (snd enc encNat)
      (computableInPolyTime_rightTierAt (hf.comp (fst enc encNat))
        (hj.comp (fst enc encNat)) (hi.comp (fst enc encNat)))
  exact unary_add' (countPWithInput hrow hpred) (const 1)

/-- Polynomial-time evaluation of `SMTData.wellFormedBool`. -/
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime SMTData.wellFormedBool encSMTData encBool := by
  unfold SMTData.wellFormedBool
  fun_prop

namespace MinCostSMTNP

private def check (p : MinCostSMTInstance × List ℕ) : Bool :=
  let x := p.1
  let perm := p.2
  let n := x.smt.leftTier.length
  x.smt.wellFormedBool &&
  decide ((0 : ℚ) < x.K) &&
  isPermListBool n perm &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      !(decide (x.smt.leftTierAt i j < x.smt.leftTierAt i (perm.getD i 0)) &&
        decide (x.smt.rightTierAt j i < x.smt.rightTierAt j (perm.idxOf j))))) &&
  decide (((((List.range n).map fun i =>
    x.smt.leftCost i (perm.getD i 0) + x.smt.rightCost (perm.getD i 0) i).sum : ℕ) : ℚ) ≤ x.K)

private theorem list_sum_range_eq_fin_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem check_eq_true_iff (x : MinCostSMTInstance) (perm : List ℕ) :
    check (x, perm) = true ↔
      x.smt.IsWellFormed ∧ 0 < x.K ∧
      ∃ (hlen : perm.length = x.smt.leftTier.length)
        (hlt : ∀ y ∈ perm, y < x.smt.leftTier.length)
        (hsurj : ∀ j < x.smt.leftTier.length, j ∈ perm),
        x.smt.IsStablePerm (permOfList perm hlen hlt hsurj) ∧
        (x.smt.matchingWeight (permOfList perm hlen hlt hsurj) : ℚ) ≤ x.K := by
  unfold check
  simp only [Bool.and_eq_true, SMTData.wellFormedBool_eq_true_iff, isPermListBool_eq_true_iff,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨hwf, hK⟩, hlen, hlt, hsurj⟩, hstab⟩, hwt⟩
    refine ⟨hwf, hK, hlen, hlt, hsurj, ?_, ?_⟩
    · rw [x.smt.isStablePerm_iff_tier hwf]
      intro i j ⟨hl, hr⟩
      rw [permOfList_apply] at hl
      rw [permOfList_symm_val] at hr
      rcases hstab i.val i.isLt j.val j.isLt with h | h
      · exact h hl
      · exact h hr
    · rw [SMTData.matchingWeight_eq_sum]
      have heq : ∑ i : Fin x.smt.leftTier.length,
          (x.smt.leftCost i.val (permOfList perm hlen hlt hsurj i).val +
            x.smt.rightCost (permOfList perm hlen hlt hsurj i).val i.val) =
          ((List.range x.smt.leftTier.length).map fun i =>
            x.smt.leftCost i (perm.getD i 0) + x.smt.rightCost (perm.getD i 0) i).sum := by
        rw [list_sum_range_eq_fin_sum]
        rfl
      rwa [heq]
  · rintro ⟨hwf, hK, hlen, hlt, hsurj, hstab, hwt⟩
    rw [x.smt.isStablePerm_iff_tier hwf] at hstab
    refine ⟨⟨⟨⟨hwf, hK⟩, hlen, hlt, hsurj⟩, ?_⟩, ?_⟩
    · intro i hi j hj
      by_cases hl : x.smt.leftTierAt i j < x.smt.leftTierAt i (perm.getD i 0)
      · right
        intro hr
        refine hstab ⟨i, hi⟩ ⟨j, hj⟩ ⟨?_, ?_⟩
        · simpa [permOfList_apply] using hl
        · simpa [permOfList_symm_val] using hr
      · exact Or.inl hl
    · have heq : ((List.range x.smt.leftTier.length).map fun i =>
          x.smt.leftCost i (perm.getD i 0) + x.smt.rightCost (perm.getD i 0) i).sum =
          x.smt.matchingWeight (permOfList perm hlen hlt hsurj) := by
        rw [SMTData.matchingWeight_eq_sum, list_sum_range_eq_fin_sum]
        rfl
      rwa [heq]

private theorem computableInPolyTime_check :
    ComputableInPolyTime check
      (encPair encMinCostSMTInstance (encList encUnary)) encBool := by
  unfold check
  have hsmt : ComputableInPolyTime (fun p : MinCostSMTInstance × List ℕ => p.1.smt)
      (encPair encMinCostSMTInstance (encList encUnary)) encSMTData :=
    computableInPolyTime_minCostSMT_smt.comp (fst _ _)
  have hK : ComputableInPolyTime (fun p : MinCostSMTInstance × List ℕ => p.1.K)
      (encPair encMinCostSMTInstance (encList encUnary)) encRat :=
    computableInPolyTime_minCostSMT_K.comp (fst _ _)
  have hperm : ComputableInPolyTime (fun p : MinCostSMTInstance × List ℕ => p.2)
      (encPair encMinCostSMTInstance (encList encUnary)) (encList encUnary) := snd _ _
  have hn : ComputableInPolyTime
      (fun p : MinCostSMTInstance × List ℕ => p.1.smt.leftTier.length)
      (encPair encMinCostSMTInstance (encList encUnary)) encUnary := by
    have hlt := computableInPolyTime_smtData_leftTier.comp hsmt
    fun_prop
  have hrange : ComputableInPolyTime
      (fun p : MinCostSMTInstance × List ℕ => List.range p.1.smt.leftTier.length)
      (encPair encMinCostSMTInstance (encList encUnary)) (encList encUnary) :=
    range.comp hn
  have h1 : ComputableInPolyTime (fun p : MinCostSMTInstance × List ℕ => p.1.smt.wellFormedBool)
      (encPair encMinCostSMTInstance (encList encUnary)) encBool :=
    computableInPolyTime_wellFormedBool.comp hsmt
  have h2 : ComputableInPolyTime (fun p : MinCostSMTInstance × List ℕ => decide ((0 : ℚ) < p.1.K))
      (encPair encMinCostSMTInstance (encList encUnary)) encBool :=
    rat_lt' (const 0) hK
  have h3 : ComputableInPolyTime
      (fun p : MinCostSMTInstance × List ℕ => isPermListBool p.1.smt.leftTier.length p.2)
      (encPair encMinCostSMTInstance (encList encUnary)) encBool :=
    computableInPolyTime_isPermListBool.comp (hn.prod hperm)
  have h4 : ComputableInPolyTime
      (fun p : MinCostSMTInstance × List ℕ =>
        (List.range p.1.smt.leftTier.length).all fun i =>
          (List.range p.1.smt.leftTier.length).all fun j =>
            !(decide (p.1.smt.leftTierAt i j < p.1.smt.leftTierAt i (p.2.getD i 0)) &&
              decide (p.1.smt.rightTierAt j i < p.1.smt.rightTierAt j (p.2.idxOf j))))
      (encPair encMinCostSMTInstance (encList encUnary)) encBool := by
    refine allWithInput hrange ?_
    refine allWithInput (hrange.comp (fst _ _)) ?_
    have hp : ComputableInPolyTime
        (fun q : ((MinCostSMTInstance × List ℕ) × ℕ) × ℕ => q.1.1)
        (encPair (encPair (encPair encMinCostSMTInstance (encList encUnary)) encUnary) encUnary)
        (encPair encMinCostSMTInstance (encList encUnary)) := (fst _ _).fst'
    have hi : ComputableInPolyTime
        (fun q : ((MinCostSMTInstance × List ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encMinCostSMTInstance (encList encUnary)) encUnary) encUnary)
        encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime
        (fun q : ((MinCostSMTInstance × List ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encMinCostSMTInstance (encList encUnary)) encUnary) encUnary)
        encUnary := snd _ _
    have hpi : ComputableInPolyTime
        (fun q : ((MinCostSMTInstance × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.1.2 0)
        (encPair (encPair (encPair encMinCostSMTInstance (encList encUnary)) encUnary) encUnary)
        encUnary := listGetDWithInput (hperm.comp hp) hi 0
    have hidx : ComputableInPolyTime
        (fun q : ((MinCostSMTInstance × List ℕ) × ℕ) × ℕ => q.1.1.2.idxOf q.2)
        (encPair (encPair (encPair encMinCostSMTInstance (encList encUnary)) encUnary) encUnary)
        encUnary := idxOfWithInput (hperm.comp hp) hj
    have hl := binary_lt'
      (computableInPolyTime_leftTierAt (hsmt.comp hp) hi hj)
      (computableInPolyTime_leftTierAt (hsmt.comp hp) hi hpi)
    have hr := binary_lt'
      (computableInPolyTime_rightTierAt (hsmt.comp hp) hj hi)
      (computableInPolyTime_rightTierAt (hsmt.comp hp) hj hidx)
    exact bool_not.comp (bool_and' hl hr)
  have h5 : ComputableInPolyTime
      (fun p : MinCostSMTInstance × List ℕ =>
        decide (((((List.range p.1.smt.leftTier.length).map fun i =>
          p.1.smt.leftCost i (p.2.getD i 0) + p.1.smt.rightCost (p.2.getD i 0) i).sum : ℕ) : ℚ) ≤
          p.1.K))
      (encPair encMinCostSMTInstance (encList encUnary)) encBool := by
    have hterms : ComputableInPolyTime
        (fun p : MinCostSMTInstance × List ℕ =>
          (List.range p.1.smt.leftTier.length).map fun i =>
            p.1.smt.leftCost i (p.2.getD i 0) + p.1.smt.rightCost (p.2.getD i 0) i)
        (encPair encMinCostSMTInstance (encList encUnary)) (encList encNat) := by
      refine mapWithInput hrange ?_
      have hp := fst (encPair encMinCostSMTInstance (encList encUnary)) encUnary
      have hi := snd (encPair encMinCostSMTInstance (encList encUnary)) encUnary
      have hpi := listGetDWithInput (hperm.comp hp) hi 0
      have hlc := computableInPolyTime_leftCost (hsmt.comp hp) hi hpi
      have hrc := computableInPolyTime_rightCost (hsmt.comp hp) hpi hi
      exact unary_to_binary.comp (unary_add' hlc hrc)
    exact rat_le' (rat_natCast.comp (binary_sum.comp hterms)) hK
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

private theorem length_leftTier_le_enc (x : MinCostSMTInstance) :
    x.smt.leftTier.length ≤ (encMinCostSMTInstance x).length := by
  have h1 : x.smt.leftTier.length ≤ (encList (encList encNat) x.smt.leftTier).length := by
    rw [length_encList]
    have hle : ∀ l : List (List ℕ),
        l.length ≤ (l.map fun a => 2 * (encList encNat a).length + 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact hle _
  have h2 : (encList (encList encNat) x.smt.leftTier).length ≤ (encSMTData x.smt).length :=
    length_le_encPair_left (encList (encList encNat)) (encList (encList encNat))
      (x.smt.leftTier, x.smt.rightTier)
  have h3 : (encSMTData x.smt).length ≤ (encMinCostSMTInstance x).length :=
    length_le_encPair_left encSMTData encRat (x.smt, x.K)
  omega

end MinCostSMTNP

/-- **`Min-Cost-SMT` belongs to `NP`.** -/
theorem MinCostSMT_mem_NP : MinCostSMT ∈ NP encMinCostSMTInstance := by
  have hset : MinCostSMT = {x | ∃ perm : List ℕ, MinCostSMTNP.check (x, perm) = true} := by
    ext x
    rw [mem_MinCostSMT_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwf, hK, σ, hstab, hwt⟩
      let n := x.smt.leftTier.length
      let perm : List ℕ := (List.range n).map fun i => if h : i < n then (σ ⟨i, h⟩).val else 0
      have hlen : perm.length = n := by simp [perm]
      have hlt : ∀ y ∈ perm, y < n := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have hi' : i < n := List.mem_range.mp hi
        simp only [hi', ↓reduceDIte]
        exact (σ ⟨i, hi'⟩).isLt
      have hsurj : ∀ j < n, j ∈ perm := by
        intro j hj
        refine List.mem_map.mpr ⟨(σ.symm ⟨j, hj⟩).val,
          List.mem_range.mpr (σ.symm ⟨j, hj⟩).isLt, ?_⟩
        have hlt' : (σ.symm ⟨j, hj⟩).val < n := (σ.symm ⟨j, hj⟩).isLt
        simp only [hlt', ↓reduceDIte]
        exact congrArg Fin.val (Equiv.apply_symm_apply σ ⟨j, hj⟩)
      have hperm_eq : permOfList perm hlen hlt hsurj = σ := by
        ext i
        rw [permOfList_apply, List.getD_eq_getElem _ _ (hlen.symm ▸ i.isLt)]
        dsimp only [perm, n]
        simp
      refine ⟨perm, (MinCostSMTNP.check_eq_true_iff x perm).mpr ⟨hwf, hK, hlen, hlt, hsurj, ?_, ?_⟩⟩
      · rwa [hperm_eq]
      · rwa [hperm_eq]
    · rintro ⟨perm, hcheck⟩
      obtain ⟨hwf, hK, hlen, hlt, hsurj, hstab, hwt⟩ :=
        (MinCostSMTNP.check_eq_true_iff x perm).mp hcheck
      exact ⟨hwf, hK, permOfList perm hlen hlt hsurj, hstab, hwt⟩
  rw [hset]
  refine mem_NP_of_witness (Decoder.list Decoder.unary)
    MinCostSMTNP.computableInPolyTime_check (fun _ _ => Iff.rfl)
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X) fun x perm hcheck => ?_
  refine ⟨perm, hcheck, ?_⟩
  obtain ⟨_, _, hlen, hlt, _, _, _⟩ := (MinCostSMTNP.check_eq_true_iff x perm).mp hcheck
  have hn_le : x.smt.leftTier.length ≤ (encMinCostSMTInstance x).length :=
    MinCostSMTNP.length_leftTier_le_enc x
  have hsum : (encList encUnary perm).length ≤
      perm.length * (2 * x.smt.leftTier.length + 1) := by
    rw [length_encList]
    have hbound : ∀ l : List ℕ, (∀ y ∈ l, y < x.smt.leftTier.length) →
        (l.map fun a => 2 * (encUnary a).length + 1).sum ≤
          l.length * (2 * x.smt.leftTier.length + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < x.smt.leftTier.length := hl a (List.mem_cons_self ..)
        have has := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
        have hlen_a : (encUnary a).length = a := by simp [encUnary_apply]
        simp only [List.map_cons, List.sum_cons, List.length_cons, hlen_a]
        nlinarith
    exact hbound perm hlt
  rw [hlen] at hsum
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X]
  nlinarith

end Papers.arxiv_2607_17949
