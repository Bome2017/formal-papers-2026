module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2602_16810.SheraliAdams
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total-Order Combinatorics and Normalization for `LOP`

This module formalizes Section 4 (lines 586–760) of `arXiv:2602.16810`:
* total orders `Equiv.Perm (Fin n)` and the uniform pseudo-expectation `lopPE` (`Main.tex:600-604`),
* nonnegativity on conical juntas and on weakenings of all non-`M_i` axioms (`Main.tex:616-635`),
* canonical order terms `NormTerm` (`⟦S⟧_π`) and normalized DNFs (`Main.tex:646-662`),
* **Lemma 4.3 (`lem:normalization`, `Main.tex:667-692`)**,
* **Lemma 4.4 (`count`, `Main.tex:710-720`)**: `𝔼̃[t] = 1 / k!` for every term of support size `k`,
* **Lemma 4.5 (`prop:everythingForPE`, `Main.tex:723-749`)**: term-count and over-counting
  characterizations of `𝔼̃[N] ≥ 0`.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL MvPolynomial

/-! ### Total Orders and the Uniform Pseudo-Expectation `lopPE` -/

/-- Boolean assignment on `Fin n × Fin n` induced by a total order `σ : Equiv.Perm (Fin n)`, where
`σ k` is the element at position `k` (`0`-based) and `i ≺ j` iff `σ.symm i < σ.symm j`. -/
def orderToAssign {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p => decide (σ.symm p.1 < σ.symm p.2)

/-- `orderToAssign σ` is irreflexive. -/
@[simp] theorem orderToAssign_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    orderToAssign σ (i, i) = false := by
  simp [orderToAssign]

/-- Permuting elements by `τ` on the left shifts `orderToAssign` by `(τ p.1, τ p.2)`. -/
theorem orderToAssign_mul_left {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    orderToAssign (τ * σ) (τ p.1, τ p.2) = orderToAssign σ p := by
  simp [orderToAssign, Equiv.Perm.mul_def]

/-- On distinct elements `i ≠ j`, `orderToAssign σ (j, i)` is the negation of
`orderToAssign σ (i, j)`. -/
theorem orderToAssign_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    orderToAssign σ (j, i) = !orderToAssign σ (i, j) := by
  simp only [orderToAssign]
  have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ σ.symm j < σ.symm i := not_lt.mpr hlt.le
    simp [hlt, hnot]
  · have hnot : ¬ σ.symm i < σ.symm j := not_lt.mpr hgt.le
    simp [hgt, hnot]

/-- Every non-`minEl` axiom of `LOPInstance n hn` evaluates to `true` on every total order `σ`
(`Main.tex:630-635`). -/
theorem eval_axiomDNF_orderToAssign_non_min {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (o : LOPOut n) (hnot : ∀ i : Fin n, o ≠ .minEl i) :
    ((LOPInstance n hn).axiomDNF o).eval (orderToAssign σ) = true := by
  let o' : (LOPInstance n hn).Out := o
  let x' : (LOPInstance n hn).Var → Bool := orderToAssign σ
  change ((LOPInstance n hn).axiomDNF o').eval x' = true
  rw [Sigma2SearchInstance.eval_axiomDNF_eq_true_iff]
  refine ⟨⟨0, hn⟩, ?_⟩
  cases o with
  | minEl i => exact (hnot i rfl).elim
  | irrefl i =>
    change ((LOPInstance n hn).verifier (.irrefl i) ⟨0, hn⟩).eval (orderToAssign σ) = false
    rw [eval_lopInstance_verifier_irrefl, orderToAssign_refl]
  | asym i j hij =>
    change ((LOPInstance n hn).verifier (.asym i j hij) ⟨0, hn⟩).eval (orderToAssign σ) = false
    rw [eval_lopInstance_verifier_asym, orderToAssign_swap σ hij]
    cases orderToAssign σ (i, j) <;> rfl
  | trans i j k hij hjk hik =>
    change ((LOPInstance n hn).verifier (.trans i j k hij hjk hik) ⟨0, hn⟩).eval
      (orderToAssign σ) = false
    rw [eval_lopInstance_verifier_trans]
    simp only [orderToAssign]
    by_cases h1 : σ.symm i < σ.symm j
    · by_cases h2 : σ.symm j < σ.symm k
      · have h3 : σ.symm i < σ.symm k := lt_trans h1 h2
        simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  | tot i j hij =>
    change ((LOPInstance n hn).verifier (.tot i j hij) ⟨0, hn⟩).eval (orderToAssign σ) = false
    rw [eval_lopInstance_verifier_tot, orderToAssign_swap σ hij]
    cases orderToAssign σ (i, j) <;> rfl

/-- The non-minimality axiom `M_i` evaluates to `true` on `σ` iff `i` is not the first element of
`σ` (`σ ⟨0, hn⟩ ≠ i`). -/
theorem eval_axiomDNF_minEl_orderToAssign_iff {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    ((LOPInstance n hn).axiomDNF (.minEl i)).eval (orderToAssign σ) = true ↔ σ ⟨0, hn⟩ ≠ i := by
  let o' : (LOPInstance n hn).Out := .minEl i
  let x' : (LOPInstance n hn).Var → Bool := orderToAssign σ
  change ((LOPInstance n hn).axiomDNF o').eval x' = true ↔ σ ⟨0, hn⟩ ≠ i
  rw [Sigma2SearchInstance.eval_axiomDNF_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩ heq
    let j' : Fin n := j
    have hj' : (if j' = i then true else !orderToAssign σ (j', i)) = false :=
      (eval_lopInstance_verifier_minEl hn i j' (orderToAssign σ)).symm.trans hj
    split_ifs at hj' with hji
    simp only [orderToAssign] at hj'
    have hpos : σ.symm i = ⟨0, hn⟩ := by rw [← heq, Equiv.symm_apply_apply]
    have hnot : ¬ σ.symm j' < σ.symm i := by
      rw [hpos]
      intro hlt
      have : (σ.symm j').1 < 0 := hlt
      omega
    simp [hnot] at hj'
  · intro hne
    refine ⟨σ ⟨0, hn⟩, ?_⟩
    refine (eval_lopInstance_verifier_minEl hn i (σ ⟨0, hn⟩) (orderToAssign σ)).trans ?_
    simp only [hne, ↓reduceIte, orderToAssign, Equiv.symm_apply_apply]
    have hpos_ne : σ.symm i ≠ ⟨0, hn⟩ := fun h => hne (by simpa using (congrArg σ h).symm)
    have hlt : (⟨0, hn⟩ : Fin n) < σ.symm i := by
      have hne0 : (σ.symm i).1 ≠ 0 := fun h => hpos_ne (Fin.ext h)
      exact Nat.pos_of_ne_zero hne0
    simp [hlt]

/-- The uniform pseudo-expectation `𝔼̃` over all `n!` total orders on `Fin n`
(`Main.tex:600-604`). -/
noncomputable def lopPE (n : ℕ) : MvPolynomial (Fin n × Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p :=
    (∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (bitPoint (orderToAssign σ)) p) /
      (n.factorial : ℝ)
  map_add' p q := by
    simp only [map_add, Finset.sum_add_distrib, add_div]
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, ← Finset.mul_sum, mul_div_assoc,
      RingHom.id_apply, smul_eq_mul]

/-- Explicit evaluation formula for `lopPE n`. -/
theorem lopPE_apply (n : ℕ) (p : MvPolynomial (Fin n × Fin n) ℝ) :
    lopPE n p =
      (∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (bitPoint (orderToAssign σ)) p) /
        (n.factorial : ℝ) := by
  simp [lopPE]

/-- `lopPE n` vanishes on Boolean axioms `(X v ^ 2 - X v) * p`. -/
theorem lopPE_vanishes_bool (n : ℕ) (v : Fin n × Fin n) (p : MvPolynomial (Fin n × Fin n) ℝ) :
    lopPE n ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * p) = 0 := by
  rw [lopPE_apply]
  have hzero : ∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval (bitPoint (orderToAssign σ))
        ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * p) = 0 :=
    Finset.sum_eq_zero fun σ _ => by
      simp only [map_mul, map_sub, map_pow, eval_X]
      rw [bitPoint, bitVal_pow _ two_ne_zero, sub_self, zero_mul]
  rw [hzero, zero_div]

/-- Condition 1 (`Main.tex:616`): `𝔼̃[1] = 1`. -/
theorem lopPE_one (n : ℕ) : lopPE n 1 = 1 := by
  rw [lopPE_apply]
  simp only [map_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- `lopPE n` is nonnegative on every conjunct `t`. -/
theorem lopPE_term_nonneg (n : ℕ) (t : Term (Fin n × Fin n)) :
    0 ≤ lopPE n (termToMvPoly t) := by
  rw [lopPE_apply]
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
  rw [eval_termToMvPoly]
  cases t.eval (orderToAssign σ) <;> simp [bitVal]

/-- Condition 2 (`Main.tex:618-624`): `𝔼̃[𝒥] ≥ 0` for every conical junta `𝒥`. -/
theorem lopPE_junta_nonneg (n : ℕ) (J : ConicalJunta (Fin n × Fin n)) :
    0 ≤ lopPE n (juntaToMvPoly J) := by
  induction J with
  | nil => simp
  | cons t J ih =>
    rw [juntaToMvPoly_cons, map_add]
    linarith [lopPE_term_nonneg n t]

/-- Condition 3 for non-`M_i` axioms (`Main.tex:630-635`): for any weakening `W` of a
non-`M_i` axiom of `LOP` and any conical junta `𝒥`, `𝔼̃[W 𝒥] ≥ 0` regardless of degree. -/
theorem lopPE_non_min_weakening_nonneg {n : ℕ} (hn : 0 < n)
    (o : LOPOut n) (hnot : ∀ i : Fin n, o ≠ .minEl i)
    (W : DNF (Fin n × Fin n)) (hW : IsWeakening ((LOPInstance n hn).axiomDNF o) W)
    (J : ConicalJunta (Fin n × Fin n)) :
    0 ≤ lopPE n (dnfToMvPoly W * juntaToMvPoly J) := by
  rw [lopPE_apply]
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
  rw [map_mul]
  have hWx : W.eval (orderToAssign σ) = true :=
    hW _ (eval_axiomDNF_orderToAssign_non_min hn σ o hnot)
  have h1 : 0 ≤ MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W) :=
    (eval_dnfToMvPoly_nonneg_iff W (orderToAssign σ)).mpr hWx
  have h2 : 0 ≤ MvPolynomial.eval (bitPoint (orderToAssign σ)) (juntaToMvPoly J) := by
    rw [eval_juntaToMvPoly]
    clear hW hWx h1
    induction J with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      have : 0 ≤ bitVal ℝ (t.eval (orderToAssign σ)) := by
        cases t.eval (orderToAssign σ) <;> simp [bitVal]
      linarith
  exact mul_nonneg h1 h2

/-! ### Canonical Order Terms `⟦S⟧_π` (`NormTerm`) and Normalization (`lem:normalization`) -/

/-- A canonical order term `⟦S⟧_π` (`Main.tex:646`): an ordered list of distinct elements of
`Fin n`. -/
@[ext] structure NormTerm (n : ℕ) where
  /-- The ordered list `[π(1), …, π(k)]` of elements in the support. -/
  list : List (Fin n)
  /-- All elements of the support are distinct. -/
  nodup : list.Nodup
  deriving DecidableEq

/-- The support set `S ⊆ Fin n` of a canonical order term. -/
def NormTerm.supp {n : ℕ} (t : NormTerm n) : Finset (Fin n) :=
  t.list.toFinset

/-- Support membership agrees with list membership. -/
theorem NormTerm.mem_supp_iff {n : ℕ} (t : NormTerm n) (a : Fin n) :
    a ∈ t.supp ↔ a ∈ t.list :=
  List.mem_toFinset

/-- Support cardinality equals list length. -/
@[simp] theorem NormTerm.card_supp {n : ℕ} (t : NormTerm n) : t.supp.card = t.list.length :=
  List.toFinset_card_of_nodup t.nodup

/-- Adjacent-pair conjunction `x_{a₁, a₂} ∧ x_{a₂, a₃} ∧ … ∧ x_{a_{k-1}, a_k}` (`Main.tex:646`). -/
def adjPairs {n : ℕ} : List (Fin n) → Term (Fin n × Fin n)
  | [] => []
  | [_] => []
  | a :: b :: rest => ((a, b), true) :: adjPairs (b :: rest)

/-- `adjPairs l` has length `l.length - 1`. -/
@[simp] theorem adjPairs_length {n : ℕ} (l : List (Fin n)) :
    (adjPairs l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [adjPairs, List.length_cons] at ih ⊢
      omega

/-- Propositional conjunct associated to a `NormTerm`. -/
def NormTerm.toTerm {n : ℕ} (t : NormTerm n) : Term (Fin n × Fin n) :=
  adjPairs t.list

/-- Length (degree) of `t.toTerm` is `t.list.length - 1` (`Main.tex:697`). -/
@[simp] theorem NormTerm.toTerm_length {n : ℕ} (t : NormTerm n) :
    t.toTerm.length = t.list.length - 1 :=
  adjPairs_length t.list

/-- A total order `σ` is accepted by `t = ⟦S⟧_π` iff the elements of `t.list` appear in strictly
increasing order of position `σ.symm`. -/
@[expose] def NormTerm.accepts {n : ℕ} (t : NormTerm n) (σ : Equiv.Perm (Fin n)) : Prop :=
  t.list.Pairwise fun a b => σ.symm a < σ.symm b

/-- Pairwise strict-order view of `NormTerm.accepts`. -/
theorem NormTerm.accepts_pairwise {n : ℕ} {t : NormTerm n} {σ : Equiv.Perm (Fin n)}
    (h : t.accepts σ) : t.list.Pairwise fun a b => σ.symm a < σ.symm b :=
  h

instance instDecidableAccepts {n : ℕ} (t : NormTerm n) (σ : Equiv.Perm (Fin n)) :
    Decidable (t.accepts σ) :=
  inferInstanceAs (Decidable (t.list.Pairwise fun a b => σ.symm a < σ.symm b))

/-- Evaluating `t.toTerm` on `orderToAssign σ` agrees with `t.accepts σ`. -/
theorem NormTerm.eval_toTerm_orderToAssign_iff {n : ℕ} (t : NormTerm n) (σ : Equiv.Perm (Fin n)) :
    t.toTerm.eval (orderToAssign σ) = true ↔ t.accepts σ := by
  unfold toTerm accepts
  induction t.list with
  | nil => simp [adjPairs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [adjPairs]
    | cons b tail =>
      simp only [adjPairs, Term.eval_cons, Bool.and_eq_true, Literal.eval, orderToAssign,
        beq_true, decide_eq_true_eq, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hab, hb, htail⟩
        exact ⟨⟨hab, fun c hc => lt_trans hab (hb c hc)⟩, hb, htail⟩
      · rintro ⟨⟨hab, _⟩, hb, htail⟩
        exact ⟨hab, hb, htail⟩

/-- Restriction `σ ↾ S` of a total order `σ` to a subset `S ⊆ Fin n` (`Main.tex:599`). -/
def restrictOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : NormTerm n where
  list := ((List.finRange n).map σ).filter fun x => decide (x ∈ S)
  nodup := ((List.nodup_finRange n).map σ.injective).filter _

/-- Explicit list representation of `restrictOrder σ S`. -/
theorem restrictOrder_list {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (restrictOrder σ S).list = ((List.finRange n).map σ).filter fun x => decide (x ∈ S) := by
  simp [restrictOrder]

/-- The support of `restrictOrder σ S` is `S`. -/
@[simp] theorem restrictOrder_supp {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (restrictOrder σ S).supp = S := by
  ext a
  simp only [NormTerm.supp, restrictOrder, List.mem_toFinset, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ha⟩; exact ha
  · intro ha; exact ⟨⟨σ.symm a, σ.apply_symm_apply a⟩, ha⟩

/-- Membership in `(restrictOrder σ S).list` agrees with membership in `S`. -/
theorem mem_restrictOrder_list_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (a : Fin n) : a ∈ (restrictOrder σ S).list ↔ a ∈ S := by
  rw [← NormTerm.mem_supp_iff, restrictOrder_supp]

/-- The length of `restrictOrder σ S` is `S.card`. -/
@[simp] theorem restrictOrder_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (restrictOrder σ S).list.length = S.card := by
  rw [← NormTerm.card_supp, restrictOrder_supp]

/-- `restrictOrder σ S` accepts `σ`. -/
theorem restrictOrder_accepts {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (restrictOrder σ S).accepts σ := by
  unfold NormTerm.accepts restrictOrder
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange n).imp fun h => ?_
  simpa using h

/-- Two `Nodup` lists with the same elements that are both strictly increasing under `σ.symm`
are equal. -/
private theorem eq_of_pairwise_lt_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {l₁ l₂ : List (Fin n)}
    (h1 : l₁.Pairwise fun a b => σ.symm a < σ.symm b)
    (h2 : l₂.Pairwise fun a b => σ.symm a < σ.symm b)
    (hperm : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact List.perm_nil.mp hperm
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        by_contra hne
        have ha_mem : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
        have hb_mem : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
        have ha_t2 : a ∈ t₂ := (List.mem_cons.mp ha_mem).resolve_left hne
        have hb_t1 : b ∈ t₁ := (List.mem_cons.mp hb_mem).resolve_left (Ne.symm hne)
        exact lt_asymm (h1.1 b hb_t1) (h2.1 a ha_t2)
      subst hab
      congr 1
      exact ih h1.2 h2.2 hperm.cons_inv

/-- A canonical term `t` with support `S` accepts `σ` iff `t = restrictOrder σ S`. -/
theorem NormTerm.accepts_iff_eq_restrictOrder {n : ℕ} (t : NormTerm n) (σ : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : t.supp = S) :
    t.accepts σ ↔ t = restrictOrder σ S := by
  constructor
  · intro hacc
    ext1
    refine eq_of_pairwise_lt_perm σ hacc (restrictOrder_accepts σ S) ?_
    refine (List.perm_ext_iff_of_nodup t.nodup (restrictOrder σ S).nodup).mpr fun a => ?_
    have h1 : a ∈ t.list ↔ a ∈ S := by rw [← hS, NormTerm.mem_supp_iff]
    exact h1.trans (mem_restrictOrder_list_iff σ S a).symm
  · rintro rfl
    exact restrictOrder_accepts σ S

/-- A list of canonical terms `N` is a normalized DNF of support size `k` (with distinguished
element `0`, corresponding to `1` in `Main.tex:655-662`). -/
@[expose] def IsNormalizedDNF (n : ℕ) (hn : 0 < n) (k : ℕ) (N : List (NormTerm n)) : Prop :=
  ∀ t ∈ N, (⟨0, hn⟩ : Fin n) ∈ t.supp ∧ t.list.length = k

/-- Propositional DNF corresponding to a list of canonical terms. -/
def normDNFToDNF {n : ℕ} (N : List (NormTerm n)) : DNF (Fin n × Fin n) :=
  N.map NormTerm.toTerm

/-- Term-list expansion of `normDNFToDNF`. -/
theorem normDNFToDNF_eq {n : ℕ} (N : List (NormTerm n)) :
    normDNFToDNF N = N.map NormTerm.toTerm := by
  simp [normDNFToDNF]

/-- A normalized DNF `N` weakens `M_0` on total orders if every total order not starting with `0`
is accepted by `N`. -/
@[expose] def IsOrderWeakeningM0 {n : ℕ} (hn : 0 < n) (N : List (NormTerm n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), σ ⟨0, hn⟩ ≠ ⟨0, hn⟩ → (normDNFToDNF N).eval (orderToAssign σ) = true

/-- Any propositional weakening of `M_0` whose total-order acceptance matches `N` makes `N` an
order-weakening of `M_0`. -/
theorem isOrderWeakeningM0_of_isWeakening {n : ℕ} (hn : 0 < n)
    {W : DNF (Fin n × Fin n)} {N : List (NormTerm n)}
    (hW : IsWeakening ((LOPInstance n hn).axiomDNF (.minEl ⟨0, hn⟩)) W)
    (heval : ∀ σ : Equiv.Perm (Fin n),
      (normDNFToDNF N).eval (orderToAssign σ) = W.eval (orderToAssign σ)) :
    IsOrderWeakeningM0 hn N := fun σ hσ0 => by
  rw [heval σ]
  exact hW _ ((eval_axiomDNF_minEl_orderToAssign_iff hn σ ⟨0, hn⟩).mpr hσ0)

/-- Number of term occurrences in `N` accepting `σ`. -/
def normAccCount {n : ℕ} (N : List (NormTerm n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  N.countP fun t => decide (t.accepts σ)

/-- Counting expansion of `normAccCount`. -/
theorem normAccCount_eq {n : ℕ} (N : List (NormTerm n)) (σ : Equiv.Perm (Fin n)) :
    normAccCount N σ = N.countP fun t => decide (t.accepts σ) := by
  simp [normAccCount]

/-- Pointwise evaluation of `dnfToMvPoly (normDNFToDNF N)` on a total order `σ`. -/
theorem eval_normDNF_eq_count {n : ℕ} (N : List (NormTerm n)) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly (normDNFToDNF N)) =
      (normAccCount N σ : ℝ) - 1 := by
  rw [eval_dnfToMvPoly]
  congr 1
  induction N with
  | nil => simp [normDNFToDNF, normAccCount]
  | cons t L ih =>
    simp only [normDNFToDNF, List.map_cons, List.sum_cons, normAccCount, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases hacc : t.accepts σ
    · have ht := (t.eval_toTerm_orderToAssign_iff σ).mpr hacc
      simp [ht, hacc, bitVal]; ring
    · have ht : t.toTerm.eval (orderToAssign σ) = false := by
        cases h : t.toTerm.eval (orderToAssign σ)
        · rfl
        · exact (hacc ((t.eval_toTerm_orderToAssign_iff σ).mp h)).elim
      simp [ht, hacc, bitVal]

/-- Pointwise evaluation of `dnfToMvPoly W` on a total order `σ`. -/
theorem eval_dnf_eq_countP {n : ℕ} (W : DNF (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W) =
      (W.countP (fun w => w.eval (orderToAssign σ)) : ℝ) - 1 := by
  rw [eval_dnfToMvPoly]
  congr 1
  induction W with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    cases w.eval (orderToAssign σ) with
    | false => simp [bitVal]
    | true => simp [bitVal]; ring

/-- Support of a propositional term `w` over `Fin n × Fin n`: the set of elements mentioned by
some variable `(i, j)` in `w` (`Main.tex:648-650`). -/
def termElemSupp {n : ℕ} (w : Term (Fin n × Fin n)) : Finset (Fin n) :=
  (w.flatMap fun l => [l.1.1, l.1.2]).toFinset

/-- `termElemSupp w` has cardinality at most `2 * w.length` (`Main.tex:681`). -/
theorem card_termElemSupp_le {n : ℕ} (w : Term (Fin n × Fin n)) :
    (termElemSupp w).card ≤ 2 * w.length := by
  unfold termElemSupp
  refine (List.toFinset_card_le _).trans ?_
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- If two total orders have the same restriction to a superset `S ⊇ termElemSupp w`, then `w`
evaluates identically on them. -/
theorem eval_term_eq_of_restrictOrder_eq {n : ℕ} {w : Term (Fin n × Fin n)}
    {S : Finset (Fin n)} (hS : termElemSupp w ⊆ S) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hrest : restrictOrder σ₁ S = restrictOrder σ₂ S) :
    w.eval (orderToAssign σ₁) = w.eval (orderToAssign σ₂) := by
  have hord : ∀ a ∈ S, ∀ b ∈ S, (σ₁.symm a < σ₁.symm b ↔ σ₂.symm a < σ₂.symm b) := by
    intro a ha b hb
    have hacc1 := restrictOrder_accepts σ₁ S
    have hacc2 := restrictOrder_accepts σ₂ S
    rw [← hrest] at hacc2
    have ha_mem : a ∈ (restrictOrder σ₁ S).list := (mem_restrictOrder_list_iff σ₁ S a).mpr ha
    have hb_mem : b ∈ (restrictOrder σ₁ S).list := (mem_restrictOrder_list_iff σ₁ S b).mpr hb
    have hlt_iff : ∀ (σ : Equiv.Perm (Fin n)), (restrictOrder σ₁ S).accepts σ →
        (σ.symm a < σ.symm b ↔
          (restrictOrder σ₁ S).list.idxOf a < (restrictOrder σ₁ S).list.idxOf b) := by
      intro σ hacc
      have hpw := List.pairwise_iff_getElem.mp hacc
      have hia : (restrictOrder σ₁ S).list.idxOf a < (restrictOrder σ₁ S).list.length :=
        List.idxOf_lt_length_of_mem ha_mem
      have hib : (restrictOrder σ₁ S).list.idxOf b < (restrictOrder σ₁ S).list.length :=
        List.idxOf_lt_length_of_mem hb_mem
      have hga : (restrictOrder σ₁ S).list[(restrictOrder σ₁ S).list.idxOf a] = a :=
        List.getElem_idxOf hia
      have hgb : (restrictOrder σ₁ S).list[(restrictOrder σ₁ S).list.idxOf b] = b :=
        List.getElem_idxOf hib
      constructor
      · intro hlt
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt' | heq'
        · have := hpw _ _ hib hia hlt'
          rw [hgb, hga] at this
          exact lt_asymm hlt this
        · have hab : a = b := by
            calc a = (restrictOrder σ₁ S).list[(restrictOrder σ₁ S).list.idxOf a] := hga.symm
              _ = (restrictOrder σ₁ S).list[(restrictOrder σ₁ S).list.idxOf b] := by
                congr 1; exact heq'.symm
              _ = b := hgb
          subst hab; exact lt_irrefl _ hlt
      · intro hlt
        have := hpw _ _ hia hib hlt
        rwa [hga, hgb] at this
    exact (hlt_iff σ₁ hacc1).trans (hlt_iff σ₂ hacc2).symm
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  refine forall₂_congr fun l hl => ?_
  have hi : l.1.1 ∈ S := hS (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩))
  have hj : l.1.2 ∈ S := hS (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ List.mem_cons_self⟩))
  have hbit : orderToAssign σ₁ l.1 = orderToAssign σ₂ l.1 := by
    simp only [orderToAssign, decide_eq_decide]
    exact hord l.1.1 hi l.1.2 hj
  rw [hbit]

/-- **Lemma 4.3 (`lem:normalization`, `Main.tex:667-692`)**: Every DNF `W` of degree `d` (with
`2 * d + 1 ≤ n` and `0 < n`) admits a normalized DNF `N` of support size `2 * d + 1` with the
exact same pointwise term-acceptance multiplicity on every total order `σ` — hence accepting the
exact same total orders and satisfying `𝔼̃[N] = 𝔼̃[W]`. -/
theorem lem_normalization {n : ℕ} (hn : 0 < n) (W : DNF (Fin n × Fin n))
    (hd : 2 * termsDeg W + 1 ≤ n) :
    ∃ N : List (NormTerm n),
      IsNormalizedDNF n hn (2 * termsDeg W + 1) N ∧
      (∀ σ : Equiv.Perm (Fin n),
        normAccCount N σ = W.countP fun w => w.eval (orderToAssign σ)) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (normDNFToDNF N).eval (orderToAssign σ) = W.eval (orderToAssign σ)) ∧
      lopPE n (dnfToMvPoly (normDNFToDNF N)) = lopPE n (dnfToMvPoly W) := by
  classical
  set k := 2 * termsDeg W + 1
  have hsingle : ∀ w : Term (Fin n × Fin n), w.length ≤ termsDeg W →
      ∃ L : List (NormTerm n),
        IsNormalizedDNF n hn k L ∧
        ∀ σ : Equiv.Perm (Fin n),
          normAccCount L σ = if w.eval (orderToAssign σ) = true then 1 else 0 := by
    intro w hw
    let T₁ : Finset (Fin n) := insert ⟨0, hn⟩ (termElemSupp w)
    have hT₁_le : T₁.card ≤ k := by
      have h1 := Finset.card_insert_le (⟨0, hn⟩ : Fin n) (termElemSupp w)
      have h2 := card_termElemSupp_le w
      change (insert ⟨0, hn⟩ (termElemSupp w)).card ≤ k
      omega
    have hrem_card : k - T₁.card ≤ (Finset.univ \ T₁).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨pad, hpad_sub, hpad_card⟩ := Finset.exists_subset_card_eq hrem_card
    have hdisj : Disjoint T₁ pad :=
      Finset.disjoint_left.mpr fun a haT hap => (Finset.mem_sdiff.mp (hpad_sub hap)).2 haT
    let S : Finset (Fin n) := T₁ ∪ pad
    have hS_card : S.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hpad_card]
      omega
    have h0S : (⟨0, hn⟩ : Fin n) ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hwS : termElemSupp w ⊆ S :=
      (Finset.subset_insert _ _).trans Finset.subset_union_left
    let Terms : Finset (NormTerm n) :=
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => w.eval (orderToAssign σ) = true).image
        fun σ => restrictOrder σ S
    refine ⟨Terms.toList, ?_, ?_⟩
    · intro t ht
      have ht' := Finset.mem_toList.mp ht
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp ht'
      exact ⟨by rwa [restrictOrder_supp], by rw [restrictOrder_length, hS_card]⟩
    · intro σ
      have hnd : Terms.toList.Nodup := Finset.nodup_toList Terms
      unfold normAccCount
      have hmem_iff : ∀ t ∈ Terms, (t.accepts σ ↔ t = restrictOrder σ S) := by
        intro t ht
        obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp ht
        exact NormTerm.accepts_iff_eq_restrictOrder _ σ (restrictOrder_supp τ S)
      have hfilt : Terms.toList.filter (fun t => decide (t.accepts σ)) =
          Terms.toList.filter (fun t => decide (t = restrictOrder σ S)) := by
        refine List.filter_congr fun t ht => ?_
        rw [decide_eq_decide]
        exact hmem_iff t (Finset.mem_toList.mp ht)
      rw [List.countP_eq_length_filter, hfilt, ← List.countP_eq_length_filter]
      have hcnt : Terms.toList.countP (fun t => decide (t = restrictOrder σ S)) =
          if restrictOrder σ S ∈ Terms then 1 else 0 := by
        have : ∀ (L : List (NormTerm n)), L.Nodup →
            L.countP (fun t => decide (t = restrictOrder σ S)) =
              if restrictOrder σ S ∈ L then 1 else 0 := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a L ih =>
            intro hL
            rw [List.nodup_cons] at hL
            rw [List.countP_cons, ih hL.2]
            by_cases ha : a = restrictOrder σ S
            · subst ha
              simp [hL.1]
            · simp [ha, Ne.symm ha]
        rw [this Terms.toList hnd]
        simp [Finset.mem_toList]
      rw [hcnt]
      congr 1
      apply propext
      simp only [Terms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, hτ, hrest⟩
        rwa [eval_term_eq_of_restrictOrder_eq hwS hrest.symm]
      · intro hσ
        exact ⟨σ, hσ, rfl⟩
  have hex : ∀ w : Term (Fin n × Fin n),
      ∃ L : List (NormTerm n),
        (w.length ≤ termsDeg W →
          IsNormalizedDNF n hn k L ∧
          ∀ σ : Equiv.Perm (Fin n),
            normAccCount L σ = if w.eval (orderToAssign σ) = true then 1 else 0) := by
    intro w
    by_cases hw : w.length ≤ termsDeg W
    · obtain ⟨L, hL1, hL2⟩ := hsingle w hw
      exact ⟨L, fun _ => ⟨hL1, hL2⟩⟩
    · exact ⟨[], fun h => (hw h).elim⟩
  choose f hf using hex
  let N : List (NormTerm n) := W.flatMap f
  have hnorm : IsNormalizedDNF n hn k N := by
    intro t ht
    obtain ⟨w, hwW, htw⟩ := List.mem_flatMap.mp ht
    exact (hf w (length_le_termsDeg hwW)).1 t htw
  have hcount : ∀ σ : Equiv.Perm (Fin n),
      normAccCount N σ = W.countP fun w => w.eval (orderToAssign σ) := by
    intro σ
    have haux : ∀ L : List (Term (Fin n × Fin n)),
        (∀ w ∈ L, w.length ≤ termsDeg W) →
        normAccCount (L.flatMap f) σ = L.countP fun w => w.eval (orderToAssign σ) := by
      intro L hL
      induction L with
      | nil => simp [normAccCount]
      | cons w L ih =>
        simp only [List.flatMap_cons, normAccCount, List.countP_append, List.countP_cons] at ih ⊢
        rw [ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
        have h1 := (hf w (hL w List.mem_cons_self)).2 σ
        unfold normAccCount at h1
        rw [h1]
        cases w.eval (orderToAssign σ) with
        | false => simp
        | true => simp; omega
    exact haux W fun w hw => length_le_termsDeg hw
  have heval : ∀ σ : Equiv.Perm (Fin n),
      (normDNFToDNF N).eval (orderToAssign σ) = W.eval (orderToAssign σ) := by
    intro σ
    have hpos_iff : ∀ (L : List (NormTerm n)),
        (normDNFToDNF L).eval (orderToAssign σ) = true ↔ 0 < normAccCount L σ := by
      intro L
      rw [DNF.eval_eq_true_iff, normAccCount, List.countP_pos_iff]
      simp only [normDNFToDNF, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, htx⟩
        exact ⟨t, ht, (t.eval_toTerm_orderToAssign_iff σ).mp htx⟩
      · rintro ⟨t, ht, hacc⟩
        exact ⟨t.toTerm, ⟨t, ht, rfl⟩, (t.eval_toTerm_orderToAssign_iff σ).mpr hacc⟩
    have hW_iff : W.eval (orderToAssign σ) = true ↔
        0 < W.countP fun w => w.eval (orderToAssign σ) := by
      rw [DNF.eval_eq_true_iff, List.countP_pos_iff]
    rw [Bool.eq_iff_iff, hpos_iff N, hW_iff, hcount σ]
  have hpe : lopPE n (dnfToMvPoly (normDNFToDNF N)) = lopPE n (dnfToMvPoly W) := by
    rw [lopPE_apply, lopPE_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eval_normDNF_eq_count, eval_dnf_eq_countP, hcount σ]
  exact ⟨N, hnorm, hcount, heval, hpe⟩

/-! ### Counting Orders Consistent with a Normalized Term (`count`, `prop:everythingForPE`) -/

/-- Exact count of total orders consistent with a canonical term `t`:
`#{σ | t.accepts σ} * k! = n!` (`Main.tex:718`). -/
theorem card_accepts_mul_factorial {n : ℕ} (t : NormTerm n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t.accepts σ).card *
      t.list.length.factorial = n.factorial := by
  classical
  let S := t.supp
  let Acc := { σ : Equiv.Perm (Fin n) // t.accepts σ }
  let extPerm (τ : Equiv.Perm S) : Equiv.Perm (Fin n) :=
    Equiv.Perm.ofSubtype τ
  have hext_mem : ∀ (τ : Equiv.Perm S) (a : Fin n) (ha : a ∈ S),
      extPerm τ a = (τ ⟨a, ha⟩).1 := fun τ a ha => Equiv.Perm.ofSubtype_apply_of_mem τ ha
  let toFun : Acc × Equiv.Perm S → Equiv.Perm (Fin n) := fun p => p.1.1.trans (extPerm p.2)
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨⟨σ₁, h₁⟩, τ₁⟩ ⟨⟨σ₂, h₂⟩, τ₂⟩ heq
      have heq' : σ₁.trans (extPerm τ₁) = σ₂.trans (extPerm τ₂) := heq
      have hmap_acc : ∀ (σ : Equiv.Perm (Fin n)) (h : t.accepts σ) (τ : Equiv.Perm S),
          (t.list.map (extPerm τ)).Pairwise fun a b =>
            (σ.trans (extPerm τ)).symm a < (σ.trans (extPerm τ)).symm b := by
        intro σ h τ
        rw [List.pairwise_map]
        refine h.imp fun {a b} hab => ?_
        simpa [Equiv.symm_trans_apply] using hab
      have hmap_perm : ∀ (τ : Equiv.Perm S),
          (t.list.map (extPerm τ)).Perm (restrictOrder (σ₁.trans (extPerm τ₁)) S).list := by
        intro τ
        have hnd : (t.list.map (extPerm τ)).Nodup := t.nodup.map (extPerm τ).injective
        refine (List.perm_ext_iff_of_nodup hnd (restrictOrder _ S).nodup).mpr fun x => ?_
        rw [mem_restrictOrder_list_iff, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have haS : a ∈ S := List.mem_toFinset.mpr ha
          rw [hext_mem τ a haS]
          exact (τ ⟨a, haS⟩).2
        · intro hxS
          refine ⟨(τ.symm ⟨x, hxS⟩).1, List.mem_toFinset.mp (τ.symm ⟨x, hxS⟩).2, ?_⟩
          rw [hext_mem τ _ (τ.symm ⟨x, hxS⟩).2]
          simp
      have hlist_eq : t.list.map (extPerm τ₁) = t.list.map (extPerm τ₂) := by
        have h1' := eq_of_pairwise_lt_perm (σ₁.trans (extPerm τ₁)) (hmap_acc σ₁ h₁ τ₁)
          (restrictOrder_accepts _ S) (hmap_perm τ₁)
        have hacc2' : (t.list.map (extPerm τ₂)).Pairwise fun a b =>
            (σ₁.trans (extPerm τ₁)).symm a < (σ₁.trans (extPerm τ₁)).symm b := by
          rw [heq']; exact hmap_acc σ₂ h₂ τ₂
        have h2' := eq_of_pairwise_lt_perm (σ₁.trans (extPerm τ₁)) hacc2'
          (restrictOrder_accepts _ S) (hmap_perm τ₂)
        exact h1'.trans h2'.symm
      have hτ : τ₁ = τ₂ := by
        apply Equiv.ext
        rintro ⟨a, ha⟩
        apply Subtype.ext
        have ha_mem : a ∈ t.list := List.mem_toFinset.mp ha
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ha_mem
        have h1k := congrArg (fun l => l[k]?) hlist_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
          Option.some.injEq, hget] at h1k
        rwa [hext_mem τ₁ a ha, hext_mem τ₂ a ha] at h1k
      subst hτ
      have hσ : σ₁ = σ₂ := by
        apply Equiv.ext
        intro k
        exact (extPerm τ₁).injective (by simpa [toFun] using congrArg (fun e => e k) heq')
      subst hσ
      rfl
    · intro π
      let r := restrictOrder π S
      have hlen : r.list.length = t.list.length := by
        rw [restrictOrder_length, NormTerm.card_supp]
      have hget_t : ∀ a : S, a.1 ∈ t.list := fun a => List.mem_toFinset.mp a.2
      have hget_r : ∀ a : S, a.1 ∈ r.list := fun a => (mem_restrictOrder_list_iff π S a.1).mpr a.2
      let fS : S → S := fun a =>
        ⟨r.list[t.list.idxOf a.1]'(by rw [hlen]; exact List.idxOf_lt_length_of_mem (hget_t a)),
          (mem_restrictOrder_list_iff π S _).mp (List.getElem_mem _)⟩
      let gS : S → S := fun b =>
        ⟨t.list[r.list.idxOf b.1]'(by rw [← hlen]; exact List.idxOf_lt_length_of_mem (hget_r b)),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      let τ : Equiv.Perm S :=
        { toFun := fS
          invFun := gS
          left_inv := fun a => by
            apply Subtype.ext
            simp only [fS, gS]
            have hi : t.list.idxOf a.1 < r.list.length := by
              rw [hlen]; exact List.idxOf_lt_length_of_mem (hget_t a)
            have hidx : r.list.idxOf (r.list[t.list.idxOf a.1]'hi) = t.list.idxOf a.1 :=
              r.nodup.idxOf_getElem (t.list.idxOf a.1) hi
            simp only [hidx]
            exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hget_t a))
          right_inv := fun b => by
            apply Subtype.ext
            simp only [fS, gS]
            have hi : r.list.idxOf b.1 < t.list.length := by
              rw [← hlen]; exact List.idxOf_lt_length_of_mem (hget_r b)
            have hidx : t.list.idxOf (t.list[r.list.idxOf b.1]'hi) = r.list.idxOf b.1 :=
              t.nodup.idxOf_getElem (r.list.idxOf b.1) hi
            simp only [hidx]
            exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hget_r b)) }
      let σ : Equiv.Perm (Fin n) := π.trans (extPerm τ).symm
      have hσ_acc : t.accepts σ := by
        unfold NormTerm.accepts
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hri : i < r.list.length := by rw [hlen]; exact hi
        have hrj : j < r.list.length := by rw [hlen]; exact hj
        have hmem_i : t.list[i] ∈ S := List.mem_toFinset.mpr (List.getElem_mem hi)
        have hmem_j : t.list[j] ∈ S := List.mem_toFinset.mpr (List.getElem_mem hj)
        have hti : extPerm τ t.list[i] = r.list[i]'hri := by
          rw [hext_mem τ _ hmem_i]
          simp only [τ, Equiv.coe_fn_mk, fS]
          congr 1
          exact t.nodup.idxOf_getElem i hi
        have htj : extPerm τ t.list[j] = r.list[j]'hrj := by
          rw [hext_mem τ _ hmem_j]
          simp only [τ, Equiv.coe_fn_mk, fS]
          congr 1
          exact t.nodup.idxOf_getElem j hj
        change π.symm (extPerm τ t.list[i]) < π.symm (extPerm τ t.list[j])
        rw [hti, htj]
        exact (List.pairwise_iff_getElem.mp (restrictOrder_accepts π S)) i j hri hrj hij
      refine ⟨(⟨σ, hσ_acc⟩, τ), ?_⟩
      apply Equiv.ext
      intro k
      simp [toFun, σ]
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hcard
  have hcard_acc : Fintype.card Acc =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t.accepts σ).card :=
    Fintype.card_subtype _
  have hcard_S : Fintype.card S = t.list.length := by
    rw [Fintype.card_coe, NormTerm.card_supp]
  rw [hcard_acc, hcard_S] at hcard
  exact hcard

/-- **Lemma 4.4 (`count`, `Main.tex:710-720`)**: Every normalized term `t` of support size `k`
satisfies `𝔼̃[t] = 1 / k!`. -/
theorem lem_count {n : ℕ} (t : NormTerm n) :
    lopPE n (termToMvPoly t.toTerm) = 1 / (t.list.length.factorial : ℝ) := by
  rw [lopPE_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval (bitPoint (orderToAssign σ)) (termToMvPoly t.toTerm)) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t.accepts σ).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eval_termToMvPoly]
    by_cases hacc : t.accepts σ
    · have ht := (t.eval_toTerm_orderToAssign_iff σ).mpr hacc
      simp [ht, hacc, bitVal]
    · have ht : t.toTerm.eval (orderToAssign σ) = false := by
        cases h : t.toTerm.eval (orderToAssign σ)
        · rfl
        · exact (hacc ((t.eval_toTerm_orderToAssign_iff σ).mp h)).elim
      simp [ht, hacc, bitVal]
  rw [hsum]
  have hcnt : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t.accepts σ).card : ℝ) *
      (t.list.length.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast card_accepts_mul_factorial t
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (t.list.length.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn_ne, hk_ne]
  linarith

/-- Express `lopPE n (dnfToMvPoly (normDNFToDNF N))` via over-counting minus rejected orders. -/
theorem lopPE_normDNF_eq_overcount {n : ℕ} (N : List (NormTerm n)) :
    lopPE n (dnfToMvPoly (normDNFToDNF N)) =
      ((∑ σ : Equiv.Perm (Fin n), if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0) -
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => normAccCount N σ = 0).card : ℝ)) /
        (n.factorial : ℝ) := by
  have hpoint : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly (normDNFToDNF N)) =
        (if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0) -
          (if normAccCount N σ = 0 then (1 : ℝ) else 0) := by
    intro σ
    rw [eval_normDNF_eq_count]
    rcases Nat.eq_zero_or_pos (normAccCount N σ) with h0 | hpos
    · simp [h0]
    · by_cases h1 : normAccCount N σ = 1
      · simp [h1]
      · have h2 : 2 ≤ normAccCount N σ := by omega
        have hne0 : normAccCount N σ ≠ 0 := by omega
        simp [h2, hne0]
  rw [lopPE_apply]
  congr 1
  rw [Finset.sum_congr rfl fun σ _ => hpoint σ, Finset.sum_sub_distrib, Finset.card_filter,
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

/-- **Lemma 4.5 (`prop:everythingForPE`, `Main.tex:723-749`)**: For a normalized DNF `N` of support
size `k`, with rejected set `R` and `S_i = {σ | normAccCount N σ = i}`:
1. `𝔼̃[N] ≥ 0 ↔ k! ≤ N.length`,
2. `𝔼̃[N] ≥ 0 ↔ |R| ≤ ∑_{i=2}^{|N|} (i - 1) |S_i|`. -/
theorem lem_everythingForPE {n : ℕ} (hn : 0 < n) (k : ℕ) (N : List (NormTerm n))
    (hN : IsNormalizedDNF n hn k N) :
    (0 ≤ lopPE n (dnfToMvPoly (normDNFToDNF N)) ↔ k.factorial ≤ N.length) ∧
    (0 ≤ lopPE n (dnfToMvPoly (normDNFToDNF N)) ↔
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => normAccCount N σ = 0).card ≤
        ∑ i ∈ Finset.Icc 2 N.length,
          (i - 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            normAccCount N σ = i).card) := by
  constructor
  · have hpe : lopPE n (dnfToMvPoly (normDNFToDNF N)) =
        (N.length : ℝ) / (k.factorial : ℝ) - 1 := by
      rw [dnfToMvPoly_eq, map_sub, lopPE_one]
      congr 1
      have haux : ∀ L : List (NormTerm n), (∀ t ∈ L, t.list.length = k) →
          lopPE n (juntaToMvPoly (normDNFToDNF L)) = (L.length : ℝ) / (k.factorial : ℝ) := by
        intro L hL
        induction L with
        | nil => simp [normDNFToDNF]
        | cons t L ih =>
          rw [normDNFToDNF_eq, List.map_cons, juntaToMvPoly_cons, map_add, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          rw [← normDNFToDNF_eq, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)),
            lem_count t, hL t List.mem_cons_self]
          ring
      exact haux N fun t ht => (hN t ht).2
    rw [hpe, sub_nonneg, one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    exact_mod_cast Iff.rfl
  · rw [lopPE_normDNF_eq_overcount, div_nonneg_iff]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hiff : (0 ≤ (∑ σ : Equiv.Perm (Fin n),
        if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0) -
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => normAccCount N σ = 0).card : ℝ) ∧
        0 ≤ (n.factorial : ℝ)) ∨
        ((∑ σ : Equiv.Perm (Fin n),
          if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0) -
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => normAccCount N σ = 0).card : ℝ) ≤ 0 ∧
          (n.factorial : ℝ) ≤ 0) ↔
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => normAccCount N σ = 0).card : ℝ) ≤
          ∑ σ : Equiv.Perm (Fin n),
            if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0 := by
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      · intro h
        exact Or.inl ⟨by linarith, hfac_pos.le⟩
    rw [hiff]
    have hfiber : (∑ σ : Equiv.Perm (Fin n),
        if 2 ≤ normAccCount N σ then (normAccCount N σ - 1 : ℝ) else 0) =
        ((∑ i ∈ Finset.Icc 2 N.length,
          (i - 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            normAccCount N σ = i).card : ℕ) : ℝ) := by
      have hle_len : ∀ σ : Equiv.Perm (Fin n), normAccCount N σ ≤ N.length := fun σ =>
        List.countP_le_length
      have hnat : (∑ σ : Equiv.Perm (Fin n),
          if 2 ≤ normAccCount N σ then normAccCount N σ - 1 else 0) =
          ∑ i ∈ Finset.Icc 2 N.length,
            (i - 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
              normAccCount N σ = i).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := normAccCount N)
          (t := Finset.range (N.length + 1))
          (fun σ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_len σ)))]
        have hsplit : (∑ i ∈ Finset.range (N.length + 1),
            ∑ σ ∈ Finset.univ.filter (fun σ => normAccCount N σ = i),
              (if 2 ≤ normAccCount N σ then normAccCount N σ - 1 else 0)) =
            ∑ i ∈ Finset.range (N.length + 1),
              (if 2 ≤ i then (i - 1) * (Finset.univ.filter fun σ => normAccCount N σ = i).card
              else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 2 ≤ i
          · simp only [hi, ↓reduceIte]
            have hsum_i : (∑ σ ∈ Finset.univ.filter (fun σ => normAccCount N σ = i),
                (if 2 ≤ normAccCount N σ then normAccCount N σ - 1 else 0)) =
                ∑ _σ ∈ Finset.univ.filter (fun σ => normAccCount N σ = i), (i - 1) :=
              Finset.sum_congr rfl fun σ hσ => by
                have hEq : normAccCount N σ = i := (Finset.mem_filter.mp hσ).2
                simp [hEq, hi]
            rw [hsum_i, Finset.sum_const, smul_eq_mul, mul_comm]
          · simp only [hi, ↓reduceIte]
            exact Finset.sum_eq_zero fun σ hσ => by
              have hEq : normAccCount N σ = i := (Finset.mem_filter.mp hσ).2
              simp [hEq, hi]
        rw [hsplit, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with h2
      · rw [Nat.cast_sub (by omega), Nat.cast_one]
      · simp
    rw [hfiber]
    exact_mod_cast Iff.rfl

end Papers.arxiv_2602_16810
