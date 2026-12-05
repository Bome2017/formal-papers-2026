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


public import Papers.arxiv_2602_16810.StrongAvoidUSA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of `StrongAvoid^{dt}` via `Σ₂-uSA` (Theorem 3.2)

This module formalizes **Theorem 3.2 (`thm:wRACharact`, `Main.tex:541-543`, [FlemingIM25])**:
a `Σ₂` search problem `R` admits a `polylog(n)`-complexity `Σ₂-uSA` refutation iff
`R ∈ StrongAvoid^{dt}`.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL DecisionTree MvPolynomial

/-! ### Monomial-Matching Reduction from `Σ₂-uSA` to `StrongAvoid` (Theorem 3.2 `→`) -/

section MonomialMatching

variable {V : Type*}

private def tPos [DecidableEq V] (t : Term V) : Finset V :=
  ((t.filter fun l => l.2).map Prod.fst).toFinset

private def tNeg [DecidableEq V] (t : Term V) : Finset V :=
  ((t.filter fun l => !l.2).map Prod.fst).toFinset

private theorem tPos_card_add_tNeg_card_le [DecidableEq V] (t : Term V) :
    (tPos t).card + (tNeg t).card ≤ t.length := by
  have h1 : (tPos t).card ≤ (t.filter fun l => l.2).length :=
    (List.toFinset_card_le _).trans (by simp)
  have h2 : (tNeg t).card ≤ (t.filter fun l => !l.2).length :=
    (List.toFinset_card_le _).trans (by simp)
  have hsplit : (t.filter fun l => l.2).length + (t.filter fun l => !l.2).length = t.length := by
    clear h1 h2
    induction t with
    | nil => simp
    | cons l t ih => cases hl : l.2 <;> simp [hl] <;> omega
  omega

private theorem term_eval_eq_true_iff_tPos_tNeg [DecidableEq V] (t : Term V) (x : V → Bool) :
    t.eval x = true ↔ (∀ v ∈ tPos t, x v = true) ∧ (∀ v ∈ tNeg t, x v = false) := by
  rw [Term.eval_eq_true_iff]
  simp only [tPos, tNeg, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro v ⟨⟨w, b⟩, ⟨hmem, hb⟩, rfl⟩
      have hwb : x w = b := h (w, b) hmem
      exact hwb.trans hb
    · rintro v ⟨⟨w, b⟩, ⟨hmem, hb⟩, rfl⟩
      have hwb : x w = b := h (w, b) hmem
      exact hwb.trans hb
  · rintro ⟨hP, hN⟩ ⟨v, b⟩ hmem
    cases b with
    | true =>
      have hv := hP v ⟨(v, true), ⟨hmem, rfl⟩, rfl⟩
      simp [hv]
    | false =>
      have hv := hN v ⟨(v, false), ⟨hmem, rfl⟩, rfl⟩
      simp [hv]

private theorem term_eval_eq_false_of_not_disjoint [DecidableEq V] (t : Term V)
    (hnd : ¬ Disjoint (tPos t) (tNeg t)) (x : V → Bool) :
    t.eval x = false := by
  cases h : t.eval x
  · rfl
  · exfalso
    obtain ⟨hP, hN⟩ := (term_eval_eq_true_iff_tPos_tNeg t x).mp h
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvP, hvN⟩ := hnd
    have h1 := hP v hvP
    have h2 := hN v hvN
    rw [h1] at h2
    exact Bool.false_ne_true h2.symm

private theorem prod_one_sub_eq_sum_powerset (S : Finset V) (f : V → ℝ) :
    ∏ v ∈ S, (1 - f v) = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∏ v ∈ A, f v := by
  classical
  have h1 : ∏ v ∈ S, (1 - f v) = ∏ v ∈ S, (-f v + 1) :=
    Finset.prod_congr rfl fun v _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private theorem bitVal_term_eq_sum_powerset [DecidableEq V] (t : Term V)
    (hdisj : Disjoint (tPos t) (tNeg t)) (x : V → Bool) :
    bitVal ℝ (t.eval x) =
      ∑ A ∈ (tNeg t).powerset, (-1 : ℝ) ^ A.card * ∏ v ∈ tPos t ∪ A, bitPoint (R := ℝ) x v := by
  have hprod : bitVal ℝ (t.eval x) =
      (∏ v ∈ tPos t, bitPoint (R := ℝ) x v) * (∏ v ∈ tNeg t, (1 - bitPoint (R := ℝ) x v)) := by
    cases h : t.eval x with
    | true =>
      obtain ⟨hP, hN⟩ := (term_eval_eq_true_iff_tPos_tNeg t x).mp h
      have hp1 : ∏ v ∈ tPos t, bitPoint (R := ℝ) x v = 1 :=
        Finset.prod_eq_one fun v hv => by simp [bitPoint, bitVal, hP v hv]
      have hp2 : ∏ v ∈ tNeg t, (1 - bitPoint (R := ℝ) x v) = 1 :=
        Finset.prod_eq_one fun v hv => by simp [bitPoint, bitVal, hN v hv]
      rw [hp1, hp2, mul_one]
      rfl
    | false =>
      have hnot : ¬ ((∀ v ∈ tPos t, x v = true) ∧ (∀ v ∈ tNeg t, x v = false)) := by
        intro hPN
        have ht := (term_eval_eq_true_iff_tPos_tNeg t x).mpr hPN
        rw [h] at ht
        exact Bool.false_ne_true ht
      rw [not_and_or] at hnot
      change (0 : ℝ) =
        (∏ v ∈ tPos t, bitPoint (R := ℝ) x v) * (∏ v ∈ tNeg t, (1 - bitPoint (R := ℝ) x v))
      rcases hnot with hP | hN
      · push Not at hP
        obtain ⟨v, hv, hxv⟩ := hP
        have hxf : x v = false := by cases hx : x v <;> simp_all
        have h0 : ∏ w ∈ tPos t, bitPoint (R := ℝ) x w = 0 :=
          Finset.prod_eq_zero hv (by simp [bitPoint, bitVal, hxf])
        rw [h0, zero_mul]
      · push Not at hN
        obtain ⟨v, hv, hxv⟩ := hN
        have hxt : x v = true := by cases hx : x v <;> simp_all
        have h0 : ∏ w ∈ tNeg t, (1 - bitPoint (R := ℝ) x w) = 0 :=
          Finset.prod_eq_zero hv (by simp [bitPoint, bitVal, hxt])
        rw [h0, mul_zero]
  rw [hprod, prod_one_sub_eq_sum_powerset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hdisjA : Disjoint (tPos t) A := hdisj.mono_right (Finset.mem_powerset.mp hA)
  rw [Finset.prod_union hdisjA]
  ring

private def flipMem [DecidableEq V] (A : Finset V) (v : V) : Finset V :=
  if v ∈ A then A.erase v else insert v A

private theorem flipMem_subset [DecidableEq V] {A S : Finset V} {v : V}
    (hAS : A ⊆ S) (hv : v ∈ S) : flipMem A v ⊆ S := by
  unfold flipMem
  split_ifs
  · exact (Finset.erase_subset v A).trans hAS
  · exact Finset.insert_subset_iff.mpr ⟨hv, hAS⟩

private theorem flipMem_flipMem [DecidableEq V] (A : Finset V) (v : V) :
    flipMem (flipMem A v) v = A := by
  unfold flipMem
  by_cases hv : v ∈ A
  · simp [hv]
  · simp [hv]

private theorem flipMem_card_mod_two [DecidableEq V] (A : Finset V) (v : V) :
    (flipMem A v).card % 2 = 1 - A.card % 2 := by
  unfold flipMem
  by_cases hv : v ∈ A
  · simp only [hv, ↓reduceIte, Finset.card_erase_of_mem hv]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  · simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hv]
    omega

private theorem mem_flipMem_subset_insert [DecidableEq V] (A : Finset V) (v : V) :
    flipMem A v ⊆ insert v A := by
  unfold flipMem
  split_ifs
  · exact (Finset.erase_subset v A).trans (Finset.subset_insert v A)
  · exact Finset.Subset.refl _

private noncomputable def monIdx [Fintype V] [DecidableEq V] (S : Finset V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v ∈ S then 1 else 0

private theorem monIdx_apply [Fintype V] [DecidableEq V] (S : Finset V) (v : V) :
    monIdx S v = if v ∈ S then 1 else 0 := by
  simp [monIdx]

private theorem monIdx_injective [Fintype V] [DecidableEq V] :
    Function.Injective (monIdx (V := V)) := by
  intro S₁ S₂ h
  ext v
  have hv := congrArg (fun f : V →₀ ℕ => f v) h
  simp only [monIdx_apply] at hv
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;> simp_all

private theorem prod_X_eq_monomial_monIdx [Fintype V] [DecidableEq V] (S : Finset V) :
    ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V ℝ) = MvPolynomial.monomial (monIdx S) 1 := by
  induction S using Finset.induction with
  | empty =>
    have h0 : monIdx (∅ : Finset V) = 0 := by ext v; simp [monIdx_apply]
    simp [h0]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun m => MvPolynomial.monomial m (1 : ℝ)) ?_
    ext v
    simp only [Finsupp.add_apply, Finsupp.single_apply, monIdx_apply, Finset.mem_insert]
    by_cases hva : a = v
    · subst hva; simp [ha]
    · simp [hva, Ne.symm hva]

private theorem monomial_monIdx_mem_restrictDegree [Fintype V] [DecidableEq V]
    (S : Finset V) (c : ℝ) :
    MvPolynomial.monomial (monIdx S) c ∈ MvPolynomial.restrictDegree V ℝ 1 := by
  rw [MvPolynomial.mem_restrictDegree]
  intro m hm i
  have hmeq : m = monIdx S := by
    have := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_monomial] at this
    by_contra hne
    have hne' : monIdx S ≠ m := Ne.symm hne
    simp only [hne', ↓reduceIte] at this
    exact this rfl
  rw [hmeq, monIdx_apply]
  split_ifs <;> omega

private theorem list_sum_filter_consistent [DecidableEq V] {α : Type*} (L : List (α × Term V))
    (x : V → Bool) :
    ((L.filter fun e => decide (Disjoint (tPos e.2) (tNeg e.2))).map
      fun e => bitVal ℝ (e.2.eval x)).sum =
      (L.map fun e => bitVal ℝ (e.2.eval x)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases hd : Disjoint (tPos e.2) (tNeg e.2)
    · simp [hd, ih]
    · have hf := term_eval_eq_false_of_not_disjoint e.2 hd x
      rw [List.filter_cons]
      simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        hf]
      have h0 : bitVal ℝ false = 0 := rfl
      rw [h0, zero_add]
      exact ih

private theorem term_eval_append (t₁ t₂ : Term V) (x : V → Bool) :
    (t₁ ++ t₂).eval x = (t₁.eval x && t₂.eval x) := by
  simp [Term.eval]

private theorem list_sum_map_get {α : Type*} (L : List α) (g : α → ℝ) :
    (∑ k : Fin L.length, g (L.get k)) = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ, List.get_eq_getElem]

private theorem list_sum_map_finRange {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin n → M) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (g 0 + ·) (ih (g ∘ Fin.succ))

private theorem sum_subtype_subset_eq_sum_powerset [Fintype V] [DecidableEq V] (S : Finset V)
    (g : Finset V → ℝ) :
    (∑ A : { A : Finset V // A ⊆ S }, g A.1) = ∑ A ∈ S.powerset, g A := by
  let e : { A : Finset V // A ⊆ S } ≃ ↥S.powerset :=
    { toFun := fun A => ⟨A.1, Finset.mem_powerset.mpr A.2⟩
      invFun := fun A => ⟨A.1, Finset.mem_powerset.mp A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.sum_equiv e (fun A => g A.1) (fun A => g A.1) fun _ => rfl).trans
    (Finset.sum_coe_sort S.powerset g)

private theorem card_subtype_subset [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card { A : Finset V // A ⊆ S } = 2 ^ S.card := by
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  let e : { A : Finset V // A ⊆ S } ≃ ↥S.powerset :=
    { toFun := fun A => ⟨A.1, Finset.mem_powerset.mpr A.2⟩
      invFun := fun A => ⟨A.1, Finset.mem_powerset.mp A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

private theorem sum_ite_eq_card_subtype {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (p : α → Bool) (b : β) (v : Bool) :
    (∑ e : α, if f e = b ∧ p e = v then (1 : ℝ) else 0) =
      (Fintype.card { u : { e : α // p e = v } // f u.1 = b } : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun (u : { e : α // p e = v }) _ => u.1)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, u.2⟩)
    (fun u₁ _ u₂ _ h => Subtype.ext h) (fun e he => ?_)
  obtain ⟨hb, hp⟩ := (Finset.mem_filter.mp he).2
  exact ⟨⟨e, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩

/-- Instance-level reduction from any `Σ₂-uSA` refutation `P` of `I.toFormula` to a
`StrongAvoidInstance m` formulation of depth at most `P.deg` and size `m + 2 ≤ P.size * 2^P.deg + 1`
(the `(→)` direction of Theorem 3.2, `Main.tex:541-543`). -/
private theorem sigma2USA_to_strongAvoid_inst (I : Sigma2SearchInstance)
    (P : Sigma2USARefutation I.toFormula) :
    ∃ m : ℕ, ∃ red : Formulation I.toQuerySearch (StrongAvoidInstance m).toQuerySearch,
      m + 1 ≤ P.size * 2 ^ P.deg ∧ red.depth ≤ P.deg := by
  let F' := P.weakening
  let Q := P.refutation
  let d := Q.deg
  have hQdeg := (Q.deg_le_iff d).mp le_rfl
  -- Choose a witness output `outOf i : I.Out` weakened by `F'.get i`, plus a fallback `o0 : I.Out`.
  have hex_out : ∀ i : Fin F'.length, ∃ o : I.Out, IsWeakening (I.axiomDNF o) (F'.get i) := by
    intro i
    obtain ⟨D, hD, hW⟩ := P.isWeakening (F'.get i) (List.get_mem F' i)
    rw [Sigma2SearchInstance.mem_toFormula_iff] at hD
    obtain ⟨o, rfl⟩ := hD
    exact ⟨o, hW⟩
  choose outOf houtOf using hex_out
  obtain ⟨o0, _⟩ := I.total (fun _ => false)
  -- Build tagged lists of positive-side and negative-side conjuncts from `Q.eq_neg_one`.
  let prodTerms : List (Option (Fin F'.length × ℕ) × Term I.Var) :=
    (List.finRange F'.length).flatMap fun i =>
      (F'.get i).flatMap fun t =>
        (List.finRange (Q.juntas i).length).map fun sIdx =>
          (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx)
  let extraTerms : List (Option (Fin F'.length × ℕ) × Term I.Var) :=
    Q.extra.map fun r => (none, r)
  let posTerms : List (Option (Fin F'.length × ℕ) × Term I.Var) :=
    (none, []) :: (prodTerms ++ extraTerms)
  let negTerms : List ((Fin F'.length × ℕ) × Term I.Var) :=
    (List.finRange F'.length).flatMap fun i =>
      (List.finRange (Q.juntas i).length).map fun sIdx =>
        ((i, sIdx.1), (Q.juntas i).get sIdx)
  let isCons : Term I.Var → Bool := fun t => decide (Disjoint (tPos t) (tNeg t))
  let posC := posTerms.filter fun e => isCons e.2
  let negC := negTerms.filter fun e => isCons e.2
  have hcons_nil : isCons ([] : Term I.Var) = true := by simp [isCons, tPos, tNeg]
  have hposC_eq : posC = (none, []) :: (prodTerms ++ extraTerms).filter fun e => isCons e.2 := by
    simp [posC, posTerms, hcons_nil]
  have hposC_pos : 0 < posC.length := by rw [hposC_eq]; simp
  have hposC_zero : posC.get ⟨0, hposC_pos⟩ = (none, []) := by
    rw [List.get_eq_getElem]
    simp [hposC_eq]
  -- Length bound: `posC.length + negC.length ≤ Q.size`.
  have hlen_prod : prodTerms.length =
      ∑ i : Fin F'.length, (F'.get i).length * (Q.juntas i).length := by
    have h1 : ∀ (L : List (Fin F'.length)),
        (L.flatMap fun i => (F'.get i).flatMap fun t =>
          (List.finRange (Q.juntas i).length).map fun sIdx =>
            (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx)).length =
          (L.map fun i => (F'.get i).length * (Q.juntas i).length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i L ih =>
        rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
        congr 1
        have h2 : ∀ (M : List (Term I.Var)),
            (M.flatMap fun t => (List.finRange (Q.juntas i).length).map fun sIdx =>
              (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx)).length =
              M.length * (Q.juntas i).length := by
          intro M
          induction M with
          | nil => simp
          | cons t M ihM =>
            rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
              List.length_cons, ihM]
            ring
        exact h2 (F'.get i)
    rw [h1]
    exact list_sum_map_finRange _
  have hlen_neg : negTerms.length = ∑ i : Fin F'.length, (Q.juntas i).length := by
    have h1 : ∀ (L : List (Fin F'.length)),
        (L.flatMap fun i => (List.finRange (Q.juntas i).length).map fun sIdx =>
          ((i, sIdx.1), (Q.juntas i).get sIdx)).length =
          (L.map fun i => (Q.juntas i).length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i L ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          List.map_cons, List.sum_cons, ih]
    rw [h1]
    exact list_sum_map_finRange _
  have hlen_total : posC.length + negC.length ≤ Q.size := by
    have h1 : posC.length ≤ posTerms.length := List.length_filter_le _ _
    have h2 : negC.length ≤ negTerms.length := List.length_filter_le _ _
    have hpos_len : posTerms.length = 1 + prodTerms.length + Q.extra.length := by
      simp [posTerms, extraTerms, List.length_append]; omega
    have hQsz : Q.size =
        (∑ i : Fin F'.length, ((F'.get i).length + 1) * (Q.juntas i).length) +
          Q.extra.length + 1 := rfl
    have hsum_eq : (∑ i : Fin F'.length, ((F'.get i).length + 1) * (Q.juntas i).length) =
        (∑ i : Fin F'.length, (F'.get i).length * (Q.juntas i).length) +
          ∑ i : Fin F'.length, (Q.juntas i).length := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    omega
  -- Degree bound for every term in `posC` and `negC`.
  have hdeg_pos : ∀ k : Fin posC.length, (posC.get k).2.length ≤ d := by
    intro k
    have hmem : posC.get k ∈ posTerms := (List.mem_filter.mp (List.get_mem posC k)).1
    simp only [posTerms, List.mem_cons, List.mem_append] at hmem
    rcases hmem with h0 | hprod | hextra
    · rw [h0]; simp
    · simp only [prodTerms, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hprod
      obtain ⟨i, t, htF, sIdx, hEq⟩ := hprod
      rw [← hEq, List.length_append]
      have ht_le : t.length ≤ termsDeg (P.weakening.get i) := length_le_termsDeg htF
      have hs_le := hQdeg.1 i ((Q.juntas i).get sIdx) (List.get_mem _ sIdx)
      omega
    · simp only [extraTerms, List.mem_map] at hextra
      obtain ⟨r, hr, hEq⟩ := hextra
      rw [← hEq]
      exact hQdeg.2 r hr
  have hdeg_neg : ∀ k : Fin negC.length, (negC.get k).2.length ≤ d := by
    intro k
    have hmem : negC.get k ∈ negTerms := (List.mem_filter.mp (List.get_mem negC k)).1
    simp only [negTerms, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨i, sIdx, hEq⟩ := hmem
    rw [← hEq]
    dsimp only
    have hs_le := hQdeg.1 i ((Q.juntas i).get sIdx) (List.get_mem _ sIdx)
    omega
  -- Uniqueness of `(i, sIdx.1)` tags in `negC`.
  have hnegC_nodup : (negC.map Prod.fst).Nodup := by
    refine (List.filter_sublist.map Prod.fst).nodup ?_
    have hmap : negTerms.map Prod.fst =
        (List.finRange F'.length).flatMap fun i =>
          (List.finRange (Q.juntas i).length).map fun sIdx => (i, sIdx.1) := by
      simp [negTerms, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange _).map fun a b h => Fin.ext (Prod.mk.inj h).2, ?_⟩
    refine (List.nodup_finRange _).imp fun {i₁ i₂} hne p hp₁ hp₂ => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  -- Boolean evaluation identity: `∑ posC - ∑ negC = 0` at every `x : I.Var → Bool`.
  have heval_zero : ∀ x : I.Var → Bool,
      (∑ k : Fin posC.length, bitVal ℝ ((posC.get k).2.eval x)) -
        (∑ k : Fin negC.length, bitVal ℝ ((negC.get k).2.eval x)) = 0 := by
    intro x
    rw [list_sum_map_get posC (fun e => bitVal ℝ (e.2.eval x)),
      list_sum_map_get negC (fun e => bitVal ℝ (e.2.eval x)),
      list_sum_filter_consistent, list_sum_filter_consistent]
    have hQeq := Q.eq_neg_one x
    simp only [map_add, map_sum, map_mul, eval_dnfToMvPoly, eval_juntaToMvPoly, map_neg,
      map_one] at hQeq
    have hprod_sum : (prodTerms.map fun e => bitVal ℝ (e.2.eval x)).sum =
        ∑ i : Fin F'.length,
          ((F'.get i).map fun t => bitVal ℝ (t.eval x)).sum *
            ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum := by
      have h1 : ∀ (L : List (Fin F'.length)),
          ((L.flatMap fun i => (F'.get i).flatMap fun t =>
            (List.finRange (Q.juntas i).length).map fun sIdx =>
              (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx)).map
                fun e => bitVal ℝ (e.2.eval x)).sum =
            (L.map fun i => ((F'.get i).map fun t => bitVal ℝ (t.eval x)).sum *
              ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum).sum := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
          congr 1
          have h2 : ∀ (M : List (Term I.Var)),
              ((M.flatMap fun t => (List.finRange (Q.juntas i).length).map fun sIdx =>
                (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx)).map
                  fun e => bitVal ℝ (e.2.eval x)).sum =
                (M.map fun t => bitVal ℝ (t.eval x)).sum *
                  ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum := by
            intro M
            induction M with
            | nil => simp
            | cons t M ihM =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                add_mul, ihM]
              congr 1
              rw [List.map_map]
              have h3 : ((List.finRange (Q.juntas i).length).map
                  ((fun e : Option (Fin F'.length × ℕ) × Term I.Var => bitVal ℝ (e.2.eval x)) ∘
                    fun sIdx => (some (i, sIdx.1), t ++ (Q.juntas i).get sIdx))).sum =
                  bitVal ℝ (t.eval x) *
                    (∑ sIdx : Fin (Q.juntas i).length,
                      bitVal ℝ (((Q.juntas i).get sIdx).eval x)) := by
                rw [Finset.mul_sum, list_sum_map_finRange]
                refine Finset.sum_congr rfl fun sIdx _ => ?_
                simp only [Function.comp_apply, term_eval_append]
                cases t.eval x <;> cases ((Q.juntas i).get sIdx).eval x <;> simp [bitVal]
              rw [h3, list_sum_map_get (Q.juntas i) (fun s => bitVal ℝ (s.eval x))]
          exact h2 (F'.get i)
      rw [h1]
      exact list_sum_map_finRange _
    have hneg_sum : (negTerms.map fun e => bitVal ℝ (e.2.eval x)).sum =
        ∑ i : Fin F'.length, ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum := by
      have h1 : ∀ (L : List (Fin F'.length)),
          ((L.flatMap fun i => (List.finRange (Q.juntas i).length).map fun sIdx =>
            ((i, sIdx.1), (Q.juntas i).get sIdx)).map fun e => bitVal ℝ (e.2.eval x)).sum =
            (L.map fun i => ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum).sum := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
          congr 1
          rw [List.map_map, list_sum_map_finRange,
            ← list_sum_map_get (Q.juntas i) (fun s => bitVal ℝ (s.eval x))]
          rfl
      rw [h1]
      exact list_sum_map_finRange _
    have hextra_sum : (extraTerms.map fun e => bitVal ℝ (e.2.eval x)).sum =
        (Q.extra.map fun r => bitVal ℝ (r.eval x)).sum := by
      simp [extraTerms, List.map_map, Function.comp_def]
    have hpos_sum : (posTerms.map fun e => bitVal ℝ (e.2.eval x)).sum =
        1 + (prodTerms.map fun e => bitVal ℝ (e.2.eval x)).sum +
          (extraTerms.map fun e => bitVal ℝ (e.2.eval x)).sum := by
      simp [posTerms, List.map_cons, List.map_append, List.sum_cons, List.sum_append, bitVal,
        add_assoc]
    rw [hpos_sum, hprod_sum, hextra_sum, hneg_sum]
    have hsplit : (∑ i : Fin F'.length,
        (((F'.get i).map fun t => bitVal ℝ (t.eval x)).sum - 1) *
          ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum) =
        (∑ i : Fin F'.length, ((F'.get i).map fun t => bitVal ℝ (t.eval x)).sum *
          ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum) -
        ∑ i : Fin F'.length, ((Q.juntas i).map fun s => bitVal ℝ (s.eval x)).sum := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Construct the signed monomial set `AllEntry` and split into `M_pos` and `M_neg`.
  let AllEntry :=
    (Σ k : Fin posC.length, { A : Finset I.Var // A ⊆ tNeg (posC.get k).2 }) ⊕
    (Σ k : Fin negC.length, { A : Finset I.Var // A ⊆ tNeg (negC.get k).2 })
  let isPos : AllEntry → Bool
    | Sum.inl ⟨_, A⟩ => decide (A.1.card % 2 = 0)
    | Sum.inr ⟨_, A⟩ => decide (A.1.card % 2 = 1)
  let mon : AllEntry → Finset I.Var
    | Sum.inl ⟨k, A⟩ => tPos (posC.get k).2 ∪ A.1
    | Sum.inr ⟨k, A⟩ => tPos (negC.get k).2 ∪ A.1
  let entryTerm : AllEntry → Term I.Var
    | Sum.inl ⟨k, _⟩ => (posC.get k).2
    | Sum.inr ⟨k, _⟩ => (negC.get k).2
  let M_pos := { e : AllEntry // isPos e = true }
  let M_neg := { e : AllEntry // isPos e = false }
  -- Multilinear expansion polynomial vanishes on `{0, 1}^V`, hence is identically `0`.
  let P_ml : MvPolynomial I.Var ℝ :=
    ∑ e : AllEntry, MvPolynomial.monomial (monIdx (mon e)) (if isPos e then (1 : ℝ) else -1)
  have hP_ml_deg : P_ml ∈ MvPolynomial.restrictDegree I.Var ℝ 1 :=
    Submodule.sum_mem _ fun e _ => monomial_monIdx_mem_restrictDegree _ _
  have hP_ml_eval : ∀ x : I.Var → Bool, MvPolynomial.eval (bitPoint x) P_ml = 0 := by
    intro x
    dsimp only [P_ml]
    rw [map_sum]
    change (∑ e : (Σ k : Fin posC.length, { A : Finset I.Var // A ⊆ tNeg (posC.get k).2 }) ⊕
        (Σ k : Fin negC.length, { A : Finset I.Var // A ⊆ tNeg (negC.get k).2 }),
        MvPolynomial.eval (bitPoint x)
          (MvPolynomial.monomial (monIdx (mon e)) (if isPos e then (1 : ℝ) else -1))) = 0
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    have hmon_ev : ∀ (S : Finset I.Var) (c : ℝ),
        MvPolynomial.eval (bitPoint x) (MvPolynomial.monomial (monIdx S) c) =
          c * ∏ v ∈ S, bitPoint (R := ℝ) x v := fun S c => by
      have hC : MvPolynomial.monomial (monIdx S) c =
          MvPolynomial.C c * MvPolynomial.monomial (monIdx S) 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hC, map_mul, eval_C, ← prod_X_eq_monomial_monIdx, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun v _ => by simp
    have hL : (∑ k : Fin posC.length,
        ∑ A : { A : Finset I.Var // A ⊆ tNeg (posC.get k).2 },
          MvPolynomial.eval (bitPoint x)
            (MvPolynomial.monomial (monIdx (mon (Sum.inl ⟨k, A⟩)))
              (if isPos (Sum.inl ⟨k, A⟩) then (1 : ℝ) else -1))) =
        ∑ k : Fin posC.length, bitVal ℝ ((posC.get k).2.eval x) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdisj : Disjoint (tPos (posC.get k).2) (tNeg (posC.get k).2) := by
        have := (List.mem_filter.mp (List.get_mem posC k)).2
        simpa [isCons] using this
      rw [bitVal_term_eq_sum_powerset _ hdisj x, ← sum_subtype_subset_eq_sum_powerset]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hmon_ev]
      dsimp only [mon, isPos]
      have hsign : (if decide (A.1.card % 2 = 0) then (1 : ℝ) else -1) = (-1 : ℝ) ^ A.1.card := by
        rcases Nat.even_or_odd A.1.card with he | ho
        · have hmod : A.1.card % 2 = 0 := Nat.even_iff.mp he
          rw [he.neg_one_pow, hmod]; simp
        · have hmod : A.1.card % 2 = 1 := Nat.odd_iff.mp ho
          rw [ho.neg_one_pow, hmod]; simp
      rw [hsign]
    have hR : (∑ k : Fin negC.length,
        ∑ A : { A : Finset I.Var // A ⊆ tNeg (negC.get k).2 },
          MvPolynomial.eval (bitPoint x)
            (MvPolynomial.monomial (monIdx (mon (Sum.inr ⟨k, A⟩)))
              (if isPos (Sum.inr ⟨k, A⟩) then (1 : ℝ) else -1))) =
        - ∑ k : Fin negC.length, bitVal ℝ ((negC.get k).2.eval x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdisj : Disjoint (tPos (negC.get k).2) (tNeg (negC.get k).2) := by
        have := (List.mem_filter.mp (List.get_mem negC k)).2
        simpa [isCons] using this
      rw [bitVal_term_eq_sum_powerset _ hdisj x, ← Finset.sum_neg_distrib,
        ← sum_subtype_subset_eq_sum_powerset]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hmon_ev]
      dsimp only [mon, isPos]
      have hsign : (if decide (A.1.card % 2 = 1) then (1 : ℝ) else -1) =
          - ((-1 : ℝ) ^ A.1.card) := by
        rcases Nat.even_or_odd A.1.card with he | ho
        · have hmod : A.1.card % 2 = 0 := Nat.even_iff.mp he
          rw [he.neg_one_pow, hmod]; simp
        · have hmod : A.1.card % 2 = 1 := Nat.odd_iff.mp ho
          rw [ho.neg_one_pow, hmod]; simp
      rw [hsign, neg_mul]
    rw [hL, hR]
    linarith [heval_zero x]
  have hP_ml_zero : P_ml = 0 := multilinear_eq_zero_of_eval_eq_zero hP_ml_deg hP_ml_eval
  -- Matching cardinality per monomial `S` gives a monomial-preserving `σ : M_pos ≃ M_neg`.
  have hcard_mon : ∀ S : Finset I.Var,
      Fintype.card { u : M_pos // mon u.1 = S } = Fintype.card { v : M_neg // mon v.1 = S } := by
    intro S
    have hcoeff : P_ml.coeff (monIdx S) = 0 := by simp [hP_ml_zero]
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ e : AllEntry,
        (MvPolynomial.monomial (monIdx (mon e)) (if isPos e then (1 : ℝ) else -1)).coeff
            (monIdx S) =
          (if mon e = S ∧ isPos e = true then (1 : ℝ) else 0) -
            (if mon e = S ∧ isPos e = false then (1 : ℝ) else 0) := by
      intro e
      rw [MvPolynomial.coeff_monomial]
      by_cases hm : mon e = S
      · have hmi : monIdx (mon e) = monIdx S := congrArg monIdx hm
        simp only [hmi, ↓reduceIte]
        cases hp : isPos e <;> simp [hm]
      · have hmi : monIdx (mon e) ≠ monIdx S := fun h => hm (monIdx_injective h)
        simp [hm, hmi]
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib,
      sum_ite_eq_card_subtype mon isPos S true,
      sum_ite_eq_card_subtype mon isPos S false] at hcoeff
    exact_mod_cast sub_eq_zero.mp hcoeff
  let fibEquiv (S : Finset I.Var) :
      { u : M_pos // mon u.1 = S } ≃ { v : M_neg // mon v.1 = S } :=
    Fintype.equivOfCardEq (hcard_mon S)
  let σ : M_pos ≃ M_neg :=
    (Equiv.sigmaFiberEquiv (fun u : M_pos => mon u.1)).symm.trans
      ((Equiv.sigmaCongrRight fibEquiv).trans
        (Equiv.sigmaFiberEquiv (fun v : M_neg => mon v.1)))
  have hσ_mon : ∀ u : M_pos, mon (σ u).1 = mon u.1 := fun u =>
    (fibEquiv (mon u.1) ⟨u, rfl⟩).2
  -- Distinguished element `star ∈ M_pos` corresponding to the constant term `1`.
  let star : M_pos := ⟨Sum.inl ⟨⟨0, hposC_pos⟩, ⟨∅, Finset.empty_subset _⟩⟩, by simp [isPos]⟩
  have hstar_mon : mon star.1 = ∅ := by
    dsimp only [star, mon]
    rw [hposC_zero]
    simp [tPos]
  have hstar_neg : tNeg (entryTerm star.1) = ∅ := by
    dsimp only [star, entryTerm]
    rw [hposC_zero]
    simp [tNeg]
  -- Define the flip involution on `AllEntry` at a variable `v ∈ tNeg (entryTerm e)`.
  let flipEntry (e : AllEntry) (v : I.Var) (hv : v ∈ tNeg (entryTerm e)) : AllEntry :=
    match e, hv with
    | Sum.inl ⟨k, A⟩, hv => Sum.inl ⟨k, ⟨flipMem A.1 v, flipMem_subset A.2 hv⟩⟩
    | Sum.inr ⟨k, A⟩, hv => Sum.inr ⟨k, ⟨flipMem A.1 v, flipMem_subset A.2 hv⟩⟩
  have hflip_term : ∀ e v hv, entryTerm (flipEntry e v hv) = entryTerm e := by
    rintro (⟨k, A⟩ | ⟨k, A⟩) v hv <;> rfl
  have hflip_isPos : ∀ e v hv, isPos (flipEntry e v hv) = !isPos e := by
    rintro (⟨k, A⟩ | ⟨k, A⟩) v hv
    · dsimp only [flipEntry, isPos]
      have hm := flipMem_card_mod_two A.1 v
      have hlt : A.1.card % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases A.1.card % 2 <;> simp [hm]
    · dsimp only [flipEntry, isPos]
      have hm := flipMem_card_mod_two A.1 v
      have hlt : A.1.card % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases A.1.card % 2 <;> simp [hm]
  have hflip_eq : ∀ (e : AllEntry) (v₁ v₂ : I.Var) (h₁ : v₁ ∈ tNeg (entryTerm e))
      (h₂ : v₂ ∈ tNeg (entryTerm e)), v₁ = v₂ → flipEntry e v₁ h₁ = flipEntry e v₂ h₂ := by
    rintro e v _ h₁ h₂ rfl
    rfl
  have hflip_invol : ∀ e v hv,
      flipEntry (flipEntry e v hv) v (by rwa [hflip_term]) = e := by
    rintro (⟨k, A⟩ | ⟨k, A⟩) v hv
    · exact congrArg (fun (X : { S // S ⊆ tNeg (posC.get k).2 }) =>
        (Sum.inl ⟨k, X⟩ : AllEntry)) (Subtype.ext (flipMem_flipMem A.1 v))
    · exact congrArg (fun (X : { S // S ⊆ tNeg (negC.get k).2 }) =>
        (Sum.inr ⟨k, X⟩ : AllEntry)) (Subtype.ext (flipMem_flipMem A.1 v))
  have hflip_mon : ∀ e v hv, mon (flipEntry e v hv) ⊆ insert v (mon e) := by
    rintro (⟨k, A⟩ | ⟨k, A⟩) v hv
    · dsimp only [flipEntry, mon]
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
      · rcases Finset.mem_insert.mp (mem_flipMem_subset_insert A.1 v h2) with rfl | hA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)
    · dsimp only [flipEntry, mon]
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
      · rcases Finset.mem_insert.mp (mem_flipMem_subset_insert A.1 v h2) with rfl | hA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)
  -- Fixed linear order on `I.Var` via `Fintype.equivFin I.Var` to pick the least bad negative var.
  let eV : I.Var ≃ Fin (Fintype.card I.Var) := Fintype.equivFin I.Var
  let pickMinBad (S : Finset I.Var) (x : I.Var → Bool)
      (h : ∃ v ∈ S, x v = true) : { v : I.Var // v ∈ S ∧ x v = true } :=
    let B := (S.filter fun v => x v = true).image eV
    have hB : B.Nonempty := by
      obtain ⟨v, hvS, hvx⟩ := h
      exact ⟨eV v, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hvx⟩, rfl⟩⟩
    let m := B.min' hB
    have hm : m ∈ B := Finset.min'_mem B hB
    ⟨eV.symm m, by
      obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hm
      have hv_eq : eV.symm m = v := by rw [← hveq, Equiv.symm_apply_apply]
      rw [hv_eq]
      exact (Finset.mem_filter.mp hv).elim And.intro⟩
  -- Define `evalU u x : M_neg` depending only on `x` on `tPos ∪ tNeg` of `entryTerm u.1`.
  let evalU (u : M_pos) (x : I.Var → Bool) : M_neg :=
    if _h1 : ∃ v ∈ mon u.1, x v = false then
      σ u
    else if h2 : ∃ v ∈ tNeg (entryTerm u.1), x v = true then
      let vstar := pickMinBad (tNeg (entryTerm u.1)) x h2
      ⟨flipEntry u.1 vstar.1 vstar.2.1, by rw [hflip_isPos, u.2]; rfl⟩
    else
      match u.1 with
      | Sum.inl ⟨k, _⟩ =>
        match (posC.get k).1 with
        | some tag =>
          if htag : ∃ k' : Fin negC.length, (negC.get k').1 = tag then
            ⟨Sum.inr ⟨Classical.choose htag, ⟨∅, Finset.empty_subset _⟩⟩, by simp [isPos]⟩
          else σ u
        | none => σ u
      | Sum.inr _ => σ u
  -- Locality: `evalU u x` depends only on `x` on `tPos (entryTerm u.1) ∪ tNeg (entryTerm u.1)`.
  have hevalU_local : ∀ (u : M_pos) (x y : I.Var → Bool),
      (∀ v ∈ tPos (entryTerm u.1) ∪ tNeg (entryTerm u.1), x v = y v) →
      evalU u x = evalU u y := by
    intro u x y hagree
    have hmon_sub : mon u.1 ⊆ tPos (entryTerm u.1) ∪ tNeg (entryTerm u.1) := by
      rcases u with ⟨⟨k, A⟩ | ⟨k, A⟩, _⟩ <;>
        exact Finset.union_subset_union_right A.2
    have h1_iff : (∃ v ∈ mon u.1, x v = false) ↔ (∃ v ∈ mon u.1, y v = false) := by
      constructor
      · rintro ⟨v, hv, hxv⟩; exact ⟨v, hv, by rwa [← hagree v (hmon_sub hv)]⟩
      · rintro ⟨v, hv, hyv⟩; exact ⟨v, hv, by rwa [hagree v (hmon_sub hv)]⟩
    have h2_iff : (∃ v ∈ tNeg (entryTerm u.1), x v = true) ↔
        (∃ v ∈ tNeg (entryTerm u.1), y v = true) := by
      constructor
      · rintro ⟨v, hv, hxv⟩; exact ⟨v, hv, by rwa [← hagree v (Finset.mem_union_right _ hv)]⟩
      · rintro ⟨v, hv, hyv⟩; exact ⟨v, hv, by rwa [hagree v (Finset.mem_union_right _ hv)]⟩
    dsimp only [evalU]
    by_cases h1x : ∃ v ∈ mon u.1, x v = false
    · have h1y : ∃ v ∈ mon u.1, y v = false := h1_iff.mp h1x
      simp only [h1x, h1y, ↓reduceDIte]
    · have h1y : ¬ ∃ v ∈ mon u.1, y v = false := fun h => h1x (h1_iff.mpr h)
      simp only [h1x, h1y, ↓reduceDIte]
      by_cases h2x : ∃ v ∈ tNeg (entryTerm u.1), x v = true
      · have h2y : ∃ v ∈ tNeg (entryTerm u.1), y v = true := h2_iff.mp h2x
        simp only [h2x, h2y, ↓reduceDIte]
        have hfilt : (tNeg (entryTerm u.1)).filter (fun v => x v = true) =
            (tNeg (entryTerm u.1)).filter (fun v => y v = true) := by
          ext v
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hv, hxv⟩; exact ⟨hv, by rwa [← hagree v (Finset.mem_union_right _ hv)]⟩
          · rintro ⟨hv, hyv⟩; exact ⟨hv, by rwa [hagree v (Finset.mem_union_right _ hv)]⟩
        have hveq : (pickMinBad (tNeg (entryTerm u.1)) x h2x).1 =
            (pickMinBad (tNeg (entryTerm u.1)) y h2y).1 := by
          simp only [pickMinBad, hfilt]
        apply Subtype.ext
        exact hflip_eq u.1 _ _ _ _ hveq
      · have h2y : ¬ ∃ v ∈ tNeg (entryTerm u.1), y v = true := fun h => h2x (h2_iff.mpr h)
        simp only [h2x, h2y, ↓reduceDIte]
  -- Key correctness property: any `y : M_neg` avoided by `evalU` on `M_pos \ {star}` solves `I`.
  have havoid_solves : ∀ (x : I.Var → Bool) (y : M_neg),
      (∀ u : M_pos, u ≠ star → evalU u x ≠ y) →
      ∃ k_neg : Fin negC.length, y.1 = Sum.inr ⟨k_neg, ⟨∅, Finset.empty_subset _⟩⟩ ∧
        I.rel x (outOf (negC.get k_neg).1.1) := by
    intro x y havoid
    -- Step 1: `mon y.1` must be all-true on `x`.
    have hmon_true : ∀ v ∈ mon y.1, x v = true := by
      by_contra hnot
      push Not at hnot
      obtain ⟨v, hv, hxv⟩ := hnot
      have hxf : x v = false := by cases hx : x v <;> simp_all
      let u := σ.symm y
      have hu_mon : mon u.1 = mon y.1 := by
        have := hσ_mon u; simpa [u] using this.symm
      have h1 : ∃ w ∈ mon u.1, x w = false := ⟨v, hu_mon ▸ hv, hxf⟩
      have hu_ne : u ≠ star := fun h => by
        rw [h, hstar_mon] at hu_mon
        exact Finset.notMem_empty v (hu_mon.symm ▸ hv)
      have hev : evalU u x = y := by
        dsimp only [evalU]
        simp only [h1, ↓reduceDIte, u, Equiv.apply_symm_apply]
      exact havoid u hu_ne hev
    -- Step 2: `tNeg (entryTerm y.1)` must be all-false on `x`.
    have hneg_false : ∀ v ∈ tNeg (entryTerm y.1), x v = false := by
      by_contra hnot
      push Not at hnot
      obtain ⟨v, hv, hxv⟩ := hnot
      have hxt : x v = true := by cases hx : x v <;> simp_all
      have h2y : ∃ w ∈ tNeg (entryTerm y.1), x w = true := ⟨v, hv, hxt⟩
      let vstar := pickMinBad (tNeg (entryTerm y.1)) x h2y
      let u : M_pos := ⟨flipEntry y.1 vstar.1 vstar.2.1, by rw [hflip_isPos, y.2]; rfl⟩
      have hu_term : entryTerm u.1 = entryTerm y.1 := hflip_term y.1 vstar.1 vstar.2.1
      have hu_ne : u ≠ star := fun h => by
        have hteq : tNeg (entryTerm u.1) = ∅ := by rw [h, hstar_neg]
        rw [hu_term] at hteq
        exact Finset.notMem_empty v (hteq ▸ hv)
      have h1u : ¬ ∃ w ∈ mon u.1, x w = false := by
        rintro ⟨w, hw, hwf⟩
        have hwin := hflip_mon y.1 vstar.1 vstar.2.1 hw
        rcases Finset.mem_insert.mp hwin with rfl | hwy
        · rw [vstar.2.2] at hwf; exact Bool.false_ne_true hwf.symm
        · rw [hmon_true w hwy] at hwf; exact Bool.false_ne_true hwf.symm
      have h2u : ∃ w ∈ tNeg (entryTerm u.1), x w = true := by rw [hu_term]; exact h2y
      have hev : evalU u x = y := by
        apply Subtype.ext
        dsimp only [evalU]
        simp only [h1u, h2u, ↓reduceDIte]
        have hveq : (pickMinBad (tNeg (entryTerm u.1)) x h2u).1 = vstar.1 := by
          simp only [pickMinBad, hu_term, vstar]
        have hfin : flipEntry u.1 (pickMinBad (tNeg (entryTerm u.1)) x h2u).1
            (pickMinBad (tNeg (entryTerm u.1)) x h2u).2.1 =
            flipEntry (flipEntry y.1 vstar.1 vstar.2.1) vstar.1
              (by rw [hflip_term]; exact vstar.2.1) :=
          hflip_eq u.1 _ vstar.1 _ _ hveq
        exact hfin.trans (hflip_invol y.1 vstar.1 vstar.2.1)
      exact havoid u hu_ne hev
    -- Step 3: `A_y = ∅`, so `y.1 = Sum.inr ⟨k_neg, ∅⟩` and `s = (negC.get k_neg).2` is true on `x`.
    rcases hy : y.1 with ⟨k_pos, A⟩ | ⟨k_neg, A⟩
    · exfalso
      have hA_empty : A.1 = ∅ := by
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hvA
        have h1 : x v = true := hmon_true v (by simp [hy, mon, hvA])
        have h2 : x v = false := hneg_false v (by simpa [hy, entryTerm] using A.2 hvA)
        rw [h1] at h2
        exact Bool.false_ne_true h2.symm
      have hpos_val := y.2
      rw [hy] at hpos_val
      simp [isPos, hA_empty] at hpos_val
    · have hA_empty : A.1 = ∅ := by
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hvA
        have h1 : x v = true := hmon_true v (by simp [hy, mon, hvA])
        have h2 : x v = false := hneg_false v (by simpa [hy, entryTerm] using A.2 hvA)
        rw [h1] at h2
        exact Bool.false_ne_true h2.symm
      have hA_sub : A = ⟨∅, Finset.empty_subset _⟩ := Subtype.ext hA_empty
      subst hA_sub
      refine ⟨k_neg, rfl, ?_⟩
      -- Show `(F'.get i').eval x = false`, where `i' = (negC.get k_neg).1.1`.
      let tag := (negC.get k_neg).1
      have hmem_neg : negC.get k_neg ∈ negTerms := (List.mem_filter.mp (List.get_mem negC k_neg)).1
      simp only [negTerms, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem_neg
      obtain ⟨i', sIdx, hneg_eq⟩ := hmem_neg
      have htag_eq : tag = (i', sIdx.1) := (congrArg Prod.fst hneg_eq).symm
      have hi_eq : (negC.get k_neg).1.1 = i' := congrArg Prod.fst htag_eq
      have hs_eq : (negC.get k_neg).2 = (Q.juntas i').get sIdx := (congrArg Prod.snd hneg_eq).symm
      have hs_true : ((Q.juntas i').get sIdx).eval x = true := by
        rw [← hs_eq, term_eval_eq_true_iff_tPos_tNeg]
        refine ⟨fun v hv => hmon_true v (by rw [hy]; exact Finset.mem_union_left _ hv),
          fun v hv => hneg_false v (by simpa [hy, entryTerm] using hv)⟩
      have hF'_false : (F'.get i').eval x = false := by
        cases hFv : (F'.get i').eval x
        · rfl
        · exfalso
          obtain ⟨t, htF, ht_true⟩ := (DNF.eval_eq_true_iff x (F'.get i')).mp hFv
          have hts_true : (t ++ (Q.juntas i').get sIdx).eval x = true := by
            rw [term_eval_append, ht_true, hs_true]; rfl
          have hts_cons : isCons (t ++ (Q.juntas i').get sIdx) = true := by
            simp only [isCons, decide_eq_true_eq]
            by_contra hnd
            have hf := term_eval_eq_false_of_not_disjoint _ hnd x
            rw [hts_true] at hf
            exact Bool.false_ne_true hf.symm
          have hmem_prod : (some (i', sIdx.1), t ++ (Q.juntas i').get sIdx) ∈ prodTerms :=
            List.mem_flatMap.mpr ⟨i', List.mem_finRange i',
              List.mem_flatMap.mpr ⟨t, htF,
                List.mem_map.mpr ⟨sIdx, List.mem_finRange sIdx, rfl⟩⟩⟩
          have hmem_posC : (some (i', sIdx.1), t ++ (Q.juntas i').get sIdx) ∈ posC :=
            List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hmem_prod),
              hts_cons⟩
          obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hmem_posC
          let k_pos : Fin posC.length := ⟨j, hj⟩
          have hpos_get : posC.get k_pos = (some (i', sIdx.1), t ++ (Q.juntas i').get sIdx) := by
            rw [List.get_eq_getElem]; exact hgetj
          let u : M_pos := ⟨Sum.inl ⟨k_pos, ⟨∅, Finset.empty_subset _⟩⟩, by simp [isPos]⟩
          have hu_ne : u ≠ star := fun h => by
            have h1 : (Sum.inl ⟨k_pos, ⟨∅, Finset.empty_subset _⟩⟩ : AllEntry) =
                Sum.inl ⟨⟨0, hposC_pos⟩, ⟨∅, Finset.empty_subset _⟩⟩ := congrArg Subtype.val h
            injection h1 with h2
            have hk0 : k_pos = ⟨0, hposC_pos⟩ := congrArg Sigma.fst h2
            rw [hk0, hposC_zero] at hpos_get
            have hfst : (none : Option (Fin F'.length × ℕ)) = some (i', sIdx.1) :=
              congrArg Prod.fst hpos_get
            cases hfst
          obtain ⟨hP_ts, hN_ts⟩ := (term_eval_eq_true_iff_tPos_tNeg _ x).mp hts_true
          have h1u : ¬ ∃ v ∈ mon u.1, x v = false := by
            rintro ⟨v, hv, hvf⟩
            dsimp only [u, mon] at hv
            rw [hpos_get, Finset.union_empty] at hv
            rw [hP_ts v hv] at hvf
            exact Bool.false_ne_true hvf.symm
          have h2u : ¬ ∃ v ∈ tNeg (entryTerm u.1), x v = true := by
            rintro ⟨v, hv, hvt⟩
            dsimp only [u, entryTerm] at hv
            rw [hpos_get] at hv
            rw [hN_ts v hv] at hvt
            exact Bool.false_ne_true hvt
          have htag_ex : ∃ k' : Fin negC.length, (negC.get k').1 = (i', sIdx.1) :=
            ⟨k_neg, htag_eq⟩
          have hchoose_eq : Classical.choose htag_ex = k_neg := by
            have h1 := Classical.choose_spec htag_ex
            have h2 : (negC.get (Classical.choose htag_ex)).1 = (negC.get k_neg).1 :=
              h1.trans htag_eq.symm
            have hget1 : (negC.map Prod.fst)[(Classical.choose htag_ex).1]'(by simp) =
                (negC.map Prod.fst)[k_neg.1]'(by simp) := by
              simpa [List.get_eq_getElem] using h2
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnegC_nodup).mp hget1)
          have hev : evalU u x = y := by
            apply Subtype.ext
            rw [hy]
            dsimp only [evalU]
            simp only [h1u, h2u, ↓reduceDIte, u, hpos_get, htag_ex]
            have hsig : ∀ (k₁ k₂ : Fin negC.length), k₁ = k₂ →
                (Sum.inr ⟨k₁, ⟨∅, Finset.empty_subset _⟩⟩ : AllEntry) =
                  Sum.inr ⟨k₂, ⟨∅, Finset.empty_subset _⟩⟩ := by
              rintro k₁ _ rfl; rfl
            exact hsig _ _ hchoose_eq
          exact havoid u hu_ne hev
      -- By weakening, `(I.axiomDNF (outOf i')).eval x = false`, so `I.rel x (outOf i')`.
      have hI_false : (I.axiomDNF (outOf i')).eval x = false := by
        cases h : (I.axiomDNF (outOf i')).eval x
        · rfl
        · have hFt := houtOf i' x h
          rw [hF'_false] at hFt
          exact (Bool.false_ne_true hFt).elim
      rw [hi_eq]
      exact (I.eval_axiomDNF_eq_false_iff (outOf i') x).mp hI_false
  -- Package into `StrongAvoidInstance m` with `m = Fintype.card M_pos - 1` using `Option` padding.
  let : DecidableEq (Option M_pos) := Classical.decEq _
  have hpos_card_ge : 1 ≤ Fintype.card M_pos := Fintype.card_pos_iff.mpr ⟨star⟩
  let m := Fintype.card M_pos - 1
  have hm_add : m + 2 = Fintype.card (Option M_pos) := by
    rw [Fintype.card_option]; omega
  have hcard_dom : Fintype.card { u : Option M_pos // u ≠ some star } = m + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_option, Fintype.card_subtype_eq]
    omega
  have hcard_cod : Fintype.card (Option M_neg) = m + 2 := by
    rw [Fintype.card_option, ← Fintype.card_congr σ]
    omega
  let eDom : Fin (m + 1) ≃ { u : Option M_pos // u ≠ some star } :=
    (Fintype.equivFinOfCardEq hcard_dom).symm
  let eCod : Option M_neg ≃ Fin (m + 2) := Fintype.equivFinOfCardEq hcard_cod
  let evalOpt (u : { u : Option M_pos // u ≠ some star }) (x : I.Var → Bool) : Option M_neg :=
    match u.1 with
    | none => none
    | some u' => some (evalU u' x)
  let mkTree (u_idx : Fin (m + 1)) (r : Fin (Nat.clog 2 (m + 2))) : DecisionTree I.Var Bool :=
    match (eDom u_idx).1 with
    | none => leaf ((eCod none).1.testBit r.1)
    | some u' =>
      graft (tPos (entryTerm u'.1) ∪ tNeg (entryTerm u'.1)).toList
        (fun a => leaf ((eCod (some (evalU u' a))).1.testBit r.1))
        (fun _ => false)
  let outTree (y_idx : Fin (m + 2)) : DecisionTree I.Var I.Out :=
    leaf (match eCod.symm y_idx with
      | none => o0
      | some y =>
        match y.1 with
        | Sum.inl _ => o0
        | Sum.inr ⟨k_neg, _⟩ => outOf (negC.get k_neg).1.1)
  have hmk_eval : ∀ (u_idx : Fin (m + 1)) (r : Fin (Nat.clog 2 (m + 2))) (x : I.Var → Bool),
      (mkTree u_idx r).eval x = (eCod (evalOpt (eDom u_idx) x)).1.testBit r.1 := by
    intro u_idx r x
    dsimp only [mkTree, evalOpt]
    cases hu : (eDom u_idx).1 with
    | none => rfl
    | some u' =>
      rw [eval_graft, DecisionTree.eval_leaf]
      have hloc : evalU u'
          (fun v => if v ∈ (tPos (entryTerm u'.1) ∪ tNeg (entryTerm u'.1)).toList
            then x v else false) = evalU u' x := by
        refine hevalU_local u' _ x fun v hv => ?_
        have hmem : v ∈ (tPos (entryTerm u'.1) ∪ tNeg (entryTerm u'.1)).toList :=
          Finset.mem_toList.mpr hv
        simp [hmem]
      rw [hloc]
  let red : Formulation I.toQuerySearch (StrongAvoidInstance m).toQuerySearch :=
    { f := fun p => mkTree p.1 p.2
      g := outTree
      correct := fun x y_idx hy => by
        let x' : I.Var → Bool := x
        let y_idx' : Fin (m + 2) := y_idx
        let xSA : Fin (m + 1) × Fin (Nat.clog 2 (m + 2)) → Bool := fun p => (mkTree p.1 p.2).eval x'
        have havoid_opt : ∀ u_idx : Fin (m + 1),
            eCod (evalOpt (eDom u_idx) x') ≠ y_idx' := by
          intro u_idx
          have h1 : ((strongAvoidDecode m u_idx).map fun v => decide (v ≠ y_idx')).eval xSA =
              true := hy u_idx
          rw [DecisionTree.eval_map, decide_eq_true_eq, eval_strongAvoidDecode] at h1
          have hbits : bitsToNat (fun r : Fin (Nat.clog 2 (m + 2)) => xSA (u_idx, r)) =
              (eCod (evalOpt (eDom u_idx) x')).1 := by
            have hfun : (fun r : Fin (Nat.clog 2 (m + 2)) => xSA (u_idx, r)) =
                fun r => (eCod (evalOpt (eDom u_idx) x')).1.testBit r.1 := by
              funext r; exact hmk_eval u_idx r x'
            rw [hfun]
            have hpow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by omega) (m + 2)
            exact bitsToNat_testBit (lt_of_lt_of_le (eCod _).2 hpow)
          have hdec : (⟨min (bitsToNat fun r => xSA (u_idx, r)) (m + 1), by omega⟩ : Fin (m + 2)) =
              eCod (evalOpt (eDom u_idx) x') := by
            apply Fin.ext
            dsimp only
            rw [hbits]
            have := (eCod (evalOpt (eDom u_idx) x')).2
            omega
          rwa [hdec] at h1
        have hnot_none : eCod.symm y_idx' ≠ none := by
          intro hnone
          let u0 : { u : Option M_pos // u ≠ some star } := ⟨none, by simp⟩
          have hneq := havoid_opt (eDom.symm u0)
          rw [Equiv.apply_symm_apply] at hneq
          have heq : evalOpt u0 x' = none := rfl
          rw [heq] at hneq
          exact hneq (by rw [← hnone, Equiv.apply_symm_apply])
        cases hy_opt : eCod.symm y_idx' with
        | none => exact (hnot_none hy_opt).elim
        | some y =>
          have hy_avoid : ∀ u : M_pos, u ≠ star → evalU u x' ≠ y := by
            intro u hune heq
            let u1 : { u : Option M_pos // u ≠ some star } := ⟨some u, by simpa using hune⟩
            have hneq := havoid_opt (eDom.symm u1)
            rw [Equiv.apply_symm_apply] at hneq
            have heval1 : evalOpt u1 x' = some y := by simp [evalOpt, u1, heq]
            rw [heval1, ← hy_opt, Equiv.apply_symm_apply] at hneq
            exact hneq rfl
          obtain ⟨k_neg, hk_neg, hrel⟩ := havoid_solves x' y hy_avoid
          change I.rel x' (outTree y_idx' |>.eval x')
          simp only [outTree, hy_opt, hk_neg]
          exact hrel }
  -- Bound `m + 1 ≤ P.size * 2 ^ P.deg` and `red.depth ≤ P.deg`.
  have hcard_Mpos_le : Fintype.card M_pos ≤ P.size * 2 ^ P.deg := by
    have h1 : Fintype.card M_pos ≤ Fintype.card AllEntry := Fintype.card_subtype_le _
    have h2 : Fintype.card AllEntry =
        (∑ k : Fin posC.length, 2 ^ (tNeg (posC.get k).2).card) +
        (∑ k : Fin negC.length, 2 ^ (tNeg (negC.get k).2).card) := by
      simp only [AllEntry, Fintype.card_sum, Fintype.card_sigma, card_subtype_subset]
    have hpos_sum : (∑ k : Fin posC.length, 2 ^ (tNeg (posC.get k).2).card) ≤
        posC.length * 2 ^ d := by
      calc (∑ k : Fin posC.length, 2 ^ (tNeg (posC.get k).2).card)
          ≤ ∑ _k : Fin posC.length, 2 ^ d := Finset.sum_le_sum fun k _ =>
            Nat.pow_le_pow_right (by omega)
              (by have := tPos_card_add_tNeg_card_le (posC.get k).2; have := hdeg_pos k; omega)
        _ = posC.length * 2 ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hneg_sum : (∑ k : Fin negC.length, 2 ^ (tNeg (negC.get k).2).card) ≤
        negC.length * 2 ^ d := by
      calc (∑ k : Fin negC.length, 2 ^ (tNeg (negC.get k).2).card)
          ≤ ∑ _k : Fin negC.length, 2 ^ d := Finset.sum_le_sum fun k _ =>
            Nat.pow_le_pow_right (by omega)
              (by have := tPos_card_add_tNeg_card_le (negC.get k).2; have := hdeg_neg k; omega)
        _ = negC.length * 2 ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h3 : (posC.length + negC.length) * 2 ^ d ≤ Q.size * 2 ^ d :=
      Nat.mul_le_mul_right _ hlen_total
    have h4 : posC.length * 2 ^ d + negC.length * 2 ^ d = (posC.length + negC.length) * 2 ^ d :=
      (Nat.add_mul _ _ _).symm
    change Fintype.card M_pos ≤ Q.size * 2 ^ d
    omega
  have hdepth_le : red.depth ≤ d := by
    rw [Formulation.depth_le_iff]
    refine ⟨fun p => ?_, fun y => ?_⟩
    · change (mkTree p.1 p.2).depth ≤ d
      dsimp only [mkTree]
      cases hu : (eDom p.1).1 with
      | none => simp
      | some u' =>
        refine (depth_graft_le _ _ _ (d := 0) fun _ => le_rfl).trans ?_
        rw [add_zero, Finset.length_toList]
        have hu_le : (tPos (entryTerm u'.1) ∪ tNeg (entryTerm u'.1)).card ≤
            (tPos (entryTerm u'.1)).card + (tNeg (entryTerm u'.1)).card :=
          Finset.card_union_le _ _
        have hlen_u : (entryTerm u'.1).length ≤ d := by
          rcases u' with ⟨⟨k, _⟩ | ⟨k, _⟩, _⟩
          · exact hdeg_pos k
          · exact hdeg_neg k
        have := tPos_card_add_tNeg_card_le (entryTerm u'.1)
        omega
    · change (outTree y).depth ≤ d
      simp [outTree]
  exact ⟨m, red, by omega, hdepth_le⟩

end MonomialMatching

/-! ### Theorem 3.2 (`thm:wRACharact`, `Main.tex:541-543`, [FlemingIM25]) -/

/-- **Theorem 3.2 (`thm:wRACharact`, `Main.tex:541-543`, [FlemingIM25])**: A `Σ₂` search problem
`R` admits a `polylog(n)`-complexity `Σ₂-uSA` refutation iff `R ∈ StrongAvoid^{dt}`. -/
theorem thm_wRACharact (R : Sigma2SearchProblem) :
    (∃ C k : ℕ, ∀ n, ∃ P : Sigma2USARefutation (R.inst n).toFormula,
        P.complexity ≤ C * (logLen (R.inputCard n)) ^ k) ↔
      InStrongAvoidDt R.toQuerySearch := by
  have hSA_card : ∀ m : ℕ, StrongAvoid.inputCard m = (m + 1) * Nat.clog 2 (m + 2) := fun m =>
    (Fintype.card_congr (Equiv.refl (Fin (m + 1) × Fin (Nat.clog 2 (m + 2))))).trans
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  constructor
  · rintro ⟨C, k, hC⟩
    choose P hP using hC
    have hcompl : PolyLogBound R.inputCard fun n => (P n).complexity := ⟨C, k, hP⟩
    have hdeg : PolyLogBound R.inputCard fun n => (P n).deg :=
      hcompl.of_le fun n => (P n).deg_le_complexity
    have hsz : PolyLogBound R.inputCard fun n => logLen (P n).size :=
      hcompl.of_le fun n => (P n).logLen_size_le_complexity
    have htotal : PolyLogBound R.inputCard fun n =>
        2 * (logLen (P n).size + ((P n).deg + 4)) + (P n).deg :=
      ((PolyLogBound.const _ 2).mul (hsz.add (hdeg.add (PolyLogBound.const _ 4)))).add hdeg
    obtain ⟨C', k', hC'⟩ := htotal
    refine ⟨C', k', fun n => ?_⟩
    obtain ⟨m, red, hm_le, hdep_le⟩ := sigma2USA_to_strongAvoid_inst (R.inst n) (P n)
    refine ⟨m, red, ?_⟩
    have hred_sz : red.size = (m + 1) * Nat.clog 2 (m + 2) := hSA_card m
    have hclog_le : Nat.clog 2 (m + 2) ≤ m + 2 := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      exact (Nat.lt_two_pow_self (n := m + 2)).le
    have hsz_le : red.size ≤ (m + 2) ^ 2 := by
      rw [hred_sz, sq]
      exact Nat.mul_le_mul (by omega) hclog_le
    have hlog_m : logLen (m + 2) ≤ logLen (P n).size + ((P n).deg + 4) := by
      have hm2 : m + 2 ≤ (P n).size * 2 ^ (P n).deg + 1 := by omega
      have h1 := logLen_mono hm2
      have h2 := logLen_add_le ((P n).size * 2 ^ (P n).deg) 1
      have h3 := logLen_mul_le (P n).size (2 ^ (P n).deg)
      have h4 := logLen_two_pow_le (P n).deg
      have hlog1 : logLen 1 = 2 := by decide
      omega
    have hlog_red : logLen red.size ≤ 2 * (logLen (P n).size + ((P n).deg + 4)) :=
      (logLen_mono hsz_le).trans ((logLen_sq_le (m + 2)).trans (Nat.mul_le_mul_left 2 hlog_m))
    have hbound := hC' n
    dsimp only at hbound
    change logLen red.size + red.depth ≤ C' * (logLen (R.inputCard n)) ^ k'
    omega
  · rintro ⟨C, k, hC⟩
    choose m red hred using hC
    have hpl : PolyLogBound R.inputCard fun n => (red n).complexity := ⟨C, k, hred⟩
    have hdep : PolyLogBound R.inputCard fun n => (red n).depth :=
      hpl.of_le fun n => (red n).depth_le_complexity
    have hlogSA : PolyLogBound R.inputCard fun n => logLen (StrongAvoid.inputCard (m n)) :=
      hpl.of_le fun n => by
        have hsz : (red n).size = StrongAvoid.inputCard (m n) := Fintype.card_congr (Equiv.refl _)
        rw [← hsz]
        exact (red n).logLen_size_le_complexity
    have hm1_le : ∀ n, m n + 1 ≤ StrongAvoid.inputCard (m n) := fun n => by
      rw [hSA_card (m n)]
      exact Nat.le_mul_of_pos_right _ (Nat.clog_pos (by omega) (by omega))
    have hlog_m2 : PolyLogBound R.inputCard fun n => logLen (m n + 2) :=
      ((PolyLogBound.const _ 2).add hlogSA).of_le fun n => by
        have h1 : m n + 2 ≤ 2 * StrongAvoid.inputCard (m n) := by have := hm1_le n; omega
        have h2 := (logLen_mono h1).trans (logLen_mul_le 2 _)
        have hlog2 : logLen 2 = 2 := by decide
        omega
    have hclog_pl : PolyLogBound R.inputCard fun n => Nat.clog 2 (m n + 2) :=
      hlogSA.of_le fun n => clog_le_logLen (by have := hm1_le n; omega)
    let D1 : ℕ → ℕ := fun n => (red n).depth * (Nat.clog 2 (m n + 2) + 2)
    have hD1 : PolyLogBound R.inputCard D1 :=
      hdep.mul (hclog_pl.add (PolyLogBound.const _ 2))
    let B : ℕ → ℕ := fun n =>
      D1 n + 20 * (logLen (m n + 2) + (red n).depth + D1 n + 5)
    have hB : PolyLogBound R.inputCard B :=
      hD1.add ((PolyLogBound.const _ 20).mul
        (((hlog_m2.add hdep).add hD1).add (PolyLogBound.const _ 5)))
    obtain ⟨C', k', hC'⟩ := hB
    refine ⟨C', k', fun n => ?_⟩
    let SA_P := strongAvoid_usaRefutation (m n)
    obtain ⟨P', hP'deg, hP'sz⟩ :=
      prop_SA_proof_reduced_problem_active (R.inst n) (StrongAvoidInstance (m n)) (red n) SA_P
    let S2P : Sigma2USARefutation (R.inst n).toFormula :=
      { weakening := reducedFormulaActive (R.inst n) (StrongAvoidInstance (m n)) (red n)
        isWeakening := reducedFormulaActive_isSigma2Weakening (R.inst n)
          (StrongAvoidInstance (m n)) (red n)
        refutation := P' }
    refine ⟨S2P, ?_⟩
    have hSA_deg : SA_P.deg ≤ Nat.clog 2 (m n + 2) := deg_strongAvoid_usaRefutation_le (m n)
    have hdeg_bd : P'.deg ≤ D1 n :=
      hP'deg.trans (Nat.mul_le_mul_left _ (by omega))
    have hprod_deg : SA_P.deg * (red n).depth ≤ D1 n := by
      calc SA_P.deg * (red n).depth
          ≤ Nat.clog 2 (m n + 2) * (red n).depth := Nat.mul_le_mul_right _ hSA_deg
        _ = (red n).depth * Nat.clog 2 (m n + 2) := mul_comm _ _
        _ ≤ D1 n := Nat.mul_le_mul_left _ (by omega)
    have hlog_maxD : logLen ((StrongAvoidInstance (m n)).toFormula.foldl
        (fun acc D => max acc D.length) 0) ≤ 2 + 2 * logLen (m n + 2) := by
      have h1 := maxD_strongAvoid_le (m n)
      have h2 : 2 * (m n + 1) * (m n + 2) ≤ 2 * (m n + 2) ^ 2 := by nlinarith
      have h3 := (logLen_mono (h1.trans h2)).trans
        ((logLen_mul_le 2 _).trans (Nat.add_le_add_left (logLen_sq_le _) _))
      have hlog2 : logLen 2 = 2 := by decide
      omega
    have hlog_SAP : logLen SA_P.size ≤ 6 + 3 * logLen (m n + 2) := by
      have h1 := size_strongAvoid_usaRefutation_le (m n)
      have h2 : (m n + 2) * (2 * (m n + 1) * (m n + 2) + 1) + 1 ≤
          (m n + 2) * (4 * (m n + 2) ^ 2) := by nlinarith
      have h3 := logLen_mono (h1.trans h2)
      have h4a := logLen_mul_le (m n + 2) (4 * (m n + 2) ^ 2)
      have h4b := logLen_mul_le 4 ((m n + 2) ^ 2)
      have h4c := logLen_sq_le (m n + 2)
      have hlog4 : logLen 4 = 3 := by decide
      change logLen (strongAvoid_usaRefutation (m n)).size ≤ 6 + 3 * logLen (m n + 2)
      omega
    have hlog_card : logLen (Fintype.card (StrongAvoidInstance (m n)).Out) = logLen (m n + 2) := by
      have hc : Fintype.card (StrongAvoidInstance (m n)).Out = m n + 2 :=
        (Fintype.card_congr (Equiv.refl (Fin (m n + 2)))).trans (Fintype.card_fin _)
      rw [hc]
    have hlog_pow_d : logLen (2 ^ (red n).depth) ≤ (red n).depth + 2 :=
      logLen_two_pow_le _
    have hlog_pow_dd : logLen (2 ^ (SA_P.deg * (red n).depth)) ≤ D1 n + 2 :=
      (logLen_two_pow_le _).trans (by omega)
    have hlog_sz : logLen P'.size ≤ 20 * (logLen (m n + 2) + (red n).depth + D1 n + 5) := by
      set A1 := Fintype.card (StrongAvoidInstance (m n)).Out
      set A2 := 2 ^ (red n).depth
      set A3 := (StrongAvoidInstance (m n)).toFormula.foldl (fun acc D => max acc D.length) 0
      set A4 := 2 ^ (SA_P.deg * (red n).depth)
      set A5 := SA_P.size
      have hl1 : logLen (A2 + A3 * A4 + 1) ≤
          logLen A2 + logLen A3 + logLen A4 + 2 := by
        have ha := logLen_add_le (A2 + A3 * A4) 1
        have hb := logLen_add_le A2 (A3 * A4)
        have hc := logLen_mul_le A3 A4
        have hlog1 : logLen 1 = 2 := by decide
        omega
      have hl2 : logLen (A5 * A4 * A2) ≤ logLen A5 + logLen A4 + logLen A2 := by
        have ha := logLen_mul_le (A5 * A4) A2
        have hb := logLen_mul_le A5 A4
        omega
      have hl3 : logLen (A1 * A2 * (A2 + A3 * A4 + 1) * (A5 * A4 * A2)) ≤
          logLen A1 + logLen A2 + logLen (A2 + A3 * A4 + 1) + logLen (A5 * A4 * A2) := by
        have ha := logLen_mul_le (A1 * A2 * (A2 + A3 * A4 + 1)) (A5 * A4 * A2)
        have hb := logLen_mul_le (A1 * A2) (A2 + A3 * A4 + 1)
        have hc := logLen_mul_le A1 A2
        omega
      have hl4 : logLen (A5 * A4) ≤ logLen A5 + logLen A4 := logLen_mul_le A5 A4
      have hls : logLen P'.size ≤
          logLen (A1 * A2 * (A2 + A3 * A4 + 1) * (A5 * A4 * A2)) + logLen (A5 * A4) + 2 := by
        have h0 : logLen P'.size ≤
            logLen (A1 * A2 * (A2 + A3 * A4 + 1) * (A5 * A4 * A2) + A5 * A4 + 1) :=
          logLen_mono hP'sz
        have ha := logLen_add_le
          (A1 * A2 * (A2 + A3 * A4 + 1) * (A5 * A4 * A2) + A5 * A4) 1
        have hb := logLen_add_le (A1 * A2 * (A2 + A3 * A4 + 1) * (A5 * A4 * A2)) (A5 * A4)
        have hlog1 : logLen 1 = 2 := by decide
        omega
      omega
    have hbound := hC' n
    change P'.deg + logLen P'.size ≤ C' * (logLen (R.inputCard n)) ^ k'
    dsimp only [B] at hbound
    omega

end Papers.arxiv_2602_16810
