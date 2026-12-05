module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.BasicEncodings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-!
# Multipartite Encoding for `AtMostOne`

This module formalizes Section 3.2 (`sec-multipartite`) and Appendix A (`appendix/amo_proofs.tex`)
of *Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`):

* **Lemma `lem-amo-indicator`** (`main.tex:344-346`, `appendix/amo_proofs.tex:3-11`):
  propagation-complete CNF encoding of $\mathsf{AtMostOne}'(x_1, \dots, x_n; z)$ using
  $2n + O(\sqrt{n})$ clauses and $O(\sqrt{n})$ auxiliary variables.
* **Theorem `thm:am1` (Multipartite Encoding)** (`main.tex:195-197, 354-366`):
  propagation-complete CNF encoding of $\mathsf{AtMostOne}(x_1, \dots, x_n)$ using
  $2n + 2\sqrt{2n} + O(\sqrt[3]{n})$ clauses and $\sqrt{2n} + O(\sqrt[3]{n})$ auxiliary variables.

## Main definitions

* `Papers.arxiv_2603_28954.MultipartiteEdge`

## Main results

* `Papers.arxiv_2603_28954.card_multipartiteEdge`
* `Papers.arxiv_2603_28954.amoIndicator_explicit`
* `Papers.arxiv_2603_28954.lem_amo_indicator`
* `Papers.arxiv_2603_28954.thm_am1`
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Complete Multipartite Graph Edge Index -/

/-- Edges of the complete `p`-partite graph with `q` vertices per part, represented canonically
as ordered pairs of vertices `(fst, snd)` with `fst.1 < snd.1`. -/
@[ext]
structure MultipartiteEdge (p q : ℕ) : Type where
  /-- First endpoint `(part₁, vertex₁)`. -/
  fst : Fin p × Fin q
  /-- Second endpoint `(part₂, vertex₂)`. -/
  snd : Fin p × Fin q
  /-- Strict ordering on part indices giving each undirected edge a unique representative. -/
  part_lt : fst.1 < snd.1

/-- `MultipartiteEdge p q` has decidable equality. -/
instance instDecidableEqMultipartiteEdge (p q : ℕ) : DecidableEq (MultipartiteEdge p q) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun ⟨h1, h2⟩ => MultipartiteEdge.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `MultipartiteEdge p q` is finite. -/
instance instFintypeMultipartiteEdge (p q : ℕ) : Fintype (MultipartiteEdge p q) :=
  Fintype.ofEquiv ({ ab : Fin p × Fin p // ab.1 < ab.2 } × (Fin q × Fin q))
    { toFun := fun x => ⟨(x.1.1.1, x.2.1), (x.1.1.2, x.2.2), x.1.2⟩
      invFun := fun e => (⟨(e.fst.1, e.snd.1), e.part_lt⟩, (e.fst.2, e.snd.2))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl }

/-- The complete `p`-partite graph with `q` vertices per part has `p * (p - 1) / 2 * q^2` edges. -/
theorem card_multipartiteEdge (p q : ℕ) :
    Fintype.card (MultipartiteEdge p q) = (p * (p - 1) / 2) * (q * q) := by
  let eEquiv : MultipartiteEdge p q ≃
      { ab : Fin p × Fin p // ab.1 < ab.2 } × (Fin q × Fin q) :=
    { toFun := fun e => (⟨(e.fst.1, e.snd.1), e.part_lt⟩, (e.fst.2, e.snd.2))
      invFun := fun x => ⟨(x.1.1.1, x.2.1), (x.1.1.2, x.2.2), x.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  congr 1
  have hlt : Fintype.card { ab : Fin p × Fin p // ab.1 < ab.2 } =
      (Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2).card :=
    Fintype.card_subtype _
  rw [hlt]
  let Slt := Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2
  let Sgt := Finset.univ.filter fun ab : Fin p × Fin p => ab.2 < ab.1
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact hab
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ab hab
      refine ⟨(ab.2, ab.1), ?_, rfl⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact hab
  have hunion : Slt ∪ Sgt = (Finset.univ : Finset (Fin p)).offDiag := by
    ext ⟨a, b⟩
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, ne_of_lt]
    · simp
    · simp [h, ne_of_gt]
  have hdouble : 2 * Slt.card = p * (p - 1) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hswap] at h1
    have h2 : p * p - p = p * (p - 1) := by
      cases p with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [← hdouble, Nat.mul_div_right _ (by norm_num)]

/-- Endpoints of a `MultipartiteEdge` are distinct. -/
theorem multipartiteEdge_endpoints_ne {p q : ℕ} (e : MultipartiteEdge p q) :
    e.fst ≠ e.snd := fun h => ne_of_lt e.part_lt (congrArg Prod.fst h)

/-! ### Lemma `lem-amo-indicator` (`main.tex:344-346`, `appendix/amo_proofs.tex:3-11`) -/

private abbrev IndAux (p : ℕ) : Type := (Fin p ⊕ Fin p) ⊕ (Fin p ⊕ Fin p)

private def amoIndicatorGridCNF' (n p : ℕ) (hp : 0 < p) (hnp : n ≤ p * p) :
    CNF ((Fin n ⊕ Unit) ⊕ IndAux p) :=
  let rVar (i : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inl (Sum.inl i))
  let cVar (j : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inl (Sum.inr j))
  let sRVar (i : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inr (Sum.inl i))
  let sCVar (j : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inr (Sum.inr j))
  let edgeClauses : CNF ((Fin n ⊕ Unit) ⊕ IndAux p) :=
    (List.finRange n).flatMap fun idx =>
      let ri : Fin p := ⟨idx.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hnp)⟩
      let cj : Fin p := ⟨idx.val % p, Nat.mod_lt idx.val hp⟩
      [ [(Sum.inl (Sum.inl idx), false), (rVar ri, true)],
        [(Sum.inl (Sum.inl idx), false), (cVar cj, true)] ]
  let indClauses : CNF ((Fin n ⊕ Unit) ⊕ IndAux p) :=
    (List.finRange p).map fun i => [(rVar i, false), (Sum.inl (Sum.inr ()), true)]
  let rowAMO := (seqCounterAMO p).relabel (Sum.elim rVar sRVar)
  let colAMO := (seqCounterAMO p).relabel (Sum.elim cVar sCVar)
  edgeClauses ++ indClauses ++ rowAMO ++ colAMO

private theorem length_amoIndicatorGridCNF'_le (n p : ℕ) (hp : 0 < p) (hnp : n ≤ p * p) :
    (amoIndicatorGridCNF' n p hp hnp).length ≤ 2 * n + 7 * p := by
  unfold amoIndicatorGridCNF'
  simp only [List.length_append, List.length_map, List.length_finRange, CNF.relabel]
  have hedge : ((List.finRange n).flatMap fun idx : Fin n =>
      ([[(Sum.inl (Sum.inl idx), false),
          (Sum.inr (Sum.inl (Sum.inl ⟨idx.val / p,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hnp)⟩)), true)],
        [(Sum.inl (Sum.inl idx), false),
          (Sum.inr (Sum.inl (Sum.inr ⟨idx.val % p, Nat.mod_lt idx.val hp⟩)), true)]] :
          CNF ((Fin n ⊕ Unit) ⊕ IndAux p))).length = 2 * n := by
    rw [List.length_flatMap]
    have hrep : ((List.finRange n).map fun idx : Fin n =>
        ([[(Sum.inl (Sum.inl idx), false),
            (Sum.inr (Sum.inl (Sum.inl ⟨idx.val / p,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hnp)⟩)), true)],
          [(Sum.inl (Sum.inl idx), false),
            (Sum.inr (Sum.inl (Sum.inr ⟨idx.val % p, Nat.mod_lt idx.val hp⟩)), true)]] :
            CNF ((Fin n ⊕ Unit) ⊕ IndAux p)).length) = List.replicate n 2 := by
      apply List.ext_getElem <;> simp
    rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
  have hseq := length_seqCounterAMO_le p
  omega

private theorem isPropagationComplete_amoIndicatorGridCNF' (n p : ℕ) (hp : 0 < p)
    (hnp : n ≤ p * p) :
    IsPropagationComplete (atMostOneIndicator n) (amoIndicatorGridCNF' n p hp hnp) := by
  let rVar (i : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inl (Sum.inl i))
  let cVar (j : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inl (Sum.inr j))
  let sRVar (i : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inr (Sum.inl i))
  let sCVar (j : Fin p) : (Fin n ⊕ Unit) ⊕ IndAux p := Sum.inr (Sum.inr (Sum.inr j))
  let rowOf (idx : Fin n) : Fin p :=
    ⟨idx.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hnp)⟩
  let colOf (idx : Fin n) : Fin p := ⟨idx.val % p, Nat.mod_lt idx.val hp⟩
  have hpair_inj : ∀ a b : Fin n, rowOf a = rowOf b → colOf a = colOf b → a = b := by
    intro a b hr hc
    have hr' : a.val / p = b.val / p := congrArg Fin.val hr
    have hc' : a.val % p = b.val % p := congrArg Fin.val hc
    exact Fin.ext (by
      have ha := Nat.div_add_mod a.val p
      have hb := Nat.div_add_mod b.val p
      nlinarith)
  have henc : Encodes (atMostOneIndicator n) (amoIndicatorGridCNF' n p hp hnp) := by
    rw [encodes_iff]
    intro τ
    rw [atMostOneIndicator_eq_true_iff]
    constructor
    · rintro ⟨hamo, himp⟩
      let rAssign : Fin p → Bool :=
        fun i => decide (∃ idx : Fin n, rowOf idx = i ∧ τ (.inl idx) = true)
      let cAssign : Fin p → Bool :=
        fun j => decide (∃ idx : Fin n, colOf idx = j ∧ τ (.inl idx) = true)
      have hr_amo : atMostOne p rAssign = true := by
        rw [atMostOne_eq_true_iff]
        intro i₁ i₂ h₁ h₂
        simp only [rAssign, decide_eq_true_eq] at h₁ h₂
        obtain ⟨a, rfl, ha⟩ := h₁
        obtain ⟨b, rfl, hb⟩ := h₂
        rw [hamo a b ha hb]
      have hc_amo : atMostOne p cAssign = true := by
        rw [atMostOne_eq_true_iff]
        intro j₁ j₂ h₁ h₂
        simp only [cAssign, decide_eq_true_eq] at h₁ h₂
        obtain ⟨a, rfl, ha⟩ := h₁
        obtain ⟨b, rfl, hb⟩ := h₂
        rw [hamo a b ha hb]
      obtain ⟨sRAssign, hsR⟩ := (encodes_iff.mp (encodes_seqCounterAMO p) rAssign).mp hr_amo
      obtain ⟨sCAssign, hsC⟩ := (encodes_iff.mp (encodes_seqCounterAMO p) cAssign).mp hc_amo
      let σ : IndAux p → Bool := Sum.elim (Sum.elim rAssign cAssign) (Sum.elim sRAssign sCAssign)
      refine ⟨σ, ?_⟩
      unfold amoIndicatorGridCNF'
      simp only [CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [CNF.eval_flatMap_eq_true_iff]
        intro idx _
        simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
        constructor
        · rw [Clause.eval_eq_true_iff]
          cases hτ : τ (Sum.inl idx) with
          | false => exact ⟨(Sum.inl (Sum.inl idx), false), by simp, by simp [hτ]⟩
          | true =>
            refine ⟨(rVar (rowOf idx), true), by simp [rVar, rowOf], ?_⟩
            simp only [rVar, Sum.elim_inr, σ, Sum.elim_inl, rAssign, decide_eq_true_eq]
            exact ⟨idx, rfl, hτ⟩
        · rw [Clause.eval_eq_true_iff]
          cases hτ : τ (Sum.inl idx) with
          | false => exact ⟨(Sum.inl (Sum.inl idx), false), by simp, by simp [hτ]⟩
          | true =>
            refine ⟨(cVar (colOf idx), true), by simp [cVar, colOf], ?_⟩
            simp only [cVar, Sum.elim_inr, σ, Sum.elim_inl, cAssign, decide_eq_true_eq]
            exact ⟨idx, rfl, hτ⟩
      · rw [CNF.eval_map_eq_true_iff]
        intro i _
        rw [Clause.eval_eq_true_iff]
        by_cases hr : ∃ idx : Fin n, rowOf idx = i ∧ τ (Sum.inl idx) = true
        · obtain ⟨idx, -, hτ⟩ := hr
          exact ⟨(Sum.inl (Sum.inr ()), true), by simp, by simp [himp idx hτ]⟩
        · exact ⟨(rVar i, false), by simp [rVar], by simp [rVar, σ, rAssign, hr]⟩
      · rw [CNF.eval_relabel]
        have hcomp : Sum.elim τ σ ∘ Sum.elim rVar sRVar = Sum.elim rAssign sRAssign := by
          funext v; cases v <;> rfl
        simpa [rVar, sRVar, hcomp] using hsR
      · rw [CNF.eval_relabel]
        have hcomp : Sum.elim τ σ ∘ Sum.elim cVar sCVar = Sum.elim cAssign sCAssign := by
          funext v; cases v <;> rfl
        simpa [cVar, sCVar, hcomp] using hsC
    · rintro ⟨σ, hσ⟩
      unfold amoIndicatorGridCNF' at hσ
      simp only [CNF.eval_append, Bool.and_eq_true] at hσ
      obtain ⟨⟨⟨hedge, hind⟩, hrow⟩, hcol⟩ := hσ
      rw [CNF.eval_flatMap_eq_true_iff] at hedge
      rw [CNF.eval_map_eq_true_iff] at hind
      have hximp : ∀ idx : Fin n, τ (Sum.inl idx) = true →
          σ (Sum.inl (Sum.inl (rowOf idx))) = true ∧
          σ (Sum.inl (Sum.inr (colOf idx))) = true := by
        intro idx hτ
        have h := hedge idx (List.mem_finRange idx)
        simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at h
        constructor
        · have h1 := (Clause.eval_eq_true_iff _ _).mp h.1
          rcases h1 with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all [rowOf]
        · have h2 := (Clause.eval_eq_true_iff _ _).mp h.2
          rcases h2 with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all [colOf]
      have hrow_amo : atMostOne p (fun i => σ (Sum.inl (Sum.inl i))) = true := by
        refine (encodes_iff.mp (encodes_seqCounterAMO p) _).mpr
          ⟨fun i => σ (Sum.inr (Sum.inl i)), ?_⟩
        rw [CNF.eval_relabel] at hrow
        have hcomp : Sum.elim τ σ ∘ Sum.elim rVar sRVar =
            Sum.elim (fun i => σ (Sum.inl (Sum.inl i))) (fun i => σ (Sum.inr (Sum.inl i))) := by
          funext v; cases v <;> rfl
        simpa [rVar, sRVar, hcomp] using hrow
      have hcol_amo : atMostOne p (fun j => σ (Sum.inl (Sum.inr j))) = true := by
        refine (encodes_iff.mp (encodes_seqCounterAMO p) _).mpr
          ⟨fun j => σ (Sum.inr (Sum.inr j)), ?_⟩
        rw [CNF.eval_relabel] at hcol
        have hcomp : Sum.elim τ σ ∘ Sum.elim cVar sCVar =
            Sum.elim (fun j => σ (Sum.inl (Sum.inr j))) (fun j => σ (Sum.inr (Sum.inr j))) := by
          funext v; cases v <;> rfl
        simpa [cVar, sCVar, hcomp] using hcol
      constructor
      · intro a b ha hb
        have hr := (atMostOne_eq_true_iff.mp hrow_amo) (rowOf a) (rowOf b)
          (hximp a ha).1 (hximp b hb).1
        have hc := (atMostOne_eq_true_iff.mp hcol_amo) (colOf a) (colOf b)
          (hximp a ha).2 (hximp b hb).2
        exact hpair_inj a b hr hc
      · intro idx hτ
        have hr := (hximp idx hτ).1
        have hz := hind (rowOf idx) (List.mem_finRange _)
        rw [Clause.eval_eq_true_iff] at hz
        rcases hz with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp_all
  rw [isPropagationComplete_atMostOneIndicator_iff henc]
  have hedge_r : ∀ idx : Fin n,
      [(Sum.inl (Sum.inl idx), false), (rVar (rowOf idx), true)] ∈
        amoIndicatorGridCNF' n p hp hnp := fun idx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by simp [rVar, rowOf]⟩)))
  have hedge_c : ∀ idx : Fin n,
      [(Sum.inl (Sum.inl idx), false), (cVar (colOf idx), true)] ∈
        amoIndicatorGridCNF' n p hp hnp := fun idx =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by simp [cVar, colOf]⟩)))
  have hind_mem : ∀ i : Fin p,
      [(rVar i, false), (Sum.inl (Sum.inr ()), true)] ∈
        amoIndicatorGridCNF' n p hp hnp := fun i =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange i))))
  have hrow_sub : ∀ c ∈ (seqCounterAMO p).relabel (Sum.elim rVar sRVar),
      c ∈ amoIndicatorGridCNF' n p hp hnp := fun c hc =>
    List.mem_append_left _ (List.mem_append_right _ hc)
  have hcol_sub : ∀ c ∈ (seqCounterAMO p).relabel (Sum.elim cVar sCVar),
      c ∈ amoIndicatorGridCNF' n p hp hnp := fun c hc =>
    List.mem_append_right _ hc
  refine ⟨fun a b hab => ?_, fun a => ?_, fun a => ?_⟩
  · set ψ := addAssumptions (amoIndicatorGridCNF' n p hp hnp) [(Sum.inl a, true)]
    have hxa : UnitForced ψ (Sum.inl (Sum.inl a), true) :=
      unitForced_addAssumptions_mem _ List.mem_cons_self
    have hra : UnitForced ψ (rVar (rowOf a), true) :=
      unitForced_of_binary (l₁ := (Sum.inl (Sum.inl a), true))
        (by dsimp [Std.Sat.Literal.negate]; exact List.mem_append_left _ (hedge_r a)) hxa
    have hca : UnitForced ψ (cVar (colOf a), true) :=
      unitForced_of_binary (l₁ := (Sum.inl (Sum.inl a), true))
        (by dsimp [Std.Sat.Literal.negate]; exact List.mem_append_left _ (hedge_c a)) hxa
    by_cases hrr : rowOf a = rowOf b
    · have hcc : colOf a ≠ colOf b := fun hc => hab (hpair_inj a b hrr hc)
      have hpc := (isPropagationComplete_atMostOne_iff (encodes_seqCounterAMO p)).mp
        (isPropagationComplete_seqCounterAMO p) (colOf a) (colOf b) hcc
      have hrel := hpc.relabel (Sum.elim cVar sCVar)
      have hsub : ∀ c ∈ (addAssumptions (seqCounterAMO p) [(colOf a, true)]).relabel
          (Sum.elim cVar sCVar), c ∈ ψ ++ [[(cVar (colOf a), true)]] := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hc₀ with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _
            (hcol_sub _ (List.mem_map_of_mem h1)))
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
          subst h2
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hncb : UnitForced ψ (cVar (colOf b), false) :=
        unitForced_cut hca (hrel.mono hsub)
      exact unitForced_of_binary_left (List.mem_append_left _ (hedge_c b))
        (by simpa [Std.Sat.Literal.negate] using hncb)
    · have hpc := (isPropagationComplete_atMostOne_iff (encodes_seqCounterAMO p)).mp
        (isPropagationComplete_seqCounterAMO p) (rowOf a) (rowOf b) hrr
      have hrel := hpc.relabel (Sum.elim rVar sRVar)
      have hsub : ∀ c ∈ (addAssumptions (seqCounterAMO p) [(rowOf a, true)]).relabel
          (Sum.elim rVar sRVar), c ∈ ψ ++ [[(rVar (rowOf a), true)]] := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hc₀ with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _
            (hrow_sub _ (List.mem_map_of_mem h1)))
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
          subst h2
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hnrb : UnitForced ψ (rVar (rowOf b), false) :=
        unitForced_cut hra (hrel.mono hsub)
      exact unitForced_of_binary_left (List.mem_append_left _ (hedge_r b))
        (by simpa [Std.Sat.Literal.negate] using hnrb)
  · set ψ := addAssumptions (amoIndicatorGridCNF' n p hp hnp) [(Sum.inl a, true)]
    have hxa : UnitForced ψ (Sum.inl (Sum.inl a), true) :=
      unitForced_addAssumptions_mem _ List.mem_cons_self
    have hra : UnitForced ψ (rVar (rowOf a), true) :=
      unitForced_of_binary (l₁ := (Sum.inl (Sum.inl a), true))
        (by dsimp [Std.Sat.Literal.negate]; exact List.mem_append_left _ (hedge_r a)) hxa
    exact unitForced_of_binary (l₁ := (rVar (rowOf a), true))
      (List.mem_append_left _ (hind_mem (rowOf a))) hra
  · set ψ := addAssumptions (amoIndicatorGridCNF' n p hp hnp) [(Sum.inr (), false)]
    have hnz : UnitForced ψ (Sum.inl (Sum.inr ()), false) :=
      unitForced_addAssumptions_mem _ List.mem_cons_self
    have hnra : UnitForced ψ (rVar (rowOf a), false) :=
      unitForced_of_binary_left (List.mem_append_left _ (hind_mem (rowOf a)))
        (by simpa [Std.Sat.Literal.negate] using hnz)
    exact unitForced_of_binary_left (List.mem_append_left _ (hedge_r a))
      (by simpa [Std.Sat.Literal.negate] using hnra)

/-- Explicit propagation-complete encoding of `atMostOneIndicator n` with `≤ 2n + 14√n` clauses
and `≤ 8√n` auxiliary variables. -/
theorem amoIndicator_explicit (n : ℕ) :
    ∃ (m : ℕ) (φ : CNF ((Fin n ⊕ Unit) ⊕ Fin m)),
      IsPropagationComplete (atMostOneIndicator n) φ ∧
      (φ.length : ℝ) ≤ 2 * (n : ℝ) + 14 * Real.sqrt n ∧
      (m : ℝ) ≤ 8 * Real.sqrt n := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, [], ?_, by simp, by simp⟩
    have henc : Encodes (atMostOneIndicator 0) ([] : CNF ((Fin 0 ⊕ Unit) ⊕ Fin 0)) := by
      rw [encodes_iff]
      intro τ
      rw [atMostOneIndicator_eq_true_iff]
      simp only [CNF.eval_nil, exists_const, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [isPropagationComplete_atMostOneIndicator_iff henc]
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let p : ℕ := Nat.ceil (Real.sqrt n)
    have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hn1
    have hp_ge : Real.sqrt n ≤ (p : ℝ) := Nat.le_ceil _
    have hp_pos : 0 < p := by
      have : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_ge
      exact_mod_cast this
    have hnp : n ≤ p * p := by
      have hreal : (n : ℝ) ≤ (p : ℝ) * (p : ℝ) := by
        calc
          (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul hp_ge hp_ge (by positivity) (by positivity)
      exact_mod_cast hreal
    have hp_le : (p : ℝ) ≤ 2 * Real.sqrt n := by
      have hlt : (p : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    let eAux : IndAux p ≃ Fin (4 * p) :=
      (Fintype.equivFin (IndAux p)).trans (finCongr (by simp [IndAux]; omega))
    let φ0 := amoIndicatorGridCNF' n p hp_pos hnp
    let φ := relabelEnc (Equiv.refl (Fin n ⊕ Unit)) eAux φ0
    have hpc0 := isPropagationComplete_amoIndicatorGridCNF' n p hp_pos hnp
    have henc : Encodes (atMostOneIndicator n) φ :=
      encodes_relabelEnc (Equiv.refl _) eAux hpc0.1
    have hpc : IsPropagationComplete (atMostOneIndicator n) φ := by
      rw [isPropagationComplete_atMostOneIndicator_iff henc]
      have h0 := (isPropagationComplete_atMostOneIndicator_iff hpc0.1).mp hpc0
      have hlift : ∀ {L : List (Literal (Fin n ⊕ Unit))} {ℓ : Literal (Fin n ⊕ Unit)},
          UnitForced (addAssumptions φ0 L) (inlLit ℓ) →
          UnitForced (addAssumptions φ L) (inlLit ℓ) := by
        intro L ℓ hf
        have hrel := hf.relabel (Sum.map id eAux)
        have hsub : ∀ c ∈ (addAssumptions φ0 L).relabel (Sum.map id eAux),
            c ∈ addAssumptions φ L := by
          intro c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_append.mp hc₀ with h1 | h2
          · exact List.mem_append_left _ (List.mem_map_of_mem h1)
          · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h2
            exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
        exact hrel.mono hsub
      exact ⟨fun i j hij => hlift (h0.1 i j hij), fun i => hlift (h0.2.1 i),
        fun i => hlift (h0.2.2 i)⟩
    refine ⟨4 * p, φ, hpc, ?_, ?_⟩
    · have hlen : φ.length ≤ 2 * n + 7 * p := by
        simpa [φ] using length_amoIndicatorGridCNF'_le n p hp_pos hnp
      have hlenR : (φ.length : ℝ) ≤ 2 * (n : ℝ) + 7 * (p : ℝ) := by exact_mod_cast hlen
      linarith
    · push_cast
      linarith

/-- **Lemma `lem-amo-indicator`** (`main.tex:344-346`, `appendix/amo_proofs.tex:3-11`):
There is a propagation-complete encoding of the `AtMostOne'(x₁, ..., xₙ; z)` constraint using
`2n + O(√n)` clauses and `O(√n)` auxiliary variables. -/
theorem lem_amo_indicator :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ (m : ℕ) (φ : CNF ((Fin n ⊕ Unit) ⊕ Fin m)),
        IsPropagationComplete (atMostOneIndicator n) φ ∧
        (φ.length : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt n ∧
        (m : ℝ) ≤ C * Real.sqrt n := by
  refine ⟨14, by norm_num, fun n => ?_⟩
  obtain ⟨m, φ, hpc, hcl, hm⟩ := amoIndicator_explicit n
  refine ⟨m, φ, hpc, hcl, ?_⟩
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  linarith

/-! ### Theorem `thm:am1` — Multipartite Encoding (`main.tex:195-197, 354-366`) -/

private theorem rpow_sixth_bounds {n : ℕ} (hn : 1 ≤ n) :
    let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
    1 ≤ x ∧ x * x = (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      x * x * x = Real.sqrt n ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hn1 (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
      ← Real.rpow_add (by positivity : (0 : ℝ) < n), Real.sqrt_eq_rpow]
    norm_num
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num

/-- **Theorem `thm:am1` (Multipartite Encoding)** (`main.tex:195-197, 354-366`):
There exists a propagation-complete encoding for `AtMostOne(x₁, ..., xₙ)` using
`2n + 2√(2n) + O(n^(1/3))` clauses and `√(2n) + O(n^(1/3))` auxiliary variables. -/
theorem thm_am1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
        IsPropagationComplete (atMostOne n) φ ∧
        (φ.length : ℝ) ≤ 2 * (n : ℝ) + 2 * Real.sqrt (2 * n) + C * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        (m : ℝ) ≤ Real.sqrt (2 * n) + C * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨200, by norm_num, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, [], ?_, by simp, by simp⟩
    have henc : Encodes (atMostOne 0) ([] : CNF (Fin 0 ⊕ Fin 0)) := by
      rw [encodes_iff]
      intro τ
      rw [atMostOne_eq_true_iff]
      simp only [CNF.eval_nil, exists_const, iff_true]
      exact fun i => Fin.elim0 i
    rw [isPropagationComplete_atMostOne_iff henc]
    exact fun i => Fin.elim0 i
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    obtain ⟨hx1, hx2, hx3, h13_23⟩ := rpow_sixth_bounds hn1
    set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
    set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    let p : ℕ := Nat.ceil x + 1
    let q : ℕ := Nat.ceil (Real.sqrt 2 * y)
    have hp_ge : x + 1 ≤ (p : ℝ) := by
      push_cast [p]; linarith [Nat.le_ceil x]
    have hp_le : (p : ℝ) ≤ x + 2 := by
      push_cast [p]; linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)]
    have hq_ge : Real.sqrt 2 * y ≤ (q : ℝ) := Nat.le_ceil _
    have hq_le : (q : ℝ) ≤ Real.sqrt 2 * y + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h2n_eq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (x * y) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hx3, ← hx2]
      ring
    have hedge_card : n ≤ Fintype.card (MultipartiteEdge p q) := by
      rw [card_multipartiteEdge]
      have hdiv : 2 ∣ p * (p - 1) := Nat.even_mul_pred_self p |>.two_dvd
      have hreal : 2 * (n : ℝ) ≤ (p * (p - 1) : ℕ) * (q * q : ℕ) := by
        have hp1 : x ≤ ((p - 1 : ℕ) : ℝ) := by
          have : p - 1 = Nat.ceil x := by simp [p]
          rw [this]; exact Nat.le_ceil x
        have hpp : y ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
          rw [← hx2]
          exact mul_le_mul (by linarith) hp1 (by linarith) (by linarith)
        have hqq : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) * (q : ℝ) := by
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hy2 : y * y = (n : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num
          calc
            2 * (n : ℝ) ^ ((2 : ℝ) / 3) = (Real.sqrt 2 * y) * (Real.sqrt 2 * y) := by
              rw [← hy2]; nlinarith [hsq2]
            _ ≤ (q : ℝ) * (q : ℝ) := mul_le_mul hq_ge hq_ge (by positivity) (by positivity)
        have hprod : 2 * (n : ℝ) ≤ ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * ((q : ℝ) * (q : ℝ)) := by
          calc
            2 * (n : ℝ) = y * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by linarith [h13_23]
            _ ≤ ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * ((q : ℝ) * (q : ℝ)) :=
              mul_le_mul hpp hqq (by positivity) (by positivity)
        simpa [Nat.cast_mul] using hprod
      have hnat : 2 * n ≤ p * (p - 1) * (q * q) := by exact_mod_cast hreal
      obtain ⟨t, ht⟩ := hdiv
      rw [ht] at hnat ⊢
      have : 2 * t / 2 = t := Nat.mul_div_right t (by norm_num)
      rw [this]
      nlinarith
    -- Assign each input variable `i : Fin n` to a distinct edge of the complete `p`-partite graph.
    let edgeOf : Fin n → MultipartiteEdge p q :=
      fun i => (Fintype.equivFin (MultipartiteEdge p q)).symm (Fin.castLE hedge_card i)
    have hedgeOf_inj : Function.Injective edgeOf := by
      intro a b h
      have h1 := (Fintype.equivFin (MultipartiteEdge p q)).symm.injective h
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    -- Obtain the propagation-complete `AtMostOne'` gadget for a single part of size `q`.
    obtain ⟨mInd, φInd, hpcInd, hlenInd, hmInd⟩ := amoIndicator_explicit q
    -- Auxiliary variable type: vertex vars `Fin p × Fin q`, part indicators `Fin p`,
    -- per-part `AtMostOne'` aux vars `Fin p × Fin mInd`, and `seqCounterAMT p` aux vars.
    let Aux := ((Fin p × Fin q) ⊕ Fin p) ⊕ ((Fin p × Fin mInd) ⊕ (Fin p ⊕ Fin p))
    let vVar (u : Fin p × Fin q) : Fin n ⊕ Aux := Sum.inr (Sum.inl (Sum.inl u))
    let zVar (k : Fin p) : Fin n ⊕ Aux := Sum.inr (Sum.inl (Sum.inr k))
    let indAuxVar (k : Fin p) (a : Fin mInd) : Fin n ⊕ Aux :=
      Sum.inr (Sum.inr (Sum.inl (k, a)))
    let amtAuxVar (a : Fin p ⊕ Fin p) : Fin n ⊕ Aux := Sum.inr (Sum.inr (Sum.inr a))
    let partMap (k : Fin p) : (Fin q ⊕ Unit) ⊕ Fin mInd → Fin n ⊕ Aux :=
      Sum.elim (Sum.elim (fun j => vVar (k, j)) (fun _ => zVar k)) (indAuxVar k)
    let edgeClauses : CNF (Fin n ⊕ Aux) :=
      (List.finRange n).flatMap fun i =>
        [ [(Sum.inl i, false), (vVar (edgeOf i).fst, true)],
          [(Sum.inl i, false), (vVar (edgeOf i).snd, true)] ]
    let partClauses : CNF (Fin n ⊕ Aux) :=
      (List.finRange p).flatMap fun k => φInd.relabel (partMap k)
    let amtClauses : CNF (Fin n ⊕ Aux) :=
      (seqCounterAMT p).relabel (Sum.elim zVar amtAuxVar)
    let φ0 : CNF (Fin n ⊕ Aux) := edgeClauses ++ partClauses ++ amtClauses
    -- Prove `Encodes (atMostOne n) φ0`.
    have henc0 : Encodes (atMostOne n) φ0 := by
      rw [encodes_iff]
      intro τ
      rw [atMostOne_eq_true_iff]
      constructor
      · intro hamo
        let vAssign : Fin p × Fin q → Bool := fun u =>
          decide (∃ i : Fin n, τ i = true ∧ ((edgeOf i).fst = u ∨ (edgeOf i).snd = u))
        let zAssign : Fin p → Bool := fun k =>
          decide (∃ j : Fin q, vAssign (k, j) = true)
        have hpart_ok : ∀ k : Fin p,
            atMostOneIndicator q (Sum.elim (fun j => vAssign (k, j)) (fun _ => zAssign k)) =
              true := by
          intro k
          rw [atMostOneIndicator_eq_true_iff]
          constructor
          · intro j₁ j₂ h₁ h₂
            simp only [Sum.elim_inl, vAssign, decide_eq_true_eq] at h₁ h₂
            obtain ⟨i₁, hi₁, hu₁⟩ := h₁
            obtain ⟨i₂, hi₂, hu₂⟩ := h₂
            have heq := hamo i₁ i₂ hi₁ hi₂
            subst heq
            rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂
            · exact congrArg Prod.snd (hu₁.symm.trans hu₂)
            · have hlt := (edgeOf i₁).part_lt
              rw [hu₁, hu₂] at hlt
              exact absurd hlt (lt_irrefl k)
            · have hlt := (edgeOf i₁).part_lt
              rw [hu₁, hu₂] at hlt
              exact absurd hlt (lt_irrefl k)
            · exact congrArg Prod.snd (hu₁.symm.trans hu₂)
          · intro j hj
            simp only [Sum.elim_inl] at hj
            simp only [Sum.elim_inr, zAssign, decide_eq_true_eq]
            exact ⟨j, hj⟩
        have hpart_sat : ∀ k : Fin p, ∃ σk : Fin mInd → Bool,
            φInd.eval (Sum.elim (Sum.elim (fun j => vAssign (k, j)) (fun _ => zAssign k)) σk) =
              true := fun k => (encodes_iff.mp hpcInd.1 _).mp (hpart_ok k)
        choose σPart hσPart using hpart_sat
        have hz_amt : atMostTwo p zAssign = true := by
          rw [atMostTwo_eq_true_iff]
          rintro k₁ k₂ k₃ h12 h13 h23 ⟨hk₁, hk₂, hk₃⟩
          simp only [zAssign, vAssign, decide_eq_true_eq] at hk₁ hk₂ hk₃
          obtain ⟨j₁, i₁, hi₁, hu₁⟩ := hk₁
          obtain ⟨j₂, i₂, hi₂, hu₂⟩ := hk₂
          obtain ⟨j₃, i₃, hi₃, hu₃⟩ := hk₃
          have heq12 := hamo i₁ i₂ hi₁ hi₂
          have heq13 := hamo i₁ i₃ hi₁ hi₃
          subst heq12 heq13
          rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂ <;> rcases hu₃ with hu₃ | hu₃
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h13 (congrArg Prod.fst (hu₁.symm.trans hu₃))
          · exact h23 (congrArg Prod.fst (hu₂.symm.trans hu₃))
          · exact h23 (congrArg Prod.fst (hu₂.symm.trans hu₃))
          · exact h13 (congrArg Prod.fst (hu₁.symm.trans hu₃))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
        obtain ⟨σAMT, hσAMT⟩ := (encodes_iff.mp (encodes_seqCounterAMT p) zAssign).mp hz_amt
        let σ : Aux → Bool :=
          Sum.elim (Sum.elim vAssign zAssign) (Sum.elim (fun ka => σPart ka.1 ka.2) σAMT)
        refine ⟨σ, ?_⟩
        simp only [φ0, CNF.eval_append, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [CNF.eval_flatMap_eq_true_iff]
          intro i _
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
          constructor
          · rw [Clause.eval_eq_true_iff]
            cases hτ : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
            | true =>
              refine ⟨(vVar (edgeOf i).fst, true), by simp [vVar], ?_⟩
              simp only [vVar, Sum.elim_inr, σ, Sum.elim_inl, vAssign, decide_eq_true_eq]
              exact ⟨i, hτ, Or.inl rfl⟩
          · rw [Clause.eval_eq_true_iff]
            cases hτ : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
            | true =>
              refine ⟨(vVar (edgeOf i).snd, true), by simp [vVar], ?_⟩
              simp only [vVar, Sum.elim_inr, σ, Sum.elim_inl, vAssign, decide_eq_true_eq]
              exact ⟨i, hτ, Or.inr rfl⟩
        · rw [CNF.eval_flatMap_eq_true_iff]
          intro k _
          rw [CNF.eval_relabel]
          have hcomp : Sum.elim τ σ ∘ partMap k =
              Sum.elim (Sum.elim (fun j => vAssign (k, j)) (fun _ => zAssign k)) (σPart k) := by
            funext w; rcases w with (j | ⟨⟩) | a <;> rfl
          rw [hcomp]
          exact hσPart k
        · rw [CNF.eval_relabel]
          have hcomp : Sum.elim τ σ ∘ Sum.elim zVar amtAuxVar = Sum.elim zAssign σAMT := by
            funext w; cases w <;> rfl
          rw [hcomp]
          exact hσAMT
      · rintro ⟨σ, hσ⟩ a b ha hb
        simp only [φ0, CNF.eval_append, Bool.and_eq_true] at hσ
        obtain ⟨⟨hedge, hparts⟩, hamt⟩ := hσ
        rw [CNF.eval_flatMap_eq_true_iff] at hedge hparts
        let vVal : Fin p × Fin q → Bool := fun u => σ (Sum.inl (Sum.inl u))
        let zVal : Fin p → Bool := fun k => σ (Sum.inl (Sum.inr k))
        have he_imp : ∀ i : Fin n, τ i = true →
            vVal (edgeOf i).fst = true ∧ vVal (edgeOf i).snd = true := by
          intro i hi
          have h := hedge i (List.mem_finRange i)
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at h
          constructor
          · rcases (Clause.eval_eq_true_iff _ _).mp h.1 with ⟨l, hl, hval⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp_all [vVar, vVal]
          · rcases (Clause.eval_eq_true_iff _ _).mp h.2 with ⟨l, hl, hval⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp_all [vVar, vVal]
        have hpart_valid : ∀ k : Fin p,
            (∀ j₁ j₂ : Fin q, vVal (k, j₁) = true → vVal (k, j₂) = true → j₁ = j₂) ∧
            (∀ j : Fin q, vVal (k, j) = true → zVal k = true) := by
          intro k
          have hk := hparts k (List.mem_finRange k)
          rw [CNF.eval_relabel] at hk
          have hcomp : Sum.elim τ σ ∘ partMap k =
              Sum.elim (Sum.elim (fun j => vVal (k, j)) (fun _ => zVal k))
                (fun r => σ (Sum.inr (Sum.inl (k, r)))) := by
            funext w; rcases w with (j | ⟨⟩) | r <;> rfl
          rw [hcomp] at hk
          have hok := (encodes_iff.mp hpcInd.1 _).mpr ⟨_, hk⟩
          simpa [atMostOneIndicator_eq_true_iff] using hok
        have hz_valid : atMostTwo p zVal = true := by
          rw [CNF.eval_relabel] at hamt
          have hcomp : Sum.elim τ σ ∘ Sum.elim zVar amtAuxVar =
              Sum.elim zVal (fun r => σ (Sum.inr (Sum.inr r))) := by
            funext w; cases w <;> rfl
          rw [hcomp] at hamt
          exact (encodes_iff.mp (encodes_seqCounterAMT p) _).mpr ⟨_, hamt⟩
        have ha1 := (he_imp a ha).1
        have ha2 := (he_imp a ha).2
        have hb1 := (he_imp b hb).1
        have hb2 := (he_imp b hb).2
        set u1 := (edgeOf a).fst
        set u2 := (edgeOf a).snd
        set w1 := (edgeOf b).fst
        set w2 := (edgeOf b).snd
        have hu12 : u1.1 < u2.1 := (edgeOf a).part_lt
        have hw12 : w1.1 < w2.1 := (edgeOf b).part_lt
        have hza1 : zVal u1.1 = true := (hpart_valid u1.1).2 u1.2 ha1
        have hza2 : zVal u2.1 = true := (hpart_valid u2.1).2 u2.2 ha2
        have hzb1 : zVal w1.1 = true := (hpart_valid w1.1).2 w1.2 hb1
        have hzb2 : zVal w2.1 = true := (hpart_valid w2.1).2 w2.2 hb2
        have hw1_in : w1.1 = u1.1 ∨ w1.1 = u2.1 := by
          by_contra hnot
          push Not at hnot
          exact (atMostTwo_eq_true_iff.mp hz_valid) u1.1 u2.1 w1.1
            (ne_of_lt hu12) (Ne.symm hnot.1) (Ne.symm hnot.2) ⟨hza1, hza2, hzb1⟩
        have hw2_in : w2.1 = u1.1 ∨ w2.1 = u2.1 := by
          by_contra hnot
          push Not at hnot
          exact (atMostTwo_eq_true_iff.mp hz_valid) u1.1 u2.1 w2.1
            (ne_of_lt hu12) (Ne.symm hnot.1) (Ne.symm hnot.2) ⟨hza1, hza2, hzb2⟩
        have hpart_eq1 : w1.1 = u1.1 := by
          rcases hw1_in with h1 | h1 <;> rcases hw2_in with h2 | h2
          · exact h1
          · exact h1
          · exfalso; rw [h1, h2] at hw12; exact lt_asymm hu12 hw12
          · exfalso; rw [h1, h2] at hw12; exact lt_irrefl _ hw12
        have hpart_eq2 : w2.1 = u2.1 := by
          rcases hw2_in with h2 | h2
          · exfalso; rw [hpart_eq1, h2] at hw12; exact lt_irrefl _ hw12
          · exact h2
        have huw1 : w1 = u1 := by
          apply Prod.ext hpart_eq1
          have hb1' : vVal (u1.1, w1.2) = true := hpart_eq1 ▸ hb1
          exact (hpart_valid u1.1).1 w1.2 u1.2 hb1' ha1
        have huw2 : w2 = u2 := by
          apply Prod.ext hpart_eq2
          have hb2' : vVal (u2.1, w2.2) = true := hpart_eq2 ▸ hb2
          exact (hpart_valid u2.1).1 w2.2 u2.2 hb2' ha2
        exact hedgeOf_inj (MultipartiteEdge.ext huw1.symm huw2.symm)
    -- Prove `IsPropagationComplete (atMostOne n) φ0`.
    have hpc0 : IsPropagationComplete (atMostOne n) φ0 := by
      rw [isPropagationComplete_atMostOne_iff henc0]
      intro a b hab
      set ψ := addAssumptions φ0 [(a, true)]
      have hedge_mem1 : ∀ i : Fin n, [(Sum.inl i, false), (vVar (edgeOf i).fst, true)] ∈ ψ :=
        fun i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)))
      have hedge_mem2 : ∀ i : Fin n, [(Sum.inl i, false), (vVar (edgeOf i).snd, true)] ∈ ψ :=
        fun i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)))
      have hpart_sub : ∀ (k : Fin p) c, c ∈ φInd.relabel (partMap k) → c ∈ ψ := fun k c hc =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc⟩)))
      have hamt_sub : ∀ c, c ∈ (seqCounterAMT p).relabel (Sum.elim zVar amtAuxVar) → c ∈ ψ :=
        fun c hc => List.mem_append_left _ (List.mem_append_right _ hc)
      have hxa : UnitForced ψ (Sum.inl a, true) :=
        unitForced_addAssumptions_mem _ List.mem_cons_self
      set u1 := (edgeOf a).fst
      set u2 := (edgeOf a).snd
      have hvu1 : UnitForced ψ (vVar u1, true) :=
        unitForced_of_binary (l₁ := (Sum.inl a, true))
          (by simpa [Std.Sat.Literal.negate] using hedge_mem1 a) hxa
      have hvu2 : UnitForced ψ (vVar u2, true) :=
        unitForced_of_binary (l₁ := (Sum.inl a, true))
          (by simpa [Std.Sat.Literal.negate] using hedge_mem2 a) hxa
      have hIndProps := (isPropagationComplete_atMostOneIndicator_iff hpcInd.1).mp hpcInd
      have hpart_step1 : ∀ (k : Fin p) (j₁ j₂ : Fin q), j₁ ≠ j₂ →
          UnitForced ψ (vVar (k, j₁), true) → UnitForced ψ (vVar (k, j₂), false) := by
        intro k j₁ j₂ hj hv
        have hf := (hIndProps.1 j₁ j₂ hj).relabel (partMap k)
        have hsub : ∀ c ∈ (addAssumptions φInd [(Sum.inl j₁, true)]).relabel (partMap k),
            c ∈ ψ ++ [[(vVar (k, j₁), true)]] := by
          intro c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_append.mp hc₀ with h1 | h2
          · exact List.mem_append_left _ (hpart_sub k _ (List.mem_map_of_mem h1))
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            subst h2
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        exact unitForced_cut hv (hf.mono hsub)
      have hpart_step2 : ∀ (k : Fin p) (j : Fin q),
          UnitForced ψ (vVar (k, j), true) → UnitForced ψ (zVar k, true) := by
        intro k j hv
        have hf := (hIndProps.2.1 j).relabel (partMap k)
        have hsub : ∀ c ∈ (addAssumptions φInd [(Sum.inl j, true)]).relabel (partMap k),
            c ∈ ψ ++ [[(vVar (k, j), true)]] := by
          intro c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_append.mp hc₀ with h1 | h2
          · exact List.mem_append_left _ (hpart_sub k _ (List.mem_map_of_mem h1))
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            subst h2
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        exact unitForced_cut hv (hf.mono hsub)
      have hpart_step3 : ∀ (k : Fin p) (j : Fin q),
          UnitForced ψ (zVar k, false) → UnitForced ψ (vVar (k, j), false) := by
        intro k j hz
        have hf := (hIndProps.2.2 j).relabel (partMap k)
        have hsub : ∀ c ∈ (addAssumptions φInd [(Sum.inr (), false)]).relabel (partMap k),
            c ∈ ψ ++ [[(zVar k, false)]] := by
          intro c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          rcases List.mem_append.mp hc₀ with h1 | h2
          · exact List.mem_append_left _ (hpart_sub k _ (List.mem_map_of_mem h1))
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            subst h2
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        exact unitForced_cut hz (hf.mono hsub)
      have hz1 : UnitForced ψ (zVar u1.1, true) := hpart_step2 u1.1 u1.2 hvu1
      have hz2 : UnitForced ψ (zVar u2.1, true) := hpart_step2 u2.1 u2.2 hvu2
      have hnv : ∀ u : Fin p × Fin q, u ≠ u1 → u ≠ u2 → UnitForced ψ (vVar u, false) := by
        intro u hu1 hu2
        by_cases hk1 : u.1 = u1.1
        · have hjne : u1.2 ≠ u.2 := fun hj => hu1 (Prod.ext hk1 hj.symm)
          have := hpart_step1 u1.1 u1.2 u.2 hjne hvu1
          rwa [show (u1.1, u.2) = u from Prod.ext hk1.symm rfl] at this
        · by_cases hk2 : u.1 = u2.1
          · have hjne : u2.2 ≠ u.2 := fun hj => hu2 (Prod.ext hk2 hj.symm)
            have := hpart_step1 u2.1 u2.2 u.2 hjne hvu2
            rwa [show (u2.1, u.2) = u from Prod.ext hk2.symm rfl] at this
          · have hamt_pc := (isPropagationComplete_atMostTwo_iff (encodes_seqCounterAMT p)).mp
              (isPropagationComplete_seqCounterAMT p) u1.1 u2.1 u.1
              (ne_of_lt (edgeOf a).part_lt) (Ne.symm hk1) (Ne.symm hk2)
            have hrel := hamt_pc.relabel (Sum.elim zVar amtAuxVar)
            have hsub : ∀ c ∈ (addAssumptions (seqCounterAMT p)
                [(u1.1, true), (u2.1, true)]).relabel (Sum.elim zVar amtAuxVar),
                c ∈ (ψ ++ [[(zVar u1.1, true)]]) ++ [[(zVar u2.1, true)]] := by
              intro c hc
              obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
              rcases List.mem_append.mp hc₀ with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_left _
                  (hamt_sub _ (List.mem_map_of_mem h1)))
              · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at h2
                rcases h2 with rfl | rfl
                · exact List.mem_append_left _
                    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            have hnz : UnitForced ψ (zVar u.1, false) :=
              unitForced_cut hz1 (unitForced_cut (hz2.mono fun c hc => List.mem_append_left _ hc)
                (hrel.mono hsub))
            exact hpart_step3 u.1 u.2 hnz
      -- At least one endpoint of `edgeOf b` differs from both `u1` and `u2`.
      set w1 := (edgeOf b).fst
      set w2 := (edgeOf b).snd
      by_cases hw1 : w1 ≠ u1 ∧ w1 ≠ u2
      · exact unitForced_of_binary_left (hedge_mem1 b)
          (by simpa [Std.Sat.Literal.negate] using hnv w1 hw1.1 hw1.2)
      · have hw2 : w2 ≠ u1 ∧ w2 ≠ u2 := by
          have hw1' : w1 = u1 ∨ w1 = u2 := by tauto
          rcases hw1' with h1 | h1
          · constructor
            · intro h2
              have hlt : w1.1 < w2.1 := (edgeOf b).part_lt
              rw [h1, h2] at hlt
              exact lt_irrefl _ hlt
            · intro h2
              exact hab (hedgeOf_inj (MultipartiteEdge.ext h1.symm h2.symm))
          · constructor
            · intro h2
              have hlt1 : u1.1 < u2.1 := (edgeOf a).part_lt
              have hlt2 : w1.1 < w2.1 := (edgeOf b).part_lt
              rw [h1, h2] at hlt2
              exact lt_asymm hlt1 hlt2
            · intro h2
              have hlt2 : w1.1 < w2.1 := (edgeOf b).part_lt
              rw [h1, h2] at hlt2
              exact lt_irrefl _ hlt2
        exact unitForced_of_binary_left (hedge_mem2 b)
          (by simpa [Std.Sat.Literal.negate] using hnv w2 hw2.1 hw2.2)
    -- Relabel `Aux` to `Fin (p * q + p + (p * mInd + (p + p)))`.
    let mTotal : ℕ := p * q + p + (p * mInd + (p + p))
    have hcardAux : Fintype.card Aux = mTotal := by
      simp [Aux, mTotal, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    let eAux : Aux ≃ Fin mTotal := (Fintype.equivFin Aux).trans (finCongr hcardAux)
    let φ := relabelEnc (Equiv.refl (Fin n)) eAux φ0
    have henc : Encodes (atMostOne n) φ :=
      encodes_relabelEnc (Equiv.refl _) eAux henc0
    have hpc : IsPropagationComplete (atMostOne n) φ := by
      rw [isPropagationComplete_atMostOne_iff henc]
      have h0 := (isPropagationComplete_atMostOne_iff henc0).mp hpc0
      intro i j hij
      have hrel := (h0 i j hij).relabel (Sum.map id eAux)
      have hsub : ∀ c ∈ (addAssumptions φ0 [(i, true)]).relabel (Sum.map id eAux),
          c ∈ addAssumptions φ [(i, true)] := by
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hc₀ with h1 | h2
        · exact List.mem_append_left _ (List.mem_map_of_mem h1)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
          subst h2
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      exact hrel.mono hsub
    -- Bound the clause count and auxiliary variable count.
    have hlen_edge : edgeClauses.length = 2 * n := by
      simp only [edgeClauses, List.length_flatMap]
      have hrep : ((List.finRange n).map fun i : Fin n =>
          ([[(Sum.inl i, false), (vVar (edgeOf i).fst, true)],
            [(Sum.inl i, false), (vVar (edgeOf i).snd, true)]] : CNF (Fin n ⊕ Aux)).length) =
          List.replicate n 2 := by
        apply List.ext_getElem <;> simp
      rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
    have hlen_part : partClauses.length = p * φInd.length := by
      simp only [partClauses, List.length_flatMap]
      have hrep : ((List.finRange p).map fun k : Fin p =>
          (φInd.relabel (partMap k)).length) = List.replicate p φInd.length := by
        apply List.ext_getElem <;> simp [CNF.relabel]
      rw [hrep, List.sum_replicate, smul_eq_mul]
    have hlen_amt : amtClauses.length ≤ 5 * p := by
      simpa [amtClauses, CNF.relabel] using length_seqCounterAMT_le p
    have hlen_tot : φ.length ≤ 2 * n + p * φInd.length + 5 * p := by
      have : φ.length = edgeClauses.length + partClauses.length + amtClauses.length := by
        simp [φ, φ0, List.length_append, Nat.add_assoc]
      omega
    -- Numeric inequalities in `ℝ`.
    have hsq2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hy_ge1 : 1 ≤ y := by rw [← hx2]; nlinarith only [hx1]
    have hx_le_y : x ≤ y := by rw [← hx2]; nlinarith only [hx1]
    have hq_le_3y : (q : ℝ) ≤ 3 * y := by nlinarith only [hq_le, hsq2_le, hy_ge1]
    have hsqq_le : Real.sqrt q ≤ 2 * x := by
      rw [Real.sqrt_le_left (by linarith only [hx1])]
      nlinarith only [hq_le_3y, hx2, hx1]
    have hp_le_3x : (p : ℝ) ≤ 3 * x := by linarith only [hp_le, hx1]
    have hp_le_3y : (p : ℝ) ≤ 3 * y := by linarith only [hp_le_3x, hx_le_y]
    have hpq_le : (p : ℝ) * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 7 * y := by
      rw [h2n_eq]
      have h1 : (p : ℝ) * (q : ℝ) ≤ (x + 2) * (Real.sqrt 2 * y + 1) :=
        mul_le_mul hp_le hq_le (by positivity) (by linarith only [hx1])
      nlinarith only [h1, hsq2_le, hx_le_y, hy_ge1, hx1]
    have hpsqq_le : (p : ℝ) * Real.sqrt q ≤ 6 * y := by
      have h1 : (p : ℝ) * Real.sqrt q ≤ (3 * x) * (2 * x) :=
        mul_le_mul hp_le_3x hsqq_le (Real.sqrt_nonneg _) (by linarith only [hx1])
      nlinarith only [h1, hx2]
    refine ⟨mTotal, φ, hpc, ?_, ?_⟩
    · have hlenR :
          (φ.length : ℝ) ≤ 2 * (n : ℝ) + (p : ℝ) * (φInd.length : ℝ) + 5 * (p : ℝ) := by
        exact_mod_cast hlen_tot
      have hpartR : (p : ℝ) * (φInd.length : ℝ) ≤ (p : ℝ) * (2 * (q : ℝ) + 14 * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left hlenInd (by positivity)
      linarith only [hlenR, hpartR, hpq_le, hpsqq_le, hp_le_3y, hy_ge1]
    · have hmR : (mTotal : ℝ) = (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + (p : ℝ) * (mInd : ℝ) := by
        simp only [mTotal]; push_cast; ring
      have hpm : (p : ℝ) * (mInd : ℝ) ≤ (p : ℝ) * (8 * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left hmInd (by positivity)
      linarith only [hmR, hpm, hpq_le, hpsqq_le, hp_le_3y, hy_ge1]

end Papers.arxiv_2603_28954
