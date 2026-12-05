module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.AbductionDefs
public import Papers.arxiv_2607_21183.CoveringRadius
public import Papers.arxiv_2607_21183.CloneDichotomy
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD

/-!
# Core Classical Complexity Lemmas for `RepABD(Γ)` and `RepABDsub(Γ)` (Section 4)

This module formalizes Lemmas 4.1, 4.2, and 4.4 of *Representative Sets in Propositional Abduction*
(`arXiv:2607.21183`), together with shared bit-vector Hamming-distance helpers:

- **Lemma 4.1 (`lemma_PiP2_membership`)**: `RepABD(Γ) ∈ Π^P_2` and `RepABDsub(Γ) ∈ Π^P_2`.
- **Lemma 4.2 (`lemma_sat_to_rep`)**: `SAT(Γ⁺) ∈ P → RepABD(Γ) ∈ coNP` (and `RepABDsub(Γ) ∈ coNP`).
- **Lemma 4.4 (`lemma_P1ABDcoNPhard`)**: `t ∈ ⟨Γ⟩_≠ ∨ T ∈ ⟨Γ⟩_≠ → RepABD(Γ)` is `coNP`-hard
  (with `|M| = 0`, also yielding Lemma 5.6).
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.BooleanClone Cslib.Logic.PL
  Turing.MultiTapeTM ComputableInPolyTime

private theorem list_all_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ### Expansion `Γ⁺` with Constants `F` and `T` -/

/-- Expansion of relation alphabet `Rel` by the two constant relations `F` and `T`. -/
@[expose] def plusArity {Rel : Type} (arity : Rel → ℕ) : Rel ⊕ Bool → ℕ :=
  Sum.elim arity (fun _ => 1)

/-- `plusArity` on an original relation symbol. -/
theorem plusArity_inl {Rel : Type} (arity : Rel → ℕ) (r : Rel) :
    plusArity arity (Sum.inl r) = arity r := rfl
/-- `plusArity` on an added constant symbol. -/
theorem plusArity_inr {Rel : Type} (arity : Rel → ℕ) (b : Bool) :
    plusArity arity (Sum.inr b) = 1 := rfl

/-- Semantics of the constant-expanded language `Γ⁺`. -/
@[expose] def plusSem {Rel : Type} (sem : Rel → List Bool → Bool) : Rel ⊕ Bool → List Bool → Bool :=
  Sum.elim sem (fun b bs => match bs with | [x] => x == b | _ => false)

/-- `plusSem` on an original relation symbol. -/
theorem plusSem_inl {Rel : Type} (sem : Rel → List Bool → Bool) (r : Rel) (bs : List Bool) :
    plusSem sem (Sum.inl r) bs = sem r bs := rfl
/-- `plusSem` on an added constant symbol with a singleton argument. -/
theorem plusSem_inr_singleton {Rel : Type} (sem : Rel → List Bool → Bool) (b x : Bool) :
    plusSem sem (Sum.inr b) [x] = (x == b) := rfl

/-- Binary encoding of `Rel ⊕ Bool`. -/
def encPlusRel {Rel : Type} (encRel : Rel ↪ List Bool) : (Rel ⊕ Bool) ↪ List Bool :=
  encSum encRel encBool

/-- If `langOf arity sem` is Schaefer (`IE₂`, `IV₂`, `IL₂`, or `ID₂`), then `CSPSAT(Γ⁺) ∈ P`. -/
theorem mem_P_CSPSAT_plus_of_isSchaefer {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hS : IsSchaefer (langOf arity sem)) :
    CSPSAT (plusArity arity) (plusSem sem) ∈ P (encCSP (encPlusRel encRel) encNat) := by
  refine CSPSAT.mem_P_of_hasSchaeferPolymorphism (encPlusRel encRel) (plusArity arity)
    (plusSem sem) ?_
  have hpoly := (isSchaefer_iff_exists_poly (langOf arity sem)).mp hS
  -- Each of the 4 Schaefer operations (`andOp`, `orOp`, `majorityOp`, `parity 3`) is idempotent,
  -- hence preserves both `falseRel` and `trueRel` in addition to `langOf arity sem`.
  rcases hpoly with hand | hor | hmaj | hpar
  · right; right; left
    intro r
    rcases r with r | b
    · exact hand.2 _ ⟨r, rfl⟩
    · intro M hM
      dsimp only [plusArity, Sum.elim] at M hM ⊢
      have hM' : ∀ j, M j 0 = b := fun j => by
        have h : plusSem sem (Sum.inr b) (List.ofFn (M j)) = true := hM j
        simpa [plusSem, List.ofFn_succ] using h
      change plusSem sem (Sum.inr b) (List.ofFn _) = true
      simp [plusSem, List.ofFn_succ, hM' 0, hM' 1]
  · right; right; right; left
    intro r
    rcases r with r | b
    · exact hor.2 _ ⟨r, rfl⟩
    · intro M hM
      dsimp only [plusArity, Sum.elim] at M hM ⊢
      have hM' : ∀ j, M j 0 = b := fun j => by
        have h : plusSem sem (Sum.inr b) (List.ofFn (M j)) = true := hM j
        simpa [plusSem, List.ofFn_succ] using h
      change plusSem sem (Sum.inr b) (List.ofFn _) = true
      simp [plusSem, List.ofFn_succ, hM' 0, hM' 1]
  · right; right; right; right; left
    intro r
    rcases r with r | b
    · exact hmaj.2 _ ⟨r, rfl⟩
    · intro M hM
      dsimp only [plusArity, Sum.elim] at M hM ⊢
      have hM' : ∀ j, M j 0 = b := fun j => by
        have h : plusSem sem (Sum.inr b) (List.ofFn (M j)) = true := hM j
        simpa [plusSem, List.ofFn_succ] using h
      have hmaj_const : Cslib.majority 3 (fun _ => b) = b := by cases b <;> decide
      have heq : (fun j : Fin 3 => M j 0) = fun _ => b := funext hM'
      change plusSem sem (Sum.inr b) (List.ofFn _) = true
      simp [plusSem, List.ofFn_succ, heq, hmaj_const]
  · right; right; right; right; right
    intro r
    rcases r with r | b
    · exact hpar.2 _ ⟨r, rfl⟩
    · intro M hM
      dsimp only [plusArity, Sum.elim] at M hM ⊢
      have hM' : ∀ j, M j 0 = b := fun j => by
        have h : plusSem sem (Sum.inr b) (List.ofFn (M j)) = true := hM j
        simpa [plusSem, List.ofFn_succ] using h
      have hpar_const : Cslib.parity 3 (fun _ => b) = b := by cases b <;> decide
      have heq : (fun j : Fin 3 => M j 0) = fun _ => b := funext hM'
      change plusSem sem (Sum.inr b) (List.ofFn _) = true
      simp [plusSem, List.ofFn_succ, heq, hpar_const]

/-! ### Lemma 4.1 (`lem:PiP2-membership`): `RepABD(Γ) ∈ Π^P_2` and `RepABDsub(Γ) ∈ Π^P_2` -/

/-- Helper: build an assignment `ℕ → Bool` from a variable list `vs` and a bit-list `bits`. -/
private def assignFromBits (vs : List ℕ) (bits : List Bool) (v : ℕ) : Bool :=
  match (List.range vs.length).find? fun i => vs.getD i 0 == v with
  | some i => bits.getD i false
  | none => false

private def truncToFin (k : ℕ) (bs : List Bool) : Fin (2 ^ k) :=
  ⟨ofBits ((List.range k).map fun i => bs.getD i false),
    by simpa [ofBits] using Nat.foldr_bit_lt ((List.range k).map fun i => bs.getD i false)⟩

private def encTrunc (k : ℕ) : Fin (2 ^ k) ↪ List Bool :=
  Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ encNat

/-- Polynomial-time evaluation of a fixed finite-alphabet `CSP` under `assignFromBits`, assuming
every constraint has exact arity (`bs.length = arity r`). -/
private def evalBounded {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r : Rel) (bs : List Bool) : Bool :=
  if bs.length = arity r then
    sem r ((List.range (arity r)).map fun i => bs.getD i false)
  else false

private theorem evalBounded_eq {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r : Rel) (bs : List Bool) (h : bs.length = arity r) :
    evalBounded arity sem r bs = sem r bs := by
  simp only [evalBounded, h, ↓reduceIte]
  congr 1
  refine List.ext_getElem (by simp [h]) fun i hi _ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp at hi; omega)]

private theorem computableInPolyTime_evalBounded {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime
      (fun p : Rel × List Bool => evalBounded arity sem p.1 p.2)
      (encPair encRel (encList encBool)) encBool := by
  classical
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let maxA : ℕ := Finset.univ.sup arity
  let key (p : Rel × List Bool) : Rel × Bool × Fin (2 ^ maxA) :=
    (p.1, decide (p.2.length = arity p.1), truncToFin maxA p.2)
  let evalKey (k : Rel × Bool × Fin (2 ^ maxA)) : Bool :=
    if k.2.1 then sem k.1 ((List.range (arity k.1)).map fun i => k.2.2.val.testBit i)
    else false
  have hkey_eq : ∀ p, evalBounded arity sem p.1 p.2 = evalKey (key p) := by
    intro p
    simp only [evalBounded, evalKey, key, decide_eq_true_eq]
    split_ifs with h
    · congr 1
      refine List.map_congr_left fun i hi => ?_
      have hilt : i < maxA :=
        lt_of_lt_of_le (List.mem_range.mp hi) (Finset.le_sup (Finset.mem_univ p.1))
      dsimp only [truncToFin, ofBits]
      have htb : ∀ (l : List Bool) (j : ℕ), (l.foldr Nat.bit 0).testBit j = l.getD j false := by
        intro l; induction l with
        | nil => intro j; simp
        | cons b tl ih =>
          intro j; cases j with
          | zero => simp
          | succ j => simp [Nat.testBit_bit_succ, ih]
      rw [htb]
      conv_rhs =>
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hilt),
          List.getElem_map, List.getElem_range]
    · rfl
  have htrunc : ComputableInPolyTime (fun bs : List Bool => truncToFin maxA bs)
      (encList encBool) (encTrunc maxA) := by
    have hbits : ComputableInPolyTime
        (fun bs : List Bool => (List.range maxA).map fun i => bs.getD i false)
        (encList encBool) encBits :=
      listToBits.comp (mapWithInput (const (List.range maxA))
        (listGetDWithInput (fst (encList encBool) encUnary) (snd (encList encBool) encUnary) false))
    exact of_eq (encOut := encTrunc maxA) (fun _ => rfl) |>.comp (bitsToNat.comp hbits)
  have hkey_poly : ComputableInPolyTime key (encPair encRel (encList encBool))
      (encPair encRel (encPair encBool (encTrunc maxA))) :=
    (fst encRel (encList encBool)).prod
      ((decide_eq' ((length_list encBool).comp (snd encRel (encList encBool)))
        ((of_finite arity).comp (fst encRel (encList encBool)))).prod
       (htrunc.comp (snd encRel (encList encBool))))
  convert (of_finite evalKey).comp hkey_poly using 1
  funext p; exact hkey_eq p

private theorem computableInPolyTime_assignFromBits :
    ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => assignFromBits p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encBits) encNat) encBool := by
  unfold assignFromBits
  let e1 := encPair (encList encNat) encBits
  let e2 := encPair e1 encNat
  have hvs : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.1)
      e2 (encList encNat) := (fst (encList encNat) encBits).comp (fst e1 encNat)
  have hbits : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ => p.1.2)
      e2 encBits := (snd (encList encNat) encBits).comp (fst e1 encNat)
  have hfind : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ =>
        (List.range p.1.1.length).find? fun i => p.1.1.getD i 0 == p.2)
      e2 (encOption encUnary) :=
    findWithInput (unary_range' ((length_list encNat).comp hvs))
      (beq (listGetDWithInput (hvs.comp (fst e2 encUnary)) (snd e2 encUnary) 0)
        ((snd e1 encNat).comp (fst e2 encUnary)))
  convert optionElimWithInput (body := fun p i => p.1.2.getD i false) hfind
      (const (encIn := e2) false)
    (by
      simpa only [Function.comp_def] using
        bitsGetDWithInput (hbits.comp (fst e2 encUnary)) (snd e2 encUnary) false) using 1
  funext p; cases List.find? _ _ <;> rfl

private theorem computableInPolyTime_evalAssign {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List ℕ) × List Bool =>
        p.1.1.all fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits p.1.2 p.2)))
      (encPair (encPair (encCSP encRel encNat) (encList encNat)) encBits) encBool := by
  let eA := encPair (encCSP encRel encNat) (encList encNat)
  let eP := encPair eA encBits
  let eC := encConstraint encRel encNat
  let ePC := encPair eP eC
  have hkb : ComputableInPolyTime (fun p : (CSP Rel ℕ × List ℕ) × List Bool => p.1.1)
      eP (encCSP encRel encNat) :=
        (fst (encCSP encRel encNat) (encList encNat)).comp (fst eA encBits)
  refine allWithInput hkb ?_
  have hrel := encConstraint_rel_polyTime (snd eP eC)
  have hsc := encConstraint_scope_polyTime (snd eP eC)
  have hvs : ComputableInPolyTime
      (fun q : ((CSP Rel ℕ × List ℕ) × List Bool) × Constraint Rel ℕ => q.1.1.2)
      ePC (encList encNat) :=
    ((snd (encCSP encRel encNat) (encList encNat)).comp (fst eA encBits)).comp (fst eP eC)
  have hbits : ComputableInPolyTime
      (fun q : ((CSP Rel ℕ × List ℕ) × List Bool) × Constraint Rel ℕ => q.1.2)
      ePC encBits := (snd eA encBits).comp (fst eP eC)
  have harg :=
    ((hvs.comp (fst ePC encNat)).prod (hbits.comp (fst ePC encNat))).prod (snd ePC encNat)
  have hvals : ComputableInPolyTime
      (fun q : ((CSP Rel ℕ × List ℕ) × List Bool) × Constraint Rel ℕ =>
        q.2.scope.map (assignFromBits q.1.1.2 q.1.2))
      ePC (encList encBool) :=
    mapWithInput (f := fun q v => assignFromBits q.1.1.2 q.1.2 v) hsc
      (by simpa only [Function.comp_def] using computableInPolyTime_assignFromBits.comp harg)
  simpa only [Function.comp_def] using
    (computableInPolyTime_evalBounded encRel arity sem).comp (hrel.prod hvals)

/-- Helper: bound `x.H.length`, `x.kb.vars.length`, and `x.S.length` by
`(encRepABDInstance encRel x).length`. -/
theorem repABD_lengths_le {Rel : Type} (encRel : Rel ↪ List Bool) (x : RepABDInstance Rel) :
    x.H.length ≤ (encRepABDInstance encRel x).length ∧
    x.kb.vars.length ≤ (encRepABDInstance encRel x).length ∧
    x.S.length ≤ (encRepABDInstance encRel x).length := by
  have hkb_le : (encCSP encRel encNat x.kb).length ≤ (encRepABDInstance encRel x).length := by
    rw [encRepABDInstance_apply]
    exact ((length_le_encPair_left _ _ (x.kb, x.H)).trans
      (length_le_encPair_left _ _ ((x.kb, x.H), x.M))).trans
      (length_le_encPair_left _ _ (((x.kb, x.H), x.M), (x.S, x.k)))
  have hH_le : (encList encNat x.H).length ≤ (encRepABDInstance encRel x).length := by
    rw [encRepABDInstance_apply]
    exact ((length_le_encPair_right _ _ (x.kb, x.H)).trans
      (length_le_encPair_left _ _ ((x.kb, x.H), x.M))).trans
      (length_le_encPair_left _ _ (((x.kb, x.H), x.M), (x.S, x.k)))
  have hS_le : (encList (encList encNat) x.S).length ≤ (encRepABDInstance encRel x).length := by
    rw [encRepABDInstance_apply]
    exact (length_le_encPair_left _ _ (x.S, x.k)).trans
      (length_le_encPair_right _ _ (((x.kb, x.H), x.M), (x.S, x.k)))
  have hvars : x.kb.vars.length ≤ (encCSP encRel encNat x.kb).length := by
    unfold CSP.vars
    have hrec : ∀ (l : CSP Rel ℕ), (l.flatMap fun c => c.scope).length ≤
      (encCSP encRel encNat l).length := by
      intro l; induction l with
      | nil => simp
      | cons c tl ih =>
        rw [List.flatMap_cons, List.length_append, encCSP, encList_cons, List.length_append,
          length_frame]
        have hc_sc : c.scope.length ≤ (encConstraint encRel encNat c).length := by
          have h1 : c.scope.length ≤ (encList encNat c.scope).length :=
            length_le_length_encList encNat c.scope
          have h2 : (encList encNat c.scope).length ≤ (encConstraint encRel encNat c).length := by
            rw [encConstraint_apply]
            exact length_le_encPair_right encRel (encList encNat) (c.rel, c.scope)
          exact h1.trans h2
        have htl : (tl.flatMap fun c => c.scope).length ≤
            (encList (encConstraint encRel encNat) tl).length := ih
        omega
    exact hrec x.kb
  exact ⟨(length_le_length_encList _ _).trans hH_le, hvars.trans hkb_le,
    (length_le_length_encList _ _).trans hS_le⟩

private theorem drop_append_eq {α : Type*} {l₁ l₂ : List α} {n : ℕ} (h : l₁.length = n) :
    (l₁ ++ l₂).drop n = l₂ := by
  subst h; simp

private theorem take_append_eq {α : Type*} {l₁ l₂ : List α} {n : ℕ} (h : l₁.length = n) :
    (l₁ ++ l₂).take n = l₁ := by
  subst h; simp

private theorem take_drop_middle {α : Type*} {a b c : List α} {m n : ℕ}
    (ha : a.length = m) (hb : b.length = n) :
    ((a ++ b ++ c).drop m).take n = b := by
  rw [List.append_assoc, drop_append_eq ha, take_append_eq hb]

private theorem countP_range_lt (n k : ℕ) (hk : k ≤ n) :
    (List.range n).countP (fun t => decide (t < k)) = k := by
  induction n generalizing k with
  | zero => simp only [Nat.le_zero] at hk; subst hk; rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hkn : k ≤ n
    · simp [ih k hkn, show ¬(n < k) by omega]
    · have hk_eq : k = n + 1 := by omega
      rw [hk_eq]
      have hn_all : (List.range n).countP (fun t => decide (t < n + 1)) = n := by
        rw [List.countP_congr (q := fun _ => true) fun t ht => by
          simp [Nat.lt_succ_of_lt (List.mem_range.mp ht)]]
        rw [List.countP_true, List.length_range]
      rw [hn_all]; simp

private def countOnlyFirst (A B : List ℕ) : ℕ :=
  (List.range A.length).countP fun i =>
    !((List.range i).any fun j => A.getD j 0 == A.getD i 0) && !B.contains (A.getD i 0)

private theorem countOnlyFirst_eq (A B : List ℕ) :
    countOnlyFirst A B = (A.toFinset \ B.toFinset).card := by
  classical
  unfold countOnlyFirst
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range A.length).filter fun i =>
      !((List.range i).any fun j => A.getD j 0 == A.getD i 0) &&
        !B.contains (A.getD i 0)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i _ => A.getD i 0) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hi
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, List.getD_eq_getElem _ _ hi.1]
    exact ⟨List.getElem_mem hi.1, by have h2 := hi.2.2; rwa [List.getD_eq_getElem _ _ hi.1] at h2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false] at hi₁ hi₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hi₂.2.1 i₁ hlt (beq_iff_eq.mpr heq)
    · exact hi₁.2.1 i₂ hgt (beq_iff_eq.mpr heq.symm)
  · intro x hx
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset] at hx
    have hex : ∃ i, i < A.length ∧ A.getD i 0 = x := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.1
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
    let i := Nat.find hex
    have hi : i < A.length ∧ A.getD i 0 = x := Nat.find_spec hex
    refine ⟨i, ?_, hi.2⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨hi.1, fun j hj hbeq => ?_, hi.2.symm ▸ hx.2⟩
    exact Nat.find_min hex hj ⟨lt_trans hj hi.1, (beq_iff_eq.mp hbeq).trans hi.2⟩

private theorem computableInPolyTime_countOnlyFirst {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => countOnlyFirst (f x) (g x)) enc encUnary := by
  let eAI := encPair enc encUnary
  let hf1 := hf.comp (fst enc encUnary)
  let hg1 := hg.comp (fst enc encUnary)
  let hfi := listGetDWithInput hf1 (snd enc encUnary) 0
  have hfirst : ComputableInPolyTime
      (fun p : α × ℕ => !((List.range p.2).any fun j => (f p.1).getD j 0 == (f p.1).getD p.2 0))
      eAI encBool :=
    bool_not.comp (anyWithInput (unary_range' (snd enc encUnary))
      (beq (listGetDWithInput (hf1.comp (fst eAI encUnary)) (snd eAI encUnary) 0)
        (hfi.comp (fst eAI encUnary))))
  have hnotB : ComputableInPolyTime (fun p : α × ℕ => !(g p.1).contains ((f p.1).getD p.2 0))
      eAI encBool :=
    bool_not.comp (contains hg1 hfi)
  exact countPWithInput (unary_range' ((length_list encNat).comp hf))
    (bool_and.comp (hfirst.prod hnotB))

private theorem computableInPolyTime_symmDiffCardList {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => symmDiffCardList (f x) (g x)) enc encUnary := by
  have hsum := unary_add' (computableInPolyTime_countOnlyFirst hf hg)
    (computableInPolyTime_countOnlyFirst hg hf)
  have heq : (fun x => symmDiffCardList (f x) (g x)) =
      (fun x => countOnlyFirst (f x) (g x) + countOnlyFirst (g x) (f x)) := by
    funext x
    rw [symmDiffCardList_eq, countOnlyFirst_eq, countOnlyFirst_eq, symmDiffCard_eq, symmDiff_def,
      Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_sdiff.mp ha2).1
  rw [heq]
  exact hsum

/-- `PiP 2` is closed under binary intersection. -/
private theorem mem_PiP2_inter {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ PiP 2 enc) (hB : B ∈ PiP 2 enc) : A ∩ B ∈ PiP 2 enc := by
  obtain ⟨psA, VA, hlenA, hVA, hA_iff⟩ := hA
  obtain ⟨psB, VB, hlenB, hVB, hB_iff⟩ := hB
  rcases psA with _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩ <;> simp at hlenA
  rcases psB with _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩ <;> simp at hlenB
  let V : α × List Bool → Bool := fun ⟨a, w⟩ =>
    let n := (enc a).length
    let P₁ := p₁.eval n; let Q₁ := q₁.eval n; let P₂ := p₂.eval n; let Q₂ := q₂.eval n
    VA (a, w.take P₁ ++ (w.drop (P₁ + Q₁)).take P₂) &&
    VB (a, (w.drop P₁).take Q₁ ++ (w.drop (P₁ + Q₁ + P₂)).take Q₂)
  have hV_poly : ComputableInPolyTime V (encPair enc encBits) encBool := by
    have ha := fst enc encBits
    have hw := snd enc encBits
    have hn := (encoding_length enc).comp ha
    have hP₁ := (unary_eval p₁).comp hn
    have hQ₁ := (unary_eval q₁).comp hn
    have hP₂ := (unary_eval p₂).comp hn
    have hQ₂ := (unary_eval q₂).comp hn
    have hPQ₁ := unary_add.comp (hP₁.prod hQ₁)
    have hPQ₁P₂ := unary_add.comp (hPQ₁.prod hP₂)
    have hwA := bitsAppend (hw.bitsTakeWithInput hP₁)
      ((hw.bitsDropWithInput hPQ₁).bitsTakeWithInput hP₂)
    have hwB := bitsAppend ((hw.bitsDropWithInput hP₁).bitsTakeWithInput hQ₁)
      ((hw.bitsDropWithInput hPQ₁P₂).bitsTakeWithInput hQ₂)
    exact bool_and.comp ((hVA.comp (ha.prod hwA)).prod (hVB.comp (ha.prod hwB)))
  refine ⟨[p₁ + q₁, p₂ + q₂], V, rfl, hV_poly, fun a => ?_⟩
  simp only [Set.mem_inter_iff, hA_iff a, hB_iff a, List.map_cons, List.map_nil,
    alternation_false_cons, alternation_true_cons, alternation_nil, List.append_nil,
    Polynomial.eval_add]
  set P₁ := p₁.eval (enc a).length; set Q₁ := q₁.eval (enc a).length
  set P₂ := p₂.eval (enc a).length; set Q₂ := q₂.eval (enc a).length
  have hslice : ∀ (y₁ y₂ z₁ z₂ : List Bool),
      y₁.length = P₁ → y₂.length = Q₁ → z₁.length = P₂ → z₂.length = Q₂ →
      V (a, (y₁ ++ y₂) ++ (z₁ ++ z₂)) = (VA (a, y₁ ++ z₁) && VB (a, y₂ ++ z₂)) := by
    intro y₁ y₂ z₁ z₂ hy₁ hy₂ hz₁ hz₂
    simp only [V]
    have h1 : ((y₁ ++ y₂) ++ (z₁ ++ z₂)).take P₁ = y₁ := by
      rw [List.append_assoc]; exact take_append_eq hy₁
    have h2 : (((y₁ ++ y₂) ++ (z₁ ++ z₂)).drop (P₁ + Q₁)).take P₂ = z₁ := by
      rw [drop_append_eq (by simp [hy₁, hy₂])]; exact take_append_eq hz₁
    have h3 : (((y₁ ++ y₂) ++ (z₁ ++ z₂)).drop P₁).take Q₁ = y₂ :=
      take_drop_middle hy₁ hy₂
    have h4 : (((y₁ ++ y₂) ++ (z₁ ++ z₂)).drop (P₁ + Q₁ + P₂)).take Q₂ = z₂ := by
      have hlen : ((y₁ ++ y₂) ++ z₁).length = P₁ + Q₁ + P₂ := by
        simp only [List.length_append, hy₁, hy₂, hz₁]
      rw [← List.append_assoc, drop_append_eq hlen, List.take_of_length_le (by omega)]
    rw [h1, h2, h3, h4]
  constructor
  · rintro ⟨h1, h2⟩ w₁ hw₁
    have hlen1 : (w₁.take P₁).length = P₁ := by rw [List.length_take]; omega
    have hlen2 : (w₁.drop P₁).length = Q₁ := by rw [List.length_drop]; omega
    obtain ⟨z₁, hz₁, hVA_t⟩ := h1 (w₁.take P₁) hlen1
    obtain ⟨z₂, hz₂, hVB_t⟩ := h2 (w₁.drop P₁) hlen2
    refine ⟨z₁ ++ z₂, by simp [hz₁, hz₂], ?_⟩
    have hw_split : w₁ = w₁.take P₁ ++ w₁.drop P₁ := (List.take_append_drop P₁ w₁).symm
    conv_lhs => rw [hw_split]
    rw [hslice _ _ _ _ hlen1 hlen2 hz₁ hz₂, hVA_t, hVB_t]; rfl
  · intro hall
    constructor
    · intro y₁ hy₁
      obtain ⟨z, hz, hVt⟩ := hall (y₁ ++ List.replicate Q₁ false) (by simp [hy₁])
      have hzt1 : (z.take P₂).length = P₂ := by rw [List.length_take]; omega
      have hzt2 : (z.drop P₂).length = Q₂ := by rw [List.length_drop]; omega
      refine ⟨z.take P₂, hzt1, ?_⟩
      have hz_split : z = z.take P₂ ++ z.drop P₂ := (List.take_append_drop P₂ z).symm
      rw [hz_split, hslice _ _ _ _ hy₁ (by simp) hzt1 hzt2] at hVt
      exact (Bool.and_eq_true_iff.mp hVt).1
    · intro y₂ hy₂
      obtain ⟨z, hz, hVt⟩ := hall (List.replicate P₁ false ++ y₂) (by simp [hy₂])
      have hzt1 : (z.take P₂).length = P₂ := by rw [List.length_take]; omega
      have hzt2 : (z.drop P₂).length = Q₂ := by rw [List.length_drop]; omega
      refine ⟨z.drop P₂, hzt2, ?_⟩
      have hz_split : z = z.take P₂ ++ z.drop P₂ := (List.take_append_drop P₂ z).symm
      rw [hz_split, hslice _ _ _ _ (by simp) hy₂ hzt1 hzt2] at hVt
      exact (Bool.and_eq_true_iff.mp hVt).2

/-- **Lemma 4.1** of `arXiv:2607.21183`:
both `RepABD(Γ)` and `RepABDsub(Γ)` belong to `Π^P_2`. -/
theorem lemma_PiP2_membership {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    RepABD arity sem ∈ PiP 2 (encRepABDInstance encRel) ∧
    RepABDsub arity sem ∈ PiP 2 (encRepABDInstance encRel) := by
  classical
  -- Shared helpers: decode `E` from `L` bits of `x.H`, and assignments `σ, τ` from `L` bits of
  -- `x.kb.vars`.
  let mkE (x : RepABDInstance Rel) (eb : List Bool) : List ℕ :=
    (List.range x.H.length).flatMap fun i =>
      if eb.getD i false then [x.H.getD i 0] else []
  have hmkE_poly : ComputableInPolyTime
      (fun p : RepABDInstance Rel × List Bool => mkE p.1 p.2)
      (encPair (encRepABDInstance encRel) encBits) (encList encNat) := by
    unfold mkE
    let eP := encPair (encRepABDInstance encRel) encBits
    let ePI := encPair eP encUnary
    have hH := (encRepABDInstance_H_polyTime encRel).comp (fst (encRepABDInstance encRel) encBits)
    refine flatMapWithInput (unary_range' ((length_list encNat).comp hH)) ?_
    exact (bitsGetDWithInput ((snd _ _).comp (fst eP encUnary)) (snd eP encUnary) false).ite
      (cons' (listGetDWithInput (hH.comp (fst eP encUnary)) (snd eP encUnary) 0)
        (const (encIn := ePI) []))
      (const (encIn := ePI) [])
  have hmkE_sub : ∀ (x : RepABDInstance Rel) (eb : List Bool),
    (mkE x eb).toFinset ⊆ x.H.toFinset := by
    intro x eb v hv
    simp only [mkE, List.mem_toFinset, List.mem_flatMap, List.mem_range] at hv ⊢
    obtain ⟨i, hi, hmem⟩ := hv
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    · cases hmem
  have hmkE_surj : ∀ (x : RepABDInstance Rel) (E : Finset ℕ), E ⊆ x.H.toFinset →
      ∃ eb : List Bool, eb.length = (encRepABDInstance encRel x).length ∧
        (mkE x eb).toFinset = E := by
    intro x E hE
    let L := (encRepABDInstance encRel x).length
    have hHle := (repABD_lengths_le encRel x).1
    refine ⟨(List.range L).map fun i => decide (x.H.getD i 0 ∈ E), by simp [L], ?_⟩
    ext v
    simp only [mkE, List.mem_toFinset, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, hmem⟩
      have hiL : i < L := lt_of_lt_of_le hi hHle
      rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map, List.getElem_range] at hmem
      split_ifs at hmem with hm
      · simp only [List.mem_singleton] at hmem
        exact hmem ▸ decide_eq_true_eq.mp hm
      · cases hmem
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hE hv))
      have hiL : i < L := lt_of_lt_of_le hi hHle
      refine ⟨i, hi, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hi, decide_eq_true hv]
      simp only [↓reduceIte]
      exact List.mem_singleton_self _
  have hassign_surj : ∀ (x : RepABDInstance Rel) (σ : ℕ → Bool),
      ∃ sb : List Bool, sb.length = (encRepABDInstance encRel x).length ∧
        ∀ v ∈ x.kb.vars, assignFromBits x.kb.vars sb v = σ v := by
    intro x σ
    let L := (encRepABDInstance encRel x).length
    have hvle : x.kb.vars.length ≤ L := (repABD_lengths_le encRel x).2.1
    refine ⟨(List.range L).map fun i => σ (x.kb.vars.getD i 0), by simp [L], fun v hv => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    unfold assignFromBits
    cases hf : (List.range x.kb.vars.length).find?
        (fun i => x.kb.vars.getD i 0 == x.kb.vars[j]) with
    | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      rw [List.getD_eq_getElem _ _ hj] at hno
      exact hno (beq_self_eq_true _)
    | some i =>
      have hi : i < x.kb.vars.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hbeq : (x.kb.vars.getD i 0 == x.kb.vars[j]) = true :=
        @List.find?_some _ (fun i => x.kb.vars.getD i 0 == x.kb.vars[j]) _ _ hf
      have heq : x.kb.vars.getD i 0 = x.kb.vars[j] := beq_iff_eq.mp hbeq
      have hiL : i < L := lt_of_lt_of_le hi hvle
      dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map, List.getElem_range, heq]
  -- Helper: evaluation of `x.kb` under `assignFromBits` equals `x.kb.eval sem` on well-formed `x`!
  have heval_wf : ∀ (x : RepABDInstance Rel) (hWF : x.WellFormed arity) (σ : ℕ → Bool),
      (x.kb.all fun c => evalBounded arity sem c.rel (c.scope.map σ)) = x.kb.eval sem σ :=
        fun x hWF σ =>
    list_all_congr_mem fun c hc => evalBounded_eq arity sem c.rel (c.scope.map σ)
      (by simp [hWF.1.1 c hc])
  have heval_congr_vars : ∀ (x : RepABDInstance Rel) (σ₁ σ₂ : ℕ → Bool),
      (∀ v ∈ x.kb.vars, σ₁ v = σ₂ v) → x.kb.eval sem σ₁ = x.kb.eval sem σ₂ := by
    intro x σ₁ σ₂ h
    refine list_all_congr_mem fun c hc => ?_
    simp only [Constraint.eval]
    congr 1; exact List.map_congr_left fun v hv => h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
  -- Helper: check `∀ v ∈ l, σ v = true` in polytime.
  let allTrue (vs : List ℕ) (bits : List Bool) (l : List ℕ) : Bool :=
    l.all fun v => assignFromBits vs bits v
  have hallTrue_poly : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × List ℕ => allTrue p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encBits) (encList encNat)) encBool := by
    unfold allTrue
    let e1 := encPair (encList encNat) encBits
    let e2 := encPair e1 (encList encNat)
    refine allWithInput (snd e1 (encList encNat)) ?_
    simpa only [Function.comp_def] using
      computableInPolyTime_assignFromBits.comp
        ((fst e1 (encList encNat)).comp (fst e2 encNat) |>.prod (snd e2 encNat))
  have hmin_char : ∀ (x : RepABDInstance Rel) (E : Finset ℕ),
      IsMinExplanation sem x.toAbduction E ↔
      IsExplanation sem x.toAbduction E ∧
      ∀ h ∈ E, ∃ τ, x.kb.eval sem τ = true ∧ (∀ v ∈ E.erase h, τ v = true) ∧
        ∃ m ∈ x.M, τ m = false := by
    intro x E
    constructor
    · rintro ⟨hE, hmin⟩
      refine ⟨hE, fun h hh => ?_⟩
      by_contra hno; push Not at hno
      have hEh : IsExplanation sem x.toAbduction (E.erase h) :=
        ⟨(Finset.erase_subset h E).trans hE.1,
         let ⟨σ, h1, h2⟩ := hE.2.1; ⟨σ, h1, fun v hv => h2 v (Finset.mem_of_mem_erase hv)⟩,
         fun τ h1 h2 m hm => Bool.eq_true_of_not_eq_false (hno τ h1 h2 m hm)⟩
      exact hmin (E.erase h) (Finset.erase_ssubset hh) hEh
    · rintro ⟨hE, hcounter⟩
      refine ⟨hE, fun E' hss hE' => ?_⟩
      obtain ⟨h, hhE, hhE'⟩ : ∃ h ∈ E, h ∉ E' := by
        by_contra hall; push Not at hall
        exact (Finset.ssubset_iff_subset_ne.mp hss).2
          (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hss).1 hall)
      obtain ⟨τ, hτkb, hτEh, m, hm, hτm⟩ := hcounter h hhE
      have hτE' : ∀ v ∈ E', τ v = true := fun v hv =>
        hτEh v (Finset.mem_erase.mpr ⟨fun he => hhE' (he ▸ hv),
          (Finset.ssubset_iff_subset_ne.mp hss).1 hv⟩)
      have := hE'.2.2 τ hτkb hτE' m hm
      rw [this] at hτm; exact absurd hτm (by decide)
  let p₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  let p₂ : Polynomial ℕ := Polynomial.X
  let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
    let L := (encRepABDInstance encRel x).length
    let eb := w.take L; let sb := (w.drop L).take L; let tb := (w.drop (2 * L)).take L
    let Vvars := x.kb.vars; let E := mkE x eb
    validRepABD arity x &&
      (!(x.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits Vvars sb))) &&
          allTrue Vvars sb E) ||
        (x.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits Vvars tb))) &&
          allTrue Vvars tb E && !allTrue Vvars tb x.M) ||
        x.S.any (fun E' => decide (symmDiffCardList E E' ≤ x.k)))
  let hevalA := computableInPolyTime_evalAssign encRel arity sem
  -- Part 1: covering-only `RepABD` ∈ `PiP 2`.
  have h1_cov : {x : RepABDInstance Rel | x.WellFormed arity ∧
      ∀ E : Finset ℕ, IsExplanation sem x.toAbduction E →
        ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k} ∈ PiP 2 (encRepABDInstance encRel) := by
    have hV_poly : ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
      have hx := fst (encRepABDInstance encRel) encBits
      have hw := snd (encRepABDInstance encRel) encBits
      have hL := (encoding_length (encRepABDInstance encRel)).comp hx
      have heb := hw.bitsTakeWithInput hL
      have hsb := (hw.bitsDropWithInput hL).bitsTakeWithInput hL
      have htb := (hw.bitsDropWithInput (unary_mul.comp ((const 2).prod hL))).bitsTakeWithInput hL
      have hkb := (encRepABDInstance_kb_polyTime encRel).comp hx
      have hM := (encRepABDInstance_M_polyTime encRel).comp hx
      have hS := (encRepABDInstance_S_polyTime encRel).comp hx
      have hk := (encRepABDInstance_k_polyTime encRel).comp hx
      have hVvars : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool => p.1.kb.vars) _
          (encList encNat) := flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
      have hE := hmkE_poly.comp (hx.prod heb)
      have heval_s := hevalA.comp ((hkb.prod hVvars).prod hsb)
      have heval_t := hevalA.comp ((hkb.prod hVvars).prod htb)
      have hall_sE := hallTrue_poly.comp ((hVvars.prod hsb).prod hE)
      have hall_tE := hallTrue_poly.comp ((hVvars.prod htb).prod hE)
      have hall_tM := hallTrue_poly.comp ((hVvars.prod htb).prod hM)
      have hdist : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool =>
          p.1.S.any fun E' => decide (symmDiffCardList
            (mkE p.1 (p.2.take (encRepABDInstance encRel p.1).length)) E' ≤ p.1.k)) _ encBool :=
        anyWithInput hS (binary_le.comp ((unary_to_binary.comp
          (computableInPolyTime_symmDiffCardList (hE.comp (fst _ _)) (snd _ _))).prod
            (hk.comp (fst _ _))))
      unfold V
      exact bool_and.comp (((computableInPolyTime_validRepABD encRel arity).comp hx).prod
        (bool_or.comp ((bool_or.comp ((bool_not.comp (bool_and.comp (heval_s.prod hall_sE))).prod
          (bool_and.comp ((bool_and.comp (heval_t.prod hall_tE)).prod
            (bool_not.comp hall_tM))))).prod hdist)))
    refine ⟨[p₁, p₂], V, rfl, hV_poly, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, alternation_false_cons,
      alternation_true_cons, alternation_nil, List.append_nil, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, p₁, p₂]
    set L := (encRepABDInstance encRel x).length
    have hL : (encRepABDInstance encRel x).length = L := rfl
    constructor
    · rintro ⟨hWF, hrep⟩ w₁ hw₁
      let eb := w₁.take L; let sb := w₁.drop L
      have hval : validRepABD arity x = true := (validRepABD_eq_true_iff arity x).mpr hWF
      have heb_len : eb.length = L := by simp [eb, hw₁]; omega
      have hsb_len : sb.length = L := by simp [sb, hw₁]; omega
      have hsplit : w₁ = eb ++ sb := (List.take_append_drop L w₁).symm
      by_cases hsat : x.kb.eval sem (assignFromBits x.kb.vars sb) = true ∧
          ∀ v ∈ mkE x eb, assignFromBits x.kb.vars sb v = true
      · by_cases hent : ∀ τ, x.kb.eval sem τ = true →
            (∀ v ∈ (mkE x eb).toFinset, τ v = true) → ∀ m ∈ x.M, τ m = true
        · obtain ⟨E', hE', hd⟩ := hrep (mkE x eb).toFinset
            ⟨hmkE_sub x eb, ⟨_, hsat.1, fun v hv => hsat.2 v (List.mem_toFinset.mp hv)⟩, hent⟩
          refine ⟨List.replicate L false, by simp, ?_⟩
          have hw1 : (w₁ ++ List.replicate L false).take L = eb := by
            rw [hsplit, List.append_assoc]; exact take_append_eq heb_len
          have hw2 : ((w₁ ++ List.replicate L false).drop L).take L = sb := by
            rw [hsplit]; exact take_drop_middle heb_len hsb_len
          simp only [V, hL, hval, Bool.true_and, hw1, hw2, Bool.or_eq_true]
          right; exact List.any_eq_true.mpr ⟨E', hE', decide_eq_true (by rwa [symmDiffCardList_eq])⟩
        · push Not at hent; obtain ⟨τ, hτkb, hτE, m, hm, hτm⟩ := hent
          obtain ⟨tb, htb_len, htb_eq⟩ := hassign_surj x τ
          refine ⟨tb, htb_len, ?_⟩
          have hw1 : (w₁ ++ tb).take L = eb := by
            rw [hsplit, List.append_assoc]; exact take_append_eq heb_len
          have hw2 : ((w₁ ++ tb).drop L).take L = sb := by
            rw [hsplit]; exact take_drop_middle heb_len hsb_len
          have hw3 : ((w₁ ++ tb).drop (2 * L)).take L = tb := by
            rw [drop_append_eq hw₁, List.take_of_length_le (by omega)]
          simp only [V, hL, hval, Bool.true_and, hw1, hw2, hw3, Bool.or_eq_true]
          left; right
          have h1 : x.kb.eval sem (assignFromBits x.kb.vars tb) = true := by
            rwa [heval_congr_vars x _ τ htb_eq]
          have h2 : ∀ v ∈ mkE x eb, assignFromBits x.kb.vars tb v = true := fun v hv => by
            have hv1 := hmkE_sub x eb (List.mem_toFinset.mpr hv)
            rw [htb_eq v (hWF.1.2.1 v (List.mem_toFinset.mp hv1))]
            exact hτE v (List.mem_toFinset.mpr hv)
          have h3 : allTrue x.kb.vars tb x.M = false := by
            rw [List.all_eq_false]; exact ⟨m, hm, by rw [htb_eq m (hWF.1.2.2 m hm)]; simp [hτm]⟩
          simp only [heval_wf x hWF, h1, h3, Bool.true_and, Bool.not_false, Bool.and_true]
          exact List.all_eq_true.mpr h2
      · refine ⟨List.replicate L false, by simp, ?_⟩
        have hw1 : (w₁ ++ List.replicate L false).take L = eb := by
          rw [hsplit, List.append_assoc]; exact take_append_eq heb_len
        have hw2 : ((w₁ ++ List.replicate L false).drop L).take L = sb := by
          rw [hsplit]; exact take_drop_middle heb_len hsb_len
        simp only [V, hL, hval, Bool.true_and, hw1, hw2, Bool.or_eq_true]
        left; left
        rw [heval_wf x hWF, Bool.not_eq_true', Bool.and_eq_false_iff]
        rw [not_and_or] at hsat
        rcases hsat with h1 | h2
        · left; exact Bool.eq_false_iff.mpr h1
        · right; rw [List.all_eq_false]; push Not at h2
          obtain ⟨v, hv, hvf⟩ := h2
          exact ⟨v, hv, hvf⟩
    · intro hall
      have hWF : x.WellFormed arity := by
        obtain ⟨w₂, _, hV⟩ := hall (List.replicate (2 * L) false) (by simp)
        exact (validRepABD_eq_true_iff arity x).mp (Bool.and_eq_true_iff.mp hV).1
      refine ⟨hWF, fun E ⟨hEsub, ⟨σ, hσkb, hσE⟩, hent⟩ => ?_⟩
      obtain ⟨eb, heb_len, heb_eq⟩ := hmkE_surj x E hEsub
      obtain ⟨sb, hsb_len, hsb_eq⟩ := hassign_surj x σ
      obtain ⟨tb, htb_len, hV⟩ := hall (eb ++ sb) (by simp [heb_len, hsb_len]; omega)
      have hw1 : ((eb ++ sb) ++ tb).take L = eb := by
        rw [List.append_assoc]; exact take_append_eq heb_len
      have hw2 : (((eb ++ sb) ++ tb).drop L).take L = sb :=
        take_drop_middle heb_len hsb_len
      have hw3 : (((eb ++ sb) ++ tb).drop (2 * L)).take L = tb := by
        rw [drop_append_eq (by simp [heb_len, hsb_len]; omega), List.take_of_length_le (by omega)]
      simp only [V, hL, (validRepABD_eq_true_iff arity x).mpr hWF, Bool.true_and, hw1, hw2, hw3,
        heval_wf x hWF, Bool.or_eq_true] at hV
      rcases hV with (hsat_bad | hbad_ent) | hrep_ok
      · exfalso
        have h1 : x.kb.eval sem (assignFromBits x.kb.vars sb) = true := by
          rwa [heval_congr_vars x _ σ hsb_eq]
        have h2 : allTrue x.kb.vars sb (mkE x eb) = true :=
          List.all_eq_true.mpr fun v hv => by
            have hv1 := hEsub (heb_eq ▸ List.mem_toFinset.mpr hv)
            rw [hsb_eq v (hWF.1.2.1 v (List.mem_toFinset.mp hv1))]
            exact hσE v (heb_eq ▸ List.mem_toFinset.mpr hv)
        simp [h1, h2] at hsat_bad
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad_ent
        obtain ⟨⟨h1, h2⟩, h3⟩ := hbad_ent
        obtain ⟨m, hm, hmf⟩ := List.all_eq_false.mp h3
        have hmt := hent (assignFromBits x.kb.vars tb) h1
          (fun v hv => List.all_eq_true.mp h2 v (List.mem_toFinset.mp (heb_eq.symm ▸ hv))) m hm
        rw [hmt] at hmf; exact absurd hmf (by decide)
      · obtain ⟨E', hE', hd⟩ := List.any_eq_true.mp hrep_ok
        refine ⟨E', hE', ?_⟩
        have := decide_eq_true_eq.mp hd
        rwa [symmDiffCardList_eq, heb_eq] at this
  -- Part 2: covering-only `RepABDsub` ∈ `PiP 2`.
  have h2_cov : {x : RepABDInstance Rel | x.WellFormed arity ∧
      ∀ E : Finset ℕ, IsMinExplanation sem x.toAbduction E →
        ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k} ∈ PiP 2 (encRepABDInstance encRel) := by
    let p₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.X * Polynomial.X
    let p₂ : Polynomial ℕ := Polynomial.X
    let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
      let L := (encRepABDInstance encRel x).length
      let eb := w.take L
      let sb := (w.drop L).take L
      let ths := (w.drop (2 * L)).take (L * L)
      let tb := (w.drop (2 * L + L * L)).take L
      let Vvars := x.kb.vars
      let E := mkE x eb
      let minWitOK := (List.range x.H.length).all fun i =>
        if eb.getD i false then
          let h := x.H.getD i 0
          let th := (ths.drop (i * L)).take L
          let Eh := E.filter fun v => v != h
          x.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits Vvars th))) &&
            allTrue Vvars th Eh && !allTrue Vvars th x.M
        else true
      validRepABD arity x &&
        (!(x.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map
              (assignFromBits Vvars sb))) && allTrue Vvars sb E && minWitOK) ||
          (x.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map
              (assignFromBits Vvars tb))) && allTrue Vvars tb E && !allTrue Vvars tb x.M) ||
          x.S.any (fun E' => decide (symmDiffCardList E E' ≤ x.k)))
    have hV_poly : ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
      have hx := fst (encRepABDInstance encRel) encBits
      have hw := snd (encRepABDInstance encRel) encBits
      have hL := (encoding_length (encRepABDInstance encRel)).comp hx
      have hLL := unary_mul.comp (hL.prod hL)
      have heb := hw.bitsTakeWithInput hL
      have hsb := (hw.bitsDropWithInput hL).bitsTakeWithInput hL
      have hths := (hw.bitsDropWithInput (unary_mul.comp ((const 2).prod hL))).bitsTakeWithInput hLL
      have htb := (hw.bitsDropWithInput (unary_add.comp
        ((unary_mul.comp ((const 2).prod hL)).prod hLL))).bitsTakeWithInput hL
      have hkb := (encRepABDInstance_kb_polyTime encRel).comp hx
      have hH := (encRepABDInstance_H_polyTime encRel).comp hx
      have hM := (encRepABDInstance_M_polyTime encRel).comp hx
      have hS := (encRepABDInstance_S_polyTime encRel).comp hx
      have hk := (encRepABDInstance_k_polyTime encRel).comp hx
      have hVvars : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool => p.1.kb.vars) _
          (encList encNat) := flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
      have hE := hmkE_poly.comp (hx.prod heb)
      have heval_s := hevalA.comp ((hkb.prod hVvars).prod hsb)
      have heval_t := hevalA.comp ((hkb.prod hVvars).prod htb)
      have hall_sE := hallTrue_poly.comp ((hVvars.prod hsb).prod hE)
      have hall_tE := hallTrue_poly.comp ((hVvars.prod htb).prod hE)
      have hall_tM := hallTrue_poly.comp ((hVvars.prod htb).prod hM)
      have hminWit : ComputableInPolyTime
          (fun p : RepABDInstance Rel × List Bool =>
            let L := (encRepABDInstance encRel p.1).length
            let eb := p.2.take L
            let ths := (p.2.drop (2 * L)).take (L * L)
            let Vvars := p.1.kb.vars
            let E := mkE p.1 eb
            (List.range p.1.H.length).all fun i =>
              if eb.getD i false then
                let h := p.1.H.getD i 0
                let th := (ths.drop (i * L)).take L
                let Eh := E.filter fun v => v != h
                p.1.kb.all (fun c =>
                  evalBounded arity sem c.rel (c.scope.map (assignFromBits Vvars th))) &&
                  allTrue Vvars th Eh && !allTrue Vvars th p.1.M
              else true)
          (encPair (encRepABDInstance encRel) encBits) encBool := by
        refine allWithInput (unary_range' ((length_list encNat).comp hH)) ?_
        have hth : ComputableInPolyTime
            (fun q : (RepABDInstance Rel × List Bool) × ℕ =>
              let L := (encRepABDInstance encRel q.1.1).length
              (((q.1.2.drop (2 * L)).take (L * L)).drop (q.2 * L)).take L) _ encBits :=
          ((hths.comp (fst _ _)).bitsDropWithInput
            (unary_mul.comp ((snd _ _).prod (hL.comp (fst _ _))))).bitsTakeWithInput
              (hL.comp (fst _ _))
        have hEh : ComputableInPolyTime
            (fun q : (RepABDInstance Rel × List Bool) × ℕ =>
              (mkE q.1.1 (q.1.2.take (encRepABDInstance encRel q.1.1).length)).filter
                fun v => v != q.1.1.H.getD q.2 0)
            _ (encList encNat) :=
          filterWithInput (hE.comp (fst _ _))
            (bool_not.comp (beq (snd _ _)
              ((listGetDWithInput (hH.comp (fst _ _)) (snd _ _) 0).comp (fst _ _))))
        exact (bitsGetDWithInput (heb.comp (fst _ _)) (snd _ _) false).ite
          (bool_and.comp ((bool_and.comp
            (((computableInPolyTime_evalAssign encRel arity sem).comp
              (((hkb.comp (fst _ _)).prod (hVvars.comp (fst _ _))).prod hth)).prod
             (hallTrue_poly.comp (((hVvars.comp (fst _ _)).prod hth).prod hEh)))).prod
            (bool_not.comp (hallTrue_poly.comp
              (((hVvars.comp (fst _ _)).prod hth).prod (hM.comp (fst _ _)))))))
          (const true)
      have hdist : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool =>
          p.1.S.any fun E' => decide (symmDiffCardList
            (mkE p.1 (p.2.take (encRepABDInstance encRel p.1).length)) E' ≤ p.1.k)) _ encBool :=
        anyWithInput hS (binary_le.comp ((unary_to_binary.comp
          (computableInPolyTime_symmDiffCardList (hE.comp (fst _ _)) (snd _ _))).prod
            (hk.comp (fst _ _))))
      unfold V
      exact bool_and.comp (((computableInPolyTime_validRepABD encRel arity).comp hx).prod
        (bool_or.comp ((bool_or.comp ((bool_not.comp (bool_and.comp
          ((bool_and.comp (heval_s.prod hall_sE)).prod hminWit))).prod
          (bool_and.comp ((bool_and.comp (heval_t.prod hall_tE)).prod
            (bool_not.comp hall_tM))))).prod hdist)))
    -- Semantic equivalence of `V` for `RepABDsub`:
    refine ⟨[p₁, p₂], V, rfl, hV_poly, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, alternation_false_cons,
      alternation_true_cons, alternation_nil, List.append_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, p₁, p₂]
    set L := (encRepABDInstance encRel x).length
    have hL : (encRepABDInstance encRel x).length = L := rfl
    constructor
    · rintro ⟨hWF, hrep⟩ w₁ hw₁
      let eb := w₁.take L
      let sb := (w₁.drop L).take L
      let ths := w₁.drop (2 * L)
      have heb_len : eb.length = L := by rw [List.length_take]; omega
      have hsb_len : sb.length = L := by rw [List.length_take, List.length_drop]; omega
      have hths_len : ths.length = L * L := by rw [List.length_drop]; omega
      have hsplit : w₁ = eb ++ sb ++ ths := by
        have h1 : w₁ = eb ++ w₁.drop L := (List.take_append_drop L w₁).symm
        have h2 : w₁.drop L = sb ++ ths := by
          have := (List.take_append_drop L (w₁.drop L)).symm
          rwa [List.drop_drop, show L + L = 2 * L by omega] at this
        rw [List.append_assoc, ← h2, ← h1]
      have hval : validRepABD arity x = true := (validRepABD_eq_true_iff arity x).mpr hWF
      have hEsub := hmkE_sub x eb
      by_cases hprem :
          x.kb.eval sem (assignFromBits x.kb.vars sb) = true ∧
          (∀ v ∈ mkE x eb, assignFromBits x.kb.vars sb v = true) ∧
          (∀ i < x.H.length, eb.getD i false = true →
            let th := (ths.drop (i * L)).take L
            x.kb.eval sem (assignFromBits x.kb.vars th) = true ∧
            (∀ v ∈ (mkE x eb).filter (· != x.H.getD i 0), assignFromBits x.kb.vars th v =
              true) ∧
            ∃ m ∈ x.M, assignFromBits x.kb.vars th m = false)
      · by_cases hent : ∀ τ, x.kb.eval sem τ = true →
            (∀ v ∈ (mkE x eb).toFinset, τ v = true) → ∀ m ∈ x.M, τ m = true
        · have hminE : IsMinExplanation sem x.toAbduction (mkE x eb).toFinset := by
            rw [hmin_char]
            refine ⟨⟨hEsub, ⟨_, hprem.1, fun v hv => hprem.2.1 v (List.mem_toFinset.mp hv)⟩, hent⟩,
              fun h hh => ?_⟩
            obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hh)
            have hi' := List.mem_range.mp hi
            split_ifs at hmem with hbi
            · simp only [List.mem_singleton] at hmem
              obtain ⟨ht1, ht2, m, hm, htm⟩ := hprem.2.2 i hi' hbi
              refine ⟨_, ht1, fun v hv => ht2 v (List.mem_filter.mpr
                ⟨List.mem_toFinset.mp (Finset.mem_of_mem_erase hv),
                  bne_iff_ne.mpr (hmem ▸ (Finset.mem_erase.mp hv).1)⟩), m, hm, htm⟩
            · cases hmem
          obtain ⟨E', hE', hd⟩ := hrep _ hminE
          refine ⟨List.replicate L false, by simp, ?_⟩
          have hw_take1 : (w₁ ++ List.replicate L false).take L = eb := by
            rw [hsplit, List.append_assoc, List.append_assoc]; exact take_append_eq heb_len
          have hw_take2 : ((w₁ ++ List.replicate L false).drop L).take L = sb := by
            rw [hsplit, List.append_assoc]; exact take_drop_middle heb_len hsb_len
          simp only [V, hL, hval, Bool.true_and, hw_take1, hw_take2, Bool.or_eq_true]
          right; exact List.any_eq_true.mpr ⟨E', hE', decide_eq_true (by rwa [symmDiffCardList_eq])⟩
        · push Not at hent; obtain ⟨τ, hτkb, hτE, m, hm, hτm⟩ := hent
          obtain ⟨tb, htb_len, htb_eq⟩ := hassign_surj x τ
          refine ⟨tb, htb_len, ?_⟩
          have hw_take1 : (w₁ ++ tb).take L = eb := by
            rw [hsplit, List.append_assoc, List.append_assoc]; exact take_append_eq heb_len
          have hw_take2 : ((w₁ ++ tb).drop L).take L = sb := by
            rw [hsplit, List.append_assoc]; exact take_drop_middle heb_len hsb_len
          have hw_take4 : ((w₁ ++ tb).drop (2 * L + L * L)).take L = tb := by
            rw [drop_append_eq hw₁, List.take_of_length_le (by omega)]
          simp only [V, hL, hval, Bool.true_and, hw_take1, hw_take2, hw_take4, Bool.or_eq_true]
          left; right
          have h1' : x.kb.eval sem (assignFromBits x.kb.vars tb) = true := by
            rwa [heval_congr_vars x _ τ htb_eq]
          have h2' : ∀ v ∈ mkE x eb, assignFromBits x.kb.vars tb v = true := fun v hv => by
            rw [htb_eq v (hWF.1.2.1 v (List.mem_toFinset.mp (hEsub (List.mem_toFinset.mpr hv))))]
            exact hτE v (List.mem_toFinset.mpr hv)
          have h3' : allTrue x.kb.vars tb x.M = false := by
            rw [List.all_eq_false]; exact ⟨m, hm, by rw [htb_eq m (hWF.1.2.2 m hm)]; simp [hτm]⟩
          simp only [heval_wf x hWF, h1', h3', Bool.true_and, Bool.not_false, Bool.and_true]
          exact List.all_eq_true.mpr h2'
      · refine ⟨List.replicate L false, by simp, ?_⟩
        have hw_take1 : (w₁ ++ List.replicate L false).take L = eb := by
          rw [hsplit, List.append_assoc, List.append_assoc]; exact take_append_eq heb_len
        have hw_take2 : ((w₁ ++ List.replicate L false).drop L).take L = sb := by
          rw [hsplit, List.append_assoc]; exact take_drop_middle heb_len hsb_len
        have hw_take3 : ((w₁ ++ List.replicate L false).drop (2 * L)).take (L * L) = ths := by
          have h2L : (eb ++ sb).length = 2 * L := by simp [heb_len, hsb_len]; omega
          rw [hsplit]; exact take_drop_middle h2L hths_len
        simp only [V, hL, hval, Bool.true_and, hw_take1, hw_take2, hw_take3, heval_wf x hWF,
          Bool.or_eq_true]
        left; left
        rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
        by_contra hall_t
        push Not at hall_t
        obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hall_t
        apply hprem
        refine ⟨Bool.eq_true_of_not_eq_false hs1,
          fun v hv => (List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hs2)) v hv,
          fun i hi hbi => ?_⟩
        have hstep :=
          (List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hs3)) i (List.mem_range.mpr hi)
        simp only [hbi, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hstep
        obtain ⟨⟨ht1, ht2⟩, ht3⟩ := hstep
        obtain ⟨m, hm, htm⟩ := List.all_eq_false.mp ht3
        exact ⟨ht1, fun v hv => List.all_eq_true.mp ht2 v hv, m, hm, Bool.eq_false_iff.mpr htm⟩
    · intro hall
      have hWF : x.WellFormed arity := by
        obtain ⟨w₂, _, hV⟩ := hall (List.replicate (2 * L + L * L) false) (by simp)
        exact (validRepABD_eq_true_iff arity x).mp (Bool.and_eq_true_iff.mp hV).1
      refine ⟨hWF, fun E hminE => ?_⟩
      obtain ⟨⟨hEsub, ⟨σ, hσkb, hσE⟩, hent⟩, hcounter⟩ := (hmin_char x E).mp hminE
      obtain ⟨eb, heb_len, heb_eq⟩ := hmkE_surj x E hEsub
      obtain ⟨sb, hsb_len, hsb_eq⟩ := hassign_surj x σ
      -- Build `ths` of length `L * L`: chunk `i` encodes `τ_{x.H[i]}` if `eb[i] = true` else `0^L`.
      have hth_ex : ∀ i : ℕ, ∃ th : List Bool, th.length = L ∧
          (i < x.H.length → eb.getD i false = true →
            x.kb.eval sem (assignFromBits x.kb.vars th) = true ∧
            (∀ v ∈ (mkE x eb).filter (· != x.H.getD i 0), assignFromBits x.kb.vars th v =
              true) ∧
            ∃ m ∈ x.M, assignFromBits x.kb.vars th m = false) := by
        intro i
        by_cases hok : i < x.H.length ∧ eb.getD i false = true
        · have hmemE : x.H.getD i 0 ∈ E := by
            rw [← heb_eq, List.mem_toFinset]
            exact List.mem_flatMap.mpr
              ⟨i, List.mem_range.mpr hok.1, by simp only [hok.2, ↓reduceIte, List.mem_singleton]⟩
          obtain ⟨τ, hτkb, hτEh, m, hm, hτm⟩ := hcounter _ hmemE
          obtain ⟨th, hth_len, hth_eq⟩ := hassign_surj x τ
          refine ⟨th, hth_len, fun _ _ => ⟨by rwa [heval_congr_vars x _ τ hth_eq], fun v hv => ?_,
            m, hm, by rw [hth_eq m (hWF.1.2.2 m hm)]; exact hτm⟩⟩
          obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
          have hvE : v ∈ E := heb_eq ▸ List.mem_toFinset.mpr hv1
          have hne : v ≠ x.H.getD i 0 := by simpa using hv2
          rw [hth_eq v (hWF.1.2.1 v (List.mem_toFinset.mp (hEsub hvE)))]
          exact hτEh v (Finset.mem_erase.mpr ⟨hne, hvE⟩)
        · exact ⟨List.replicate L false, by simp, fun h1 h2 => (hok ⟨h1, h2⟩).elim⟩
      choose thf hthf_len hthf_spec using hth_ex
      let ths : List Bool := (List.range L).flatMap thf
      have hths_len : ths.length = L * L := by
        have hsum : ∀ n, ((List.range n).flatMap thf).length = n * L := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
            List.flatMap_singleton, hthf_len]; ring
        exact hsum L
      obtain ⟨tb, htb_len, hV⟩ :=
        hall (eb ++ sb ++ ths) (by simp [heb_len, hsb_len, hths_len]; omega)
      have hw1 : ((eb ++ sb ++ ths) ++ tb).take L = eb := by
        rw [List.append_assoc, List.append_assoc]; exact take_append_eq heb_len
      have hw2 : (((eb ++ sb ++ ths) ++ tb).drop L).take L = sb := by
        rw [List.append_assoc]; exact take_drop_middle heb_len hsb_len
      have hw3 : (((eb ++ sb ++ ths) ++ tb).drop (2 * L)).take (L * L) = ths :=
        take_drop_middle (by simp [heb_len, hsb_len]; omega) hths_len
      have hw4 : (((eb ++ sb ++ ths) ++ tb).drop (2 * L + L * L)).take L = tb := by
        rw [drop_append_eq (by simp [heb_len, hsb_len, hths_len]; omega),
          List.take_of_length_le (by omega)]
      simp only [V, hL, (validRepABD_eq_true_iff arity x).mpr hWF, Bool.true_and, hw1, hw2, hw3,
        hw4, heval_wf x hWF, Bool.or_eq_true] at hV
      rcases hV with (hsat_bad | hbad_ent) | hrep_ok
      · exfalso
        have h1' : x.kb.eval sem (assignFromBits x.kb.vars sb) = true := by
          rwa [heval_congr_vars x _ σ hsb_eq]
        have h2' : allTrue x.kb.vars sb (mkE x eb) = true :=
          List.all_eq_true.mpr fun v hv => by
            have hv1 := hEsub (heb_eq ▸ List.mem_toFinset.mpr hv)
            rw [hsb_eq v (hWF.1.2.1 v (List.mem_toFinset.mp hv1))]
            exact hσE v (heb_eq ▸ List.mem_toFinset.mpr hv)
        have h3' : ((List.range x.H.length).all fun i =>
            if eb.getD i false then
              let h := x.H.getD i 0
              let th := (ths.drop (i * L)).take L
              let Eh := (mkE x eb).filter fun v => v != h
              x.kb.eval sem (assignFromBits x.kb.vars th) && allTrue x.kb.vars th Eh &&
                !allTrue x.kb.vars th x.M
            else true) = true := by
          rw [List.all_eq_true]; intro i hi
          have hi' := List.mem_range.mp hi
          split_ifs with hbi
          · have hslice : (ths.drop (i * L)).take L = thf i := by
              have hiL : i < L := lt_of_lt_of_le hi' (repABD_lengths_le encRel x).1
              have hsplit : ths =
                (List.range i).flatMap thf ++ thf i ++ (List.range (L - i -
                  1)).flatMap (fun j => thf (i + 1 + j)) := by
                have hrl : List.range L =
                  List.range i ++ [i] ++ (List.range (L - i - 1)).map (fun j => i + 1 + j) := by
                  have h1 : L = i + 1 + (L - i - 1) := by omega
                  conv_lhs => rw [h1, List.range_add, List.range_succ]
                simp [ths, hrl, List.flatMap_append, List.flatMap_map]
              have hpre : ((List.range i).flatMap thf).length = i * L := by
                have hsum : ∀ n, ((List.range n).flatMap thf).length = n * L := by
                  intro n; induction n with
                  | zero => simp
                  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
                    List.flatMap_singleton, hthf_len]; ring
                exact hsum i
              rw [hsplit]; exact take_drop_middle hpre (hthf_len i)
            rw [hslice]
            obtain ⟨ht1, ht2, m, hm, htm⟩ := hthf_spec i hi' hbi
            simp only [ht1, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨List.all_eq_true.mpr ht2,
              List.all_eq_false.mpr ⟨m, hm, Bool.eq_false_iff.mp htm⟩⟩
          · rfl
        simp only [h1', h2', h3', Bool.and_self, Bool.not_true, Bool.false_eq_true] at hsat_bad
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad_ent
        obtain ⟨⟨h1', h2'⟩, h3'⟩ := hbad_ent
        obtain ⟨m, hm, hmf⟩ := List.all_eq_false.mp h3'
        have hmt := hent (assignFromBits x.kb.vars tb) h1'
          (fun v hv => List.all_eq_true.mp h2' v (List.mem_toFinset.mp (heb_eq.symm ▸ hv))) m hm
        rw [hmt] at hmf; exact absurd hmf (by decide)
      · obtain ⟨E', hE', hd⟩ := List.any_eq_true.mp hrep_ok
        refine ⟨E', hE', ?_⟩
        have := decide_eq_true_eq.mp hd
        rwa [symmDiffCardList_eq, heb_eq] at this
  -- Part 3: `{x | x.WellFormed ∧ ∀ E' ∈ x.S, IsExplanation E'} ∈ PiP 2` and `IsMinExplanation` ∈
  -- `PiP 2`!
  have hS_expl : {x : RepABDInstance Rel | x.WellFormed arity ∧
      ∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset} ∈ PiP 2 (encRepABDInstance encRel)
        := by
    let p₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
    let p₂ : Polynomial ℕ := Polynomial.X
    let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
      let L := (encRepABDInstance encRel x).length
      let jb := w.take L
      let tbS := (w.drop L).take L
      let sigS := (w.drop (2 * L)).take L
      let Vvars := x.kb.vars
      let j := (List.range L).countP fun t => jb.getD t false
      validRepABD arity x &&
        (if j < x.S.length then
          x.kb.all (fun c => evalBounded arity sem c.rel
            (c.scope.map (assignFromBits Vvars sigS))) && allTrue Vvars sigS (x.S.getD j [])
        else true) &&
        (x.S.all fun E' =>
          !(x.kb.all (fun c => evalBounded arity sem c.rel
            (c.scope.map (assignFromBits Vvars tbS))) && allTrue Vvars tbS E') ||
            allTrue Vvars tbS x.M)
    have hV_poly : ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
      have hx := fst (encRepABDInstance encRel) encBits
      have hw := snd (encRepABDInstance encRel) encBits
      have hL := (encoding_length (encRepABDInstance encRel)).comp hx
      have hjb := hw.bitsTakeWithInput hL
      have htbS := (hw.bitsDropWithInput hL).bitsTakeWithInput hL
      have hsigS := (hw.bitsDropWithInput (unary_mul.comp ((const 2).prod hL))).bitsTakeWithInput hL
      have hkb := (encRepABDInstance_kb_polyTime encRel).comp hx
      have hM := (encRepABDInstance_M_polyTime encRel).comp hx
      have hS := (encRepABDInstance_S_polyTime encRel).comp hx
      have hVvars : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool => p.1.kb.vars) _
          (encList encNat) := flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
      have hj : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool =>
          (List.range (encRepABDInstance encRel p.1).length).countP fun t =>
            (p.2.take (encRepABDInstance encRel p.1).length).getD t false) _ encUnary :=
        countPWithInput (unary_range' hL) (bitsGetDWithInput (hjb.comp (fst _ _)) (snd _ _) false)
      have hEj := listGetDWithInput hS hj []
      have heval_sig := hevalA.comp ((hkb.prod hVvars).prod hsigS)
      have heval_tb := hevalA.comp ((hkb.prod hVvars).prod htbS)
      have hcons := (unary_lt.comp (hj.prod ((length_list (encList encNat)).comp hS))).ite
        (bool_and.comp (heval_sig.prod (hallTrue_poly.comp ((hVvars.prod hsigS).prod hEj))))
        (const true)
      let eQ := encPair (encPair (encRepABDInstance encRel) encBits) (encList encNat)
      have heval_tb_fst : ComputableInPolyTime (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            q.1.1.kb.all fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits
              q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
                (encRepABDInstance encRel q.1.1).length)))) eQ encBool := by
        simpa only [Function.comp_def] using heval_tb.comp (fst _ _)
      have hall_tb_E : ComputableInPolyTime (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            allTrue q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
              (encRepABDInstance encRel q.1.1).length) q.2) eQ encBool := by
        simpa only [Function.comp_def] using
          hallTrue_poly.comp (((hVvars.prod htbS).comp (fst _ _)).prod (snd _ _))
      have hall_tb_M : ComputableInPolyTime (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            allTrue q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
              (encRepABDInstance encRel q.1.1).length) q.1.1.M) eQ encBool := by
        simpa only [Function.comp_def] using
          hallTrue_poly.comp (((hVvars.prod htbS).prod hM).comp (fst _ _))
      have hent_body : ComputableInPolyTime (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            !(q.1.1.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map (assignFromBits
                q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
                  (encRepABDInstance encRel q.1.1).length)))) &&
              allTrue q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
                (encRepABDInstance encRel q.1.1).length) q.2) ||
            allTrue q.1.1.kb.vars ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
              (encRepABDInstance encRel q.1.1).length) q.1.1.M) eQ encBool := by
        simpa only [Function.comp_def] using
          bool_or.comp ((bool_not.comp (bool_and.comp (heval_tb_fst.prod hall_tb_E))).prod
            hall_tb_M)
      have hent := allWithInput (test := fun p E' =>
          !(p.1.kb.all (fun c => evalBounded arity sem c.rel (c.scope.map
              (assignFromBits p.1.kb.vars ((p.2.drop (encRepABDInstance encRel p.1).length).take
                (encRepABDInstance encRel p.1).length)))) &&
            allTrue p.1.kb.vars ((p.2.drop (encRepABDInstance encRel p.1).length).take
              (encRepABDInstance encRel p.1).length) E') ||
          allTrue p.1.kb.vars ((p.2.drop (encRepABDInstance encRel p.1).length).take
            (encRepABDInstance encRel p.1).length) p.1.M) hS hent_body
      unfold V
      simpa only [Function.comp_def, decide_eq_true_eq] using
        bool_and.comp ((bool_and.comp
          (((computableInPolyTime_validRepABD encRel arity).comp hx).prod hcons)).prod hent)
    refine ⟨[p₁, p₂], V, rfl, hV_poly, fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, alternation_false_cons,
      alternation_true_cons, alternation_nil, List.append_nil, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, p₁, p₂]
    set L := (encRepABDInstance encRel x).length
    have hL : (encRepABDInstance encRel x).length = L := rfl
    constructor
    · rintro ⟨hWF, hS_ok⟩ w₁ hw₁
      let jb := w₁.take L; let tbS := w₁.drop L
      have hjb_len : jb.length = L := by rw [List.length_take]; omega
      have htbS_len : tbS.length = L := by rw [List.length_drop]; omega
      have hsplit : w₁ = jb ++ tbS := (List.take_append_drop L w₁).symm
      let j := (List.range L).countP fun t => jb.getD t false
      have hval := (validRepABD_eq_true_iff arity x).mpr hWF
      have hcons_ex : ∃ sigS : List Bool, sigS.length = L ∧
          (j < x.S.length → x.kb.eval sem (assignFromBits x.kb.vars sigS) = true ∧
            allTrue x.kb.vars sigS (x.S.getD j []) = true) := by
        by_cases hj : j < x.S.length
        · obtain ⟨σ, hσkb, hσE⟩ := (hS_ok _ (List.getElem_mem hj)).2.1
          obtain ⟨sigS, hsig_len, hsig_eq⟩ := hassign_surj x σ
          refine ⟨sigS, hsig_len, fun _ => ⟨by rwa [heval_congr_vars x _ σ hsig_eq],
            List.all_eq_true.mpr fun v hv => ?_⟩⟩
          rw [List.getD_eq_getElem _ _ hj] at hv
          rw [hsig_eq v (hWF.1.2.1 v (hWF.2.2 _ (List.getElem_mem hj) v hv))]
          exact hσE v (List.mem_toFinset.mpr hv)
        · exact ⟨List.replicate L false, by simp, fun h => (hj h).elim⟩
      obtain ⟨sigS, hsig_len, hsig_spec⟩ := hcons_ex
      refine ⟨sigS, hsig_len, ?_⟩
      have hw1 : (w₁ ++ sigS).take L = jb := by
        rw [hsplit, List.append_assoc]; exact take_append_eq hjb_len
      have hw2 : ((w₁ ++ sigS).drop L).take L = tbS := by
        rw [hsplit]; exact take_drop_middle hjb_len htbS_len
      have hw3 : ((w₁ ++ sigS).drop (2 * L)).take L = sigS := by
        rw [drop_append_eq hw₁, List.take_of_length_le (by omega)]
      simp only [V, hL, hval, Bool.true_and, hw1, hw2, hw3, heval_wf x hWF, Bool.and_eq_true]
      refine ⟨?_, List.all_eq_true.mpr fun E' hE' => ?_⟩
      · split_ifs with hj
        · exact Bool.and_eq_true_iff.mpr (hsig_spec hj)
        · rfl
      · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        by_cases h1 : x.kb.eval sem (assignFromBits x.kb.vars tbS) = true ∧
            allTrue x.kb.vars tbS E' = true
        · right; refine List.all_eq_true.mpr fun m hm => ?_
          exact (hS_ok E' hE').2.2 _ h1.1
            (fun v hv => List.all_eq_true.mp h1.2 v (List.mem_toFinset.mp hv)) m hm
        · left; rw [not_and_or] at h1; rcases h1 with h | h <;> simp [h]
    · intro hall
      have hWF : x.WellFormed arity := by
        obtain ⟨w₂, _, hV⟩ := hall (List.replicate (2 * L) false) (by simp)
        exact (validRepABD_eq_true_iff arity x).mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hV).1).1
      refine ⟨hWF, fun E' hE' => ⟨fun v hv =>
        List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv)), ?_, ?_⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE'
        have hjL : j < L := lt_of_lt_of_le hj (repABD_lengths_le encRel x).2.2
        let jb : List Bool := (List.range L).map fun t => decide (t < j)
        have hjb_cnt : (List.range L).countP (fun t => jb.getD t false) = j := by
          have hcongr : (List.range L).countP (fun t => jb.getD t false) =
              (List.range L).countP (fun t => decide (t < j)) :=
            List.countP_congr fun t ht => by
              have ht' := List.mem_range.mp ht
              rw [List.getD_eq_getElem _ _ (by simp [jb, ht']), List.getElem_map,
                List.getElem_range]
          rw [hcongr]; exact countP_range_lt L j (le_of_lt hjL)
        obtain ⟨sigS, hsig_len, hV⟩ := hall (jb ++ List.replicate L false) (by simp [jb]; omega)
        have hw1 : ((jb ++ List.replicate L false) ++ sigS).take L = jb := by
          rw [List.append_assoc]; exact take_append_eq (by simp [jb])
        have hw3 : (((jb ++ List.replicate L false) ++ sigS).drop (2 * L)).take L = sigS := by
          rw [drop_append_eq (by simp [jb]; omega), List.take_of_length_le (by omega)]
        simp only [V, hL, hw1, hw3, hjb_cnt, hj, ↓reduceIte, heval_wf x hWF, Bool.and_eq_true] at hV
        obtain ⟨⟨_, hkb, hE⟩, _⟩ := hV
        refine ⟨assignFromBits x.kb.vars sigS, hkb, fun v hv => ?_⟩
        have hv' := List.all_eq_true.mp hE v
          (by rw [List.getD_eq_getElem _ _ hj]; exact List.mem_toFinset.mp hv)
        exact hv'
      · intro τ hτkb hτE m hm
        obtain ⟨tbS, htb_len, htb_eq⟩ := hassign_surj x τ
        obtain ⟨sigS, hsig_len, hV⟩ :=
          hall (List.replicate L false ++ tbS) (by simp [htb_len]; omega)
        have hw2 : (((List.replicate L false ++ tbS) ++ sigS).drop L).take L = tbS :=
          take_drop_middle (by simp) htb_len
        simp only [V, hL, hw2, heval_wf x hWF, Bool.and_eq_true] at hV
        have hent_e := (List.all_eq_true.mp hV.2) E' hE'
        have hkb_t : x.kb.eval sem (assignFromBits x.kb.vars tbS) = true := by
          rwa [heval_congr_vars x _ τ htb_eq]
        have hE_t : allTrue x.kb.vars tbS E' = true := List.all_eq_true.mpr fun v hv => by
          rw [htb_eq v (hWF.1.2.1 v (hWF.2.2 E' hE' v hv))]; exact hτE v (List.mem_toFinset.mpr hv)
        simp only [hkb_t, hE_t, Bool.and_self, Bool.not_true, Bool.false_or] at hent_e
        rw [← htb_eq m (hWF.1.2.2 m hm)]; exact (List.all_eq_true.mp hent_e) m hm
  have hS_min : {x : RepABDInstance Rel | x.WellFormed arity ∧
      ∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset} ∈ PiP 2 (encRepABDInstance encRel)
        := by
    have hS_only_min : {x : RepABDInstance Rel | x.WellFormed arity ∧
        ∀ E' ∈ x.S, ∀ h ∈ E'.toFinset, ∃ τ, x.kb.eval sem τ = true ∧
          (∀ v ∈ E'.toFinset.erase h, τ v = true) ∧ ∃ m ∈ x.M, τ m = false} ∈
        PiP 2 (encRepABDInstance encRel) := by
      let p₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
      let p₂ : Polynomial ℕ := Polynomial.X
      let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
        let L := (encRepABDInstance encRel x).length
        let jb := w.take L
        let ib := (w.drop L).take L
        let tmin := (w.drop (2 * L)).take L
        let Vvars := x.kb.vars
        let j := (List.range L).countP fun t => jb.getD t false
        let i := (List.range L).countP fun t => ib.getD t false
        validRepABD arity x &&
          (if j < x.S.length && i < x.H.length && (x.S.getD j []).contains (x.H.getD i 0) then
            let Eh := (x.S.getD j []).filter fun v => v != x.H.getD i 0
            x.kb.all (fun c => evalBounded arity sem c.rel
              (c.scope.map (assignFromBits Vvars tmin))) &&
              allTrue Vvars tmin Eh && !allTrue Vvars tmin x.M
          else true)
      have hV_poly :
          ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
        have hx := fst (encRepABDInstance encRel) encBits
        have hw := snd (encRepABDInstance encRel) encBits
        have hL := (encoding_length (encRepABDInstance encRel)).comp hx
        have hjb := hw.bitsTakeWithInput hL
        have hib := (hw.bitsDropWithInput hL).bitsTakeWithInput hL
        have htmin :=
          (hw.bitsDropWithInput (unary_mul.comp ((const 2).prod hL))).bitsTakeWithInput hL
        have hkb := (encRepABDInstance_kb_polyTime encRel).comp hx
        have hH := (encRepABDInstance_H_polyTime encRel).comp hx
        have hM := (encRepABDInstance_M_polyTime encRel).comp hx
        have hS := (encRepABDInstance_S_polyTime encRel).comp hx
        have hVvars : ComputableInPolyTime
            (fun p : RepABDInstance Rel × List Bool => p.1.kb.vars) _ (encList encNat) :=
          flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
        have hj : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool =>
            (List.range (encRepABDInstance encRel p.1).length).countP fun t =>
              (p.2.take (encRepABDInstance encRel p.1).length).getD t false) _ encUnary :=
          countPWithInput (unary_range' hL)
            (bitsGetDWithInput (hjb.comp (fst _ _)) (snd _ _) false)
        have hi : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool =>
            (List.range (encRepABDInstance encRel p.1).length).countP fun t =>
              ((p.2.drop (encRepABDInstance encRel p.1).length).take
                (encRepABDInstance encRel p.1).length).getD t false) _ encUnary :=
          countPWithInput (unary_range' hL)
            (bitsGetDWithInput (hib.comp (fst _ _)) (snd _ _) false)
        have hEj := listGetDWithInput hS hj []
        have hHi := listGetDWithInput hH hi 0
        have hcond := bool_and.comp ((bool_and.comp
          ((unary_lt.comp (hj.prod ((length_list (encList encNat)).comp hS))).prod
           (unary_lt.comp (hi.prod ((length_list encNat).comp hH))))).prod
          (contains hEj hHi))
        have hne_pred : ComputableInPolyTime
            (fun q : (RepABDInstance Rel × List Bool) × ℕ =>
              q.2 != q.1.1.H.getD ((List.range (encRepABDInstance encRel q.1.1).length).countP
                fun t => ((q.1.2.drop (encRepABDInstance encRel q.1.1).length).take
                  (encRepABDInstance encRel q.1.1).length).getD t false) 0)
            (encPair (encPair (encRepABDInstance encRel) encBits) encNat) encBool := by
          simpa only [Function.comp_def] using
            ComputableInPolyTime.bne (snd _ _) (hHi.comp (fst _ _))
        have hEh := filterWithInput (test := fun p v => v != p.1.H.getD
          ((List.range (encRepABDInstance encRel p.1).length).countP
            fun t => ((p.2.drop (encRepABDInstance encRel p.1).length).take
              (encRepABDInstance encRel p.1).length).getD t false) 0) hEj hne_pred
        have heval := (computableInPolyTime_evalAssign encRel arity sem).comp
          ((hkb.prod hVvars).prod htmin)
        exact bool_and.comp (((computableInPolyTime_validRepABD encRel arity).comp hx).prod
          (hcond.ite (bool_and.comp ((bool_and.comp (heval.prod
            (hallTrue_poly.comp ((hVvars.prod htmin).prod hEh)))).prod
            (bool_not.comp (hallTrue_poly.comp ((hVvars.prod htmin).prod hM))))) (const true)))
      refine ⟨[p₁, p₂], V, rfl, hV_poly, fun x => ?_⟩
      simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, alternation_false_cons,
        alternation_true_cons, alternation_nil, List.append_nil, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, p₁, p₂]
      set L := (encRepABDInstance encRel x).length
      have hL : (encRepABDInstance encRel x).length = L := rfl
      constructor
      · rintro ⟨hWF, hmin_c⟩ w₁ hw₁
        let jb := w₁.take L; let ib := w₁.drop L
        have hjb_len : jb.length = L := by rw [List.length_take]; omega
        have hib_len : ib.length = L := by rw [List.length_drop]; omega
        have hsplit : w₁ = jb ++ ib := (List.take_append_drop L w₁).symm
        let j := (List.range L).countP fun t => jb.getD t false
        let i := (List.range L).countP fun t => ib.getD t false
        have hval := (validRepABD_eq_true_iff arity x).mpr hWF
        by_cases hc : j < x.S.length ∧ i < x.H.length ∧
          (x.S.getD j []).contains (x.H.getD i 0) = true
        · obtain ⟨hj, hi, hmem⟩ := hc
          have hmem' : x.H.getD i 0 ∈ (x.S.getD j []).toFinset :=
            List.mem_toFinset.mpr (by rwa [List.contains_eq_mem, decide_eq_true_eq] at hmem)
          obtain ⟨τ, hτkb, hτEh, m, hm, hτm⟩ :=
            hmin_c _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) _ hmem'
          obtain ⟨tmin, htmin_len, htmin_eq⟩ := hassign_surj x τ
          refine ⟨tmin, htmin_len, ?_⟩
          have hw1 : (w₁ ++ tmin).take L = jb := by
            rw [hsplit, List.append_assoc]; exact take_append_eq hjb_len
          have hw2 : ((w₁ ++ tmin).drop L).take L = ib := by
            rw [hsplit]; exact take_drop_middle hjb_len hib_len
          have hw3 : ((w₁ ++ tmin).drop (2 * L)).take L = tmin := by
            rw [drop_append_eq hw₁, List.take_of_length_le (by omega)]
          dsimp only [V]
          rw [hL, hval, hw1, hw2, hw3, decide_eq_true hj, decide_eq_true hi, hmem]
          simp only [Bool.true_and, Bool.and_self, ↓reduceIte, heval_wf x hWF, Bool.and_eq_true,
            Bool.not_eq_true']
          refine ⟨⟨by rwa [heval_congr_vars x _ τ htmin_eq], List.all_eq_true.mpr fun v hv => ?_⟩,
            List.all_eq_false.mpr ⟨m, hm, by
              rw [htmin_eq m (hWF.1.2.2 m hm)]; exact Bool.eq_false_iff.mp hτm⟩⟩
          obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
          rw [htmin_eq v (hWF.1.2.1 v (hWF.2.2 _
            (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) v hv1))]
          exact hτEh v (Finset.mem_erase.mpr ⟨by simpa [i] using hv2, List.mem_toFinset.mpr hv1⟩)
        · refine ⟨List.replicate L false, by simp, ?_⟩
          have hw1 : (w₁ ++ List.replicate L false).take L = jb := by
            rw [hsplit, List.append_assoc]; exact take_append_eq hjb_len
          have hw2 : ((w₁ ++ List.replicate L false).drop L).take L = ib := by
            rw [hsplit]; exact take_drop_middle hjb_len hib_len
          have hcf : (decide (j < x.S.length) && decide (i < x.H.length) &&
              (x.S.getD j []).contains (x.H.getD i 0)) = false := by
            by_cases h1 : j < x.S.length <;> by_cases h2 : i < x.H.length <;> simp_all
          dsimp only [V]
          rw [hL, hval, hw1, hw2, hcf]
          rfl
      · intro hall
        have hWF : x.WellFormed arity := by
          obtain ⟨w₂, _, hV⟩ := hall (List.replicate (2 * L) false) (by simp)
          exact (validRepABD_eq_true_iff arity x).mp (Bool.and_eq_true_iff.mp hV).1
        refine ⟨hWF, fun E' hE' h hh => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE'
        have hhH : h ∈ x.H := hWF.2.2 _ (List.getElem_mem hj) h (List.mem_toFinset.mp hh)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hhH
        have hjL : j < L := lt_of_lt_of_le hj (repABD_lengths_le encRel x).2.2
        have hiL : i < L := lt_of_lt_of_le hi (repABD_lengths_le encRel x).1
        have hcnt : ∀ (k : ℕ) (hk : k < L),
            (List.range L).countP
              (fun t => ((List.range L).map fun s => decide (s < k)).getD t false) = k := by
          intro k hk
          rw [List.countP_congr fun t ht => by
            have ht' := List.mem_range.mp ht
            rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map, List.getElem_range]]
          exact countP_range_lt L k (le_of_lt hk)
        let jb := (List.range L).map fun s => decide (s < j)
        let ib := (List.range L).map fun s => decide (s < i)
        obtain ⟨tmin, htmin_len, hV⟩ := hall (jb ++ ib) (by simp [jb, ib]; omega)
        have hw1 : ((jb ++ ib) ++ tmin).take L = jb := by
          rw [List.append_assoc]; exact take_append_eq (by simp [jb])
        have hw2 : (((jb ++ ib) ++ tmin).drop L).take L = ib :=
          take_drop_middle (by simp [jb]) (by simp [ib])
        have hw3 : (((jb ++ ib) ++ tmin).drop (2 * L)).take L = tmin := by
          rw [drop_append_eq (by simp [jb, ib]; omega), List.take_of_length_le (by omega)]
        have hmem_c : (x.S.getD j []).contains (x.H.getD i 0) = true := by
          rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi, List.contains_eq_mem,
            decide_eq_true_eq]
          exact List.mem_toFinset.mp hh
        dsimp only [V] at hV
        rw [hL, hw1, hw2, hw3, hcnt j hjL, hcnt i hiL, decide_eq_true hj, decide_eq_true hi,
          hmem_c] at hV
        simp only [Bool.and_self, ↓reduceIte, heval_wf x hWF, Bool.and_eq_true,
          Bool.not_eq_true'] at hV
        obtain ⟨_, ⟨hkb, hEh⟩, hM⟩ := hV
        obtain ⟨m, hm, hmf⟩ := List.all_eq_false.mp hM
        refine ⟨assignFromBits x.kb.vars tmin, hkb, fun v hv => ?_, m, hm,
          Bool.eq_false_iff.mpr hmf⟩
        obtain ⟨hne, hvE⟩ := Finset.mem_erase.mp hv
        exact List.all_eq_true.mp hEh v (List.mem_filter.mpr
          ⟨by rw [List.getD_eq_getElem _ _ hj]; exact List.mem_toFinset.mp hvE,
           by rw [List.getD_eq_getElem _ _ hi]; simpa using hne⟩)
    have h1_eq : {x : RepABDInstance Rel | x.WellFormed arity ∧
        ∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset} =
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset} ∩
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E' ∈ x.S, ∀ h ∈ E'.toFinset, ∃ τ, x.kb.eval sem τ = true ∧
            (∀ v ∈ E'.toFinset.erase h, τ v = true) ∧ ∃ m ∈ x.M, τ m = false} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hmin_char]
      exact ⟨fun ⟨hW, h⟩ => ⟨⟨hW, fun E' hE' => (h E' hE').1⟩, ⟨hW, fun E' hE' => (h E' hE').2⟩⟩,
        fun ⟨⟨hW, h1⟩, ⟨_, h2⟩⟩ => ⟨hW, fun E' hE' => ⟨h1 E' hE', h2 E' hE'⟩⟩⟩
    rw [h1_eq]; exact mem_PiP2_inter hS_expl hS_only_min
  have h1 : RepABD arity sem ∈ PiP 2 (encRepABDInstance encRel) := by
    have heq : RepABD arity sem =
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset} ∩
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E : Finset ℕ, IsExplanation sem x.toAbduction E →
          ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k} := by
      ext x; simp only [mem_RepABD_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact mem_PiP2_inter hS_expl h1_cov
  have h2 : RepABDsub arity sem ∈ PiP 2 (encRepABDInstance encRel) := by
    have heq : RepABDsub arity sem =
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset} ∩
        {x : RepABDInstance Rel | x.WellFormed arity ∧
          ∀ E : Finset ℕ, IsMinExplanation sem x.toAbduction E →
          ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k} := by
      ext x; simp only [mem_RepABDsub_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact mem_PiP2_inter hS_min h2_cov
  exact ⟨h1, h2⟩

end Papers.arxiv_2607_21183
