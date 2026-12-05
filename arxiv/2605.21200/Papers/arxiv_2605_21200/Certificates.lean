module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Kondylidou, Jasmin Blanchette, Marijn
   J. H. Heule, "Tao's Equational Proof Challenge Accepted (Technical Report)",
   arXiv:2605.21200, https://arxiv.org/abs/2605.21200. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21200.MagmaTheorems
public import Papers.arxiv_2605_21200.Minimization

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Formal Step-Count Certificates for Krympa's Mixed Magma Proofs

This module constructs and verifies formal `ThreeSegmentProof` and `MixedProof` certificates
in the first-order magma language `magmaLanguage` for the paper's three concrete Krympa
derivations:

1. **Tao's Equational Proof Challenge (`650 ==> 448`, Section 6, `main.tex:829-1044`)**:
   a valid 3-segment proof `taoChallenge_threeSegmentProof` with Segment 1 of 7 Vampire steps
   (including 1 parallel superposition step in Lemma 2), Segment 2 of 9 Twee rewrite steps
   (6 for Lemma 8 + 3 for Lemma 9), and Segment 3 of 4 Twee rewrite steps, totaling **20 steps**
   (7 Vampire + 13 Twee).
2. **Largest Proof-Length Reduction (`947 ==> 3897`, Section 7, `main.tex:1144-1193`)**:
   a valid mixed proof `eq947_mixedProof` of 3 Vampire superposition steps + 7 Twee rewrite
   steps, totaling **10 steps**.
3. **Concrete Three-Segment Example (Example 8, Section 5, `main.tex:756-800`)**:
   a valid 3-segment proof `example8_threeSegmentProof` of 1 Vampire superposition step
   (Lemma 1) + 2 Twee rewrite steps (Lemma 2) + 2 Twee rewrite steps (conjecture), totaling
   **5 steps**.

## Main definitions

- `taoChallenge_threeSegmentProof`: 20-step formal three-segment certificate for `650 ==> 448`.
- `eq947_mixedProof`: 10-step formal mixed proof certificate for `947 ==> 3897`.
- `example8_threeSegmentProof`: 5-step formal three-segment certificate for Example 8.

## Main results

- `taoChallenge_threeSegmentProof_valid`, `taoChallenge_threeSegmentProof_length`:
  validity and exact 20-step (`7 + 9 + 4`) length of Tao's challenge certificate.
- `eq947_mixedProof_valid`, `eq947_mixedProof_length`:
  validity and exact 10-step (`3 + 7`) length of the `947 ==> 3897` certificate.
- `example8_threeSegmentProof_valid`, `example8_threeSegmentProof_length`:
  validity and exact 5-step (`1 + 2 + 2`) length of Example 8's certificate.
-/

namespace Papers.arxiv_2605_21200

open FirstOrder FirstOrder.Language

local infixl:65 " ◈ " => mOp

public section

/-! ### Private Magma Term & Context Builders -/

private abbrev MTerm := magmaLanguage.Term (Fin 6)
private abbrev MEq := UnitEq magmaLanguage (Fin 6)
private abbrev MCtx := TermContext magmaLanguage (Fin 6)
private abbrev MPCtx := ParallelContext magmaLanguage (Fin 6)

private abbrev vx : MTerm := Term.var 0
private abbrev vy : MTerm := Term.var 1
private abbrev vz : MTerm := Term.var 2
private abbrev vw : MTerm := Term.var 3
private abbrev vv : MTerm := Term.var 4
private abbrev vu : MTerm := Term.var 5

private def mkSub (t0 t1 t2 t3 t4 t5 : MTerm) : Fin 6 → MTerm :=
  ![t0, t1, t2, t3, t4, t5]

private def ctxL (c : MCtx) (r : MTerm) : MCtx :=
  TermContext.func magmaOp 0 c ![r, r]

private def ctxR (l : MTerm) (c : MCtx) : MCtx :=
  TermContext.func magmaOp 1 c ![l, l]

private def pOp (c₁ c₂ : MPCtx) : MPCtx :=
  ParallelContext.func magmaOp ![c₁, c₂]

private theorem ctxL_fill (c : MCtx) (r u : MTerm) :
    (ctxL c r).fill u = c.fill u ◈ r := by
  rw [ctxL, TermContext.fill_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem ctxR_fill (l : MTerm) (c : MCtx) (u : MTerm) :
    (ctxR l c).fill u = l ◈ c.fill u := by
  rw [ctxR, TermContext.fill_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem ctxL_relabel_fill (c : MCtx) (r : MTerm) (u : magmaLanguage.Term (Fin 6 ⊕ Fin 6)) :
    ((ctxL c r).relabel Sum.inr).fill u = ((c.relabel Sum.inr).fill u) ◈ (r.relabel Sum.inr) := by
  rw [ctxL, TermContext.relabel_func, TermContext.fill_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem ctxR_relabel_fill (l : MTerm) (c : MCtx) (u : magmaLanguage.Term (Fin 6 ⊕ Fin 6)) :
    ((ctxR l c).relabel Sum.inr).fill u = (l.relabel Sum.inr) ◈ ((c.relabel Sum.inr).fill u) := by
  rw [ctxR, TermContext.relabel_func, TermContext.fill_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pOp_fillAll (c₁ c₂ : MPCtx) (u : MTerm) :
    (pOp c₁ c₂).fillAll u = c₁.fillAll u ◈ c₂.fillAll u := by
  rw [pOp, ParallelContext.fillAll_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pOp_relabel_fillAll (c₁ c₂ : MPCtx) (u : magmaLanguage.Term (Fin 6 ⊕ Fin 6)) :
    ((pOp c₁ c₂).relabel Sum.inr).fillAll u =
      ((c₁.relabel Sum.inr).fillAll u) ◈ ((c₂.relabel Sum.inr).fillAll u) := by
  rw [pOp, ParallelContext.relabel_func, ParallelContext.fillAll_func, mOp_eq_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem subst_relabel_inl (a : MTerm) (μ₁ μ₂ : Fin 6 → MTerm) :
    (a.relabel Sum.inl).subst (Sum.elim μ₁ μ₂) = a.subst μ₁ := by
  induction a with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    funext i
    exact ih i

private theorem subst_relabel_inr (a : MTerm) (μ₁ μ₂ : Fin 6 → MTerm) :
    (a.relabel Sum.inr).subst (Sum.elim μ₁ μ₂) = a.subst μ₂ := by
  induction a with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    funext i
    exact ih i

/-- Helper constructing a 1-step Vampire positive single-hole superposition `LemmaProofStep`. -/
private theorem mkVampireSup {Ax : Set MEq} {e₁ e₂ target : MEq}
    (h₁ : e₁ ∈ Ax) (h₂ : e₂ ∈ Ax) (swap₁ swap₂ : Bool)
    (c : MCtx) (u : MTerm) (μ₁ μ₂ : Fin 6 → MTerm)
    (he₂ : cond swap₂ e₂.rhs e₂.lhs = c.fill u)
    (hμ : (cond swap₁ e₁.rhs e₁.lhs).subst μ₁ = u.subst μ₂)
    (hconcL : (((c.relabel Sum.inr).fill
      ((cond swap₁ e₁.lhs e₁.rhs).relabel Sum.inl)).subst (Sum.elim μ₁ μ₂)) = target.lhs)
    (hconcR : ((cond swap₂ e₂.lhs e₂.rhs).subst μ₂) = target.rhs) :
    LemmaProofStep Ax target 1 := by
  let t := cond swap₁ e₁.rhs e₁.lhs
  let t' := cond swap₁ e₁.lhs e₁.rhs
  let s' := cond swap₂ e₂.lhs e₂.rhs
  let μ : Fin 6 ⊕ Fin 6 → MTerm := Sum.elim μ₁ μ₂
  have h1c : UnitClause.eq t t' ∈ (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax ∨
      UnitClause.eq t' t ∈ (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax := by
    cases swap₁
    · exact Or.inl ⟨e₁, h₁, rfl⟩
    · exact Or.inr ⟨e₁, h₁, rfl⟩
  have h2c : UnitClause.ofSign EqSign.pos (c.fill u) s' ∈
        (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax ∨
      UnitClause.ofSign EqSign.pos s' (c.fill u) ∈
        (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax := by
    cases swap₂
    · exact Or.inl ⟨e₂, h₂, by simp only [UnitClause.ofSign_pos, ← he₂, s']; rfl⟩
    · exact Or.inr ⟨e₂, h₂, by simp only [UnitClause.ofSign_pos, ← he₂, s']; rfl⟩
  have hμ' : IsUnifier μ (t.relabel Sum.inl) (u.relabel Sum.inr) := by
    rw [isUnifier_iff, subst_relabel_inl, subst_relabel_inr]
    exact hμ
  have hraw := SupStep.sup (sgn := EqSign.pos) (c := c) (u := u) (s' := s') h1c h2c hμ'
  rw [UnitClause.ofSign_pos, hconcL, subst_relabel_inr, hconcR] at hraw
  exact LemmaProofStep.vampire hraw

/-- Helper constructing a 1-step Vampire positive parallel superposition `LemmaProofStep`. -/
private theorem mkVampireParSup {Ax : Set MEq} {e₁ e₂ target : MEq}
    (h₁ : e₁ ∈ Ax) (h₂ : e₂ ∈ Ax) (swap₁ : Bool)
    (cL cR : MPCtx) (u : MTerm) (μ₁ μ₂ : Fin 6 → MTerm)
    (hL : e₂.lhs = cL.fillAll u) (hR : e₂.rhs = cR.fillAll u)
    (hμ : (cond swap₁ e₁.rhs e₁.lhs).subst μ₁ = u.subst μ₂)
    (hconcL : (((cL.relabel Sum.inr).fillAll
      ((cond swap₁ e₁.lhs e₁.rhs).relabel Sum.inl)).subst (Sum.elim μ₁ μ₂)) = target.lhs)
    (hconcR : (((cR.relabel Sum.inr).fillAll
      ((cond swap₁ e₁.lhs e₁.rhs).relabel Sum.inl)).subst (Sum.elim μ₁ μ₂)) =
        target.rhs) :
    LemmaProofStep Ax target 1 := by
  let t := cond swap₁ e₁.rhs e₁.lhs
  let t' := cond swap₁ e₁.lhs e₁.rhs
  let μ : Fin 6 ⊕ Fin 6 → MTerm := Sum.elim μ₁ μ₂
  have h1c : UnitClause.eq t t' ∈ (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax ∨
      UnitClause.eq t' t ∈ (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax := by
    cases swap₁
    · exact Or.inl ⟨e₁, h₁, rfl⟩
    · exact Or.inr ⟨e₁, h₁, rfl⟩
  have h2c : UnitClause.ofSign EqSign.pos (cL.fillAll u) (cR.fillAll u) ∈
      (fun eq : MEq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax :=
    ⟨e₂, h₂, by rw [UnitClause.ofSign_pos, ← hL, ← hR]⟩
  have hμ' : IsUnifier μ (t.relabel Sum.inl) (u.relabel Sum.inr) := by
    rw [isUnifier_iff, subst_relabel_inl, subst_relabel_inr]
    exact hμ
  have hraw := SupStep.parSup (sgn := EqSign.pos) (cL := cL) (cR := cR) (u := u) h1c h2c hμ'
  rw [UnitClause.ofSign_pos, hconcL, hconcR] at hraw
  exact LemmaProofStep.vampire hraw

/-- Helper constructing a single `EqRewriteStep` left-to-right (`rev = false`) or right-to-left
(`rev = true`). -/
private theorem mkRwStep {Ax : Set MEq} {e : MEq} (he : e ∈ Ax) (rev : Bool)
    (c : MCtx) (σ : Fin 6 → MTerm) {t₁ t₂ : MTerm}
    (h₁ : t₁ = c.fill ((cond rev e.rhs e.lhs).subst σ))
    (h₂ : t₂ = c.fill ((cond rev e.lhs e.rhs).subst σ)) :
    EqRewriteStep Ax t₁ t₂ := by
  cases rev with
  | false => exact eqRewriteStep_of_mem he c σ h₁ h₂
  | true => exact eqRewriteStep_of_mem_symm he c σ h₁ h₂

/-! ### Certificate 1: Example 8 (`main.tex:756-800`, 5-Step Three-Segment Proof) -/

/-- Axiom of Example 8 in `magmaLanguage`: `x = ((x ◇ (y ◇ z)) ◇ z) ◇ z`. -/
def ex8AxTerm : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx, ((vx ◈ (vy ◈ vz)) ◈ vz) ◈ vz⟩

/-- Departure Lemma (1) of Example 8 in `magmaLanguage`: `((x ◇ y) ◇ z) ◇ z = x`. -/
def ex8Lem1Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨((vx ◈ vy) ◈ vz) ◈ vz, vx⟩

/-- Arrival Lemma (2) of Example 8 in `magmaLanguage`: `x ◇ y = x ◇ z`. -/
def ex8Lem2Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx ◈ vy, vx ◈ vz⟩

/-- Conjecture of Example 8 in `magmaLanguage`: `x = ((x ◇ y) ◇ (z ◇ x)) ◇ y`. -/
def ex8ConjTerm : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx, ((vx ◈ vy) ◈ (vz ◈ vx)) ◈ vy⟩

/-- **Formal 5-step Krympa three-segment proof of Example 8** (`main.tex:756-800`):
1 Vampire superposition step (Lemma 1) + 2 Twee steps (Lemma 2) + 2 Twee steps (conjecture). -/
def example8_threeSegmentProof : ThreeSegmentProof magmaLanguage (Fin 6) where
  departure := ex8Lem1Term
  arrival := ex8Lem2Term
  conjecture := ex8ConjTerm
  seg1 := ⟨[(ex8Lem1Term, 1)]⟩
  seg2 := ⟨[(ex8Lem2Term, 2)]⟩
  seg3 := ⟨[(ex8ConjTerm, 2)]⟩

theorem example8_threeSegmentProof_length :
    example8_threeSegmentProof.concat.length = 5 := by
  simp only [ThreeSegmentProof.concat_length, example8_threeSegmentProof, MixedProof.length_mk,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  decide

theorem example8_threeSegmentProof_valid :
    example8_threeSegmentProof.Valid {ex8AxTerm} := by
  rw [ThreeSegmentProof.valid_iff]
  refine ⟨?_, (MixedProof.mem_lemmas_iff _ _).mpr ⟨1, List.mem_cons_self⟩,
    ?_, (MixedProof.mem_lemmas_iff _ _).mpr ⟨2, List.mem_cons_self⟩,
    ?_, (MixedProof.mem_lemmas_iff _ _).mpr ⟨2, List.mem_cons_self⟩⟩
  · -- Segment 1: Lemma 1 in 1 Vampire superposition step from two copies of Axiom
    rw [example8_threeSegmentProof, MixedProof.valid_mk_cons]
    refine ⟨?_, MixedProof.valid_mk_nil _⟩
    let c : MCtx := ctxL (ctxL (ctxR vx TermContext.hole) vz) vz
    let μ₁ := mkSub vy vy vz vx vy vz
    let μ₂ := mkSub vx ((vy ◈ (vy ◈ vz)) ◈ vz) vz vx vy vz
    refine mkVampireSup (Set.mem_singleton ex8AxTerm) (Set.mem_singleton ex8AxTerm)
      true true c (vy ◈ vz) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [ex8AxTerm, c, ctxL_fill, ctxR_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [ex8AxTerm, μ₁, μ₂, mkSub]
    · simp [ex8AxTerm, ex8Lem1Term, c, ctxL_relabel_fill, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [ex8AxTerm, ex8Lem1Term, μ₂, mkSub]
  · -- Segment 2: Lemma 2 in 2 Twee rewrite steps from Lemma 1
    rw [example8_threeSegmentProof, MixedProof.valid_mk_cons]
    refine ⟨?_, MixedProof.valid_mk_nil _⟩
    have hL1 : ex8Lem1Term ∈ {ex8AxTerm} ∪ (MixedProof.mk [(ex8Lem1Term, 1)]).lemmas :=
      Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr ⟨1, List.mem_cons_self⟩)
    have s1 : EqRewriteStep ({ex8AxTerm} ∪ (MixedProof.mk [(ex8Lem1Term, 1)]).lemmas)
        (vx ◈ vy) ((((vx ◈ vy) ◈ vz) ◈ vz) ◈ vz) :=
      mkRwStep hL1 true TermContext.hole (mkSub (vx ◈ vy) vz vz vx vy vz)
        (by simp [ex8Lem1Term, mkSub]) (by simp [ex8Lem1Term, mkSub])
    have s2 : EqRewriteStep ({ex8AxTerm} ∪ (MixedProof.mk [(ex8Lem1Term, 1)]).lemmas)
        ((((vx ◈ vy) ◈ vz) ◈ vz) ◈ vz) (vx ◈ vz) :=
      mkRwStep hL1 false (ctxL TermContext.hole vz) (mkSub vx vy vz vx vy vz)
        (by simp [ex8Lem1Term, ctxL_fill, mkSub]) (by simp [ex8Lem1Term, ctxL_fill, mkSub])
    exact LemmaProofStep.twee (tweeChain_trans (tweeChain_single s1) (tweeChain_single s2))
  · -- Segment 3: Conjecture in 2 Twee rewrite steps from Lemma 1 and Lemma 2
    rw [example8_threeSegmentProof, MixedProof.valid_mk_cons]
    refine ⟨?_, MixedProof.valid_mk_nil _⟩
    let Ax3 := {ex8AxTerm} ∪ (MixedProof.mk [(ex8Lem1Term, 1)]).lemmas ∪
      (MixedProof.mk [(ex8Lem2Term, 2)]).lemmas
    have hL1 : ex8Lem1Term ∈ Ax3 :=
      Or.inl (Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr ⟨1, List.mem_cons_self⟩))
    have hL2 : ex8Lem2Term ∈ Ax3 :=
      Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr ⟨2, List.mem_cons_self⟩)
    have s1 : EqRewriteStep Ax3 vx (((vx ◈ vy) ◈ vy) ◈ vy) :=
      mkRwStep hL1 true TermContext.hole (mkSub vx vy vy vx vy vz)
        (by simp [ex8Lem1Term, mkSub]) (by simp [ex8Lem1Term, mkSub])
    have s2 : EqRewriteStep Ax3 (((vx ◈ vy) ◈ vy) ◈ vy) (((vx ◈ vy) ◈ (vz ◈ vx)) ◈ vy) :=
      mkRwStep hL2 false (ctxL TermContext.hole vy) (mkSub (vx ◈ vy) vy (vz ◈ vx) vx vy vz)
        (by simp [ex8Lem2Term, ctxL_fill, mkSub]) (by simp [ex8Lem2Term, ctxL_fill, mkSub])
    exact LemmaProofStep.twee (tweeChain_trans (tweeChain_single s1) (tweeChain_single s2))

/-! ### Certificate 2: Equation `947 ==> 3897` (`main.tex:1144-1193`, 10-Step Mixed Proof) -/

/-- Equation 947 in `magmaLanguage`: `x = y ◇ ((z ◇ x) ◇ (y ◇ x))`. -/
def eq947Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx, vy ◈ ((vz ◈ vx) ◈ (vy ◈ vx))⟩

/-- Equation 3897 in `magmaLanguage`: `x ◇ x = (y ◇ (z ◇ x)) ◇ x`. -/
def eq3897Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx ◈ vx, (vy ◈ (vz ◈ vx)) ◈ vx⟩

/-- Lemma 1 of `947 ==> 3897`: `w ◇ (y ◇ (w ◇ ((x ◇ y) ◇ (z ◇ y)))) = (x ◇ y) ◇ (z ◇ y)`. -/
def eq947Lem1Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vw ◈ (vy ◈ (vw ◈ ((vx ◈ vy) ◈ (vz ◈ vy)))), (vx ◈ vy) ◈ (vz ◈ vy)⟩

/-- Lemma 2 of `947 ==> 3897`: `z ◇ (y ◇ y) = (x ◇ y) ◇ (z ◇ y)`. -/
def eq947Lem2Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vz ◈ (vy ◈ vy), (vx ◈ vy) ◈ (vz ◈ vy)⟩

/-- Lemma 3 of `947 ==> 3897`: `x ◇ (x ◇ (y ◇ y)) = y`. -/
def eq947Lem3Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx ◈ (vx ◈ (vy ◈ vy)), vy⟩

/-- **Formal 10-step Krympa mixed proof of `947 ==> 3897`** (`main.tex:1144-1193`):
3 Vampire superposition steps (Lemmas 1–3) followed by a 7-step Twee equality chain (Lemma 4). -/
def eq947_mixedProof : MixedProof magmaLanguage (Fin 6) where
  entries := [(eq947Lem1Term, 1), (eq947Lem2Term, 1), (eq947Lem3Term, 1), (eq3897Term, 7)]

theorem eq947_mixedProof_length : eq947_mixedProof.length = 10 := by
  simp only [eq947_mixedProof, MixedProof.length_mk, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  decide

theorem eq947_mixedProof_valid : eq947_mixedProof.Valid {eq947Term} := by
  rw [eq947_mixedProof, MixedProof.valid_mk_cons, MixedProof.valid_mk_cons,
    MixedProof.valid_mk_cons, MixedProof.valid_mk_cons]
  refine ⟨?_, ?_, ?_, ?_, MixedProof.valid_mk_nil _⟩
  · -- Lemma 1 (1 Vampire step: 947 into 947)
    let c : MCtx := ctxR vy (ctxL TermContext.hole (vy ◈ vx))
    let μ₁ := mkSub vy vz vx vx vy vz
    let μ₂ := mkSub ((vx ◈ vy) ◈ (vz ◈ vy)) vw vz vx vy vz
    refine mkVampireSup (Set.mem_singleton eq947Term) (Set.mem_singleton eq947Term)
      true true c (vz ◈ vx) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq947Term, c, ctxR_fill, ctxL_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [eq947Term, μ₁, μ₂, mkSub]
    · simp [eq947Term, eq947Lem1Term, c, ctxR_relabel_fill, ctxL_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq947Term, eq947Lem1Term, μ₂, mkSub]
  · -- Lemma 2 (1 Vampire step: 947 into Lemma 1)
    let c : MCtx := ctxR vw (ctxR vy TermContext.hole)
    let μ₁ := mkSub vy vz vx vx vy vz
    let μ₂ := mkSub vx vy vz vz vy vz
    refine mkVampireSup (Or.inl (Set.mem_singleton _)) (Or.inr (Set.mem_singleton _))
      true false c (vw ◈ ((vx ◈ vy) ◈ (vz ◈ vy))) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq947Lem1Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_false]
    · simp [eq947Term, μ₁, μ₂, mkSub]
    · simp [eq947Term, eq947Lem2Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq947Lem1Term, eq947Lem2Term, μ₂, mkSub]
  · -- Lemma 3 (1 Vampire step: Lemma 2 into 947)
    let c : MCtx := ctxR vy TermContext.hole
    let μ₁ := mkSub vx vy vx vx vy vz
    let μ₂ := mkSub vy vx vx vx vy vz
    refine mkVampireSup (Or.inr (Set.mem_singleton _)) (Or.inl (Or.inl (Set.mem_singleton _)))
      true true c ((vz ◈ vx) ◈ (vy ◈ vx)) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq947Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [eq947Lem2Term, μ₁, μ₂, mkSub]
    · simp [eq947Lem2Term, eq947Lem3Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq947Term, eq947Lem3Term, μ₂, mkSub]
  · -- Lemma 4 / Equation 3897 (7-step Twee equality chain from Lemmas 2 and 3)
    let Ax3 : Set MEq := {eq947Term} ∪ {eq947Lem1Term} ∪ {eq947Lem2Term} ∪ {eq947Lem3Term}
    have h2 : eq947Lem2Term ∈ Ax3 := Or.inl (Or.inr (Set.mem_singleton _))
    have h3 : eq947Lem3Term ∈ Ax3 := Or.inr (Set.mem_singleton _)
    let A : MTerm := vy ◈ (vz ◈ vx)
    let X : MTerm := vx ◈ vx
    let t0 : MTerm := X
    let t1 : MTerm := A ◈ (A ◈ (X ◈ X))
    let t2 : MTerm := A ◈ (A ◈ (vz ◈ (vz ◈ ((X ◈ X) ◈ (X ◈ X)))))
    let t3 : MTerm := A ◈ (A ◈ (vz ◈ (vz ◈ (X ◈ (X ◈ X)))))
    let t4 : MTerm := A ◈ (A ◈ (vz ◈ (vz ◈ vx)))
    let t5 : MTerm := A ◈ (vz ◈ ((vz ◈ vx) ◈ (vz ◈ vx)))
    let t6 : MTerm := A ◈ (vz ◈ (vz ◈ X))
    let t7 : MTerm := A ◈ vx
    have s1 : EqRewriteStep Ax3 t0 t1 :=
      mkRwStep h3 true TermContext.hole (mkSub A X vz vx vy vz)
        (by simp [eq947Lem3Term, t0, mkSub]) (by simp [eq947Lem3Term, t1, mkSub])
    have s2 : EqRewriteStep Ax3 t1 t2 :=
      mkRwStep h3 true (ctxR A (ctxR A TermContext.hole)) (mkSub vz (X ◈ X) vz vx vy vz)
        (by simp [eq947Lem3Term, t1, ctxR_fill, mkSub])
        (by simp [eq947Lem3Term, t2, ctxR_fill, mkSub])
    have s3 : EqRewriteStep Ax3 t2 t3 :=
      mkRwStep h2 true (ctxR A (ctxR A (ctxR vz (ctxR vz TermContext.hole))))
        (mkSub X X X vx vy vz)
        (by simp [eq947Lem2Term, t2, ctxR_fill, mkSub])
        (by simp [eq947Lem2Term, t3, ctxR_fill, mkSub])
    have s4 : EqRewriteStep Ax3 t3 t4 :=
      mkRwStep h3 false (ctxR A (ctxR A (ctxR vz (ctxR vz TermContext.hole))))
        (mkSub X vx vz vx vy vz)
        (by simp [eq947Lem3Term, t3, X, ctxR_fill, mkSub])
        (by simp [eq947Lem3Term, t4, ctxR_fill, mkSub])
    have s5 : EqRewriteStep Ax3 t4 t5 :=
      mkRwStep h2 true (ctxR A TermContext.hole) (mkSub vy (vz ◈ vx) vz vx vy vz)
        (by simp [eq947Lem2Term, t4, A, ctxR_fill, mkSub])
        (by simp [eq947Lem2Term, t5, ctxR_fill, mkSub])
    have s6 : EqRewriteStep Ax3 t5 t6 :=
      mkRwStep h2 true (ctxR A (ctxR vz TermContext.hole)) (mkSub vz vx vz vx vy vz)
        (by simp [eq947Lem2Term, t5, ctxR_fill, mkSub])
        (by simp [eq947Lem2Term, t6, X, ctxR_fill, mkSub])
    have s7 : EqRewriteStep Ax3 t6 t7 :=
      mkRwStep h3 false (ctxR A TermContext.hole) (mkSub vz vx vz vx vy vz)
        (by simp [eq947Lem3Term, t6, X, ctxR_fill, mkSub])
        (by simp [eq947Lem3Term, t7, ctxR_fill, mkSub])
    exact LemmaProofStep.twee
      (tweeChain_trans (tweeChain_single s1)
        (tweeChain_trans (tweeChain_single s2)
          (tweeChain_trans (tweeChain_single s3)
            (tweeChain_trans (tweeChain_single s4)
              (tweeChain_trans (tweeChain_single s5)
                (tweeChain_trans (tweeChain_single s6) (tweeChain_single s7)))))))

/-! ### Certificate 3: Tao's Challenge (`650 ==> 448`, 20-Step Three-Segment Proof) -/

/-- Equation 650 in `magmaLanguage`: `x = x ◇ (y ◇ ((z ◇ x) ◇ y))`. -/
def eq650Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx, vx ◈ (vy ◈ ((vz ◈ vx) ◈ vy))⟩

/-- Equation 448 in `magmaLanguage`: `x = x ◇ (y ◇ (z ◇ (x ◇ z)))`. -/
def eq448Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx, vx ◈ (vy ◈ (vz ◈ (vx ◈ vz)))⟩

/-- Lemma 1 of Section 6 in `magmaLanguage`. -/
def taoLem1Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨(vx ◈ ((vy ◈ vz) ◈ vx)) ◈ (vw ◈ (vz ◈ vw)), vx ◈ ((vy ◈ vz) ◈ vx)⟩

/-- Lemma 2 of Section 6 in `magmaLanguage`. -/
def taoLem2Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨(vx ◈ ((vy ◈ ((vz ◈ vw) ◈ vy)) ◈ vx)) ◈ (vv ◈ ((vu ◈ (vw ◈ vu)) ◈ vv)),
   vx ◈ ((vy ◈ ((vz ◈ vw) ◈ vy)) ◈ vx)⟩

/-- Lemma 3 of Section 6 in `magmaLanguage`. -/
def taoLem3Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨(vx ◈ (vy ◈ vx)) ◈ (vz ◈ ((vw ◈ ((vv ◈ vy) ◈ vw)) ◈ vz)), vx ◈ (vy ◈ vx)⟩

/-- Lemma 4 of Section 6 in `magmaLanguage`. -/
def taoLem4Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨(vx ◈ (vy ◈ vx)) ◈ ((vz ◈ (vy ◈ vz)) ◈ (vw ◈ ((vv ◈ vy) ◈ vw))), vx ◈ (vy ◈ vx)⟩

/-- Lemma 5 of Section 6 in `magmaLanguage`. -/
def taoLem5Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨(vx ◈ ((vy ◈ ((vz ◈ vy) ◈ vy)) ◈ vx)) ◈ (vw ◈ ((vy ◈ ((vz ◈ vy) ◈ vy)) ◈ vw)),
   vx ◈ ((vy ◈ ((vz ◈ vy) ◈ vy)) ◈ vx)⟩

/-- Lemma 6 of Section 6 in `magmaLanguage`. -/
def taoLem6Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz) ◈
      ((vw ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vw)) ◈ (vz ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz))),
   (vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz⟩

/-- Lemma 7 (departure lemma) of Section 6 in `magmaLanguage`. -/
def taoLem7Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz) ◈ (vw ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vw)),
   (vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz⟩

/-- Lemma 8 of Section 6 in `magmaLanguage`. -/
def taoLem8Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz) ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vw),
   (vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz⟩

/-- Lemma 9 (arrival lemma) of Section 6 in `magmaLanguage`. -/
def taoLem9Term : UnitEq magmaLanguage (Fin 6) :=
  ⟨vx ◈ ((vy ◈ ((vz ◈ vy) ◈ vy)) ◈ vx), vx⟩

/-- **Formal 20-step Krympa three-segment proof of Tao's Challenge (`650 ==> 448`)**
(Section 1, `main.tex:115-116, 181-183`; Section 6, `main.tex:829-1044`):
- Segment 1 (7 Vampire steps, departure = Lemma 7): `taoLem1Term`..`taoLem7Term` (1 step each,
  with Lemma 2 via parallel superposition);
- Segment 2 (9 Twee steps, arrival = Lemma 9): `taoLem8Term` (6 steps) + `taoLem9Term` (3 steps);
- Segment 3 (4 Twee steps, conjecture = Equation 448): `eq448Term` (4 steps). -/
def taoChallenge_threeSegmentProof : ThreeSegmentProof magmaLanguage (Fin 6) where
  departure := taoLem7Term
  arrival := taoLem9Term
  conjecture := eq448Term
  seg1 := ⟨[(taoLem1Term, 1), (taoLem2Term, 1), (taoLem3Term, 1), (taoLem4Term, 1),
    (taoLem5Term, 1), (taoLem6Term, 1), (taoLem7Term, 1)]⟩
  seg2 := ⟨[(taoLem8Term, 6), (taoLem9Term, 3)]⟩
  seg3 := ⟨[(eq448Term, 4)]⟩

theorem taoChallenge_threeSegmentProof_length :
    taoChallenge_threeSegmentProof.seg1.length = 7 ∧
      taoChallenge_threeSegmentProof.seg2.length = 9 ∧
      taoChallenge_threeSegmentProof.seg3.length = 4 ∧
      taoChallenge_threeSegmentProof.concat.length = 20 := by
  simp only [ThreeSegmentProof.concat_length, taoChallenge_threeSegmentProof, MixedProof.length_mk,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  decide

private theorem tao_seg1_valid :
    taoChallenge_threeSegmentProof.seg1.Valid {eq650Term} := by
  rw [taoChallenge_threeSegmentProof, MixedProof.valid_mk_cons, MixedProof.valid_mk_cons,
    MixedProof.valid_mk_cons, MixedProof.valid_mk_cons, MixedProof.valid_mk_cons,
    MixedProof.valid_mk_cons, MixedProof.valid_mk_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, MixedProof.valid_mk_nil _⟩
  · -- Step 1: Lemma 1 (1 Vampire step: 650 into 650)
    let c : MCtx := ctxR vx (ctxR vy (ctxL TermContext.hole vy))
    let μ₁ := mkSub vz vx vy vx vy vz
    let μ₂ := mkSub (vx ◈ ((vy ◈ vz) ◈ vx)) vw vz vx vy vz
    refine mkVampireSup (Set.mem_singleton eq650Term) (Set.mem_singleton eq650Term)
      true true c (vz ◈ vx) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq650Term, c, ctxR_fill, ctxL_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [eq650Term, μ₁, μ₂, mkSub]
    · simp [eq650Term, taoLem1Term, c, ctxR_relabel_fill, ctxL_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq650Term, taoLem1Term, μ₂, mkSub]
  · -- Step 2: Lemma 2 (1 Vampire parallel superposition step: Lemma 1 into Lemma 1)
    let rL : MPCtx := pOp
      (pOp (ParallelContext.ofTerm vx) (pOp ParallelContext.hole (ParallelContext.ofTerm vx)))
      (pOp (ParallelContext.ofTerm vw)
        (pOp (ParallelContext.ofTerm vz) (ParallelContext.ofTerm vw)))
    let rR : MPCtx :=
      pOp (ParallelContext.ofTerm vx) (pOp ParallelContext.hole (ParallelContext.ofTerm vx))
    let μ₁ := mkSub vy vz vw vu vy vz
    let μ₂ := mkSub vx (vy ◈ ((vz ◈ vw) ◈ vy)) (vu ◈ (vw ◈ vu)) vv vy vz
    refine mkVampireParSup (Or.inr (Set.mem_singleton _)) (Or.inr (Set.mem_singleton _))
      false rL rR (vy ◈ vz) μ₁ μ₂ ?_ ?_ ?_ ?_ ?_
    · simp only [taoLem1Term, rL, pOp_fillAll, ParallelContext.fillAll_ofTerm,
        ParallelContext.fillAll_hole]
    · simp only [taoLem1Term, rR, pOp_fillAll, ParallelContext.fillAll_ofTerm,
        ParallelContext.fillAll_hole]
    · simp [taoLem1Term, μ₁, μ₂, mkSub]
    · simp [taoLem1Term, taoLem2Term, rL, pOp_relabel_fillAll, μ₁, μ₂, mkSub]
    · simp [taoLem1Term, taoLem2Term, rR, pOp_relabel_fillAll, μ₁, μ₂, mkSub]
  · -- Step 3: Lemma 3 (1 Vampire step: Lemma 1 into 650)
    let c : MCtx := ctxR vx (ctxR vy (ctxL TermContext.hole vy))
    let μ₁ := mkSub vw vv vy vx vy vz
    let μ₂ := mkSub (vx ◈ (vy ◈ vx)) vz (vw ◈ ((vv ◈ vy) ◈ vw)) vx vy vz
    refine mkVampireSup (Or.inl (Or.inr (Set.mem_singleton _)))
      (Or.inl (Or.inl (Set.mem_singleton _)))
      false true c (vz ◈ vx) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq650Term, c, ctxR_fill, ctxL_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [taoLem1Term, μ₁, μ₂, mkSub]
    · simp [taoLem1Term, taoLem3Term, c, ctxR_relabel_fill, ctxL_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq650Term, taoLem3Term, μ₂, mkSub]
  · -- Step 4: Lemma 4 (1 Vampire step: Lemma 1 into Lemma 3)
    let c : MCtx := ctxR (vx ◈ (vy ◈ vx)) (ctxR vz TermContext.hole)
    let μ₁ := mkSub vw vv vy vz vy vz
    let μ₂ := mkSub vx vy (vz ◈ (vy ◈ vz)) vw vv vz
    refine mkVampireSup (Or.inl (Or.inl (Or.inr (Set.mem_singleton _))))
      (Or.inr (Set.mem_singleton _))
      false false c ((vw ◈ ((vv ◈ vy) ◈ vw)) ◈ vz) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [taoLem3Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_false]
    · simp [taoLem1Term, μ₁, μ₂, mkSub]
    · simp [taoLem1Term, taoLem4Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [taoLem3Term, taoLem4Term, μ₂, mkSub]
  · -- Step 5: Lemma 5 (1 Vampire step: Lemma 2 into Lemma 4)
    let c : MCtx := ctxR (vx ◈ (vy ◈ vx)) TermContext.hole
    let μ₁ := mkSub vw vy vz vy vx ((vz ◈ vy) ◈ vy)
    let μ₂ := mkSub vx (vy ◈ ((vz ◈ vy) ◈ vy)) vw vx ((vz ◈ vy) ◈ vy) vz
    refine mkVampireSup (Or.inl (Or.inl (Or.inr (Set.mem_singleton _))))
      (Or.inr (Set.mem_singleton _))
      false false c ((vz ◈ (vy ◈ vz)) ◈ (vw ◈ ((vv ◈ vy) ◈ vw))) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [taoLem4Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_false]
    · simp [taoLem2Term, μ₁, μ₂, mkSub]
    · simp [taoLem2Term, taoLem5Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [taoLem4Term, taoLem5Term, μ₂, mkSub]
  · -- Step 6: Lemma 6 (1 Vampire step: Lemma 5 into 650)
    let c : MCtx := ctxR vx (ctxR vy TermContext.hole)
    let μ₁ := mkSub vz vx vy vw vy vz
    let μ₂ := mkSub ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz) (vw ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vw)) vz
      vx vy vz
    refine mkVampireSup (Or.inr (Set.mem_singleton _))
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_singleton _))))))
      false true c ((vz ◈ vx) ◈ vy) μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [eq650Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_true]
    · simp [taoLem5Term, μ₁, μ₂, mkSub]
    · simp [taoLem5Term, taoLem6Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [eq650Term, taoLem6Term, μ₂, mkSub]
  · -- Step 7: Lemma 7 (1 Vampire step: Lemma 5 into Lemma 6)
    let c : MCtx := ctxR ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz) TermContext.hole
    let μ₁ := mkSub vw vx vy vz vy vz
    let μ₂ := mkSub vx vy vz vw vy vz
    refine mkVampireSup (Or.inl (Or.inr (Set.mem_singleton _)))
      (Or.inr (Set.mem_singleton _))
      false false c
      ((vw ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vw)) ◈ (vz ◈ ((vx ◈ ((vy ◈ vx) ◈ vx)) ◈ vz)))
      μ₁ μ₂ ?_ ?_ ?_ ?_
    · simp only [taoLem6Term, c, ctxR_fill, TermContext.fill_hole, Bool.cond_false]
    · simp [taoLem5Term, μ₁, μ₂, mkSub]
    · simp [taoLem5Term, taoLem7Term, c, ctxR_relabel_fill, μ₁, μ₂, mkSub]
    · simp [taoLem6Term, taoLem7Term, μ₂, mkSub]

private theorem tao_seg2_valid :
    taoChallenge_threeSegmentProof.seg2.Valid
      ({eq650Term} ∪ taoChallenge_threeSegmentProof.seg1.lemmas) := by
  let Ax2 := {eq650Term} ∪ taoChallenge_threeSegmentProof.seg1.lemmas
  have h650 : eq650Term ∈ Ax2 := Or.inl (Set.mem_singleton _)
  have hL7 : taoLem7Term ∈ Ax2 :=
    Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr ⟨1, by simp [taoChallenge_threeSegmentProof]⟩)
  change (MixedProof.mk [(taoLem8Term, 6), (taoLem9Term, 3)]).Valid Ax2
  rw [MixedProof.valid_mk_cons, MixedProof.valid_mk_cons]
  refine ⟨?_, ?_, MixedProof.valid_mk_nil _⟩
  · -- Lemma 8 (6-step Twee equality chain from 650 and Lemma 7)
    let T : MTerm := vx ◈ ((vy ◈ vx) ◈ vx)
    let Tw : MTerm := T ◈ vw
    let TTw : MTerm := T ◈ Tw
    let wTw : MTerm := vw ◈ Tw
    let U : MTerm := T ◈ (Tw ◈ wTw)
    let t0 : MTerm := (T ◈ vz) ◈ Tw
    let t1 : MTerm := (T ◈ vz) ◈ (Tw ◈ (TTw ◈ (wTw ◈ TTw)))
    let t2 : MTerm := (T ◈ vz) ◈ (Tw ◈ (TTw ◈ (wTw ◈ U)))
    let t3 : MTerm := (T ◈ vz) ◈ (Tw ◈ (TTw ◈ (wTw ◈ (U ◈ ((Tw ◈ wTw) ◈ U)))))
    let t4 : MTerm := (T ◈ vz) ◈ (Tw ◈ (TTw ◈ wTw))
    let t5 : MTerm := (T ◈ vz) ◈ (Tw ◈ TTw)
    let t6 : MTerm := T ◈ vz
    have s1 : EqRewriteStep Ax2 t0 t1 :=
      mkRwStep h650 false (ctxR (T ◈ vz) TermContext.hole) (mkSub Tw TTw vw vx vy vz)
        (by simp [eq650Term, t0, ctxR_fill, mkSub])
        (by simp [eq650Term, t1, TTw, wTw, ctxR_fill, mkSub])
    have s2 : EqRewriteStep Ax2 t1 t2 :=
      mkRwStep hL7 true
        (ctxR (T ◈ vz) (ctxR Tw (ctxR TTw (ctxR wTw (ctxR T TermContext.hole)))))
        (mkSub vx vy vw vw vy vz)
        (by simp [taoLem7Term, t1, T, Tw, TTw, ctxR_fill, mkSub])
        (by simp [taoLem7Term, t2, T, Tw, wTw, U, ctxR_fill, mkSub])
    have s3 : EqRewriteStep Ax2 t2 t3 :=
      mkRwStep hL7 true (ctxR (T ◈ vz) (ctxR Tw (ctxR TTw (ctxR wTw TermContext.hole))))
        (mkSub vx vy (Tw ◈ wTw) (Tw ◈ wTw) vy vz)
        (by simp [taoLem7Term, t2, T, U, ctxR_fill, mkSub])
        (by simp [taoLem7Term, t3, T, U, ctxR_fill, mkSub])
    have s4 : EqRewriteStep Ax2 t3 t4 :=
      mkRwStep h650 true (ctxR (T ◈ vz) (ctxR Tw (ctxR TTw TermContext.hole)))
        (mkSub wTw U Tw vx vy vz)
        (by simp [eq650Term, t3, ctxR_fill, mkSub])
        (by simp [eq650Term, t4, ctxR_fill, mkSub])
    have s5 : EqRewriteStep Ax2 t4 t5 :=
      mkRwStep hL7 false (ctxR (T ◈ vz) (ctxR Tw TermContext.hole))
        (mkSub vx vy Tw vw vy vz)
        (by simp [taoLem7Term, t4, T, Tw, TTw, wTw, ctxR_fill, mkSub])
        (by simp [taoLem7Term, t5, T, Tw, TTw, ctxR_fill, mkSub])
    have s6 : EqRewriteStep Ax2 t5 t6 :=
      mkRwStep hL7 false TermContext.hole (mkSub vx vy vz Tw vy vz)
        (by simp [taoLem7Term, t5, T, Tw, TTw, mkSub])
        (by simp [taoLem7Term, t6, T, mkSub])
    exact LemmaProofStep.twee
      (tweeChain_trans (tweeChain_single s1)
        (tweeChain_trans (tweeChain_single s2)
          (tweeChain_trans (tweeChain_single s3)
            (tweeChain_trans (tweeChain_single s4)
              (tweeChain_trans (tweeChain_single s5) (tweeChain_single s6))))))
  · -- Lemma 9 (3-step Twee equality chain from 650 and Lemma 8)
    let Ax2' := Ax2 ∪ {taoLem8Term}
    have h650' : eq650Term ∈ Ax2' := Or.inl h650
    have hL8 : taoLem8Term ∈ Ax2' := Or.inr (Set.mem_singleton _)
    let A : MTerm := (vy ◈ ((vz ◈ vy) ◈ vy)) ◈ vx
    let t0 : MTerm := vx ◈ A
    let t1 : MTerm := vx ◈ (A ◈ A)
    let t2 : MTerm := vx ◈ (A ◈ (A ◈ A))
    let t3 : MTerm := vx
    have s1 : EqRewriteStep Ax2' t0 t1 :=
      mkRwStep hL8 true (ctxR vx TermContext.hole) (mkSub vy vz vx vx vy vz)
        (by simp [taoLem8Term, t0, A, ctxR_fill, mkSub])
        (by simp [taoLem8Term, t1, A, ctxR_fill, mkSub])
    have s2 : EqRewriteStep Ax2' t1 t2 :=
      mkRwStep hL8 true (ctxR vx (ctxR A TermContext.hole)) (mkSub vy vz vx vx vy vz)
        (by simp [taoLem8Term, t1, A, ctxR_fill, mkSub])
        (by simp [taoLem8Term, t2, A, ctxR_fill, mkSub])
    have s3 : EqRewriteStep Ax2' t2 t3 :=
      mkRwStep h650' true TermContext.hole (mkSub vx A (vy ◈ ((vz ◈ vy) ◈ vy)) vx vy vz)
        (by simp [eq650Term, t2, A, mkSub])
        (by simp [eq650Term, t3, mkSub])
    exact LemmaProofStep.twee
      (tweeChain_trans (tweeChain_single s1)
        (tweeChain_trans (tweeChain_single s2) (tweeChain_single s3)))

private theorem tao_seg3_valid :
    taoChallenge_threeSegmentProof.seg3.Valid
      ({eq650Term} ∪ taoChallenge_threeSegmentProof.seg1.lemmas ∪
        taoChallenge_threeSegmentProof.seg2.lemmas) := by
  let Ax3 := {eq650Term} ∪ taoChallenge_threeSegmentProof.seg1.lemmas ∪
    taoChallenge_threeSegmentProof.seg2.lemmas
  have hL5 : taoLem5Term ∈ Ax3 :=
    Or.inl (Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr
      ⟨1, by simp [taoChallenge_threeSegmentProof]⟩))
  have hL9 : taoLem9Term ∈ Ax3 :=
    Or.inr ((MixedProof.mem_lemmas_iff _ _).mpr ⟨3, by simp [taoChallenge_threeSegmentProof]⟩)
  change (MixedProof.mk [(eq448Term, 4)]).Valid Ax3
  rw [MixedProof.valid_mk_cons]
  refine ⟨?_, MixedProof.valid_mk_nil _⟩
  let T : MTerm := vx ◈ ((vy ◈ vx) ◈ vx)
  let B : MTerm := vy ◈ (vz ◈ (vx ◈ vz))
  let t0 : MTerm := vx
  let t1 : MTerm := vx ◈ (T ◈ vx)
  let t2 : MTerm := (vx ◈ (T ◈ vx)) ◈ (B ◈ (T ◈ B))
  let t3 : MTerm := vx ◈ (B ◈ (T ◈ B))
  let t4 : MTerm := vx ◈ B
  have s1 : EqRewriteStep Ax3 t0 t1 :=
    mkRwStep hL9 true TermContext.hole (mkSub vx vx vy vx vy vz)
      (by simp [taoLem9Term, t0, mkSub]) (by simp [taoLem9Term, t1, T, mkSub])
  have s2 : EqRewriteStep Ax3 t1 t2 :=
    mkRwStep hL5 true TermContext.hole (mkSub vx vx vy B vy vz)
      (by simp [taoLem5Term, t1, T, mkSub]) (by simp [taoLem5Term, t2, T, mkSub])
  have s3 : EqRewriteStep Ax3 t2 t3 :=
    mkRwStep hL9 false (ctxL TermContext.hole (B ◈ (T ◈ B))) (mkSub vx vx vy vx vy vz)
      (by simp [taoLem9Term, t2, T, ctxL_fill, mkSub])
      (by simp [taoLem9Term, t3, ctxL_fill, mkSub])
  have s4 : EqRewriteStep Ax3 t3 t4 :=
    mkRwStep hL9 false (ctxR vx TermContext.hole) (mkSub B vx vy vx vy vz)
      (by simp [taoLem9Term, t3, T, ctxR_fill, mkSub])
      (by simp [taoLem9Term, t4, ctxR_fill, mkSub])
  exact LemmaProofStep.twee
    (tweeChain_trans (tweeChain_single s1)
      (tweeChain_trans (tweeChain_single s2)
        (tweeChain_trans (tweeChain_single s3) (tweeChain_single s4))))

/-- Validity of Krympa's 20-step three-segment proof of Tao's Challenge (`650 ==> 448`). -/
theorem taoChallenge_threeSegmentProof_valid :
    taoChallenge_threeSegmentProof.Valid {eq650Term} := by
  rw [ThreeSegmentProof.valid_iff]
  exact ⟨tao_seg1_valid,
    (MixedProof.mem_lemmas_iff _ _).mpr ⟨1, by simp [taoChallenge_threeSegmentProof]⟩,
    tao_seg2_valid,
    (MixedProof.mem_lemmas_iff _ _).mpr ⟨3, by simp [taoChallenge_threeSegmentProof]⟩,
    tao_seg3_valid,
    (MixedProof.mem_lemmas_iff _ _).mpr ⟨4, by simp [taoChallenge_threeSegmentProof]⟩⟩

/-! ### Semantic Bridges from Formal `magmaLanguage` Certificates to `[Mul G]` -/

private theorem realizeSet_singleton_magma {G : Type*} [Mul G] {eq : MEq}
    (h : ∀ v : Fin 6 → G,
      @Term.realize magmaLanguage G (magmaStructure G) _ v eq.lhs =
        @Term.realize magmaLanguage G (magmaStructure G) _ v eq.rhs) :
    @UnitEq.RealizeSet magmaLanguage (Fin 6) G (magmaStructure G) {eq} := by
  let _ : magmaLanguage.Structure G := magmaStructure G
  rw [UnitEq.realizeSet_iff]
  rintro e rfl
  rw [UnitEq.realize_iff]
  exact h

/-- Semantic soundness bridge: Krympa's 20-step `ThreeSegmentProof` certificate in
`magmaLanguage` directly yields `Equation448 G` in any nonempty magma satisfying
`Equation650 G`. -/
theorem taoChallenge_certificate_implies_equation448 (G : Type*) [Mul G] [Nonempty G]
    (h650 : Equation650 G) : Equation448 G := by
  let _ : magmaLanguage.Structure G := magmaStructure G
  have hAx := realizeSet_singleton_magma (G := G) (eq := eq650Term) (fun v ↦ by
    simp only [eq650Term, realize_mOp, Term.realize_var]
    exact (equation650_iff G).mp h650 (v 0) (v 1) (v 2))
  have h448 := ThreeSegmentProof.concat_sound (M := G) hAx taoChallenge_threeSegmentProof_valid
  rw [equation448_iff]
  intro x y z
  have hv := (UnitEq.realize_iff eq448Term).mp h448 ![x, y, z, x, x, x]
  simp only [eq448Term, realize_mOp, Term.realize_var] at hv
  exact hv

/-- Semantic soundness bridge: Krympa's 10-step `MixedProof` certificate in `magmaLanguage`
directly yields `Equation3897 G` in any nonempty magma satisfying `Equation947 G`. -/
theorem eq947_certificate_implies_equation3897 (G : Type*) [Mul G] [Nonempty G]
    (h947 : Equation947 G) : Equation3897 G := by
  let _ : magmaLanguage.Structure G := magmaStructure G
  have hAx := realizeSet_singleton_magma (G := G) (eq := eq947Term) (fun v ↦ by
    simp only [eq947Term, realize_mOp, Term.realize_var]
    exact (equation947_iff G).mp h947 (v 0) (v 1) (v 2))
  have hmem : eq3897Term ∈ eq947_mixedProof.lemmas :=
    (MixedProof.mem_lemmas_iff _ _).mpr ⟨7, by simp [eq947_mixedProof]⟩
  have h3897 := MixedProof.sound (M := G) hAx eq947_mixedProof_valid hmem
  rw [equation3897_iff]
  intro x y z
  have hv := (UnitEq.realize_iff eq3897Term).mp h3897 ![x, y, z, x, x, x]
  simp only [eq3897Term, realize_mOp, Term.realize_var] at hv
  exact hv

/-- Semantic soundness bridge: Krympa's 5-step `ThreeSegmentProof` certificate in
`magmaLanguage` directly yields `Example8Conjecture G` in any nonempty magma satisfying
`Example8Axiom G`. -/
theorem example8_certificate_implies_conjecture (G : Type*) [Mul G] [Nonempty G]
    (hAx8 : Example8Axiom G) : Example8Conjecture G := by
  let _ : magmaLanguage.Structure G := magmaStructure G
  have hAx := realizeSet_singleton_magma (G := G) (eq := ex8AxTerm) (fun v ↦ by
    simp only [ex8AxTerm, realize_mOp, Term.realize_var]
    exact (example8Axiom_iff G).mp hAx8 (v 0) (v 1) (v 2))
  have hC := ThreeSegmentProof.concat_sound (M := G) hAx example8_threeSegmentProof_valid
  rw [example8Conjecture_iff]
  intro x y z
  have hv := (UnitEq.realize_iff ex8ConjTerm).mp hC ![x, y, z, x, x, x]
  simp only [ex8ConjTerm, realize_mOp, Term.realize_var] at hv
  exact hv

end

end Papers.arxiv_2605_21200
