module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bluebirds and mockingbirds
   cannot produce a fixed-point combinator", arXiv:2609.21765, https://arxiv.org/abs/2609.21765.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21765.TraceAlgebra

import Mathlib.Tactic.Cases

/-!
# Non-Existence of Fixed-Point Combinators in BMI and BM Combinatory Logic

Formalizes Section 3 of Takuma Imamura, *Bluebirds and mockingbirds cannot produce a fixed-point
combinator* (`arXiv:2609.21765`):

- Lemma `lem:rightmost`: for normal $x$-free $P$, every $\to_{\mathrm{li}}$-reduct $u$ of $Px$
  has rightmost leaf $x$, and every redex occurrence in $u$ contains that rightmost leaf.
- Lemma `lem:increase`: between two consecutive $M$-contractions $MA$ and $MA'$ in the
  $\to_{\mathrm{li}}$-sequence of $Px$, $|A'|_x \geq |A|_x + 1$.
- Corollary `cor:increasing`: the second coordinates $(q_i)_{i \in \mathbb{N}}$ of $\tau_x(Px)$
  are strictly increasing.
- Lemma `lem:separation`: if $(q_i)$ is strictly increasing and $r \geq 1$, then
  $\alpha \not\sim_{\mathrm{tail}} S_r \alpha$.
- Theorem `thm:main`: for every $x$-free $Y \in \mathcal{T}_{BMI}$ and $r \geq 1$,
  $Yx \neq_w x^r(Yx)$; in particular, there is no fixed-point combinator in $BMI$.
- Corollary `cor:BM`: there is no fixed-point combinator in $BM$.

## Main declarations

- `CombTerm.subtermAt`, `ContainsRightmost`, `LeftBranchesNormal`,
  `leftBranchesNormal_iff_redex_containsRightmost`: redex position characterizations.
- `rightmost_invariant_of_reflTransGen_leftmostInnermost`, `rightmost_of_liSeq`:
  Lemma `lem:rightmost`.
- `bmi_consecutive_m_dupVarCount_lt`, `bmi_px_trace_second_strictMono`:
  Lemma `lem:increase` and Corollary `cor:increasing`.
- `not_tailEquiv_shiftSeq`: Lemma `lem:separation`.
- `bmi_traceInv_ne_iterApp_var`, `bmi_not_weakEq_iterApp_var`,
  `bmi_no_fixedPointCombinator`: Theorem `thm:main`.
- `bm_not_weakEq_iterApp_var`, `bm_no_fixedPointCombinator`: Corollary `cor:BM`.

## Source correspondence

- `main.tex` (Section 3, lines 572--860):
  `rightmost_invariant_of_reflTransGen_leftmostInnermost`, `bmi_consecutive_m_dupVarCount_lt`,
  `bmi_px_trace_second_strictMono`, `not_tailEquiv_shiftSeq`, `bmi_not_weakEq_iterApp_var`,
  `bmi_no_fixedPointCombinator`, `bm_not_weakEq_iterApp_var`, `bm_no_fixedPointCombinator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe u v

section RightmostAndSpine

/-- Subterm of `t` at binary tree path `p : List Bool` (`false` = left, `true` = right). -/
def CombTerm.subtermAt {C : Type u} {V : Type v} :
    CombTerm C V → List Bool → Option (CombTerm C V)
  | t, [] => some t
  | .app l _, false :: p => l.subtermAt p
  | .app _ r, true :: p => r.subtermAt p
  | .const _, _ :: _ => none
  | .var _, _ :: _ => none

/-- Definitional expansion of `CombTerm.subtermAt`. -/
lemma CombTerm.subtermAt_def {C : Type u} {V : Type v} (t : CombTerm C V) (p : List Bool) :
    t.subtermAt p = match t, p with
      | t, [] => some t
      | .app l _, false :: p => l.subtermAt p
      | .app _ r, true :: p => r.subtermAt p
      | .const _, _ :: _ => none
      | .var _, _ :: _ => none := by
  cases t <;> cases p with
  | nil => rfl
  | cons b p' => cases b <;> rfl

@[simp]
lemma CombTerm.subtermAt_nil {C : Type u} {V : Type v} (t : CombTerm C V) :
    t.subtermAt [] = some t := by
  rw [CombTerm.subtermAt_def]

@[simp]
lemma CombTerm.subtermAt_app_left {C : Type u} {V : Type v} (l r : CombTerm C V) (p : List Bool) :
    (CombTerm.app l r).subtermAt (false :: p) = l.subtermAt p := by
  rw [CombTerm.subtermAt_def]

@[simp]
lemma CombTerm.subtermAt_app_right {C : Type u} {V : Type v} (l r : CombTerm C V) (p : List Bool) :
    (CombTerm.app l r).subtermAt (true :: p) = r.subtermAt p := by
  rw [CombTerm.subtermAt_def]

/-- A subterm path `p` lies on the spine from the root to the rightmost leaf (hence contains
the rightmost leaf) iff every step in `p` takes the right child (`b = true`). -/
def ContainsRightmost (p : List Bool) : Prop :=
  ∀ b ∈ p, b = true

/-- Definitional expansion of `ContainsRightmost`. -/
lemma containsRightmost_def (p : List Bool) :
    ContainsRightmost p = ∀ b ∈ p, b = true := (rfl)

@[simp, grind =]
lemma containsRightmost_nil : ContainsRightmost [] ↔ True := by
  simp [containsRightmost_def]

@[simp, grind =]
lemma containsRightmost_cons (b : Bool) (p : List Bool) :
    ContainsRightmost (b :: p) ↔ b = true ∧ ContainsRightmost p := by
  simp [containsRightmost_def]

/-- Structural invariant asserting that every left child along the right-application spine is
weakly normal in basis `ℬ`. Equivalently, every redex occurrence contains the rightmost leaf. -/
def LeftBranchesNormal (ℬ : Set CombConst) {V : Type v} : CombTerm ↥ℬ V → Prop
  | .const _ => True
  | .var _ => True
  | .app l r => Relation.IsNormalForm (WeakRed ℬ) l ∧ LeftBranchesNormal ℬ r

/-- Definitional expansion of `LeftBranchesNormal`. -/
lemma leftBranchesNormal_def (ℬ : Set CombConst) {V : Type v} (t : CombTerm ↥ℬ V) :
    LeftBranchesNormal ℬ t = match t with
      | .const _ => True
      | .var _ => True
      | .app l r => Relation.IsNormalForm (WeakRed ℬ) l ∧ LeftBranchesNormal ℬ r := by
  cases t <;> rfl

@[simp]
lemma leftBranchesNormal_const (ℬ : Set CombConst) {V : Type v} (c : ↥ℬ) :
    LeftBranchesNormal ℬ (CombTerm.const c : CombTerm ↥ℬ V) := by
  rw [leftBranchesNormal_def]; trivial

@[simp]
lemma leftBranchesNormal_var (ℬ : Set CombConst) {V : Type v} (x : V) :
    LeftBranchesNormal ℬ (CombTerm.var x : CombTerm ↥ℬ V) := by
  rw [leftBranchesNormal_def]; trivial

@[simp]
lemma leftBranchesNormal_app_iff (ℬ : Set CombConst) {V : Type v} (l r : CombTerm ↥ℬ V) :
    LeftBranchesNormal ℬ (.app l r) ↔
      Relation.IsNormalForm (WeakRed ℬ) l ∧ LeftBranchesNormal ℬ r := by
  rw [leftBranchesNormal_def]

/-- Every weakly normal term satisfies `LeftBranchesNormal`. -/
lemma leftBranchesNormal_of_isNormalForm {ℬ : Set CombConst} {V : Type v} {t : CombTerm ↥ℬ V}
    (ht : Relation.IsNormalForm (WeakRed ℬ) t) : LeftBranchesNormal ℬ t := by
  induction t with
  | const c => exact leftBranchesNormal_const ℬ c
  | var x => exact leftBranchesNormal_var ℬ x
  | app l r _ ihr =>
    exact (leftBranchesNormal_app_iff ℬ l r).mpr
      ⟨isNormalForm_weakRed_app_left ht, ihr (isNormalForm_weakRed_app_right ht)⟩

private lemma not_isHeadRedex_subterm_of_isNormalForm {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (ht : Relation.IsNormalForm (WeakRed ℬ) t) :
    ∀ p r, t.subtermAt p = some r → isHeadRedex (r.mapConst Subtype.val) = false := by
  rw [← isSyntaxNormal_eq_true_iff] at ht
  induction t with
  | const c =>
    intro p r hp
    cases p with
    | nil =>
      simp only [CombTerm.subtermAt_nil, Option.some.injEq] at hp
      subst hp
      simp [isHeadRedex_def]
    | cons _ _ => simp [CombTerm.subtermAt_def] at hp
  | var x =>
    intro p r hp
    cases p with
    | nil =>
      simp only [CombTerm.subtermAt_nil, Option.some.injEq] at hp
      subst hp
      simp [isHeadRedex_def]
    | cons _ _ => simp [CombTerm.subtermAt_def] at hp
  | app a b iha ihb =>
    simp only [isSyntaxNormal_app_iff] at ht
    intro p r hp
    cases p with
    | nil =>
      simp only [CombTerm.subtermAt_nil, Option.some.injEq] at hp
      subst hp
      simpa only [CombTerm.mapConst_app] using ht.1
    | cons d p' =>
      cases d with
      | false => exact iha ht.2.1 p' r (by simpa using hp)
      | true => exact ihb ht.2.2 p' r (by simpa using hp)

private lemma isNormalForm_of_no_headRedex_subterm {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V}
    (h : ∀ p r, t.subtermAt p = some r → isHeadRedex (r.mapConst Subtype.val) = false) :
    Relation.IsNormalForm (WeakRed ℬ) t := by
  rw [← isSyntaxNormal_eq_true_iff]
  induction t with
  | const _ | var _ => simp
  | app a b iha ihb =>
    rw [isSyntaxNormal_app_iff]
    refine ⟨?_, iha fun p r hp ↦ h (false :: p) r (by simpa using hp),
      ihb fun p r hp ↦ h (true :: p) r (by simpa using hp)⟩
    have h0 := h [] (.app a b) (CombTerm.subtermAt_nil _)
    simpa only [CombTerm.mapConst_app] using h0

/-- Exact equivalence between `LeftBranchesNormal ℬ t` and "every redex occurrence in `t`
contains the rightmost leaf". -/
theorem leftBranchesNormal_iff_redex_containsRightmost {ℬ : Set CombConst} {V : Type v}
    (t : CombTerm ↥ℬ V) :
    LeftBranchesNormal ℬ t ↔
      ∀ p r, t.subtermAt p = some r → isHeadRedex (r.mapConst Subtype.val) = true →
        ContainsRightmost p := by
  induction t with
  | const _ | var _ =>
    constructor
    · intro _ p r hp hred
      cases p with
      | nil =>
        simp only [CombTerm.subtermAt_nil, Option.some.injEq] at hp
        subst hp
        simp [isHeadRedex_def] at hred
      | cons _ _ => simp [CombTerm.subtermAt_def] at hp
    · intro _; simp [leftBranchesNormal_def]
  | app l r _ ihr =>
    constructor
    · intro h p s hp hred
      rw [leftBranchesNormal_app_iff] at h
      cases p with
      | nil => simp
      | cons d p' =>
        cases d with
        | false =>
          have hno := not_isHeadRedex_subterm_of_isNormalForm h.1 p' s (by simpa using hp)
          rw [hno] at hred
          cases hred
        | true =>
          rw [containsRightmost_cons]
          exact ⟨rfl, (ihr.mp h.2) p' s (by simpa using hp) hred⟩
    · intro h
      rw [leftBranchesNormal_app_iff]
      refine ⟨isNormalForm_of_no_headRedex_subterm fun p s hp ↦ ?_, ihr.mpr fun p s hp hred ↦ ?_⟩
      · cases hhr : isHeadRedex (s.mapConst Subtype.val) with
        | false => rfl
        | true =>
          have hcr := h (false :: p) s (by simpa using hp) hhr
          simp only [containsRightmost_cons, Bool.false_eq_true] at hcr
          exact False.elim hcr.1
      · have hcr := h (true :: p) s (by simpa using hp) hred
        exact ((containsRightmost_cons true p).mp hcr).2

private lemma rightmost_and_leftBranchesNormal_step {V : Type v} {u u' : CombTerm ↥bmiBasis V}
    {x : V} (hr : u.RightmostIsVar x) (hlb : LeftBranchesNormal bmiBasis u)
    (hstep : LeftmostInnermost bmiBasis u u') :
    u'.RightmostIsVar x ∧ LeftBranchesNormal bmiBasis u' := by
  induction hstep with
  | @root a b w ha hb hc =>
    rw [CombTerm.rightmostIsVar_app_iff] at hr
    generalize hy : w.mapConst Subtype.val = y at hc
    cases a with
    | const c =>
      rcases c with ⟨c, hcB⟩
      cases c with
      | I =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
        cases hc with | i =>
        have hw : w = b := CombTerm.mapConst_injective Subtype.val_injective hy
        subst hw
        exact ⟨hr, leftBranchesNormal_of_isNormalForm hb⟩
      | M =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
        cases hc with | m =>
        simp only [← CombTerm.mapConst_app] at hy
        have hw : w = b.app b := CombTerm.mapConst_injective Subtype.val_injective hy
        subst hw
        exact ⟨by simpa using hr,
          (leftBranchesNormal_app_iff bmiBasis b b).mpr ⟨hb, leftBranchesNormal_of_isNormalForm hb⟩⟩
      | B | C | W => simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc; cases hc
    | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc; cases hc
    | app a₁ a₂ =>
      cases a₁ with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | W =>
          exfalso
          simp only [mem_bmiBasis_iff] at hcB
          rcases hcB with hcB | hcB | hcB <;> cases hcB
        | B | C | I | M =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc; cases hc
      | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc; cases hc
      | app a₁₁ a₁₂ =>
        cases a₁₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | B =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc
            cases hc with | b =>
            simp only [← CombTerm.mapConst_app] at hy
            have hw : w = a₁₂.app (a₂.app b) :=
              CombTerm.mapConst_injective Subtype.val_injective hy
            subst hw
            have ha₁ :
                Relation.IsNormalForm (WeakRed bmiBasis) ((CombTerm.const ⟨.B, hcB⟩).app a₁₂) :=
              isNormalForm_weakRed_app_left ha
            have hp : Relation.IsNormalForm (WeakRed bmiBasis) a₁₂ :=
              isNormalForm_weakRed_app_right ha₁
            have hq : Relation.IsNormalForm (WeakRed bmiBasis) a₂ :=
              isNormalForm_weakRed_app_right ha
            exact ⟨by simpa using hr,
              (leftBranchesNormal_app_iff bmiBasis a₁₂ (a₂.app b)).mpr
                ⟨hp, (leftBranchesNormal_app_iff bmiBasis a₂ b).mpr
                  ⟨hq, leftBranchesNormal_of_isNormalForm hb⟩⟩⟩
          | C =>
            exfalso
            simp only [mem_bmiBasis_iff] at hcB
            rcases hcB with hcB | hcB | hcB <;> cases hcB
          | I | M | W =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at hc; cases hc
        | var _ | app _ _ =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at hc; cases hc
  | appLeft hl _ =>
    rw [leftBranchesNormal_app_iff] at hlb
    exact False.elim (hl.not_isNormalForm hlb.1)
  | appRight ha _ ih =>
    rw [CombTerm.rightmostIsVar_app_iff] at hr ⊢
    rw [leftBranchesNormal_app_iff] at hlb ⊢
    rcases ih hr hlb.2 with ⟨hr', hlb'⟩
    exact ⟨hr', ⟨ha, hlb'⟩⟩

/-- Lemma `lem:rightmost` (`main.tex:591-632`): for a normal $x$-free term $P \in \mathcal{N}_{BMI}$
and any $u$ with $Px \to_{\mathrm{li}}^\ast u$, the rightmost leaf of $u$ is `x` and every redex
occurrence in `u` contains that rightmost leaf. -/
theorem rightmost_invariant_of_reflTransGen_leftmostInnermost {V : Type v} (x : V)
    {P u : CombTerm ↥bmiBasis V} (hP : Relation.IsNormalForm (WeakRed bmiBasis) P)
    (hred : Relation.ReflTransGen (LeftmostInnermost bmiBasis) (P.app (.var x)) u) :
    u.RightmostIsVar x ∧
      ∀ p r, u.subtermAt p = some r → isHeadRedex (r.mapConst Subtype.val) = true →
        ContainsRightmost p := by
  have hbase : (P.app (.var x)).RightmostIsVar x ∧ LeftBranchesNormal bmiBasis (P.app (.var x)) :=
    ⟨by simp, (leftBranchesNormal_app_iff bmiBasis P (.var x)).mpr
      ⟨hP, leftBranchesNormal_var bmiBasis x⟩⟩
  have hinv : u.RightmostIsVar x ∧ LeftBranchesNormal bmiBasis u := by
    induction hred with
    | refl => exact hbase
    | tail _ hstep ih =>
      exact rightmost_and_leftBranchesNormal_step ih.1 ih.2 hstep
  exact ⟨hinv.1, (leftBranchesNormal_iff_redex_containsRightmost u).mp hinv.2⟩

/-- Specialization of `lem:rightmost` to `liSeq (P.app (.var x)) m`. -/
lemma rightmost_of_liSeq {V : Type v} (x : V) {P : CombTerm ↥bmiBasis V}
    (hP : Relation.IsNormalForm (WeakRed bmiBasis) P) (m : ℕ) :
    (liSeq (P.app (.var x)) m).RightmostIsVar x ∧
      LeftBranchesNormal bmiBasis (liSeq (P.app (.var x)) m) := by
  have h := rightmost_invariant_of_reflTransGen_leftmostInnermost x hP
    (liSeq_reflTransGen (P.app (.var x)) m)
  exact ⟨h.1, (leftBranchesNormal_iff_redex_containsRightmost _).mpr h.2⟩

end RightmostAndSpine

section StrictlyIncreasingTrace

private lemma foldr_app_append_singleton {C : Type u} {V : Type v}
    (us : List (CombTerm C V)) (a : CombTerm C V) :
    List.foldr CombTerm.app (a.app a) us = List.foldr CombTerm.app a (us ++ [a]) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append, List.foldr_cons, ih]

private lemma foldr_app_varCount_ge {C : Type u} {V : Type v} (x : V)
    (us : List (CombTerm C V)) (hne : us ≠ []) (a : CombTerm C V) :
    a.varCount x + (us.getLast hne).varCount x ≤ (List.foldr CombTerm.app a us).varCount x := by
  induction us with
  | nil => exact False.elim (hne rfl)
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.foldr_cons, List.foldr_nil, List.getLast_singleton, CombTerm.varCount_app]
      omega
    | cons u₂ rest' =>
      have hne' : u₂ :: rest' ≠ [] := List.cons_ne_nil u₂ rest'
      have ih' := ih hne'
      have hlast : (u :: u₂ :: rest').getLast hne = (u₂ :: rest').getLast hne' :=
        List.getLast_cons hne'
      rw [hlast]
      simp only [List.foldr_cons, CombTerm.varCount_app] at ih' ⊢
      omega

private lemma isNormalForm_foldr_app_of_forall {ℬ : Set CombConst} {V : Type v}
    (us : List (CombTerm ↥ℬ V)) (a : CombTerm ↥ℬ V)
    (hnorm : Relation.IsNormalForm (WeakRed ℬ) (List.foldr CombTerm.app a us)) :
    Relation.IsNormalForm (WeakRed ℬ) a := by
  induction us with
  | nil => exact hnorm
  | cons u us ih =>
    simp only [List.foldr_cons] at hnorm
    exact ih (isNormalForm_weakRed_app_right hnorm)

private lemma spine_of_m_step {V : Type v} {u w : CombTerm ↥bmiBasis V} {x : V}
    (hr : u.RightmostIsVar x) (hlb : LeftBranchesNormal bmiBasis u)
    (hstep : liStep u = some w) (hrule : liStepRule u = some .M) :
    ∃ (A : CombTerm ↥bmiBasis V) (us : List (CombTerm ↥bmiBasis V)) (p : ℕ),
      Relation.IsNormalForm (WeakRed bmiBasis) A ∧
      A.RightmostIsVar x ∧
      (∀ t ∈ us, Relation.IsNormalForm (WeakRed bmiBasis) t) ∧
      us ≠ [] ∧
      (∃ hne : us ≠ [], (us.getLast hne).RightmostIsVar x) ∧
      liStepInfo x u = some (.M, p, A.varCount x) ∧
      w = List.foldr CombTerm.app A us := by
  induction u generalizing w with
  | const _ | var _ => simp at hstep
  | app l r _ ihr =>
    rw [leftBranchesNormal_app_iff] at hlb
    rw [CombTerm.rightmostIsVar_app_iff] at hr
    rw [liStep_app, liStep_eq_none_iff.mpr hlb.1] at hstep
    rw [liStepRule_app, (liStepRule_eq_none_iff l).mpr (liStep_eq_none_iff.mpr hlb.1)] at hrule
    cases hsr : liStep r with
    | some r' =>
      rw [hsr] at hstep
      dsimp only at hstep
      cases hstep
      have hrr : liStepRule r ≠ none := fun h ↦ by rw [liStepRule_eq_none_iff, hsr] at h; cases h
      cases hrr_eq : liStepRule r with
      | none => exact False.elim (hrr hrr_eq)
      | some c =>
        rw [hrr_eq] at hrule
        dsimp only at hrule
        cases hrule
        rcases ihr hr hlb.2 hsr hrr_eq with ⟨A, us, p, hA, hAr, hus, hne, ⟨_, hlast⟩, hinfo, hr'⟩
        have hinfo_lr := liStepInfo_app_of_isNormalForm x hlb.1 hinfo
        refine ⟨A, l :: us, l.varCount x + p, hA, hAr, ?_, List.cons_ne_nil l us,
          ⟨List.cons_ne_nil l us, ?_⟩, hinfo_lr, ?_⟩
        · intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact hlb.1
          · exact hus t ht
        · simpa [List.getLast_cons hne] using hlast
        · rw [hr']
          rfl
    | none =>
      rw [hsr] at hstep
      have hrr : liStepRule r = none := (liStepRule_eq_none_iff r).mpr hsr
      rw [hrr] at hrule
      dsimp only at hstep hrule
      have hnr : Relation.IsNormalForm (WeakRed bmiBasis) r := liStep_eq_none_iff.mp hsr
      rw [rootRule_def] at hrule
      rw [rootContract_def] at hstep
      cases l with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | M =>
          dsimp only at hstep
          cases hstep
          refine ⟨r, [r], 0, hnr, hr, ?_, List.cons_ne_nil r [],
            ⟨List.cons_ne_nil r [], by simpa using hr⟩, ?_, rfl⟩
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            exact hnr
          · rw [← CombTerm.bconst_def .M hcB]
            exact liStepInfo_m hcB x hnr
        | B | C | I | W => dsimp only at hrule; cases hrule
      | var _ => dsimp only at hrule; cases hrule
      | app l₁ l₂ =>
        cases l₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | W => dsimp only at hrule; cases hrule
          | B | C | I | M => dsimp only at hrule; cases hrule
        | var _ => dsimp only at hrule; cases hrule
        | app l₁₁ l₁₂ =>
          cases l₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | B | C | I | M | W => dsimp only at hrule; cases hrule
          | var _ | app _ _ => dsimp only at hrule; cases hrule

private lemma spine_step_of_ne_m {V : Type v} {x : V} {A : CombTerm ↥bmiBasis V}
    (hA : Relation.IsNormalForm (WeakRed bmiBasis) A)
    {us : List (CombTerm ↥bmiBasis V)} (hne : us ≠ [])
    (hus : ∀ t ∈ us, Relation.IsNormalForm (WeakRed bmiBasis) t)
    (hlast : (us.getLast hne).RightmostIsVar x)
    {w' : CombTerm ↥bmiBasis V}
    (hstep : liStep (List.foldr CombTerm.app A us) = some w')
    (hneM : liStepRule (List.foldr CombTerm.app A us) ≠ some .M) :
    ∃ us' : List (CombTerm ↥bmiBasis V),
      (∀ t ∈ us', Relation.IsNormalForm (WeakRed bmiBasis) t) ∧
      (∃ hne' : us' ≠ [], (us'.getLast hne').RightmostIsVar x) ∧
      w' = List.foldr CombTerm.app A us' := by
  induction us generalizing w' with
  | nil => exact False.elim (hne rfl)
  | cons u rest ih =>
    have hu : Relation.IsNormalForm (WeakRed bmiBasis) u := hus u (List.mem_cons_self)
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp only [List.foldr_cons, List.foldr_nil] at hstep hneM
      rw [liStep_app, liStep_eq_none_iff.mpr hu, liStep_eq_none_iff.mpr hA] at hstep
      rw [liStepRule_app, (liStepRule_eq_none_iff u).mpr (liStep_eq_none_iff.mpr hu),
        (liStepRule_eq_none_iff A).mpr (liStep_eq_none_iff.mpr hA)] at hneM
      dsimp only at hstep hneM
      rw [rootRule_def] at hneM
      rw [rootContract_def] at hstep
      cases u with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | I =>
          exfalso
          simp at hlast
        | M => dsimp only at hneM; exact False.elim (hneM rfl)
        | B | C | W => dsimp only at hstep; cases hstep
      | var _ => dsimp only at hstep; cases hstep
      | app u₁ u₂ =>
        cases u₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | W =>
            exfalso
            simp only [mem_bmiBasis_iff] at hcB
            rcases hcB with hcB | hcB | hcB <;> cases hcB
          | B | C | I | M => dsimp only at hstep; cases hstep
        | var _ => dsimp only at hstep; cases hstep
        | app u₁₁ u₁₂ =>
          cases u₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | B =>
              dsimp only at hstep
              cases hstep
              have ha₁ : Relation.IsNormalForm (WeakRed bmiBasis)
                  ((CombTerm.const ⟨.B, hcB⟩).app u₁₂) := isNormalForm_weakRed_app_left hu
              have ha : Relation.IsNormalForm (WeakRed bmiBasis) u₁₂ :=
                isNormalForm_weakRed_app_right ha₁
              have hb : Relation.IsNormalForm (WeakRed bmiBasis) u₂ :=
                isNormalForm_weakRed_app_right hu
              refine ⟨[u₁₂, u₂], ?_, ⟨List.cons_ne_nil u₁₂ [u₂], ?_⟩, rfl⟩
              · intro t ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl <;> assumption
              · simp only [List.getLast_cons (List.cons_ne_nil u₂ []), List.getLast_singleton]
                simpa using hlast
            | C =>
              exfalso
              simp only [mem_bmiBasis_iff] at hcB
              rcases hcB with hcB | hcB | hcB <;> cases hcB
            | I | M | W => dsimp only at hstep; cases hstep
          | var _ | app _ _ => dsimp only at hstep; cases hstep
    | cons u₂ rest' =>
      have hne_rest : u₂ :: rest' ≠ [] := List.cons_ne_nil u₂ rest'
      have hus_rest : ∀ t ∈ u₂ :: rest', Relation.IsNormalForm (WeakRed bmiBasis) t :=
        fun t ht ↦ hus t (List.mem_cons_of_mem u ht)
      have hlast_rest : ((u₂ :: rest').getLast hne_rest).RightmostIsVar x := by
        simpa [List.getLast_cons hne_rest] using hlast
      set tail := List.foldr CombTerm.app A (u₂ :: rest')
      have hcons_eq : List.foldr CombTerm.app A (u :: u₂ :: rest') = u.app tail := rfl
      rw [hcons_eq] at hstep hneM
      rw [liStep_app, liStep_eq_none_iff.mpr hu] at hstep
      rw [liStepRule_app, (liStepRule_eq_none_iff u).mpr (liStep_eq_none_iff.mpr hu)] at hneM
      cases htail : liStep tail with
      | some tail' =>
        rw [htail] at hstep
        dsimp only at hstep
        cases hstep
        have hrt : liStepRule tail ≠ none := fun h ↦ by
          rw [liStepRule_eq_none_iff, htail] at h; cases h
        cases hrt_eq : liStepRule tail with
        | none => exact False.elim (hrt hrt_eq)
        | some c =>
          rw [hrt_eq] at hneM
          dsimp only at hneM
          rcases ih hne_rest hus_rest hlast_rest htail (by rw [hrt_eq]; exact hneM) with
            ⟨us', hus', ⟨hne', hlast'⟩, htail'⟩
          refine ⟨u :: us', ?_, ⟨List.cons_ne_nil u us', ?_⟩, ?_⟩
          · intro t ht
            rw [List.mem_cons] at ht
            rcases ht with rfl | ht
            · exact hu
            · exact hus' t ht
          · simpa [List.getLast_cons hne'] using hlast'
          · simp only [List.foldr_cons, htail']
      | none =>
        rw [htail] at hstep
        have hrt : liStepRule tail = none := (liStepRule_eq_none_iff tail).mpr htail
        rw [hrt] at hneM
        dsimp only at hstep hneM
        rw [rootRule_def] at hneM
        rw [rootContract_def] at hstep
        cases u with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | I =>
            dsimp only at hstep
            simp only [Option.some.injEq] at hstep
            exact ⟨u₂ :: rest', hus_rest, ⟨hne_rest, hlast_rest⟩, hstep.symm⟩
          | M => dsimp only at hneM; exact False.elim (hneM rfl)
          | B | C | W => dsimp only at hstep; cases hstep
        | var _ => dsimp only at hstep; cases hstep
        | app u₁₁ u₁₂ =>
          cases u₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | W =>
              exfalso
              simp only [mem_bmiBasis_iff] at hcB
              rcases hcB with hcB | hcB | hcB <;> cases hcB
            | B | C | I | M => dsimp only at hstep; cases hstep
          | var _ => dsimp only at hstep; cases hstep
          | app v₁ v₂ =>
            cases v₁ with
            | const c =>
              rcases c with ⟨c, hcB⟩
              cases c with
              | B =>
                dsimp only at hstep
                cases hstep
                have ha₁ : Relation.IsNormalForm (WeakRed bmiBasis)
                    ((CombTerm.const ⟨.B, hcB⟩).app v₂) := isNormalForm_weakRed_app_left hu
                have ha : Relation.IsNormalForm (WeakRed bmiBasis) v₂ :=
                  isNormalForm_weakRed_app_right ha₁
                have hb : Relation.IsNormalForm (WeakRed bmiBasis) u₁₂ :=
                  isNormalForm_weakRed_app_right hu
                refine ⟨v₂ :: u₁₂ :: u₂ :: rest', ?_,
                  ⟨List.cons_ne_nil v₂ (u₁₂ :: u₂ :: rest'), ?_⟩, rfl⟩
                · intro t ht
                  rw [List.mem_cons] at ht
                  rcases ht with rfl | ht
                  · exact ha
                  · rw [List.mem_cons] at ht
                    rcases ht with rfl | ht
                    · exact hb
                    · exact hus_rest t ht
                · simpa [List.getLast_cons (List.cons_ne_nil u₁₂ (u₂ :: rest')),
                    List.getLast_cons hne_rest] using hlast_rest
              | C =>
                exfalso
                simp only [mem_bmiBasis_iff] at hcB
                rcases hcB with hcB | hcB | hcB <;> cases hcB
              | I | M | W => dsimp only at hstep; cases hstep
            | var _ | app _ _ => dsimp only at hstep; cases hstep

private lemma spine_m_step_extract {V : Type v} {x : V} {A : CombTerm ↥bmiBasis V}
    (hA : Relation.IsNormalForm (WeakRed bmiBasis) A)
    {us : List (CombTerm ↥bmiBasis V)} (hne : us ≠ [])
    (hus : ∀ t ∈ us, Relation.IsNormalForm (WeakRed bmiBasis) t)
    (hlast : (us.getLast hne).RightmostIsVar x)
    (hrule : liStepRule (List.foldr CombTerm.app A us) = some .M) :
    ∃ (A' : CombTerm ↥bmiBasis V) (p : ℕ),
      liStepInfo x (List.foldr CombTerm.app A us) = some (.M, p, A'.varCount x) ∧
      A.varCount x + 1 ≤ A'.varCount x := by
  induction us with
  | nil => exact False.elim (hne rfl)
  | cons u rest ih =>
    have hu : Relation.IsNormalForm (WeakRed bmiBasis) u := hus u (List.mem_cons_self)
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp only [List.foldr_cons, List.foldr_nil] at hrule
      rw [liStepRule_app, (liStepRule_eq_none_iff u).mpr (liStep_eq_none_iff.mpr hu),
        (liStepRule_eq_none_iff A).mpr (liStep_eq_none_iff.mpr hA)] at hrule
      dsimp only at hrule
      rw [rootRule_def] at hrule
      cases u with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | M =>
          exfalso
          simp at hlast
        | B | C | I | W => dsimp only at hrule; cases hrule
      | var _ => dsimp only at hrule; cases hrule
      | app u₁ u₂ =>
        cases u₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | W => dsimp only at hrule; cases hrule
          | B | C | I | M => dsimp only at hrule; cases hrule
        | var _ => dsimp only at hrule; cases hrule
        | app u₁₁ u₁₂ =>
          cases u₁₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | B | C | I | M | W => dsimp only at hrule; cases hrule
          | var _ | app _ _ => dsimp only at hrule; cases hrule
    | cons u₂ rest' =>
      have hne_rest : u₂ :: rest' ≠ [] := List.cons_ne_nil u₂ rest'
      have hus_rest : ∀ t ∈ u₂ :: rest', Relation.IsNormalForm (WeakRed bmiBasis) t :=
        fun t ht ↦ hus t (List.mem_cons_of_mem u ht)
      have hlast_rest : ((u₂ :: rest').getLast hne_rest).RightmostIsVar x := by
        simpa [List.getLast_cons hne_rest] using hlast
      set tail := List.foldr CombTerm.app A (u₂ :: rest')
      have hcons_eq : List.foldr CombTerm.app A (u :: u₂ :: rest') = u.app tail := rfl
      rw [hcons_eq] at hrule ⊢
      rw [liStepRule_app, (liStepRule_eq_none_iff u).mpr (liStep_eq_none_iff.mpr hu)] at hrule
      cases htail : liStep tail with
      | some tail' =>
        have hrt : liStepRule tail ≠ none := fun h ↦ by
          rw [liStepRule_eq_none_iff, htail] at h; cases h
        cases hrt_eq : liStepRule tail with
        | none => exact False.elim (hrt hrt_eq)
        | some c =>
          rw [hrt_eq] at hrule
          dsimp only at hrule
          cases hrule
          rcases ih hne_rest hus_rest hlast_rest hrt_eq with ⟨A', p, hinfo_t, hle⟩
          refine ⟨A', u.varCount x + p, ?_, hle⟩
          exact liStepInfo_app_of_isNormalForm x hu hinfo_t
      | none =>
        have hntail : Relation.IsNormalForm (WeakRed bmiBasis) tail := liStep_eq_none_iff.mp htail
        have hrt : liStepRule tail = none := (liStepRule_eq_none_iff tail).mpr htail
        rw [hrt] at hrule
        dsimp only at hrule
        rw [rootRule_def] at hrule
        cases u with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | M =>
            refine ⟨tail, 0, ?_, ?_⟩
            · rw [← CombTerm.bconst_def .M hcB]
              exact liStepInfo_m hcB x hntail
            · have hpos := hlast_rest.varCount_pos
              have hge := foldr_app_varCount_ge x (u₂ :: rest') hne_rest A
              dsimp only [tail]
              omega
          | B | C | I | W => dsimp only at hrule; cases hrule
        | var _ => dsimp only at hrule; cases hrule
        | app u₁ u₂' =>
          cases u₁ with
          | const c =>
            rcases c with ⟨c, hcB⟩
            cases c with
            | W => dsimp only at hrule; cases hrule
            | B | C | I | M => dsimp only at hrule; cases hrule
          | var _ => dsimp only at hrule; cases hrule
          | app u₁₁ u₁₂ =>
            cases u₁₁ with
            | const c =>
              rcases c with ⟨c, hcB⟩
              cases c with
              | B | C | I | M | W => dsimp only at hrule; cases hrule
            | var _ | app _ _ => dsimp only at hrule; cases hrule

/-- Lemma `lem:increase` (`main.tex:637-716`): if $m_1 < m_2$ are two consecutive
$M$-contractions in the $\to_{\mathrm{li}}$-sequence of $Px$ (with $P \in \mathcal{N}_{BMI}$ and
no $M$-contraction strictly between $m_1$ and $m_2$), then the number of occurrences of `x`
in the duplicated argument strictly increases: $q_1 + 1 \leq q_2$. -/
theorem bmi_consecutive_m_dupVarCount_lt {V : Type v} (x : V) {P : CombTerm ↥bmiBasis V}
    (hP : Relation.IsNormalForm (WeakRed bmiBasis) P)
    {m₁ m₂ : ℕ} (hm : m₁ < m₂)
    (hm₁ : liStepRule (liSeq (P.app (.var x)) m₁) = some .M)
    (hm₂ : liStepRule (liSeq (P.app (.var x)) m₂) = some .M)
    (hbtw : ∀ m, m₁ < m → m < m₂ → liStepRule (liSeq (P.app (.var x)) m) ≠ some .M) :
    ∃ p₁ q₁ p₂ q₂,
      liStepInfo x (liSeq (P.app (.var x)) m₁) = some (.M, p₁, q₁) ∧
      liStepInfo x (liSeq (P.app (.var x)) m₂) = some (.M, p₂, q₂) ∧
      q₁ + 1 ≤ q₂ := by
  have hstep1 : liStep (liSeq (P.app (.var x)) m₁) = some (liSeq (P.app (.var x)) (m₁ + 1)) := by
    have hne : liStep (liSeq (P.app (.var x)) m₁) ≠ none := by
      intro h
      rw [← liStepRule_eq_none_iff, hm₁] at h
      cases h
    cases hs : liStep (liSeq (P.app (.var x)) m₁) with
    | none => exact False.elim (hne hs)
    | some w =>
      rw [liSeq_succ, hs]
  have hright1 := rightmost_of_liSeq x hP m₁
  rcases spine_of_m_step hright1.1 hright1.2 hstep1 hm₁ with
    ⟨A, us, _, hA, hAr, hus, hne, ⟨_, hlast⟩, hinfo1, hw1⟩
  have hspine : ∀ d, m₁ + 1 + d ≤ m₂ →
      ∃ us' : List (CombTerm ↥bmiBasis V),
        (∀ t ∈ us', Relation.IsNormalForm (WeakRed bmiBasis) t) ∧
        (∃ hne' : us' ≠ [], (us'.getLast hne').RightmostIsVar x) ∧
        liSeq (P.app (.var x)) (m₁ + 1 + d) = List.foldr CombTerm.app A us' := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨us, hus, ⟨hne, hlast⟩, ?_⟩
      simpa only [Nat.add_zero] using hw1
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨us', hus', ⟨hne', hlast'⟩, hseq⟩
      have hlt : m₁ + 1 + d < m₂ := by omega
      have hneM : liStepRule (liSeq (P.app (.var x)) (m₁ + 1 + d)) ≠ some .M :=
        hbtw (m₁ + 1 + d) (by omega) hlt
      have hnon : ∃ w, liStep (liSeq (P.app (.var x)) (m₁ + 1 + d)) = some w := by
        cases hs : liStep (liSeq (P.app (.var x)) (m₁ + 1 + d)) with
        | some w => exact ⟨w, rfl⟩
        | none =>
          exfalso
          have hstutter : ∀ k, liSeq (P.app (.var x)) (m₁ + 1 + d + k) =
              liSeq (P.app (.var x)) (m₁ + 1 + d) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => rw [← Nat.add_assoc, liSeq_succ, ihk, hs]
          obtain ⟨k, hk⟩ : ∃ k, m₂ = m₁ + 1 + d + k := ⟨m₂ - (m₁ + 1 + d), by omega⟩
          rw [hk, hstutter k, (liStepRule_eq_none_iff _).mpr hs] at hm₂
          cases hm₂
      rcases hnon with ⟨w', hw'⟩
      have hsucc : liSeq (P.app (.var x)) (m₁ + 1 + (d + 1)) = w' := by
        rw [← Nat.add_assoc, liSeq_succ, hw']
      rw [hseq] at hw' hneM
      rcases spine_step_of_ne_m hA hne' hus' hlast' hw' hneM with ⟨us'', hus'', hlast'', heq⟩
      refine ⟨us'', hus'', hlast'', hsucc.trans heq⟩
  obtain ⟨d, hd⟩ : ∃ d, m₁ + 1 + d = m₂ := ⟨m₂ - (m₁ + 1), by omega⟩
  rcases hspine d (by omega) with ⟨us2, hus2, ⟨hne2, hlast2⟩, hseq2⟩
  rw [hd] at hseq2
  rw [hseq2] at hm₂
  rcases spine_m_step_extract hA hne2 hus2 hlast2 hm₂ with ⟨A', p₂, hinfo2, hle⟩
  rw [← hseq2] at hinfo2
  refine ⟨_, A.varCount x, p₂, A'.varCount x, hinfo1, hinfo2, hle⟩

/-- Corollary `cor:increasing` (`main.tex:718-734`): if $Px$ ($P \in \mathcal{N}_{BMI}$) has an
infinite $\to_{\mathrm{li}}$-sequence, then the second coordinates of $\tau_x(Px)$ are strictly
increasing. -/
theorem bmi_px_trace_second_strictMono {V : Type v} (x : V) {P : CombTerm ↥bmiBasis V}
    (hP : Relation.IsNormalForm (WeakRed bmiBasis) P)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (P.app (.var x)) N) :
    StrictMono fun i ↦ (xTrace .M x (P.app (.var x)) validDupBasis_bmi hinf i).2 := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  let he := infinite_dup_events validDupBasis_bmi hinf
  let m₁ := dupStepIdx .M (P.app (.var x)) he i
  let m₂ := dupStepIdx .M (P.app (.var x)) he (i + 1)
  have hlt : m₁ < m₂ := dupStepIdx_strictMono .M (P.app (.var x)) he (Nat.lt_succ_self i)
  have hm₁ := dupStepIdx_spec .M (P.app (.var x)) he i
  have hm₂ := dupStepIdx_spec .M (P.app (.var x)) he (i + 1)
  have hbtw : ∀ m, m₁ < m → m < m₂ → liStepRule (liSeq (P.app (.var x)) m) ≠ some .M := by
    intro m hm_gt hm_lt hhit
    rcases exists_dupStepIdx_eq .M (P.app (.var x)) he hhit with ⟨j, rfl⟩
    have hmono := dupStepIdx_strictMono .M (P.app (.var x)) he
    have hij : i < j := hmono.lt_iff_lt.mp hm_gt
    have hle : m₂ ≤ dupStepIdx .M (P.app (.var x)) he j := hmono.monotone hij
    omega
  rcases bmi_consecutive_m_dupVarCount_lt x hP hlt hm₁ hm₂ hbtw with
    ⟨p₁, q₁, p₂, q₂, hinfo1, hinfo2, hle⟩
  rw [xTrace_apply validDupBasis_bmi hinf i hinfo1,
    xTrace_apply validDupBasis_bmi hinf (i + 1) hinfo2]
  exact Nat.lt_of_succ_le hle

/-- Lemma `lem:separation` (`main.tex:736-754`): if the second coordinates of $\alpha$ are
strictly increasing and $r \geq 1$, then $\alpha \not\sim_{\mathrm{tail}} S_r \alpha$. -/
theorem not_tailEquiv_shiftSeq {α : ℕ → ℕ × ℕ}
    (hinc : StrictMono fun i ↦ (α i).2) {r : ℕ} (hr : 1 ≤ r) :
    ¬ TailEquiv α (shiftSeq r α) := by
  rintro ⟨i, j, hij⟩
  have h0 := hij 0
  simp only [Nat.add_zero, shiftSeq_apply] at h0
  have hq : (α i).2 = (α j).2 := by simpa using congrArg Prod.snd h0
  have hij_eq : i = j := hinc.injective hq
  subst hij_eq
  have hp : (α i).1 = (α i).1 + r := by simpa using congrArg Prod.fst h0
  omega

end StrictlyIncreasingTrace

section MainResult

private lemma liStepInfo_eq_some_of_xFree {ℬ : Set CombConst} {V : Type v} {x : V}
    {t : CombTerm ↥ℬ V} (hx : t.XFree x) {c : CombConst} {p q : ℕ}
    (hinfo : liStepInfo x t = some (c, p, q)) : p = 0 ∧ q = 0 := by
  induction t generalizing p q with
  | const _ | var _ => simp at hinfo
  | app u v ihu ihv =>
    rw [CombTerm.xFree_app_iff] at hx
    rw [liStepInfo_app] at hinfo
    cases hu : liStepInfo x u with
    | some info =>
      rw [hu] at hinfo
      simp only [Option.some.injEq] at hinfo
      subst hinfo
      exact ihu hx.1 hu
    | none =>
      rw [hu] at hinfo
      cases hv : liStepInfo x v with
      | some info' =>
        rcases info' with ⟨r', p', q'⟩
        rw [hv] at hinfo
        simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
        rcases hinfo with ⟨rfl, rfl, rfl⟩
        rcases ihv hx.2 hv with ⟨rfl, rfl⟩
        have hxu : u.varCount x = 0 := CombTerm.xFree_iff.mp hx.1
        rw [hxu]
        exact ⟨rfl, rfl⟩
      | none =>
        rw [hv] at hinfo
        cases hrr : rootRule (.app u v) with
        | none => rw [hrr] at hinfo; cases hinfo
        | some r'' =>
          rw [hrr] at hinfo
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          rcases hinfo with ⟨_, rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          rw [rootDupVarCount_def]
          have hxv : v.varCount x = 0 := CombTerm.xFree_iff.mp hx.2
          cases u with
          | const d =>
            rcases d with ⟨d, _⟩
            cases d with
            | M => exact hxv
            | B | C | I | W => rfl
          | var _ => rfl
          | app u₁ u₂ =>
            cases u₁ with
            | const d =>
              rcases d with ⟨d, _⟩
              cases d with
              | W => exact hxv
              | B | C | I | M => rfl
            | var _ | app _ _ => rfl

/-- Trace-invariant separation (`main.tex:792-850`): for any $x$-free term
$Y \in \mathcal{T}_{BMI}$ and any $r \geq 1$, $\mathrm{Tr}_x(Yx) \neq \mathrm{Tr}_x(x^r(Yx))$. -/
theorem bmi_traceInv_ne_iterApp_var {V : Type v} (x : V) {Y : CombTerm ↥bmiBasis V}
    (hY : Y.XFree x) {r : ℕ} (hr : 1 ≤ r) :
    traceInv bmiBasis .M x validDupBasis_bmi (Y.app (.var x)) ≠
      traceInv bmiBasis .M x validDupBasis_bmi
        ((CombTerm.var x).iterApp r (Y.app (.var x))) := by
  by_cases hnfY : ∃ P, Relation.HasNormalForm (WeakRed bmiBasis) Y P
  · rcases hnfY with ⟨P, hYP, hP⟩
    have hPx : P.XFree x := WeakRed.reflTransGen_xFree hYP hY
    have hliP : Relation.ReflTransGen (LeftmostInnermost bmiBasis) Y P :=
      (weakRed_reflTransGen_iff_leftmostInnermost hP).mp hYP
    have hpre : traceInv bmiBasis .M x validDupBasis_bmi (Y.app (.var x)) =
        traceInv bmiBasis .M x validDupBasis_bmi (P.app (.var x)) :=
      traceInv_eq_of_reflTransGen_leftmostInnermost (LeftmostInnermost.reflTransGen_appLeft hliP)
    by_cases hnfPx : ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (P.app (.var x)) N
    · rcases hnfPx with ⟨N, hPxN, hN⟩
      have hYxN : Relation.HasNormalForm (WeakRed bmiBasis) (Y.app (.var x)) N :=
        ⟨(WeakRed.reflTransGen_appLeft hYP).trans hPxN, hN⟩
      rw [traceInv_eq_inl_of_hasNormalForm hYxN,
        traceInv_iterApp_var_of_hasNormalForm x validDupBasis_bmi hYxN r]
      intro hEq
      simp only [Sum.inl.injEq, Subtype.mk.injEq] at hEq
      have hcnt : N.varCount x = ((CombTerm.var x).iterApp r N).varCount x :=
        congrArg (CombTerm.varCount x) hEq
      rw [CombTerm.varCount_iterApp_var] at hcnt
      omega
    · have hinfYx : ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (Y.app (.var x)) N := by
        rintro ⟨N, hYxN, hN⟩
        have hliPxN : Relation.ReflTransGen (LeftmostInnermost bmiBasis) (P.app (.var x)) N := by
          rcases (weakRed_isConfluent bmiBasis V) _ _ _ hYxN
              (WeakRed.reflTransGen_appLeft hYP) with
            ⟨Q, hNQ, hPQ⟩
          have hQN := Relation.eq_of_isNormalForm_of_reflTransGen hN hNQ
          subst hQN
          exact (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hPQ
        exact hnfPx ⟨N, LeftmostInnermost.to_reflTransGen_weakRed hliPxN, hN⟩
      rw [traceInv_iterApp_var_of_not_exists_hasNormalForm x validDupBasis_bmi hinfYx r,
        hpre, traceInv_eq_inr_of_not_exists_hasNormalForm hnfPx]
      have heq_q : Quotient.mk tailSetoid (xTrace .M x (Y.app (.var x)) validDupBasis_bmi hinfYx) =
          Quotient.mk tailSetoid (xTrace .M x (P.app (.var x)) validDupBasis_bmi hnfPx) := by
        have h' := hpre
        rw [traceInv_eq_inr_of_not_exists_hasNormalForm hinfYx,
          traceInv_eq_inr_of_not_exists_hasNormalForm hnfPx, Sum.inr.injEq] at h'
        exact h'
      rw [heq_q, shiftQuot_mk]
      intro hEq
      simp only [Sum.inr.injEq] at hEq
      exact not_tailEquiv_shiftSeq (bmi_px_trace_second_strictMono x hP hnfPx) hr
        (Quotient.exact hEq)
  · have htrY : traceInv bmiBasis .M x validDupBasis_bmi Y =
        .inr (Quotient.mk tailSetoid (xTrace .M x Y validDupBasis_bmi hnfY)) :=
      traceInv_eq_inr_of_not_exists_hasNormalForm hnfY
    have htrYx : traceInv bmiBasis .M x validDupBasis_bmi (Y.app (.var x)) =
        .inr (Quotient.mk tailSetoid (xTrace .M x Y validDupBasis_bmi hnfY)) := by
      rw [traceInv_app, htrY, algMul_inr]
    have hinfYx : ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (Y.app (.var x)) N := by
      intro hex
      rcases hex with ⟨N, hYxN, hN⟩
      have h1 := htrYx
      rw [traceInv_eq_inl_of_hasNormalForm ⟨hYxN, hN⟩] at h1
      cases h1
    have hshift : traceInv bmiBasis .M x validDupBasis_bmi
        ((CombTerm.var x).iterApp r (Y.app (.var x))) =
        .inr (Quotient.mk tailSetoid
          (shiftSeq r (xTrace .M x Y validDupBasis_bmi hnfY))) := by
      have heq_q : Quotient.mk tailSetoid (xTrace .M x (Y.app (.var x)) validDupBasis_bmi hinfYx) =
          Quotient.mk tailSetoid (xTrace .M x Y validDupBasis_bmi hnfY) := by
        have h' := htrYx
        rw [traceInv_eq_inr_of_not_exists_hasNormalForm hinfYx, Sum.inr.injEq] at h'
        exact h'
      rw [traceInv_iterApp_var_of_not_exists_hasNormalForm x validDupBasis_bmi hinfYx r,
        heq_q, shiftQuot_mk]
    rw [htrYx, hshift]
    intro hEq
    simp only [Sum.inr.injEq] at hEq
    rcases Quotient.exact hEq with ⟨i, j, hij⟩
    have h0 := hij 0
    simp only [Nat.add_zero, shiftSeq_apply] at h0
    rcases xTrace_dupStepIdx_spec x validDupBasis_bmi hnfY i with ⟨pi, qi, hinfo_i, hxt_i⟩
    rcases xTrace_dupStepIdx_spec x validDupBasis_bmi hnfY j with ⟨pj, qj, hinfo_j, hxt_j⟩
    have hxi : (liSeq Y (dupStepIdx .M Y (infinite_dup_events validDupBasis_bmi hnfY) i)).XFree x :=
      LeftmostInnermost.reflTransGen_xFree (liSeq_reflTransGen Y _) hY
    have hpi : pi = 0 ∧ qi = 0 := liStepInfo_eq_some_of_xFree hxi hinfo_i
    rw [hxt_i, hxt_j] at h0
    have hp_eq : pi = pj + r := congrArg Prod.fst h0
    omega

/-- Theorem `thm:main` (`main.tex:576-583`, first part): for every $x$-free
$Y \in \mathcal{T}_{BMI}$ and every $r \geq 1$, $Yx \neq_w x^r(Yx)$. -/
theorem bmi_not_weakEq_iterApp_var {V : Type v} (x : V) {Y : CombTerm ↥bmiBasis V}
    (hY : Y.XFree x) {r : ℕ} (hr : 1 ≤ r) :
    ¬ WeakEq bmiBasis (Y.app (.var x)) ((CombTerm.var x).iterApp r (Y.app (.var x))) :=
  fun hw ↦ bmi_traceInv_ne_iterApp_var x hY hr (traceInv_eq_of_weakEq_bmi x hw)

/-- Theorem `thm:main` (`main.tex:576-583`, second part): $BMI$-combinatory logic has no
fixed-point combinator under weak equivalence $=_w$ (for any nonempty variable supply `V`). -/
theorem bmi_no_fixedPointCombinator {V : Type v} [Nonempty V] (Y : CombTerm ↥bmiBasis V) :
    ¬ IsFixedPointCombinator bmiBasis Y := by
  rintro hfp
  rw [isFixedPointCombinator_iff] at hfp
  let x : V := Classical.arbitrary V
  have hweq : WeakEq bmiBasis (Y.app (.var x)) ((CombTerm.var x).iterApp 1 (Y.app (.var x))) := by
    simpa only [CombTerm.iterApp_succ, CombTerm.iterApp_zero] using hfp.2 x
  exact bmi_not_weakEq_iterApp_var x (CombTerm.closed_iff.mp hfp.1 x) (le_refl 1) hweq

/-- Corollary `cor:BM` (`main.tex:852-859`, first part): for every $x$-free $Y \in \mathcal{T}_{BM}$
and every $r \geq 1$, $Yx \neq_w x^r(Yx)$. -/
theorem bm_not_weakEq_iterApp_var {V : Type v} (x : V) {Y : CombTerm ↥bmBasis V}
    (hY : Y.XFree x) {r : ℕ} (hr : 1 ≤ r) :
    ¬ WeakEq bmBasis (Y.app (.var x)) ((CombTerm.var x).iterApp r (Y.app (.var x))) := by
  intro hw
  have hw' := WeakEq.liftBasis bmBasis_subset_bmiBasis hw
  simp only [CombTerm.liftBasis_app, CombTerm.liftBasis_var, CombTerm.liftBasis_iterApp] at hw'
  have hY' : (Y.liftBasis bmBasis_subset_bmiBasis).XFree x := by
    simpa only [CombTerm.liftBasis_def, CombTerm.xFree_mapConst_iff] using hY
  exact bmi_not_weakEq_iterApp_var x hY' hr hw'

/-- Corollary `cor:BM` (`main.tex:852-859`, second part): $BM$-combinatory logic has no
fixed-point combinator under weak equivalence $=_w$. -/
theorem bm_no_fixedPointCombinator {V : Type v} [Nonempty V] (Y : CombTerm ↥bmBasis V) :
    ¬ IsFixedPointCombinator bmBasis Y := by
  rintro hfp
  rw [isFixedPointCombinator_iff] at hfp
  let x : V := Classical.arbitrary V
  have hweq : WeakEq bmBasis (Y.app (.var x)) ((CombTerm.var x).iterApp 1 (Y.app (.var x))) := by
    simpa only [CombTerm.iterApp_succ, CombTerm.iterApp_zero] using hfp.2 x
  exact bm_not_weakEq_iterApp_var x (CombTerm.closed_iff.mp hfp.1 x) (le_refl 1) hweq

end MainResult

end Papers.arxiv_2609_21765
