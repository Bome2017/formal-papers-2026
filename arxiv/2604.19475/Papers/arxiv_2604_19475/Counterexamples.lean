module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19475.Induction

/-!
# Sharpness Counterexamples for Theorems 1 and 2 and Kind-Top Completeness

This module provides concrete, finite, `sorry`-free counterexamples (on standard Lean axioms)
establishing the sharpness of the hypotheses in `EquationalProvability.lean`,
`CastInjectivity.lean`, and `Induction.lean` for Sanabria, Varela, Rocha, and Cardozo,
*Equational and Inductive Reasoning for Maude in Athena* (`arXiv:2604.19475`).

## Main results

- `counterexample_equationalProvability_open_all_standing_hyps`: a finite theory satisfying
  **all** standing Maude functional-module hypotheses of Section 2.1 (strictly sensible, kind
  tops, sort-decreasing, operationally terminating, ground confluent modulo `A`, sufficiently
  complete, `A = ∅`, `M = ∅`) for which two open terms satisfy `t =_ℰ u` yet
  `¬ (tr_T^k(t) =_β tr_T^k(u))` (showing why open-term Theorem `theo:correquality` requires
  either open confluence modulo `A` or cast injectivity `β⁺`).
- `counterexample_equationalProvability_ground_no_confluence`: a finite strictly sensible,
  sort-decreasing, operationally terminating, sufficiently complete theory (without ground
  confluence) where two ground terms satisfy `t =_ℰ u` yet `¬ (tr_T^k(t) =_β tr_T^k(u))`.
- `counterexample_soundness_induction_no_confluence`: a finite strictly sensible,
  sort-decreasing, operationally terminating, sufficiently complete theory (without ground
  confluence or cast injectivity) where `trInductionMethod` concludes `∀ y : d, y = t`, yet
  `P(tr_T(f(c₂)))` is neither provable nor semantically valid under `β`.
- `counterexample_nonTopSorted_component`: a 3-sort inverted-V poset witnessing that
  connected components of a general partial order need not admit a top sort (`HasKindTop`),
  showing why Maude's kind-top condition (`main.tex:1104-1106`) must be explicitly assumed.
-/

namespace Papers.arxiv_2604_19475

public section

/-! ### Shared 3-sort poset `{ a < b, d }` -/

/-- Three-sort poset with a single strict subsort edge `a < b` and an isolated sort `d`. -/
public inductive CexSort : Type where
  | a
  | b
  | d
  deriving DecidableEq

/-- Subsort relation on `CexSort`: reflexive closure of `a < b`. -/
@[expose]
public def CexSort.le : CexSort → CexSort → Prop
  | .a, .a => True
  | .a, .b => True
  | .b, .b => True
  | .d, .d => True
  | _, _ => False

/-- `PartialOrder` instance on `CexSort`. -/
public instance instPartialOrderCexSort : PartialOrder CexSort where
  le := CexSort.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [CexSort.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [CexSort.le]

private theorem cexSort_sameKind_d {u v : CexSort} (h : SameKind u v) :
    u = .d ↔ v = .d := by
  induction h with
  | rel x y hxy => cases x <;> cases y <;> simp_all [LE.le, CexSort.le]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `CexSort` has unique kind tops (`b` for `{a, b}` and `d` for `{d}`). -/
public theorem cexSort_hasKindTop : HasKindTop CexSort := by
  intro s
  cases s with
  | a =>
    refine ⟨.b, sameKind_of_le (by trivial : CexSort.a ≤ .b), fun x hx ↦ ?_⟩
    have hne : x ≠ .d := fun hd ↦ by
      have h := (cexSort_sameKind_d hx).mpr hd
      exact CexSort.noConfusion h
    cases x with
    | a => trivial
    | b => trivial
    | d => exact absurd rfl hne
  | b =>
    refine ⟨.b, sameKind_refl CexSort.b, fun x hx ↦ ?_⟩
    have hne : x ≠ .d := fun hd ↦ by
      have h := (cexSort_sameKind_d hx).mpr hd
      exact CexSort.noConfusion h
    cases x with
    | a => trivial
    | b => trivial
    | d => exact absurd rfl hne
  | d =>
    refine ⟨.d, sameKind_refl CexSort.d, fun x hx ↦ ?_⟩
    have hd : x = .d := (cexSort_sameKind_d hx).mp rfl
    subst hd
    trivial

private theorem cexSort_no_strict_chain (s₁ s₂ s₃ : CexSort) (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃) :
    False := by
  have h1 : s₁ ≤ s₂ ∧ ¬ s₂ ≤ s₁ := lt_iff_le_not_ge.mp h₁₂
  have h2 : s₂ ≤ s₃ ∧ ¬ s₃ ≤ s₂ := lt_iff_le_not_ge.mp h₂₃
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp_all [LE.le, CexSort.le]

private theorem cexSort_kindTop_d : kindTop cexSort_hasKindTop CexSort.d = CexSort.d := by
  have h1 : CexSort.d ≤ kindTop cexSort_hasKindTop CexSort.d := self_le_kindTop _ _
  cases hk : kindTop cexSort_hasKindTop CexSort.d with
  | a => rw [hk] at h1; exact False.elim h1
  | b => rw [hk] at h1; exact False.elim h1
  | d => rfl

private theorem cexSort_kindTop_cases (s : CexSort) :
    kindTop cexSort_hasKindTop s = .b ∨ kindTop cexSort_hasKindTop s = .d := by
  cases s with
  | a =>
    have hge : CexSort.b ≤ kindTop cexSort_hasKindTop CexSort.a :=
      le_kindTop_of_sameKind cexSort_hasKindTop (sameKind_of_le (by trivial : CexSort.a ≤ .b))
    cases h : kindTop cexSort_hasKindTop CexSort.a with
    | a => rw [h] at hge; exact False.elim hge
    | b => exact Or.inl rfl
    | d => exact Or.inr rfl
  | b =>
    have hle : CexSort.b ≤ kindTop cexSort_hasKindTop CexSort.b := self_le_kindTop _ _
    cases h : kindTop cexSort_hasKindTop CexSort.b with
    | a => rw [h] at hle; exact False.elim hle
    | b => exact Or.inl rfl
    | d => exact Or.inr rfl
  | d => exact Or.inr cexSort_kindTop_d

private theorem rawTerm_size_pos {Op V : Type*} (t : RawTerm Op V) : 0 < t.size := by
  cases t with
  | var _ => simp [RawTerm.size_var]
  | app _ _ => rw [RawTerm.size_app]; omega

private theorem rawTerm_size_list_lt_of_elem {Op V : Type*} (pre post : List (RawTerm Op V))
    (a a' : RawTerm Op V) (hlt : a'.size < a.size) :
    ((pre ++ a' :: post).map RawTerm.size).sum < ((pre ++ a :: post).map RawTerm.size).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem forall₂_le_refl {S : Type*} [PartialOrder S] (l : List S) :
    List.Forall₂ (· ≤ ·) l l :=
  forall₂_of_getElem rfl fun _ _ _ ↦ le_refl _

/-! ### Counterexample 1: Open-term Theorem 1 fails under ALL standing Maude §2.1 hypotheses -/

/-- Operator symbols for the open-term Theorem 1 counterexample. -/
public inductive CexOpenOp : Type where
  | c
  | t
  | g
  | h
  deriving DecidableEq

/-- `c : → a` (constructor). -/
public abbrev cexOpenDeclC : OpDecl CexSort CexOpenOp := ⟨.c, [], .a⟩
/-- `t : → d` (constructor). -/
public abbrev cexOpenDeclT : OpDecl CexSort CexOpenOp := ⟨.t, [], .d⟩
/-- `g : b → b` (defined). -/
public abbrev cexOpenDeclG : OpDecl CexSort CexOpenOp := ⟨.g, [.b], .b⟩
/-- `h : a → d` (defined). -/
public abbrev cexOpenDeclH : OpDecl CexSort CexOpenOp := ⟨.h, [.a], .d⟩

/-- Full signature of `cexOpenTheory`. -/
public abbrev cexOpenSig : OSSignature CexSort CexOpenOp where
  ops := {cexOpenDeclC, cexOpenDeclT, cexOpenDeclG, cexOpenDeclH}

/-- Constructor subsignature of `cexOpenTheory`. -/
public abbrev cexOpenCtors : OSSignature CexSort CexOpenOp where
  ops := {cexOpenDeclC, cexOpenDeclT}

/-- `cexOpenSig` is strictly sensible (no operator name is overloaded). -/
public theorem cexOpenSig_strictlySensible : cexOpenSig.StrictlySensible := by
  refine ⟨?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hcompat
    rcases hd₁ with rfl | rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hcompat.1 (by decide)
  · intro d hd
    refine ⟨d, hd, argCompatible_refl d, fun d' hd' hcompat ↦ ?_⟩
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
      first | exact forall₂_le_refl _ | exact absurd hcompat.1 (by decide)

/-- Equation 1: `g(x : b) = c`. -/
@[expose]
public def cexOpenEq1 : OSEquation CexSort CexOpenOp Unit cexOpenSig where
  varSort _ := .b
  lhs := .app .g [.var ()]
  rhs := .app .c []
  lhsSort := .b
  rhsSort := .a
  lhs_hasSort := RawTerm.HasSort.app (d := cexOpenDeclG) (Or.inr (Or.inr (Or.inl rfl)))
    (.cons (.var (le_refl _)) .nil) (le_refl _)
  rhs_hasSort := RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _)
  sameKind := sameKind_of_ge (by trivial : CexSort.a ≤ .b)

/-- Equation 2: `g(x : b) = x`. -/
@[expose]
public def cexOpenEq2 : OSEquation CexSort CexOpenOp Unit cexOpenSig where
  varSort _ := .b
  lhs := .app .g [.var ()]
  rhs := .var ()
  lhsSort := .b
  rhsSort := .b
  lhs_hasSort := RawTerm.HasSort.app (d := cexOpenDeclG) (Or.inr (Or.inr (Or.inl rfl)))
    (.cons (.var (le_refl _)) .nil) (le_refl _)
  rhs_hasSort := RawTerm.HasSort.var (le_refl _)
  sameKind := sameKind_refl CexSort.b

/-- Equation 3: `h(c) = t`. -/
@[expose]
public def cexOpenEq3 : OSEquation CexSort CexOpenOp Unit cexOpenSig where
  varSort _ := .a
  lhs := .app .h [.app .c []]
  rhs := .app .t []
  lhsSort := .d
  rhsSort := .d
  lhs_hasSort := RawTerm.HasSort.app (d := cexOpenDeclH) (Or.inr (Or.inr (Or.inr rfl)))
    (.cons (RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _)) .nil)
    (le_refl _)
  rhs_hasSort := RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr (Or.inl rfl)) .nil (le_refl _)
  sameKind := sameKind_refl CexSort.d

/-- Order-sorted theory witnessing the failure of open-term Theorem 1 without cast injectivity or
open confluence, despite satisfying every standing §2.1 Maude hypothesis. -/
public abbrev cexOpenTheory : OSTheory CexSort CexOpenOp Unit where
  sig := cexOpenSig
  ctors := cexOpenCtors
  ctors_sub := by
    intro d hd
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  attrs := ∅
  eqs := {cexOpenEq1, cexOpenEq2, cexOpenEq3}
  memberships := ∅

/-- `cexOpenTheory` is sort-decreasing. -/
public theorem cexOpenTheory_sortDecreasing : cexOpenTheory.IsSortDecreasing := by
  intro eq heq s hs
  rcases heq with rfl | rfl | rfl
  · generalize hEq : cexOpenEq1.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · exact cexOpenEq1.rhs_hasSort.mono (le_trans (by trivial : CexSort.a ≤ .b) hcod)
      · cases hname
  · generalize hEq : cexOpenEq2.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · exact .var hcod
      · cases hname
  · generalize hEq : cexOpenEq3.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · cases hname
      · exact cexOpenEq3.rhs_hasSort.mono hcod

private theorem cexOpenTheory_step_size_lt {varSort : Unit → CexSort} {t u : RawTerm CexOpenOp Unit}
    (hstep : RewriteStepE cexOpenTheory varSort t u) : u.size < t.size := by
  induction hstep with
  | @root eq heq θ _ =>
    rcases heq with rfl | rfl | rfl
    · simp only [cexOpenEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply, RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hpos := rawTerm_size_pos (θ ())
      omega
    · simp only [cexOpenEq2, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply, RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp only [cexOpenEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  | @cong d _ pre post a a' _ _ _ ih =>
    rw [RawTerm.size_app, RawTerm.size_app]
    have hsum := rawTerm_size_list_lt_of_elem pre post a a' ih
    omega

/-- `cexOpenTheory` is operationally terminating (every rewrite step strictly shrinks term size). -/
public theorem cexOpenTheory_terminating : cexOpenTheory.IsOperationallyTerminating := by
  intro varSort
  exact Subrelation.wf (fun h ↦ cexOpenTheory_step_size_lt h)
    (InvImage.wf RawTerm.size Nat.lt_wfRel.wf)

private theorem cexOpen_ground_a_eq_c (t : RawTerm CexOpenOp Empty)
    (ht : t.HasSort cexOpenSig Empty.elim .a) : t = .app .c [] := by
  cases ht with
  | var => exact Empty.elim ‹_›
  | @app d hd args hargs _ hcod =>
    rcases hd with rfl | rfl | rfl | rfl
    · cases hargs; rfl
    · exact False.elim hcod
    · exact False.elim hcod
    · exact False.elim hcod

private theorem cexOpen_ground_b_reduces_c (t : RawTerm CexOpenOp Empty)
    (ht : t.HasSort cexOpenSig Empty.elim .b) :
    RewriteModAStar cexOpenTheory Empty.elim .b t (.app .c []) := by
  cases ht with
  | var => exact Empty.elim ‹_›
  | @app d hd args hargs _ hcod =>
    rcases hd with rfl | rfl | rfl | rfl
    · cases hargs; exact .refl
    · exact False.elim hcod
    · cases hargs with
      | cons hu hnil =>
        cases hnil
        refine .tail .refl ⟨.app .g [_], .app .c [],
          .refl (RawTerm.HasSort.app (d := cexOpenDeclG) (Or.inr (Or.inr (Or.inl rfl)))
            (.cons hu .nil) (le_refl _)),
          ?_, .refl (RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil
            (by trivial : CexSort.a ≤ .b))⟩
        have hstep := RewriteStepE.root (T := cexOpenTheory) (varSort := Empty.elim)
          (eq := cexOpenEq1) (Or.inl rfl) (fun _ ↦ _) (fun _ ↦ hu)
        simpa only [cexOpenEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
          RawTerm.subst_var_apply] using hstep
    · exact False.elim hcod

private theorem cexOpen_ground_d_reduces_t (t : RawTerm CexOpenOp Empty)
    (ht : t.HasSort cexOpenSig Empty.elim .d) :
    RewriteModAStar cexOpenTheory Empty.elim .d t (.app .t []) := by
  cases ht with
  | var => exact Empty.elim ‹_›
  | @app d hd args hargs _ hcod =>
    rcases hd with rfl | rfl | rfl | rfl
    · exact False.elim hcod
    · cases hargs; exact .refl
    · exact False.elim hcod
    · cases hargs with
      | cons hu hnil =>
        cases hnil
        have huC := cexOpen_ground_a_eq_c _ hu
        subst huC
        refine .tail .refl ⟨.app .h [.app .c []], .app .t [],
          .refl (RawTerm.HasSort.app (d := cexOpenDeclH) (Or.inr (Or.inr (Or.inr rfl)))
            (.cons hu .nil) (le_refl _)),
          ?_, .refl (RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr (Or.inl rfl))
            .nil (le_refl _))⟩
        have hstep := RewriteStepE.root (T := cexOpenTheory) (varSort := Empty.elim)
          (eq := cexOpenEq3) (Or.inr (Or.inr rfl)) (fun _ ↦ .app .c [])
          (fun _ ↦ RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _))
        simpa only [cexOpenEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil] using hstep

/-- `cexOpenTheory` is ground confluent modulo `A` (every ground term reduces in `≤ 1` step to
`c` or `t`). -/
public theorem cexOpenTheory_groundConfluent :
    cexOpenTheory.IsGroundConfluentModA cexSort_hasKindTop := by
  intro t u s₁ s₂ ht hu hos
  obtain ⟨r₁, r₂, hr₁, hr₂, hk⟩ :=
    hos.wellSorted_sameKind cexOpenSig_strictlySensible.stronglySensible
  have hk₁₂ : SameKind s₁ s₂ :=
    sameKind_trans (ht.sameKind cexOpenSig_strictlySensible.stronglySensible hr₁)
      (sameKind_trans hk (hr₂.sameKind cexOpenSig_strictlySensible.stronglySensible hu))
  rcases cexSort_kindTop_cases s₁ with hkb | hkd
  · have htB : t.HasSort cexOpenSig Empty.elim .b := hkb ▸ ht.mono (self_le_kindTop _ _)
    have huB : u.HasSort cexOpenSig Empty.elim .b :=
      hkb ▸ hu.mono (le_kindTop_of_sameKind cexSort_hasKindTop hk₁₂)
    refine ⟨.app .c [], .app .c [], hkb.symm ▸ cexOpen_ground_b_reduces_c t htB,
      hkb.symm ▸ cexOpen_ground_b_reduces_c u huB,
      .refl (hkb.symm ▸ RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil
        (by trivial : CexSort.a ≤ .b))⟩
  · have htD : t.HasSort cexOpenSig Empty.elim .d := hkd ▸ ht.mono (self_le_kindTop _ _)
    have huD : u.HasSort cexOpenSig Empty.elim .d :=
      hkd ▸ hu.mono (le_kindTop_of_sameKind cexSort_hasKindTop hk₁₂)
    refine ⟨.app .t [], .app .t [], hkd.symm ▸ cexOpen_ground_d_reduces_t t htD,
      hkd.symm ▸ cexOpen_ground_d_reduces_t u huD,
      .refl (hkd.symm ▸ RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr (Or.inl rfl))
        .nil (le_refl _))⟩

/-- `cexOpenTheory` is sufficiently complete. -/
public theorem cexOpenTheory_sufficientlyComplete : cexOpenTheory.IsSufficientlyComplete := by
  intro s t ht
  cases s with
  | a =>
    have hc := cexOpen_ground_a_eq_c t ht
    subst hc
    exact ⟨.app .c [],
      RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _), .refl ht⟩
  | b =>
    refine ⟨.app .c [],
      RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (by trivial : CexSort.a ≤ .b), ?_⟩
    cases ht with
    | var => exact Empty.elim ‹_›
    | @app d hd args hargs _ hcod =>
      rcases hd with rfl | rfl | rfl | rfl
      · cases hargs
        exact .refl (RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil
          (by trivial : CexSort.a ≤ .b))
      · exact False.elim hcod
      · cases hargs with
        | cons hu hnil =>
          cases hnil
          have h := OSEqProvable.instEq (T := cexOpenTheory) (varSort := Empty.elim)
            (eq := cexOpenEq1) (Or.inl rfl) (fun _ ↦ _) (fun _ ↦ hu)
          simpa only [cexOpenEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
            RawTerm.subst_var_apply] using h
      · exact False.elim hcod
  | d =>
    refine ⟨.app .t [],
      RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr rfl) .nil (le_refl _), ?_⟩
    cases ht with
    | var => exact Empty.elim ‹_›
    | @app d hd args hargs _ hcod =>
      rcases hd with rfl | rfl | rfl | rfl
      · exact False.elim hcod
      · cases hargs
        exact .refl (RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr (Or.inl rfl)) .nil (le_refl _))
      · exact False.elim hcod
      · cases hargs with
        | cons hu hnil =>
          cases hnil
          have hc := cexOpen_ground_a_eq_c _ hu
          subst hc
          have h := OSEqProvable.instEq (T := cexOpenTheory) (varSort := Empty.elim)
            (eq := cexOpenEq3) (Or.inr (Or.inr rfl)) (fun _ ↦ .app .c [])
            (fun _ ↦ RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _))
          simpa only [cexOpenEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil] using h

private abbrev cexOpenCarrier : CexSort → Type
  | .a => Bool
  | .b => Unit
  | .d => Bool

private noncomputable abbrev cexOpenModel :
    MSAlgebra (trSig cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop) where
  carrier := cexOpenCarrier
  evalFunc sym args := match sym with
    | .op d _ =>
      match d with
      | ⟨.c, [], .a⟩ => (false : Bool)
      | ⟨.t, [], .d⟩ => (false : Bool)
      | ⟨.g, [.b], .b⟩ => ()
      | ⟨.h, [.a], .d⟩ => (args ⟨0, Nat.zero_lt_succ 0⟩ : Bool)
      | ⟨_, _, .a⟩ => false
      | ⟨_, _, .b⟩ => ()
      | ⟨_, _, .d⟩ => false
    | .cast _ dst _ =>
      match dst with
      | .a => false
      | .b => ()
      | .d => false
  evalPred _ _ := True

private theorem cexOpen_maxRep_eq {d : OpDecl CexSort CexOpenOp} (hd : d ∈ cexOpenSig.ops) :
    cexOpenSig.maxRep cexOpenSig_strictlySensible hd = d :=
  cexOpenSig.maxRep_of_isMaxRep cexOpenSig_strictlySensible
    ⟨hd, fun d' hd' hc ↦ by
      rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
        first | exact forall₂_le_refl _ | exact absurd hc.1 (by decide)⟩

private theorem cexOpenModel_eval_c {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexOpenModel.carrier (varSort x))
    (hc : (RawTerm.app CexOpenOp.c []).HasSort cexOpenSig varSort .a) :
    (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hc).eval
      cexOpenModel ρ = (false : Bool) := by
  have hd : cexOpenDeclC ∈ cexOpenSig.ops := Or.inl rfl
  rw [trTermAt_proof_irrel _ _ _ hc (RawTerm.HasSort.app (d := cexOpenDeclC) hd .nil (le_refl _)),
    trTermAt_app cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hd .nil (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexOpenOp) (hf : cexOpenSig.IsMaxRep f)
      (hfeq : f = cexOpenDeclC) (hle : f.cod ≤ .a)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexOpenModel ρ =
        (false : Bool) := by
    intro f hf hfeq hle args
    subst hfeq
    simp only [cexOpenDeclC, castChain_refl, MSTerm.eval_app]
  exact haux _ _ (cexOpen_maxRep_eq hd) _ _

private theorem cexOpenModel_eval_t {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexOpenModel.carrier (varSort x))
    (ht : (RawTerm.app CexOpenOp.t []).HasSort cexOpenSig varSort .d) :
    (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ht).eval
      cexOpenModel ρ = (false : Bool) := by
  have hd : cexOpenDeclT ∈ cexOpenSig.ops := Or.inr (Or.inl rfl)
  rw [trTermAt_proof_irrel _ _ _ ht (RawTerm.HasSort.app (d := cexOpenDeclT) hd .nil (le_refl _)),
    trTermAt_app cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hd .nil (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexOpenOp) (hf : cexOpenSig.IsMaxRep f)
      (hfeq : f = cexOpenDeclT) (hle : f.cod ≤ .d)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexOpenModel ρ =
        (false : Bool) := by
    intro f hf hfeq hle args
    subst hfeq
    simp only [cexOpenDeclT, castChain_refl, MSTerm.eval_app]
  exact haux _ _ (cexOpen_maxRep_eq hd) _ _

private theorem cexOpenModel_eval_h {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexOpenModel.carrier (varSort x)) {a : RawTerm CexOpenOp W}
    (ha : a.HasSort cexOpenSig varSort .a)
    (hh : (RawTerm.app CexOpenOp.h [a]).HasSort cexOpenSig varSort .d) :
    (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hh).eval
      cexOpenModel ρ =
    (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ha).eval
      cexOpenModel ρ := by
  have hd : cexOpenDeclH ∈ cexOpenSig.ops := Or.inr (Or.inr (Or.inr rfl))
  have hmax := cexOpen_maxRep_eq hd
  rw [trTermAt_proof_irrel _ _ _ hh
      (RawTerm.HasSort.app (d := cexOpenDeclH) hd (.cons ha .nil) (le_refl _)),
    trTermAt_app cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop
      hd (.cons ha .nil) (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexOpenOp) (hf : cexOpenSig.IsMaxRep f)
      (hfeq : f = cexOpenDeclH) (hle : f.cod ≤ .d)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      HEq (args ⟨0, by simp [hfeq, cexOpenDeclH]⟩)
        (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ha) →
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexOpenModel ρ =
        (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ha).eval
          cexOpenModel ρ := by
    intro f hf hfeq hle args harg
    subst hfeq
    simp only [cexOpenDeclH, castChain_refl, MSTerm.eval_app]
    rw [eq_of_heq harg]
  apply haux _ _ hmax
  have hdom0 : (cexOpenSig.maxRep cexOpenSig_strictlySensible hd).dom[0]'(by
      simp [hmax, cexOpenDeclH]) = .a := by simp [hmax, cexOpenDeclH]
  have hcast : ∀ {s' : CexSort} (hs' : s' = .a) (ha' : a.HasSort cexOpenSig varSort s'),
      HEq (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ha')
        (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ha) := by
    intro s' hs' ha'; subst hs'; exact HEq.rfl
  exact hcast hdom0 _

private theorem cexOpenModel_satisfies :
    cexOpenModel.SatisfiesTheory
      (trAxioms cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop) := by
  intro ax hax
  rcases hax with ⟨eq, heq, rfl⟩ | hmem
  · refine MSEquation.realize_toOpenAxiom_of_eq _ eq fun ρ ↦ ?_
    rcases heq with (hCore | hAttr) | hFunc
    · rcases hCore with ⟨s₁, s₂, s₃, h₁₂, h₂₃, _⟩
      exact False.elim (cexSort_no_strict_chain s₁ s₂ s₃ h₁₂ h₂₃)
    · rcases hAttr with ⟨_, _, _, _, _, ha, _⟩ | ⟨_, _, _, _, _, ha, _⟩ |
          ⟨_, _, _, _, _, _, _, ha, _⟩ <;> exact False.elim ha
    · rcases hFunc with ⟨oseq, hoseq, rfl⟩
      rcases hoseq with rfl | rfl | rfl
      · have htarget : eqTargetSort cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq1 = .b := by
          rw [eqTargetSort_of_sortDecreasing cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq1 (cexOpenTheory_sortDecreasing _ (Or.inl rfl))]
          exact RawTerm.leastSort_app _ (d := cexOpenDeclG) (Or.inr (Or.inr (Or.inl rfl)))
            (.cons (.var (le_refl _)) .nil) _
        have hsub : Subsingleton (cexOpenModel.carrier
            (eqTargetSort cexOpenSig_strictlySensible.stronglySensible
              cexSort_hasKindTop cexOpenEq1)) := by
          rw [htarget]; exact inferInstanceAs (Subsingleton Unit)
        exact Subsingleton.elim _ _
      · have htarget : eqTargetSort cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq2 = .b := by
          rw [eqTargetSort_of_sortDecreasing cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq2 (cexOpenTheory_sortDecreasing _ (Or.inr (Or.inl rfl)))]
          exact RawTerm.leastSort_app _ (d := cexOpenDeclG) (Or.inr (Or.inr (Or.inl rfl)))
            (.cons (.var (le_refl _)) .nil) _
        have hsub : Subsingleton (cexOpenModel.carrier
            (eqTargetSort cexOpenSig_strictlySensible.stronglySensible
              cexSort_hasKindTop cexOpenEq2)) := by
          rw [htarget]; exact inferInstanceAs (Subsingleton Unit)
        exact Subsingleton.elim _ _
      · have htarget : eqTargetSort cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq3 = .d := by
          rw [eqTargetSort_of_sortDecreasing cexOpenSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexOpenEq3
            (cexOpenTheory_sortDecreasing _ (Or.inr (Or.inr rfl)))]
          exact RawTerm.leastSort_app _ (d := cexOpenDeclH) (Or.inr (Or.inr (Or.inr rfl)))
            (.cons (RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _)) .nil) _
        rw [liftAthenaTerm_eval, liftAthenaTerm_eval]
        have haux : ∀ {s : CexSort} (hs : s = .d)
            (hl : (RawTerm.app (V := Unit) CexOpenOp.h [.app .c []]).HasSort
              cexOpenSig (fun _ ↦ CexSort.a) s)
            (hr : (RawTerm.app (V := Unit) CexOpenOp.t []).HasSort
              cexOpenSig (fun _ ↦ CexSort.a) s)
            (ρ' : ∀ _ : Unit, cexOpenModel.carrier CexSort.a),
            (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hl).eval
              cexOpenModel ρ' =
            (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hr).eval
              cexOpenModel ρ' := by
          intro s hs hl hr ρ'
          subst hs
          have hc : (RawTerm.app (V := Unit) CexOpenOp.c []).HasSort
              cexOpenSig (fun _ ↦ CexSort.a) .a :=
            RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _)
          rw [cexOpenModel_eval_h _ hc hl, cexOpenModel_eval_c _ hc, cexOpenModel_eval_t _ hr]
        exact haux htarget _ _ (fun v ↦ ρ (Sum.inl v))
  · rcases hmem with ⟨_, hm, _⟩
    exact False.elim hm

/-- **Public Counterexample 1 (Open-term Theorem `theo:correquality`, `main.tex:1118-1264`)**:
`cexOpenTheory` satisfies **all** standing Maude functional-module hypotheses of Section 2.1
(strictly sensible, kind tops, sort-decreasing, operationally terminating, ground confluent modulo
`A`, and sufficiently complete), yet for the open terms `h(x)` and `t` (`x : a`),
`h(x) =_ℰ t` holds while `tr_T^d(h(x)) =_β tr_T^d(t)` fails (both equationally and in FOL). -/
public theorem counterexample_equationalProvability_open_all_standing_hyps :
    cexOpenTheory.sig.StrictlySensible ∧
    cexOpenTheory.IsSortDecreasing ∧
    cexOpenTheory.IsOperationallyTerminating ∧
    cexOpenTheory.IsGroundConfluentModA cexSort_hasKindTop ∧
    cexOpenTheory.IsSufficientlyComplete ∧
    ∃ (ht : (RawTerm.app CexOpenOp.h [.var ()]).HasSort cexOpenSig (fun _ : Unit ↦ .a) .d)
      (hu : (RawTerm.app (V := Unit) CexOpenOp.t []).HasSort cexOpenSig (fun _ : Unit ↦ .a) .d),
      OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a) (.app .h [.var ()]) (.app .t []) ∧
      ¬ MSEqProvable (trEqs cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
          (fun _ : Unit ↦ .a)
          (trTermKind cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ht)
          (trTermKind cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hu) ∧
      ¬ MSFOLProvable (trAxioms cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
          (fun _ : Unit ↦ .a)
          (.equal
            (trTermKind cexOpenTheory cexOpenSig_strictlySensible
              cexSort_hasKindTop ht).toNilCtx
            (trTermKind cexOpenTheory cexOpenSig_strictlySensible
              cexSort_hasKindTop hu).toNilCtx) := by
  refine ⟨cexOpenSig_strictlySensible, cexOpenTheory_sortDecreasing, cexOpenTheory_terminating,
    cexOpenTheory_groundConfluent, cexOpenTheory_sufficientlyComplete, ?_⟩
  have ht : (RawTerm.app CexOpenOp.h [.var ()]).HasSort cexOpenSig (fun _ : Unit ↦ .a) .d :=
    RawTerm.HasSort.app (d := cexOpenDeclH) (Or.inr (Or.inr (Or.inr rfl)))
      (.cons (.var (le_refl _)) .nil) (le_refl _)
  have hu : (RawTerm.app (V := Unit) CexOpenOp.t []).HasSort cexOpenSig (fun _ : Unit ↦ .a) .d :=
    RawTerm.HasSort.app (d := cexOpenDeclT) (Or.inr (Or.inl rfl)) .nil (le_refl _)
  have hNotFol : ¬ MSFOLProvable
      (trAxioms cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop)
      (fun _ : Unit ↦ .a)
      (.equal
        (trTermKind cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ht).toNilCtx
        (trTermKind cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hu).toNilCtx) := by
    intro hfol
    have hsat := MSFOLProvable.sound hfol cexOpenModel cexOpenModel_satisfies
      (fun _ : Unit ↦ (true : Bool))
    simp only [MSBoundedFormula.realize_equal] at hsat
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at hsat
    have hCast : ∀ {k : CexSort} (hk : k = .d)
        (ht' : (RawTerm.app CexOpenOp.h [.var ()]).HasSort cexOpenSig (fun _ : Unit ↦ .a) k)
        (hu' : (RawTerm.app (V := Unit) CexOpenOp.t []).HasSort cexOpenSig (fun _ : Unit ↦ .a) k),
        (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop ht').eval
          cexOpenModel (fun _ : Unit ↦ (true : Bool)) =
        (trTermAt cexOpenTheory cexOpenSig_strictlySensible cexSort_hasKindTop hu').eval
          cexOpenModel (fun _ : Unit ↦ (true : Bool)) → False := by
      intro k hk ht' hu' heq
      subst hk
      rw [cexOpenModel_eval_h _ (RawTerm.HasSort.var (le_refl CexSort.a)) ht',
        trTermAt_var _ _ _ (le_refl CexSort.a), castChain_refl, MSTerm.eval_var,
        cexOpenModel_eval_t _ hu'] at heq
      exact Bool.noConfusion heq
    exact hCast cexSort_kindTop_d _ _ hsat
  refine ⟨ht, hu, ?_, ?_, hNotFol⟩
  · have hxB : (RawTerm.var (Op := CexOpenOp) ()).HasSort cexOpenSig (fun _ : Unit ↦ .a) .b :=
      .var (by trivial : CexSort.a ≤ .b)
    have hgx : OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a) (.app .g [.var ()]) (.var ()) := by
      have h := OSEqProvable.instEq (T := cexOpenTheory) (varSort := fun _ : Unit ↦ .a)
        (eq := cexOpenEq2) (Or.inr (Or.inl rfl)) (fun _ ↦ .var ()) (fun _ ↦ hxB)
      simpa only [cexOpenEq2, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply] using h
    have hgc : OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a) (.app .g [.var ()]) (.app .c []) := by
      have h := OSEqProvable.instEq (T := cexOpenTheory) (varSort := fun _ : Unit ↦ .a)
        (eq := cexOpenEq1) (Or.inl rfl) (fun _ ↦ .var ()) (fun _ ↦ hxB)
      simpa only [cexOpenEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply] using h
    have hxc : OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a) (.var ()) (.app .c []) :=
      .trans (.symm hgx) hgc
    have hhx : OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a)
        (.app .h [.var ()]) (.app .h [.app .c []]) :=
      .cong (d := cexOpenDeclH) (Or.inr (Or.inr (Or.inr rfl))) (pre := []) (post := [])
        (.cons (.var (le_refl _)) .nil)
        (.cons (RawTerm.HasSort.app (d := cexOpenDeclC) (Or.inl rfl) .nil (le_refl _)) .nil) hxc
    have hhc : OSEqProvable cexOpenTheory (fun _ : Unit ↦ .a)
        (.app .h [.app .c []]) (.app .t []) := by
      have h := OSEqProvable.instEq (T := cexOpenTheory) (varSort := fun _ : Unit ↦ .a)
        (eq := cexOpenEq3) (Or.inr (Or.inr rfl)) (fun _ ↦ .var ()) (fun _ ↦ .var (le_refl _))
      simpa only [cexOpenEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil] using h
    exact .trans hhx hhc
  · intro hms
    exact hNotFol ((trMemberships_conservative cexOpenTheory cexOpenSig_strictlySensible
      cexSort_hasKindTop _ _).1.mp hms)

/-! ### Counterexamples 2 & 3: Ground Theorem 1 & Theorem 2 without ground confluence -/

/-- Operator symbols for the non-confluent ground Theorem 1 and Theorem 2 counterexample:
`c₁, c₂ : → a` (ctors), `t : → d` (ctor), `g : a → b` (defined), `f : a → d` (defined). -/
public inductive CexGroundOp : Type where
  | c1
  | c2
  | t
  | g
  | f
  deriving DecidableEq

/-- `c1 : → a` (constructor). -/
public abbrev cexGDeclC1 : OpDecl CexSort CexGroundOp := ⟨.c1, [], .a⟩
/-- `c2 : → a` (constructor). -/
public abbrev cexGDeclC2 : OpDecl CexSort CexGroundOp := ⟨.c2, [], .a⟩
/-- `t : → d` (constructor). -/
public abbrev cexGDeclT : OpDecl CexSort CexGroundOp := ⟨.t, [], .d⟩
/-- `g : a → b` (defined). -/
public abbrev cexGDeclG : OpDecl CexSort CexGroundOp := ⟨.g, [.a], .b⟩
/-- `f : a → d` (defined). -/
public abbrev cexGDeclF : OpDecl CexSort CexGroundOp := ⟨.f, [.a], .d⟩

/-- Full signature of `cexGroundTheory`. -/
public abbrev cexGroundSig : OSSignature CexSort CexGroundOp where
  ops := {cexGDeclC1, cexGDeclC2, cexGDeclT, cexGDeclG, cexGDeclF}

/-- Constructor subsignature of `cexGroundTheory`. -/
public abbrev cexGroundCtors : OSSignature CexSort CexGroundOp where
  ops := {cexGDeclC1, cexGDeclC2, cexGDeclT}

/-- `cexGroundSig` is strictly sensible. -/
public theorem cexGroundSig_strictlySensible : cexGroundSig.StrictlySensible := by
  refine ⟨?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hcompat
    rcases hd₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases hd₂ with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hcompat.1 (by decide)
  · intro d hd
    refine ⟨d, hd, argCompatible_refl d, fun d' hd' hcompat ↦ ?_⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
      first | exact forall₂_le_refl _ | exact absurd hcompat.1 (by decide)

/-- Equation `g(x : a) = c1`. -/
@[expose]
public def cexGEq1 : OSEquation CexSort CexGroundOp Unit cexGroundSig where
  varSort _ := .a
  lhs := .app .g [.var ()]
  rhs := .app .c1 []
  lhsSort := .b
  rhsSort := .a
  lhs_hasSort := RawTerm.HasSort.app (d := cexGDeclG) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (.cons (.var (le_refl _)) .nil) (le_refl _)
  rhs_hasSort := RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)
  sameKind := sameKind_of_ge (by trivial : CexSort.a ≤ .b)

/-- Equation `g(x : a) = c2`. -/
@[expose]
public def cexGEq2 : OSEquation CexSort CexGroundOp Unit cexGroundSig where
  varSort _ := .a
  lhs := .app .g [.var ()]
  rhs := .app .c2 []
  lhsSort := .b
  rhsSort := .a
  lhs_hasSort := RawTerm.HasSort.app (d := cexGDeclG) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (.cons (.var (le_refl _)) .nil) (le_refl _)
  rhs_hasSort := RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _)
  sameKind := sameKind_of_ge (by trivial : CexSort.a ≤ .b)

/-- Equation `f(c1) = t`. -/
@[expose]
public def cexGEq3 : OSEquation CexSort CexGroundOp Unit cexGroundSig where
  varSort _ := .a
  lhs := .app .f [.app .c1 []]
  rhs := .app .t []
  lhsSort := .d
  rhsSort := .d
  lhs_hasSort := RawTerm.HasSort.app (d := cexGDeclF) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (.cons (RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)) .nil) (le_refl _)
  rhs_hasSort :=
    RawTerm.HasSort.app (d := cexGDeclT) (Or.inr (Or.inr (Or.inl rfl))) .nil (le_refl _)
  sameKind := sameKind_refl CexSort.d

/-- Non-confluent strictly sensible, sort-decreasing, operationally terminating, sufficiently
complete theory refuting BOTH ground Theorem 1 and Theorem 2 without ground confluence / cast
injectivity. -/
public abbrev cexGroundTheory : OSTheory CexSort CexGroundOp Unit where
  sig := cexGroundSig
  ctors := cexGroundCtors
  ctors_sub := by
    intro d hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  attrs := ∅
  eqs := {cexGEq1, cexGEq2, cexGEq3}
  memberships := ∅

/-- `cexGroundTheory` is sort-decreasing. -/
public theorem cexGroundTheory_sortDecreasing : cexGroundTheory.IsSortDecreasing := by
  intro eq heq s hs
  rcases heq with rfl | rfl | rfl
  · generalize hEq : cexGEq1.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · cases hname
      · exact cexGEq1.rhs_hasSort.mono (le_trans (by trivial : CexSort.a ≤ .b) hcod)
      · cases hname
  · generalize hEq : cexGEq2.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · cases hname
      · exact cexGEq2.rhs_hasSort.mono (le_trans (by trivial : CexSort.a ≤ .b) hcod)
      · cases hname
  · generalize hEq : cexGEq3.lhs = u at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · cases hname
      · cases hname
      · cases hname
      · cases hname
      · exact cexGEq3.rhs_hasSort.mono hcod

private theorem cexGroundTheory_step_size_lt {varSort : Unit → CexSort}
    {t u : RawTerm CexGroundOp Unit}
    (hstep : RewriteStepE cexGroundTheory varSort t u) : u.size < t.size := by
  induction hstep with
  | @root eq heq θ _ =>
    rcases heq with rfl | rfl | rfl
    · simp only [cexGEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply, RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hpos := rawTerm_size_pos (θ ())
      omega
    · simp only [cexGEq2, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.subst_var_apply, RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hpos := rawTerm_size_pos (θ ())
      omega
    · simp only [cexGEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
        RawTerm.size_app, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  | @cong d _ pre post a a' _ _ _ ih =>
    rw [RawTerm.size_app, RawTerm.size_app]
    have hsum := rawTerm_size_list_lt_of_elem pre post a a' ih
    omega

/-- `cexGroundTheory` is operationally terminating. -/
public theorem cexGroundTheory_terminating : cexGroundTheory.IsOperationallyTerminating := by
  intro varSort
  exact Subrelation.wf (fun h ↦ cexGroundTheory_step_size_lt h)
    (InvImage.wf RawTerm.size Nat.lt_wfRel.wf)

private theorem cexGround_c1_eq_c2 :
    OSEqProvable cexGroundTheory Empty.elim (.app .c1 []) (.app .c2 []) := by
  have hc1 : (RawTerm.app (V := Empty) CexGroundOp.c1 []).HasSort cexGroundSig Empty.elim .a :=
    RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)
  have h1 : OSEqProvable cexGroundTheory Empty.elim (.app .g [.app .c1 []]) (.app .c1 []) := by
    have h := OSEqProvable.instEq (T := cexGroundTheory) (varSort := Empty.elim)
      (eq := cexGEq1) (Or.inl rfl) (fun _ ↦ .app .c1 []) (fun _ ↦ hc1)
    simpa only [cexGEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
      RawTerm.subst_var_apply] using h
  have h2 : OSEqProvable cexGroundTheory Empty.elim (.app .g [.app .c1 []]) (.app .c2 []) := by
    have h := OSEqProvable.instEq (T := cexGroundTheory) (varSort := Empty.elim)
      (eq := cexGEq2) (Or.inr (Or.inl rfl)) (fun _ ↦ .app .c1 []) (fun _ ↦ hc1)
    simpa only [cexGEq2, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
      RawTerm.subst_var_apply] using h
  exact .trans (.symm h1) h2

private theorem cexGround_fc2_eq_t :
    OSEqProvable cexGroundTheory Empty.elim (.app .f [.app .c2 []]) (.app .t []) := by
  have hc1 : (RawTerm.app (V := Empty) CexGroundOp.c1 []).HasSort cexGroundSig Empty.elim .a :=
    RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)
  have hc2 : (RawTerm.app (V := Empty) CexGroundOp.c2 []).HasSort cexGroundSig Empty.elim .a :=
    RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _)
  have hfc : OSEqProvable cexGroundTheory Empty.elim
      (.app .f [.app .c2 []]) (.app .f [.app .c1 []]) :=
    .cong (d := cexGDeclF) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (pre := []) (post := [])
      (.cons hc2 .nil) (.cons hc1 .nil) (.symm cexGround_c1_eq_c2)
  have hft : OSEqProvable cexGroundTheory Empty.elim (.app .f [.app .c1 []]) (.app .t []) := by
    have h := OSEqProvable.instEq (T := cexGroundTheory) (varSort := Empty.elim)
      (eq := cexGEq3) (Or.inr (Or.inr rfl)) (fun _ ↦ .app .c1 []) (fun _ ↦ hc1)
    simpa only [cexGEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil] using h
  exact .trans hfc hft

private theorem cexGround_a_cases (t : RawTerm CexGroundOp Empty)
    (ht : t.HasSort cexGroundSig Empty.elim .a) :
    t = .app .c1 [] ∨ t = .app .c2 [] := by
  cases ht with
  | var => exact Empty.elim ‹_›
  | @app d hd args hargs _ hcod =>
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · cases hargs; exact Or.inl rfl
    · cases hargs; exact Or.inr rfl
    · exact False.elim hcod
    · exact False.elim hcod
    · exact False.elim hcod

/-- `cexGroundTheory` is sufficiently complete (every ground term of sort `a`/`b` equals `c1` or
`c2`, and every ground term of sort `d` — including `f(c2)` — equals `t` in `ℰ`). -/
public theorem cexGroundTheory_sufficientlyComplete : cexGroundTheory.IsSufficientlyComplete := by
  intro s t ht
  cases s with
  | a =>
    rcases cexGround_a_cases t ht with rfl | rfl
    · exact ⟨.app .c1 [],
        RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _), .refl ht⟩
    · exact ⟨.app .c2 [],
        RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _), .refl ht⟩
  | b =>
    cases ht with
    | var => exact Empty.elim ‹_›
    | @app d hd args hargs _ hcod =>
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · cases hargs
        exact ⟨.app .c1 [],
          RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (by trivial : CexSort.a ≤ .b),
          .refl (RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil
            (by trivial : CexSort.a ≤ .b))⟩
      · cases hargs
        exact ⟨.app .c2 [],
          RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil
            (by trivial : CexSort.a ≤ .b),
          .refl (RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil
            (by trivial : CexSort.a ≤ .b))⟩
      · exact False.elim hcod
      · cases hargs with
        | cons hu hnil =>
          cases hnil
          refine ⟨.app .c1 [],
            RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil
              (by trivial : CexSort.a ≤ .b), ?_⟩
          have h := OSEqProvable.instEq (T := cexGroundTheory) (varSort := Empty.elim)
            (eq := cexGEq1) (Or.inl rfl) (fun _ ↦ _) (fun _ ↦ hu)
          simpa only [cexGEq1, RawTerm.subst_app_apply, List.map_cons, List.map_nil,
            RawTerm.subst_var_apply] using h
      · exact False.elim hcod
  | d =>
    refine ⟨.app .t [],
      RawTerm.HasSort.app (d := cexGDeclT) (Or.inr (Or.inr rfl)) .nil (le_refl _), ?_⟩
    cases ht with
    | var => exact Empty.elim ‹_›
    | @app d hd args hargs _ hcod =>
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact False.elim hcod
      · exact False.elim hcod
      · cases hargs
        exact .refl (RawTerm.HasSort.app (d := cexGDeclT) (Or.inr (Or.inr (Or.inl rfl))) .nil
          (le_refl _))
      · exact False.elim hcod
      · cases hargs with
        | cons hu hnil =>
          cases hnil
          rcases cexGround_a_cases _ hu with rfl | rfl
          · have h := OSEqProvable.instEq (T := cexGroundTheory) (varSort := Empty.elim)
              (eq := cexGEq3) (Or.inr (Or.inr rfl)) (fun _ ↦ .app .c1 []) (fun _ ↦ hu)
            simpa only [cexGEq3, RawTerm.subst_app_apply, List.map_cons, List.map_nil] using h
          · exact cexGround_fc2_eq_t

private noncomputable abbrev cexGroundModel :
    MSAlgebra (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop) where
  carrier := cexOpenCarrier
  evalFunc sym args := match sym with
    | .op d _ =>
      match d with
      | ⟨.c1, [], .a⟩ => (false : Bool)
      | ⟨.c2, [], .a⟩ => (true : Bool)
      | ⟨.t, [], .d⟩ => (false : Bool)
      | ⟨.g, [.a], .b⟩ => ()
      | ⟨.f, [.a], .d⟩ => (args ⟨0, Nat.zero_lt_succ 0⟩ : Bool)
      | ⟨_, _, .a⟩ => false
      | ⟨_, _, .b⟩ => ()
      | ⟨_, _, .d⟩ => false
    | .cast _ dst _ =>
      match dst with
      | .a => false
      | .b => ()
      | .d => false
  evalPred _ _ := True

private theorem cexGround_maxRep_eq {d : OpDecl CexSort CexGroundOp} (hd : d ∈ cexGroundSig.ops) :
    cexGroundSig.maxRep cexGroundSig_strictlySensible hd = d :=
  cexGroundSig.maxRep_of_isMaxRep cexGroundSig_strictlySensible
    ⟨hd, fun d' hd' hc ↦ by
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
        first | exact forall₂_le_refl _ | exact absurd hc.1 (by decide)⟩

private theorem cexGroundModel_eval_c1 {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexGroundModel.carrier (varSort x))
    (hc : (RawTerm.app CexGroundOp.c1 []).HasSort cexGroundSig varSort .a) :
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hc).eval
      cexGroundModel ρ = (false : Bool) := by
  have hd : cexGDeclC1 ∈ cexGroundSig.ops := Or.inl rfl
  rw [trTermAt_proof_irrel _ _ _ hc (RawTerm.HasSort.app (d := cexGDeclC1) hd .nil (le_refl _)),
    trTermAt_app cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
      hd .nil (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexGroundOp) (hf : cexGroundSig.IsMaxRep f)
      (hfeq : f = cexGDeclC1) (hle : f.cod ≤ .a)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexGroundModel ρ =
        (false : Bool) := by
    intro f hf hfeq hle args; subst hfeq
    simp only [cexGDeclC1, castChain_refl, MSTerm.eval_app]
  exact haux _ _ (cexGround_maxRep_eq hd) _ _

private theorem cexGroundModel_eval_c2 {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexGroundModel.carrier (varSort x))
    (hc : (RawTerm.app CexGroundOp.c2 []).HasSort cexGroundSig varSort .a) :
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hc).eval
      cexGroundModel ρ = (true : Bool) := by
  have hd : cexGDeclC2 ∈ cexGroundSig.ops := Or.inr (Or.inl rfl)
  rw [trTermAt_proof_irrel _ _ _ hc (RawTerm.HasSort.app (d := cexGDeclC2) hd .nil (le_refl _)),
    trTermAt_app cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
      hd .nil (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexGroundOp) (hf : cexGroundSig.IsMaxRep f)
      (hfeq : f = cexGDeclC2) (hle : f.cod ≤ .a)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexGroundModel ρ =
        (true : Bool) := by
    intro f hf hfeq hle args; subst hfeq
    simp only [cexGDeclC2, castChain_refl, MSTerm.eval_app]
  exact haux _ _ (cexGround_maxRep_eq hd) _ _

private theorem cexGroundModel_eval_t {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexGroundModel.carrier (varSort x))
    (ht : (RawTerm.app CexGroundOp.t []).HasSort cexGroundSig varSort .d) :
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ht).eval
      cexGroundModel ρ = (false : Bool) := by
  have hd : cexGDeclT ∈ cexGroundSig.ops := Or.inr (Or.inr (Or.inl rfl))
  rw [trTermAt_proof_irrel _ _ _ ht (RawTerm.HasSort.app (d := cexGDeclT) hd .nil (le_refl _)),
    trTermAt_app cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
      hd .nil (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexGroundOp) (hf : cexGroundSig.IsMaxRep f)
      (hfeq : f = cexGDeclT) (hle : f.cod ≤ .d)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      (castChain hle (MSTerm.app (AthenaSym.op f hf) args)).eval cexGroundModel ρ =
        (false : Bool) := by
    intro f hf hfeq hle args; subst hfeq
    simp only [cexGDeclT, castChain_refl, MSTerm.eval_app]
  exact haux _ _ (cexGround_maxRep_eq hd) _ _

private theorem cexGroundModel_eval_f {W : Type*} {varSort : W → CexSort}
    (ρ : ∀ x : W, cexGroundModel.carrier (varSort x)) {a : RawTerm CexGroundOp W}
    (ha : a.HasSort cexGroundSig varSort .a)
    (hf : (RawTerm.app CexGroundOp.f [a]).HasSort cexGroundSig varSort .d) :
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hf).eval
      cexGroundModel ρ =
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ha).eval
      cexGroundModel ρ := by
  have hd : cexGDeclF ∈ cexGroundSig.ops := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hmax := cexGround_maxRep_eq hd
  rw [trTermAt_proof_irrel _ _ _ hf
      (RawTerm.HasSort.app (d := cexGDeclF) hd (.cons ha .nil) (le_refl _)),
    trTermAt_app cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
      hd (.cons ha .nil) (le_refl _)]
  have haux : ∀ (f : OpDecl CexSort CexGroundOp) (hf' : cexGroundSig.IsMaxRep f)
      (hfeq : f = cexGDeclF) (hle : f.cod ≤ .d)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          varSort (f.dom[i])),
      HEq (args ⟨0, by simp [hfeq, cexGDeclF]⟩)
        (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ha) →
      (castChain hle (MSTerm.app (AthenaSym.op f hf') args)).eval cexGroundModel ρ =
        (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ha).eval
          cexGroundModel ρ := by
    intro f hf' hfeq hle args harg; subst hfeq
    simp only [cexGDeclF, castChain_refl, MSTerm.eval_app]
    rw [eq_of_heq harg]
  apply haux _ _ hmax
  have hdom0 : (cexGroundSig.maxRep cexGroundSig_strictlySensible hd).dom[0]'(by
      simp [hmax, cexGDeclF]) = .a := by simp [hmax, cexGDeclF]
  have hcast : ∀ {s' : CexSort} (hs' : s' = .a) (ha' : a.HasSort cexGroundSig varSort s'),
      HEq (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ha')
        (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ha) := by
    intro s' hs' ha'; subst hs'; exact HEq.rfl
  exact hcast hdom0 _

private theorem cexGroundModel_satisfies :
    cexGroundModel.SatisfiesTheory
      (trAxioms cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop) := by
  intro ax hax
  rcases hax with ⟨eq, heq, rfl⟩ | hmem
  · refine MSEquation.realize_toOpenAxiom_of_eq _ eq fun ρ ↦ ?_
    rcases heq with (hCore | hAttr) | hFunc
    · rcases hCore with ⟨s₁, s₂, s₃, h₁₂, h₂₃, _⟩
      exact False.elim (cexSort_no_strict_chain s₁ s₂ s₃ h₁₂ h₂₃)
    · rcases hAttr with ⟨_, _, _, _, _, ha, _⟩ | ⟨_, _, _, _, _, ha, _⟩ |
          ⟨_, _, _, _, _, _, _, ha, _⟩ <;> exact False.elim ha
    · rcases hFunc with ⟨oseq, hoseq, rfl⟩
      rcases hoseq with rfl | rfl | rfl
      · have htarget : eqTargetSort cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq1 = .b := by
          rw [eqTargetSort_of_sortDecreasing cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq1 (cexGroundTheory_sortDecreasing _ (Or.inl rfl))]
          exact RawTerm.leastSort_app _ (d := cexGDeclG) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (.cons (.var (le_refl _)) .nil) _
        have hsub : Subsingleton (cexGroundModel.carrier
            (eqTargetSort cexGroundSig_strictlySensible.stronglySensible
              cexSort_hasKindTop cexGEq1)) := by
          rw [htarget]; exact inferInstanceAs (Subsingleton Unit)
        exact Subsingleton.elim _ _
      · have htarget : eqTargetSort cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq2 = .b := by
          rw [eqTargetSort_of_sortDecreasing cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq2 (cexGroundTheory_sortDecreasing _ (Or.inr (Or.inl rfl)))]
          exact RawTerm.leastSort_app _ (d := cexGDeclG) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (.cons (.var (le_refl _)) .nil) _
        have hsub : Subsingleton (cexGroundModel.carrier
            (eqTargetSort cexGroundSig_strictlySensible.stronglySensible
              cexSort_hasKindTop cexGEq2)) := by
          rw [htarget]; exact inferInstanceAs (Subsingleton Unit)
        exact Subsingleton.elim _ _
      · have htarget : eqTargetSort cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq3 = .d := by
          rw [eqTargetSort_of_sortDecreasing cexGroundSig_strictlySensible.stronglySensible
            cexSort_hasKindTop cexGEq3 (cexGroundTheory_sortDecreasing _ (Or.inr (Or.inr rfl)))]
          exact RawTerm.leastSort_app _ (d := cexGDeclF) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            (.cons (RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)) .nil) _
        rw [liftAthenaTerm_eval, liftAthenaTerm_eval]
        have haux : ∀ {s : CexSort} (hs : s = .d)
            (hl : (RawTerm.app (V := Unit) CexGroundOp.f [.app .c1 []]).HasSort
              cexGroundSig (fun _ ↦ CexSort.a) s)
            (hr : (RawTerm.app (V := Unit) CexGroundOp.t []).HasSort
              cexGroundSig (fun _ ↦ CexSort.a) s)
            (ρ' : ∀ _ : Unit, cexGroundModel.carrier CexSort.a),
            (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hl).eval
              cexGroundModel ρ' =
            (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hr).eval
              cexGroundModel ρ' := by
          intro s hs hl hr ρ'
          subst hs
          have hc1 : (RawTerm.app (V := Unit) CexGroundOp.c1 []).HasSort
              cexGroundSig (fun _ ↦ CexSort.a) .a :=
            RawTerm.HasSort.app (d := cexGDeclC1) (Or.inl rfl) .nil (le_refl _)
          rw [cexGroundModel_eval_f _ hc1 hl, cexGroundModel_eval_c1 _ hc1,
            cexGroundModel_eval_t _ hr]
        exact haux htarget _ _ (fun v ↦ ρ (Sum.inl v))
  · rcases hmem with ⟨_, hm, _⟩
    exact False.elim hm

private theorem cexGroundModel_eval_fc2_ne_t
    (hfc2 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
      cexGroundSig Empty.elim .d)
    (ht : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim .d) :
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hfc2).eval
      cexGroundModel (fun x : Empty ↦ x.elim) ≠
    (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ht).eval
      cexGroundModel (fun x : Empty ↦ x.elim) := by
  have hc2 : (RawTerm.app (V := Empty) CexGroundOp.c2 []).HasSort cexGroundSig Empty.elim .a :=
    RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _)
  rw [cexGroundModel_eval_f _ hc2 hfc2, cexGroundModel_eval_c2 _ hc2, cexGroundModel_eval_t _ ht]
  exact Bool.noConfusion

/-- **Public Counterexample 2 (Ground Theorem `theo:correquality` without ground confluence)**:
`cexGroundTheory` is strictly sensible, sort-decreasing, operationally terminating, and
sufficiently complete, yet the ground terms `f(c2)` and `t` satisfy `f(c2) =_ℰ t` while
`¬ (tr_T^d(f(c2)) =_β tr_T^d(t))`. -/
public theorem counterexample_equationalProvability_ground_no_confluence :
    cexGroundTheory.sig.StrictlySensible ∧
    cexGroundTheory.IsSortDecreasing ∧
    cexGroundTheory.IsOperationallyTerminating ∧
    cexGroundTheory.IsSufficientlyComplete ∧
    ∃ (hfc2 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
        cexGroundSig Empty.elim .d)
      (ht : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim .d),
      OSEqProvable cexGroundTheory Empty.elim (.app .f [.app .c2 []]) (.app .t []) ∧
      ¬ MSEqProvable (trEqs cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          Empty.elim
          (trTermKind cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop hfc2)
          (trTermKind cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ht) := by
  refine ⟨cexGroundSig_strictlySensible, cexGroundTheory_sortDecreasing,
    cexGroundTheory_terminating, cexGroundTheory_sufficientlyComplete, ?_⟩
  have hfc2 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
      cexGroundSig Empty.elim .d :=
    RawTerm.HasSort.app (d := cexGDeclF) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (.cons (RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _)) .nil)
      (le_refl _)
  have ht : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim .d :=
    RawTerm.HasSort.app (d := cexGDeclT) (Or.inr (Or.inr (Or.inl rfl))) .nil (le_refl _)
  refine ⟨hfc2, ht, cexGround_fc2_eq_t, ?_⟩
  intro hms
  have hfol := (trMemberships_conservative cexGroundTheory cexGroundSig_strictlySensible
    cexSort_hasKindTop _ _).1.mp hms
  have hsat := MSFOLProvable.sound hfol cexGroundModel cexGroundModel_satisfies
    (fun x : Empty ↦ x.elim)
  simp only [MSBoundedFormula.realize_equal] at hsat
  rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at hsat
  have hCast : ∀ {k : CexSort} (hk : k = .d)
      (h1 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
        cexGroundSig Empty.elim k)
      (h2 : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim k),
      (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop h1).eval
        cexGroundModel (fun x : Empty ↦ x.elim) =
      (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop h2).eval
        cexGroundModel (fun x : Empty ↦ x.elim) → False := by
    intro k hk h1 h2 heq
    subst hk
    exact cexGroundModel_eval_fc2_ne_t h1 h2 heq
  exact hCast cexSort_kindTop_d _ _ hsat

/-- **Public Counterexample 3 (Theorem `theo:soundness_induction` without ground confluence or
cast injectivity)**: on `cexGroundTheory` (strictly sensible, sort-decreasing, operationally
terminating, sufficiently complete), the single constructor for kind `d` is `t : → d`. For
`P(y) := (y = tr_T(t))`, `trInductionMethod` checks the sole obligation `tr_T(t) = tr_T(t)` and
concludes `∀ y : d, P(y)`, yet `P(tr_T(f(c2)))` is NOT provable in `β`. -/
public theorem counterexample_soundness_induction_no_confluence :
    cexGroundTheory.sig.StrictlySensible ∧
    cexGroundTheory.IsSortDecreasing ∧
    cexGroundTheory.IsOperationallyTerminating ∧
    cexGroundTheory.IsSufficientlyComplete ∧
    ∃ (P : MSUnaryPred
        (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
        (kindTop cexSort_hasKindTop .d))
      (obligations : List (MSSentence
        (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)))
      (hfc2 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
        cexGroundSig Empty.elim .d),
      CoversEffectiveCtors cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
        (· ∈ ctorSorts cexGroundTheory .d) (fun _ h ↦ h.2) P obligations ∧
      trInductionMethod cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
        (MSFOLProvable (trAxioms cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
          Empty.elim)
        obligations P = .concluded (.all (kindTop cexSort_hasKindTop .d) P) ∧
      ¬ MSFOLProvable
          (trAxioms cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop) Empty.elim
          (P.applyTerm (trTermKind cexGroundTheory cexGroundSig_strictlySensible
            cexSort_hasKindTop hfc2)) := by
  refine ⟨cexGroundSig_strictlySensible, cexGroundTheory_sortDecreasing,
    cexGroundTheory_terminating, cexGroundTheory_sufficientlyComplete, ?_⟩
  have ht : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim .d :=
    RawTerm.HasSort.app (d := cexGDeclT) (Or.inr (Or.inr (Or.inl rfl))) .nil (le_refl _)
  have hfc2 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
      cexGroundSig Empty.elim .d :=
    RawTerm.HasSort.app (d := cexGDeclF) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (.cons (RawTerm.HasSort.app (d := cexGDeclC2) (Or.inr (Or.inl rfl)) .nil (le_refl _)) .nil)
      (le_refl _)
  let tTr := trTermKind cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop ht
  let P : MSUnaryPred
      (trSig cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop)
      (kindTop cexSort_hasKindTop .d) :=
    .equal
      (MSTerm.var (varSort := ctxSort Empty.elim [kindTop cexSort_hasKindTop .d])
        (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩))
      (tTr.liftToCtx (ctx := [kindTop cexSort_hasKindTop .d]))
  have hCtorT : cexGDeclT.cod ∈ ctorSorts cexGroundTheory .d :=
    ⟨⟨cexGDeclT, Or.inr (Or.inr rfl), rfl⟩, sameKind_refl CexSort.d⟩
  let ecT : EffectiveCtor cexGroundTheory .d := .ctor cexGDeclT (Or.inr (Or.inr rfl)) hCtorT
  let obligations := [indObligationLiteral cexGroundTheory cexGroundSig_strictlySensible
    cexSort_hasKindTop P ecT]
  refine ⟨P, obligations, hfc2, ?_, ?_, ?_⟩
  · intro ec
    cases ec with
    | ctor c hc hcod =>
      rcases hc with rfl | rfl | rfl
      · exact CexSort.noConfusion ((cexSort_sameKind_d hcod.2).mpr rfl)
      · exact CexSort.noConfusion ((cexSort_sameKind_d hcod.2).mpr rfl)
      · simp only [obligations, List.mem_singleton]
        rfl
    | cast src dst _ hdst hlt =>
      have hd : dst = .d := (cexSort_sameKind_d hdst.2).mpr rfl
      subst hd
      have h1 : src ≤ .d ∧ ¬ .d ≤ src := lt_iff_le_not_ge.mp hlt
      cases src <;> simp_all [LE.le, CexSort.le]
  · rw [trInductionMethod_eq_concluded_iff]
    intro o ho
    simp only [obligations, List.mem_singleton] at ho
    subst ho
    have hdom : cexGDeclT.dom = [] := rfl
    have hEqO : indObligationLiteral cexGroundTheory cexGroundSig_strictlySensible
        cexSort_hasKindTop P ecT =
        P.applyTerm (effectiveCtorConstTerm cexGroundTheory cexGroundSig_strictlySensible
          cexSort_hasKindTop cexGDeclT (Or.inr (Or.inr rfl)) hCtorT hdom) :=
      indObligation_ctor_nil cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop
        (· ∈ ctorSorts cexGroundTheory .d) (fun _ h ↦ h.2) P cexGDeclT
        (Or.inr (Or.inr rfl)) hCtorT hdom
    rw [hEqO]
    have hConstEq : effectiveCtorConstTerm cexGroundTheory cexGroundSig_strictlySensible
        cexSort_hasKindTop cexGDeclT (Or.inr (Or.inr rfl)) hCtorT hdom = tTr :=
      effectiveCtorConstTerm_eq_trTermAt cexGroundTheory cexGroundSig_strictlySensible
        cexSort_hasKindTop cexGDeclT (Or.inr (Or.inr rfl)) hCtorT hdom _
    rw [hConstEq]
    have hApplyEq : P.applyTerm tTr = .equal tTr.toNilCtx tTr.toNilCtx :=
      MSUnaryPred.applyTerm_equal_var_lift tTr tTr
    rw [hApplyEq]
    exact .eqRefl tTr
  · intro hprov
    have hsat := MSFOLProvable.sound hprov cexGroundModel cexGroundModel_satisfies
      (fun x : Empty ↦ x.elim)
    rw [MSUnaryPred.realize_applyTerm] at hsat
    simp only [P, MSBoundedFormula.realize_equal] at hsat
    rw [MSTerm.eval_var, MSTerm.eval_liftToCtx] at hsat
    have hCast : ∀ {k : CexSort} (hk : k = .d)
        (h1 : (RawTerm.app (V := Empty) CexGroundOp.f [.app .c2 []]).HasSort
          cexGroundSig Empty.elim k)
        (h2 : (RawTerm.app (V := Empty) CexGroundOp.t []).HasSort cexGroundSig Empty.elim k),
        (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop h1).eval
          cexGroundModel (fun x : Empty ↦ x.elim) =
        (trTermAt cexGroundTheory cexGroundSig_strictlySensible cexSort_hasKindTop h2).eval
          cexGroundModel (fun x : Empty ↦ x.elim) → False := by
      intro k hk h1 h2 heq
      subst hk
      exact cexGroundModel_eval_fc2_ne_t h1 h2 heq
    exact hCast cexSort_kindTop_d _ _ hsat

/-! ### Counterexample 4: Necessity of `HasKindTop` on a connected component -/

/-- Three-sort inverted-V poset `{ bot < left, bot < right }` with no top sort. -/
public inductive InvertedVSort : Type where
  | bot
  | left
  | right
  deriving DecidableEq

/-- Subsort relation on `InvertedVSort`: reflexive closure of `bot < left` and `bot < right`. -/
@[expose]
public def InvertedVSort.le : InvertedVSort → InvertedVSort → Prop
  | .bot, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

/-- `PartialOrder` instance on `InvertedVSort`. -/
public instance instPartialOrderInvertedVSort : PartialOrder InvertedVSort where
  le := InvertedVSort.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [InvertedVSort.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [InvertedVSort.le]

/-- **Public Counterexample 4 (Necessity of `HasKindTop`, `main.tex:1104-1106`)**:
in the inverted-V poset `{ bot < left, bot < right }`, `left` and `right` lie in the same
connected component (`SameKind .left .right`), yet the poset does NOT satisfy `HasKindTop`. -/
public theorem counterexample_nonTopSorted_component :
    SameKind InvertedVSort.left InvertedVSort.right ∧ ¬ HasKindTop InvertedVSort := by
  refine ⟨sameKind_trans (sameKind_of_ge (by trivial : InvertedVSort.bot ≤ .left))
      (sameKind_of_le (by trivial : InvertedVSort.bot ≤ .right)), ?_⟩
  intro hTop
  obtain ⟨k, _, hmax⟩ := hTop .left
  have hL : InvertedVSort.left ≤ k := hmax .left (sameKind_refl InvertedVSort.left)
  have hR : InvertedVSort.right ≤ k :=
    hmax .right (sameKind_trans (sameKind_of_ge (by trivial : InvertedVSort.bot ≤ .left))
      (sameKind_of_le (by trivial : InvertedVSort.bot ≤ .right)))
  cases k <;> simp_all [LE.le, InvertedVSort.le]

end

end Papers.arxiv_2604_19475
