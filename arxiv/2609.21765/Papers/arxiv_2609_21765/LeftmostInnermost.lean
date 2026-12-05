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

public import Papers.arxiv_2609_21765.Terms

/-!
# Weak Normal Forms and Leftmost-Innermost Reduction

Formalizes Section 1.2 (syntactic weak normal forms $\mathcal{N}_{\mathcal{B}}$,
leftmost-innermost reduction $\to_{\mathrm{li}}$, and determinism/totality) of Takuma Imamura,
*Bluebirds and mockingbirds cannot produce a fixed-point combinator* (`arXiv:2609.21765`).

## Main declarations

- `isHeadRedex`, `isSyntaxNormal`, `isSyntaxNormal_eq_true_iff`: computable characterization of
  weak normal forms $\mathcal{N}_{\mathcal{B}}$.
- `LeftmostInnermost`, `LeftmostInnermost.to_weakRed`, `LeftmostInnermost.deterministic`:
  leftmost-innermost reduction ($\to_{\mathrm{li}}$), inclusion into weak reduction, and
  uniqueness.
- `rootContract`, `liStep`, `liStep_eq_some_iff`, `liStep_eq_none_iff`,
  `existsUnique_leftmostInnermost_of_not_isNormalForm`: computable leftmost-innermost step
  function and existence/uniqueness for non-normal terms.

## Source correspondence

- `main.tex` (Section 1.2,
  lines 205--225):
  `isSyntaxNormal_eq_true_iff`, `LeftmostInnermost`, `LeftmostInnermost.deterministic`, `liStep`,
  `existsUnique_leftmostInnermost_of_not_isNormalForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe u v

section NormalFormsAndLeftmostInnermost

/-- Boolean check for whether a term over $\mathcal{C}$ is a head redex. -/
def isHeadRedex {V : Type v} : CombTerm CombConst V → Bool
  | .app (.app (.app (.const .B) _) _) _ => true
  | .app (.app (.app (.const .C) _) _) _ => true
  | .app (.const .I) _ => true
  | .app (.const .M) _ => true
  | .app (.app (.const .W) _) _ => true
  | _ => false

/-- Definitional expansion of `isHeadRedex`. -/
lemma isHeadRedex_def {V : Type v} (t : CombTerm CombConst V) :
    isHeadRedex t = match t with
      | .app (.app (.app (.const .B) _) _) _ => true
      | .app (.app (.app (.const .C) _) _) _ => true
      | .app (.const .I) _ => true
      | .app (.const .M) _ => true
      | .app (.app (.const .W) _) _ => true
      | _ => false := by
  cases t with
  | const _ | var _ => rfl
  | app a b =>
    cases a with
    | const _ | var _ => rfl
    | app c d =>
      cases c with
      | const _ | var _ => rfl
      | app e f => cases e <;> rfl

@[simp]
lemma isHeadRedex_const {V : Type v} (c : CombConst) :
    isHeadRedex (CombTerm.const c : CombTerm CombConst V) = false := by
  rw [isHeadRedex_def]

@[simp]
lemma isHeadRedex_var {V : Type v} (x : V) :
    isHeadRedex (CombTerm.var x : CombTerm CombConst V) = false := by
  rw [isHeadRedex_def]

private lemma contraction_isHeadRedex {V : Type v} {u v : CombTerm CombConst V}
    (h : Contraction u v) : isHeadRedex u = true := by
  cases h <;> rfl

private lemma exists_contraction_of_isHeadRedex {ℬ : Set CombConst} {V : Type v}
    {u : CombTerm ↥ℬ V} (h : isHeadRedex (u.mapConst Subtype.val) = true) :
    ∃ v : CombTerm ↥ℬ V, Contraction (u.mapConst Subtype.val) (v.mapConst Subtype.val) := by
  cases u with
  | const _ | var _ => simp at h
  | app a b =>
    cases a with
    | const c =>
      rcases c with ⟨c, hc⟩
      cases c with
      | I => exact ⟨b, by simpa using Contraction.i _⟩
      | M => exact ⟨b.app b, by simpa using Contraction.m _⟩
      | B | C | W => simp [isHeadRedex_def] at h
    | var _ => simp [isHeadRedex_def] at h
    | app a₁ a₂ =>
      cases a₁ with
      | const c =>
        rcases c with ⟨c, hc⟩
        cases c with
        | W => exact ⟨(a₂.app b).app b, by simpa using Contraction.w _ _⟩
        | B | C | I | M => simp [isHeadRedex_def] at h
      | var _ => simp [isHeadRedex_def] at h
      | app a₁₁ a₁₂ =>
        cases a₁₁ with
        | const c =>
          rcases c with ⟨c, hc⟩
          cases c with
          | B => exact ⟨a₁₂.app (a₂.app b), by simpa using Contraction.b _ _ _⟩
          | C => exact ⟨(a₁₂.app b).app a₂, by simpa using Contraction.c _ _ _⟩
          | I | M | W => simp [isHeadRedex_def] at h
        | var _ | app _ _ => simp [isHeadRedex_def] at h

/-- Computable syntactic check for weak normality of a term in `CombTerm C V`. -/
def isSyntaxNormal {C : Type u} {V : Type v} (toC : C → CombConst) : CombTerm C V → Bool
  | .const _ => true
  | .var _ => true
  | .app a b =>
    !(isHeadRedex (CombTerm.app (a.mapConst toC) (b.mapConst toC))) &&
      isSyntaxNormal toC a && isSyntaxNormal toC b

/-- Definitional expansion of `isSyntaxNormal`. -/
lemma isSyntaxNormal_def {C : Type u} {V : Type v} (toC : C → CombConst) (t : CombTerm C V) :
    isSyntaxNormal toC t = match t with
      | .const _ => true
      | .var _ => true
      | .app a b =>
        !(isHeadRedex (CombTerm.app (a.mapConst toC) (b.mapConst toC))) &&
          isSyntaxNormal toC a && isSyntaxNormal toC b := by
  cases t <;> rfl

@[simp]
lemma isSyntaxNormal_const {C : Type u} {V : Type v} (toC : C → CombConst) (c : C) :
    isSyntaxNormal toC (CombTerm.const c : CombTerm C V) = true := by
  rw [isSyntaxNormal_def]

@[simp]
lemma isSyntaxNormal_var {C : Type u} {V : Type v} (toC : C → CombConst) (x : V) :
    isSyntaxNormal toC (CombTerm.var x : CombTerm C V) = true := by
  rw [isSyntaxNormal_def]

@[simp]
lemma isSyntaxNormal_app_iff {C : Type u} {V : Type v} (toC : C → CombConst)
    (a b : CombTerm C V) :
    isSyntaxNormal toC (.app a b) = true ↔
      isHeadRedex (.app (a.mapConst toC) (b.mapConst toC)) = false ∧
        isSyntaxNormal toC a = true ∧ isSyntaxNormal toC b = true := by
  rw [isSyntaxNormal_def]
  dsimp only
  cases isHeadRedex (.app (a.mapConst toC) (b.mapConst toC)) <;>
    cases isSyntaxNormal toC a <;> cases isSyntaxNormal toC b <;> simp

/-- `isSyntaxNormal Subtype.val u = true` characterizes weak normal forms
`Relation.IsNormalForm (WeakRed ℬ) u`. -/
theorem isSyntaxNormal_eq_true_iff {ℬ : Set CombConst} {V : Type v} (u : CombTerm ↥ℬ V) :
    isSyntaxNormal Subtype.val u = true ↔ Relation.IsNormalForm (WeakRed ℬ) u := by
  constructor
  · intro hn v hv
    induction hv with
    | @root u₀ v₀ hc =>
      have hhead := contraction_isHeadRedex hc
      cases u₀ with
      | const _ | var _ => simp at hhead
      | app a b =>
        simp only [isSyntaxNormal_app_iff] at hn
        simp only [CombTerm.mapConst_app] at hhead
        rw [hhead] at hn
        cases hn.1
    | appLeft _ ih =>
      simp only [isSyntaxNormal_app_iff] at hn
      exact ih hn.2.1
    | appRight _ ih =>
      simp only [isSyntaxNormal_app_iff] at hn
      exact ih hn.2.2
  · intro hnf
    induction u with
    | const _ | var _ => simp
    | app a b iha ihb =>
      rw [isSyntaxNormal_app_iff]
      refine ⟨?_, iha ?_, ihb ?_⟩
      · cases hhr : isHeadRedex (.app (a.mapConst Subtype.val) (b.mapConst Subtype.val))
        · rfl
        · have hhr' : isHeadRedex ((CombTerm.app a b).mapConst Subtype.val) = true := by
            simpa only [CombTerm.mapConst_app] using hhr
          obtain ⟨v, hv⟩ := exists_contraction_of_isHeadRedex hhr'
          exact False.elim (hnf v (.root hv))
      · intro a' ha'
        exact hnf (.app a' b) (.appLeft ha')
      · intro b' hb'
        exact hnf (.app a b') (.appRight hb')

/-- Every constant term is weakly normal. -/
lemma isNormalForm_weakRed_const {ℬ : Set CombConst} {V : Type v} (c : ↥ℬ) :
    Relation.IsNormalForm (WeakRed ℬ) (CombTerm.const c : CombTerm ↥ℬ V) :=
  (isSyntaxNormal_eq_true_iff _).mp (isSyntaxNormal_const _ c)

/-- Every variable term is weakly normal. -/
lemma isNormalForm_weakRed_var {ℬ : Set CombConst} {V : Type v} (x : V) :
    Relation.IsNormalForm (WeakRed ℬ) (CombTerm.var x : CombTerm ↥ℬ V) :=
  (isSyntaxNormal_eq_true_iff _).mp (isSyntaxNormal_var _ x)

/-- If `.app a b` is weakly normal, then `a` is weakly normal. -/
lemma isNormalForm_weakRed_app_left {ℬ : Set CombConst} {V : Type v} {a b : CombTerm ↥ℬ V}
    (h : Relation.IsNormalForm (WeakRed ℬ) (.app a b)) :
    Relation.IsNormalForm (WeakRed ℬ) a := by
  rw [← isSyntaxNormal_eq_true_iff] at h ⊢
  exact ((isSyntaxNormal_app_iff Subtype.val a b).mp h).2.1

/-- If `.app a b` is weakly normal, then `b` is weakly normal. -/
lemma isNormalForm_weakRed_app_right {ℬ : Set CombConst} {V : Type v} {a b : CombTerm ↥ℬ V}
    (h : Relation.IsNormalForm (WeakRed ℬ) (.app a b)) :
    Relation.IsNormalForm (WeakRed ℬ) b := by
  rw [← isSyntaxNormal_eq_true_iff] at h ⊢
  exact ((isSyntaxNormal_app_iff Subtype.val a b).mp h).2.2

/-- A variable-headed application `(.var x).app t` is normal iff `t` is normal. -/
lemma isNormalForm_weakRed_var_app {ℬ : Set CombConst} {V : Type v} (x : V)
    (t : CombTerm ↥ℬ V) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.var x).app t) ↔
      Relation.IsNormalForm (WeakRed ℬ) t := by
  simp only [← isSyntaxNormal_eq_true_iff, isSyntaxNormal_app_iff, isSyntaxNormal_var, true_and,
    CombTerm.mapConst_var]
  have hhead : isHeadRedex (CombTerm.app (.var x) (t.mapConst Subtype.val)) = false := by
    rw [isHeadRedex_def]
  simp [hhead]

/-- Iterated application `(.var x)^r t` is normal iff `t` is normal. -/
lemma isNormalForm_weakRed_iterApp_var {ℬ : Set CombConst} {V : Type v} (x : V) (r : ℕ)
    (t : CombTerm ↥ℬ V) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.var x).iterApp r t) ↔
      Relation.IsNormalForm (WeakRed ℬ) t := by
  induction r with
  | zero => simp
  | succ r ih => simp only [CombTerm.iterApp_succ, isNormalForm_weakRed_var_app, ih]

/-- Normality is preserved and reflected by basis lifting. -/
lemma isNormalForm_weakRed_liftBasis_iff {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂)
    (t : CombTerm ↥ℬ₁ V) :
    Relation.IsNormalForm (WeakRed ℬ₂) (t.liftBasis h) ↔
      Relation.IsNormalForm (WeakRed ℬ₁) t := by
  simp only [← isSyntaxNormal_eq_true_iff]
  induction t with
  | const _ | var _ => simp
  | app a b iha ihb =>
    simp only [CombTerm.liftBasis_app, isSyntaxNormal_app_iff, CombTerm.mapConst_val_liftBasis,
      iha, ihb]

/-- Leftmost-innermost reduction $\to_{\mathrm{li}}$ on `CombTerm ↥ℬ V`. -/
inductive LeftmostInnermost (ℬ : Set CombConst) {V : Type v} :
    CombTerm ↥ℬ V → CombTerm ↥ℬ V → Prop
  /-- Innermost root contraction $uv \to_{\mathrm{li}} w$ when $u, v$ are normal. -/
  | root {u v w : CombTerm ↥ℬ V} :
      Relation.IsNormalForm (WeakRed ℬ) u →
      Relation.IsNormalForm (WeakRed ℬ) v →
      Contraction ((CombTerm.app u v).mapConst Subtype.val) (w.mapConst Subtype.val) →
      LeftmostInnermost ℬ (.app u v) w
  /-- Leftmost reduction into the left subterm $uv \to_{\mathrm{li}} u'v$. -/
  | appLeft {u u' v : CombTerm ↥ℬ V} :
      LeftmostInnermost ℬ u u' → LeftmostInnermost ℬ (.app u v) (.app u' v)
  /-- Reduction into the right subterm $uv \to_{\mathrm{li}} uv'$ when $u$ is normal. -/
  | appRight {u v v' : CombTerm ↥ℬ V} :
      Relation.IsNormalForm (WeakRed ℬ) u →
      LeftmostInnermost ℬ v v' →
      LeftmostInnermost ℬ (.app u v) (.app u v')

namespace LeftmostInnermost

/-- Every `LeftmostInnermost ℬ` step is a `WeakRed ℬ` step. -/
theorem to_weakRed {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : LeftmostInnermost ℬ u v) : WeakRed ℬ u v := by
  induction h with
  | root _ _ hc => exact .root hc
  | appLeft _ ih => exact .appLeft ih
  | appRight _ _ ih => exact .appRight ih

/-- Multi-step leftmost-innermost reduction implies multi-step weak reduction. -/
theorem to_reflTransGen_weakRed {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (LeftmostInnermost ℬ) u v) :
    Relation.ReflTransGen (WeakRed ℬ) u v :=
  h.lift id fun _ _ hr ↦ hr.to_weakRed

/-- No normal form can take a leftmost-innermost step. -/
theorem not_isNormalForm {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : LeftmostInnermost ℬ u v) : ¬ Relation.IsNormalForm (WeakRed ℬ) u :=
  fun hnf ↦ hnf v h.to_weakRed

/-- Leftmost-innermost reduction preserves $x$-freeness. -/
theorem xFree {ℬ : Set CombConst} {V : Type v} {x : V} {u v : CombTerm ↥ℬ V}
    (h : LeftmostInnermost ℬ u v) (hx : u.XFree x) : v.XFree x :=
  h.to_weakRed.xFree hx

/-- Multi-step leftmost-innermost reduction preserves $x$-freeness. -/
theorem reflTransGen_xFree {ℬ : Set CombConst} {V : Type v} {x : V} {u v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (LeftmostInnermost ℬ) u v) (hx : u.XFree x) : v.XFree x :=
  WeakRed.reflTransGen_xFree (to_reflTransGen_weakRed h) hx

/-- Leftmost-innermost reduction is deterministic: every term has at most one `→_li`-reduct. -/
theorem deterministic {ℬ : Set CombConst} {V : Type v} {u v₁ v₂ : CombTerm ↥ℬ V}
    (h₁ : LeftmostInnermost ℬ u v₁) (h₂ : LeftmostInnermost ℬ u v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | @root a b w₁ ha hb hc₁ =>
    cases h₂ with
    | root _ _ hc₂ =>
      apply CombTerm.mapConst_injective Subtype.val_injective
      have heq : w₁.mapConst Subtype.val = v₂.mapConst Subtype.val := by
        generalize hx : (CombTerm.app a b).mapConst Subtype.val = x at hc₁ hc₂
        generalize hy₁ : w₁.mapConst Subtype.val = y₁ at hc₁
        generalize hy₂ : v₂.mapConst Subtype.val = y₂ at hc₂
        cases hc₁ <;> cases hc₂ <;> rfl
      exact heq
    | appLeft hl => exact False.elim (hl.not_isNormalForm ha)
    | appRight _ hr => exact False.elim (hr.not_isNormalForm hb)
  | appLeft hl₁ ih =>
    cases h₂ with
    | root ha _ _ => exact False.elim (hl₁.not_isNormalForm ha)
    | appLeft hl₂ => exact congrArg (CombTerm.app · _) (ih hl₂)
    | appRight ha _ => exact False.elim (hl₁.not_isNormalForm ha)
  | appRight ha hr₁ ih =>
    cases h₂ with
    | root _ hb _ => exact False.elim (hr₁.not_isNormalForm hb)
    | appLeft hl₂ => exact False.elim (hl₂.not_isNormalForm ha)
    | appRight _ hr₂ => exact congrArg (CombTerm.app _) (ih hr₂)

/-- Multi-step leftmost-innermost reduction inside the left subterm. -/
theorem reflTransGen_appLeft {ℬ : Set CombConst} {V : Type v} {u u' v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (LeftmostInnermost ℬ) u u') :
    Relation.ReflTransGen (LeftmostInnermost ℬ) (.app u v) (.app u' v) :=
  h.lift (fun t ↦ CombTerm.app t v) fun _ _ hr ↦ appLeft hr

/-- Multi-step leftmost-innermost reduction inside the right subterm when the left subterm is
normal. -/
theorem reflTransGen_appRight {ℬ : Set CombConst} {V : Type v} {u v v' : CombTerm ↥ℬ V}
    (hu : Relation.IsNormalForm (WeakRed ℬ) u)
    (h : Relation.ReflTransGen (LeftmostInnermost ℬ) v v') :
    Relation.ReflTransGen (LeftmostInnermost ℬ) (.app u v) (.app u v') :=
  h.lift (fun t ↦ CombTerm.app u t) fun _ _ hr ↦ appRight hu hr

/-- Root $B$-step in `LeftmostInnermost ℬ` for normal arguments $a, b, c$. -/
lemma b {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    {a b c : CombTerm ↥ℬ V}
    (ha : Relation.IsNormalForm (WeakRed ℬ) a)
    (hb : Relation.IsNormalForm (WeakRed ℬ) b)
    (hc : Relation.IsNormalForm (WeakRed ℬ) c) :
    LeftmostInnermost ℬ (((CombTerm.bconst .B hB).app a |>.app b).app c) (a.app (b.app c)) := by
  refine .root ?_ hc (by simpa [CombTerm.bconst_def] using Contraction.b _ _ _)
  rw [← isSyntaxNormal_eq_true_iff] at ha hb ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_app,
    CombTerm.mapConst_const, isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ⟨by rw [isHeadRedex_def], ha⟩, hb⟩

/-- Root $I$-step in `LeftmostInnermost ℬ` for normal argument $a$. -/
lemma i {ℬ : Set CombConst} {V : Type v} (hI : CombConst.I ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    LeftmostInnermost ℬ ((CombTerm.bconst .I hI).app a) a := by
  rw [CombTerm.bconst_def]
  exact .root (isNormalForm_weakRed_const _) ha (by simpa using Contraction.i _)

/-- Root $M$-step in `LeftmostInnermost ℬ` for normal argument $a$. -/
lemma m {ℬ : Set CombConst} {V : Type v} (hM : CombConst.M ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    LeftmostInnermost ℬ ((CombTerm.bconst .M hM).app a) (a.app a) := by
  rw [CombTerm.bconst_def]
  exact .root (isNormalForm_weakRed_const _) ha (by simpa using Contraction.m _)

/-- Root $W$-step in `LeftmostInnermost ℬ` for normal arguments $a, b$. -/
lemma w {ℬ : Set CombConst} {V : Type v} (hW : CombConst.W ∈ ℬ)
    {a b : CombTerm ↥ℬ V}
    (ha : Relation.IsNormalForm (WeakRed ℬ) a)
    (hb : Relation.IsNormalForm (WeakRed ℬ) b) :
    LeftmostInnermost ℬ (((CombTerm.bconst .W hW).app a).app b) ((a.app b).app b) := by
  refine .root ?_ hb (by simpa [CombTerm.bconst_def] using Contraction.w _ _)
  rw [← isSyntaxNormal_eq_true_iff] at ha ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_const,
    isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ha⟩

/-- Leftmost-innermost reduction inside iterated variable application $x^r (-)$. -/
theorem iterApp_var {ℬ : Set CombConst} {V : Type v} (x : V) (r : ℕ)
    {u v : CombTerm ↥ℬ V} (h : LeftmostInnermost ℬ u v) :
    LeftmostInnermost ℬ ((CombTerm.var x).iterApp r u) ((CombTerm.var x).iterApp r v) := by
  induction r with
  | zero => simpa only [CombTerm.iterApp_zero] using h
  | succ r ih =>
    simpa only [CombTerm.iterApp_succ] using appRight (isNormalForm_weakRed_var x) ih

/-- Multi-step leftmost-innermost reduction inside $x^r (-)$. -/
theorem reflTransGen_iterApp_var {ℬ : Set CombConst} {V : Type v} (x : V) (r : ℕ)
    {u v : CombTerm ↥ℬ V} (h : Relation.ReflTransGen (LeftmostInnermost ℬ) u v) :
    Relation.ReflTransGen (LeftmostInnermost ℬ)
      ((CombTerm.var x).iterApp r u) ((CombTerm.var x).iterApp r v) :=
  h.lift ((CombTerm.var x).iterApp r) fun _ _ hr ↦ iterApp_var x r hr

/-- Leftmost-innermost reduction lifts along basis inclusion $\mathcal{B}_1 \subseteq
\mathcal{B}_2$. -/
theorem liftBasis {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (hsub : ℬ₁ ⊆ ℬ₂)
    {u v : CombTerm ↥ℬ₁ V} (h : LeftmostInnermost ℬ₁ u v) :
    LeftmostInnermost ℬ₂ (u.liftBasis hsub) (v.liftBasis hsub) := by
  induction h with
  | root ha hb hc =>
    simp only [CombTerm.liftBasis_app]
    refine .root ((isNormalForm_weakRed_liftBasis_iff hsub _).mpr ha)
      ((isNormalForm_weakRed_liftBasis_iff hsub _).mpr hb) ?_
    simpa only [CombTerm.mapConst_app, CombTerm.mapConst_val_liftBasis] using hc
  | appLeft _ ih =>
    simp only [CombTerm.liftBasis_app]
    exact .appLeft ih
  | appRight ha _ ih =>
    simp only [CombTerm.liftBasis_app]
    exact .appRight ((isNormalForm_weakRed_liftBasis_iff hsub _).mpr ha) ih

end LeftmostInnermost

/-- Computable root contraction step on `CombTerm ↥ℬ V`. -/
def rootContract {ℬ : Set CombConst} {V : Type v} :
    CombTerm ↥ℬ V → Option (CombTerm ↥ℬ V)
  | .app (.app (.app (.const ⟨.B, _⟩) u) v) w => some (u.app (v.app w))
  | .app (.app (.app (.const ⟨.C, _⟩) u) v) w => some ((u.app w).app v)
  | .app (.const ⟨.I, _⟩) u => some u
  | .app (.const ⟨.M, _⟩) u => some (u.app u)
  | .app (.app (.const ⟨.W, _⟩) u) v => some ((u.app v).app v)
  | _ => none

/-- Definitional expansion of `rootContract`. -/
lemma rootContract_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    rootContract t = match t with
      | .app (.app (.app (.const ⟨.B, _⟩) u) v) w => some (u.app (v.app w))
      | .app (.app (.app (.const ⟨.C, _⟩) u) v) w => some ((u.app w).app v)
      | .app (.const ⟨.I, _⟩) u => some u
      | .app (.const ⟨.M, _⟩) u => some (u.app u)
      | .app (.app (.const ⟨.W, _⟩) u) v => some ((u.app v).app v)
      | _ => none := by
  cases t with
  | const _ | var _ => rfl
  | app a b =>
    cases a with
    | const c => rcases c with ⟨c, _⟩; cases c <;> rfl
    | var _ => rfl
    | app c d =>
      cases c with
      | const c' => rcases c' with ⟨c', _⟩; cases c' <;> rfl
      | var _ => rfl
      | app e f =>
        cases e with
        | const c'' => rcases c'' with ⟨c'', _⟩; cases c'' <;> rfl
        | var _ | app _ _ => rfl

private lemma rootContract_eq_some_iff {ℬ : Set CombConst} {V : Type v}
    (u w : CombTerm ↥ℬ V) :
    rootContract u = some w ↔
      Contraction (u.mapConst Subtype.val) (w.mapConst Subtype.val) := by
  constructor
  · intro h
    cases u with
    | const _ | var _ => simp [rootContract] at h
    | app a b =>
      cases a with
      | const c =>
        rcases c with ⟨c, hc⟩
        cases c with
        | I =>
          simp only [rootContract, Option.some.injEq] at h
          subst h
          simpa only [CombTerm.mapConst_app, CombTerm.mapConst_const] using Contraction.i _
        | M =>
          simp only [rootContract, Option.some.injEq] at h
          subst h
          simpa only [CombTerm.mapConst_app, CombTerm.mapConst_const] using Contraction.m _
        | B | C | W => simp [rootContract] at h
      | var _ => simp [rootContract] at h
      | app a₁ a₂ =>
        cases a₁ with
        | const c =>
          rcases c with ⟨c, hc⟩
          cases c with
          | W =>
            simp only [rootContract, Option.some.injEq] at h
            subst h
            simpa only [CombTerm.mapConst_app, CombTerm.mapConst_const] using Contraction.w _ _
          | B | C | I | M => simp [rootContract] at h
        | var _ => simp [rootContract] at h
        | app a₁₁ a₁₂ =>
          cases a₁₁ with
          | const c =>
            rcases c with ⟨c, hc⟩
            cases c with
            | B =>
              simp only [rootContract, Option.some.injEq] at h
              subst h
              simpa only [CombTerm.mapConst_app, CombTerm.mapConst_const] using Contraction.b _ _ _
            | C =>
              simp only [rootContract, Option.some.injEq] at h
              subst h
              simpa only [CombTerm.mapConst_app, CombTerm.mapConst_const] using Contraction.c _ _ _
            | I | M | W => simp [rootContract] at h
          | var _ | app _ _ => simp [rootContract] at h
  · intro h
    generalize hy : w.mapConst Subtype.val = y at h
    cases u with
    | const _ | var _ => simp only [CombTerm.mapConst_const, CombTerm.mapConst_var] at h; cases h
    | app a b =>
      cases a with
      | const c =>
        rcases c with ⟨c, hc⟩
        cases c with
        | I =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
          cases h with | i =>
          have hw : w = b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst hw; rfl
        | M =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
          cases h with | m =>
          simp only [← CombTerm.mapConst_app] at hy
          have hw : w = b.app b := CombTerm.mapConst_injective Subtype.val_injective hy
          subst hw; rfl
        | B | C | W =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
      | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h
      | app a₁ a₂ =>
        cases a₁ with
        | const c =>
          rcases c with ⟨c, hc⟩
          cases c with
          | W =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
            cases h with | w =>
            simp only [← CombTerm.mapConst_app] at hy
            have hw : w = (a₂.app b).app b :=
              CombTerm.mapConst_injective Subtype.val_injective hy
            subst hw; rfl
          | B | C | I | M =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
        | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h
        | app a₁₁ a₁₂ =>
          cases a₁₁ with
          | const c =>
            rcases c with ⟨c, hc⟩
            cases c with
            | B =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
              cases h with | b =>
              simp only [← CombTerm.mapConst_app] at hy
              have hw : w = a₁₂.app (a₂.app b) :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst hw; rfl
            | C =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
              cases h with | c =>
              simp only [← CombTerm.mapConst_app] at hy
              have hw : w = (a₁₂.app b).app a₂ :=
                CombTerm.mapConst_injective Subtype.val_injective hy
              subst hw; rfl
            | I | M | W =>
              simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
          | var _ | app _ _ =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h

/-- Computable single-step leftmost-innermost reduction function. -/
def liStep {ℬ : Set CombConst} {V : Type v} : CombTerm ↥ℬ V → Option (CombTerm ↥ℬ V)
  | .const _ => none
  | .var _ => none
  | .app u v =>
    match liStep u with
    | some u' => some (.app u' v)
    | none =>
      match liStep v with
      | some v' => some (.app u v')
      | none => rootContract (.app u v)

/-- Definitional expansion of `liStep`. -/
lemma liStep_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    liStep t = match t with
      | .const _ => none
      | .var _ => none
      | .app u v =>
        match liStep u with
        | some u' => some (.app u' v)
        | none =>
          match liStep v with
          | some v' => some (.app u v')
          | none => rootContract (.app u v) := by
  cases t <;> rfl

@[simp]
lemma liStep_const {ℬ : Set CombConst} {V : Type v} (c : ↥ℬ) :
    liStep (CombTerm.const c : CombTerm ↥ℬ V) = none := by
  rw [liStep_def]

@[simp]
lemma liStep_var {ℬ : Set CombConst} {V : Type v} (x : V) :
    liStep (CombTerm.var x : CombTerm ↥ℬ V) = none := by
  rw [liStep_def]

lemma liStep_app {ℬ : Set CombConst} {V : Type v} (u v : CombTerm ↥ℬ V) :
    liStep (.app u v) =
      match liStep u with
      | some u' => some (.app u' v)
      | none =>
        match liStep v with
        | some v' => some (.app u v')
        | none => rootContract (.app u v) := by
  rw [liStep_def]

/-- Exact characterization of `liStep t = some w` and `liStep t = none`. -/
theorem liStep_spec {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    (∀ w, liStep t = some w ↔ LeftmostInnermost ℬ t w) ∧
      (liStep t = none ↔ Relation.IsNormalForm (WeakRed ℬ) t) := by
  induction t with
  | const c =>
    exact ⟨fun w ↦ ⟨fun h ↦ by simp at h, fun h ↦ by cases h⟩,
      ⟨fun _ ↦ isNormalForm_weakRed_const c, fun _ ↦ liStep_const c⟩⟩
  | var x =>
    exact ⟨fun w ↦ ⟨fun h ↦ by simp at h, fun h ↦ by cases h⟩,
      ⟨fun _ ↦ isNormalForm_weakRed_var x, fun _ ↦ liStep_var x⟩⟩
  | app u v ihu ihv =>
    constructor
    · intro w
      rw [liStep_app]
      cases hu : liStep u with
      | some u' =>
        have hlu := (ihu.1 u').mp hu
        constructor
        · intro h
          simp only [Option.some.injEq] at h
          subst h
          exact .appLeft hlu
        · intro h
          cases h with
          | root hnu _ _ => exact False.elim (hlu.not_isNormalForm hnu)
          | appLeft hlu' =>
            rw [LeftmostInnermost.deterministic hlu hlu']
          | appRight hnu _ => exact False.elim (hlu.not_isNormalForm hnu)
      | none =>
        have hnu := ihu.2.mp hu
        cases hv : liStep v with
        | some v' =>
          have hlv := (ihv.1 v').mp hv
          constructor
          · intro h
            simp only [Option.some.injEq] at h
            subst h
            exact .appRight hnu hlv
          · intro h
            cases h with
            | root _ hnv _ => exact False.elim (hlv.not_isNormalForm hnv)
            | appLeft hlu' => exact False.elim (hlu'.not_isNormalForm hnu)
            | appRight _ hlv' => rw [LeftmostInnermost.deterministic hlv hlv']
        | none =>
          have hnv := ihv.2.mp hv
          rw [rootContract_eq_some_iff]
          constructor
          · intro hc
            exact .root hnu hnv hc
          · intro h
            cases h with
            | root _ _ hc => exact hc
            | appLeft hlu' => exact False.elim (hlu'.not_isNormalForm hnu)
            | appRight _ hlv' => exact False.elim (hlv'.not_isNormalForm hnv)
    · rw [liStep_app, ← isSyntaxNormal_eq_true_iff, isSyntaxNormal_app_iff,
        isSyntaxNormal_eq_true_iff, isSyntaxNormal_eq_true_iff]
      cases hu : liStep u with
      | some u' =>
        have hlu := (ihu.1 u').mp hu
        constructor
        · intro h; cases h
        · rintro ⟨_, hnu, _⟩; exact False.elim (hlu.not_isNormalForm hnu)
      | none =>
        have hnu := ihu.2.mp hu
        cases hv : liStep v with
        | some v' =>
          have hlv := (ihv.1 v').mp hv
          constructor
          · intro h; cases h
          · rintro ⟨_, _, hnv⟩; exact False.elim (hlv.not_isNormalForm hnv)
        | none =>
          have hnv := ihv.2.mp hv
          constructor
          · intro hr
            refine ⟨?_, hnu, hnv⟩
            cases hhr : isHeadRedex (CombTerm.app (u.mapConst Subtype.val)
                (v.mapConst Subtype.val))
            · rfl
            · have hhr' : isHeadRedex ((CombTerm.app u v).mapConst Subtype.val) = true := by
                simpa only [CombTerm.mapConst_app] using hhr
              obtain ⟨w, hw⟩ := exists_contraction_of_isHeadRedex hhr'
              have hrc := (rootContract_eq_some_iff (.app u v) w).mpr hw
              dsimp only at hr
              rw [hr] at hrc
              cases hrc
          · rintro ⟨hhr, _, _⟩
            cases hrc : rootContract (.app u v) with
            | none => rfl
            | some w =>
              have hc := (rootContract_eq_some_iff (.app u v) w).mp hrc
              have ht := contraction_isHeadRedex hc
              simp only [CombTerm.mapConst_app] at ht
              rw [ht] at hhr
              cases hhr

/-- `liStep t = some w` iff `LeftmostInnermost ℬ t w`. -/
@[simp]
lemma liStep_eq_some_iff {ℬ : Set CombConst} {V : Type v} {t w : CombTerm ↥ℬ V} :
    liStep t = some w ↔ LeftmostInnermost ℬ t w :=
  (liStep_spec t).1 w

/-- `liStep t = none` iff `t` is weakly normal. -/
@[simp]
lemma liStep_eq_none_iff {ℬ : Set CombConst} {V : Type v} {t : CombTerm ↥ℬ V} :
    liStep t = none ↔ Relation.IsNormalForm (WeakRed ℬ) t :=
  (liStep_spec t).2

/-- Every non-normal term has a unique leftmost-innermost reduct. -/
theorem existsUnique_leftmostInnermost_of_not_isNormalForm {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (h : ¬ Relation.IsNormalForm (WeakRed ℬ) t) :
    ∃! w, LeftmostInnermost ℬ t w := by
  cases hs : liStep t with
  | none => exact False.elim (h (liStep_eq_none_iff.mp hs))
  | some w => exact ⟨w, liStep_eq_some_iff.mp hs, fun w' hw' ↦
      LeftmostInnermost.deterministic hw' (liStep_eq_some_iff.mp hs)⟩

end NormalFormsAndLeftmostInnermost

end Papers.arxiv_2609_21765
