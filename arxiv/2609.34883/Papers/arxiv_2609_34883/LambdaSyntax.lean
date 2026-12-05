module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith

/-!
# Lambda Calculus Syntax, Substitution, and Alpha-Equivalence (`arXiv:2609.34883v1`, Section 4)

Formalization of untyped $\lambda$-terms over natural-number identifiers, annotated duplicate-free
variable lists with set-like operations, deterministic fresh-variable generation via maximum
identifier increment, capturing substitution $t[x/t']$, capture-avoiding substitution $t[[x/t']]$
with height-based termination, and dual binder-stack $\alpha$-equivalence from Section 4 of
Ciobâcă, Gratie, and Rotariu (`arXiv:2609.34883v1`).

## Main declarations

* `Papers.arxiv_2609_34883.LambdaTerm`, `Papers.arxiv_2609_34883.LambdaTerm.height`,
  `Papers.arxiv_2609_34883.LambdaTerm.freeVars`,
  `Papers.arxiv_2609_34883.LambdaTerm.boundVars`,
  `Papers.arxiv_2609_34883.LambdaTerm.allVars`: algebraic $\lambda$-terms, height measure, and
  free/bound/all identifier sets.
* `Papers.arxiv_2609_34883.UniqueVarList`, `Papers.arxiv_2609_34883.termVarList`,
  `Papers.arxiv_2609_34883.maxVar`, `Papers.arxiv_2609_34883.freshVar`,
  `Papers.arxiv_2609_34883.freshVar_not_mem`: duplicate-free variable lists imitating finite
  sets ($\subseteq$, $\cup$, $-$) and deterministic fresh-name generation.
* `Papers.arxiv_2609_34883.rawSubst`, `Papers.arxiv_2609_34883.rawSubst_capture_example`,
  `Papers.arxiv_2609_34883.height_rawSubst_var`, `Papers.arxiv_2609_34883.caSubstWithIds`,
  `Papers.arxiv_2609_34883.caSubst`: capturing and capture-avoiding substitution with
  height-preservation termination proof.
* `Papers.arxiv_2609_34883.alphaEquivAux`, `Papers.arxiv_2609_34883.AlphaEquiv`,
  `Papers.arxiv_2609_34883.DeBruijnTerm`, `Papers.arxiv_2609_34883.toDeBruijn`,
  `Papers.arxiv_2609_34883.alphaEquiv_equivalence`,
  `Papers.arxiv_2609_34883.alphaEquiv_caSubstWithIds`: dual binder-list $\alpha$-equivalence,
  canonical locally-nameless de Bruijn representation, equivalence/congruence laws, and ban-list
  invariance of capture-avoiding substitution.

## Source correspondence

* `paper.tex`, Section 4 (, lines 291–342 and
  401–405).
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Untyped $\lambda$-term with natural-number variable identifiers (`Id = ℕ`). -/
inductive LambdaTerm : Type
  /-- Variable occurrence `Var(x)`. -/
  | var (x : ℕ) : LambdaTerm
  /-- Abstraction `Lambda(x, body)` ($\lambda x.\, \text{body}$). -/
  | lam (x : ℕ) (body : LambdaTerm) : LambdaTerm
  /-- Application `Application(fn, arg)` ($\text{fn}\;\text{arg}$). -/
  | app (fn arg : LambdaTerm) : LambdaTerm
  deriving DecidableEq, Repr

/-- Syntactic tree height of a $\lambda$-term used as the decreasing termination measure for
capture-avoiding substitution. -/
def LambdaTerm.height : LambdaTerm → ℕ
  | .var _ => 0
  | .lam _ body => body.height + 1
  | .app fn arg => max fn.height arg.height + 1

@[simp]
theorem LambdaTerm.height_var (x : ℕ) : (LambdaTerm.var x).height = 0 := rfl

@[simp]
theorem LambdaTerm.height_lam (x : ℕ) (body : LambdaTerm) :
    (LambdaTerm.lam x body).height = body.height + 1 := rfl

@[simp]
theorem LambdaTerm.height_app (fn arg : LambdaTerm) :
    (LambdaTerm.app fn arg).height = max fn.height arg.height + 1 := rfl

/-- Finite set of free variable identifiers occurring in a $\lambda$-term. -/
def LambdaTerm.freeVars : LambdaTerm → Finset ℕ
  | .var x => {x}
  | .lam x body => body.freeVars.erase x
  | .app fn arg => fn.freeVars ∪ arg.freeVars

@[simp]
theorem LambdaTerm.freeVars_var (x : ℕ) : (LambdaTerm.var x).freeVars = {x} := rfl

@[simp]
theorem LambdaTerm.freeVars_lam (x : ℕ) (body : LambdaTerm) :
    (LambdaTerm.lam x body).freeVars = body.freeVars.erase x := rfl

@[simp]
theorem LambdaTerm.freeVars_app (fn arg : LambdaTerm) :
    (LambdaTerm.app fn arg).freeVars = fn.freeVars ∪ arg.freeVars := rfl

/-- Finite set of lambda-bound variable identifiers occurring in binders of a $\lambda$-term. -/
def LambdaTerm.boundVars : LambdaTerm → Finset ℕ
  | .var _ => ∅
  | .lam x body => insert x body.boundVars
  | .app fn arg => fn.boundVars ∪ arg.boundVars

/-- Finite set of all variable identifiers (free or bound) occurring in a $\lambda$-term. -/
def LambdaTerm.allVars : LambdaTerm → Finset ℕ
  | .var x => {x}
  | .lam x body => insert x body.allVars
  | .app fn arg => fn.allVars ∪ arg.allVars

@[simp]
theorem LambdaTerm.allVars_var (x : ℕ) : (LambdaTerm.var x).allVars = {x} := rfl

@[simp]
theorem LambdaTerm.allVars_lam (x : ℕ) (body : LambdaTerm) :
    (LambdaTerm.lam x body).allVars = insert x body.allVars := rfl

@[simp]
theorem LambdaTerm.allVars_app (fn arg : LambdaTerm) :
    (LambdaTerm.app fn arg).allVars = fn.allVars ∪ arg.allVars := rfl

/-- Every free variable of `t` belongs to `t.allVars`. -/
theorem LambdaTerm.freeVars_subset_allVars (t : LambdaTerm) :
    t.freeVars ⊆ t.allVars := by
  induction t with
  | var x => exact Finset.Subset.refl _
  | lam x body ih =>
    intro z hz
    rw [LambdaTerm.freeVars_lam, Finset.mem_erase] at hz
    exact Finset.mem_insert_of_mem (ih hz.2)
  | app fn arg ihf iha =>
    exact Finset.union_subset_union ihf iha

/-- Every binder variable of `t` belongs to `t.allVars`. -/
theorem LambdaTerm.boundVars_subset_allVars (t : LambdaTerm) :
    t.boundVars ⊆ t.allVars := by
  induction t with
  | var _ => exact Finset.empty_subset _
  | lam x body ih =>
    exact Finset.insert_subset_insert x ih
  | app fn arg ihf iha =>
    exact Finset.union_subset_union ihf iha

/-- `t.allVars` equals the union of `t.freeVars` and `t.boundVars`. -/
theorem LambdaTerm.freeVars_union_boundVars (t : LambdaTerm) :
    t.freeVars ∪ t.boundVars = t.allVars := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset t.freeVars_subset_allVars t.boundVars_subset_allVars
  · induction t with
    | var x => simp [LambdaTerm.boundVars]
    | lam x body ih =>
      intro z hz
      rw [LambdaTerm.allVars_lam, Finset.mem_insert] at hz
      rcases hz with rfl | hzBody
      · exact Finset.mem_union_right _ (Finset.mem_insert_self z _)
      · rcases Finset.mem_union.mp (ih hzBody) with hFree | hBound
        · by_cases hzx : z = x
          · subst hzx
            exact Finset.mem_union_right _ (Finset.mem_insert_self z _)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hFree⟩)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hBound)
    | app fn arg ihf iha =>
      intro z hz
      rw [LambdaTerm.allVars_app, Finset.mem_union] at hz
      rcases hz with hzf | hza
      · rcases Finset.mem_union.mp (ihf hzf) with hf | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hf)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
      · rcases Finset.mem_union.mp (iha hza) with hf | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)

/-- Annotated list of variable identifiers with duplicate-free elements (`Nodup`), modeling the
computable list-backed set representation used in Dafny for deterministic element extraction. -/
@[ext]
structure UniqueVarList where
  /-- Underlying duplicate-free list of variable identifiers. -/
  elems : List ℕ
  /-- Proof that all elements in `elems` are distinct. -/
  nodup : elems.Nodup
  deriving DecidableEq

/-- Empty annotated variable list. -/
def UniqueVarList.empty : UniqueVarList where
  elems := []
  nodup := List.nodup_nil

/-- Singleton annotated variable list `[x]`. -/
def UniqueVarList.singleton (x : ℕ) : UniqueVarList where
  elems := [x]
  nodup := List.nodup_singleton x

/-- Insert identifier `x` into `s` while preserving duplicate-freedom. -/
def UniqueVarList.insertVar (x : ℕ) (s : UniqueVarList) : UniqueVarList :=
  if hx : x ∈ s.elems then
    s
  else
    ⟨x :: s.elems, List.nodup_cons.mpr ⟨hx, s.nodup⟩⟩

/-- Set-like union of two annotated variable lists. -/
def UniqueVarList.union (s₁ s₂ : UniqueVarList) : UniqueVarList where
  elems := (s₁.elems ++ s₂.elems).dedup
  nodup := List.nodup_dedup _

/-- Set-like difference `s₁ - s₂` of two annotated variable lists. -/
def UniqueVarList.sdiff (s₁ s₂ : UniqueVarList) : UniqueVarList where
  elems := s₁.elems.filter fun x ↦ !s₂.elems.contains x
  nodup := s₁.nodup.filter _

/-- Set-like inclusion predicate `s₁ ⊆ s₂` on annotated variable lists. -/
def UniqueVarList.Subset (s₁ s₂ : UniqueVarList) : Prop :=
  ∀ x ∈ s₁.elems, x ∈ s₂.elems

@[simp]
theorem UniqueVarList.mem_insertVar (x y : ℕ) (s : UniqueVarList) :
    y ∈ (s.insertVar x).elems ↔ y = x ∨ y ∈ s.elems := by
  unfold UniqueVarList.insertVar
  split_ifs with hx
  · constructor
    · intro hy
      exact Or.inr hy
    · rintro (rfl | hy)
      · exact hx
      · exact hy
  · simp

@[simp]
theorem UniqueVarList.mem_union (x : ℕ) (s₁ s₂ : UniqueVarList) :
    x ∈ (s₁.union s₂).elems ↔ x ∈ s₁.elems ∨ x ∈ s₂.elems := by
  simp [UniqueVarList.union]

@[simp]
theorem UniqueVarList.mem_sdiff (x : ℕ) (s₁ s₂ : UniqueVarList) :
    x ∈ (s₁.sdiff s₂).elems ↔ x ∈ s₁.elems ∧ x ∉ s₂.elems := by
  simp [UniqueVarList.sdiff]

/-- Reflexivity of `UniqueVarList.Subset` (concrete producer of `UniqueVarList.Subset`). -/
theorem UniqueVarList.subset_refl (s : UniqueVarList) : s.Subset s :=
  fun _ hx ↦ hx

/-- Extract all variables occurring in `t` as a `UniqueVarList` (`var(t)` in the Dafny
implementation). -/
def termVarList : LambdaTerm → UniqueVarList
  | .var x => UniqueVarList.singleton x
  | .lam x body => (termVarList body).insertVar x
  | .app fn arg => (termVarList fn).union (termVarList arg)

@[simp]
theorem mem_termVarList_iff (t : LambdaTerm) (x : ℕ) :
    x ∈ (termVarList t).elems ↔ x ∈ t.allVars := by
  induction t with
  | var y => simp [termVarList, UniqueVarList.singleton]
  | lam y body ih => simp [termVarList, ih]
  | app fn arg ihf iha => simp [termVarList, ihf, iha]

/-- Extract all free variables of `t` as a `UniqueVarList`. -/
def freeVarList : LambdaTerm → UniqueVarList
  | .var x => UniqueVarList.singleton x
  | .lam x body => (freeVarList body).sdiff (UniqueVarList.singleton x)
  | .app fn arg => (freeVarList fn).union (freeVarList arg)

@[simp]
theorem mem_freeVarList_iff (t : LambdaTerm) (x : ℕ) :
    x ∈ (freeVarList t).elems ↔ x ∈ t.freeVars := by
  induction t with
  | var y => simp [freeVarList, UniqueVarList.singleton]
  | lam y body ih =>
    simp [freeVarList, UniqueVarList.singleton, ih, and_comm]
  | app fn arg ihf iha => simp [freeVarList, ihf, iha]

/-- First fresh-variable observation (`paper.tex`, line 320): for every natural number `n`,
`m = n + 1` is strictly greater than `n`. -/
theorem nat_exists_succ_gt (n : ℕ) : ∃ m : ℕ, m = n + 1 ∧ n < m :=
  ⟨n + 1, rfl, Nat.lt_succ_self n⟩

/-- Second fresh-variable observation (`paper.tex`, line 320): any natural number strictly greater
than all elements of `ids` cannot belong to `ids`. -/
theorem not_mem_of_gt_all {m : ℕ} {ids : List ℕ} (hGt : ∀ x ∈ ids, x < m) :
    m ∉ ids := by
  intro hm
  exact Nat.lt_irrefl m (hGt m hm)

/-- Largest identifier in `ids` (`0` when `ids` is empty). -/
def maxVar (ids : List ℕ) : ℕ :=
  ids.foldr max 0

/-- Every element of `ids` is bounded above by `maxVar ids`. -/
theorem le_maxVar_of_mem {x : ℕ} {ids : List ℕ} (hx : x ∈ ids) :
    x ≤ maxVar ids := by
  induction ids with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hRest
    · exact Nat.le_max_left x (maxVar rest)
    · exact (ih hRest).trans (Nat.le_max_right y (maxVar rest))

/-- Deterministic fresh variable generator returning `maxVar ids + 1`. -/
def freshVar (ids : List ℕ) : ℕ :=
  maxVar ids + 1

/-- `freshVar ids` is strictly greater than every identifier in `ids`. -/
theorem lt_freshVar_of_mem {x : ℕ} {ids : List ℕ} (hx : x ∈ ids) :
    x < freshVar ids :=
  Nat.lt_succ_of_le (le_maxVar_of_mem hx)

/-- `freshVar ids` never belongs to `ids`. -/
@[simp]
theorem freshVar_not_mem (ids : List ℕ) : freshVar ids ∉ ids :=
  not_mem_of_gt_all fun _ hx ↦ lt_freshVar_of_mem hx

/-- Usual (potentially variable-capturing) substitution $t[x/t']$ replacing every free occurrence
of `x` in `t` with `t'`. -/
def rawSubst : LambdaTerm → ℕ → LambdaTerm → LambdaTerm
  | .var z, x, t' => if z = x then t' else .var z
  | .lam y body, x, t' => if y = x then .lam y body else .lam y (rawSubst body x t')
  | .app fn arg, x, t' => .app (rawSubst fn x t') (rawSubst arg x t')

/-- Explicit variable-capture witness (`paper.tex`, line 303): for `x ≠ y`,
$(\lambda x.\, y)[y/x] = \lambda x.\, x$, turning the free variable `x` into a bound variable. -/
theorem rawSubst_capture_example {x y : ℕ} (hxy : x ≠ y) :
    rawSubst (.lam x (.var y)) y (.var x) = .lam x (.var x) ∧
      x ∉ (rawSubst (.lam x (.var y)) y (.var x)).freeVars := by
  refine ⟨?_, ?_⟩
  · simp [rawSubst, hxy]
  · simp [rawSubst, hxy]

/-- Termination helper lemma (`paper.tex`, line 315): variable-for-variable renaming $t_1[y/y']$
preserves syntactic height (`(rawSubst t y (.var y')).height = t.height`). -/
@[simp]
theorem height_rawSubst_var (t : LambdaTerm) (y y' : ℕ) :
    (rawSubst t y (.var y')).height = t.height := by
  induction t with
  | var z =>
    unfold rawSubst
    split_ifs <;> rfl
  | lam z body ih =>
    unfold rawSubst
    split_ifs
    · rfl
    · simp [ih]
  | app fn arg ihf iha =>
    simp [rawSubst, ihf, iha]

/-- Variable renaming `rawSubst t y (.var y')` introduces at most `y'` into `allVars`. -/
theorem allVars_rawSubst_var_subset (t : LambdaTerm) (y y' : ℕ) :
    (rawSubst t y (.var y')).allVars ⊆ insert y' t.allVars := by
  induction t with
  | var z =>
    intro v hv
    unfold rawSubst at hv
    split_ifs at hv with hzy
    · simp only [LambdaTerm.allVars_var, Finset.mem_singleton] at hv
      rw [hv]
      exact Finset.mem_insert_self y' _
    · exact Finset.mem_insert_of_mem hv
  | lam z body ih =>
    intro v hv
    unfold rawSubst at hv
    split_ifs at hv with hzy
    · exact Finset.mem_insert_of_mem hv
    · rw [LambdaTerm.allVars_lam, Finset.mem_insert] at hv
      rcases hv with rfl | hvBody
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      · have hvIns := ih hvBody
        rw [Finset.mem_insert] at hvIns
        rcases hvIns with rfl | hvOrig
        · exact Finset.mem_insert_self v _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvOrig)
  | app fn arg ihf iha =>
    intro v hv
    rw [rawSubst, LambdaTerm.allVars_app, Finset.mem_union] at hv
    rcases hv with hvf | hva
    · rcases Finset.mem_insert.mp (ihf hvf) with rfl | hvOrig
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hvOrig)
    · rcases Finset.mem_insert.mp (iha hva) with rfl | hvOrig
      · exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hvOrig)

/-- Height-bounded structural fuel recursion underlying `caSubstWithIds` (`t.height` decreases at
every recursive call via `height_rawSubst_var`). -/
def caSubstAux : ℕ → List ℕ → LambdaTerm → ℕ → LambdaTerm → LambdaTerm
  | 0, _, t, _, _ => t
  | _ + 1, _, .var z, x, t' => if z = x then t' else .var z
  | fuel + 1, ids, .app fn arg, x, t' =>
    .app (caSubstAux fuel ids fn x t') (caSubstAux fuel ids arg x t')
  | fuel + 1, ids, .lam y body, x, t' =>
    if y = x then
      .lam y body
    else if (freeVarList t').elems.contains y then
      let y' := freshVar ids
      .lam y' (caSubstAux fuel (y' :: ids) (rawSubst body y (.var y')) x t')
    else
      .lam y (caSubstAux fuel ids body x t')

private theorem caSubstAux_congr :
    ∀ {f₁ f₂ : ℕ} (ids : List ℕ) (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm),
      t.height < f₁ → t.height < f₂ →
      caSubstAux f₁ ids t x t' = caSubstAux f₂ ids t x t'
  | 0, _, _, _, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, ids, t, x, t', h₁, h₂ => by
    cases t with
    | var z => rfl
    | app fn arg =>
      have hFn₁ : fn.height < f₁ := by
        simp only [LambdaTerm.height_app] at h₁
        omega
      have hFn₂ : fn.height < f₂ := by
        simp only [LambdaTerm.height_app] at h₂
        omega
      have hArg₁ : arg.height < f₁ := by
        simp only [LambdaTerm.height_app] at h₁
        omega
      have hArg₂ : arg.height < f₂ := by
        simp only [LambdaTerm.height_app] at h₂
        omega
      simp [caSubstAux, caSubstAux_congr ids fn x t' hFn₁ hFn₂,
        caSubstAux_congr ids arg x t' hArg₁ hArg₂]
    | lam y body =>
      have hB₁ : body.height < f₁ := by
        simp only [LambdaTerm.height_lam] at h₁
        omega
      have hB₂ : body.height < f₂ := by
        simp only [LambdaTerm.height_lam] at h₂
        omega
      simp only [caSubstAux]
      split_ifs with hyx hCont
      · rfl
      · congr 1
        have hR₁ : (rawSubst body y (.var (freshVar ids))).height < f₁ := by
          simpa [height_rawSubst_var] using hB₁
        have hR₂ : (rawSubst body y (.var (freshVar ids))).height < f₂ := by
          simpa [height_rawSubst_var] using hB₂
        exact caSubstAux_congr (freshVar ids :: ids) _ x t' hR₁ hR₂
      · congr 1
        exact caSubstAux_congr ids body x t' hB₁ hB₂

/-- Capture-avoiding substitution $t[[x/t']]$ parameterized by an explicit variable ban list `ids`,
terminating by syntactic height `t.height + 1` via `height_rawSubst_var`. -/
def caSubstWithIds (ids : List ℕ) (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) :
    LambdaTerm :=
  caSubstAux (t.height + 1) ids t x t'

/-- Canonical ban list containing all variables of `t`, all variables of `t'`, and `x`. -/
def defaultSubstIds (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) : List ℕ :=
  (termVarList t).elems ++ (termVarList t').elems ++ [x]

/-- Validity invariant on a ban list `ids` for substituting `t'` for `x` in `t`: every identifier
occurring in `t` or free in `t'`, together with `x`, belongs to `ids`. -/
def ValidSubstIds (ids : List ℕ) (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) : Prop :=
  (∀ v ∈ t.allVars, v ∈ ids) ∧ (∀ v ∈ t'.freeVars, v ∈ ids) ∧ x ∈ ids

/-- `defaultSubstIds t x t'` always satisfies `ValidSubstIds`. -/
theorem defaultSubstIds_valid (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) :
    ValidSubstIds (defaultSubstIds t x t') t x t' := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp [defaultSubstIds, hv]
  · intro v hv
    have hvAll : v ∈ t'.allVars := t'.freeVars_subset_allVars hv
    simp [defaultSubstIds, hvAll]
  · simp [defaultSubstIds]

/-- Capture-avoiding substitution $t[[x/t']]$ using `defaultSubstIds t x t'`. -/
def caSubst (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) : LambdaTerm :=
  caSubstWithIds (defaultSubstIds t x t') t x t'

@[simp]
theorem caSubstWithIds_var (ids : List ℕ) (z x : ℕ) (t' : LambdaTerm) :
    caSubstWithIds ids (.var z) x t' = if z = x then t' else .var z := rfl

@[simp]
theorem caSubstWithIds_app (ids : List ℕ) (fn arg : LambdaTerm) (x : ℕ) (t' : LambdaTerm) :
    caSubstWithIds ids (.app fn arg) x t' =
      .app (caSubstWithIds ids fn x t') (caSubstWithIds ids arg x t') := by
  simp only [caSubstWithIds, LambdaTerm.height_app, caSubstAux]
  congr 1
  · exact caSubstAux_congr ids fn x t' (by omega) (by omega)
  · exact caSubstAux_congr ids arg x t' (by omega) (by omega)

@[simp]
theorem caSubstWithIds_lam_same (ids : List ℕ) (x : ℕ) (body t' : LambdaTerm) :
    caSubstWithIds ids (.lam x body) x t' = .lam x body := by
  simp [caSubstWithIds, caSubstAux]

theorem caSubstWithIds_lam_not_mem (ids : List ℕ) {y x : ℕ} (body t' : LambdaTerm)
    (hyx : y ≠ x) (hyFree : y ∉ t'.freeVars) :
    caSubstWithIds ids (.lam y body) x t' =
      .lam y (caSubstWithIds ids body x t') := by
  simp [caSubstWithIds, caSubstAux, hyx, hyFree]

theorem caSubstWithIds_lam_mem (ids : List ℕ) {y x : ℕ} (body t' : LambdaTerm)
    (hyx : y ≠ x) (hyFree : y ∈ t'.freeVars) :
    caSubstWithIds ids (.lam y body) x t' =
      .lam (freshVar ids)
        (caSubstWithIds (freshVar ids :: ids)
          (rawSubst body y (.var (freshVar ids))) x t') := by
  simp [caSubstWithIds, caSubstAux, hyx, hyFree, height_rawSubst_var]

@[simp]
theorem caSubst_var_same (x : ℕ) (t' : LambdaTerm) :
    caSubst (.var x) x t' = t' := by
  simp [caSubst]

@[simp]
theorem caSubst_var_ne {z x : ℕ} (t' : LambdaTerm) (h : z ≠ x) :
    caSubst (.var z) x t' = .var z := by
  simp [caSubst, h]

/-- Leftmost index lookup in a binder list (`0` at head, corresponding to the innermost enclosing
abstraction). -/
def boundLookup (x : ℕ) : List ℕ → Option ℕ
  | [] => none
  | y :: rest => if x = y then some 0 else (boundLookup x rest).map Nat.succ

@[simp]
theorem boundLookup_nil (x : ℕ) : boundLookup x [] = none := rfl

@[simp]
theorem boundLookup_cons_same (x : ℕ) (rest : List ℕ) :
    boundLookup x (x :: rest) = some 0 := by
  simp [boundLookup]

theorem boundLookup_cons_ne {x y : ℕ} (rest : List ℕ) (h : x ≠ y) :
    boundLookup x (y :: rest) = (boundLookup x rest).map Nat.succ := by
  simp [boundLookup, h]

theorem boundLookup_eq_none_iff (x : ℕ) (b : List ℕ) :
    boundLookup x b = none ↔ x ∉ b := by
  induction b with
  | nil => simp
  | cons y rest ih =>
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [boundLookup_cons_ne rest hxy, ih, hxy]

theorem boundLookup_lt_length {x k : ℕ} {b : List ℕ} (h : boundLookup x b = some k) :
    k < b.length := by
  induction b generalizing k with
  | nil => cases h
  | cons y rest ih =>
    by_cases hxy : x = y
    · subst hxy
      rw [boundLookup_cons_same] at h
      injection h with hk
      rw [← hk]
      exact Nat.zero_lt_succ rest.length
    · rw [boundLookup_cons_ne rest hxy, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      exact Nat.succ_lt_succ (ih hj)

theorem boundLookup_append_of_mem {x : ℕ} {c : List ℕ} (b : List ℕ) (hx : x ∈ c) :
    boundLookup x (c ++ b) = boundLookup x c := by
  induction c with
  | nil => cases hx
  | cons y rest ih =>
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [List.mem_cons, hxy, false_or] at hx
      simp [boundLookup_cons_ne _ hxy, ih hx]

theorem boundLookup_append_of_not_mem {x : ℕ} {c : List ℕ} (b : List ℕ) (hx : x ∉ c) :
    boundLookup x (c ++ b) = (boundLookup x b).map (fun j ↦ c.length + j) := by
  induction c with
  | nil =>
    rw [List.nil_append]
    cases boundLookup x b with
    | none => rfl
    | some j => simp
  | cons y rest ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.cons_append, boundLookup_cons_ne _ hx.1, ih hx.2, Option.map_map]
    cases boundLookup x b with
    | none => rfl
    | some j =>
      simp only [Option.map_some, Function.comp_apply, List.length_cons, Nat.succ_eq_add_one]
      congr 1
      omega

/-- Dual binder-stack executable $\alpha$-equivalence check (`paper.tex`, lines 331–339): traverses
`t₁` and `t₂` simultaneously while recording enclosing binder names in `b₁` and `b₂` with innermost
binders at index `0`. -/
def alphaEquivAux : List ℕ → List ℕ → LambdaTerm → LambdaTerm → Bool
  | b₁, b₂, .var x₁, .var x₂ =>
    match boundLookup x₁ b₁, boundLookup x₂ b₂ with
    | some n₁, some n₂ => n₁ == n₂
    | none, none => x₁ == x₂
    | _, _ => false
  | b₁, b₂, .lam x₁ body₁, .lam x₂ body₂ =>
    alphaEquivAux (x₁ :: b₁) (x₂ :: b₂) body₁ body₂
  | b₁, b₂, .app fn₁ arg₁, .app fn₂ arg₂ =>
    alphaEquivAux b₁ b₂ fn₁ fn₂ && alphaEquivAux b₁ b₂ arg₁ arg₂
  | _, _, _, _ => false

/-- Binary $\alpha$-equivalence relation $t_1 =_\alpha t_2$ on untyped $\lambda$-terms. -/
def AlphaEquiv (t₁ t₂ : LambdaTerm) : Prop :=
  alphaEquivAux [] [] t₁ t₂ = true

/-- Decidability of `AlphaEquiv`. -/
instance instDecidableAlphaEquiv (t₁ t₂ : LambdaTerm) : Decidable (AlphaEquiv t₁ t₂) :=
  inferInstanceAs (Decidable (alphaEquivAux [] [] t₁ t₂ = true))

/-- Canonical locally-nameless de Bruijn representation of untyped $\lambda$-terms in which bound
variables carry nameless de Bruijn indices and free variables retain their `ℕ` identifiers. -/
inductive DeBruijnTerm : Type
  /-- Bound variable with de Bruijn index `idx`. -/
  | bvar (idx : ℕ) : DeBruijnTerm
  /-- Free variable with identifier `name`. -/
  | fvar (name : ℕ) : DeBruijnTerm
  /-- Nameless lambda abstraction. -/
  | lam (body : DeBruijnTerm) : DeBruijnTerm
  /-- Application node. -/
  | app (fn arg : DeBruijnTerm) : DeBruijnTerm
  deriving DecidableEq, Repr

/-- Erase binder names of `t` relative to enclosing binder stack `bound`. -/
def toDeBruijnAux (bound : List ℕ) : LambdaTerm → DeBruijnTerm
  | .var x =>
    match boundLookup x bound with
    | some k => .bvar k
    | none => .fvar x
  | .lam x body => .lam (toDeBruijnAux (x :: bound) body)
  | .app fn arg => .app (toDeBruijnAux bound fn) (toDeBruijnAux bound arg)

/-- Canonical top-level de Bruijn erasure of a named `LambdaTerm`. -/
def toDeBruijn (t : LambdaTerm) : DeBruijnTerm :=
  toDeBruijnAux [] t

/-- `alphaEquivAux b₁ b₂ t₁ t₂` holds if and only if `t₁` under `b₁` and `t₂` under `b₂` erase to
the exact same `DeBruijnTerm`. -/
theorem alphaEquivAux_iff_toDeBruijnAux_eq (b₁ b₂ : List ℕ) (t₁ t₂ : LambdaTerm) :
    alphaEquivAux b₁ b₂ t₁ t₂ = true ↔ toDeBruijnAux b₁ t₁ = toDeBruijnAux b₂ t₂ := by
  induction t₁ generalizing b₁ b₂ t₂ with
  | var x₁ =>
    cases t₂ with
    | var x₂ =>
      simp only [alphaEquivAux, toDeBruijnAux]
      cases boundLookup x₁ b₁ <;> cases boundLookup x₂ b₂ <;> simp
    | lam _ _ =>
      simp only [alphaEquivAux, toDeBruijnAux, Bool.false_eq_true, false_iff]
      cases boundLookup x₁ b₁ <;> intro h <;> cases h
    | app _ _ =>
      simp only [alphaEquivAux, toDeBruijnAux, Bool.false_eq_true, false_iff]
      cases boundLookup x₁ b₁ <;> intro h <;> cases h
  | lam x₁ body₁ ih =>
    cases t₂ with
    | var x₂ =>
      simp only [alphaEquivAux, toDeBruijnAux, Bool.false_eq_true, false_iff]
      cases boundLookup x₂ b₂ <;> intro h <;> cases h
    | lam x₂ body₂ =>
      simp [alphaEquivAux, toDeBruijnAux, ih (x₁ :: b₁) (x₂ :: b₂) body₂]
    | app _ _ => simp [alphaEquivAux, toDeBruijnAux]
  | app fn₁ arg₁ ihf iha =>
    cases t₂ with
    | var x₂ =>
      simp only [alphaEquivAux, toDeBruijnAux, Bool.false_eq_true, false_iff]
      cases boundLookup x₂ b₂ <;> intro h <;> cases h
    | lam _ _ => simp [alphaEquivAux, toDeBruijnAux]
    | app fn₂ arg₂ =>
      simp [alphaEquivAux, toDeBruijnAux, ihf b₁ b₂ fn₂, iha b₁ b₂ arg₂]

/-- Two named $\lambda$-terms are $\alpha$-equivalent if and only if they have the same canonical
de Bruijn erasure. -/
theorem alphaEquiv_iff_toDeBruijn_eq (t₁ t₂ : LambdaTerm) :
    AlphaEquiv t₁ t₂ ↔ toDeBruijn t₁ = toDeBruijn t₂ :=
  alphaEquivAux_iff_toDeBruijnAux_eq [] [] t₁ t₂

/-- Reflexivity of `AlphaEquiv`. -/
@[simp]
theorem alphaEquiv_refl (t : LambdaTerm) : AlphaEquiv t t := by
  rw [alphaEquiv_iff_toDeBruijn_eq]

/-- Symmetry of `AlphaEquiv`. -/
theorem alphaEquiv_symm {t₁ t₂ : LambdaTerm} (h : AlphaEquiv t₁ t₂) :
    AlphaEquiv t₂ t₁ := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h ⊢
  exact h.symm

/-- Transitivity of `AlphaEquiv`. -/
theorem alphaEquiv_trans {t₁ t₂ t₃ : LambdaTerm}
    (h₁₂ : AlphaEquiv t₁ t₂) (h₂₃ : AlphaEquiv t₂ t₃) :
    AlphaEquiv t₁ t₃ := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h₁₂ h₂₃ ⊢
  exact h₁₂.trans h₂₃

/-- `AlphaEquiv` is an equivalence relation on `LambdaTerm`. -/
theorem alphaEquiv_equivalence : Equivalence AlphaEquiv :=
  ⟨alphaEquiv_refl, alphaEquiv_symm, alphaEquiv_trans⟩

/-- Application preserves `AlphaEquiv` in both arguments. -/
theorem alphaEquiv_app {f₁ f₂ a₁ a₂ : LambdaTerm}
    (hf : AlphaEquiv f₁ f₂) (ha : AlphaEquiv a₁ a₂) :
    AlphaEquiv (.app f₁ a₁) (.app f₂ a₂) := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at hf ha ⊢
  simp only [toDeBruijn, toDeBruijnAux] at hf ha ⊢
  rw [hf, ha]

/-- Free variables of a `DeBruijnTerm`. -/
def DeBruijnTerm.freeVars : DeBruijnTerm → Finset ℕ
  | .bvar _ => ∅
  | .fvar x => {x}
  | .lam body => body.freeVars
  | .app fn arg => fn.freeVars ∪ arg.freeVars

private theorem freeVars_toDeBruijnAux (b : List ℕ) (t : LambdaTerm) :
    (toDeBruijnAux b t).freeVars = t.freeVars.filter (fun x ↦ x ∉ b) := by
  induction t generalizing b with
  | var x =>
    simp only [toDeBruijnAux]
    cases hLookup : boundLookup x b with
    | none =>
      have hxNotMem : x ∉ b := (boundLookup_eq_none_iff x b).mp hLookup
      ext z
      simp only [DeBruijnTerm.freeVars, Finset.mem_singleton, LambdaTerm.freeVars_var,
        Finset.mem_filter]
      constructor
      · rintro rfl
        exact ⟨rfl, hxNotMem⟩
      · exact And.left
    | some k =>
      have hxMem : x ∈ b := by
        by_contra hNot
        have hNone := (boundLookup_eq_none_iff x b).mpr hNot
        rw [hNone] at hLookup
        cases hLookup
      ext z
      simp only [DeBruijnTerm.freeVars, Finset.notMem_empty, LambdaTerm.freeVars_var,
        Finset.mem_filter, Finset.mem_singleton, false_iff, not_and, not_not]
      rintro rfl
      exact hxMem
  | lam x body ih =>
    ext z
    simp only [toDeBruijnAux, DeBruijnTerm.freeVars, ih (x :: b), Finset.mem_filter,
      LambdaTerm.freeVars_lam, Finset.mem_erase, List.mem_cons, not_or]
    tauto
  | app fn arg ihf iha =>
    ext z
    simp [toDeBruijnAux, DeBruijnTerm.freeVars, ihf b, iha b, Finset.mem_filter]
    tauto

private theorem freeVars_toDeBruijn (t : LambdaTerm) :
    (toDeBruijn t).freeVars = t.freeVars := by
  have h := freeVars_toDeBruijnAux [] t
  ext z
  simpa [toDeBruijn] using Finset.ext_iff.mp h z

/-- Alpha-equivalent terms have identical sets of free variables (`paper.tex`, line 330). -/
theorem alphaEquiv_freeVars_eq {t₁ t₂ : LambdaTerm} (h : AlphaEquiv t₁ t₂) :
    t₁.freeVars = t₂.freeVars := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h
  rw [← freeVars_toDeBruijn t₁, ← freeVars_toDeBruijn t₂, h]

/-- Shift bound indices `≥ cutoff` upward by `delta` in a `DeBruijnTerm`. -/
def dbShift (cutoff delta : ℕ) : DeBruijnTerm → DeBruijnTerm
  | .bvar i => if cutoff ≤ i then .bvar (i + delta) else .bvar i
  | .fvar x => .fvar x
  | .lam body => .lam (dbShift (cutoff + 1) delta body)
  | .app fn arg => .app (dbShift cutoff delta fn) (dbShift cutoff delta arg)

/-- Standard de Bruijn substitution replacing `.bvar k` by `arg` and decrementing indices `> k`. -/
def dbSubstBVar (k : ℕ) (arg : DeBruijnTerm) : DeBruijnTerm → DeBruijnTerm
  | .bvar i => if i < k then .bvar i else if i = k then arg else .bvar (i - 1)
  | .fvar x => .fvar x
  | .lam body => .lam (dbSubstBVar (k + 1) (dbShift 0 1 arg) body)
  | .app fn arg' => .app (dbSubstBVar k arg fn) (dbSubstBVar k arg arg')

/-- Swap adjacent bound indices `k` and `k + 1` in a `DeBruijnTerm`. -/
private def dbSwapAdj (k : ℕ) : DeBruijnTerm → DeBruijnTerm
  | .bvar i => if i = k then .bvar (k + 1) else if i = k + 1 then .bvar k else .bvar i
  | .fvar x => .fvar x
  | .lam body => .lam (dbSwapAdj (k + 1) body)
  | .app fn arg => .app (dbSwapAdj k fn) (dbSwapAdj k arg)

/-- Close free variable `x` into `.bvar k` at binder depth `k`. -/
def dbCloseFVar (k x : ℕ) : DeBruijnTerm → DeBruijnTerm
  | .bvar i => if k ≤ i then .bvar (i + 1) else .bvar i
  | .fvar z => if z = x then .bvar k else .fvar z
  | .lam body => .lam (dbCloseFVar (k + 1) x body)
  | .app fn arg => .app (dbCloseFVar k x fn) (dbCloseFVar k x arg)

private theorem toDeBruijnAux_singleton_eq_close (c : List ℕ) (x : ℕ) (t : LambdaTerm) :
    toDeBruijnAux (c ++ [x]) t = dbCloseFVar c.length x (toDeBruijnAux c t) := by
  induction t generalizing c with
  | var z =>
    by_cases hzc : z ∈ c
    · have hEq := boundLookup_append_of_mem [x] hzc
      simp only [toDeBruijnAux, hEq]
      cases hL : boundLookup z c with
      | none =>
        exfalso
        exact (boundLookup_eq_none_iff z c).mp hL hzc
      | some k =>
        have hk : k < c.length := boundLookup_lt_length hL
        have hNotLe : ¬ c.length ≤ k := not_le.mpr hk
        simp [dbCloseFVar, hNotLe]
    · have hEq := boundLookup_append_of_not_mem [x] hzc
      have hNone : boundLookup z c = none := (boundLookup_eq_none_iff z c).mpr hzc
      by_cases hzx : z = x
      · subst hzx
        simp [toDeBruijnAux, hEq, hNone, dbCloseFVar]
      · simp [toDeBruijnAux, hEq, hNone, boundLookup_cons_ne [] hzx, dbCloseFVar, hzx]
  | lam y body ih =>
    simpa [toDeBruijnAux, dbCloseFVar, List.cons_append] using ih (y :: c)
  | app fn arg ihf iha =>
    simp [toDeBruijnAux, dbCloseFVar, ihf c, iha c]

/-- Lambda abstraction preserves `AlphaEquiv` when binding the same variable identifier. -/
theorem alphaEquiv_lam (x : ℕ) {b₁ b₂ : LambdaTerm} (h : AlphaEquiv b₁ b₂) :
    AlphaEquiv (.lam x b₁) (.lam x b₂) := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h ⊢
  simp only [toDeBruijn, toDeBruijnAux]
  have h₁ := toDeBruijnAux_singleton_eq_close [] x b₁
  have h₂ := toDeBruijnAux_singleton_eq_close [] x b₂
  simp only [List.nil_append, List.length_nil] at h₁ h₂
  change toDeBruijnAux [x] b₁ = dbCloseFVar 0 x (toDeBruijn b₁) at h₁
  change toDeBruijnAux [x] b₂ = dbCloseFVar 0 x (toDeBruijn b₂) at h₂
  rw [h₁, h₂, h]

private theorem toDeBruijnAux_insert_unused_aux (c b : List ℕ) (w : ℕ) (N : LambdaTerm)
    (hFresh : w ∉ N.freeVars ∨ w ∈ c) :
    toDeBruijnAux (c ++ w :: b) N = dbShift c.length 1 (toDeBruijnAux (c ++ b) N) := by
  induction N generalizing c with
  | var u =>
    by_cases huc : u ∈ c
    · have h₁ := boundLookup_append_of_mem (w :: b) huc
      have h₂ := boundLookup_append_of_mem b huc
      simp only [toDeBruijnAux, h₁, h₂]
      cases hL : boundLookup u c with
      | none =>
        exfalso
        exact (boundLookup_eq_none_iff u c).mp hL huc
      | some k =>
        have hk : k < c.length := boundLookup_lt_length hL
        have hNotLe : ¬ c.length ≤ k := not_le.mpr hk
        simp [dbShift, hNotLe]
    · have huw : u ≠ w := by
        rintro rfl
        rcases hFresh with hNotFree | hInC
        · simp at hNotFree
        · exact huc hInC
      have h₁ := boundLookup_append_of_not_mem (w :: b) huc
      have h₂ := boundLookup_append_of_not_mem b huc
      rw [boundLookup_cons_ne b huw] at h₁
      simp only [toDeBruijnAux, h₁, h₂]
      cases boundLookup u b with
      | none => rfl
      | some j =>
        simp only [Option.map_some, dbShift]
        have hLe : c.length ≤ c.length + j := Nat.le_add_right _ _
        rw [ite_eq_left hLe]
        congr 1
  | lam z body ih =>
    have hSub : w ∉ body.freeVars ∨ w ∈ z :: c := by
      by_cases hwz : w = z
      · subst hwz
        exact Or.inr List.mem_cons_self
      · rcases hFresh with hNotFree | hInC
        · left
          intro hwBody
          exact hNotFree (Finset.mem_erase.mpr ⟨hwz, hwBody⟩)
        · exact Or.inr (List.mem_cons_of_mem z hInC)
    simpa [toDeBruijnAux, dbShift, List.cons_append] using ih (z :: c) hSub
  | app fn arg ihf iha =>
    have hf : w ∉ fn.freeVars ∨ w ∈ c := by
      rcases hFresh with hNotFree | hInC
      · left
        intro hw
        exact hNotFree (Finset.mem_union_left _ hw)
      · exact Or.inr hInC
    have ha : w ∉ arg.freeVars ∨ w ∈ c := by
      rcases hFresh with hNotFree | hInC
      · left
        intro hw
        exact hNotFree (Finset.mem_union_right _ hw)
      · exact Or.inr hInC
    simp [toDeBruijnAux, dbShift, ihf c hf, iha c ha]

private theorem toDeBruijnAux_cons_unused (b : List ℕ) {w : ℕ} {N : LambdaTerm}
    (hw : w ∉ N.freeVars) :
    toDeBruijnAux (w :: b) N = dbShift 0 1 (toDeBruijnAux b N) :=
  toDeBruijnAux_insert_unused_aux [] b w N (Or.inl hw)

private theorem toDeBruijnAux_shadow_dup_aux (c b : List ℕ) (z : ℕ) (M : LambdaTerm) :
    toDeBruijnAux (c ++ z :: z :: b) M =
      dbShift (c.length + 1) 1 (toDeBruijnAux (c ++ z :: b) M) := by
  induction M generalizing c with
  | var u =>
    by_cases huc : u ∈ c
    · have h₁ := boundLookup_append_of_mem (z :: z :: b) huc
      have h₂ := boundLookup_append_of_mem (z :: b) huc
      simp only [toDeBruijnAux, h₁, h₂]
      cases hL : boundLookup u c with
      | none =>
        exfalso
        exact (boundLookup_eq_none_iff u c).mp hL huc
      | some k =>
        have hk : ¬ c.length + 1 ≤ k := by
          have := boundLookup_lt_length hL
          omega
        simp [dbShift, hk]
    · have h₁ := boundLookup_append_of_not_mem (z :: z :: b) huc
      have h₂ := boundLookup_append_of_not_mem (z :: b) huc
      by_cases huz : u = z
      · subst huz
        simp [toDeBruijnAux, h₁, h₂, dbShift]
      · rw [boundLookup_cons_ne _ huz, boundLookup_cons_ne _ huz] at h₁
        rw [boundLookup_cons_ne _ huz] at h₂
        simp only [toDeBruijnAux, h₁, h₂]
        cases boundLookup u b with
        | none => rfl
        | some j =>
          simp only [Option.map_some, dbShift]
          have hLe : c.length + 1 ≤ c.length + (j + 1) := by omega
          rw [ite_eq_left hLe]
          congr 1
  | lam y body ih =>
    simpa [toDeBruijnAux, dbShift, List.cons_append, Nat.add_assoc] using ih (y :: c)
  | app fn arg ihf iha =>
    simp [toDeBruijnAux, dbShift, ihf c, iha c]

/-- Substituting at `k` cancels shifting by `1` at cutoff `k`. -/
theorem dbSubstBVar_dbShift_cancel (k : ℕ) (arg D : DeBruijnTerm) :
    dbSubstBVar k arg (dbShift k 1 D) = D := by
  induction D generalizing k arg with
  | bvar i =>
    by_cases hik : k ≤ i
    · have hNotLt : ¬ i + 1 < k := by omega
      have hNe : i + 1 ≠ k := by omega
      simp [dbShift, hik, dbSubstBVar, hNotLt, hNe]
    · have hLt : i < k := not_le.mp hik
      simp [dbShift, hik, dbSubstBVar, hLt]
  | fvar _ => rfl
  | lam body ih =>
    simp [dbShift, dbSubstBVar, ih (k + 1)]
  | app fn a ihf iha =>
    simp [dbShift, dbSubstBVar, ihf k arg, iha k arg]

/-- Commutation of unit de Bruijn shifts for `c ≤ k`. -/
theorem dbShift_comm {c k : ℕ} (hck : c ≤ k) (D : DeBruijnTerm) :
    dbShift c 1 (dbShift k 1 D) = dbShift (k + 1) 1 (dbShift c 1 D) := by
  induction D generalizing c k with
  | bvar i =>
    by_cases hki : k ≤ i
    · have hci : c ≤ i := hck.trans hki
      have hki' : k + 1 ≤ i + 1 := by omega
      have hci' : c ≤ i + 1 := by omega
      simp [dbShift, hki, hci, hki', hci']
    · by_cases hci : c ≤ i
      · have hNotKi' : ¬ k + 1 ≤ i + 1 := by omega
        simp [dbShift, hki, hci, hNotKi']
      · have hNotKi' : ¬ k + 1 ≤ i := by omega
        simp [dbShift, hki, hci, hNotKi']
  | fvar _ => rfl
  | lam body ih =>
    simp [dbShift, ih (Nat.succ_le_succ hck)]
  | app fn arg ihf iha =>
    simp [dbShift, ihf hck, iha hck]

private theorem dbSubstBVar_dbSwapAdj (k : ℕ) (A D : DeBruijnTerm) :
    dbSubstBVar k (dbShift k 1 A) (dbSwapAdj k D) =
      dbSubstBVar (k + 1) (dbShift k 1 A) D := by
  induction D generalizing k A with
  | bvar i =>
    rcases lt_trichotomy i k with hLt | hEq | hGt
    · have hNe1 : i ≠ k := by omega
      have hNe2 : i ≠ k + 1 := by omega
      have hLt2 : i < k + 1 := by omega
      simp [dbSwapAdj, dbSubstBVar, hLt, hLt2, hNe1, hNe2]
    · subst hEq
      simp [dbSwapAdj, dbSubstBVar]
    · by_cases hi : i = k + 1
      · subst hi
        simp [dbSwapAdj, dbSubstBVar]
      · have hNe1 : i ≠ k := by omega
        have hNotLt1 : ¬ i < k := by omega
        have hNotLt2 : ¬ i < k + 1 := by omega
        simp [dbSwapAdj, dbSubstBVar, hNe1, hi, hNotLt1, hNotLt2]
  | fvar _ => rfl
  | lam body ih =>
    simp only [dbSwapAdj, dbSubstBVar]
    congr 1
    rw [dbShift_comm (Nat.zero_le k) A]
    exact ih (k + 1) (dbShift 0 1 A)
  | app fn arg ihf iha =>
    simp [dbSwapAdj, dbSubstBVar, ihf k A, iha k A]

private theorem toDeBruijnAux_swap_binders_aux (c b : List ℕ) {y z : ℕ} (hyz : y ≠ z)
    (M : LambdaTerm) :
    toDeBruijnAux (c ++ z :: y :: b) M =
      dbSwapAdj c.length (toDeBruijnAux (c ++ y :: z :: b) M) := by
  induction M generalizing c with
  | var u =>
    by_cases huc : u ∈ c
    · have h₁ := boundLookup_append_of_mem (z :: y :: b) huc
      have h₂ := boundLookup_append_of_mem (y :: z :: b) huc
      simp only [toDeBruijnAux, h₁, h₂]
      cases hL : boundLookup u c with
      | none =>
        exfalso
        exact (boundLookup_eq_none_iff u c).mp hL huc
      | some i =>
        have hi : i < c.length := boundLookup_lt_length hL
        have hNe1 : i ≠ c.length := by omega
        have hNe2 : i ≠ c.length + 1 := by omega
        simp [dbSwapAdj, hNe1, hNe2]
    · have h₁ := boundLookup_append_of_not_mem (z :: y :: b) huc
      have h₂ := boundLookup_append_of_not_mem (y :: z :: b) huc
      by_cases huz : u = z
      · subst huz
        have huy : u ≠ y := Ne.symm hyz
        rw [boundLookup_cons_same] at h₁
        rw [boundLookup_cons_ne _ huy, boundLookup_cons_same] at h₂
        simp [toDeBruijnAux, h₁, h₂, dbSwapAdj]
      · by_cases huy : u = y
        · rw [huy] at h₁ h₂ ⊢
          rw [boundLookup_cons_ne _ hyz, boundLookup_cons_same] at h₁
          rw [boundLookup_cons_same] at h₂
          simp [toDeBruijnAux, h₁, h₂, dbSwapAdj]
        · rw [boundLookup_cons_ne _ huz, boundLookup_cons_ne _ huy] at h₁
          rw [boundLookup_cons_ne _ huy, boundLookup_cons_ne _ huz] at h₂
          simp only [toDeBruijnAux, h₁, h₂]
          cases boundLookup u b with
          | none => rfl
          | some j =>
            simp only [Option.map_some, dbSwapAdj]
            have hNe1 : c.length + (j + 1 + 1) ≠ c.length := by omega
            have hNe2 : c.length + (j + 1 + 1) ≠ c.length + 1 := by omega
            rw [ite_eq_right hNe1, ite_eq_right hNe2]
  | lam w body ih =>
    simpa [toDeBruijnAux, dbSwapAdj, List.cons_append] using ih (w :: c)
  | app fn arg ihf iha =>
    simp [toDeBruijnAux, dbSwapAdj, ihf c, iha c]

private theorem toDeBruijnAux_shadow_other (c b : List ℕ) {y y' : ℕ} {sub : LambdaTerm}
    (hyc : y ∈ c) (hy'c : y' ∉ c) (hy'Sub : y' ∉ sub.allVars) :
    toDeBruijnAux (c ++ y' :: b) sub = toDeBruijnAux (c ++ y :: b) sub := by
  induction sub generalizing c with
  | var u =>
    have huy' : u ≠ y' := by
      rintro rfl
      exact hy'Sub (Finset.mem_singleton_self u)
    by_cases huc : u ∈ c
    · simp [toDeBruijnAux, boundLookup_append_of_mem _ huc]
    · have huy : u ≠ y := by
        rintro rfl
        exact huc hyc
      have h₁ := boundLookup_append_of_not_mem (y' :: b) huc
      have h₂ := boundLookup_append_of_not_mem (y :: b) huc
      rw [boundLookup_cons_ne _ huy'] at h₁
      rw [boundLookup_cons_ne _ huy] at h₂
      simp [toDeBruijnAux, h₁, h₂]
  | lam w body ih =>
    have hy'w : y' ≠ w := by
      rintro rfl
      exact hy'Sub (Finset.mem_insert_self y' _)
    have hy'Body : y' ∉ body.allVars := fun h ↦ hy'Sub (Finset.mem_insert_of_mem h)
    have hy'Cons : y' ∉ w :: c := by simp [hy'w, hy'c]
    simpa [toDeBruijnAux, List.cons_append] using
      ih (w :: c) (List.mem_cons_of_mem w hyc) hy'Cons hy'Body
  | app fn arg ihf iha =>
    have hf : y' ∉ fn.allVars := fun h ↦ hy'Sub (Finset.mem_union_left _ h)
    have ha : y' ∉ arg.allVars := fun h ↦ hy'Sub (Finset.mem_union_right _ h)
    simp [toDeBruijnAux, ihf c hyc hy'c hf, iha c hyc hy'c ha]

private theorem toDeBruijnAux_rawSubst_fresh_aux (c b : List ℕ) {y y' : ℕ} {body : LambdaTerm}
    (hyc : y ∉ c) (hy'c : y' ∉ c) (hy'Body : y' ∉ body.allVars) :
    toDeBruijnAux (c ++ y' :: b) (rawSubst body y (.var y')) =
      toDeBruijnAux (c ++ y :: b) body := by
  induction body generalizing c with
  | var u =>
    by_cases huy : u = y
    · rw [huy]
      have h₁ := boundLookup_append_of_not_mem (y' :: b) hy'c
      have h₂ := boundLookup_append_of_not_mem (y :: b) hyc
      simp [rawSubst, toDeBruijnAux, h₁, h₂]
    · have huy' : u ≠ y' := by
        rintro rfl
        exact hy'Body (Finset.mem_singleton_self u)
      simp only [rawSubst, huy, ite_false]
      by_cases huc : u ∈ c
      · simp [toDeBruijnAux, boundLookup_append_of_mem _ huc]
      · have h₁ := boundLookup_append_of_not_mem (y' :: b) huc
        have h₂ := boundLookup_append_of_not_mem (y :: b) huc
        rw [boundLookup_cons_ne _ huy'] at h₁
        rw [boundLookup_cons_ne _ huy] at h₂
        simp [toDeBruijnAux, h₁, h₂]
  | lam w sub ih =>
    have hy'w : y' ≠ w := by
      rintro rfl
      exact hy'Body (Finset.mem_insert_self y' _)
    have hy'Sub : y' ∉ sub.allVars := fun h ↦ hy'Body (Finset.mem_insert_of_mem h)
    have hy'Cons : y' ∉ w :: c := by simp [hy'w, hy'c]
    by_cases hwy : w = y
    · subst hwy
      simp only [rawSubst, ite_true, toDeBruijnAux]
      congr 1
      simpa [List.cons_append] using
        toDeBruijnAux_shadow_other (w :: c) b List.mem_cons_self hy'Cons hy'Sub
    · have hyCons : y ∉ w :: c := by simp [Ne.symm hwy, hyc]
      simp only [rawSubst, hwy, ite_false, toDeBruijnAux]
      congr 1
      simpa [List.cons_append] using ih (w :: c) hyCons hy'Cons hy'Sub
  | app fn arg ihf iha =>
    have hf : y' ∉ fn.allVars := fun h ↦ hy'Body (Finset.mem_union_left _ h)
    have ha : y' ∉ arg.allVars := fun h ↦ hy'Body (Finset.mem_union_right _ h)
    simp [rawSubst, toDeBruijnAux, ihf c hyc hy'c hf, iha c hyc hy'c ha]

/-- Exact de Bruijn characterization of `caSubstWithIds`: under any valid ban list `ids`, capture-
avoiding substitution computes standard nameless de Bruijn $\beta$-substitution at every enclosing
binder stack `b`. -/
theorem toDeBruijnAux_caSubstWithIds {ids : List ℕ} (b : List ℕ) {t : LambdaTerm}
    {x : ℕ} {s : LambdaTerm} (hValid : ValidSubstIds ids t x s) :
    toDeBruijnAux b (caSubstWithIds ids t x s) =
      dbSubstBVar 0 (toDeBruijnAux b s) (toDeBruijnAux (x :: b) t) := by
  suffices ∀ n : ℕ, ∀ (t : LambdaTerm) (ids : List ℕ) (b : List ℕ),
      t.height = n → ValidSubstIds ids t x s →
      toDeBruijnAux b (caSubstWithIds ids t x s) =
        dbSubstBVar 0 (toDeBruijnAux b s) (toDeBruijnAux (x :: b) t) by
    exact this t.height t ids b rfl hValid
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ids b hHeight hVal
    cases t with
    | var z =>
      by_cases hzx : z = x
      · subst hzx
        simp [toDeBruijnAux, dbSubstBVar]
      · simp only [caSubstWithIds_var, hzx, ite_false, toDeBruijnAux,
          boundLookup_cons_ne b hzx]
        cases boundLookup z b with
        | none => rfl
        | some j => simp [dbSubstBVar]
    | app fn arg =>
      have hFnLt : fn.height < n := by
        rw [← hHeight, LambdaTerm.height_app]
        omega
      have hArgLt : arg.height < n := by
        rw [← hHeight, LambdaTerm.height_app]
        omega
      have hValFn : ValidSubstIds ids fn x s :=
        ⟨fun v hv ↦ hVal.1 v (Finset.mem_union_left _ hv), hVal.2.1, hVal.2.2⟩
      have hValArg : ValidSubstIds ids arg x s :=
        ⟨fun v hv ↦ hVal.1 v (Finset.mem_union_right _ hv), hVal.2.1, hVal.2.2⟩
      simp [toDeBruijnAux, dbSubstBVar,
        ih fn.height hFnLt fn ids b rfl hValFn,
        ih arg.height hArgLt arg ids b rfl hValArg]
    | lam y body =>
      have hBodyLt : body.height < n := by
        rw [← hHeight, LambdaTerm.height_lam]
        omega
      by_cases hyx : y = x
      · subst hyx
        simp only [caSubstWithIds_lam_same, toDeBruijnAux, dbSubstBVar]
        congr 1
        have hDup := toDeBruijnAux_shadow_dup_aux [] b y body
        simp only [List.nil_append, List.length_nil, Nat.zero_add] at hDup
        rw [hDup, dbSubstBVar_dbShift_cancel]
      · by_cases hyFree : y ∈ s.freeVars
        · rw [caSubstWithIds_lam_mem ids body s hyx hyFree]
          set y' := freshVar ids
          have hy'NotMem : y' ∉ ids := freshVar_not_mem ids
          have hy'x : y' ≠ x := fun hEq ↦ hy'NotMem (hEq ▸ hVal.2.2)
          have hy'NotFree : y' ∉ s.freeVars := fun hMem ↦ hy'NotMem (hVal.2.1 y' hMem)
          have hy'Body : y' ∉ body.allVars :=
            fun hMem ↦ hy'NotMem (hVal.1 y' (Finset.mem_insert_of_mem hMem))
          have hRenamedHeight : (rawSubst body y (.var y')).height = body.height :=
            height_rawSubst_var body y y'
          have hValRenamed : ValidSubstIds (y' :: ids) (rawSubst body y (.var y')) x s := by
            refine ⟨?_, fun v hv ↦ List.mem_cons_of_mem y' (hVal.2.1 v hv),
              List.mem_cons_of_mem y' hVal.2.2⟩
            intro v hv
            rcases Finset.mem_insert.mp (allVars_rawSubst_var_subset body y y' hv) with rfl | hvB
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem y' (hVal.1 v (Finset.mem_insert_of_mem hvB))
          simp only [toDeBruijnAux, dbSubstBVar]
          congr 1
          rw [ih _ (hRenamedHeight.symm ▸ hBodyLt) _ (y' :: ids) (y' :: b) rfl hValRenamed]
          rw [toDeBruijnAux_cons_unused b hy'NotFree]
          have hSwap := toDeBruijnAux_swap_binders_aux [] b hy'x (rawSubst body y (.var y'))
          simp only [List.nil_append, List.length_nil] at hSwap
          rw [hSwap, dbSubstBVar_dbSwapAdj]
          congr 1
          exact toDeBruijnAux_rawSubst_fresh_aux [] (x :: b)
            List.not_mem_nil List.not_mem_nil hy'Body
        · rw [caSubstWithIds_lam_not_mem ids body s hyx hyFree]
          have hValBody : ValidSubstIds ids body x s :=
            ⟨fun v hv ↦ hVal.1 v (Finset.mem_insert_of_mem hv), hVal.2.1, hVal.2.2⟩
          simp only [toDeBruijnAux, dbSubstBVar]
          congr 1
          rw [ih body.height hBodyLt body ids (y :: b) rfl hValBody]
          rw [toDeBruijnAux_cons_unused b hyFree]
          have hSwap := toDeBruijnAux_swap_binders_aux [] b hyx body
          simp only [List.nil_append, List.length_nil] at hSwap
          rw [hSwap, dbSubstBVar_dbSwapAdj]

/-- Top-level de Bruijn erasure of `caSubst t x s`. -/
theorem toDeBruijn_caSubst (t : LambdaTerm) (x : ℕ) (s : LambdaTerm) :
    toDeBruijn (caSubst t x s) =
      dbSubstBVar 0 (toDeBruijn s) (dbCloseFVar 0 x (toDeBruijn t)) := by
  have hMain := toDeBruijnAux_caSubstWithIds [] (defaultSubstIds_valid t x s)
  have hClose := toDeBruijnAux_singleton_eq_close [] x t
  simp only [List.nil_append, List.length_nil] at hClose
  change toDeBruijn (caSubst t x s) =
    dbSubstBVar 0 (toDeBruijn s) (toDeBruijnAux [x] t) at hMain
  change toDeBruijnAux [x] t = dbCloseFVar 0 x (toDeBruijn t) at hClose
  rw [hMain, hClose]

/-- Ban-list invariance of `caSubstWithIds` (`paper.tex`, line 404): any two valid ban lists
produce $\alpha$-equivalent results. -/
theorem alphaEquiv_caSubstWithIds {ids₁ ids₂ : List ℕ} {t : LambdaTerm} {x : ℕ}
    {s : LambdaTerm} (h₁ : ValidSubstIds ids₁ t x s) (h₂ : ValidSubstIds ids₂ t x s) :
    AlphaEquiv (caSubstWithIds ids₁ t x s) (caSubstWithIds ids₂ t x s) := by
  rw [alphaEquiv_iff_toDeBruijn_eq]
  simp only [toDeBruijn]
  rw [toDeBruijnAux_caSubstWithIds [] h₁, toDeBruijnAux_caSubstWithIds [] h₂]

/-- Extending `defaultSubstIds t x s` to any larger ban list `ids` produces an $\alpha$-equivalent
capture-avoiding substitution (`paper.tex`, line 404). -/
theorem alphaEquiv_caSubstWithIds_of_superset {ids : List ℕ} {t : LambdaTerm} {x : ℕ}
    {s : LambdaTerm} (hSub : ∀ v ∈ defaultSubstIds t x s, v ∈ ids) :
    AlphaEquiv (caSubstWithIds ids t x s) (caSubst t x s) := by
  have hDef := defaultSubstIds_valid t x s
  have hIds : ValidSubstIds ids t x s :=
    ⟨fun v hv ↦ hSub v (by simp [defaultSubstIds, hv]),
     fun v hv ↦ hSub v (by simp [defaultSubstIds, s.freeVars_subset_allVars hv]),
     hSub x (by simp [defaultSubstIds])⟩
  exact alphaEquiv_caSubstWithIds hIds hDef

/-- Alpha-equivalence congruence of capture-avoiding substitution (`paper.tex`, lines 404–405). -/
theorem alphaEquiv_caSubst {t₁ t₂ s₁ s₂ : LambdaTerm} {x : ℕ}
    (ht : AlphaEquiv t₁ t₂) (hs : AlphaEquiv s₁ s₂) :
    AlphaEquiv (caSubst t₁ x s₁) (caSubst t₂ x s₂) := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at ht hs ⊢
  rw [toDeBruijn_caSubst, toDeBruijn_caSubst, ht, hs]

/-- Height of a `DeBruijnTerm`. -/
def DeBruijnTerm.height : DeBruijnTerm → ℕ
  | .bvar _ => 0
  | .fvar _ => 0
  | .lam body => body.height + 1
  | .app fn arg => max fn.height arg.height + 1

private theorem height_toDeBruijnAux (b : List ℕ) (t : LambdaTerm) :
    (toDeBruijnAux b t).height = t.height := by
  induction t generalizing b with
  | var x =>
    simp only [toDeBruijnAux, LambdaTerm.height_var]
    cases boundLookup x b <;> rfl
  | lam x body ih =>
    simp [toDeBruijnAux, DeBruijnTerm.height, ih (x :: b)]
  | app fn arg ihf iha =>
    simp [toDeBruijnAux, DeBruijnTerm.height, ihf b, iha b]

/-- Alpha-equivalent terms have equal syntactic height. -/
theorem alphaEquiv_height_eq {t₁ t₂ : LambdaTerm} (h : AlphaEquiv t₁ t₂) :
    t₁.height = t₂.height := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h
  have h₁ := height_toDeBruijnAux [] t₁
  have h₂ := height_toDeBruijnAux [] t₂
  change (toDeBruijn t₁).height = t₁.height at h₁
  change (toDeBruijn t₂).height = t₂.height at h₂
  rw [← h₁, ← h₂, h]

private theorem freeVars_dbShift (cutoff delta : ℕ) (D : DeBruijnTerm) :
    (dbShift cutoff delta D).freeVars = D.freeVars := by
  induction D generalizing cutoff with
  | bvar i =>
    simp only [dbShift]
    split_ifs <;> rfl
  | fvar _ => rfl
  | lam body ih => exact ih (cutoff + 1)
  | app fn arg ihf iha => simp [dbShift, DeBruijnTerm.freeVars, ihf cutoff, iha cutoff]

private theorem freeVars_dbSubstBVar_dbCloseFVar (k x : ℕ) (S D : DeBruijnTerm) :
    (dbSubstBVar k S (dbCloseFVar k x D)).freeVars =
      if x ∈ D.freeVars then D.freeVars.erase x ∪ S.freeVars else D.freeVars := by
  induction D generalizing k S with
  | bvar i =>
    by_cases hki : k ≤ i
    · have hNotLt : ¬ i + 1 < k := by omega
      have hNe : i + 1 ≠ k := by omega
      simp [dbCloseFVar, hki, dbSubstBVar, hNotLt, hNe, DeBruijnTerm.freeVars]
    · have hLt : i < k := not_le.mp hki
      simp [dbCloseFVar, hki, dbSubstBVar, hLt, DeBruijnTerm.freeVars]
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx
      simp [dbCloseFVar, dbSubstBVar, DeBruijnTerm.freeVars]
    · have hxz : x ≠ z := Ne.symm hzx
      simp [dbCloseFVar, dbSubstBVar, DeBruijnTerm.freeVars, hzx, hxz]
  | lam body ih =>
    simp only [dbCloseFVar, dbSubstBVar, DeBruijnTerm.freeVars]
    rw [ih (k + 1) (dbShift 0 1 S), freeVars_dbShift]
    rfl
  | app fn arg ihf iha =>
    simp only [dbCloseFVar, dbSubstBVar, DeBruijnTerm.freeVars,
      ihf k S, iha k S]
    ext z
    by_cases hzx : z = x
    · subst hzx
      by_cases hxf : z ∈ fn.freeVars <;> by_cases hxa : z ∈ arg.freeVars <;>
        simp [hxf, hxa]
    · by_cases hxf : x ∈ fn.freeVars <;> by_cases hxa : x ∈ arg.freeVars <;>
        simp [hxf, hxa, hzx] <;> tauto

/-- Exact free-variable characterization of capture-avoiding substitution `caSubst`: no free
variable of `s` is ever captured by binders of `t`. -/
theorem freeVars_caSubst (t : LambdaTerm) (x : ℕ) (s : LambdaTerm) :
    (caSubst t x s).freeVars =
      if x ∈ t.freeVars then t.freeVars.erase x ∪ s.freeVars else t.freeVars := by
  rw [← freeVars_toDeBruijn (caSubst t x s), toDeBruijn_caSubst,
    freeVars_dbSubstBVar_dbCloseFVar, freeVars_toDeBruijn t, freeVars_toDeBruijn s]

/-- Unfolding equation for `caSubst`. -/
theorem caSubst_def (t : LambdaTerm) (x : ℕ) (t' : LambdaTerm) :
    caSubst t x t' = caSubstWithIds (defaultSubstIds t x t') t x t' := rfl

/-- Step equation for `boundLookup` on a non-empty binder stack. -/
theorem boundLookup_cons (x y : ℕ) (rest : List ℕ) :
    boundLookup x (y :: rest) = if x = y then some 0 else (boundLookup x rest).map Nat.succ := rfl

/-- Unfolding equation for `toDeBruijn`. -/
theorem toDeBruijn_def (t : LambdaTerm) :
    toDeBruijn t = toDeBruijnAux [] t := rfl

@[simp] theorem toDeBruijnAux_var (b : List ℕ) (x : ℕ) :
    toDeBruijnAux b (.var x) =
      match boundLookup x b with | some k => .bvar k | none => .fvar x := rfl
@[simp] theorem toDeBruijnAux_lam (b : List ℕ) (x : ℕ) (body : LambdaTerm) :
    toDeBruijnAux b (.lam x body) = .lam (toDeBruijnAux (x :: b) body) := rfl
@[simp] theorem toDeBruijnAux_app (b : List ℕ) (fn arg : LambdaTerm) :
    toDeBruijnAux b (.app fn arg) = .app (toDeBruijnAux b fn) (toDeBruijnAux b arg) := rfl

@[simp] theorem dbShift_bvar (c d i : ℕ) :
    dbShift c d (.bvar i) = if c ≤ i then .bvar (i + d) else .bvar i := rfl
@[simp] theorem dbShift_fvar (c d x : ℕ) : dbShift c d (.fvar x) = .fvar x := rfl
@[simp] theorem dbShift_lam (c d : ℕ) (b : DeBruijnTerm) :
    dbShift c d (.lam b) = .lam (dbShift (c + 1) d b) := rfl
@[simp] theorem dbShift_app (c d : ℕ) (f a : DeBruijnTerm) :
    dbShift c d (.app f a) = .app (dbShift c d f) (dbShift c d a) := rfl

@[simp] theorem dbSubstBVar_bvar (k : ℕ) (arg : DeBruijnTerm) (i : ℕ) :
    dbSubstBVar k arg (.bvar i) = if i < k then .bvar i else if i = k then arg else .bvar (i - 1) :=
  rfl
@[simp] theorem dbSubstBVar_fvar (k : ℕ) (arg : DeBruijnTerm) (x : ℕ) :
    dbSubstBVar k arg (.fvar x) = .fvar x := rfl
@[simp] theorem dbSubstBVar_lam (k : ℕ) (arg b : DeBruijnTerm) :
    dbSubstBVar k arg (.lam b) = .lam (dbSubstBVar (k + 1) (dbShift 0 1 arg) b) := rfl
@[simp] theorem dbSubstBVar_app (k : ℕ) (arg f a : DeBruijnTerm) :
    dbSubstBVar k arg (.app f a) = .app (dbSubstBVar k arg f) (dbSubstBVar k arg a) := rfl

@[simp] theorem dbCloseFVar_bvar (k x i : ℕ) :
    dbCloseFVar k x (.bvar i) = if k ≤ i then .bvar (i + 1) else .bvar i := rfl
@[simp] theorem dbCloseFVar_fvar (k x z : ℕ) :
    dbCloseFVar k x (.fvar z) = if z = x then .bvar k else .fvar z := rfl
@[simp] theorem dbCloseFVar_lam (k x : ℕ) (b : DeBruijnTerm) :
    dbCloseFVar k x (.lam b) = .lam (dbCloseFVar (k + 1) x b) := rfl
@[simp] theorem dbCloseFVar_app (k x : ℕ) (f a : DeBruijnTerm) :
    dbCloseFVar k x (.app f a) = .app (dbCloseFVar k x f) (dbCloseFVar k x a) := rfl

end Papers.arxiv_2609_34883

end
