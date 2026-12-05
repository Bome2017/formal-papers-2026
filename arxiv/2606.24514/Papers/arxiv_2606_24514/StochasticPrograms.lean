module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2606_24514.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Stochastic Programs: Bookkeeping, Wire Factorization, and Probabilistic Semantics

This module formalizes Section 3 (`\label{sec:programs}` in `sections/stochastic.tex`) of
*Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition*
(`arXiv:2606.24514v1`) on top of the syntax and deterministic semantics in
`Papers.arxiv_2606_24514.Defs`, using standard Lean axioms:

* Variable lists $\mathrm{Var}(\mathrm{AST}(e))$ (`Expr.astLeaves`) and $\mathrm{Var}(e)$
  (`Expr.varList`), cardinalities $M_e \le N_e$ (`numVars_le_numAstLeaves`), and surjectivity of
  the leaf-variable map (`Expr.surjective_leafVarIdx`).
* Structural duplication (`copyVal`, `copyCoord`) and transposition (`swapVal`, `swapCoord`)
  wiring (`BookkeepingWire`), wire factorization of any surjective coordinate pullback
  (`exists_bookkeepingWire_of_surjective`) and of `Expr.bookkeepingGen` / `Expr.bookkeeping`
  (`Expr.exists_bookkeepingWire`), and agreement of the two-step local deterministic semantics
  with full evaluation (`dsemLocal_restrictVars`).
* Pushforward probabilistic semantics (`Expr.psemLocal`, `Expr.psem`), the worked example
  $X_1 \div (X_1 + X_2)$ under the canonical product uniform measure `unif01ProdUnif23`
  (`xDivXAddY_psem_unif01ProdUnif23_Iio`, `\eqref{eq:pushfwd_example}`), test measurability
  (`Test.measurableSet_dsem`), guard restriction `zeroGuard` and its density-indicator formula
  (`zeroGuard_withDensity`), and conditional program semantics (`Prog.psem`,
  `Prog.psem_eq_map_dsem`, `\eqref{eq:sem_ite}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2606_24514

variable {k : ℕ}

/-! ### AST Leaf Lists and Variable Counts -/

/-- The list $\mathrm{Var}(\mathrm{AST}(e))$ of variables occurring at the leaves of the
abstract syntax tree of `e`, ordered from left to right. -/
def Expr.astLeaves : Expr k → List (Fin k)
  | .var i => [i]
  | .const _ => []
  | .add e₁ e₂ => e₁.astLeaves ++ e₂.astLeaves
  | .sub e₁ e₂ => e₁.astLeaves ++ e₂.astLeaves
  | .mul e₁ e₂ => e₁.astLeaves ++ e₂.astLeaves
  | .div e₁ e₂ => e₁.astLeaves ++ e₂.astLeaves
  | .sqrt e => e.astLeaves

@[simp] theorem Expr.astLeaves_var (i : Fin k) : (Expr.var i).astLeaves = [i] := by rfl
@[simp] theorem Expr.astLeaves_const (c : ℝ) : (Expr.const (k := k) c).astLeaves = [] := by rfl
@[simp] theorem Expr.astLeaves_add (e₁ e₂ : Expr k) :
    (e₁.add e₂).astLeaves = e₁.astLeaves ++ e₂.astLeaves := by rfl
@[simp] theorem Expr.astLeaves_sub (e₁ e₂ : Expr k) :
    (e₁.sub e₂).astLeaves = e₁.astLeaves ++ e₂.astLeaves := by rfl
@[simp] theorem Expr.astLeaves_mul (e₁ e₂ : Expr k) :
    (e₁.mul e₂).astLeaves = e₁.astLeaves ++ e₂.astLeaves := by rfl
@[simp] theorem Expr.astLeaves_div (e₁ e₂ : Expr k) :
    (e₁.div e₂).astLeaves = e₁.astLeaves ++ e₂.astLeaves := by rfl
@[simp] theorem Expr.astLeaves_sqrt (e : Expr k) : e.sqrt.astLeaves = e.astLeaves := by rfl

/-- The number $N_e = |\mathrm{Var}(\mathrm{AST}(e))|$ of variable leaves in `AST(e)`. -/
abbrev Expr.numAstLeaves (e : Expr k) : ℕ := e.astLeaves.length

theorem Expr.numAstLeaves_def (e : Expr k) : e.numAstLeaves = e.astLeaves.length := by rfl
@[simp] theorem Expr.numAstLeaves_var (i : Fin k) : (Expr.var i).numAstLeaves = 1 := by
  simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_const (c : ℝ) : (Expr.const (k := k) c).numAstLeaves = 0 := by
  simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_add (e₁ e₂ : Expr k) :
    (e₁.add e₂).numAstLeaves = e₁.numAstLeaves + e₂.numAstLeaves := by simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_sub (e₁ e₂ : Expr k) :
    (e₁.sub e₂).numAstLeaves = e₁.numAstLeaves + e₂.numAstLeaves := by simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_mul (e₁ e₂ : Expr k) :
    (e₁.mul e₂).numAstLeaves = e₁.numAstLeaves + e₂.numAstLeaves := by simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_div (e₁ e₂ : Expr k) :
    (e₁.div e₂).numAstLeaves = e₁.numAstLeaves + e₂.numAstLeaves := by simp [Expr.numAstLeaves]
@[simp] theorem Expr.numAstLeaves_sqrt (e : Expr k) :
    e.sqrt.numAstLeaves = e.numAstLeaves := by simp [Expr.numAstLeaves]

/-- The finite set of distinct variables occurring in `e`. -/
def Expr.varFinset (e : Expr k) : Finset (Fin k) := e.astLeaves.toFinset

theorem Expr.varFinset_def (e : Expr k) : e.varFinset = e.astLeaves.toFinset := by rfl

@[simp] theorem Expr.mem_varFinset_iff_mem_astLeaves {e : Expr k} {i : Fin k} :
    i ∈ e.varFinset ↔ i ∈ e.astLeaves := by
  rw [Expr.varFinset_def, List.mem_toFinset]

/-- The sorted list $\mathrm{Var}(e)$ of distinct variables occurring in `e`. -/
def Expr.varList (e : Expr k) : List (Fin k) := e.varFinset.sort (· ≤ ·)

theorem Expr.varList_def (e : Expr k) : e.varList = e.varFinset.sort (· ≤ ·) := by rfl

/-- The number $M_e = |\mathrm{Var}(e)|$ of distinct variables occurring in `e`. -/
abbrev Expr.numVars (e : Expr k) : ℕ := e.varList.length

theorem Expr.numVars_def (e : Expr k) : e.numVars = e.varList.length := by rfl

/-- The number $M_e$ of distinct variables in `e` equals the cardinality of `e.varFinset`. -/
theorem Expr.numVars_eq_card_varFinset (e : Expr k) : e.numVars = e.varFinset.card := by
  rw [Expr.numVars_def, Expr.varList_def, Finset.length_sort]

/-- A variable belongs to $\mathrm{Var}(e)$ iff it occurs at a leaf of $\mathrm{AST}(e)$. -/
@[simp] theorem mem_varList_iff_mem_astLeaves {e : Expr k} {i : Fin k} :
    i ∈ e.varList ↔ i ∈ e.astLeaves := by
  rw [Expr.varList_def, Finset.mem_sort, Expr.mem_varFinset_iff_mem_astLeaves]

/-- The ordered variable list $\mathrm{Var}(e)$ contains no duplicate variables. -/
theorem nodup_varList (e : Expr k) : e.varList.Nodup := by
  rw [Expr.varList_def]; exact e.varFinset.sort_nodup (· ≤ ·)

/-- The distinct variable count $M_e$ is at most the AST leaf count $N_e$. -/
theorem numVars_le_numAstLeaves (e : Expr k) : e.numVars ≤ e.numAstLeaves := by
  rw [Expr.numVars_eq_card_varFinset, Expr.varFinset_def, Expr.numAstLeaves_def]
  exact List.toFinset_card_le e.astLeaves

/-! ### Structural Copy/Swap Maps and Bookkeeping Wire Factorization -/

/-- The structural diagonal duplication map $\mathsf{copy}(x) = (x, x)$. -/
def copyVal {α : Type*} (x : α) : α × α := (x, x)

@[simp] theorem copyVal_apply {α : Type*} (x : α) : copyVal x = (x, x) := by rfl

/-- The structural transposition map $\mathsf{swap}(x, y) = (y, x)$. -/
def swapVal {α : Type*} (p : α × α) : α × α := Prod.swap p

@[simp] theorem swapVal_apply {α : Type*} (p : α × α) : swapVal p = Prod.swap p := by rfl

/-- Elementary coordinate copy built from `copyVal`: duplicates coordinate `i` via `copyVal (v i)`
and appends the duplicate at `Fin.last n`. -/
def copyCoord {α : Type*} {n : ℕ} (i : Fin n) (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.snoc (fun j ↦ if j = i then (copyVal (v i)).1 else v j) (copyVal (v i)).2

theorem copyCoord_def {α : Type*} {n : ℕ} (i : Fin n) (v : Fin n → α) :
    copyCoord i v =
      Fin.snoc (fun j ↦ if j = i then (copyVal (v i)).1 else v j) (copyVal (v i)).2 := by rfl

@[simp] theorem copyCoord_castSucc {α : Type*} {n : ℕ} (i j : Fin n) (v : Fin n → α) :
    copyCoord i v j.castSucc = v j := by
  rw [copyCoord_def, Fin.snoc_castSucc, copyVal_apply]
  split_ifs with h
  · rw [h]
  · rfl

@[simp] theorem copyCoord_last {α : Type*} {n : ℕ} (i : Fin n) (v : Fin n → α) :
    copyCoord i v (Fin.last n) = v i := by
  rw [copyCoord_def, Fin.snoc_last, copyVal_apply]

/-- Elementary coordinate transposition built from `swapVal`: exchanges coordinates `i` and `j`
via `swapVal (v i, v j)`. -/
def swapCoord {α : Type*} {n : ℕ} (i j : Fin n) (v : Fin n → α) : Fin n → α :=
  fun l ↦
    if l = i then (swapVal (v i, v j)).1
    else if l = j then (swapVal (v i, v j)).2
    else v l

theorem swapCoord_def {α : Type*} {n : ℕ} (i j : Fin n) (v : Fin n → α) :
    swapCoord i j v = fun l ↦
      if l = i then (swapVal (v i, v j)).1
      else if l = j then (swapVal (v i, v j)).2
      else v l := by rfl

/-- Applying `swapCoord i j` reindexes a tuple by the transposition `Equiv.swap i j`. -/
@[simp] theorem swapCoord_apply {α : Type*} {n : ℕ} (i j l : Fin n) (v : Fin n → α) :
    swapCoord i j v l = v (Equiv.swap i j l) := by
  rw [swapCoord_def]
  by_cases hli : l = i
  · subst hli; simp [Equiv.swap_apply_left]
  · by_cases hlj : l = j
    · subst hlj; simp [hli, Equiv.swap_apply_right]
    · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- Formal wiring expressions from `n` inputs to `m` outputs generated by identity, elementary
coordinate copies (`copyCoord`), elementary coordinate swaps (`swapCoord`), and sequential
composition. -/
inductive BookkeepingWire : ℕ → ℕ → Type
  /-- Identity wiring on `n` coordinates. -/
  | id (n : ℕ) : BookkeepingWire n n
  /-- Duplicate coordinate `i` via `copyCoord i`. -/
  | copy {n : ℕ} (i : Fin n) : BookkeepingWire n (n + 1)
  /-- Exchange coordinates `i` and `j` via `swapCoord i j`. -/
  | swap {n : ℕ} (i j : Fin n) : BookkeepingWire n n
  /-- Sequential composition: apply `w₁`, then `w₂`. -/
  | comp {n p m : ℕ} (w₁ : BookkeepingWire n p) (w₂ : BookkeepingWire p m) :
      BookkeepingWire n m

/-- Polymorphic interpretation of a formal `BookkeepingWire` on `α`-valued tuples. -/
def BookkeepingWire.eval {α : Type*} :
    {n m : ℕ} → BookkeepingWire n m → (Fin n → α) → (Fin m → α)
  | _, _, .id _ => _root_.id
  | _, _, .copy i => copyCoord i
  | _, _, .swap i j => swapCoord i j
  | _, _, .comp w₁ w₂ => w₂.eval ∘ w₁.eval

@[simp] theorem BookkeepingWire.eval_id {α : Type*} (n : ℕ) (v : Fin n → α) :
    (BookkeepingWire.id n).eval v = v := by rfl
@[simp] theorem BookkeepingWire.eval_copy {α : Type*} {n : ℕ} (i : Fin n) (v : Fin n → α) :
    (BookkeepingWire.copy i).eval v = copyCoord i v := by rfl
@[simp] theorem BookkeepingWire.eval_swap {α : Type*} {n : ℕ} (i j : Fin n) (v : Fin n → α) :
    (BookkeepingWire.swap i j).eval v = swapCoord i j v := by rfl
@[simp] theorem BookkeepingWire.eval_comp {α : Type*} {n p m : ℕ}
    (w₁ : BookkeepingWire n p) (w₂ : BookkeepingWire p m) (v : Fin n → α) :
    (w₁.comp w₂).eval v = w₂.eval (w₁.eval v) := by rfl

/-- Underlying coordinate reindexing map `Fin m → Fin n` of a `BookkeepingWire n m`. -/
def BookkeepingWire.indexMap : {n m : ℕ} → BookkeepingWire n m → Fin m → Fin n
  | _, _, .id _ => _root_.id
  | _, _, .copy i => Fin.lastCases i _root_.id
  | _, _, .swap i j => Equiv.swap i j
  | _, _, .comp w₁ w₂ => w₁.indexMap ∘ w₂.indexMap

/-- Evaluating any `BookkeepingWire` on `α`-valued tuples is pullback along `indexMap`. -/
theorem BookkeepingWire.eval_eq_comp_indexMap {α : Type*} {n m : ℕ}
    (w : BookkeepingWire n m) (v : Fin n → α) :
    w.eval v = v ∘ w.indexMap := by
  induction w with
  | id _ => rfl
  | copy i =>
      funext j
      refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp [BookkeepingWire.indexMap]
  | swap i j => funext l; simp [BookkeepingWire.indexMap]
  | comp w₁ w₂ ih₁ ih₂ => rw [BookkeepingWire.eval_comp, ih₂, ih₁]; rfl

private theorem exists_bookkeepingWire_of_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ w : BookkeepingWire n n, w.indexMap = π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨.id n, rfl⟩
  | swap_mul f a b _ ih =>
      rcases ih with ⟨wf, hwf⟩
      refine ⟨(BookkeepingWire.swap a b).comp wf, funext fun j ↦ ?_⟩
      change Equiv.swap a b (wf.indexMap j) = (Equiv.swap a b * f) j
      rw [hwf]; rfl

private theorem exists_bookkeepingWire_indexMap_of_surjective {m n : ℕ} {σ : Fin m → Fin n}
    (hσ : Function.Surjective σ) :
    ∃ w : BookkeepingWire n m, w.indexMap = σ := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact ⟨.id 0, funext fun j ↦ j.elim0⟩
      | succ _ => rcases hσ 0 with ⟨j, _⟩; exact j.elim0
  | succ m' ih =>
      by_cases hinj : Function.Injective σ
      · have hcard : m' + 1 = n := by
          simpa using Fintype.card_of_bijective (⟨hinj, hσ⟩ : Function.Bijective σ)
        subst hcard
        exact exists_bookkeepingWire_of_perm (Equiv.ofBijective σ ⟨hinj, hσ⟩)
      · have hne : ∃ a b : Fin (m' + 1), σ a = σ b ∧ a ≠ b := by
          unfold Function.Injective at hinj; push Not at hinj; exact hinj
        rcases hne with ⟨a, b, hab_eq, hab_ne⟩
        let τ : Equiv.Perm (Fin (m' + 1)) := Equiv.swap b (Fin.last m')
        let σ' : Fin (m' + 1) → Fin n := σ ∘ τ
        have ha'_ne : τ a ≠ Fin.last m' := fun h ↦
          hab_ne (τ.injective (by simpa [τ, Equiv.swap_apply_left] using h))
        let a₀ : Fin m' := Fin.castPred (τ a) ha'_ne
        have hlast_eq : σ' (Fin.last m') = σ' a₀.castSucc := by
          change σ (τ (Fin.last m')) = σ (τ a₀.castSucc)
          rw [Fin.castSucc_castPred (τ a) ha'_ne]; simp [τ, hab_eq]
        let σ₀ : Fin m' → Fin n := fun j ↦ σ' j.castSucc
        have hσ₀ : Function.Surjective σ₀ := by
          intro y
          rcases hσ y with ⟨x, rfl⟩
          by_cases hx : τ.symm x = Fin.last m'
          · refine ⟨a₀, ?_⟩
            change σ' a₀.castSucc = σ x
            rw [← hlast_eq, ← hx]; exact congrArg σ (τ.apply_symm_apply x)
          · refine ⟨Fin.castPred (τ.symm x) hx, ?_⟩
            change σ (τ (Fin.castPred (τ.symm x) hx).castSucc) = σ x
            rw [Fin.castSucc_castPred (τ.symm x) hx]; exact congrArg σ (τ.apply_symm_apply x)
        rcases ih hσ₀ with ⟨w₀, hw₀⟩
        refine ⟨(w₀.comp (.copy a₀)).comp (.swap b (Fin.last m')), funext fun j ↦ ?_⟩
        change w₀.indexMap (Fin.lastCases a₀ _root_.id (τ j)) = σ j
        rw [hw₀]
        have hstep : ∀ u : Fin (m' + 1), σ₀ (Fin.lastCases a₀ _root_.id u) = σ' u := fun u ↦ by
          refine Fin.lastCases ?_ (fun i ↦ by simp [σ₀]) u
          simpa [σ₀] using hlast_eq.symm
        rw [hstep (τ j)]
        change σ (τ (τ j)) = σ j
        simp [τ]

/-- Every surjective reindexing map $\sigma : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ is realized by
a finite `BookkeepingWire` composition of elementary coordinate copies (`copyVal`) and coordinate
swaps (`swapVal`), so its pullback $v \mapsto v \circ \sigma$ factors through `copyVal` and
`swapVal` uniformly across all carrier types `α`. -/
theorem exists_bookkeepingWire_of_surjective {m n : ℕ} {σ : Fin m → Fin n}
    (hσ : Function.Surjective σ) :
    ∃ w : BookkeepingWire n m,
      w.indexMap = σ ∧ ∀ {α : Type*} (v : Fin n → α), w.eval v = v ∘ σ := by
  rcases exists_bookkeepingWire_indexMap_of_surjective hσ with ⟨w, hw⟩
  exact ⟨w, hw, fun v ↦ by rw [w.eval_eq_comp_indexMap, hw]⟩

/-! ### Bookkeeping Map and Two-Step Deterministic Semantics -/

/-- Index in $\mathrm{Var}(e)$ corresponding to the $j$-th variable leaf of $\mathrm{AST}(e)$. -/
def Expr.leafVarIdx (e : Expr k) (j : Fin e.numAstLeaves) : Fin e.numVars :=
  ⟨e.varList.idxOf (e.astLeaves.get j),
    List.idxOf_lt_length_iff.mpr (mem_varList_iff_mem_astLeaves.mpr (List.get_mem _ _))⟩

theorem Expr.varList_get_leafVarIdx (e : Expr k) (j : Fin e.numAstLeaves) :
    e.varList.get (e.leafVarIdx j) = e.astLeaves.get j :=
  List.getElem_idxOf (e.leafVarIdx j).2

/-- Every distinct variable in $\mathrm{Var}(e)$ occurs at some leaf of $\mathrm{AST}(e)$, so
`e.leafVarIdx` is surjective. -/
theorem Expr.surjective_leafVarIdx (e : Expr k) : Function.Surjective e.leafVarIdx := by
  intro i
  have hmem : e.varList.get i ∈ e.astLeaves :=
    mem_varList_iff_mem_astLeaves.mp (List.get_mem _ _)
  rcases List.mem_iff_get.mp hmem with ⟨j, hj⟩
  refine ⟨j, Fin.ext ?_⟩
  change e.varList.idxOf (e.astLeaves.get j) = i.1
  rw [hj]
  exact (nodup_varList e).idxOf_getElem i.1 i.2

/-- Polymorphic bookkeeping map $\varphi_e : \alpha^{M_e} \to \alpha^{N_e}$ populating each leaf
of $\mathrm{AST}(e)$ with the entry assigned to its variable in $\mathrm{Var}(e)$. -/
def Expr.bookkeepingGen {α : Type*} (e : Expr k)
    (v : Fin e.numVars → α) : Fin e.numAstLeaves → α :=
  fun j ↦ v (e.leafVarIdx j)

@[simp] theorem Expr.bookkeepingGen_apply {α : Type*} (e : Expr k)
    (v : Fin e.numVars → α) (j : Fin e.numAstLeaves) :
    e.bookkeepingGen v j = v (e.leafVarIdx j) := by rfl

/-- On variable names, $\varphi_e : \mathrm{Var}^{M_e} \to \mathrm{Var}^{N_e}$ maps
$\mathrm{Var}(e)$ to $\mathrm{Var}(\mathrm{AST}(e))$. -/
@[simp] theorem Expr.bookkeepingGen_varList_get (e : Expr k) :
    e.bookkeepingGen e.varList.get = e.astLeaves.get :=
  funext fun j ↦ e.varList_get_leafVarIdx j

/-- Real-valued bookkeeping map $\varphi_e : \mathbb{R}^{M_e} \to \mathbb{R}^{N_e}$. -/
def Expr.bookkeeping (e : Expr k) (v : Fin e.numVars → ℝ) : Fin e.numAstLeaves → ℝ :=
  fun j ↦ v (e.leafVarIdx j)

theorem Expr.bookkeeping_def (e : Expr k) (v : Fin e.numVars → ℝ) :
    e.bookkeeping v = e.bookkeepingGen v := by rfl

@[simp] theorem Expr.bookkeeping_apply (e : Expr k) (v : Fin e.numVars → ℝ)
    (j : Fin e.numAstLeaves) : e.bookkeeping v j = v (e.leafVarIdx j) := by rfl

/-- For every expression `e`, there is a single formal `BookkeepingWire` built from `copyVal` and
`swapVal` whose polymorphic evaluation realizes `e.bookkeepingGen` (for every carrier `α`),
`e.bookkeeping` (on `ℝ`), and maps `e.varList.get` to `e.astLeaves.get`. -/
theorem Expr.exists_bookkeepingWire (e : Expr k) :
    ∃ w : BookkeepingWire e.numVars e.numAstLeaves,
      (∀ {α : Type*} (v : Fin e.numVars → α), w.eval v = e.bookkeepingGen v) ∧
        (∀ (v : Fin e.numVars → ℝ), w.eval v = e.bookkeeping v) ∧
        w.eval e.varList.get = e.astLeaves.get := by
  rcases exists_bookkeepingWire_indexMap_of_surjective e.surjective_leafVarIdx with ⟨w, hw⟩
  refine ⟨w, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [w.eval_eq_comp_indexMap, hw]; rfl
  · rw [w.eval_eq_comp_indexMap, hw]; rfl
  · rw [w.eval_eq_comp_indexMap, hw]; exact e.bookkeepingGen_varList_get

/-- Projection of a full valuation $x \in \mathbb{R}^k$ onto $\mathrm{Var}(e)$. -/
def Expr.restrictVars (e : Expr k) (x : Fin k → ℝ) : Fin e.numVars → ℝ :=
  fun j ↦ x (e.varList.get j)

@[simp] theorem Expr.restrictVars_apply (e : Expr k) (x : Fin k → ℝ) (j : Fin e.numVars) :
    e.restrictVars x j = x (e.varList.get j) := by rfl

/-- Direct assignment of values from $x \in \mathbb{R}^k$ to the leaves of $\mathrm{AST}(e)$. -/
def Expr.bookkeepingFull (e : Expr k) (x : Fin k → ℝ) : Fin e.numAstLeaves → ℝ :=
  fun j ↦ x (e.astLeaves.get j)

@[simp] theorem Expr.bookkeepingFull_apply (e : Expr k) (x : Fin k → ℝ)
    (j : Fin e.numAstLeaves) : e.bookkeepingFull x j = x (e.astLeaves.get j) := by rfl

/-- Applying $\varphi_e$ to the restricted variable tuple reproduces the direct leaf valuation. -/
@[simp] theorem bookkeeping_restrictVars (e : Expr k) (x : Fin k → ℝ) :
    e.bookkeeping (e.restrictVars x) = e.bookkeepingFull x := by
  ext j
  rw [Expr.bookkeeping_apply, Expr.restrictVars_apply, Expr.bookkeepingFull_apply,
    e.varList_get_leafVarIdx]

/-- Inductive AST evaluation $\llparenthesis \mathrm{AST}(e) \rrparenthesis : \mathbb{R}^{N_e} \to
\mathbb{R}$ consuming one real input per variable leaf of $\mathrm{AST}(e)$. -/
noncomputable def Expr.evalAST : (e : Expr k) → (Fin e.numAstLeaves → ℝ) → ℝ
  | .var _, y => y ⟨0, Nat.zero_lt_one⟩
  | .const c, _ => c
  | .add e₁ e₂, y =>
      e₁.evalAST (fun j ↦ y ⟨j.1, by rw [numAstLeaves_add]; omega⟩) +
        e₂.evalAST (fun j ↦ y ⟨e₁.numAstLeaves + j.1, by rw [numAstLeaves_add]; omega⟩)
  | .sub e₁ e₂, y =>
      e₁.evalAST (fun j ↦ y ⟨j.1, by rw [numAstLeaves_sub]; omega⟩) -
        e₂.evalAST (fun j ↦ y ⟨e₁.numAstLeaves + j.1, by rw [numAstLeaves_sub]; omega⟩)
  | .mul e₁ e₂, y =>
      e₁.evalAST (fun j ↦ y ⟨j.1, by rw [numAstLeaves_mul]; omega⟩) *
        e₂.evalAST (fun j ↦ y ⟨e₁.numAstLeaves + j.1, by rw [numAstLeaves_mul]; omega⟩)
  | .div e₁ e₂, y =>
      e₁.evalAST (fun j ↦ y ⟨j.1, by rw [numAstLeaves_div]; omega⟩) /
        e₂.evalAST (fun j ↦ y ⟨e₁.numAstLeaves + j.1, by rw [numAstLeaves_div]; omega⟩)
  | .sqrt e, y => Real.sqrt (e.evalAST y)

/-- Two-step local deterministic semantics $\llparenthesis e \rrparenthesis =
\llparenthesis \mathrm{AST}(e) \rrparenthesis \circ \varphi_e : \mathbb{R}^{M_e} \to \mathbb{R}$. -/
noncomputable def Expr.dsemLocal (e : Expr k) : (Fin e.numVars → ℝ) → ℝ :=
  e.evalAST ∘ e.bookkeeping

theorem Expr.dsemLocal_def (e : Expr k) : e.dsemLocal = e.evalAST ∘ e.bookkeeping := by rfl

@[simp] theorem Expr.dsemLocal_apply (e : Expr k) (v : Fin e.numVars → ℝ) :
    e.dsemLocal v = e.evalAST (e.bookkeeping v) := by rfl

private theorem evalAST_bin_step (e₁ e₂ : Expr k) (x : Fin k → ℝ) (f : ℝ → ℝ → ℝ)
    (ih₁ : e₁.evalAST (e₁.bookkeepingFull x) = e₁.dsem x)
    (ih₂ : e₂.evalAST (e₂.bookkeepingFull x) = e₂.dsem x)
    (hl : ∀ j : Fin e₁.numAstLeaves, j.1 < (e₁.astLeaves ++ e₂.astLeaves).length)
    (hr : ∀ j : Fin e₂.numAstLeaves,
      e₁.numAstLeaves + j.1 < (e₁.astLeaves ++ e₂.astLeaves).length) :
    f (e₁.evalAST fun j ↦ x ((e₁.astLeaves ++ e₂.astLeaves).get ⟨j.1, hl j⟩))
      (e₂.evalAST fun j ↦ x ((e₁.astLeaves ++ e₂.astLeaves).get ⟨e₁.numAstLeaves + j.1, hr j⟩)) =
      f (e₁.dsem x) (e₂.dsem x) := by
  have h₁ : (fun j : Fin e₁.numAstLeaves ↦ x ((e₁.astLeaves ++ e₂.astLeaves).get ⟨j.1, hl j⟩)) =
      e₁.bookkeepingFull x := funext fun j ↦
    congrArg x (by change (e₁.astLeaves ++ e₂.astLeaves)[j.1] = e₁.astLeaves[j.1]
                   exact List.getElem_append_left j.2)
  have h₂ : (fun j : Fin e₂.numAstLeaves ↦
      x ((e₁.astLeaves ++ e₂.astLeaves).get ⟨e₁.numAstLeaves + j.1, hr j⟩)) =
      e₂.bookkeepingFull x := funext fun j ↦
    congrArg x (by change (e₁.astLeaves ++ e₂.astLeaves)[e₁.astLeaves.length + j.1] =
                     e₂.astLeaves[j.1]
                   rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega)
  rw [h₁, h₂, ih₁, ih₂]

/-- Evaluating $\mathrm{AST}(e)$ on the leaf values extracted from a full valuation agrees with
direct deterministic evaluation of `e`. -/
@[simp] theorem evalAST_bookkeepingFull (e : Expr k) (x : Fin k → ℝ) :
    e.evalAST (e.bookkeepingFull x) = e.dsem x := by
  induction e with
  | var _ => rw [Expr.dsem_var]; rfl
  | const _ => rw [Expr.dsem_const]; rfl
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ | div e₁ e₂ ih₁ ih₂ =>
      simp only [Expr.evalAST, Expr.dsem_add, Expr.dsem_sub, Expr.dsem_mul, Expr.dsem_div]
      exact evalAST_bin_step e₁ e₂ x _ ih₁ ih₂ _ _
  | sqrt _ ih => rw [Expr.dsem_sqrt]; exact congrArg Real.sqrt ih

/-- The two-step local deterministic semantics $\llparenthesis \mathrm{AST}(e) \rrparenthesis \circ
\varphi_e$ agrees with direct deterministic evaluation on restricted valuations. -/
theorem dsemLocal_restrictVars (e : Expr k) (x : Fin k → ℝ) :
    e.dsemLocal (e.restrictVars x) = e.dsem x := by
  rw [Expr.dsemLocal_apply, bookkeeping_restrictVars, evalAST_bookkeepingFull]

/-! ### Worked Expression Example: $X_1 \div (X_1 + X_2)$ -/

/-- The benchmark rational expression $e = X_1 \div (X_1 + X_2)$ over two random variables. -/
def xDivXAddY : Expr 2 := .div (.var 0) (.add (.var 0) (.var 1))

theorem xDivXAddY_def : xDivXAddY = .div (.var 0) (.add (.var 0) (.var 1)) := by rfl
@[simp] theorem xDivXAddY_astLeaves : xDivXAddY.astLeaves = [0, 0, 1] := by rfl
@[simp] theorem xDivXAddY_numAstLeaves : xDivXAddY.numAstLeaves = 3 := by rfl

@[simp] theorem xDivXAddY_varList : xDivXAddY.varList = [0, 1] := by
  have hmem : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Finset (Fin 2)) := by decide
  have hfin : xDivXAddY.varFinset = Finset.cons (0 : Fin 2) {(1 : Fin 2)} hmem := by
    rw [Expr.varFinset_def, xDivXAddY_astLeaves]
    ext i; fin_cases i <;> simp
  rw [Expr.varList_def, hfin, Finset.sort_cons (· ≤ ·) (fun b hb ↦ by
    rw [Finset.mem_singleton.mp hb]; exact Fin.zero_le _), Finset.sort_singleton]

@[simp] theorem xDivXAddY_numVars : xDivXAddY.numVars = 2 := by
  rw [Expr.numVars_def, xDivXAddY_varList]; rfl

@[simp] theorem xDivXAddY_dsem (x : Fin 2 → ℝ) : xDivXAddY.dsem x = x 0 / (x 0 + x 1) := by
  rw [xDivXAddY_def, Expr.dsem_div, Expr.dsem_var, Expr.dsem_add, Expr.dsem_var, Expr.dsem_var]

/-! ### Measurability and Probabilistic Semantics of Expressions -/

/-- The bookkeeping map $\varphi_e : \mathbb{R}^{M_e} \to \mathbb{R}^{N_e}$ is Borel measurable. -/
@[fun_prop] theorem Expr.measurable_bookkeeping (e : Expr k) : Measurable e.bookkeeping := by
  unfold Expr.bookkeeping; fun_prop

/-- The variable restriction map $\mathbb{R}^k \to \mathbb{R}^{M_e}$ is Borel measurable. -/
@[fun_prop] theorem Expr.measurable_restrictVars (e : Expr k) : Measurable e.restrictVars := by
  unfold Expr.restrictVars; fun_prop

/-- The full-valuation leaf assignment map $\mathbb{R}^k \to \mathbb{R}^{N_e}$ is measurable. -/
@[fun_prop] theorem Expr.measurable_bookkeepingFull (e : Expr k) :
    Measurable e.bookkeepingFull := by
  unfold Expr.bookkeepingFull; fun_prop

/-- The AST evaluation map $\llparenthesis \mathrm{AST}(e) \rrparenthesis$ is Borel measurable. -/
@[fun_prop] theorem Expr.measurable_evalAST (e : Expr k) : Measurable e.evalAST := by
  induction e with
  | var _ => change Measurable (fun y : Fin 1 → ℝ ↦ y ⟨0, Nat.zero_lt_one⟩); fun_prop
  | const c => change Measurable (fun _ : Fin 0 → ℝ ↦ c); fun_prop
  | add _ _ ih₁ ih₂ => exact (ih₁.comp (by fun_prop)).add (ih₂.comp (by fun_prop))
  | sub _ _ ih₁ ih₂ => exact (ih₁.comp (by fun_prop)).sub (ih₂.comp (by fun_prop))
  | mul _ _ ih₁ ih₂ => exact (ih₁.comp (by fun_prop)).mul (ih₂.comp (by fun_prop))
  | div _ _ ih₁ ih₂ => exact (ih₁.comp (by fun_prop)).div (ih₂.comp (by fun_prop))
  | sqrt _ ih => exact Real.continuous_sqrt.measurable.comp ih

/-- The two-step local deterministic semantics $\llparenthesis e \rrparenthesis$ is measurable. -/
@[fun_prop] theorem Expr.measurable_dsemLocal (e : Expr k) : Measurable e.dsemLocal :=
  e.measurable_evalAST.comp e.measurable_bookkeeping

/-- Full-environment deterministic evaluation $\llparenthesis e \rrparenthesis$ is measurable. -/
@[fun_prop] theorem Expr.measurable_dsem (e : Expr k) : Measurable e.dsem := by
  induction e with
  | var i =>
      rw [show (Expr.var i).dsem = fun x ↦ x i from funext (Expr.dsem_var i)]
      exact measurable_pi_apply i
  | const c =>
      rw [show (Expr.const (k := k) c).dsem = fun _ ↦ c from funext (Expr.dsem_const c)]
      exact measurable_const
  | add e₁ e₂ ih₁ ih₂ =>
      rw [show (e₁.add e₂).dsem = fun x ↦ e₁.dsem x + e₂.dsem x from funext (Expr.dsem_add e₁ e₂)]
      exact ih₁.add ih₂
  | sub e₁ e₂ ih₁ ih₂ =>
      rw [show (e₁.sub e₂).dsem = fun x ↦ e₁.dsem x - e₂.dsem x from funext (Expr.dsem_sub e₁ e₂)]
      exact ih₁.sub ih₂
  | mul e₁ e₂ ih₁ ih₂ =>
      rw [show (e₁.mul e₂).dsem = fun x ↦ e₁.dsem x * e₂.dsem x from funext (Expr.dsem_mul e₁ e₂)]
      exact ih₁.mul ih₂
  | div e₁ e₂ ih₁ ih₂ =>
      rw [show (e₁.div e₂).dsem = fun x ↦ e₁.dsem x / e₂.dsem x from funext (Expr.dsem_div e₁ e₂)]
      exact ih₁.div ih₂
  | sqrt e ih =>
      rw [show e.sqrt.dsem = fun x ↦ Real.sqrt (e.dsem x) from funext (Expr.dsem_sqrt e)]
      exact Real.continuous_sqrt.measurable.comp ih

/-- Local probabilistic semantics $\llbracket e \rrbracket : \mathcal{P}(\mathbb{R}^{M_e}) \to
\mathcal{P}(\mathbb{R})$ of an expression `e`. -/
noncomputable def Expr.psemLocal (e : Expr k) (ℙ : Measure (Fin e.numVars → ℝ)) : Measure ℝ :=
  ℙ.map e.dsemLocal

theorem Expr.psemLocal_def (e : Expr k) (ℙ : Measure (Fin e.numVars → ℝ)) :
    e.psemLocal ℙ = ℙ.map e.dsemLocal := by rfl

@[simp] theorem Expr.psemLocal_apply (e : Expr k) (ℙ : Measure (Fin e.numVars → ℝ))
    {A : Set ℝ} (hA : MeasurableSet A) : e.psemLocal ℙ A = ℙ (e.dsemLocal ⁻¹' A) :=
  Measure.map_apply e.measurable_dsemLocal hA

/-- Full-environment probabilistic semantics $\llbracket e \rrbracket(\mathbb{P}) =
\llparenthesis e \rrparenthesis_* \mathbb{P}$ of an expression `e`. -/
noncomputable def Expr.psem (e : Expr k) (ℙ : Measure (Fin k → ℝ)) : Measure ℝ :=
  ℙ.map e.dsem

theorem Expr.psem_def (e : Expr k) (ℙ : Measure (Fin k → ℝ)) :
    e.psem ℙ = ℙ.map e.dsem := by rfl

@[simp] theorem Expr.psem_apply (e : Expr k) (ℙ : Measure (Fin k → ℝ))
    {A : Set ℝ} (hA : MeasurableSet A) : e.psem ℙ A = ℙ (e.dsem ⁻¹' A) :=
  Measure.map_apply e.measurable_dsem hA

/-- Pushing forward a probability distribution along an expression yields a probability measure. -/
instance Expr.isProbabilityMeasure_psem (e : Expr k) (ℙ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure ℙ] : IsProbabilityMeasure (e.psem ℙ) where
  measure_univ := by rw [Expr.psem_apply _ _ MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Pushing forward a local probability distribution along `e.dsemLocal` yields a probability
measure. -/
instance Expr.isProbabilityMeasure_psemLocal (e : Expr k) (ℙ : Measure (Fin e.numVars → ℝ))
    [IsProbabilityMeasure ℙ] : IsProbabilityMeasure (e.psemLocal ℙ) where
  measure_univ := by
    rw [Expr.psemLocal_apply _ _ MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Local probabilistic semantics on the marginal of $\mathrm{Var}(e)$ agrees with `Expr.psem`. -/
@[simp] theorem Expr.psemLocal_map_restrictVars (e : Expr k) (ℙ : Measure (Fin k → ℝ)) :
    e.psemLocal (ℙ.map e.restrictVars) = e.psem ℙ := by
  rw [Expr.psemLocal_def, Expr.psem_def,
    Measure.map_map e.measurable_dsemLocal e.measurable_restrictVars]
  congr 1; ext x; exact dsemLocal_restrictVars e x

/-! ### Pushforward Example: $\llbracket X_1 \div (X_1 + X_2) \rrbracket(\mathsf{Uniform}(0,1)
\otimes \mathsf{Uniform}(2,3))$ -/

/-- The joint uniform distribution $\mathsf{Uniform}(0, 1) \otimes \mathsf{Uniform}(2, 3)$ on
$\mathbb{R}^2$, built from canonical `TauCeti.Probability.uniformMeasure` marginals. -/
noncomputable def unif01ProdUnif23 : Measure (Fin 2 → ℝ) :=
  Measure.pi ![TauCeti.Probability.uniformMeasure 0 1, TauCeti.Probability.uniformMeasure 2 3]

theorem unif01ProdUnif23_def :
    unif01ProdUnif23 =
      Measure.pi ![TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.uniformMeasure 2 3] := by rfl

/-- `unif01ProdUnif23` is a probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_unif01ProdUnif23 : IsProbabilityMeasure unif01ProdUnif23 := by
  rw [unif01ProdUnif23_def]
  have : ∀ i : Fin 2, IsProbabilityMeasure
      (![TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.uniformMeasure 2 3] i) := fun i ↦ by
    fin_cases i
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  infer_instance

private theorem uniformMeasure_unit_eq_restrict_Icc {a b : ℝ} (h : b - a = 1) :
    TauCeti.Probability.uniformMeasure a b = volume.restrict (Set.Icc a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, h, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- `unif01ProdUnif23` equals Lebesgue measure on $\mathbb{R}^2$ restricted to
$[0, 1] \times [2, 3]$. -/
theorem unif01ProdUnif23_eq_restrict :
    unif01ProdUnif23 =
      (volume : Measure (Fin 2 → ℝ)).restrict (Set.univ.pi ![Set.Icc 0 1, Set.Icc 2 3]) := by
  have hpi : ![TauCeti.Probability.uniformMeasure 0 1, TauCeti.Probability.uniformMeasure 2 3] =
      fun i : Fin 2 ↦ (volume : Measure ℝ).restrict (![Set.Icc 0 1, Set.Icc 2 3] i) := by
    funext i
    fin_cases i
    · exact uniformMeasure_unit_eq_restrict_Icc (by norm_num)
    · exact uniformMeasure_unit_eq_restrict_Icc (by norm_num)
  rw [unif01ProdUnif23_def, hpi, ← Measure.restrict_pi_pi]; rfl

/-- The CDF of $\llbracket X_1 \div (X_1 + X_2) \rrbracket(\mathsf{Uniform}(0,1) \otimes
\mathsf{Uniform}(2,3))$ at $t \in \mathbb{R}$ equals the Lebesgue integral of
$\mathbbm{1}_{[0, 1]}(x_1)\,\mathbbm{1}_{[2, 3]}(x_2)$ over $\{x_1 / (x_1 + x_2) < t\}$. -/
theorem xDivXAddY_psem_unif01ProdUnif23_Iio (t : ℝ) :
    (xDivXAddY.psem unif01ProdUnif23).real (Set.Iio t) =
      ∫ x in {x : Fin 2 → ℝ | x 0 / (x 0 + x 1) < t},
        Set.indicator (Set.Icc 0 1) 1 (x 0) * Set.indicator (Set.Icc 2 3) 1 (x 1) := by
  let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc (0 : ℝ) 1, Set.Icc 2 3]
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i ↦ by
    fin_cases i <;> exact measurableSet_Icc
  have hpre : xDivXAddY.dsem ⁻¹' Set.Iio t = {x : Fin 2 → ℝ | x 0 / (x 0 + x 1) < t} := by
    ext x; simp
  have hind : (fun x : Fin 2 → ℝ ↦
      Set.indicator (Set.Icc 0 1) 1 (x 0) * Set.indicator (Set.Icc 2 3) 1 (x 1)) =
      R.indicator (fun _ ↦ (1 : ℝ)) := funext fun x ↦ by
    have hmem : x ∈ R ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (2 : ℝ) 3 := by
      simp [R, Fin.forall_fin_two]
    by_cases h0 : x 0 ∈ Set.Icc (0 : ℝ) 1
    · by_cases h1 : x 1 ∈ Set.Icc (2 : ℝ) 3
      · have hx : x ∈ R := hmem.mpr ⟨h0, h1⟩; simp [h0, h1, hx]
      · have hx : x ∉ R := fun h ↦ h1 (hmem.mp h).2; simp [h0, h1, hx]
    · have hx : x ∉ R := fun h ↦ h0 (hmem.mp h).1; simp [h0, hx]
  rw [Measure.real, Expr.psem_apply _ _ measurableSet_Iio, hpre, unif01ProdUnif23_eq_restrict,
    Measure.restrict_apply' hR, hind, setIntegral_indicator hR, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real]

/-! ### Measurability of Tests, Guard Restriction $z_B$, and Conditional Programs -/

/-- Every guard test $B$ defines a Borel measurable subset $\llparenthesis B \rrparenthesis$. -/
@[measurability] theorem Test.measurableSet_dsem (B : Test k) : MeasurableSet B.dsem := by
  induction B with
  | gtZero e => rw [Test.dsem_gtZero]; exact e.measurable_dsem measurableSet_Ioi
  | not _ ih => rw [Test.dsem_not]; exact ih.compl
  | and _ _ ih₁ ih₂ => rw [Test.dsem_and]; exact ih₁.inter ih₂
  | or _ _ ih₁ ih₂ => rw [Test.dsem_or]; exact ih₁.union ih₂

/-- The subdistribution guard restriction operator $z_B(\mathbb{P})(A) =
\mathbb{P}(A \cap \llparenthesis B \rrparenthesis)$. -/
noncomputable def zeroGuard (B : Test k) (ℙ : Measure (Fin k → ℝ)) : Measure (Fin k → ℝ) :=
  ℙ.restrict B.dsem

theorem zeroGuard_def (B : Test k) (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard B ℙ = ℙ.restrict B.dsem := by rfl

@[simp] theorem zeroGuard_apply (B : Test k) (ℙ : Measure (Fin k → ℝ)) (A : Set (Fin k → ℝ)) :
    zeroGuard B ℙ A = ℙ (A ∩ B.dsem) :=
  Measure.restrict_apply' B.measurableSet_dsem

/-- Total mass of the guard-restricted submeasure $z_B(\mathbb{P})$. -/
theorem zeroGuard_univ (B : Test k) (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard B ℙ Set.univ = ℙ B.dsem := by rw [zeroGuard_apply, Set.univ_inter]

/-- The operator $z_B$ preserves subdistributions ($\mathbb{P}(\mathbb{R}^k) \le 1$). -/
theorem zeroGuard_univ_le_one (B : Test k) (ℙ : Measure (Fin k → ℝ)) (hℙ : ℙ Set.univ ≤ 1) :
    zeroGuard B ℙ Set.univ ≤ 1 := by
  rw [zeroGuard_univ]; exact (measure_mono (Set.subset_univ _)).trans hℙ

@[simp] theorem zeroGuard_add (B : Test k) (ℙ₁ ℙ₂ : Measure (Fin k → ℝ)) :
    zeroGuard B (ℙ₁ + ℙ₂) = zeroGuard B ℙ₁ + zeroGuard B ℙ₂ :=
  Measure.restrict_add ℙ₁ ℙ₂ B.dsem

@[simp] theorem zeroGuard_smul (B : Test k) (c : ENNReal) (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard B (c • ℙ) = c • zeroGuard B ℙ :=
  Measure.restrict_smul c ℙ B.dsem

@[simp] theorem zeroGuard_zeroGuard (B₁ B₂ : Test k) (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard B₁ (zeroGuard B₂ ℙ) = zeroGuard (B₁.and B₂) ℙ := by
  rw [zeroGuard_def, zeroGuard_def, zeroGuard_def, Test.dsem_and,
    Measure.restrict_restrict B₁.measurableSet_dsem]

/-- Guard restriction along $B$ and $\neg B$ partitions any input measure $\mathbb{P}$. -/
@[simp] theorem zeroGuard_add_zeroGuard_not (B : Test k) (ℙ : Measure (Fin k → ℝ)) :
    zeroGuard B ℙ + zeroGuard B.not ℙ = ℙ := by
  rw [zeroGuard_def, zeroGuard_def, Test.dsem_not,
    Measure.restrict_add_restrict_compl B.measurableSet_dsem]

/-- On a measure with density $f$ relative to $\mu$, the guard operator $z_B$ zeroes out $f$
outside $\llparenthesis B \rrparenthesis$, giving the indicator density
$\mathbbm{1}_{\llparenthesis B \rrparenthesis} \cdot f$. -/
theorem zeroGuard_withDensity (B : Test k) (μ : Measure (Fin k → ℝ))
    (f : (Fin k → ℝ) → ENNReal) :
    zeroGuard B (μ.withDensity f) = μ.withDensity (B.dsem.indicator f) := by
  rw [zeroGuard_def, restrict_withDensity B.measurableSet_dsem,
    ← withDensity_indicator B.measurableSet_dsem]

/-- Probabilistic semantics $\llbracket \mathsf{if}\ B\ \mathsf{then}\ p_1\ \mathsf{else}\ p_2
\rrbracket = \llbracket p_1 \rrbracket \circ z_B + \llbracket p_2 \rrbracket \circ z_{\neg B}$ of
a loop-free stochastic program `p`. -/
noncomputable def Prog.psem : Prog k → Measure (Fin k → ℝ) → Measure ℝ
  | .expr e, ℙ => e.psem ℙ
  | .ite B p₁ p₂, ℙ => p₁.psem (zeroGuard B ℙ) + p₂.psem (zeroGuard B.not ℙ)

@[simp] theorem Prog.psem_expr (e : Expr k) (ℙ : Measure (Fin k → ℝ)) :
    (Prog.expr e).psem ℙ = e.psem ℙ := by rfl

@[simp] theorem Prog.psem_ite (B : Test k) (p₁ p₂ : Prog k) (ℙ : Measure (Fin k → ℝ)) :
    (Prog.ite B p₁ p₂).psem ℙ = p₁.psem (zeroGuard B ℙ) + p₂.psem (zeroGuard B.not ℙ) := by rfl

@[simp] theorem Prog.psem_add (p : Prog k) (ℙ₁ ℙ₂ : Measure (Fin k → ℝ)) :
    p.psem (ℙ₁ + ℙ₂) = p.psem ℙ₁ + p.psem ℙ₂ := by
  induction p generalizing ℙ₁ ℙ₂ with
  | expr e => simp only [Prog.psem_expr, Expr.psem_def, Measure.map_add _ _ e.measurable_dsem]
  | ite B p₁ p₂ ih₁ ih₂ => simp only [Prog.psem_ite, zeroGuard_add, ih₁, ih₂]; abel

@[simp] theorem Prog.psem_smul (p : Prog k) (c : ENNReal) (ℙ : Measure (Fin k → ℝ)) :
    p.psem (c • ℙ) = c • p.psem ℙ := by
  induction p generalizing ℙ with
  | expr e => ext A hA; simp [Expr.psem_apply _ _ hA]
  | ite B p₁ p₂ ih₁ ih₂ => simp only [Prog.psem_ite, zeroGuard_smul, ih₁, ih₂, smul_add]

/-- The probabilistic semantics of a program preserves total measure mass. -/
@[simp] theorem Prog.psem_univ (p : Prog k) (ℙ : Measure (Fin k → ℝ)) :
    p.psem ℙ Set.univ = ℙ Set.univ := by
  induction p generalizing ℙ with
  | expr e => rw [Prog.psem_expr, Expr.psem_apply _ _ MeasurableSet.univ, Set.preimage_univ]
  | ite B p₁ p₂ ih₁ ih₂ =>
      rw [Prog.psem_ite, add_apply, ih₁, ih₂, ← add_apply, zeroGuard_add_zeroGuard_not]

/-- Program probabilistic semantics maps subdistributions to subdistributions. -/
theorem Prog.psem_univ_le_one (p : Prog k) (ℙ : Measure (Fin k → ℝ)) (hℙ : ℙ Set.univ ≤ 1) :
    p.psem ℙ Set.univ ≤ 1 := by rw [Prog.psem_univ]; exact hℙ

/-- Program probabilistic semantics maps probability measures to probability measures. -/
instance Prog.isProbabilityMeasure_psem (p : Prog k) (ℙ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure ℙ] : IsProbabilityMeasure (p.psem ℙ) where
  measure_univ := by rw [Prog.psem_univ, measure_univ]

/-- Deterministic evaluation $\llparenthesis p \rrparenthesis$ of any loop-free program `p` is
Borel measurable. -/
@[fun_prop] theorem Prog.measurable_dsem (p : Prog k) : Measurable p.dsem := by
  induction p with
  | expr e =>
      rw [show (Prog.expr e).dsem = e.dsem from funext (Prog.dsem_expr e)]
      exact e.measurable_dsem
  | ite B p₁ p₂ ih₁ ih₂ =>
      classical
      rw [show (Prog.ite B p₁ p₂).dsem =
        fun x ↦ if x ∈ B.dsem then p₁.dsem x else p₂.dsem x from
          funext fun x ↦ Prog.dsem_ite B p₁ p₂ x]
      exact Measurable.ite B.measurableSet_dsem ih₁ ih₂

/-- The branch-wise subdistribution program semantics $\llbracket p \rrbracket(\mathbb{P})$
coincides with the pushforward of $\mathbb{P}$ along $\llparenthesis p \rrparenthesis$. -/
theorem Prog.psem_eq_map_dsem (p : Prog k) (ℙ : Measure (Fin k → ℝ)) :
    p.psem ℙ = ℙ.map p.dsem := by
  induction p generalizing ℙ with
  | expr e =>
      rw [Prog.psem_expr, Expr.psem_def]
      congr 1; ext x; exact (Prog.dsem_expr e x).symm
  | ite B p₁ p₂ ih₁ ih₂ =>
      classical
      rw [Prog.psem_ite, ih₁, ih₂]
      ext A hA
      rw [add_apply, Measure.map_apply p₁.measurable_dsem hA,
        Measure.map_apply p₂.measurable_dsem hA,
        Measure.map_apply (Prog.ite B p₁ p₂).measurable_dsem hA,
        zeroGuard_apply, zeroGuard_apply, Test.dsem_not,
        ← measure_union _ ((p₂.measurable_dsem hA).inter B.measurableSet_dsem.compl)]
      · congr 1
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Prog.dsem_ite]
        by_cases hx : x ∈ B.dsem <;> simp [hx]
      · exact Disjoint.mono inf_le_right inf_le_right disjoint_compl_right

end Papers.arxiv_2606_24514
