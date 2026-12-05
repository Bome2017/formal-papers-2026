module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.FiniteBases

/-!
# Syntactic Elimination of the Constant `0` in Interval Flat Semirings

This module formalizes the constant-elimination translation from the expanded semiring signature
`(+, *, 0)` (`aiZeroLang`) into the constant-free signature `(+, *)`
(`FirstOrder.Language.addIdempSemiring`), constructing explicit finite equational bases
`binBasisFin m` and `binBasisInf` for `IntervalSemiringFin m` (`m ≥ 1`) and
`IntervalSemiringInf` by substituting `z^{m+1}` and `z^2` (using a fresh variable `z`) for
every occurrence of `0` in `basisFin m` and `basisInf`. All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2609.14349».elimZeroTerm`, `Papers.«arxiv-2609.14349».elimZeroFinEq`,
  `Papers.«arxiv-2609.14349».finZeroSub`, `Papers.«arxiv-2609.14349».infZeroSub`,
  `Papers.«arxiv-2609.14349».binBasisFin`, `Papers.«arxiv-2609.14349».binBasisInf`:
  syntactic elimination of `0` via a fresh variable and explicit finite binary basis candidates
  `binBasisFin m` and `binBasisInf`.
- `Papers.«arxiv-2609.14349».realize_elimZeroTerm`,
  `Papers.«arxiv-2609.14349».satisfies_binBasisFin_intervalFin`,
  `Papers.«arxiv-2609.14349».satisfies_binBasisInf_intervalInf`:
  semantic evaluation of constant-eliminated terms and soundness of `binBasisFin m` (`m ≥ 1`) in
  `IntervalSemiringFin m` and of `binBasisInf` in `IntervalSemiringInf`.
- `Papers.«arxiv-2609.14349».isBasisFor_binBasisFin_of_isBasisFor`,
  `Papers.«arxiv-2609.14349».isBasisFor_binBasisInf_of_isBasisFor`,
  `Papers.«arxiv-2609.14349».isFinitelyBased_intervalFin_of_isBasisFor`,
  `Papers.«arxiv-2609.14349».isFinitelyBased_intervalInf_of_isBasisFor`:
  model expansion and transfer of finite equational bases from `(+, *, 0)` to `(+, *)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
- Section 6.1 (`\label{prop:constant}`, Proposition 6.1): syntactic replacement of `0` by
  $z^{m+1}$ in `basisFin m` and $z^2$ in `basisInf`, expansion of models of `binBasisFin m` and
  `binBasisInf` to models of `basisFin m` and `basisInf`, and finite basability in `(+, *)`.
-/

public section

namespace Papers.arxiv_2609_14349

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Syntactic Constant Elimination and Binary Basis Candidates -/

/-- Eliminate occurrences of the nullary constant `0` from an `aiZeroLang`-term over `Fin n` by
replacing `0` with `zeroSub` evaluated at the fresh variable `Fin.last n : Fin (n + 1)` and
embedding existing variables via `Fin.castSucc`. -/
def elimZeroTerm (zeroSub : addIdempSemiring.Term (Fin 1)) {n : ℕ} :
    aiZeroLang.Term (Fin n) → addIdempSemiring.Term (Fin (n + 1))
  | .var i => .var i.castSucc
  | .func .add ts => addTerm (elimZeroTerm zeroSub (ts 0)) (elimZeroTerm zeroSub (ts 1))
  | .func .mul ts => mulTerm (elimZeroTerm zeroSub (ts 0)) (elimZeroTerm zeroSub (ts 1))
  | .func .zero _ => zeroSub.relabel (fun _ ↦ Fin.last n)

/-- Definitional equation for `elimZeroTerm`. -/
theorem elimZeroTerm_def (zeroSub : addIdempSemiring.Term (Fin 1)) {n : ℕ}
    (t : aiZeroLang.Term (Fin n)) :
    elimZeroTerm zeroSub t = match t with
      | .var i => .var i.castSucc
      | .func .add ts => addTerm (elimZeroTerm zeroSub (ts 0)) (elimZeroTerm zeroSub (ts 1))
      | .func .mul ts => mulTerm (elimZeroTerm zeroSub (ts 0)) (elimZeroTerm zeroSub (ts 1))
      | .func .zero _ => zeroSub.relabel (fun _ ↦ Fin.last n) := by
  cases t with
  | var _ => rfl
  | func f _ => cases f <;> rfl

/-- Constant elimination sends variables `.var i` to `.var i.castSucc`. -/
@[simp, grind =] theorem elimZeroTerm_var (zeroSub : addIdempSemiring.Term (Fin 1)) {n : ℕ}
    (i : Fin n) : elimZeroTerm zeroSub (.var i) = .var i.castSucc := by rfl

/-- Constant elimination sends `zeroTerm` to `zeroSub` relabeled at `Fin.last n`. -/
@[simp, grind =] theorem elimZeroTerm_zeroTerm (zeroSub : addIdempSemiring.Term (Fin 1))
    {n : ℕ} :
    elimZeroTerm zeroSub (zeroTerm : aiZeroLang.Term (Fin n)) =
      zeroSub.relabel (fun _ ↦ Fin.last n) := by
  rw [zeroTerm_def]; rfl

/-- Constant elimination distributes over `addTerm₀`. -/
@[simp, grind =] theorem elimZeroTerm_addTerm₀ (zeroSub : addIdempSemiring.Term (Fin 1))
    {n : ℕ} (t₁ t₂ : aiZeroLang.Term (Fin n)) :
    elimZeroTerm zeroSub (addTerm₀ t₁ t₂) =
      addTerm (elimZeroTerm zeroSub t₁) (elimZeroTerm zeroSub t₂) := by
  rw [addTerm₀_def]; rfl

/-- Constant elimination distributes over `mulTerm₀`. -/
@[simp, grind =] theorem elimZeroTerm_mulTerm₀ (zeroSub : addIdempSemiring.Term (Fin 1))
    {n : ℕ} (t₁ t₂ : aiZeroLang.Term (Fin n)) :
    elimZeroTerm zeroSub (mulTerm₀ t₁ t₂) =
      mulTerm (elimZeroTerm zeroSub t₁) (elimZeroTerm zeroSub t₂) := by
  rw [mulTerm₀_def]; rfl

/-- Constant elimination preserves positive power terms `powSuccTerm₀`. -/
@[simp, grind =] theorem elimZeroTerm_powSuccTerm₀ (zeroSub : addIdempSemiring.Term (Fin 1))
    {n : ℕ} (t : aiZeroLang.Term (Fin n)) (k : ℕ) :
    elimZeroTerm zeroSub (powSuccTerm₀ t k) = powSuccTerm (elimZeroTerm zeroSub t) k := by
  induction k with
  | zero => rw [powSuccTerm₀_zero, powSuccTerm_zero]
  | succ k ih => rw [powSuccTerm₀_succ, powSuccTerm_succ, elimZeroTerm_mulTerm₀, ih]

/-- On constant-free lifted terms `liftTerm t`, `elimZeroTerm` coincides with relabeling along
`Fin.castSucc`. -/
@[simp, grind =] theorem elimZeroTerm_liftTerm (zeroSub : addIdempSemiring.Term (Fin 1))
    {n : ℕ} (t : addIdempSemiring.Term (Fin n)) :
    elimZeroTerm zeroSub (liftTerm t) = t.relabel Fin.castSucc := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rw [liftTerm_var, elimZeroTerm_var]; rfl
  | add _ _ ih₁ ih₂ => rw [liftTerm_addTerm, elimZeroTerm_addTerm₀, ih₁, ih₂, relabel_addTerm]
  | mul _ _ ih₁ ih₂ => rw [liftTerm_mulTerm, elimZeroTerm_mulTerm₀, ih₁, ih₂, relabel_mulTerm]

/-- Translate a finitary `aiZeroLang`-equation `⟨n, s, t⟩` into a finitary
`addIdempSemiring`-equation over `Fin (n + 1)` by eliminating `0` via `zeroSub` at the fresh
variable `Fin.last n`. -/
@[expose] def elimZeroFinEq (zeroSub : addIdempSemiring.Term (Fin 1))
    (e : aiZeroLang.FinEquation) : addIdempSemiring.FinEquation :=
  ⟨e.1 + 1, elimZeroTerm zeroSub e.2.1, elimZeroTerm zeroSub e.2.2⟩

/-- Definitional equation for `elimZeroFinEq`. -/
theorem elimZeroFinEq_def (zeroSub : addIdempSemiring.Term (Fin 1))
    (e : aiZeroLang.FinEquation) :
    elimZeroFinEq zeroSub e = ⟨e.1 + 1, elimZeroTerm zeroSub e.2.1, elimZeroTerm zeroSub e.2.2⟩ :=
  rfl

/-- Arity of `elimZeroFinEq zeroSub e` is `e.1 + 1`. -/
@[simp, grind =] theorem elimZeroFinEq_fst (zeroSub : addIdempSemiring.Term (Fin 1))
    (e : aiZeroLang.FinEquation) : (elimZeroFinEq zeroSub e).1 = e.1 + 1 := rfl

/-- Left-hand side of `elimZeroFinEq zeroSub e` is `elimZeroTerm zeroSub e.2.1`. -/
@[simp, grind =] theorem elimZeroFinEq_lhs (zeroSub : addIdempSemiring.Term (Fin 1))
    (e : aiZeroLang.FinEquation) :
    (elimZeroFinEq zeroSub e).2.1 = elimZeroTerm zeroSub e.2.1 := rfl

/-- Right-hand side of `elimZeroFinEq zeroSub e` is `elimZeroTerm zeroSub e.2.2`. -/
@[simp, grind =] theorem elimZeroFinEq_rhs (zeroSub : addIdempSemiring.Term (Fin 1))
    (e : aiZeroLang.FinEquation) :
    (elimZeroFinEq zeroSub e).2.2 = elimZeroTerm zeroSub e.2.2 := rfl

/-- Substitution term `z^{m+1}` replacing `0` in `basisFin m`. -/
def finZeroSub (m : ℕ) : addIdempSemiring.Term (Fin 1) :=
  AddIdempSemiring.powSuccTerm (.var 0) m

/-- Definitional equation for `finZeroSub`. -/
theorem finZeroSub_def (m : ℕ) :
    finZeroSub m = AddIdempSemiring.powSuccTerm (.var 0) m := by rfl

/-- Realizing `finZeroSub m` evaluates `powSucc (v 0) m`. -/
@[simp, grind =] theorem realize_finZeroSub {S : Type*} [Add S] [Mul S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (m : ℕ) (v : Fin 1 → S) :
    (finZeroSub m).realize v = powSucc (v 0) m := by
  rw [finZeroSub_def, realize_powSuccTerm, Term.realize_var]

/-- Substitution term `z^2` replacing `0` in `basisInf`. -/
def infZeroSub : addIdempSemiring.Term (Fin 1) :=
  AddIdempSemiring.mulTerm (.var 0) (.var 0)

/-- Definitional equation for `infZeroSub`. -/
theorem infZeroSub_def : infZeroSub = AddIdempSemiring.mulTerm (.var 0) (.var 0) := by rfl

/-- Realizing `infZeroSub` evaluates `v 0 * v 0`. -/
@[simp, grind =] theorem realize_infZeroSub {S : Type*} [Add S] [Mul S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (v : Fin 1 → S) :
    infZeroSub.realize v = v 0 * v 0 := by
  rw [infZeroSub_def, realize_mulTerm, Term.realize_var]

/-- Explicit finite identity basis candidate `B_m^{(+,*)}` for `IntervalSemiringFin m` in the
constant-free signature `addIdempSemiring`. -/
def binBasisFin (m : ℕ) : Finset addIdempSemiring.FinEquation :=
  (basisFin m).image (elimZeroFinEq (finZeroSub m))

/-- Definitional equation for `binBasisFin`. -/
theorem binBasisFin_def (m : ℕ) :
    binBasisFin m = (basisFin m).image (elimZeroFinEq (finZeroSub m)) := by rfl

/-- Membership characterization for `binBasisFin m`. -/
@[simp, grind =] theorem mem_binBasisFin_iff {m : ℕ} {e : addIdempSemiring.FinEquation} :
    e ∈ binBasisFin m ↔ ∃ d ∈ basisFin m, elimZeroFinEq (finZeroSub m) d = e := by
  simp [binBasisFin_def]

/-- Explicit finite identity basis candidate `B_∞^{(+,*)}` for `IntervalSemiringInf` in the
constant-free signature `addIdempSemiring`. -/
def binBasisInf : Finset addIdempSemiring.FinEquation :=
  basisInf.image (elimZeroFinEq infZeroSub)

/-- Definitional equation for `binBasisInf`. -/
theorem binBasisInf_def :
    binBasisInf = basisInf.image (elimZeroFinEq infZeroSub) := by rfl

/-- Membership characterization for `binBasisInf`. -/
@[simp, grind =] theorem mem_binBasisInf_iff {e : addIdempSemiring.FinEquation} :
    e ∈ binBasisInf ↔ ∃ d ∈ basisInf, elimZeroFinEq infZeroSub d = e := by
  simp [binBasisInf_def]

/-! ### 2. Semantic Realization and Binary-Reduct Soundness -/

/-- Whenever `zeroSub` evaluates to `0` at `v (Fin.last n)`, the constant-eliminated term
`elimZeroTerm zeroSub t` realizes identically to `t` under `v ∘ Fin.castSucc`. -/
theorem realize_elimZeroTerm {S : Type*} [AddIdempSemiring S] [Zero S]
    {zeroSub : addIdempSemiring.Term (Fin 1)} {n : ℕ}
    (t : aiZeroLang.Term (Fin n)) (v : Fin (n + 1) → S)
    (hzero : zeroSub.realize (fun _ ↦ v (Fin.last n)) = 0) :
    (elimZeroTerm zeroSub t).realize v = t.realize (v ∘ Fin.castSucc) := by
  induction t using term_ind₀ with
  | var _ => simp
  | zero => simp [Term.realize_relabel, Function.comp_def, hzero]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- If `zeroSub` evaluates identically to `0` in `S`, then constant elimination preserves
equational satisfaction. -/
theorem satisfiesEquation_elimZeroFinEq_of_satisfiesEquation {S : Type*}
    [AddIdempSemiring S] [Zero S] {zeroSub : addIdempSemiring.Term (Fin 1)}
    (hzero : ∀ a : S, zeroSub.realize (fun _ ↦ a) = 0)
    {e : aiZeroLang.FinEquation} (he : SatisfiesEquation S e.2.1 e.2.2) :
    SatisfiesEquation S (elimZeroFinEq zeroSub e).2.1 (elimZeroFinEq zeroSub e).2.2 := by
  rw [elimZeroFinEq_def, satisfiesEquation_iff]; intro v
  rw [realize_elimZeroTerm e.2.1 v (hzero _), realize_elimZeroTerm e.2.2 v (hzero _)]
  exact he (v ∘ Fin.castSucc)

private lemma listProd_cons_eq {S : Type*} [Mul S] (a : S) (l : List S) (hl : l ≠ []) :
    AddIdempSemiring.listProd (a :: l) (List.cons_ne_nil a l) =
      a * AddIdempSemiring.listProd l hl := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => rfl

private lemma powSucc_mul_comm {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x n * x = x * powSucc x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSucc_succ, ← mul_assoc, ← ih]

private lemma powSucc_eq_listProd_replicate {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x n = AddIdempSemiring.listProd (List.replicate (n + 1) x) (by simp) := by
  induction n with
  | zero => exact (AddIdempSemiring.listProd_singleton x).symm
  | succ n ih =>
    rw [powSucc_succ, powSucc_mul_comm]
    have hcons : List.replicate (n + 2) x = x :: List.replicate (n + 1) x := rfl
    have hne : List.replicate (n + 1) x ≠ [] := by simp
    rw [AddIdempSemiring.listProd_eq_of_eq hcons (by simp) (List.cons_ne_nil _ _),
      listProd_cons_eq x _ hne, ← ih]

private lemma realize_aiIdentityNLhs_const {S : Type*} [Add S] [Semigroup S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    (m : ℕ) (x : S) :
    (aiIdentityNLhs m).realize (fun _ : Fin (m + 1) ↦ x) = powSucc x m := by
  rw [aiIdentityNLhs_def, AddIdempSemiring.realize_termListProd, powSucc_eq_listProd_replicate]
  refine AddIdempSemiring.listProd_eq_of_eq ?_ _ (by simp)
  apply List.ext_getElem <;> simp

/-- Every element `a` of `IntervalSemiringFin m` (`1 ≤ m`) satisfies `powSucc a m = 0`. -/
theorem powSucc_intervalSemiringFin_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (a : IntervalSemiringFin m) : powSucc a m = 0 := by
  have hsat := satisfies_basisFin_intervalFin hm (identityN m) (identityN_mem_basisFin m)
  rw [identityN_def, satisfiesEquation_iff] at hsat
  simpa [realize_liftTerm, realize_zeroTerm, realize_aiIdentityNLhs_const] using hsat (fun _ ↦ a)

/-- Soundness of `binBasisFin m` in the binary reduct `IntervalSemiringFin m` (`1 ≤ m`). -/
theorem satisfies_binBasisFin_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    ∀ e ∈ binBasisFin m, SatisfiesEquation (IntervalSemiringFin m) e.2.1 e.2.2 := by
  intro e he
  rcases mem_binBasisFin_iff.mp he with ⟨d, hd, rfl⟩
  refine satisfiesEquation_elimZeroFinEq_of_satisfiesEquation ?_
    (satisfies_basisFin_intervalFin hm d hd)
  intro a
  simpa using powSucc_intervalSemiringFin_eq_zero hm a

/-- Soundness of `binBasisInf` in the binary reduct `IntervalSemiringInf`. -/
theorem satisfies_binBasisInf_intervalInf :
    ∀ e ∈ binBasisInf, SatisfiesEquation IntervalSemiringInf e.2.1 e.2.2 := by
  intro e he
  rcases mem_binBasisInf_iff.mp he with ⟨d, hd, rfl⟩
  refine satisfiesEquation_elimZeroFinEq_of_satisfiesEquation ?_
    (satisfies_basisInf_intervalInf d hd)
  intro a
  have hsat := satisfies_basisInf_intervalInf identityJ2 identityJ2_mem_basisInf
  rw [identityJ2_def, satisfiesEquation_iff] at hsat
  simpa [realize_liftTerm, realize_zeroTerm, realize_mulTerm] using hsat (fun _ ↦ a)

/-! ### 3. Expansion of Models and Basis Transfer to `(+, *)` -/

private lemma satisfiesEquation_of_basis_and_elimZero {B : Finset aiZeroLang.FinEquation}
    {zeroSub : addIdempSemiring.Term (Fin 1)}
    {A : Type} [AddIdempSemiring A] [Zero A]
    (hzero : ∀ y : A, zeroSub.realize (fun _ ↦ y) = 0)
    (hmod : ∀ e ∈ B, SatisfiesEquation (L := addIdempSemiring) A
      (elimZeroFinEq zeroSub e).2.1 (elimZeroFinEq zeroSub e).2.2)
    {S : Type} [AddIdempSemiring S] [Zero S]
    (hbasis : IsBasisFor (B : Set aiZeroLang.FinEquation) (finEqTheory aiZeroLang S))
    {e₀ : addIdempSemiring.FinEquation} (he₀ : e₀ ∈ finEqTheory addIdempSemiring S) :
    SatisfiesEquation (L := addIdempSemiring) A e₀.2.1 e₀.2.2 := by
  have hB : ∀ e ∈ (B : Set aiZeroLang.FinEquation),
      SatisfiesEquation (L := aiZeroLang) A e.2.1 e.2.2 := by
    intro e he
    have hsat := hmod e (Finset.mem_coe.mp he)
    rw [elimZeroFinEq_def, satisfiesEquation_iff] at hsat
    rw [satisfiesEquation_iff]; intro v
    have hv := hsat (Fin.snoc v (0 : A))
    rw [realize_elimZeroTerm e.2.1 (Fin.snoc v 0) (by simp [hzero]),
      realize_elimZeroTerm e.2.2 (Fin.snoc v 0) (by simp [hzero])] at hv
    have hcomp : Fin.snoc v (0 : A) ∘ Fin.castSucc = v := funext fun i ↦ by simp
    simpa only [hcomp] using hv
  have hder : Derives (B : Set aiZeroLang.FinEquation) (liftTerm e₀.2.1) (liftTerm e₀.2.2) :=
    hbasis.2 (liftFinEq e₀) ((mem_finEqTheory_liftFinEq_iff e₀).mpr he₀)
  exact (satisfiesEquation_liftTerm_iff e₀.2.1 e₀.2.2).mp (hder.sound hB)

private lemma derives_elimZero_of_isBasisFor {B : Finset aiZeroLang.FinEquation}
    (hAi : aiZeroAiAxioms ⊆ B)
    {zeroSub : addIdempSemiring.Term (Fin 1)}
    {S : Type} [AddIdempSemiring S] [Zero S]
    (hbasis : IsBasisFor (B : Set aiZeroLang.FinEquation) (finEqTheory aiZeroLang S))
    (hconst : ∀ (A : Type) [AddIdempSemiring A], Nonempty A →
      (∀ e ∈ B, SatisfiesEquation A (elimZeroFinEq zeroSub e).2.1
        (elimZeroFinEq zeroSub e).2.2) →
      ∃ z₀ : A, ∀ y : A, zeroSub.realize (fun _ ↦ y) = z₀)
    {e₀ : addIdempSemiring.FinEquation} (he₀ : e₀ ∈ finEqTheory addIdempSemiring S) :
    Derives ((B.image (elimZeroFinEq zeroSub) : Finset addIdempSemiring.FinEquation) :
      Set addIdempSemiring.FinEquation) e₀.2.1 e₀.2.2 := by
  rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
  intro A hA
  have hmodA : ∀ e ∈ B, SatisfiesEquation A (elimZeroFinEq zeroSub e).2.1
      (elimZeroFinEq zeroSub e).2.2 := fun e he ↦
    mem_modelsFinEquations_iff.mp hA (elimZeroFinEq zeroSub e)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
  rcases isEmpty_or_nonempty A with hEmp | ⟨⟨a₀⟩⟩
  · rw [satisfiesEquation_iff]; intro v
    obtain ⟨i₀, _⟩ := AddIdempSemiring.varFinset_nonempty e₀.2.1
    exact (hEmp.false (v i₀)).elim
  · have hai : ∀ e ∈ AddIdempSemiring.aiAxioms, SatisfiesEquation A e.2.1 e.2.2 := by
      intro e he
      have hsat := hmodA (liftFinEq e)
        (hAi (by rw [aiZeroAiAxioms_def]; exact Finset.mem_image_of_mem liftFinEq he))
      rw [liftFinEq_def, elimZeroFinEq_def, satisfiesEquation_iff] at hsat
      rw [satisfiesEquation_iff]; intro v
      have hv := hsat (Fin.snoc v a₀)
      rw [elimZeroTerm_liftTerm, elimZeroTerm_liftTerm,
        Term.realize_relabel, Term.realize_relabel] at hv
      have hcomp : Fin.snoc v a₀ ∘ Fin.castSucc = v := funext fun i ↦ by simp
      simpa only [hcomp] using hv
    let instA : AddIdempSemiring A := AddIdempSemiring.addIdempSemiringOfModels A hai
    have hcomp : @CompatibleAddIdempSemiring A instA.toAdd instA.toMul A.str :=
      AddIdempSemiring.compatible_addIdempSemiringOfModels A hai
    have hmodA' : ∀ e ∈ B, @SatisfiesEquation _ A (@AddIdempSemiring.toStructure A instA) _
        (elimZeroFinEq zeroSub e).2.1 (elimZeroFinEq zeroSub e).2.2 := fun e he ↦
      (@AddIdempSemiring.satisfiesEquation_iff_of_compatible _ A instA.toAdd instA.toMul
        A.str (@AddIdempSemiring.toStructure A instA) hcomp
        (@AddIdempSemiring.instCompatibleToStructure A instA)
        (elimZeroFinEq zeroSub e).2.1 (elimZeroFinEq zeroSub e).2.2).mp (hmodA e he)
    obtain ⟨z₀, hz₀⟩ := @hconst A instA ⟨a₀⟩ hmodA'
    let instZero : Zero A := ⟨z₀⟩
    have hres := @satisfiesEquation_of_basis_and_elimZero B zeroSub A instA instZero
      hz₀ hmodA' S _ _ hbasis e₀ he₀
    exact (@AddIdempSemiring.satisfiesEquation_iff_of_compatible _ A instA.toAdd instA.toMul
      (@AddIdempSemiring.toStructure A instA) A.str
      (@AddIdempSemiring.instCompatibleToStructure A instA) hcomp e₀.2.1 e₀.2.2).mp hres

private lemma aiZeroAiAxioms_subset_basisFin (m : ℕ) : aiZeroAiAxioms ⊆ basisFin m :=
  Finset.coe_subset.mp (coe_aiZeroAiAxioms_subset_basisC.trans (coe_basisC_subset_basisFin m))

private lemma aiZeroAiAxioms_subset_basisInf : aiZeroAiAxioms ⊆ basisInf :=
  Finset.coe_subset.mp (coe_aiZeroAiAxioms_subset_basisC.trans coe_basisC_subset_basisInf)

/-- Constant-elimination basis transfer for `A_m` (`1 ≤ m`): if `basisFin m` is an equational
basis for `IntervalSemiringFin m` in `(+, *, 0)`, then `binBasisFin m` is an equational basis for
`IntervalSemiringFin m` in `(+, *)`. -/
theorem isBasisFor_binBasisFin_of_isBasisFor {m : ℕ} (hm : 1 ≤ m)
    (hbasis : IsBasisFor (basisFin m : Set aiZeroLang.FinEquation)
      (finEqTheory aiZeroLang (IntervalSemiringFin m))) :
    IsBasisFor (binBasisFin m : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring (IntervalSemiringFin m)) := by
  refine ⟨fun e he ↦ mem_finEqTheory_iff.mpr
    (satisfies_binBasisFin_intervalFin hm e (Finset.mem_coe.mp he)), fun e₀ he₀ ↦ ?_⟩
  rw [binBasisFin_def]
  refine derives_elimZero_of_isBasisFor (aiZeroAiAxioms_subset_basisFin m) hbasis ?_ he₀
  intro A _ ⟨a₀⟩ hmod
  refine ⟨powSucc a₀ m, fun y ↦ ?_⟩
  have hsat := hmod (identityN m) (identityN_mem_basisFin m)
  rw [identityN_def, elimZeroFinEq_def, satisfiesEquation_iff] at hsat
  have hv := hsat (Fin.snoc (fun _ ↦ a₀) y)
  rw [elimZeroTerm_liftTerm, elimZeroTerm_zeroTerm, Term.realize_relabel,
    Term.realize_relabel] at hv
  have hv1 : Fin.snoc (fun _ : Fin (m + 1) ↦ a₀) y ∘ Fin.castSucc = fun _ ↦ a₀ :=
    funext fun _ ↦ by simp
  have hv2 : Fin.snoc (fun _ : Fin (m + 1) ↦ a₀) y ∘ (fun _ : Fin 1 ↦ Fin.last (m + 1)) =
      fun _ ↦ y := funext fun _ ↦ by simp
  rw [hv1, hv2, realize_aiIdentityNLhs_const] at hv
  exact hv.symm

/-- Constant-elimination basis transfer for `A_∞`: if `basisInf` is an equational basis for
`IntervalSemiringInf` in `(+, *, 0)`, then `binBasisInf` is an equational basis for
`IntervalSemiringInf` in `(+, *)`. -/
theorem isBasisFor_binBasisInf_of_isBasisFor
    (hbasis : IsBasisFor (basisInf : Set aiZeroLang.FinEquation)
      (finEqTheory aiZeroLang IntervalSemiringInf)) :
    IsBasisFor (binBasisInf : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring IntervalSemiringInf) := by
  refine ⟨fun e he ↦ mem_finEqTheory_iff.mpr
    (satisfies_binBasisInf_intervalInf e (Finset.mem_coe.mp he)), fun e₀ he₀ ↦ ?_⟩
  rw [binBasisInf_def]
  refine derives_elimZero_of_isBasisFor aiZeroAiAxioms_subset_basisInf hbasis ?_ he₀
  intro A _ ⟨a₀⟩ hmod
  refine ⟨a₀ * a₀, fun y ↦ ?_⟩
  have hsat := hmod identityJ2 identityJ2_mem_basisInf
  rw [identityJ2_def, elimZeroFinEq_def, satisfiesEquation_iff] at hsat
  dsimp only at hsat
  have hv := hsat ![a₀, y]
  rw [elimZeroTerm_liftTerm, elimZeroTerm_zeroTerm, Term.realize_relabel,
    Term.realize_relabel, realize_mulTerm, Term.realize_var] at hv
  have hv1 : (![a₀, y] ∘ Fin.castSucc) 0 = a₀ := rfl
  have hv2 : ![a₀, y] ∘ (fun _ : Fin 1 ↦ Fin.last 1) = fun _ ↦ y := funext fun _ ↦ rfl
  rw [hv1, hv2] at hv
  exact hv.symm

/-- Finite basability of `IntervalSemiringFin m` (`1 ≤ m`) in the binary signature
`addIdempSemiring`, deduced from an expanded-signature basis `basisFin m`. -/
theorem isFinitelyBased_intervalFin_of_isBasisFor {m : ℕ} (hm : 1 ≤ m)
    (hbasis : IsBasisFor (basisFin m : Set aiZeroLang.FinEquation)
      (finEqTheory aiZeroLang (IntervalSemiringFin m))) :
    IsFinitelyBased addIdempSemiring (IntervalSemiringFin m) :=
  ⟨binBasisFin m, isBasisFor_binBasisFin_of_isBasisFor hm hbasis⟩

/-- Finite basability of `IntervalSemiringInf` in the binary signature `addIdempSemiring`,
deduced from an expanded-signature basis `basisInf`. -/
theorem isFinitelyBased_intervalInf_of_isBasisFor
    (hbasis : IsBasisFor (basisInf : Set aiZeroLang.FinEquation)
      (finEqTheory aiZeroLang IntervalSemiringInf)) :
    IsFinitelyBased addIdempSemiring IntervalSemiringInf :=
  ⟨binBasisInf, isBasisFor_binBasisInf_of_isBasisFor hbasis⟩

/-! ### 4. Non-Vacuity Witness -/

section NonVacuityWitness

private theorem constantRemoval_nonvacuity_witness :
    (binBasisFin 4).Nonempty ∧ binBasisInf.Nonempty ∧
    (∀ e ∈ binBasisFin 4, SatisfiesEquation (IntervalSemiringFin 4) e.2.1 e.2.2) ∧
    (∀ e ∈ binBasisInf, SatisfiesEquation IntervalSemiringInf e.2.1 e.2.2) ∧
    ¬ SatisfiesEquation IntervalSemiringInf
      (elimZeroFinEq (finZeroSub 1) (identityN 1)).2.1
      (elimZeroFinEq (finZeroSub 1) (identityN 1)).2.2 := by
  refine ⟨⟨_, mem_binBasisFin_iff.mpr ⟨identityN 4, identityN_mem_basisFin 4, rfl⟩⟩,
    ⟨_, mem_binBasisInf_iff.mpr ⟨identityJ2, identityJ2_mem_basisInf, rfl⟩⟩,
    satisfies_binBasisFin_intervalFin (by decide), satisfies_binBasisInf_intervalInf, ?_⟩
  rw [identityN_def, elimZeroFinEq_def, satisfiesEquation_iff]
  push Not
  refine ⟨![IntervalSemiringInf.interval 0 1 (by decide),
    IntervalSemiringInf.interval 1 2 (by decide), 0], ?_⟩
  simp [elimZeroTerm_zeroTerm, aiIdentityNLhs_def, List.finRange_succ,
    termListProd_cons_cons, termListProd_singleton, Term.realize_relabel]

end NonVacuityWitness

end Papers.arxiv_2609_14349
