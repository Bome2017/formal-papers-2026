module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.DomainAndEval
public import Papers.arxiv_2610_21131.SyntacticProps

/-!
# PER Model Foundations and Universe PER (`sec_comp.tex:1–482`)

This module formalizes Sections 6.1–6.5 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `RelEquiv`, `IsPer`: pointwise equivalence of binary relations and partial equivalence
  relations.
* `PerNf`, `PerNe`, `PerTy`, `PerNeu`, `PerNat`: base readback PERs, neutral PER, and `Nat` PER.
* `PiPer`, `UnivPerAt`, `UnivElem`, `UnivPer`: stratified universe PER `A ≈ A' ∈ 𝒰_i ↘ R`.
* `UnivPer.cumul`, `UnivElem.cumul`, `SemSubty`, `SemSubty.cumul`: universe cumulativity and
  semantic subtyping `A <:_i A'`.

## Source correspondence

* Base, neutral, and `Nat` PERs: `\label{def:per-nf}` (`PerNf`), `\label{def:per-ne}` (`PerNe`),
  `\label{def:per-ty}` (`PerTy`), `\label{lem:base-per}` (`isPer_perNf`, `isPer_perNe`,
  `isPer_perTy`), `\label{def:per-neu}` (`PerNeu`), `\label{def:per-nat}` (`PerNat`),
  `\label{lem:nat-per}` (`isPer_perNat`), `\label{lem:nat-readback}` (`PerNat.readback`).
* Universe PER, cumulativity, and semantic subtyping: `\label{def:per-univ}` (`UnivPerAt`,
  `UnivElem`, `UnivPer`), `\label{lem:cumul}` (`UnivPer.cumul`, `UnivElem.cumul`),
  `\label{def:sem-subty}` (`SemSubty`, `SemSubty.cumul`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Relational Equivalence and PER Predicate (`sec_comp.tex:287–291`) -/

/-- Pointwise logical equivalence `R ⇔ R'` of binary relations on `α`. -/
def RelEquiv {α : Type*} (R R' : α → α → Prop) : Prop :=
  ∀ a a', R a a' ↔ R' a a'

/-- Equivalence unfolding `RelEquiv R R'`. -/
theorem relEquiv_iff {α : Type*} {R R' : α → α → Prop} :
    RelEquiv R R' ↔ ∀ a a', R a a' ↔ R' a a' :=
  Iff.rfl

/-- Pointwise equivalence projection from `RelEquiv R R'`. -/
theorem RelEquiv.iff {α : Type*} {R R' : α → α → Prop}
    (h : RelEquiv R R') (a a' : α) : R a a' ↔ R' a a' :=
  h a a'

/-- Reflexivity of pointwise relational equivalence `RelEquiv`. -/
@[refl]
theorem RelEquiv.refl {α : Type*} (R : α → α → Prop) : RelEquiv R R :=
  fun _ _ => Iff.rfl

/-- Symmetry of pointwise relational equivalence `RelEquiv`. -/
@[symm]
theorem RelEquiv.symm {α : Type*} {R R' : α → α → Prop} (h : RelEquiv R R') :
    RelEquiv R' R :=
  fun a a' => (h a a').symm

/-- Transitivity of pointwise relational equivalence `RelEquiv`. -/
@[trans]
theorem RelEquiv.trans {α : Type*} {R₁ R₂ R₃ : α → α → Prop}
    (h1 : RelEquiv R₁ R₂) (h2 : RelEquiv R₂ R₃) : RelEquiv R₁ R₃ :=
  fun a a' => (h1 a a').trans (h2 a a')

/-- Partial equivalence relation (symmetric and transitive binary relation). -/
def IsPer {α : Type*} (R : α → α → Prop) : Prop :=
  (∀ {a b : α}, R a b → R b a) ∧ (∀ {a b c : α}, R a b → R b c → R a c)

/-- Equivalence unfolding `IsPer R`. -/
theorem isPer_iff {α : Type*} {R : α → α → Prop} :
    IsPer R ↔ (∀ {a b : α}, R a b → R b a) ∧ (∀ {a b c : α}, R a b → R b c → R a c) :=
  Iff.rfl

/-- Symmetry projection of a partial equivalence relation `IsPer R`. -/
theorem IsPer.symm {α : Type*} {R : α → α → Prop} (h : IsPer R) {a b : α} (hab : R a b) :
    R b a :=
  h.1 hab

/-- Transitivity projection of a partial equivalence relation `IsPer R`. -/
theorem IsPer.trans {α : Type*} {R : α → α → Prop} (h : IsPer R) {a b c : α}
    (hab : R a b) (hbc : R b c) : R a c :=
  h.2 hab hbc

/-- Left self-relatedness `R a a` from `R a b` when `R` is a PER. -/
theorem IsPer.self_left {α : Type*} {R : α → α → Prop} (h : IsPer R) {a b : α} (hab : R a b) :
    R a a :=
  h.2 hab (h.1 hab)

/-- Right self-relatedness `R b b` from `R a b` when `R` is a PER. -/
theorem IsPer.self_right {α : Type*} {R : α → α → Prop} (h : IsPer R) {a b : α} (hab : R a b) :
    R b b :=
  h.2 (h.1 hab) hab

/-- Pointwise relational equivalence preserves the PER property `IsPer`. -/
theorem IsPer.of_relEquiv {α : Type*} {R R' : α → α → Prop}
    (hR : IsPer R) (hEq : RelEquiv R R') : IsPer R' := by
  refine ⟨fun hab => (hEq _ _).mp (hR.1 ((hEq _ _).mpr hab)),
    fun hab hbc => (hEq _ _).mp (hR.2 ((hEq _ _).mpr hab) ((hEq _ _).mpr hbc))⟩

/-! ## Base PERs via Readback (`\label{sec:comp:base}`, `sec_comp.tex:48–123`) -/

/-- PER `Nf` on annotated normal forms `d, d' ∈ Df`. -/
def PerNf (d d' : Df) : Prop :=
  ∀ n : ℕ, ∃ w : Exp, ReadNf n d w ∧ ReadNf n d' w

/-- Equivalence unfolding `PerNf d d'`. -/
theorem perNf_iff {d d' : Df} :
    PerNf d d' ↔ ∀ n : ℕ, ∃ w : Exp, ReadNf n d w ∧ ReadNf n d' w :=
  Iff.rfl

/-- PER `Ne` on neutral domain values `e, e' ∈ Dn`. -/
def PerNe (e e' : Dn) : Prop :=
  ∀ n : ℕ, ∃ u : Exp, ReadNe n e u ∧ ReadNe n e' u

/-- Equivalence unfolding `PerNe e e'`. -/
theorem perNe_iff {e e' : Dn} :
    PerNe e e' ↔ ∀ n : ℕ, ∃ u : Exp, ReadNe n e u ∧ ReadNe n e' u :=
  Iff.rfl

/-- PER `Ty` on type domain values `A, A' ∈ D`. -/
def PerTy (A A' : D) : Prop :=
  ∀ n : ℕ, ∃ W : Exp, ReadTy n A W ∧ ReadTy n A' W

/-- Equivalence unfolding `PerTy A A'`. -/
theorem perTy_iff {A A' : D} :
    PerTy A A' ↔ ∀ n : ℕ, ∃ W : Exp, ReadTy n A W ∧ ReadTy n A' W :=
  Iff.rfl

/-- Symmetry of the normal-form readback PER `PerNf`. -/
@[symm]
theorem PerNf.symm {d d' : Df} (h : PerNf d d') : PerNf d' d := by
  intro n
  rcases h n with ⟨w, h1, h2⟩
  exact ⟨w, h2, h1⟩

/-- Transitivity of the normal-form readback PER `PerNf`. -/
@[trans]
theorem PerNf.trans {d₁ d₂ d₃ : Df} (h1 : PerNf d₁ d₂) (h2 : PerNf d₂ d₃) :
    PerNf d₁ d₃ := by
  intro n
  rcases h1 n with ⟨w, h1a, h1b⟩
  rcases h2 n with ⟨w', h2a, h2b⟩
  cases h1b.det h2a
  exact ⟨w, h1a, h2b⟩

/-- `PerNf` is a PER. -/
theorem isPer_perNf : IsPer PerNf := ⟨PerNf.symm, PerNf.trans⟩

/-- Symmetry of the neutral readback PER `PerNe`. -/
@[symm]
theorem PerNe.symm {e e' : Dn} (h : PerNe e e') : PerNe e' e := by
  intro n
  rcases h n with ⟨u, h1, h2⟩
  exact ⟨u, h2, h1⟩

/-- Transitivity of the neutral readback PER `PerNe`. -/
@[trans]
theorem PerNe.trans {e₁ e₂ e₃ : Dn} (h1 : PerNe e₁ e₂) (h2 : PerNe e₂ e₃) :
    PerNe e₁ e₃ := by
  intro n
  rcases h1 n with ⟨u, h1a, h1b⟩
  rcases h2 n with ⟨u', h2a, h2b⟩
  cases h1b.det h2a
  exact ⟨u, h1a, h2b⟩

/-- `PerNe` is a PER. -/
theorem isPer_perNe : IsPer PerNe := ⟨PerNe.symm, PerNe.trans⟩

/-- Symmetry of the type readback PER `PerTy`. -/
@[symm]
theorem PerTy.symm {A A' : D} (h : PerTy A A') : PerTy A' A := by
  intro n
  rcases h n with ⟨W, h1, h2⟩
  exact ⟨W, h2, h1⟩

/-- Transitivity of the type readback PER `PerTy`. -/
@[trans]
theorem PerTy.trans {A₁ A₂ A₃ : D} (h1 : PerTy A₁ A₂) (h2 : PerTy A₂ A₃) :
    PerTy A₁ A₃ := by
  intro n
  rcases h1 n with ⟨W, h1a, h1b⟩
  rcases h2 n with ⟨W', h2a, h2b⟩
  cases h1b.det h2a
  exact ⟨W, h1a, h2b⟩

/-- `PerTy` is a PER. -/
theorem isPer_perTy : IsPer PerTy := ⟨PerTy.symm, PerTy.trans⟩

/-- Every de Bruijn level variable `ℓ_k` is self-related in `PerNe`. -/
theorem PerNe.var (k : ℕ) : PerNe (.var k) (.var k) :=
  fun n => ⟨.var (n - k - 1), ReadNe.var n k, ReadNe.var n k⟩

/-- Neutral application congruence for `PerNe`: if `e ≈ e' ∈ Ne` and `d ≈ d' ∈ Nf`, then
`e $ d ≈ e' $ d' ∈ Ne`. -/
theorem PerNe.app {e e' : Dn} {d d' : Df} (he : PerNe e e') (hd : PerNf d d') :
    PerNe (.app e d) (.app e' d') := by
  intro n
  rcases he n with ⟨u, hu1, hu2⟩
  rcases hd n with ⟨w, hw1, hw2⟩
  exact ⟨.app u w, ReadNe.app hu1 hw1, ReadNe.app hu2 hw2⟩

/-! ## PER for Neutral Domain Values (`\label{sec:comp:neu}`, `sec_comp.tex:125–142`) -/

/-- PER `Neu` on neutral domain values `↑^A(e)`. -/
inductive PerNeu : D → D → Prop where
  /-- Rule `Neu-Mk`: if `e ≈ e' ∈ Ne`, then `↑^A(e) ≈ ↑^{A'}(e') ∈ Neu`. -/
  | mk (A A' : D) {e e' : Dn} : PerNe e e' → PerNeu (.up A e) (.up A' e')

/-- Symmetry of the neutral domain PER `PerNeu`. -/
@[symm]
theorem PerNeu.symm {a a' : D} (h : PerNeu a a') : PerNeu a' a := by
  cases h with
  | mk A A' he => exact PerNeu.mk A' A he.symm

/-- Transitivity of the neutral domain PER `PerNeu`. -/
@[trans]
theorem PerNeu.trans {a₁ a₂ a₃ : D} (h1 : PerNeu a₁ a₂) (h2 : PerNeu a₂ a₃) :
    PerNeu a₁ a₃ := by
  cases h1 with
  | mk A₁ _ he1 =>
    cases h2 with
    | mk _ A₃ he2 => exact PerNeu.mk A₁ A₃ (he1.trans he2)

/-- `PerNeu` is a partial equivalence relation. -/
theorem isPer_perNeu : IsPer PerNeu := ⟨PerNeu.symm, PerNeu.trans⟩

/-! ## PER for Natural Numbers (`\label{sec:comp:nat}`, `sec_comp.tex:144–270`) -/

/-- PER `Nat` on natural-number domain values. -/
inductive PerNat : D → D → Prop where
  /-- Rule `Nat-Ze`: `ze ≈ ze ∈ Nat`. -/
  | ze : PerNat .ze .ze
  /-- Rule `Nat-Su`: if `a ≈ a' ∈ Nat`, then `su(a) ≈ su(a') ∈ Nat`. -/
  | su {a a' : D} : PerNat a a' → PerNat (.su a) (.su a')
  /-- Rule `Nat-Ne`: if `e ≈ e' ∈ Ne`, then `↑^N(e) ≈ ↑^N(e') ∈ Nat`. -/
  | ne {e e' : Dn} : PerNe e e' → PerNat (.up .n e) (.up .n e')

/-- Symmetry of the natural-number PER `PerNat`. -/
@[symm]
theorem PerNat.symm {a a' : D} (h : PerNat a a') : PerNat a' a := by
  induction h with
  | ze => exact PerNat.ze
  | su _ ih => exact PerNat.su ih
  | ne he => exact PerNat.ne he.symm

/-- Transitivity of the natural-number PER `PerNat`. -/
@[trans]
theorem PerNat.trans {a₁ a₂ a₃ : D} (h1 : PerNat a₁ a₂) (h2 : PerNat a₂ a₃) :
    PerNat a₁ a₃ := by
  induction h1 generalizing a₃ with
  | ze => exact h2
  | su _ ih =>
    cases h2 with
    | su h2' => exact PerNat.su (ih h2')
  | ne he1 =>
    cases h2 with
    | ne he2 => exact PerNat.ne (he1.trans he2)

/-- `PerNat` is symmetric and transitive. -/
theorem isPer_perNat : IsPer PerNat := ⟨PerNat.symm, PerNat.trans⟩

/-- If `a ≈ a' ∈ Nat`, then
`↓^N(a) ≈ ↓^N(a') ∈ Nf`. -/
theorem PerNat.readback {a a' : D} (h : PerNat a a') :
    PerNf (.down .n a) (.down .n a') := by
  induction h with
  | ze =>
    intro n
    exact ⟨.ze, ReadNf.nZe n, ReadNf.nZe n⟩
  | su _ ih =>
    intro n
    rcases ih n with ⟨w, hw1, hw2⟩
    exact ⟨.su w, ReadNf.nSu hw1, ReadNf.nSu hw2⟩
  | ne he =>
    intro n
    rcases he n with ⟨u, hu1, hu2⟩
    exact ⟨u, ReadNf.nNe .n hu1, ReadNf.nNe .n hu2⟩

/-! ## Universe PER `𝒰_i` (`\label{sec:comp:univ}`, `sec_comp.tex:272–371`) -/

/-- Canonical function-space PER on `Π(A, T, ρ)` given domain PER `R_I` and codomain
PER family `R_O`. -/
def PiPer (R_I : D → D → Prop) (R_O : ∀ {a a' : D}, R_I a a' → D → D → Prop)
    (f f' : D) : Prop :=
  ∀ {a a' : D} (h : R_I a a'),
    ∃ c c' : D, EvalApp f a c ∧ EvalApp f' a' c' ∧ R_O h c c'

/-- Equivalence unfolding `PiPer R_I R_O f f'`. -/
theorem piPer_iff {R_I : D → D → Prop} {R_O : ∀ {a a' : D}, R_I a a' → D → D → Prop}
    {f f' : D} :
    PiPer R_I R_O f f' ↔
      ∀ {a a' : D} (h : R_I a a'),
        ∃ c c' : D, EvalApp f a c ∧ EvalApp f' a' c' ∧ R_O h c c' :=
  Iff.rfl

/-- Single-level inductive definition of `A ≈ A' ∈ 𝒰_i ↘ R` parameterized by the lower-level
universe membership relations `U_lt : ∀ j < i, D → D → Prop`. -/
inductive UnivPerAt (i : ℕ) (U_lt : ∀ j < i, D → D → Prop) :
    D → D → (D → D → Prop) → Prop where
  /-- Rule `U-Ne`: neutral types with `b ≈ b' ∈ Ne` and `R ⇔ Neu`. -/
  | uNe (A A' : D) {b b' : Dn} {R : D → D → Prop} :
      PerNe b b' → RelEquiv R PerNeu → UnivPerAt i U_lt (.up A b) (.up A' b') R
  /-- Rule `U-Univ`: universe code `U_j` with `j < i` and `R ⇔ 𝒰_j`. -/
  | uUniv {j : ℕ} {R : D → D → Prop} (hj : j < i) :
      RelEquiv R (U_lt j hj) → UnivPerAt i U_lt (.u j) (.u j) R
  /-- Rule `U-Nat`: natural number type `N` with `R ⇔ Nat`. -/
  | uNat {R : D → D → Prop} :
      RelEquiv R PerNat → UnivPerAt i U_lt .n .n R
  /-- Rule `U-Pi`: dependent product type `Π(A, T, ρ) ≈ Π(A', T', ρ') ∈ 𝒰_i ↘ R`. -/
  | uPi {A A' : D} {T T' : Exp} {ρ ρ' : Env}
      {R_I : D → D → Prop}
      {B B' : ∀ {a a' : D}, R_I a a' → D}
      {R_O : ∀ {a a' : D}, R_I a a' → D → D → Prop}
      {R : D → D → Prop} :
      UnivPerAt i U_lt A A' R_I →
      IsPer R_I →
      (∀ {a a' : D} (h : R_I a a'), Eval T (envExt ρ a) (B h)) →
      (∀ {a a' : D} (h : R_I a a'), Eval T' (envExt ρ' a') (B' h)) →
      (∀ {a a' : D} (h : R_I a a'), UnivPerAt i U_lt (B h) (B' h) (R_O h)) →
      RelEquiv R (PiPer R_I R_O) →
      UnivPerAt i U_lt (.pi A T ρ) (.pi A' T' ρ') R

/-- Type-level relatedness `A ≈ A' ∈ 𝒰_i` defined by strong recursion on `i : ℕ`. -/
def UnivElem (i : ℕ) : D → D → Prop :=
  fun A A' => ∃ R₀ : D → D → Prop, UnivPerAt i (fun j _ => UnivElem j) A A' R₀
termination_by i

/-- Universe PER `A ≈ A' ∈ 𝒰_i ↘ R`. -/
def UnivPer (i : ℕ) (A A' : D) (R : D → D → Prop) : Prop :=
  UnivPerAt i (fun j _ => UnivElem j) A A' R

/-- Characterization of `UnivElem i A A'` as the existence of `R` with `UnivPer i A A' R`. -/
theorem univElem_iff {i : ℕ} {A A' : D} :
    UnivElem i A A' ↔ ∃ R, UnivPer i A A' R := by
  rw [UnivElem]
  rfl

/-- Equivalence expressing `UnivPer i A A' R` via `UnivPerAt i (fun j _ => UnivElem j)`. -/
theorem univPer_iff {i : ℕ} {A A' : D} {R : D → D → Prop} :
    UnivPer i A A' R ↔ UnivPerAt i (fun j _ => UnivElem j) A A' R :=
  Iff.rfl

/-- Constructor `U-Ne` for `UnivPer`. -/
theorem UnivPer.uNe {i : ℕ} (A A' : D) {b b' : Dn} {R : D → D → Prop}
    (hb : PerNe b b') (hR : RelEquiv R PerNeu) :
    UnivPer i (.up A b) (.up A' b') R :=
  UnivPerAt.uNe A A' hb hR

/-- Constructor `U-Univ` for `UnivPer`. -/
theorem UnivPer.uUniv {i j : ℕ} {R : D → D → Prop} (hj : j < i)
    (hR : RelEquiv R (UnivElem j)) :
    UnivPer i (.u j) (.u j) R :=
  UnivPerAt.uUniv hj hR

/-- Constructor `U-Nat` for `UnivPer`. -/
theorem UnivPer.uNat {i : ℕ} {R : D → D → Prop} (hR : RelEquiv R PerNat) :
    UnivPer i .n .n R :=
  UnivPerAt.uNat hR

/-- Constructor `U-Pi` for `UnivPer`. -/
theorem UnivPer.uPi {i : ℕ} {A A' : D} {T T' : Exp} {ρ ρ' : Env}
    {R_I : D → D → Prop}
    {B B' : ∀ {a a' : D}, R_I a a' → D}
    {R_O : ∀ {a a' : D}, R_I a a' → D → D → Prop}
    {R : D → D → Prop}
    (hA : UnivPer i A A' R_I) (hPerI : IsPer R_I)
    (hBT : ∀ {a a' : D} (h : R_I a a'), Eval T (envExt ρ a) (B h))
    (hBT' : ∀ {a a' : D} (h : R_I a a'), Eval T' (envExt ρ' a') (B' h))
    (hCod : ∀ {a a' : D} (h : R_I a a'), UnivPer i (B h) (B' h) (R_O h))
    (hR : RelEquiv R (PiPer R_I R_O)) :
    UnivPer i (.pi A T ρ) (.pi A' T' ρ') R :=
  UnivPerAt.uPi hA hPerI hBT hBT' hCod hR

/-- Right-equivalence invariance of `UnivPer`: if `A ≈ A' ∈ 𝒰_i ↘ R` and `R ⇔ R'`,
then `A ≈ A' ∈ 𝒰_i ↘ R'`. -/
theorem UnivPer.relEquiv_right {i : ℕ} {A A' : D} {R R' : D → D → Prop}
    (h : UnivPer i A A' R) (hEq : RelEquiv R R') :
    UnivPer i A A' R' := by
  cases h with
  | uNe A A' hb hR => exact UnivPerAt.uNe A A' hb (hEq.symm.trans hR)
  | uUniv hj hR => exact UnivPerAt.uUniv hj (hEq.symm.trans hR)
  | uNat hR => exact UnivPerAt.uNat (hEq.symm.trans hR)
  | uPi hA hPerI hBT hBT' hCod hR =>
    exact UnivPerAt.uPi hA hPerI hBT hBT' hCod (hEq.symm.trans hR)

/-! ## Cumulativity (`\label{sec:comp:cumul}`, `sec_comp.tex:374–439`) -/

/-- If `A ≈ A' ∈ 𝒰_i ↘ R` and `i ≤ j`, then
`A ≈ A' ∈ 𝒰_j ↘ R`. -/
theorem UnivPer.cumul {i j : ℕ} {A A' : D} {R : D → D → Prop}
    (h : UnivPer i A A' R) (hij : i ≤ j) : UnivPer j A A' R := by
  unfold UnivPer at h ⊢
  induction h with
  | uNe A A' hb hR => exact UnivPerAt.uNe A A' hb hR
  | uUniv hki hR => exact UnivPerAt.uUniv (Nat.lt_of_lt_of_le hki hij) hR
  | uNat hR => exact UnivPerAt.uNat hR
  | uPi _ hPerI hBT hBT' _ hR ihA ihCod =>
    exact UnivPerAt.uPi ihA hPerI hBT hBT' (fun h => ihCod h) hR

/-- Cumulativity of type-level universe relatedness: if `A ≈ A' ∈ 𝒰_i` and `i ≤ j`, then
`A ≈ A' ∈ 𝒰_j`. -/
theorem UnivElem.cumul {i j : ℕ} {A A' : D} (h : UnivElem i A A') (hij : i ≤ j) :
    UnivElem j A A' := by
  rw [univElem_iff] at h ⊢
  rcases h with ⟨R, hR⟩
  exact ⟨R, hR.cumul hij⟩

/-! ## Semantic Subtyping (`\label{sec:comp:subtyping}`, `sec_comp.tex:441–481`) -/

/-- Semantic subtyping `A <:_i A'` at universe
level `i`. -/
inductive SemSubty (i : ℕ) : D → D → Prop where
  /-- Rule `<:-Ne`: if `b ≈ b' ∈ Ne`, then `↑^A(b) <:_i ↑^{A'}(b')`. -/
  | subNe (A A' : D) {b b' : Dn} :
      PerNe b b' → SemSubty i (.up A b) (.up A' b')
  /-- Rule `<:-Univ`: if `j ≤ k` and `k < i`, then `U_j <:_i U_k`. -/
  | subUniv {j k : ℕ} :
      j ≤ k → k < i → SemSubty i (.u j) (.u k)
  /-- Rule `<:-Nat`: `N <:_i N`. -/
  | subNat : SemSubty i .n .n
  /-- Rule `<:-Pi`: covariant codomain subtyping for `Π`-types. -/
  | subPi {A A' : D} {T T' : Exp} {ρ ρ' : Env} {R_I : D → D → Prop}
      {B B' : ∀ {a a' : D}, R_I a a' → D} :
      UnivPer i A A' R_I →
      (∀ {a a' : D} (h : R_I a a'), Eval T (envExt ρ a) (B h)) →
      (∀ {a a' : D} (h : R_I a a'), Eval T' (envExt ρ' a') (B' h)) →
      (∀ {a a' : D} (h : R_I a a'), SemSubty i (B h) (B' h)) →
      UnivElem i (.pi A T ρ) (.pi A T ρ) →
      UnivElem i (.pi A' T' ρ') (.pi A' T' ρ') →
      SemSubty i (.pi A T ρ) (.pi A' T' ρ')

/-- Cumulativity of semantic subtyping: if `A <:_i A'` and `i ≤ j`, then `A <:_j A'`. -/
theorem SemSubty.cumul {i j : ℕ} {A A' : D}
    (h : SemSubty i A A') (hij : i ≤ j) : SemSubty j A A' := by
  induction h with
  | subNe A A' hb => exact SemSubty.subNe A A' hb
  | subUniv h1 h2 => exact SemSubty.subUniv h1 (Nat.lt_of_lt_of_le h2 hij)
  | subNat => exact SemSubty.subNat
  | subPi hA hBT hBT' _ hPi1 hPi2 ihCod =>
    exact SemSubty.subPi (hA.cumul hij) hBT hBT' (fun h => ihCod h)
      (hPi1.cumul hij) (hPi2.cumul hij)

end Papers.arxiv_2610_21131
