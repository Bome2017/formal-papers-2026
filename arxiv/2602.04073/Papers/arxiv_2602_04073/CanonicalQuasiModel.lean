module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.CanonicalQuasiSubst
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Canonical Stalnakerian Quasi-Selection Models

Formalizes the Henkin Lindenbaum construction and canonical Stalnakerian quasi-selection models
for $\mathsf{QC2}$, $\mathsf{QC2_=}$, $\mathsf{QC2^v_{E/=}}$, and $\mathsf{QC2^c_{E/=}}$
(and thereby $\mathsf{QST}$) from Section 3 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.IsConsistent`, `Papers.arxiv_2602_04073.IsMaxConsistent`,
  `Papers.arxiv_2602_04073.IsNestedAllWitnessed`,
  `Papers.arxiv_2602_04073.CanSys.henkinLindenbaum`: consistency, Henkin witnessing, and
  Lindenbaum extension.
* `Papers.arxiv_2602_04073.CanDomain`, `Papers.arxiv_2602_04073.IsGoodMCS`,
  `Papers.arxiv_2602_04073.CanWorld`, `Papers.arxiv_2602_04073.CanSys.canonicalModel`:
  canonical domain, admissible worlds, and quasi-selection model.
* `Papers.arxiv_2602_04073.CanSys.canonicalModel_isStalnakerian`,
  `Papers.arxiv_2602_04073.CanSys.canonicalModel_truthLemma`,
  `Papers.arxiv_2602_04073.CanSys.canonicalModel_completeness`: Stalnakerian properties,
  Truth Lemma, and completeness witnesses.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 633–636.
* `arXiv:2602.04073v1`, `main.tex` lines 680–683.
* `arXiv:2602.04073v1`, `main.tex` lines 719–723.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Maximal Consistent Sets and Henkin Lindenbaum Lemma -/

/-- Consistency of a set of formulas `W` with respect to proof predicate `P`. -/
def IsConsistent {s : LangSig} (P : Formula s → Prop) (W : Set (Formula s)) : Prop :=
  ∀ Γ : List (Formula s), (∀ γ ∈ Γ, γ ∈ W) → ¬ P (.imp (Formula.conjList Γ) .bot)

/-- Maximal `P`-consistent set of formulas. -/
def IsMaxConsistent {s : LangSig} (P : Formula s → Prop) (W : Set (Formula s)) : Prop :=
  IsConsistent P W ∧ ∀ φ : Formula s, φ ∈ W ∨ .neg φ ∈ W

/-- Henkin nested-$\forall$-witness property for a set of formulas `W`. -/
def IsNestedAllWitnessed {s : LangSig} (exForm : ℕ → Formula s) (W : Set (Formula s)) : Prop :=
  ∀ (αs : List (Formula s)) (x : ℕ) (φ : Formula s),
    Formula.nestedWould αs (.all x φ) ∉ W →
      ∃ y : ℕ, Formula.nestedWould αs (.imp (exForm y) (φ.substSingle x y)) ∉ W

private theorem conjList_imp_mem {s : LangSig} {P : Formula s → Prop} (H : HSys P) :
    ∀ {L : List (Formula s)} {γ : Formula s}, γ ∈ L → P (.imp (Formula.conjList L) γ)
  | [], _, h => nomatch h
  | θ :: L, γ, h => by
      rw [Formula.conjList_cons]
      rcases List.mem_cons.mp h with rfl | hL
      · exact H.taut (.imp (.and .v0 .v1) .v0) γ (Formula.conjList L)
      · exact H.tr (H.taut (.imp (.and .v0 .v1) .v1) θ (Formula.conjList L))
          (conjList_imp_mem H hL)

private theorem conjList_imp_conjList {s : LangSig} {P : Formula s → Prop} (H : HSys P)
    {L : List (Formula s)} : ∀ {Δ : List (Formula s)},
      (∀ γ ∈ Δ, γ ∈ L) → P (.imp (Formula.conjList L) (Formula.conjList Δ))
  | [], _ => by rw [Formula.conjList_nil]; exact H.wk _ H.top
  | γ :: Δ, hsub => by
      rw [Formula.conjList_cons]
      exact H.andIntro (conjList_imp_mem H (hsub γ List.mem_cons_self))
        (conjList_imp_conjList H fun δ hδ ↦ hsub δ (List.mem_cons_of_mem γ hδ))

private theorem IsMaxConsistent.not_bot_mem {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) : (.bot : Formula s) ∉ W :=
  fun hbot ↦ hW.1 [.bot] (fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hbot)
    (by
      rw [Formula.conjList_cons, Formula.conjList_nil]
      exact H.taut (.imp (.and .bot .top) .bot))

private theorem IsMaxConsistent.mem_of_proves {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) {φ : Formula s} (hp : P φ) :
    φ ∈ W := by
  refine (hW.2 φ).resolve_right fun hneg ↦
    hW.1 [.neg φ] (fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hneg) ?_
  rw [Formula.conjList_cons, Formula.conjList_nil]
  exact H.mp hp (H.taut (.imp .v0 (.imp (.and (.neg .v0) .top) .bot)) φ)

private theorem IsMaxConsistent.mp_mem {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) {φ ψ : Formula s}
    (hφ : φ ∈ W) (himp : .imp φ ψ ∈ W) : ψ ∈ W := by
  refine (hW.2 ψ).resolve_right fun hneg ↦ hW.1 [φ, .imp φ ψ, .neg ψ] (fun γ hγ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl | rfl <;> assumption) ?_
  rw [Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_nil]
  exact H.taut (.imp (.and .v0 (.and (.imp .v0 .v1) (.and (.neg .v1) .top))) .bot) φ ψ

private theorem IsMaxConsistent.not_mem_iff_neg_mem {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (φ : Formula s) :
    φ ∉ W ↔ .neg φ ∈ W := by
  refine ⟨fun hnot ↦ (hW.2 φ).resolve_left hnot, fun hneg hmem ↦ hW.1 [φ, .neg φ] (fun γ hγ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl <;> assumption) ?_⟩
  rw [Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_nil]
  exact H.taut (.imp (.and .v0 (.and (.neg .v0) .top)) .bot) φ

private theorem IsMaxConsistent.imp_mem_iff {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (φ ψ : Formula s) :
    .imp φ ψ ∈ W ↔ (φ ∈ W → ψ ∈ W) := by
  refine ⟨fun himp hφ ↦ hW.mp_mem H hφ himp, fun h ↦ ?_⟩
  by_cases hφ : φ ∈ W
  · exact hW.mp_mem H (h hφ) (hW.mem_of_proves H (H.taut (.imp .v1 (.imp .v0 .v1)) φ ψ))
  · exact hW.mp_mem H ((hW.not_mem_iff_neg_mem H φ).mp hφ)
      (hW.mem_of_proves H (H.taut (.imp (.neg .v0) (.imp .v0 .v1)) φ ψ))

private theorem IsMaxConsistent.and_mem_iff {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (φ ψ : Formula s) :
    φ.and ψ ∈ W ↔ φ ∈ W ∧ ψ ∈ W := by
  rw [Formula.and_def, ← hW.not_mem_iff_neg_mem H, hW.imp_mem_iff H, ← hW.not_mem_iff_neg_mem H]
  tauto

private theorem IsMaxConsistent.or_mem_iff {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (φ ψ : Formula s) :
    φ.or ψ ∈ W ↔ φ ∈ W ∨ ψ ∈ W := by
  rw [Formula.or_def, hW.imp_mem_iff H, ← hW.not_mem_iff_neg_mem H]; tauto

private theorem IsMaxConsistent.iff_mem_iff {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (φ ψ : Formula s) :
    φ.iff ψ ∈ W ↔ (φ ∈ W ↔ ψ ∈ W) := by
  rw [Formula.iff_def, hW.and_mem_iff H, hW.imp_mem_iff H, hW.imp_mem_iff H]; tauto

private theorem IsMaxConsistent.conjList_mem_iff {s : LangSig} {P : Formula s → Prop}
    {W : Set (Formula s)} (H : HSys P) (hW : IsMaxConsistent P W) (Γ : List (Formula s)) :
    Formula.conjList Γ ∈ W ↔ ∀ γ ∈ Γ, γ ∈ W := by
  induction Γ with
  | nil => simp [hW.mem_of_proves H H.top]
  | cons γ Γ ih => simp [hW.and_mem_iff H, ih]

private theorem IsMaxConsistent.subset_eq {s : LangSig} {P : Formula s → Prop}
    {W₁ W₂ : Set (Formula s)} (H : HSys P) (h₁ : IsMaxConsistent P W₁)
    (h₂ : IsMaxConsistent P W₂) (hsub : W₁ ⊆ W₂) : W₁ = W₂ := by
  ext φ; refine ⟨fun h ↦ hsub h, fun h ↦ ?_⟩
  by_contra hnot
  exact (h₂.not_mem_iff_neg_mem H φ).mpr (hsub ((h₁.not_mem_iff_neg_mem H φ).mp hnot)) h

private def ListConsistent {s : LangSig} (P : Formula s → Prop) (Γ : List (Formula s)) : Prop :=
  ¬ P (.imp (Formula.conjList Γ) .bot)

private noncomputable def henkinStep {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (enumF : ℕ → Formula s) (enumT : ℕ → List (Formula s) × ℕ × Formula s)
    (n : ℕ) (Γ : List (Formula s)) : List (Formula s) := by
  classical
  exact if n % 2 = 0 then
    let θ := enumF (n / 2)
    if ListConsistent P (θ :: Γ) then θ :: Γ else .neg θ :: Γ
  else
    let t := enumT (n / 2)
    let ψ := Formula.nestedWould t.1 (.all t.2.1 t.2.2)
    if ListConsistent P (ψ :: Γ) then ψ :: Γ
    else
      let avoid := (Formula.conjList Γ).freeVars ∪ (Formula.all t.2.1 t.2.2).freeVars ∪
        (Formula.conjList t.1).freeVars
      let y := extFresh 0 avoid
      .neg (Formula.nestedWould t.1 (.imp (S.exForm y) (t.2.2.substSingle t.2.1 y))) :: Γ

private noncomputable def henkinChain {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (enumF : ℕ → Formula s) (enumT : ℕ → List (Formula s) × ℕ × Formula s)
    (φ₀ : Formula s) : ℕ → List (Formula s)
  | 0 => [.neg φ₀]
  | n + 1 => henkinStep S enumF enumT n (henkinChain S enumF enumT φ₀ n)

private theorem henkinStep_mem {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (enumF : ℕ → Formula s) (enumT : ℕ → List (Formula s) × ℕ × Formula s)
    (n : ℕ) (Γ : List (Formula s)) {γ : Formula s} (hγ : γ ∈ Γ) :
    γ ∈ henkinStep S enumF enumT n Γ := by
  dsimp [henkinStep]
  split_ifs <;> exact List.mem_cons_of_mem _ hγ

private theorem henkinChain_mono {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (enumF : ℕ → Formula s) (enumT : ℕ → List (Formula s) × ℕ × Formula s)
    (φ₀ : Formula s) {m n : ℕ} (hmn : m ≤ n) :
    ∀ γ ∈ henkinChain S enumF enumT φ₀ m, γ ∈ henkinChain S enumF enumT φ₀ n := by
  induction hmn with
  | refl => exact fun _ h ↦ h
  | step _ ih => exact fun γ hγ ↦ henkinStep_mem S enumF enumT _ _ (ih γ hγ)

private theorem henkinStep_consistent {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (enumF : ℕ → Formula s) (enumT : ℕ → List (Formula s) × ℕ × Formula s)
    (n : ℕ) {Γ : List (Formula s)} (hΓ : ListConsistent P Γ) :
    ListConsistent P (henkinStep S enumF enumT n Γ) := by
  classical
  let H := S.c2.toHSys
  dsimp [henkinStep]
  split_ifs with heven hcons1 hcons2
  · exact hcons1
  · intro hbad; apply hΓ
    have h1 : P (.imp (.and (enumF (n / 2)) (Formula.conjList Γ)) .bot) := by
      have h' : ¬¬ P (.imp (Formula.conjList (enumF (n / 2) :: Γ)) .bot) := hcons1
      have h'' := not_not.mp h'
      rwa [Formula.conjList_cons] at h''
    have h2 : P (.imp (.and (.neg (enumF (n / 2))) (Formula.conjList Γ)) .bot) := by
      simpa [ListConsistent, Formula.conjList_cons] using hbad
    exact H.mp h2 (H.mp h1 (H.taut
      (.imp (.imp (.and .v0 .v1) .bot) (.imp (.imp (.and (.neg .v0) .v1) .bot) (.imp .v1 .bot)))
      (enumF (n / 2)) (Formula.conjList Γ)))
  · exact hcons2
  · intro hbad; apply hΓ
    set t := enumT (n / 2); let ψ := Formula.nestedWould t.1 (.all t.2.1 t.2.2)
    let γ := Formula.conjList Γ
    let avoid := γ.freeVars ∪ (Formula.all t.2.1 t.2.2).freeVars ∪ (Formula.conjList t.1).freeVars
    let y := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
    have hyγ : y ∉ γ.freeVars := fun hm ↦
      hnot y (Finset.mem_union_left _ (Finset.mem_union_left _ hm)) rfl
    have hyφ : y ∉ (Formula.all t.2.1 t.2.2).freeVars := fun hm ↦
      hnot y (Finset.mem_union_left _ (Finset.mem_union_right _ hm)) rfl
    have hyα : ∀ α ∈ t.1, y ∉ α.freeVars := fun α hα hm ↦
      hnot y (Finset.mem_union_right _ (subset_freeVars_conjList hα hm)) rfl
    let ξ := Formula.nestedWould t.1 (.imp (S.exForm y) (t.2.2.substSingle t.2.1 y))
    have hneg : P (.imp (.and (.neg ξ) γ) .bot) := by
      simpa [ListConsistent, Formula.conjList_cons, ξ, γ, y, avoid, t] using hbad
    have himpξ : P (.imp γ ξ) :=
      H.mp hneg (H.taut (.imp (.imp (.and (.neg .v0) .v1) .bot) (.imp .v1 .v0)) ξ γ)
    have himpψ : P (.imp γ ψ) := S.allIntro hyα hyγ hyφ himpξ
    have h1 : P (.imp (.and ψ γ) .bot) := by
      have h' : ¬¬ P (.imp (Formula.conjList (ψ :: Γ)) .bot) := hcons2
      have h'' := not_not.mp h'
      rwa [Formula.conjList_cons] at h''
    exact H.mp h1 (H.mp himpψ (H.taut
      (.imp (.imp .v0 .v1) (.imp (.imp (.and .v1 .v0) .bot) (.imp .v0 .bot))) γ ψ))

/-- Henkin Lindenbaum extension: any unprovable formula `φ` has a negated maximal consistent
Henkin-witnessed extension `w₀`. -/
theorem CanSys.henkinLindenbaum {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {φ : Formula s} (hφ : ¬ P φ) :
    ∃ w₀ : Set (Formula s), (.neg φ) ∈ w₀ ∧ IsMaxConsistent P w₀ ∧
      IsNestedAllWitnessed S.exForm w₀ := by
  classical
  let H := S.c2.toHSys
  rcases exists_surjective_nat (Formula s) with ⟨enumF, henumF⟩
  rcases exists_surjective_nat (List (Formula s) × ℕ × Formula s) with ⟨enumT, henumT⟩
  let ch := henkinChain S enumF enumT φ
  have hcons0 : ListConsistent P (ch 0) := fun hbad ↦ hφ (by
    have hbad' : P (.imp (.and (.neg φ) .top) .bot) := by
      simpa [ch, henkinChain, Formula.conjList_cons, Formula.conjList_nil] using hbad
    exact H.mp hbad' (H.mp H.top (H.taut
      (.imp .top (.imp (.imp (.and (.neg .v0) .top) .bot) .v0)) φ)))
  have hcons : ∀ n, ListConsistent P (ch n) := by
    intro n; induction n with
    | zero => exact hcons0
    | succ n ih => exact henkinStep_consistent S enumF enumT n ih
  let w₀ : Set (Formula s) := {θ | ∃ n, θ ∈ ch n}
  refine ⟨w₀, ⟨0, by simp [ch, henkinChain]⟩, ⟨?_, ?_⟩, ?_⟩
  · intro Δ hΔ hbad
    have hbound : ∀ Δ : List (Formula s), (∀ γ ∈ Δ, γ ∈ w₀) → ∃ m, ∀ γ ∈ Δ, γ ∈ ch m := by
      intro Δ; induction Δ with
      | nil => exact fun _ ↦ ⟨0, fun _ h ↦ nomatch h⟩
      | cons γ Δ ih =>
          intro hΔ'
          rcases hΔ' γ List.mem_cons_self with ⟨m₁, hm₁⟩
          rcases ih (fun δ hδ ↦ hΔ' δ (List.mem_cons_of_mem γ hδ)) with ⟨m₂, hm₂⟩
          refine ⟨max m₁ m₂, fun δ hδ ↦ ?_⟩
          rcases List.mem_cons.mp hδ with rfl | hδ'
          · exact henkinChain_mono S enumF enumT φ (le_max_left _ _) _ hm₁
          · exact henkinChain_mono S enumF enumT φ (le_max_right _ _) _ (hm₂ δ hδ')
    rcases hbound Δ hΔ with ⟨m, hm⟩
    exact hcons m (H.tr (conjList_imp_conjList H hm) hbad)
  · intro θ
    rcases henumF θ with ⟨k, rfl⟩
    have hstep : enumF k ∈ henkinStep S enumF enumT (2 * k) (ch (2 * k)) ∨
        .neg (enumF k) ∈ henkinStep S enumF enumT (2 * k) (ch (2 * k)) := by
      dsimp [henkinStep]
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      split_ifs <;> [exact Or.inl List.mem_cons_self; exact Or.inr List.mem_cons_self]
    exact hstep.elim (fun h ↦ Or.inl ⟨2 * k + 1, h⟩) (fun h ↦ Or.inr ⟨2 * k + 1, h⟩)
  · intro αs x ψ hnot
    rcases henumT (αs, x, ψ) with ⟨k, hk⟩
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hstep : henkinStep S enumF enumT (2 * k + 1) (ch (2 * k + 1)) = ch (2 * k + 2) := rfl
    dsimp [henkinStep] at hstep
    simp only [hmod, ↓reduceIte, hdiv, hk] at hstep
    split_ifs at hstep with hcan
    · exact absurd ⟨2 * k + 2, by rw [← hstep]; exact List.mem_cons_self⟩ hnot
    · set avoid := (Formula.conjList (ch (2 * k + 1))).freeVars ∪ (Formula.all x ψ).freeVars ∪
        (Formula.conjList αs).freeVars
      set y := extFresh 0 avoid
      let ξ := Formula.nestedWould αs (.imp (S.exForm y) (ψ.substSingle x y))
      refine ⟨y, fun hmem ↦ ?_⟩
      have hneg_mem : Formula.neg ξ ∈ w₀ := ⟨2 * k + 2, by rw [← hstep]; exact List.mem_cons_self⟩
      rcases hmem with ⟨m₁, hm₁⟩; rcases hneg_mem with ⟨m₂, hm₂⟩
      let m := max m₁ m₂
      have hm1 := henkinChain_mono S enumF enumT φ (le_max_left m₁ m₂) _ hm₁
      have hm2 := henkinChain_mono S enumF enumT φ (le_max_right m₁ m₂) _ hm₂
      exact hcons m (H.tr (conjList_imp_conjList H (Δ := [ξ, .neg ξ]) (fun δ hδ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl <;> assumption))
        (by rw [Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_nil]
            exact H.taut (.imp (.and .v0 (.and (.neg .v0) .top)) .bot) ξ))

/-! ### Canonical Stalnakerian Quasi-Selection Model and Truth Lemma -/

/-- Canonical domain for signature `s` relative to base MCS `w₀`: quotient of `ℕ` by
`(· = ·) ∈ w₀` when `s = .withEq`, and `ℕ` otherwise. -/
@[expose] def CanDomain : (s : LangSig) → Set (Formula s) → Type
  | .base, _ => ℕ
  | .withE, _ => ℕ
  | .withEq, w₀ => Quot (fun x y : ℕ ↦ Formula.eqPred x y ∈ w₀)

instance instNonemptyCanDomain (s : LangSig) (w₀ : Set (Formula s)) :
    Nonempty (CanDomain s w₀) :=
  match s with
  | .base => ⟨(0 : ℕ)⟩
  | .withE => ⟨(0 : ℕ)⟩
  | .withEq => ⟨Quot.mk _ 0⟩

/-- Canonical quotient projection `ℕ → CanDomain s w₀`. -/
@[expose] def canMk : {s : LangSig} → {w₀ : Set (Formula s)} → ℕ → CanDomain s w₀
  | .base, _, x => x
  | .withE, _, x => x
  | .withEq, _, x => Quot.mk _ x

/-- Canonical representative map `CanDomain s w₀ → ℕ` satisfying `canMk (canRep a) = a`. -/
@[expose] noncomputable def canRep : {s : LangSig} → {w₀ : Set (Formula s)} → CanDomain s w₀ → ℕ
  | .base, _, a => a
  | .withE, _, a => a
  | .withEq, _, a => Quot.out a

@[simp]
theorem canMk_canRep {s : LangSig} {w₀ : Set (Formula s)} (a : CanDomain s w₀) :
    canMk (canRep a) = a := by
  cases s <;> [rfl; rfl; exact Quot.out_eq a]

private theorem CanSys.eqPred_equivalence {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    {w₀ : Set (Formula .withEq)} (hw₀ : IsMaxConsistent P w₀) :
    Equivalence (fun x y : ℕ ↦ Formula.eqPred x y ∈ w₀) where
  refl x := hw₀.mem_of_proves S.c2.toHSys (S.eqRefl rfl x)
  symm h := hw₀.mp_mem S.c2.toHSys h (hw₀.mem_of_proves S.c2.toHSys (S.eqSymm _ _))
  trans h1 h2 := by
    have hand := (hw₀.and_mem_iff S.c2.toHSys _ _).mpr ⟨h1, h2⟩
    exact hw₀.mp_mem S.c2.toHSys hand (hw₀.mem_of_proves S.c2.toHSys (S.eqTrans _ _ _))

private theorem canMk_eq_iff {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    {w₀ : Set (Formula .withEq)} (hw₀ : IsMaxConsistent P w₀) (x y : ℕ) :
    canMk (s := .withEq) (w₀ := w₀) x = canMk y ↔ Formula.eqPred x y ∈ w₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ Quot.sound h⟩
  have heqRel := S.eqPred_equivalence hw₀
  let f : CanDomain .withEq w₀ → Prop :=
    Quot.lift (fun z ↦ Formula.eqPred x z ∈ w₀) fun a b hab ↦
      propext ⟨fun hxa ↦ heqRel.trans hxa hab, fun hxb ↦ heqRel.trans hxb (heqRel.symm hab)⟩
  exact Eq.mp (congrArg f heq) (heqRel.refl x)

/-- Admissibility condition for worlds of the canonical quasi-selection model relative to `w₀`. -/
structure IsGoodMCS {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (w₀ w : Set (Formula s)) : Prop where
  /-- `w` is maximally `P`-consistent. -/
  mcs : IsMaxConsistent P w
  /-- `w` satisfies the Henkin nested-$\forall$-witness property. -/
  witness : IsNestedAllWitnessed S.exForm w
  /-- Rigid equality preservation relative to `w₀` when `s = .withEq`. -/
  eqPreserve : ∀ (hs : s = .withEq) (x y : ℕ),
    (hs ▸ Formula.eqPred x y) ∈ w ↔ (hs ▸ Formula.eqPred x y) ∈ w₀
  /-- Existence-predicate preservation relative to `w₀` when `S.isLocConst`. -/
  exPreserve : S.isLocConst → ∀ x : ℕ, S.exForm x ∈ w ↔ S.exForm x ∈ w₀

/-- World subtype of the canonical quasi-selection model relative to `w₀`. -/
abbrev CanWorld {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    (w₀ : Set (Formula s)) : Type :=
  {w : Set (Formula s) // IsGoodMCS S w₀ w}

/-- The base MCS `w₀` is itself a `CanWorld`. -/
theorem CanSys.isGoodMCS_self {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀) : IsGoodMCS S w₀ w₀ :=
  ⟨hw₀, hwit₀, fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

private theorem CanSys.isGoodMCS_selected {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {w₀ : Set (Formula s)} (w : CanWorld S w₀) {θ : Formula s} (hpos : (.pos θ) ∈ w.val) :
    IsGoodMCS S w₀ {ξ | (.would θ ξ) ∈ w.val} := by
  have hbot : (.would θ .bot) ∉ w.val := by
    rw [Formula.pos_def] at hpos
    exact (w.property.mcs.not_mem_iff_neg_mem S.c2.toHSys _).mpr hpos
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro Γ hΓ hbad; apply hbot
    let H := S.c2.toHSys; let wm := w.property.mcs
    have hmap : Formula.conjList (Γ.map (Formula.would θ)) ∈ w.val := by
      rw [wm.conjList_mem_iff H]
      intro δ hδ; rcases List.mem_map.mp hδ with ⟨ξ, hξ, rfl⟩; exact hΓ ξ hξ
    exact wm.mp_mem H hmap (wm.mem_of_proves H (S.c2.cnec θ Γ .bot hbad))
  · intro ξ; let H := S.c2.toHSys
    exact (w.property.mcs.or_mem_iff H _ _).mp
      (w.property.mcs.mem_of_proves H (S.c2.c2 (.cem θ ξ)))
  · intro βs x ψ hnot
    have hnot' : Formula.nestedWould (θ :: βs) (.all x ψ) ∉ w.val := by
      simpa [Formula.nestedWould_cons] using hnot
    rcases w.property.witness (θ :: βs) x ψ hnot' with ⟨y, hy⟩
    exact ⟨y, by simpa [Formula.nestedWould_cons] using hy⟩
  · intro hs
    revert P S w₀ w θ hpos hbot
    cases hs
    intro P S w₀ w θ hpos hbot x y
    let H := S.c2.toHSys; let wm := w.property.mcs
    rw [← w.property.eqPreserve rfl x y]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · by_contra hnot
      have hneg := (wm.not_mem_iff_neg_mem H _).mp hnot
      have hnec := wm.mp_mem H hneg (wm.mem_of_proves H (S.necNeq rfl x y))
      have hwneg := wm.mp_mem H hnec (wm.mem_of_proves H
        (S.c2.c2 (C2Proves.mod (.neg (.eqPred x y)) θ)))
      have hand := (wm.and_mem_iff H _ _).mpr ⟨hmem, hwneg⟩
      exact hbot (wm.mp_mem H hand (wm.mem_of_proves H
        (S.c2.wouldMap2 θ (H.taut (.imp (.and .v0 (.neg .v0)) .bot) (.eqPred x y)))))
    · have hnec := wm.mp_mem H hmem (wm.mem_of_proves H (S.eqImpNec x y))
      exact wm.mp_mem H hnec (wm.mem_of_proves H (S.c2.c2 (C2Proves.mod (.eqPred x y) θ)))
  · intro hloc x
    let H := S.c2.toHSys; let wm := w.property.mcs
    rw [← w.property.exPreserve hloc x]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · by_contra hnot
      have hneg := (wm.not_mem_iff_neg_mem H _).mp hnot
      have hnec := wm.mp_mem H hneg (wm.mem_of_proves H (S.noninc hloc x))
      have hwneg := wm.mp_mem H hnec (wm.mem_of_proves H
        (S.c2.c2 (C2Proves.mod (.neg (S.exForm x)) θ)))
      have hand := (wm.and_mem_iff H _ _).mpr ⟨hmem, hwneg⟩
      exact hbot (wm.mp_mem H hand (wm.mem_of_proves H
        (S.c2.wouldMap2 θ (H.taut (.imp (.and .v0 (.neg .v0)) .bot) (S.exForm x)))))
    · have hnec := wm.mp_mem H hmem (wm.mem_of_proves H (S.nondec hloc x))
      exact wm.mp_mem H hnec (wm.mem_of_proves H (S.c2.c2 (C2Proves.mod (S.exForm x) θ)))

/-- Canonical quasi-selection model `CanSys.canonicalModel` relative to a base Henkin MCS `w₀`. -/
noncomputable abbrev CanSys.canonicalModel {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀) : QuasiSelectionModel.{0, 0} s where
  frame :=
    { World := CanWorld S w₀
      Domain := CanDomain s w₀
      nonempty_world := ⟨⟨w₀, S.isGoodMCS_self hw₀ hwit₀⟩⟩
      nonempty_domain := inferInstance
      rel w v := ∀ ξ, (.nec ξ) ∈ w.val → ξ ∈ v.val
      sel φ w g :=
        let θ := φ.subst (canRep ∘ g)
        {v | (.pos θ) ∈ w.val ∧ ∀ ξ, (.would θ ξ) ∈ w.val → ξ ∈ v.val}
      localDomain w := if S.isGlobConst then Set.univ else {a | S.exForm (canRep a) ∈ w.val}
      sel_subset_rel φ w g v hv ξ hnec := by
        have hw := w.property.mcs
        have hmod := hw.mp_mem S.c2.toHSys hnec
          (hw.mem_of_proves S.c2.toHSys (S.c2.c2 (C2Proves.mod ξ (φ.subst (canRep ∘ g)))))
        exact hv.2 ξ hmod }
  interp n i w := {t : Fin n → CanDomain s w₀ | Formula.pred n i (fun k ↦ canRep (t k)) ∈ w.val}

/-- `CanSys.canonicalModel` is globally constant whenever `S.isGlobConst = true`. -/
theorem CanSys.canonicalModel_isGloballyConstant {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀) (hgc : S.isGlobConst = true) :
    (S.canonicalModel hw₀ hwit₀).frame.IsGloballyConstant := by
  rw [QuasiSelectionFrame.isGloballyConstant_def]
  intro w; simp [hgc]

/-- `CanSys.canonicalModel` is locally constant whenever `S.isLocConst`. -/
theorem CanSys.canonicalModel_isLocallyConstant {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀) (hlc : S.isLocConst) :
    (S.canonicalModel hw₀ hwit₀).frame.IsLocallyConstant := by
  classical
  rw [QuasiSelectionFrame.isLocallyConstant_def]
  intro w v _
  dsimp [CanSys.canonicalModel]
  by_cases hgc : S.isGlobConst
  · simp [hgc]
  · simp only [hgc, Bool.false_eq_true, ↓reduceIte]
    ext a
    exact (w.property.exPreserve hlc (canRep a)).trans (v.property.exPreserve hlc (canRep a)).symm

private theorem CanSys.exForm_canRep_canMk_iff {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    {w : Set (Formula s)} (hw : IsGoodMCS S w₀ w) (y : ℕ) :
    S.exForm (canRep (canMk (s := s) (w₀ := w₀) y)) ∈ w ↔ S.exForm y ∈ w := by
  let H := S.c2.toHSys
  cases s with
  | base | withE => rfl
  | withEq =>
      let a := canRep (canMk (s := .withEq) (w₀ := w₀) y)
      have heq_w : Formula.eqPred a y ∈ w :=
        (hw.eqPreserve rfl _ y).mpr ((canMk_eq_iff S hw₀ _ y).mp (canMk_canRep _))
      have hupd := hw.mcs.mp_mem H heq_w
        (hw.mcs.mem_of_proves H (S.eqSubst_update id 0 a y (S.exForm 0)))
      have hae1 := hw.mcs.mem_of_proves H
        (S.alphaEquiv (S.exForm_subst_alphaEquiv (Function.update id 0 a) 0))
      have hae2 := hw.mcs.mem_of_proves H
        (S.alphaEquiv (S.exForm_subst_alphaEquiv (Function.update id 0 y) 0))
      exact ((hw.mcs.iff_mem_iff H _ _).mp hae1).symm.trans
        (((hw.mcs.iff_mem_iff H _ _).mp hupd).trans ((hw.mcs.iff_mem_iff H _ _).mp hae2))

private theorem CanSys.mem_localDomain_iff_exForm {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀)
    (w : (S.canonicalModel hw₀ hwit₀).frame.World) (y : ℕ) :
    canMk y ∈ (S.canonicalModel hw₀ hwit₀).frame.localDomain w ↔ S.exForm y ∈ w.val := by
  classical
  dsimp [CanSys.canonicalModel]
  by_cases hgc : S.isGlobConst
  · simp only [hgc, ↓reduceIte, Set.mem_univ, true_iff]
    rw [S.globConst_exForm hgc y]
    exact w.property.mcs.mem_of_proves S.c2.toHSys S.c2.toHSys.top
  · simp only [hgc, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    exact S.exForm_canRep_canMk_iff hw₀ w.property y

private theorem CanSys.subst_update_canMk_mem_iff {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    {w : Set (Formula s)} (hw : IsGoodMCS S w₀ w) (φ : Formula s)
    (g : VarAssignment (CanDomain s w₀)) (x y : ℕ) :
    φ.subst (canRep ∘ Function.update g x (canMk y)) ∈ w ↔
      φ.subst (Function.update (canRep ∘ g) x y) ∈ w := by
  let H := S.c2.toHSys
  cases s with
  | base | withE =>
      have hfun : canRep ∘ Function.update g x (canMk y) = Function.update (canRep ∘ g) x y := by
        funext u; by_cases hux : u = x <;> [subst hux; simp [hux]]
        simp; rfl
      rw [hfun]
  | withEq =>
      have hfun : canRep ∘ Function.update g x (canMk y) =
          Function.update (canRep ∘ g) x (canRep (canMk (s := .withEq) (w₀ := w₀) y)) := by
        funext u; by_cases hux : u = x <;> simp [hux]
      rw [hfun]
      have heq_w : Formula.eqPred (canRep (canMk (s := .withEq) (w₀ := w₀) y)) y ∈ w :=
        (hw.eqPreserve rfl _ y).mpr ((canMk_eq_iff S hw₀ _ y).mp (canMk_canRep _))
      have hupd := hw.mcs.mp_mem H heq_w
        (hw.mcs.mem_of_proves H (S.eqSubst_update (canRep ∘ g) x _ y φ))
      exact (hw.mcs.iff_mem_iff H _ _).mp hupd

/-- Truth Lemma for `CanSys.canonicalModel`: satisfaction equals membership of the
substituted formula `φ.subst (canRep ∘ g)` in `w.val`. -/
theorem CanSys.canonicalModel_truthLemma {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀)
    (φ : Formula s) (w : (S.canonicalModel hw₀ hwit₀).frame.World)
    (g : VarAssignment (S.canonicalModel hw₀ hwit₀).frame.Domain) :
    (S.canonicalModel hw₀ hwit₀).Satisfies w g φ ↔ φ.subst (canRep ∘ g) ∈ w.val := by
  classical
  let M := S.canonicalModel hw₀ hwit₀; let H := S.c2.toHSys
  induction φ generalizing w g with
  | pred n i xs => rw [QuasiSelectionModel.satisfies_pred, Formula.subst_pred]; rfl
  | extra a =>
      cases a with
      | exAtom x =>
          rw [QuasiSelectionModel.satisfies_extra_exAtom, Formula.subst_extra,
            ExtraAtom.subst_exAtom]
          rcases S.withE_exForm rfl x with ⟨hgc, _⟩
          dsimp [M, CanSys.canonicalModel]
          simp only [hgc, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
          rw [← Formula.exPred_def,
            (S.withE_exForm rfl (canRep (s := .withE) (w₀ := w₀) (g x))).2]
      | eqAtom x y =>
          rw [QuasiSelectionModel.satisfies_extra_eqAtom, Formula.subst_extra,
            ExtraAtom.subst_eqAtom, ← Formula.eqPred_def,
            ← canMk_canRep (s := .withEq) (w₀ := w₀) (g x),
            ← canMk_canRep (s := .withEq) (w₀ := w₀) (g y),
            canMk_eq_iff S hw₀, ← w.property.eqPreserve rfl]
          simp only [Function.comp_apply]
  | neg φ ih =>
      rw [QuasiSelectionModel.satisfies_neg, Formula.subst_neg,
        ← w.property.mcs.not_mem_iff_neg_mem H]
      exact not_congr (ih w g)
  | imp φ ψ ih₁ ih₂ =>
      rw [QuasiSelectionModel.satisfies_imp, Formula.subst_imp, w.property.mcs.imp_mem_iff H]
      exact imp_congr (ih₁ w g) (ih₂ w g)
  | would φ ψ _ ih₂ =>
      rw [QuasiSelectionModel.satisfies_would, Formula.subst_would]
      let θ := φ.subst (canRep ∘ g); let η := ψ.subst (canRep ∘ g)
      constructor
      · intro hsub; by_contra hnot
        by_cases hpos : (.pos θ) ∈ w.val
        · let v : M.frame.World := ⟨{ξ | (.would θ ξ) ∈ w.val}, S.isGoodMCS_selected w hpos⟩
          have hvsat := hsub (⟨hpos, fun _ h ↦ h⟩ : v ∈ M.frame.sel φ w g)
          rw [QuasiSelectionModel.mem_truthSet_iff] at hvsat
          exact hnot ((ih₂ v g).mp hvsat)
        · rw [Formula.pos_def] at hpos
          have hwbot : (.would θ .bot) ∈ w.val :=
            (w.property.mcs.2 (.would θ .bot)).resolve_right hpos
          exact hnot (w.property.mcs.mp_mem H hwbot (w.property.mcs.mem_of_proves H
            (S.c2.mono θ (H.taut (.imp .bot .v0) η))))
      · intro hwθ v hv
        rw [QuasiSelectionModel.mem_truthSet_iff]
        exact (ih₂ v g).mpr (hv.2 η hwθ)
  | all x φ ih =>
      rw [QuasiSelectionModel.satisfies_all, Formula.subst_all]
      set x' := Formula.freshBoundVar (canRep ∘ g) x φ
      let σ' := Function.update (canRep ∘ g) x x'
      constructor
      · intro hall; by_contra hnot
        have hnot' : Formula.nestedWould [] (.all x' (φ.subst σ')) ∉ w.val := by simpa using hnot
        rcases w.property.witness [] x' (φ.subst σ') hnot' with ⟨y, hy⟩
        rw [Formula.nestedWould_nil, w.property.mcs.imp_mem_iff H] at hy
        push Not at hy; rcases hy with ⟨hy_ex, hy_not⟩
        have hiff := w.property.mcs.mem_of_proves H
          (S.alphaEquiv (Formula.alphaEquiv_subst_substSingle φ (canRep ∘ g) x y))
        have hnot_upd : φ.subst (Function.update (canRep ∘ g) x y) ∉ w.val := fun hmem ↦
          hy_not ((w.property.mcs.iff_mem_iff H _ _).mp hiff |>.mpr hmem)
        have hsat := hall (canMk y) ((S.mem_localDomain_iff_exForm hw₀ hwit₀ w y).mpr hy_ex)
        exact hnot_upd ((S.subst_update_canMk_mem_iff hw₀ w.property φ g x y).mp
          ((ih w (Function.update g x (canMk y))).mp hsat))
      · intro hall a ha
        have hy_ex : S.exForm (canRep a) ∈ w.val := by
          dsimp [M, CanSys.canonicalModel] at ha
          by_cases hgc : S.isGlobConst
          · rw [S.globConst_exForm hgc]; exact w.property.mcs.mem_of_proves H H.top
          · simp only [hgc, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at ha; exact ha
        have helim := w.property.mcs.mem_of_proves H (S.allElim x' (canRep a) (φ.subst σ'))
        have hand := (w.property.mcs.and_mem_iff H _ _).mpr ⟨hall, hy_ex⟩
        have hsub := w.property.mcs.mp_mem H hand helim
        have hiff := w.property.mcs.mem_of_proves H
          (S.alphaEquiv (Formula.alphaEquiv_subst_substSingle φ (canRep ∘ g) x (canRep a)))
        have hmem := (w.property.mcs.iff_mem_iff H _ _).mp hiff |>.mp hsub
        have hfun : Function.update (canRep ∘ g) x (canRep a) =
            canRep ∘ Function.update g x a := by
          funext u; by_cases hux : u = x <;> simp [hux]
        rw [hfun] at hmem
        exact (ih w (Function.update g x a)).mpr hmem

/-- `CanSys.canonicalModel` satisfies all Stalnakerian quasi-selection conditions. -/
theorem CanSys.canonicalModel_isStalnakerian {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀)
    (hwit₀ : IsNestedAllWitnessed S.exForm w₀) :
    (S.canonicalModel hw₀ hwit₀).IsStalnakerian := by
  classical
  let M := S.canonicalModel hw₀ hwit₀; let H := S.c2.toHSys
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ w g v hv
    rw [QuasiSelectionModel.mem_truthSet_iff, S.canonicalModel_truthLemma hw₀ hwit₀]
    exact hv.2 _ (w.property.mcs.mem_of_proves H (S.c2.c2 (.idAx (φ.subst (canRep ∘ g)))))
  · intro φ w g hw
    rw [QuasiSelectionModel.mem_truthSet_iff, S.canonicalModel_truthLemma hw₀ hwit₀] at hw
    let θ := φ.subst (canRep ∘ g)
    refine ⟨?_, fun ξ hwξ ↦ ?_⟩
    · by_contra hnot; rw [Formula.pos_def] at hnot
      have hwbot := (w.property.mcs.2 (.would θ .bot)).resolve_right hnot
      have himp := w.property.mcs.mp_mem H hwbot
        (w.property.mcs.mem_of_proves H (S.c2.c2 (.cen θ .bot)))
      exact w.property.mcs.not_bot_mem H (w.property.mcs.mp_mem H hw himp)
    · exact w.property.mcs.mp_mem H hw (w.property.mcs.mp_mem H hwξ
        (w.property.mcs.mem_of_proves H (S.c2.c2 (.cen θ ξ))))
  · intro φ w g hempty; ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hrel
    rw [QuasiSelectionModel.mem_truthSet_iff, S.canonicalModel_truthLemma hw₀ hwit₀] at hx
    let θ := φ.subst (canRep ∘ g)
    have hnotpos : (.pos θ) ∉ w.val := fun hpos ↦ by
      have hv : (⟨{ξ | (.would θ ξ) ∈ w.val}, S.isGoodMCS_selected w hpos⟩ :
          M.frame.World) ∈ M.frame.sel φ w g := ⟨hpos, fun _ h ↦ h⟩
      rw [hempty] at hv; exact hv
    rw [Formula.pos_def] at hnotpos
    have hwbot := (w.property.mcs.2 (.would θ .bot)).resolve_right hnotpos
    have hiff := S.c2.iffWould (H.taut (.iff .v0 (.neg (.neg .v0))) θ) (H.iffRefl .bot)
    have hnec : (.nec (.neg θ)) ∈ w.val := by
      rw [Formula.nec_def]
      exact w.property.mcs.mp_mem H hwbot (w.property.mcs.mem_of_proves H (S.c2.iffMp1 hiff))
    exact (x.property.mcs.not_mem_iff_neg_mem H θ).mpr (hrel (.neg θ) hnec) hx
  · intro φ ψ w g h12 h21
    have hw12 : (.would (φ.subst (canRep ∘ g)) (ψ.subst (canRep ∘ g))) ∈ w.val := by
      rw [← Formula.subst_would, ← S.canonicalModel_truthLemma hw₀ hwit₀ (.would φ ψ) w g,
        QuasiSelectionModel.satisfies_would]; exact h12
    have hw21 : (.would (ψ.subst (canRep ∘ g)) (φ.subst (canRep ∘ g))) ∈ w.val := by
      rw [← Formula.subst_would, ← S.canonicalModel_truthLemma hw₀ hwit₀ (.would ψ φ) w g,
        QuasiSelectionModel.satisfies_would]; exact h21
    have hdir : ∀ (α β : Formula s), (.would α β) ∈ w.val → (.would β α) ∈ w.val →
        ∀ (v : M.frame.World), ((.pos α) ∈ w.val ∧ ∀ ξ, (.would α ξ) ∈ w.val → ξ ∈ v.val) →
        ((.pos β) ∈ w.val ∧ ∀ ξ, (.would β ξ) ∈ w.val → ξ ∈ v.val) := by
      intro α β hαβ hβα v ⟨hposα, hvα⟩
      have hsub : ∀ ξ, (.would β ξ) ∈ w.val → (.would α ξ) ∈ w.val := fun ξ hwβξ ↦ by
        have hand := (w.property.mcs.and_mem_iff H _ _).mpr ⟨hβα,
          (w.property.mcs.and_mem_iff H _ _).mpr ⟨hαβ, hwβξ⟩⟩
        exact w.property.mcs.mp_mem H hand (w.property.mcs.mem_of_proves H (S.c2.c2 (.cso β α ξ)))
      refine ⟨?_, fun ξ hwβξ ↦ hvα ξ (hsub ξ hwβξ)⟩
      by_contra hnot; rw [Formula.pos_def] at hnot hposα
      exact (w.property.mcs.not_mem_iff_neg_mem H _).mpr hposα
        (hsub .bot ((w.property.mcs.2 (.would β .bot)).resolve_right hnot))
    ext v; exact ⟨hdir _ _ hw12 hw21 v, hdir _ _ hw21 hw12 v⟩
  · intro φ w g v₁ hv₁ v₂ hv₂
    apply Subtype.ext
    refine v₁.property.mcs.subset_eq H v₂.property.mcs fun ξ hξ ↦ ?_
    have hcem := (w.property.mcs.or_mem_iff H _ _).mp
      (w.property.mcs.mem_of_proves H (S.c2.c2 (.cem (φ.subst (canRep ∘ g)) ξ)))
    rcases hcem with hwξ | hwneg
    · exact hv₂.2 ξ hwξ
    · exact absurd hξ ((v₁.property.mcs.not_mem_iff_neg_mem H ξ).mpr (hv₁.2 (.neg ξ) hwneg))
  · intro φ w g₁ g₂ hcongr
    dsimp [M, CanSys.canonicalModel]
    have hsub : φ.subst (canRep ∘ g₁) = φ.subst (canRep ∘ g₂) :=
      Formula.subst_congr fun u hu ↦ congrArg canRep (hcongr u hu)
    rw [hsub]

private theorem CanSys.subst_mem_iff_of_eqPred {P : Formula .withEq → Prop} (S : CanSys .withEq P)
    {w₀ : Set (Formula .withEq)} (hw₀ : IsMaxConsistent P w₀) (φ : Formula .withEq) :
    ∀ (A : Finset ℕ) (σ τ : ℕ → ℕ),
      (∀ x ∈ φ.freeVars, x ∉ A → σ x = τ x) →
      (∀ x ∈ A, Formula.eqPred (σ x) (τ x) ∈ w₀) →
      (φ.subst σ ∈ w₀ ↔ φ.subst τ ∈ w₀) := by
  let H := S.c2.toHSys; intro A
  induction A using Finset.induction_on with
  | empty =>
      intro σ τ hagree _
      rw [Formula.subst_congr fun x hx ↦ hagree x hx (Finset.notMem_empty x)]
  | @insert a A ha ih =>
      intro σ τ hagree heq
      let σ' := Function.update σ a (τ a)
      have hupd := hw₀.mp_mem H (heq a (Finset.mem_insert_self a A))
        (hw₀.mem_of_proves H (S.eqSubst_update σ a (σ a) (τ a) φ))
      have hupds : Function.update σ a (σ a) = σ := by
        funext u; by_cases hu : u = a <;> simp [hu]
      rw [hupds] at hupd
      have h1 := (hw₀.iff_mem_iff H _ _).mp hupd
      have h2 := ih σ' τ (fun x hx hxA ↦ by
        by_cases hxa : x = a
        · subst hxa; simp [σ']
        · simp only [σ', Function.update_of_ne hxa]
          exact hagree x hx fun hm ↦ (Finset.mem_insert.mp hm).elim hxa hxA)
        (fun x hxA ↦ by
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hxA)
          simp only [σ', Function.update_of_ne hxa]
          exact heq x (Finset.mem_insert_of_mem hxA))
      exact h1.trans h2

private theorem CanSys.subst_canRep_canMk_mem_iff {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {w₀ : Set (Formula s)} (hw₀ : IsMaxConsistent P w₀) (φ : Formula s) :
    φ.subst (canRep ∘ (canMk : ℕ → CanDomain s w₀)) ∈ w₀ ↔ φ ∈ w₀ := by
  cases s with
  | base | withE =>
      have hfun : canRep ∘ (canMk : ℕ → CanDomain _ w₀) = id := rfl
      rw [hfun, Formula.subst_id]
  | withEq =>
      have hiff := S.subst_mem_iff_of_eqPred hw₀ φ φ.freeVars (canRep ∘ canMk) id
        (fun _ _ h ↦ False.elim (h ‹_›))
        (fun x _ ↦ (canMk_eq_iff S hw₀ _ x).mp (canMk_canRep (canMk x)))
      rwa [Formula.subst_id] at hiff

/-- Completeness countermodel theorem for `CanSys`: if `¬ P φ`, then there is a Stalnakerian
quasi-selection model (globally/locally constant when `S` is) falsifying `φ`. -/
theorem CanSys.canonicalModel_completeness {s : LangSig} {P : Formula s → Prop} (S : CanSys s P)
    {φ : Formula s} (hφ : ¬ P φ) :
    ∃ (M : QuasiSelectionModel.{0, 0} s) (w : M.frame.World) (g : VarAssignment M.frame.Domain),
      M.IsStalnakerian ∧
        (S.isGlobConst = true → M.frame.IsGloballyConstant) ∧
        (S.isLocConst → M.frame.IsLocallyConstant) ∧
        ¬ M.Satisfies w g φ := by
  rcases S.henkinLindenbaum hφ with ⟨w₀, hneg, hw₀, hwit₀⟩
  let M := S.canonicalModel hw₀ hwit₀
  let w : M.frame.World := ⟨w₀, S.isGoodMCS_self hw₀ hwit₀⟩
  let g : VarAssignment M.frame.Domain := canMk
  refine ⟨M, w, g, S.canonicalModel_isStalnakerian hw₀ hwit₀,
    fun hgc ↦ S.canonicalModel_isGloballyConstant hw₀ hwit₀ hgc,
    fun hlc ↦ S.canonicalModel_isLocallyConstant hw₀ hwit₀ hlc, ?_⟩
  rw [S.canonicalModel_truthLemma hw₀ hwit₀ φ w g]
  have hnot : φ ∉ w₀ := (hw₀.not_mem_iff_neg_mem S.c2.toHSys φ).mpr hneg
  exact fun hmem ↦ hnot ((S.subst_canRep_canMk_mem_iff hw₀ φ).mp hmem)

end Papers.arxiv_2602_04073
