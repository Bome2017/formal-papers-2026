module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2603_04014.ExtSemantics

/-!
# Polyset Evaluation and Conversion Invariance for Extended $\lambda P2$

This module formalizes the semantic interpretation of extended $\lambda P2$ terms, kinds, and
constructors in polyset models `(LambdaId, P)`, together with renaming, well-sorted substitution,
and `ExtConv` invariance under standard Lean axioms, following Section 5
of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*
(`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.consVal`, `LambdaP2Ext.snocEnv`, `LambdaP2Ext.toExtTermExpr`,
  `LambdaP2Ext.evalExtTerm`, `LambdaP2Ext.evalExtKind`, `LambdaP2Ext.evalExtCtor`:
  semantic evaluation of terms, kinds, and constructors in `(LambdaId, P)`.
* `LambdaP2Ext.evalExtTerm_ren`, `LambdaP2Ext.evalExtKind_ren`, `LambdaP2Ext.evalExtCtor_ren`,
  `LambdaP2Ext.evalExtTerm_subst`, `LambdaP2Ext.evalExtKind_subst`,
  `LambdaP2Ext.evalExtCtor_subst`: renaming and substitution laws for polyset evaluation.
* `LambdaP2Ext.evalExtTerm_extConv`, `LambdaP2Ext.evalExtKind_extConv`,
  `LambdaP2Ext.evalExtCtor_extConv`: invariance of semantic evaluation under `ExtConv`.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 5 (`SBpaper.tex`, lines 1343–1445): `LambdaP2Ext.evalExtTerm`,
  `LambdaP2Ext.evalExtKind`, `LambdaP2Ext.evalExtCtor`, and conversion invariance.
-/

public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

open CombinatoryAlgebra
open Papers.arxiv_2603_04014.LambdaP2

section Interpretation

/-- Prepends a value `v` to a de Bruijn environment `env : ℕ → α`. -/
def consVal {α : Type*} (v : α) (env : ℕ → α) : ℕ → α
  | 0 => v
  | n + 1 => env n

theorem consVal_def {α : Type*} (v : α) (env : ℕ → α) (n : ℕ) :
    consVal v env n = match n with | 0 => v | k + 1 => env k := by cases n <;> rfl
@[simp, grind =] theorem consVal_zero {α : Type*} (v : α) (env : ℕ → α) :
    consVal v env 0 = v := by rfl
@[simp, grind =] theorem consVal_succ {α : Type*} (v : α) (env : ℕ → α) (n : ℕ) :
    consVal v env (n + 1) = env n := by rfl
@[simp, grind =] theorem consVal_comp_succ {α : Type*} (v : α) (env : ℕ → α) :
    consVal v env ∘ Nat.succ = env := funext fun _ ↦ rfl

/-- Prepends a `Fin d`-indexed prefix `v` (in snoc order, last = index 0) onto a free-variable
valuation `ρ : ℕ → LambdaId`. -/
def snocEnv {d : ℕ} (v : Fin d → LambdaId) (ρ : ℕ → LambdaId) (n : ℕ) : LambdaId :=
  if h : n < d then v ⟨d - 1 - n, by omega⟩ else ρ (n - d)

theorem snocEnv_def {d : ℕ} (v : Fin d → LambdaId) (ρ : ℕ → LambdaId) (n : ℕ) :
    snocEnv v ρ n = if h : n < d then v ⟨d - 1 - n, by omega⟩ else ρ (n - d) := by rfl
@[simp, grind =] theorem snocEnv_zero (ρ : ℕ → LambdaId) : snocEnv (d := 0) Fin.elim0 ρ = ρ := by
  funext n; simp [snocEnv_def]

theorem snocEnv_snoc {d : ℕ} (v : Fin d → LambdaId) (a : LambdaId) (ρ : ℕ → LambdaId) :
    snocEnv (Fin.snoc v a) ρ = consVal a (snocEnv v ρ) := by
  funext n; cases n with
  | zero =>
    simp only [snocEnv_def, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero, consVal_zero]
    exact Fin.snoc_last a v (α := fun _ ↦ LambdaId)
  | succ k =>
    simp only [snocEnv_def, consVal_succ]
    by_cases hk : k < d
    · have hk1 : k + 1 < d + 1 := by omega
      simp only [hk, hk1, ↓reduceDIte]
      have hidx : (⟨d + 1 - 1 - (k + 1), by omega⟩ : Fin (d + 1)) =
          (⟨d - 1 - k, by omega⟩ : Fin d).castSucc := by ext; simp; omega
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ LambdaId)]
    · have hk1 : ¬ (k + 1 < d + 1) := by omega
      simp only [hk, hk1, ↓reduceDIte]; congr 1; omega

/-- Translates an extended pseudo-term `t : ExtTerm` at binder depth `d` under free valuation `ρ`
into a `d`-variable combinatory polynomial `TermExpr LambdaId d`. -/
def toExtTermExpr (d : ℕ) (ρ : ℕ → LambdaId) : ExtTerm → TermExpr LambdaId d
  | .tvar n => if h : n < d then .bvar ⟨d - 1 - n, by omega⟩ else .const (ρ (n - d))
  | .app t q =>
      if headClass t = .term then
        if headClass q = .term then .app (toExtTermExpr d ρ t) (toExtTermExpr d ρ q)
        else toExtTermExpr d ρ t
      else .const iComb
  | .lam .term _ b =>
      if headClass b = .term then (toExtTermExpr (d + 1) ρ b).abstractLast else .const iComb
  | .lam .ctor _ b => if headClass b = .term then toExtTermExpr d ρ b else .const iComb
  | .refl => .const LambdaId.reflVal
  | .jElim c a b q =>
      .app (.app (.app (.app (.const LambdaId.jVal) (toExtTermExpr d ρ c))
        (toExtTermExpr d ρ a)) (toExtTermExpr d ρ b)) (toExtTermExpr d ρ q)
  | .uipAx => .const LambdaId.reflVal
  | .pair a b => .app (.app (.const LambdaId.pairVal) (toExtTermExpr d ρ a)) (toExtTermExpr d ρ b)
  | .fst p => .app (.const LambdaId.fstVal) (toExtTermExpr d ρ p)
  | .snd p => .app (.const LambdaId.sndVal) (toExtTermExpr d ρ p)
  | _ => .const iComb

/-- Term interpretation $\llbracket t \rrbracket_\rho \in \Lambda\mathsf{id}$ of an extended
pseudo-term. -/
def evalExtTerm (t : ExtTerm) (ρ : ℕ → LambdaId) : LambdaId :=
  (toExtTermExpr 0 ρ t).eval Fin.elim0

theorem evalExtTerm_def (t : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm t ρ = (toExtTermExpr 0 ρ t).eval Fin.elim0 := by rfl

/-- Evaluating `toExtTermExpr d ρ t` on `v : Fin d → LambdaId` agrees with `evalExtTerm t` under
the snoc-extended environment `snocEnv v ρ`. -/
theorem eval_toExtTermExpr (t : ExtTerm) :
    ∀ (d : ℕ) (v : Fin d → LambdaId) (ρ : ℕ → LambdaId),
      (toExtTermExpr d ρ t).eval v = evalExtTerm t (snocEnv v ρ) := by
  induction t with
  | tvar n => intro d v ρ; simp only [evalExtTerm_def, toExtTermExpr, snocEnv_def]
              by_cases h : n < d <;> simp [h]
  | app f a ihf iha =>
    intro d v ρ; rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
    by_cases hf : headClass f = .term
    · by_cases ha : headClass a = .term
      · simp only [hf, ha, ↓reduceIte, TermExpr.eval_app, ihf, iha, snocEnv_zero]
      · simp only [hf, ha, ↓reduceIte, ihf, snocEnv_zero]
    · simp only [hf, ↓reduceIte, TermExpr.eval_const]
  | lam s _ b _ ihb =>
    intro d v ρ; cases s with
    | term =>
      rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
      by_cases hb : headClass b = .term
      · simp only [hb, ↓reduceIte]
        rw [← TermExpr.bracketAbstract_toPolyExpr, ← TermExpr.bracketAbstract_toPolyExpr]
        apply IsWeaklyExtensional.ext_bracketAbstract; intro a
        rw [TermExpr.eval_toPolyExpr, TermExpr.eval_toPolyExpr, ihb (d + 1) (Fin.snoc v a) ρ,
          snocEnv_snoc, ihb 1 (Fin.snoc Fin.elim0 a) (snocEnv v ρ), snocEnv_snoc, snocEnv_zero]
      · simp only [hb, ↓reduceIte, TermExpr.eval_const]
    | ctor =>
      rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
      by_cases hb : headClass b = .term
      · simp only [hb, ↓reduceIte, ihb, snocEnv_zero]
      · simp only [hb, ↓reduceIte, TermExpr.eval_const]
  | jElim _ _ _ _ ihc iha ihb ihq =>
    intro d v ρ; rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
    simp only [TermExpr.eval_app, TermExpr.eval_const, ihc, iha, ihb, ihq, snocEnv_zero]
  | pair _ _ iha ihb =>
    intro d v ρ; rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
    simp only [TermExpr.eval_app, TermExpr.eval_const, iha, ihb, snocEnv_zero]
  | fst _ ihp | snd _ ihp =>
    intro d v ρ; rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
    simp only [TermExpr.eval_app, TermExpr.eval_const, ihp, snocEnv_zero]
  | star | box | cvar _ | pi _ _ _ | idTy _ _ _ | refl | uipAx | sigma _ _ => intro _ _ _; rfl

/-- Every non-term expression (`headClass M ≠ .term`) evaluates to `iComb` under `evalExtTerm`. -/
theorem evalExtTerm_of_nonTerm {M : ExtTerm} (hM : headClass M ≠ .term) (ρ : ℕ → LambdaId) :
    evalExtTerm M ρ = iComb := by
  cases M with
  | app f a => simp only [headClass_app] at hM; simp [evalExtTerm_def, toExtTermExpr, hM]
  | lam s _ b =>
    simp only [headClass_lam] at hM; cases s <;> simp [evalExtTerm_def, toExtTermExpr, hM]
  | pi s _ B => cases s <;> rfl
  | _ => simp_all [evalExtTerm_def, toExtTermExpr]

@[simp, grind =] theorem evalExtTerm_tvar (n : ℕ) (ρ : ℕ → LambdaId) :
    evalExtTerm (.tvar n) ρ = ρ n := by rfl
@[simp, grind =] theorem evalExtTerm_refl (ρ : ℕ → LambdaId) :
    evalExtTerm .refl ρ = LambdaId.reflVal := by rfl
@[simp, grind =] theorem evalExtTerm_uipAx (ρ : ℕ → LambdaId) :
    evalExtTerm .uipAx ρ = LambdaId.reflVal := by rfl
@[simp, grind =] theorem evalExtTerm_app_term {f a : ExtTerm} (hf : headClass f = .term)
    (ha : headClass a = .term) (ρ : ℕ → LambdaId) :
    evalExtTerm (.app f a) ρ = evalExtTerm f ρ * evalExtTerm a ρ := by
  simp [evalExtTerm_def, toExtTermExpr, hf, ha]
@[simp, grind =] theorem evalExtTerm_app_nonTerm {f a : ExtTerm} (ha : headClass a ≠ .term)
    (ρ : ℕ → LambdaId) : evalExtTerm (.app f a) ρ = evalExtTerm f ρ := by
  by_cases hf : headClass f = .term
  · simp [evalExtTerm_def, toExtTermExpr, hf, ha]
  · rw [evalExtTerm_of_nonTerm (by simpa using hf), evalExtTerm_of_nonTerm hf]
@[simp, grind =] theorem evalExtTerm_lam_ctor (K b : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.lam .ctor K b) ρ = evalExtTerm b ρ := by
  by_cases hb : headClass b = .term
  · simp [evalExtTerm_def, toExtTermExpr, hb]
  · rw [evalExtTerm_of_nonTerm (by simpa using hb), evalExtTerm_of_nonTerm hb]
@[simp, grind =] theorem evalExtTerm_lam_term_mul {U b : ExtTerm} (hb : headClass b = .term)
    (ρ : ℕ → LambdaId) (a : LambdaId) :
    evalExtTerm (.lam .term U b) ρ * a = evalExtTerm b (consVal a ρ) := by
  rw [evalExtTerm_def]; dsimp only [toExtTermExpr]
  simp only [hb, ↓reduceIte, TermExpr.eval_abstractLast_mul]
  rw [eval_toExtTermExpr, snocEnv_snoc, snocEnv_zero]
@[simp, grind =] theorem evalExtTerm_jElim (c a b q : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.jElim c a b q) ρ =
      LambdaId.jVal * evalExtTerm c ρ * evalExtTerm a ρ * evalExtTerm b ρ * evalExtTerm q ρ := by
  rfl
@[simp, grind =] theorem evalExtTerm_pair (a b : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.pair a b) ρ = LambdaId.pairVal * evalExtTerm a ρ * evalExtTerm b ρ := by rfl
@[simp, grind =] theorem evalExtTerm_fst (p : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.fst p) ρ = LambdaId.fstVal * evalExtTerm p ρ := by rfl
@[simp, grind =] theorem evalExtTerm_snd (p : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.snd p) ρ = LambdaId.sndVal * evalExtTerm p ρ := by rfl

/-- Evaluation of a two-argument term abstraction returning its first argument (`K`). -/
@[simp, grind =] theorem evalExtTerm_lam2_tvar1 (U V : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.lam .term U (.lam .term V (.tvar 1))) ρ =
      (sComb : LambdaId) * (kComb * kComb) * iComb := by rfl

/-- Evaluation of a two-argument term abstraction returning its second argument (`K*`). -/
@[simp, grind =] theorem evalExtTerm_lam2_tvar0 (U V : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (.lam .term U (.lam .term V (.tvar 0))) ρ = (kComb : LambdaId) * iComb := by rfl

/-- Weak extensionality for `evalExtTerm (.lam .term ...)` on term bodies. -/
theorem evalExtTerm_lam_term_ext {U₁ U₂ b₁ b₂ : ExtTerm} (hb₁ : headClass b₁ = .term)
    (hb₂ : headClass b₂ = .term) {ρ₁ ρ₂ : ℕ → LambdaId}
    (h : ∀ a : LambdaId, evalExtTerm b₁ (consVal a ρ₁) = evalExtTerm b₂ (consVal a ρ₂)) :
    evalExtTerm (.lam .term U₁ b₁) ρ₁ = evalExtTerm (.lam .term U₂ b₂) ρ₂ := by
  simp only [evalExtTerm_def, toExtTermExpr, hb₁, hb₂, ↓reduceIte]
  apply IsWeaklyExtensional.ext_abstractLast; intro a
  rw [eval_toExtTermExpr, eval_toExtTermExpr, snocEnv_snoc, snocEnv_snoc, snocEnv_zero,
    snocEnv_zero]
  exact h a

/-- Renaming invariance for `evalExtTerm`. -/
theorem evalExtTerm_ren (M : ExtTerm) (rt rc : ℕ → ℕ) (ρ : ℕ → LambdaId) :
    evalExtTerm (ren rt rc M) ρ = evalExtTerm M (ρ ∘ rt) := by
  induction M generalizing rt rc ρ with
  | tvar _ | star | box | cvar _ | idTy _ _ _ | refl | uipAx | sigma _ _ => rfl
  | pi s _ _ _ _ => cases s <;> rfl
  | app f a ihf iha =>
    by_cases hf : headClass f = .term
    · have hf' : headClass (ren rt rc f) = .term := by rw [headClass_ren]; exact hf
      by_cases ha : headClass a = .term
      · have ha' : headClass (ren rt rc a) = .term := by rw [headClass_ren]; exact ha
        rw [ren_app, evalExtTerm_app_term hf' ha', evalExtTerm_app_term hf ha, ihf, iha]
      · have ha' : headClass (ren rt rc a) ≠ .term := by rw [headClass_ren]; exact ha
        rw [ren_app, evalExtTerm_app_nonTerm ha', evalExtTerm_app_nonTerm ha, ihf]
    · rw [evalExtTerm_of_nonTerm (by simpa [headClass_ren] using hf),
        evalExtTerm_of_nonTerm (by simpa using hf)]
  | lam s _ b _ ihb =>
    cases s with
    | term =>
      by_cases hb : headClass b = .term
      · have hb' : headClass (ren (liftRen rt) rc b) = .term := by rw [headClass_ren]; exact hb
        rw [ren_lam_term]; apply evalExtTerm_lam_term_ext hb' hb; intro a
        rw [ihb (liftRen rt) rc (consVal a ρ)]
        have hcomp : consVal a ρ ∘ liftRen rt = consVal a (ρ ∘ rt) := by funext n; cases n <;> rfl
        rw [hcomp]
      · rw [evalExtTerm_of_nonTerm (by simpa [headClass_ren] using hb),
          evalExtTerm_of_nonTerm (by simpa using hb)]
    | ctor => rw [ren_lam_ctor, evalExtTerm_lam_ctor, evalExtTerm_lam_ctor]; exact ihb _ _ _
  | jElim _ _ _ _ ihc iha ihb ihq => simp [ihc, iha, ihb, ihq]
  | pair _ _ iha ihb => simp [iha, ihb]
  | fst _ ihp | snd _ ihp => simp [ihp]

@[simp, grind =] theorem evalExtTerm_shiftT1 (M : ExtTerm) (a : LambdaId) (ρ : ℕ → LambdaId) :
    evalExtTerm (shiftT1 M) (consVal a ρ) = evalExtTerm M ρ := by
  rw [shiftT1_def, evalExtTerm_ren]; rfl
@[simp, grind =] theorem evalExtTerm_shiftC1 (M : ExtTerm) (ρ : ℕ → LambdaId) :
    evalExtTerm (shiftC1 M) ρ = evalExtTerm M ρ := by
  rw [shiftC1_def, evalExtTerm_ren]; rfl

/-- Simultaneous well-sorted substitution lemma for `evalExtTerm`. -/
theorem evalExtTerm_subst (M : ExtTerm) {st sc : ℕ → ExtTerm}
    (ht : ∀ n, headClass (st n) = .term) (hc : ∀ n, headClass (sc n) = .ctor)
    (ρ : ℕ → LambdaId) :
    evalExtTerm (subst st sc M) ρ = evalExtTerm M (fun n ↦ evalExtTerm (st n) ρ) := by
  induction M generalizing st sc ρ with
  | tvar _ | star | box | idTy _ _ _ | refl | uipAx | sigma _ _ => rfl
  | cvar n => exact evalExtTerm_of_nonTerm (by rw [subst_cvar, hc n]; decide) ρ
  | pi s _ _ _ _ => cases s <;> rfl
  | app f a ihf iha =>
    by_cases hf : headClass f = .term
    · have hf' : headClass (subst st sc f) = .term := by rw [headClass_subst ht hc]; exact hf
      by_cases ha : headClass a = .term
      · have ha' : headClass (subst st sc a) = .term := by rw [headClass_subst ht hc]; exact ha
        rw [subst_app, evalExtTerm_app_term hf' ha', evalExtTerm_app_term hf ha,
          ihf ht hc, iha ht hc]
      · have ha' : headClass (subst st sc a) ≠ .term := by rw [headClass_subst ht hc]; exact ha
        rw [subst_app, evalExtTerm_app_nonTerm ha', evalExtTerm_app_nonTerm ha, ihf ht hc]
    · rw [evalExtTerm_of_nonTerm (by simpa [headClass_subst ht hc] using hf),
        evalExtTerm_of_nonTerm (by simpa using hf)]
  | lam s _ b _ ihb =>
    cases s with
    | term =>
      have ht' : ∀ n, headClass (liftSubstT st n) = .term := fun n ↦ by
        cases n with | zero => rfl | succ k => simp [ht k]
      have hc' : ∀ n, headClass ((shiftT1 ∘ sc) n) = .ctor := fun n ↦ by simp [hc n]
      by_cases hb : headClass b = .term
      · have hb' : headClass (subst (liftSubstT st) (shiftT1 ∘ sc) b) = .term := by
          rw [headClass_subst ht' hc']; exact hb
        rw [subst_lam_term]; apply evalExtTerm_lam_term_ext hb' hb; intro a
        rw [ihb ht' hc' (consVal a ρ)]
        have hfn : (fun n ↦ evalExtTerm (liftSubstT st n) (consVal a ρ)) =
            consVal a (fun n ↦ evalExtTerm (st n) ρ) := by
          funext n; cases n with | zero => rfl | succ _ => simp [liftSubstT_succ]
        rw [hfn]
      · rw [evalExtTerm_of_nonTerm (by simpa [subst_lam_term, headClass_subst ht' hc'] using hb),
          evalExtTerm_of_nonTerm (by simpa using hb)]
    | ctor =>
      rw [subst_lam_ctor, evalExtTerm_lam_ctor, evalExtTerm_lam_ctor]
      have ht' : ∀ n, headClass ((shiftC1 ∘ st) n) = .term := fun n ↦ by simp [ht n]
      have hc' : ∀ n, headClass (liftSubstC sc n) = .ctor := fun n ↦ by
        cases n with | zero => rfl | succ k => simp [hc k]
      rw [ihb ht' hc' ρ]; congr 1; funext n; simp
  | jElim _ _ _ _ ihc iha ihb ihq => simp [ihc ht hc, iha ht hc, ihb ht hc, ihq ht hc]
  | pair _ _ iha ihb => simp [iha ht hc, ihb ht hc]
  | fst _ ihp | snd _ ihp => simp [ihp ht hc]

theorem evalExtTerm_substT0 {a : ExtTerm} (ha : headClass a = .term) (M : ExtTerm)
    (ρ : ℕ → LambdaId) :
    evalExtTerm (substT0 a M) ρ = evalExtTerm M (consVal (evalExtTerm a ρ) ρ) := by
  rw [substT0_def, evalExtTerm_subst M (fun n ↦ by cases n <;> simp [ha]) (fun _ ↦ rfl) ρ]
  congr 1; funext n; cases n <;> rfl

theorem evalExtTerm_substC0 {C : ExtTerm} (hC : headClass C = .ctor) (M : ExtTerm)
    (ρ : ℕ → LambdaId) : evalExtTerm (substC0 C M) ρ = evalExtTerm M ρ := by
  rw [substC0_def]
  exact evalExtTerm_subst M (fun _ ↦ rfl) (fun n ↦ by cases n <;> simp [hC]) ρ

mutual
  /-- Kind interpretation $\mathcal{V}_{\xi,\rho}(A) \in \mathrm{KindVal}\,\Lambda\mathsf{id}$ in
  polyset structure `P`. -/
  def evalExtKind (P : PolysetStructure LambdaId) :
      ExtTerm → (ℕ → ConstructorVal LambdaId) → (ℕ → LambdaId) → KindVal LambdaId
    | .star, _, _ => .star
    | .pi .term σ B, ξ, ρ =>
        if headClass B = .kind then
          .pi (evalExtCtor P σ ξ ρ).toSet fun t ↦ evalExtKind P B ξ (consVal t ρ)
        else .star
    | _, _, _ => .star

  /-- Constructor/type interpretation $\llbracket C \rrbracket_{\xi,\rho} \in
  \mathrm{ConstructorVal}\,\Lambda\mathsf{id}$ in polyset structure `P`. -/
  def evalExtCtor (P : PolysetStructure LambdaId) :
      ExtTerm → (ℕ → ConstructorVal LambdaId) → (ℕ → LambdaId) → ConstructorVal LambdaId
    | .cvar n, ξ, _ => ξ n
    | .pi .term σ τ, ξ, ρ =>
        .polyset (depProd (evalExtCtor P σ ξ ρ).toSet
          fun t ↦ (evalExtCtor P τ ξ (consVal t ρ)).toSet)
    | .pi .ctor K τ, ξ, ρ =>
        .polyset (⋂ (c : ConstructorVal LambdaId) (_ : c.Mem P (evalExtKind P K ξ ρ)),
          (evalExtCtor P τ (consVal c ξ) ρ).toSet)
    | .app C t, ξ, ρ => (evalExtCtor P C ξ ρ).app (evalExtTerm t ρ)
    | .lam .term _ C, ξ, ρ =>
        if headClass C = .ctor then .lam fun t ↦ evalExtCtor P C ξ (consVal t ρ)
        else .polyset ∅
    | .idTy σ a b, ξ, ρ =>
        .polyset (semIdSet P (evalExtCtor P σ ξ ρ).toSet (evalExtTerm a ρ) (evalExtTerm b ρ))
    | .sigma σ τ, ξ, ρ =>
        .polyset (depSum (evalExtCtor P σ ξ ρ).toSet
          fun t ↦ (evalExtCtor P τ ξ (consVal t ρ)).toSet)
    | _, _, _ => .polyset ∅
end

@[simp, grind =] theorem evalExtKind_star (P : PolysetStructure LambdaId)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P .star ξ ρ = .star := by simp [evalExtKind]
@[simp, grind =] theorem evalExtKind_pi_term_kind (P : PolysetStructure LambdaId) {σ B : ExtTerm}
    (hB : headClass B = .kind) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (.pi .term σ B) ξ ρ =
      .pi (evalExtCtor P σ ξ ρ).toSet (fun t ↦ evalExtKind P B ξ (consVal t ρ)) := by
  simp [evalExtKind, hB]
@[simp, grind =] theorem evalExtCtor_cvar (P : PolysetStructure LambdaId) (n : ℕ)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.cvar n) ξ ρ = ξ n := by simp [evalExtCtor]
@[simp, grind =] theorem evalExtCtor_pi_term (P : PolysetStructure LambdaId) (σ τ : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.pi .term σ τ) ξ ρ =
      .polyset (depProd (evalExtCtor P σ ξ ρ).toSet
        fun t ↦ (evalExtCtor P τ ξ (consVal t ρ)).toSet) := by simp [evalExtCtor]
@[simp, grind =] theorem evalExtCtor_pi_ctor (P : PolysetStructure LambdaId) (K τ : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.pi .ctor K τ) ξ ρ =
      .polyset (⋂ (c : ConstructorVal LambdaId) (_ : c.Mem P (evalExtKind P K ξ ρ)),
        (evalExtCtor P τ (consVal c ξ) ρ).toSet) := by simp [evalExtCtor]
@[simp, grind =] theorem evalExtCtor_app (P : PolysetStructure LambdaId) (C t : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.app C t) ξ ρ = (evalExtCtor P C ξ ρ).app (evalExtTerm t ρ) := by
  simp [evalExtCtor]
@[simp, grind =] theorem evalExtCtor_lam_term_ctor (P : PolysetStructure LambdaId) {σ C : ExtTerm}
    (hC : headClass C = .ctor) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.lam .term σ C) ξ ρ = .lam fun t ↦ evalExtCtor P C ξ (consVal t ρ) := by
  simp [evalExtCtor, hC]
@[simp, grind =] theorem evalExtCtor_idTy (P : PolysetStructure LambdaId) (σ a b : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.idTy σ a b) ξ ρ =
      .polyset (semIdSet P (evalExtCtor P σ ξ ρ).toSet (evalExtTerm a ρ) (evalExtTerm b ρ)) := by
  simp [evalExtCtor]
@[simp, grind =] theorem evalExtCtor_sigma (P : PolysetStructure LambdaId) (σ τ : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (.sigma σ τ) ξ ρ =
      .polyset (depSum (evalExtCtor P σ ξ ρ).toSet
        fun t ↦ (evalExtCtor P τ ξ (consVal t ρ)).toSet) := by simp [evalExtCtor]

/-- Every non-kind expression (`headClass M ≠ .kind`) evaluates to `KindVal.star` under
`evalExtKind`. -/
@[simp, grind =] theorem evalExtKind_of_nonKind (P : PolysetStructure LambdaId) {M : ExtTerm}
    (hM : headClass M ≠ .kind) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P M ξ ρ = .star := by
  cases M with
  | pi s _ B =>
    cases s with
    | term =>
      have hB : headClass B ≠ .kind := fun h ↦ hM (by simp [headClass_pi, h])
      simp [evalExtKind, hB]
    | ctor => simp [evalExtKind]
  | _ => simp_all [evalExtKind]

private theorem evalExtCtor_of_term (P : PolysetStructure LambdaId) {M : ExtTerm}
    (hM : headClass M = .term) :
    ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
      evalExtCtor P M ξ ρ = .polyset ∅ := by
  induction M with
  | app f _ ihf _ =>
    simp only [headClass_app] at hM
    intro ξ ρ; rw [evalExtCtor_app, ihf hM, ConstructorVal.app_polyset]
  | lam s _ _ _ _ => simp only [headClass_lam] at hM; intro ξ ρ; cases s <;> simp [evalExtCtor, hM]
  | pi _ _ B _ _ =>
    exfalso; simp only [headClass_pi] at hM
    by_cases hB : headClass B = .kind <;> simp [hB] at hM
  | _ => simp_all [evalExtCtor]

private theorem evalExtKind_and_ctor_ren (P : PolysetStructure LambdaId) (M : ExtTerm) :
    ∀ (rt rc : ℕ → ℕ) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
      evalExtKind P (ren rt rc M) ξ ρ = evalExtKind P M (ξ ∘ rc) (ρ ∘ rt) ∧
      evalExtCtor P (ren rt rc M) ξ ρ = evalExtCtor P M (ξ ∘ rc) (ρ ∘ rt) := by
  induction M with
  | star | box | tvar _ | cvar _ | refl | uipAx | jElim _ _ _ _ | pair _ _ | fst _ | snd _ =>
    intro _ _ _ _; exact ⟨rfl, rfl⟩
  | pi s U B ihU ihB =>
    intro rt rc ξ ρ; cases s with
    | term =>
      have hcomp (t : LambdaId) : consVal t ρ ∘ liftRen rt = consVal t (ρ ∘ rt) := by
        funext n; cases n <;> rfl
      refine ⟨?_, ?_⟩
      · by_cases hB : headClass B = .kind
        · have hB' : headClass (ren (liftRen rt) rc B) = .kind := by rw [headClass_ren]; exact hB
          simp only [ren_pi_term, evalExtKind_pi_term_kind P hB', evalExtKind_pi_term_kind P hB,
            (ihU rt rc ξ ρ).2]
          congr 1; funext t; rw [(ihB (liftRen rt) rc ξ (consVal t ρ)).1, hcomp t]
        · simp [ren_pi_term, evalExtKind, hB]
      · simp only [ren_pi_term, evalExtCtor_pi_term, (ihU rt rc ξ ρ).2]
        congr 2; funext t; rw [(ihB (liftRen rt) rc ξ (consVal t ρ)).2, hcomp t]
    | ctor =>
      refine ⟨by simp [evalExtKind], ?_⟩
      simp only [ren_pi_ctor, evalExtCtor_pi_ctor, (ihU rt rc ξ ρ).1]
      congr 1; ext q; simp only [Set.mem_iInter]; refine forall₂_congr fun c _ ↦ ?_
      have hcomp : consVal c ξ ∘ liftRen rc = consVal c (ξ ∘ rc) := by funext n; cases n <;> rfl
      rw [(ihB rt (liftRen rc) (consVal c ξ) ρ).2, hcomp]
  | lam s _ b _ ihb =>
    intro rt rc ξ ρ; cases s with
    | term =>
      refine ⟨by simp [evalExtKind], ?_⟩
      by_cases hb : headClass b = .ctor
      · have hb' : headClass (ren (liftRen rt) rc b) = .ctor := by rw [headClass_ren]; exact hb
        simp only [ren_lam_term, evalExtCtor_lam_term_ctor P hb', evalExtCtor_lam_term_ctor P hb]
        congr 1; funext t
        have hcomp : consVal t ρ ∘ liftRen rt = consVal t (ρ ∘ rt) := by funext n; cases n <;> rfl
        rw [(ihb (liftRen rt) rc ξ (consVal t ρ)).2, hcomp]
      · simp [ren_lam_term, evalExtCtor, hb]
    | ctor => exact ⟨by simp [evalExtKind], by simp [evalExtCtor]⟩
  | app _ _ ihf _ =>
    intro rt rc ξ ρ
    exact ⟨by simp [evalExtKind], by simp [ren_app, (ihf rt rc ξ ρ).2, evalExtTerm_ren]⟩
  | idTy _ _ _ ihσ _ _ =>
    intro rt rc ξ ρ
    exact ⟨by simp [evalExtKind], by simp [ren_idTy, (ihσ rt rc ξ ρ).2, evalExtTerm_ren]⟩
  | sigma _ _ ihσ ihτ =>
    intro rt rc ξ ρ; refine ⟨by simp [evalExtKind], ?_⟩
    simp only [ren_sigma, evalExtCtor_sigma, (ihσ rt rc ξ ρ).2]
    congr 2; funext t
    have hcomp : consVal t ρ ∘ liftRen rt = consVal t (ρ ∘ rt) := by funext n; cases n <;> rfl
    rw [(ihτ (liftRen rt) rc ξ (consVal t ρ)).2, hcomp]

theorem evalExtKind_ren (P : PolysetStructure LambdaId) (M : ExtTerm) (rt rc : ℕ → ℕ)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (ren rt rc M) ξ ρ = evalExtKind P M (ξ ∘ rc) (ρ ∘ rt) :=
  (evalExtKind_and_ctor_ren P M rt rc ξ ρ).1
theorem evalExtCtor_ren (P : PolysetStructure LambdaId) (M : ExtTerm) (rt rc : ℕ → ℕ)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (ren rt rc M) ξ ρ = evalExtCtor P M (ξ ∘ rc) (ρ ∘ rt) :=
  (evalExtKind_and_ctor_ren P M rt rc ξ ρ).2

@[simp, grind =] theorem evalExtKind_shiftT1 (P : PolysetStructure LambdaId) (M : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (a : LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (shiftT1 M) ξ (consVal a ρ) = evalExtKind P M ξ ρ := by
  rw [shiftT1_def, evalExtKind_ren]; rfl
@[simp, grind =] theorem evalExtKind_shiftC1 (P : PolysetStructure LambdaId) (M : ExtTerm)
    (c : ConstructorVal LambdaId) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (shiftC1 M) (consVal c ξ) ρ = evalExtKind P M ξ ρ := by
  rw [shiftC1_def, evalExtKind_ren]; rfl
@[simp, grind =] theorem evalExtCtor_shiftT1 (P : PolysetStructure LambdaId) (M : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (a : LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (shiftT1 M) ξ (consVal a ρ) = evalExtCtor P M ξ ρ := by
  rw [shiftT1_def, evalExtCtor_ren]; rfl
@[simp, grind =] theorem evalExtCtor_shiftC1 (P : PolysetStructure LambdaId) (M : ExtTerm)
    (c : ConstructorVal LambdaId) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (shiftC1 M) (consVal c ξ) ρ = evalExtCtor P M ξ ρ := by
  rw [shiftC1_def, evalExtCtor_ren]; rfl

private theorem evalExtKind_and_ctor_subst (P : PolysetStructure LambdaId) (M : ExtTerm) :
    ∀ {st sc : ℕ → ExtTerm}, (∀ n, headClass (st n) = .term) →
      (∀ n, headClass (sc n) = .ctor) →
      ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
        evalExtKind P (subst st sc M) ξ ρ =
          evalExtKind P M (fun n ↦ evalExtCtor P (sc n) ξ ρ) (fun n ↦ evalExtTerm (st n) ρ) ∧
        evalExtCtor P (subst st sc M) ξ ρ =
          evalExtCtor P M (fun n ↦ evalExtCtor P (sc n) ξ ρ) (fun n ↦ evalExtTerm (st n) ρ) := by
  induction M with
  | star | box | refl | uipAx | jElim _ _ _ _ | pair _ _ | fst _ | snd _ =>
    intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | tvar n =>
    intro st _ ht _ ξ ρ
    exact ⟨evalExtKind_of_nonKind P (by rw [subst_tvar, ht n]; decide) ξ ρ,
      evalExtCtor_of_term P (ht n) ξ ρ⟩
  | cvar n =>
    intro _ sc _ hc ξ ρ
    exact ⟨evalExtKind_of_nonKind P (by rw [subst_cvar, hc n]; decide) ξ ρ, rfl⟩
  | pi s U B ihU ihB =>
    intro st sc ht hc ξ ρ; cases s with
    | term =>
      have ht' : ∀ n, headClass (liftSubstT st n) = .term := fun n ↦ by
        cases n with | zero => rfl | succ k => simp [ht k]
      have hc' : ∀ n, headClass ((shiftT1 ∘ sc) n) = .ctor := fun n ↦ by simp [hc n]
      have hfnC (t : LambdaId) :
          (fun n ↦ evalExtCtor P ((shiftT1 ∘ sc) n) ξ (consVal t ρ)) =
            fun n ↦ evalExtCtor P (sc n) ξ ρ := by funext n; simp
      have hfnT (t : LambdaId) :
          (fun n ↦ evalExtTerm (liftSubstT st n) (consVal t ρ)) =
            consVal t (fun n ↦ evalExtTerm (st n) ρ) := by
        funext n; cases n with | zero => rfl | succ _ => simp [liftSubstT_succ]
      refine ⟨?_, ?_⟩
      · by_cases hB : headClass B = .kind
        · have hB' : headClass (subst (liftSubstT st) (shiftT1 ∘ sc) B) = .kind := by
            rw [headClass_subst ht' hc']; exact hB
          simp only [subst_pi_term, evalExtKind_pi_term_kind P hB', evalExtKind_pi_term_kind P hB,
            (ihU ht hc ξ ρ).2]
          congr 1; funext t; rw [(ihB ht' hc' ξ (consVal t ρ)).1, hfnC t, hfnT t]
        · have hB' : headClass (subst (liftSubstT st) (shiftT1 ∘ sc) B) ≠ .kind := by
            rw [headClass_subst ht' hc']; exact hB
          simp [subst_pi_term, evalExtKind, hB, hB']
      · simp only [subst_pi_term, evalExtCtor_pi_term, (ihU ht hc ξ ρ).2]
        congr 2; funext t; rw [(ihB ht' hc' ξ (consVal t ρ)).2, hfnC t, hfnT t]
    | ctor =>
      have ht' : ∀ n, headClass ((shiftC1 ∘ st) n) = .term := fun n ↦ by simp [ht n]
      have hc' : ∀ n, headClass (liftSubstC sc n) = .ctor := fun n ↦ by
        cases n with | zero => rfl | succ k => simp [hc k]
      refine ⟨by simp [evalExtKind], ?_⟩
      simp only [subst_pi_ctor, evalExtCtor_pi_ctor, (ihU ht hc ξ ρ).1]
      congr 1; ext q; simp only [Set.mem_iInter]; refine forall₂_congr fun c _ ↦ ?_
      have hfnC : (fun n ↦ evalExtCtor P (liftSubstC sc n) (consVal c ξ) ρ) =
          consVal c (fun n ↦ evalExtCtor P (sc n) ξ ρ) := by
        funext n; cases n with | zero => rfl | succ _ => simp [liftSubstC_succ]
      have hfnT : (fun n ↦ evalExtTerm ((shiftC1 ∘ st) n) ρ) =
          fun n ↦ evalExtTerm (st n) ρ := by funext n; simp
      rw [(ihB ht' hc' (consVal c ξ) ρ).2, hfnC, hfnT]
  | lam s _ b _ ihb =>
    intro st sc ht hc ξ ρ; cases s with
    | term =>
      have ht' : ∀ n, headClass (liftSubstT st n) = .term := fun n ↦ by
        cases n with | zero => rfl | succ k => simp [ht k]
      have hc' : ∀ n, headClass ((shiftT1 ∘ sc) n) = .ctor := fun n ↦ by simp [hc n]
      refine ⟨by simp [evalExtKind], ?_⟩
      by_cases hb : headClass b = .ctor
      · have hb' : headClass (subst (liftSubstT st) (shiftT1 ∘ sc) b) = .ctor := by
          rw [headClass_subst ht' hc']; exact hb
        simp only [subst_lam_term, evalExtCtor_lam_term_ctor P hb', evalExtCtor_lam_term_ctor P hb]
        congr 1; funext t
        have hfnC : (fun n ↦ evalExtCtor P ((shiftT1 ∘ sc) n) ξ (consVal t ρ)) =
            fun n ↦ evalExtCtor P (sc n) ξ ρ := by funext n; simp
        have hfnT : (fun n ↦ evalExtTerm (liftSubstT st n) (consVal t ρ)) =
            consVal t (fun n ↦ evalExtTerm (st n) ρ) := by
          funext n; cases n with | zero => rfl | succ _ => simp [liftSubstT_succ]
        rw [(ihb ht' hc' ξ (consVal t ρ)).2, hfnC, hfnT]
      · have hb' : headClass (subst (liftSubstT st) (shiftT1 ∘ sc) b) ≠ .ctor := by
          rw [headClass_subst ht' hc']; exact hb
        simp [subst_lam_term, evalExtCtor, hb, hb']
    | ctor => exact ⟨by simp [evalExtKind], by simp [evalExtCtor]⟩
  | app _ a ihf _ =>
    intro st sc ht hc ξ ρ
    exact ⟨by simp [evalExtKind],
      by simp [subst_app, (ihf ht hc ξ ρ).2, evalExtTerm_subst a ht hc]⟩
  | idTy _ a b ihσ _ _ =>
    intro st sc ht hc ξ ρ
    exact ⟨by simp [evalExtKind],
      by simp [subst_idTy, (ihσ ht hc ξ ρ).2, evalExtTerm_subst a ht hc,
        evalExtTerm_subst b ht hc]⟩
  | sigma _ _ ihσ ihτ =>
    intro st sc ht hc ξ ρ
    have ht' : ∀ n, headClass (liftSubstT st n) = .term := fun n ↦ by
      cases n with | zero => rfl | succ k => simp [ht k]
    have hc' : ∀ n, headClass ((shiftT1 ∘ sc) n) = .ctor := fun n ↦ by simp [hc n]
    refine ⟨by simp [evalExtKind], ?_⟩
    simp only [subst_sigma, evalExtCtor_sigma, (ihσ ht hc ξ ρ).2]
    congr 2; funext t
    have hfnC : (fun n ↦ evalExtCtor P ((shiftT1 ∘ sc) n) ξ (consVal t ρ)) =
        fun n ↦ evalExtCtor P (sc n) ξ ρ := by funext n; simp
    have hfnT : (fun n ↦ evalExtTerm (liftSubstT st n) (consVal t ρ)) =
        consVal t (fun n ↦ evalExtTerm (st n) ρ) := by
      funext n; cases n with | zero => rfl | succ _ => simp [liftSubstT_succ]
    rw [(ihτ ht' hc' ξ (consVal t ρ)).2, hfnC, hfnT]

theorem evalExtKind_subst (P : PolysetStructure LambdaId) (M : ExtTerm) {st sc : ℕ → ExtTerm}
    (ht : ∀ n, headClass (st n) = .term) (hc : ∀ n, headClass (sc n) = .ctor)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (subst st sc M) ξ ρ =
      evalExtKind P M (fun n ↦ evalExtCtor P (sc n) ξ ρ) (fun n ↦ evalExtTerm (st n) ρ) :=
  (evalExtKind_and_ctor_subst P M ht hc ξ ρ).1
theorem evalExtCtor_subst (P : PolysetStructure LambdaId) (M : ExtTerm) {st sc : ℕ → ExtTerm}
    (ht : ∀ n, headClass (st n) = .term) (hc : ∀ n, headClass (sc n) = .ctor)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (subst st sc M) ξ ρ =
      evalExtCtor P M (fun n ↦ evalExtCtor P (sc n) ξ ρ) (fun n ↦ evalExtTerm (st n) ρ) :=
  (evalExtKind_and_ctor_subst P M ht hc ξ ρ).2

theorem evalExtKind_substT0 (P : PolysetStructure LambdaId) {a : ExtTerm} (ha : headClass a = .term)
    (M : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P (substT0 a M) ξ ρ = evalExtKind P M ξ (consVal (evalExtTerm a ρ) ρ) := by
  rw [substT0_def, evalExtKind_subst P M (fun n ↦ by cases n <;> simp [ha]) (fun _ ↦ rfl) ξ ρ]
  exact congrArg₂ (evalExtKind P M) rfl (by funext n; cases n <;> rfl)

theorem evalExtCtor_substT0 (P : PolysetStructure LambdaId) {a : ExtTerm} (ha : headClass a = .term)
    (M : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (substT0 a M) ξ ρ = evalExtCtor P M ξ (consVal (evalExtTerm a ρ) ρ) := by
  rw [substT0_def, evalExtCtor_subst P M (fun n ↦ by cases n <;> simp [ha]) (fun _ ↦ rfl) ξ ρ]
  exact congrArg₂ (evalExtCtor P M) rfl (by funext n; cases n <;> rfl)

theorem evalExtCtor_substC0 (P : PolysetStructure LambdaId) {C : ExtTerm} (hC : headClass C = .ctor)
    (M : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (substC0 C M) ξ ρ = evalExtCtor P M (consVal (evalExtCtor P C ξ ρ) ξ) ρ := by
  rw [substC0_def, evalExtCtor_subst P M (fun _ ↦ rfl) (fun n ↦ by cases n <;> simp [hC]) ξ ρ]
  exact congrArg₂ (evalExtCtor P M) (by funext n; cases n <;> simp) rfl

theorem evalExtCtor_substJ (P : PolysetStructure LambdaId) {a b q : ExtTerm}
    (ha : headClass a = .term) (hb : headClass b = .term) (hq : headClass q = .term)
    (τ : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (substJ a b q τ) ξ ρ =
      evalExtCtor P τ ξ
        (consVal (evalExtTerm q ρ) (consVal (evalExtTerm b ρ) (consVal (evalExtTerm a ρ) ρ))) := by
  rw [substJ_def, evalExtCtor_subst P τ
    (fun n ↦ by match n with | 0 => exact hq | 1 => exact hb | 2 => exact ha | _ + 3 => rfl)
    (fun _ ↦ rfl) ξ ρ]
  exact congrArg₂ (evalExtCtor P τ) rfl (by funext n; match n with | 0 | 1 | 2 | _ + 3 => rfl)

theorem evalExtCtor_substJRefl (P : PolysetStructure LambdaId) (τ : ExtTerm)
    (ξ : ℕ → ConstructorVal LambdaId) (z : LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P (substJRefl τ) ξ (consVal z ρ) =
      evalExtCtor P τ ξ (consVal LambdaId.reflVal (consVal z (consVal z ρ))) := by
  rw [substJRefl_def, evalExtCtor_subst P τ
    (fun n ↦ by match n with | 0 | 1 | 2 | _ + 3 => rfl) (fun _ ↦ rfl) ξ (consVal z ρ)]
  exact congrArg₂ (evalExtCtor P τ) rfl (by funext n; match n with | 0 | 1 | 2 | _ + 3 => rfl)

/-- Semantic evaluation of `extLeibnizEq σ t q` recovers `leibnizSet`. -/
@[simp, grind =] theorem evalExtCtor_extLeibnizEq_toSet (P : PolysetStructure LambdaId)
    (σ t q : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor P (extLeibnizEq σ t q) ξ ρ).toSet =
      leibnizSet P (evalExtCtor P σ ξ ρ).toSet (evalExtTerm t ρ) (evalExtTerm q ρ) := by
  rw [extLeibnizEq_def, evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset,
    evalExtKind_pi_term_kind P rfl, leibnizSet_eq_iInter_constructorVal]
  ext r; simp only [Set.mem_iInter, evalExtKind_star]
  refine forall₂_congr fun c _ ↦ ?_
  rw [extArr_def, evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff,
    mem_arrowSet_iff]
  refine forall_congr' fun u ↦ ?_
  simp only [evalExtCtor_app, evalExtCtor_cvar, consVal_zero, evalExtTerm_shiftC1,
    evalExtCtor_shiftT1]

private theorem headClass_of_pi_term {cfg : ExtConfig} {Γ : ExtCtx} {f U B : ExtTerm}
    (hf : HasType cfg false Γ f (.pi .term U B)) :
    (HasType cfg false Γ U .star) ∧
    (headClass f = .term → HasType cfg false Γ (.pi .term U B) .star) := by
  rcases hf.type_correct with hbox | ⟨_, hs, hPi⟩
  · cases hbox
  · refine ⟨(gen_pi_term hPi).1, fun hfT ↦ ?_⟩
    rcases hs with rfl | rfl <;> [exact hPi; (rw [headClass_ctor hf hPi] at hfT; cases hfT)]

private theorem headClass_of_pi_ctor {cfg : ExtConfig} {Γ : ExtCtx} {f K B : ExtTerm}
    (hf : HasType cfg false Γ f (.pi .ctor K B)) :
    HasType cfg false Γ K .box ∧ headClass f = .term := by
  rcases hf.type_correct with hbox | ⟨_, hs, hPi⟩
  · cases hbox
  · rcases hs with rfl | rfl
    · exact ⟨(gen_pi_ctor hPi).1, headClass_term hf hPi⟩
    · rcases hPi.kind_shape with h | ⟨_, _, heq, _, _⟩
      · cases h
      · injection heq with hs'; cases hs'

private theorem headClass_of_sigma {cfg : ExtConfig} {Γ : ExtCtx} {p σ τ : ExtTerm}
    (hp : HasType cfg false Γ p (.sigma σ τ)) : headClass p = .term := by
  rcases hp.type_correct with hbox | ⟨_, hs, hSig⟩
  · cases hbox
  · rcases hs with rfl | rfl
    · exact headClass_term hp hSig
    · rcases hSig.kind_shape with h | ⟨_, _, h, _, _⟩ <;> cases h

private theorem evalExt_step_all {cfg : ExtConfig} (P : PolysetStructure LambdaId)
    {M N : ExtTerm} (hs : ExtStep M N) :
    ∀ {Γ : ExtCtx} {T : ExtTerm}, HasType cfg false Γ M T →
      ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
        (headClass M = .term → evalExtTerm M ρ = evalExtTerm N ρ) ∧
        (headClass M = .kind → evalExtKind P M ξ ρ = evalExtKind P N ξ ρ) ∧
        (headClass M = .ctor → evalExtCtor P M ξ ρ = evalExtCtor P N ξ ρ) := by
  induction hs with
  | betaTerm U b a =>
    intro Γ T hM ξ ρ
    rcases gen_app hM with ⟨_, _, hf, ha, _⟩ | ⟨_, _, hf, _, _⟩
    · have haT := headClass_term ha (headClass_of_pi_term hf).1
      refine ⟨fun hM' ↦ ?_, fun hM' ↦ ?_, fun hM' ↦ ?_⟩
      · have hbT : headClass b = .term := by simpa [headClass_app, headClass_lam] using hM'
        rw [evalExtTerm_app_term (by simp [headClass_lam, hbT]) haT,
          evalExtTerm_lam_term_mul hbT, evalExtTerm_substT0 haT]
      · exfalso; simp only [headClass_app, headClass_lam] at hM'
        rcases gen_lam_term hf with ⟨_, _, _, hPi₁, hb, _⟩
        rcases (gen_pi_term hPi₁).2 with ⟨hB₁, _⟩ | ⟨hB₁, _⟩
        · rw [headClass_term hb hB₁] at hM'; cases hM'
        · rw [headClass_ctor hb hB₁] at hM'; cases hM'
      · have hbC : headClass b = .ctor := by simpa [headClass_app, headClass_lam] using hM'
        rw [evalExtCtor_app, evalExtCtor_lam_term_ctor P hbC, ConstructorVal.app_lam,
          evalExtCtor_substT0 P haT]
    · rcases gen_lam_term hf with ⟨_, _, _, _, _, hcPi⟩; cases (extConv_pi_inj hcPi).1
  | betaCtor K b C =>
    intro Γ T hM ξ ρ
    rcases gen_app hM with ⟨_, _, hf, _, _⟩ | ⟨_, _, hf, hC, _⟩
    · rcases gen_lam_ctor hf with ⟨_, _, _, hcPi⟩; cases (extConv_pi_inj hcPi).1
    · have hCC := headClass_ctor hC (headClass_of_pi_ctor hf).1
      have hCnT : headClass C ≠ .term := by rw [hCC]; decide
      have hfT := (headClass_of_pi_ctor hf).2
      exact ⟨fun _ ↦ by
        rw [evalExtTerm_app_nonTerm hCnT, evalExtTerm_lam_ctor, evalExtTerm_substC0 hCC],
        fun h ↦ by simp [headClass_app, hfT] at h, fun h ↦ by simp [headClass_app, hfT] at h⟩
  | jReflLin c a b =>
    intro Γ T hM ξ ρ
    rcases gen_jElim hM with ⟨σ, τ, _, hσ, ha, _, _, hτ, hc, _⟩
    have haT := headClass_term ha hσ; have hτC := headClass_ctor hτ (.ax hτ.wfCtx)
    have hcT : headClass c = .term := by
      rcases hc.type_correct with hbox | ⟨_, hs, hPi⟩
      · cases hbox
      · rcases hs with rfl | rfl
        · exact headClass_term hc hPi
        · exfalso; rcases hPi.kind_shape with h | ⟨_, _, heq, _, hBb⟩
          · cases h
          · injection heq with _ h1 h2; subst h1 h2
            have hk := headClass_kind hBb; rw [headClass_substJRefl] at hk; cases hk ▸ hτC
    exact ⟨fun _ ↦ by rw [evalExtTerm_jElim, evalExtTerm_refl, LambdaId.jVal_mul_refl,
      evalExtTerm_app_term hcT haT], nofun, nofun⟩
  | fstPair _ _ => intro _ _ _ _ _; exact ⟨fun _ ↦ by simp [LambdaId.fstVal_pairVal], nofun, nofun⟩
  | sndPair _ _ => intro _ _ _ _ _; exact ⟨fun _ ↦ by simp [LambdaId.sndVal_pairVal], nofun, nofun⟩
  | @piDom s U U' B _ ih =>
    intro Γ T hM ξ ρ; cases s with
    | term =>
      have hU := (gen_pi_term hM).1
      have eqU := (ih hU ξ ρ).2.2 (headClass_ctor hU (.ax hU.wfCtx))
      refine ⟨fun h ↦ ?_, fun hK ↦ ?_, fun _ ↦ by simp [evalExtCtor_pi_term, eqU]⟩
      · simp only [headClass_pi] at h; by_cases hB : headClass B = .kind <;> simp [hB] at h
      · have hB : headClass B = .kind := by
          simp only [headClass_pi] at hK
          by_cases hBk : headClass B = .kind <;> [exact hBk; simp [hBk] at hK]
        simp [evalExtKind_pi_term_kind P hB, eqU]
    | ctor =>
      have hK := (gen_pi_ctor hM).1
      exact ⟨fun _ ↦ rfl, fun _ ↦ by simp [evalExtKind],
        fun _ ↦ by simp [evalExtCtor_pi_ctor, (ih hK ξ ρ).2.1 (headClass_kind hK)]⟩
  | piBody s U hsB ih =>
    intro Γ T hM ξ ρ; cases s with
    | term =>
      rcases gen_pi_term hM with ⟨_, ⟨hB, _⟩ | ⟨hB, _⟩⟩
      · have hBC := headClass_ctor hB (.ax hB.wfCtx)
        refine ⟨fun h ↦ by simp [headClass_pi, hBC] at h,
          fun h ↦ by simp [headClass_pi, hBC] at h, fun _ ↦ ?_⟩
        simp only [evalExtCtor_pi_term]; congr 2; funext t; rw [(ih hB ξ (consVal t ρ)).2.2 hBC]
      · have hBK := headClass_kind hB; have hB'K := headClass_kind (hB.subject_reduction hsB)
        refine ⟨fun h ↦ by simp [headClass_pi, hBK] at h, fun _ ↦ ?_,
          fun h ↦ by simp [headClass_pi, hBK] at h⟩
        simp only [evalExtKind_pi_term_kind P hBK, evalExtKind_pi_term_kind P hB'K]
        congr 1; funext t; exact (ih hB ξ (consVal t ρ)).2.1 hBK
    | ctor =>
      have hB := (gen_pi_ctor hM).2.1; have hBC := headClass_ctor hB (.ax hB.wfCtx)
      refine ⟨fun _ ↦ rfl, fun _ ↦ by simp [evalExtKind], fun _ ↦ ?_⟩
      simp only [evalExtCtor_pi_ctor]; congr 1; ext q; simp only [Set.mem_iInter]
      exact forall₂_congr fun c _ ↦ by rw [(ih hB (consVal c ξ) ρ).2.2 hBC]
  | @lamDom s U U' b _ _ =>
    intro _ _ hM _ _; cases s with
    | term =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [headClass_lam] at h; simp [evalExtTerm_def, toExtTermExpr, h]
      · exfalso; simp only [headClass_lam] at h
        rcases gen_lam_term hM with ⟨_, _, _, hPi, hb, _⟩
        rcases (gen_pi_term hPi).2 with ⟨hB, _⟩ | ⟨hB, _⟩
        · rw [headClass_term hb hB] at h; cases h
        · rw [headClass_ctor hb hB] at h; cases h
      · simp only [headClass_lam] at h; simp [evalExtCtor_lam_term_ctor P h]
    | ctor =>
      rcases gen_lam_ctor hM with ⟨_, hPi, hb, _⟩
      have hbT := headClass_term hb (gen_pi_ctor hPi).2.1
      exact ⟨fun _ ↦ by simp [evalExtTerm_lam_ctor],
        fun h ↦ by simp [headClass_lam, hbT] at h, fun h ↦ by simp [headClass_lam, hbT] at h⟩
  | lamBody s U hsb ih =>
    intro Γ T hM ξ ρ; cases s with
    | term =>
      rcases gen_lam_term hM with ⟨B, _, _, hPi, hb, _⟩; have hb' := hb.subject_reduction hsb
      rcases (gen_pi_term hPi).2 with ⟨hB, _⟩ | ⟨hB, _⟩
      · have hbT := headClass_term hb hB; have hb'T := headClass_term hb' hB
        exact ⟨fun _ ↦ evalExtTerm_lam_term_ext hbT hb'T fun a ↦ (ih hb ξ (consVal a ρ)).1 hbT,
          fun h ↦ by simp [headClass_lam, hbT] at h, fun h ↦ by simp [headClass_lam, hbT] at h⟩
      · have hbC := headClass_ctor hb hB; have hb'C := headClass_ctor hb' hB
        refine ⟨fun h ↦ by simp [headClass_lam, hbC] at h,
          fun h ↦ by simp [headClass_lam, hbC] at h, fun _ ↦ ?_⟩
        rw [evalExtCtor_lam_term_ctor P hbC, evalExtCtor_lam_term_ctor P hb'C]
        congr 1; funext t; exact (ih hb ξ (consVal t ρ)).2.2 hbC
    | ctor =>
      rcases gen_lam_ctor hM with ⟨B, hPi, hb, _⟩
      have hbT := headClass_term hb (gen_pi_ctor hPi).2.1
      exact ⟨fun _ ↦ by rw [evalExtTerm_lam_ctor, evalExtTerm_lam_ctor]; exact (ih hb ξ ρ).1 hbT,
        fun h ↦ by simp [headClass_lam, hbT] at h, fun h ↦ by simp [headClass_lam, hbT] at h⟩
  | appLeft a hsf ih =>
    intro Γ T hM ξ ρ
    rcases gen_app hM with ⟨_, _, hf, ha, _⟩ | ⟨_, _, hf, hC, _⟩
    · have hf' := hf.subject_reduction hsf
      have haT := headClass_term ha (headClass_of_pi_term hf).1
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [headClass_app] at h
        have hf'T := headClass_term hf' ((headClass_of_pi_term hf).2 h)
        rw [evalExtTerm_app_term h haT, evalExtTerm_app_term hf'T haT, (ih hf ξ ρ).1 h]
      · exfalso; simp only [headClass_app] at h
        rcases hf.type_correct with hbox | ⟨_, hs, hPi⟩
        · cases hbox
        · rcases hs with rfl | rfl
          · rw [headClass_term hf hPi] at h; cases h
          · rw [headClass_ctor hf hPi] at h; cases h
      · simp only [headClass_app] at h; rw [evalExtCtor_app, evalExtCtor_app, (ih hf ξ ρ).2.2 h]
    · have hCnT : headClass a ≠ .term := by
        rw [headClass_ctor hC (headClass_of_pi_ctor hf).1]; decide
      have hfT := (headClass_of_pi_ctor hf).2
      exact ⟨fun _ ↦ by rw [evalExtTerm_app_nonTerm hCnT, evalExtTerm_app_nonTerm hCnT,
          (ih hf ξ ρ).1 hfT],
        fun h ↦ by simp [headClass_app, hfT] at h, fun h ↦ by simp [headClass_app, hfT] at h⟩
  | @appRight f C C' hsa ih =>
    intro Γ T hM ξ ρ
    rcases gen_app hM with ⟨_, _, hf, ha, _⟩ | ⟨_, _, hf, hC, _⟩
    · have hU₀ := (headClass_of_pi_term hf).1
      have haT := headClass_term ha hU₀; have ha'T := headClass_term (ha.subject_reduction hsa) hU₀
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ by
        rw [evalExtCtor_app, evalExtCtor_app, (ih ha ξ ρ).1 haT]⟩
      · simp only [headClass_app] at h
        rw [evalExtTerm_app_term h haT, evalExtTerm_app_term h ha'T, (ih ha ξ ρ).1 haT]
      · exfalso; simp only [headClass_app] at h
        rcases hf.type_correct with hbox | ⟨_, hs, hPi⟩
        · cases hbox
        · rcases hs with rfl | rfl
          · rw [headClass_term hf hPi] at h; cases h
          · rw [headClass_ctor hf hPi] at h; cases h
    · have hK₀ := (headClass_of_pi_ctor hf).1; have hfT := (headClass_of_pi_ctor hf).2
      have hCnT : headClass C ≠ .term := by rw [headClass_ctor hC hK₀]; decide
      have hC'nT : headClass C' ≠ .term := by
        rw [headClass_ctor (hC.subject_reduction hsa) hK₀]; decide
      exact ⟨fun _ ↦ by rw [evalExtTerm_app_nonTerm hCnT, evalExtTerm_app_nonTerm hC'nT],
        fun h ↦ by simp [headClass_app, hfT] at h, fun h ↦ by simp [headClass_app, hfT] at h⟩
  | idTyTy a b _ ih =>
    intro Γ T hM ξ ρ; have hσ := (gen_idTy hM).2.1
    exact ⟨nofun, nofun,
      fun _ ↦ by simp [evalExtCtor_idTy, (ih hσ ξ ρ).2.2 (headClass_ctor hσ (.ax hσ.wfCtx))]⟩
  | idTyLeft σ b _ ih =>
    intro Γ T hM ξ ρ; rcases gen_idTy hM with ⟨_, hσ, ha, _, _⟩
    exact ⟨nofun, nofun, fun _ ↦ by simp [evalExtCtor_idTy, (ih ha ξ ρ).1 (headClass_term ha hσ)]⟩
  | idTyRight σ a _ ih =>
    intro Γ T hM ξ ρ; rcases gen_idTy hM with ⟨_, hσ, _, hb, _⟩
    exact ⟨nofun, nofun, fun _ ↦ by simp [evalExtCtor_idTy, (ih hb ξ ρ).1 (headClass_term hb hσ)]⟩
  | @jElimC c _ a b q _ ih =>
    intro Γ T hM ξ ρ; rcases gen_jElim hM with ⟨σ, τ, _, hσ, _, _, _, hτ, hc, _⟩
    have hτC := headClass_ctor hτ (.ax hτ.wfCtx)
    have hcT : headClass c = .term := by
      rcases hc.type_correct with hbox | ⟨_, hs, hPi⟩
      · cases hbox
      · rcases hs with rfl | rfl
        · exact headClass_term hc hPi
        · exfalso; rcases hPi.kind_shape with h | ⟨_, _, heq, _, hB⟩
          · cases h
          · injection heq with _ h1 h2; subst h1 h2
            have hk := headClass_kind hB; rw [headClass_substJRefl] at hk; cases hk ▸ hτC
    exact ⟨fun _ ↦ by simp [evalExtTerm_jElim, (ih hc ξ ρ).1 hcT], nofun, nofun⟩
  | jElimA c b q _ ih =>
    intro Γ T hM ξ ρ; rcases gen_jElim hM with ⟨σ, _, _, hσ, ha, _, _, _, _, _⟩
    exact ⟨fun _ ↦ by simp [evalExtTerm_jElim, (ih ha ξ ρ).1 (headClass_term ha hσ)], nofun, nofun⟩
  | jElimB c a q _ ih =>
    intro Γ T hM ξ ρ; rcases gen_jElim hM with ⟨σ, _, _, hσ, _, hb, _, _, _, _⟩
    exact ⟨fun _ ↦ by simp [evalExtTerm_jElim, (ih hb ξ ρ).1 (headClass_term hb hσ)], nofun, nofun⟩
  | jElimQ c a b _ ih =>
    intro Γ T hM ξ ρ; rcases gen_jElim hM with ⟨σ, _, hid, hσ, ha, hb, hq, _, _, _⟩
    exact ⟨fun _ ↦ by
      simp [evalExtTerm_jElim, (ih hq ξ ρ).1 (headClass_term hq (.idForm hid hσ ha hb))],
      nofun, nofun⟩
  | sigmaDom τ _ ih =>
    intro Γ T hM ξ ρ; have hσ := (gen_sigma hM).2.1
    exact ⟨nofun, nofun,
      fun _ ↦ by simp [evalExtCtor_sigma, (ih hσ ξ ρ).2.2 (headClass_ctor hσ (.ax hσ.wfCtx))]⟩
  | sigmaBody σ _ ih =>
    intro Γ T hM ξ ρ; have hτ := (gen_sigma hM).2.2.1; have hτC := headClass_ctor hτ (.ax hτ.wfCtx)
    refine ⟨nofun, nofun, fun _ ↦ ?_⟩
    simp only [evalExtCtor_sigma]; congr 2; funext t; rw [(ih hτ ξ (consVal t ρ)).2.2 hτC]
  | pairFst b _ ih =>
    intro Γ T hM ξ ρ; rcases gen_pair hM with ⟨_, _, _, hST, ha, _, _⟩
    exact ⟨fun _ ↦ by
      simp [evalExtTerm_pair, (ih ha ξ ρ).1 (headClass_term ha (gen_sigma hST).2.1)], nofun, nofun⟩
  | pairSnd a _ ih =>
    intro Γ T hM ξ ρ; rcases gen_pair hM with ⟨_, _, _, hST, ha, hb, _⟩
    have hτa := (gen_sigma hST).2.2.1.substT0 ha
    exact ⟨fun _ ↦ by simp [evalExtTerm_pair, (ih hb ξ ρ).1 (headClass_term hb hτa)], nofun, nofun⟩
  | fstArg _ ih =>
    intro Γ T hM ξ ρ; rcases gen_fst hM with ⟨_, _, _, hp, _⟩
    exact ⟨fun _ ↦ by simp [evalExtTerm_fst, (ih hp ξ ρ).1 (headClass_of_sigma hp)], nofun, nofun⟩
  | sndArg _ ih =>
    intro Γ T hM ξ ρ; rcases gen_snd hM with ⟨_, _, _, hp, _⟩
    exact ⟨fun _ ↦ by simp [evalExtTerm_snd, (ih hp ξ ρ).1 (headClass_of_sigma hp)], nofun, nofun⟩

private theorem evalExt_red_all {cfg : ExtConfig} (P : PolysetStructure LambdaId)
    {M N : ExtTerm} (hred : ExtRed M N) :
    ∀ {Γ : ExtCtx} {T : ExtTerm}, HasType cfg false Γ M T →
      ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
        (HasType cfg false Γ T .star → evalExtTerm M ρ = evalExtTerm N ρ) ∧
        (T = .box → evalExtKind P M ξ ρ = evalExtKind P N ξ ρ) ∧
        (HasType cfg false Γ T .box → evalExtCtor P M ξ ρ = evalExtCtor P N ξ ρ) := by
  induction hred with
  | refl => intro _ _ _ _ _; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | @tail B C hMB hs ih =>
    intro Γ T hM ξ ρ
    have hB := hM.subject_reduction_rtc hMB; have ih1 := ih hM ξ ρ
    have hsBC := evalExt_step_all P hs hB ξ ρ
    exact ⟨fun hTs ↦ (ih1.1 hTs).trans (hsBC.1 (headClass_term hB hTs)),
      fun hTb ↦ (ih1.2.1 hTb).trans (hsBC.2.1 (headClass_kind (hTb ▸ hB))),
      fun hTb ↦ (ih1.2.2 hTb).trans (hsBC.2.2 (headClass_ctor hB hTb))⟩

/-- `ExtConv` invariance of `evalExtTerm` on well-typed terms. -/
theorem evalExtTerm_extConv {cfg : ExtConfig} {Γ : ExtCtx} {M N σ₁ σ₂ : ExtTerm}
    (hM : HasType cfg false Γ M σ₁) (hσ₁ : HasType cfg false Γ σ₁ .star)
    (hN : HasType cfg false Γ N σ₂) (hσ₂ : HasType cfg false Γ σ₂ .star)
    (hconv : ExtConv M N) (ρ : ℕ → LambdaId) :
    evalExtTerm M ρ = evalExtTerm N ρ := by
  rcases isChurchRosser_extStep _ _ hconv with ⟨D, hMD, hND⟩
  exact ((evalExt_red_all (PolysetStructure.full LambdaId) hMD hM default ρ).1 hσ₁).trans
    ((evalExt_red_all (PolysetStructure.full LambdaId) hND hN default ρ).1 hσ₂).symm

/-- `ExtConv` invariance of `evalExtKind` on well-typed kinds. -/
theorem evalExtKind_extConv {cfg : ExtConfig} (P : PolysetStructure LambdaId)
    {Γ : ExtCtx} {A B : ExtTerm} (hA : HasType cfg false Γ A .box)
    (hB : HasType cfg false Γ B .box) (hconv : ExtConv A B)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtKind P A ξ ρ = evalExtKind P B ξ ρ := by
  rcases isChurchRosser_extStep _ _ hconv with ⟨D, hAD, hBD⟩
  exact ((evalExt_red_all P hAD hA ξ ρ).2.1 rfl).trans
    ((evalExt_red_all P hBD hB ξ ρ).2.1 rfl).symm

/-- `ExtConv` invariance of `evalExtCtor` on well-typed constructors. -/
theorem evalExtCtor_extConv {cfg : ExtConfig} (P : PolysetStructure LambdaId)
    {Γ : ExtCtx} {C₁ C₂ K₁ K₂ : ExtTerm}
    (hC₁ : HasType cfg false Γ C₁ K₁) (hK₁ : HasType cfg false Γ K₁ .box)
    (hC₂ : HasType cfg false Γ C₂ K₂) (hK₂ : HasType cfg false Γ K₂ .box)
    (hconv : ExtConv C₁ C₂) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    evalExtCtor P C₁ ξ ρ = evalExtCtor P C₂ ξ ρ := by
  rcases isChurchRosser_extStep _ _ hconv with ⟨D, h1, h2⟩
  exact ((evalExt_red_all P h1 hC₁ ξ ρ).2.2 hK₁).trans
    ((evalExt_red_all P h2 hC₂ ξ ρ).2.2 hK₂).symm

end Interpretation

end LambdaP2Ext

end Papers.arxiv_2603_04014
