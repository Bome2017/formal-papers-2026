module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04014.Typing
public import PaperLib.Computability.TypeTheory.WeaklyExtensionalCA
public import PaperLib.Computability.TypeTheory.PolysetModel

/-!
# Polyset Models, Interpretation, and Soundness for $\lambda P2$

Formalizes Section 3 of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type
Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165): `PolysetModel`, canonical models,
`evalTerm`, `evalKind`, `evalCtor`, `evalType`, invariance, `ModelsCtx`, `ModelsIn`, `Models`, and
Theorem 3.8 (`HasType.soundness`).

## Source correspondence
- `arXiv:2603.04014` (v1), Section 3 (`SBpaper.tex`, 905–1199): `PolysetModel`, `evalTerm`,
  `evalKind`, `evalCtor`, `evalType`, `ModelsCtx`, `ModelsIn`, `Models`, `HasType.soundness`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2603_04014
namespace LambdaP2
open CombinatoryAlgebra (PolysetStructure IsWeaklyExtensional KindVal ConstructorVal TermExpr
  LambdaQuot LambdaBeta depProd arrowSet iComb kComb sComb)
open PTerm
universe u

/-- A polyset model $\mathcal{S} = \langle \mathcal{A}, \mathcal{P} \rangle$ for $\lambda P2$. -/
structure PolysetModel : Type (u + 1) where
  /-- Underlying carrier $\mathbb{A}$ of the combinatory algebra. -/
  Carrier : Type u
  /-- Combinatory algebra structure on `Carrier`. -/
  [instCA : CombinatoryAlgebra Carrier]
  /-- Weak extensionality ($\xi$-rule for bracket abstraction) on `Carrier`. -/
  [instWECA : IsWeaklyExtensional Carrier]
  /-- Collection $\mathcal{P} \subseteq \wp(\mathbb{A})$ of polysets over `Carrier`. -/
  polysets : PolysetStructure Carrier
attribute [scoped instance] PolysetModel.instCA PolysetModel.instWECA
open scoped LambdaP2

namespace PolysetModel
section CarrierModels
variable (A : Type u) [CombinatoryAlgebra A] [IsWeaklyExtensional A]
/-- Full polyset model $\langle \mathcal{A}, \wp(\mathbb{A}) \rangle$ (Example 3.9(1)). -/
@[expose] def fullModel : PolysetModel.{u} := ⟨A, PolysetStructure.full A⟩
@[simp] theorem fullModel_polysets : (fullModel A).polysets = PolysetStructure.full A := rfl
/-- Simple polyset model $\langle \mathcal{A}, \{\emptyset, \mathbb{A}\} \rangle$ (Ex. 3.9(2)). -/
@[expose] def simpleModel : PolysetModel.{u} := ⟨A, PolysetStructure.simple A⟩
@[simp] theorem simpleModel_polysets : (simpleModel A).polysets = PolysetStructure.simple A := rfl
/-- Power polyset model over `A` associated to `C ⊆ A` (Example 3.3(4)). -/
@[expose] def powerModel (C : Set A) (hC : ∀ a b : A, a * b ∈ C → a ∈ C) : PolysetModel.{u} :=
  ⟨A, PolysetStructure.power C hC⟩
end CarrierModels
@[simp] theorem mem_powerModel_polysets_iff {A : Type u} [CombinatoryAlgebra A]
    [IsWeaklyExtensional A] {C : Set A} {hC : ∀ a b : A, a * b ∈ C → a ∈ C} {X : Set A} :
    X ∈ (powerModel A C hC).polysets ↔ X ⊆ C ∨ X = Set.univ := Iff.rfl
/-- Proof-irrelevance (PI) polyset model over `PUnit` (Examples 3.1(3) and 3.9(3)). -/
@[expose] def piModel : PolysetModel.{0} := ⟨PUnit, PolysetStructure.proofIrrelevance⟩
@[simp] theorem piModel_polysets : piModel.polysets = PolysetStructure.proofIrrelevance := rfl
theorem piModel_kComb_eq_sComb : (kComb : piModel.Carrier) = sComb := rfl
/-- Full polyset model over `LambdaBeta` (Examples 3.1(1) and 3.9(1)). -/
@[expose] def lambdaBetaFullModel : PolysetModel.{0} := fullModel LambdaBeta
/-- Simple polyset model over `LambdaBeta` (Examples 3.1(1) and 3.9(2)). -/
@[expose] def lambdaBetaSimpleModel : PolysetModel.{0} := simpleModel LambdaBeta
/-- Polyset model $\langle \Lambda(C), \mathrm{Gen}(C) \rangle$ over `LambdaQuot C` (Ex. 3.9(4)). -/
@[expose] def generatedModel (C : Type u) : PolysetModel.{u} :=
  ⟨LambdaQuot C, PolysetStructure.generated (Set.range (@LambdaQuot.constVal C))
    (by rintro _ ⟨x, rfl⟩ t; rw [LambdaQuot.constVal_mul]; exact ⟨x, rfl⟩)⟩
@[simp] theorem mem_generatedModel_polysets_iff {C : Type u} {X : Set (LambdaQuot C)} :
    X ∈ (generatedModel C).polysets ↔ X = ∅ ∨ Set.range (@LambdaQuot.constVal C) ⊆ X := Iff.rfl
/-- Universe-polymorphic `Inhabited` instance for `PolysetModel.{u}` via `generatedModel PEmpty`. -/
instance instInhabited : Inhabited PolysetModel.{u} := ⟨generatedModel PEmpty.{u + 1}⟩
end PolysetModel

/-- Prepends `x` at de Bruijn index `0` of a valuation `ρ : ℕ → X`. -/
def consVal {X : Type*} (x : X) (ρ : ℕ → X) : ℕ → X | 0 => x | n + 1 => ρ n
@[simp] theorem consVal_zero {X : Type*} (x : X) (ρ : ℕ → X) : consVal x ρ 0 = x := by rfl
@[simp] theorem consVal_succ {X : Type*} (x : X) (ρ : ℕ → X) (n : ℕ) :
    consVal x ρ (n + 1) = ρ n := by rfl
@[simp] theorem consVal_comp_succ {X : Type*} (x : X) (ρ : ℕ → X) :
    consVal x ρ ∘ Nat.succ = ρ := funext fun _ ↦ rfl
theorem consVal_head_tail {X : Type*} (ρ : ℕ → X) :
    consVal (ρ 0) (fun n ↦ ρ (n + 1)) = ρ := funext fun | 0 => rfl | _ + 1 => rfl
theorem consVal_comp_liftRen {X : Type*} (x : X) (ρ : ℕ → X) (f : ℕ → ℕ) :
    consVal x ρ ∘ liftRen f = consVal x (ρ ∘ f) := funext fun | 0 => rfl | _ + 1 => rfl
/-- Pushes a finite bound-variable tuple `v : Fin d → X` in front of `ρ : ℕ → X`. -/
def snocEnv {X : Type*} {d : ℕ} (v : Fin d → X) (ρ : ℕ → X) (k : ℕ) : X :=
  if h : k < d then v ⟨d - 1 - k, by omega⟩ else ρ (k - d)
theorem snocEnv_def {X : Type*} {d : ℕ} (v : Fin d → X) (ρ : ℕ → X) (k : ℕ) :
    snocEnv v ρ k = if h : k < d then v ⟨d - 1 - k, by omega⟩ else ρ (k - d) := by rfl
@[simp] theorem snocEnv_zero {X : Type*} (v : Fin 0 → X) (ρ : ℕ → X) : snocEnv v ρ = ρ := by
  funext k; simp only [snocEnv_def, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
@[simp] theorem snocEnv_snoc {X : Type*} {d : ℕ} (v : Fin d → X) (a : X) (ρ : ℕ → X) :
    snocEnv (Fin.snoc v a) ρ = consVal a (snocEnv v ρ) := by
  funext k; cases k with
  | zero =>
    simp only [snocEnv_def, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero,
      consVal_zero]; exact @Fin.snoc_last d (fun _ ↦ X) a v
  | succ n =>
    simp only [consVal_succ, snocEnv_def, Nat.add_lt_add_iff_right, Nat.reduceSubDiff]
    split_ifs with hn
    · have hEq : (⟨d - (n + 1), by omega⟩ : Fin (d + 1)) =
          (⟨d - 1 - n, by omega⟩ : Fin d).castSucc := by ext; simp only [Fin.val_castSucc]; omega
      rw [hEq, Fin.snoc_castSucc]
    · rfl

/-- Translates a $\lambda P2$ pseudo-term under `d` term $\lambda$-binders into `TermExpr A d`. -/
@[expose] def toTermExpr {A : Type u} [CombinatoryAlgebra A] (d : ℕ) (ρ : ℕ → A) :
    PTerm → TermExpr A d
  | .tvar n => if h : n < d then .bvar ⟨d - 1 - n, by omega⟩ else .const (ρ (n - d))
  | .app t q =>
    if q.headClass = .term then .app (toTermExpr d ρ t) (toTermExpr d ρ q) else toTermExpr d ρ t
  | .lam .term _ b => (toTermExpr (d + 1) ρ b).abstractLast
  | .lam .ctor _ b => toTermExpr d ρ b
  | _ => .const iComb

section Interpretations
variable (M : PolysetModel.{u})
/-- Term interpretation $\llparenthesis t \rrparenthesis_\rho^{\mathcal{M}} \in \mathbb{A}$. -/
def evalTerm (t : PTerm) (ρ : ℕ → M.Carrier) : M.Carrier := (toTermExpr 0 ρ t).eval Fin.elim0
theorem evalTerm_def (t : PTerm) (ρ : ℕ → M.Carrier) :
    evalTerm M t ρ = (toTermExpr 0 ρ t).eval Fin.elim0 := by rfl
theorem eval_toTermExpr (d : ℕ) (ρ : ℕ → M.Carrier) (t : PTerm) (v : Fin d → M.Carrier) :
    (toTermExpr d ρ t).eval v = evalTerm M t (snocEnv v ρ) := by
  induction t generalizing d ρ with
  | star | box | cvar _ | pi _ _ _ => rfl
  | tvar _ =>
    simp only [toTermExpr, evalTerm_def, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
      TermExpr.eval_const, snocEnv_def]; split_ifs <;> rfl
  | app _ _ ihf ihq =>
    simp only [toTermExpr, evalTerm_def]; split_ifs
    · simp only [TermExpr.eval_app, ihf d ρ v, ihq d ρ v, evalTerm_def]
    · exact ihf d ρ v
  | lam vs _ _ _ ihb => cases vs with
    | ctor => exact ihb d ρ v
    | term =>
      simp only [toTermExpr, evalTerm_def, ← TermExpr.bracketAbstract_toPolyExpr]
      exact IsWeaklyExtensional.ext_bracketAbstract _ _ fun a ↦ by
        rw [TermExpr.eval_toPolyExpr, TermExpr.eval_toPolyExpr, ihb (d + 1) ρ (Fin.snoc v a),
          ihb 1 (snocEnv v ρ) (Fin.snoc Fin.elim0 a), snocEnv_snoc, snocEnv_snoc, snocEnv_zero]
@[simp] theorem evalTerm_tvar (n : ℕ) (ρ) : evalTerm M (.tvar n) ρ = ρ n := by rfl
theorem evalTerm_app_of_term {t q : PTerm} (hq : q.headClass = .term) (ρ) :
    evalTerm M (.app t q) ρ = evalTerm M t ρ * evalTerm M q ρ := by
  simp only [evalTerm_def, toTermExpr, hq, ↓reduceIte, TermExpr.eval_app]
theorem evalTerm_app_of_ne_term {t q : PTerm} (hq : q.headClass ≠ .term) (ρ) :
    evalTerm M (.app t q) ρ = evalTerm M t ρ := by
  simp only [evalTerm_def, toTermExpr, hq, ↓reduceIte]
theorem evalTerm_app_of_ctor {t Q : PTerm} (hQ : Q.headClass = .ctor) (ρ) :
    evalTerm M (.app t Q) ρ = evalTerm M t ρ := evalTerm_app_of_ne_term M (by rw [hQ]; decide) ρ
@[simp] theorem evalTerm_lam_term_mul (σ b ρ a) :
    evalTerm M (.lam .term σ b) ρ * a = evalTerm M b (consVal a ρ) := by
  rw [evalTerm_def, toTermExpr, TermExpr.eval_abstractLast_mul, eval_toTermExpr, snocEnv_snoc,
    snocEnv_zero]
theorem evalTerm_lam_term_ext {σ₁ σ₂ b₁ b₂ : PTerm} {ρ₁ ρ₂ : ℕ → M.Carrier}
    (h : ∀ a, evalTerm M b₁ (consVal a ρ₁) = evalTerm M b₂ (consVal a ρ₂)) :
    evalTerm M (.lam .term σ₁ b₁) ρ₁ = evalTerm M (.lam .term σ₂ b₂) ρ₂ :=
  IsWeaklyExtensional.ext_abstractLast _ _ Fin.elim0 fun a ↦ by
    rw [eval_toTermExpr, eval_toTermExpr, snocEnv_snoc, snocEnv_snoc, snocEnv_zero, snocEnv_zero]
    exact h a
theorem evalTerm_lam_term_eq_bracketAbstract (σ b ρ) :
    evalTerm M (.lam .term σ b) ρ = ((toTermExpr 1 ρ b).toPolyExpr Fin.elim0).bracketAbstract := by
  rw [evalTerm_def, toTermExpr, TermExpr.bracketAbstract_toPolyExpr]
@[simp] theorem evalTerm_lam_ctor (A b ρ) : evalTerm M (.lam .ctor A b) ρ = evalTerm M b ρ := by rfl

private def evalKindCtor :
    PTerm → ((ℕ → ConstructorVal M.Carrier) → (ℕ → M.Carrier) → KindVal M.Carrier) ×
      ((ℕ → ConstructorVal M.Carrier) → (ℕ → M.Carrier) → ConstructorVal M.Carrier)
  | .star => (fun _ _ ↦ .star, fun _ _ ↦ .polyset ∅)
  | .cvar n => (fun _ _ ↦ .star, fun ξ _ ↦ ξ n)
  | .pi .term σ B => let rσ := evalKindCtor σ; let rB := evalKindCtor B
    (fun ξ ρ ↦ .pi (rσ.2 ξ ρ).toSet (fun t ↦ rB.1 ξ (consVal t ρ)),
     fun ξ ρ ↦ .polyset (depProd (rσ.2 ξ ρ).toSet (fun t ↦ (rB.2 ξ (consVal t ρ)).toSet)))
  | .pi .ctor A τ => let rA := evalKindCtor A; let rτ := evalKindCtor τ
    (fun _ _ ↦ .star, fun ξ ρ ↦ .polyset (⋂ (c : ConstructorVal M.Carrier)
      (_ : c.Mem M.polysets (rA.1 ξ ρ)), (rτ.2 (consVal c ξ) ρ).toSet))
  | .app P t => (fun _ _ ↦ .star, fun ξ ρ ↦ ((evalKindCtor P).2 ξ ρ).app (evalTerm M t ρ))
  | .lam .term _ P => (fun _ _ ↦ .star, fun ξ ρ ↦ .lam (fun t ↦ (evalKindCtor P).2 ξ (consVal t ρ)))
  | .box | .tvar _ | .lam .ctor _ _ => (fun _ _ ↦ .star, fun _ _ ↦ .polyset ∅)
/-- Kind interpretation $\mathcal{V}(A)_{\xi\rho}^{\mathcal{M}}$ (`SBpaper.tex`, 1105–1107). -/
def evalKind (A : PTerm) (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    KindVal M.Carrier := (evalKindCtor M A).1 ξ ρ
/-- Constructor interpretation $\llbracket P \rrbracket_{\xi\rho}^{\mathcal{M}}$ (1108–1118). -/
def evalCtor (P : PTerm) (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    ConstructorVal M.Carrier := (evalKindCtor M P).2 ξ ρ
@[simp] theorem evalKind_star (ξ ρ) : evalKind M .star ξ ρ = .star := by rfl
@[simp] theorem evalKind_pi_term (σ B ξ ρ) : evalKind M (.pi .term σ B) ξ ρ =
    .pi (evalCtor M σ ξ ρ).toSet (fun t ↦ evalKind M B ξ (consVal t ρ)) := by rfl
@[simp] theorem evalCtor_cvar (n ξ ρ) : evalCtor M (.cvar n) ξ ρ = ξ n := by rfl
@[simp] theorem evalCtor_pi_ctor (A τ ξ ρ) : evalCtor M (.pi .ctor A τ) ξ ρ =
    .polyset (⋂ (c : ConstructorVal M.Carrier) (_ : c.Mem M.polysets (evalKind M A ξ ρ)),
      (evalCtor M τ (consVal c ξ) ρ).toSet) := by rfl
@[simp] theorem evalCtor_pi_term (σ τ ξ ρ) : evalCtor M (.pi .term σ τ) ξ ρ =
    .polyset (depProd (evalCtor M σ ξ ρ).toSet fun t ↦ (evalCtor M τ ξ (consVal t ρ)).toSet) := by
  rfl
@[simp] theorem evalCtor_app (P t ξ ρ) :
    evalCtor M (.app P t) ξ ρ = (evalCtor M P ξ ρ).app (evalTerm M t ρ) := by rfl
@[simp] theorem evalCtor_lam_term (σ P ξ ρ) :
    evalCtor M (.lam .term σ P) ξ ρ = .lam (fun t ↦ evalCtor M P ξ (consVal t ρ)) := by rfl
/-- Underlying set interpretation $\llbracket \sigma \rrbracket_{\xi\rho}^{\mathcal{M}}$. -/
def evalType (σ : PTerm) (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) : Set M.Carrier :=
  (evalCtor M σ ξ ρ).toSet
theorem evalType_def (σ ξ ρ) : evalType M σ ξ ρ = (evalCtor M σ ξ ρ).toSet := by rfl
@[simp] theorem evalType_cvar (n ξ ρ) : evalType M (.cvar n) ξ ρ = (ξ n).toSet := by rfl
theorem evalType_cvar_of_mem_star (n ξ ρ) (h : (ξ n).Mem M.polysets .star) :
    evalType M (.cvar n) ξ ρ ∈ M.polysets ∧
      evalCtor M (.cvar n) ξ ρ = .polyset (evalType M (.cvar n) ξ ρ) :=
  ⟨ConstructorVal.toSet_mem_of_mem_star h, (ConstructorVal.polyset_toSet_of_mem_star h).symm⟩
@[simp] theorem evalType_pi_term (σ τ ξ ρ) : evalType M (.pi .term σ τ) ξ ρ =
    depProd (evalType M σ ξ ρ) (fun t ↦ evalType M τ ξ (consVal t ρ)) := by rfl
@[simp] theorem evalType_pi_ctor (A τ ξ ρ) : evalType M (.pi .ctor A τ) ξ ρ =
    ⋂ (c : ConstructorVal M.Carrier) (_ : c.Mem M.polysets (evalKind M A ξ ρ)),
      evalType M τ (consVal c ξ) ρ := by rfl
@[simp] theorem evalType_app (P t ξ ρ) :
    evalType M (.app P t) ξ ρ = ((evalCtor M P ξ ρ).app (evalTerm M t ρ)).toSet := by rfl

theorem evalTerm_ren (ft fc : ℕ → ℕ) (t : PTerm) (ρ : ℕ → M.Carrier) :
    evalTerm M (t.ren ft fc) ρ = evalTerm M t (ρ ∘ ft) := by
  induction t generalizing ft fc ρ with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ _ _ => cases vs <;> rfl
  | app _ q ihf ihq =>
    by_cases hq : q.headClass = .term
    · rw [ren_app, evalTerm_app_of_term M (headClass_ren ft fc q ▸ hq),
        evalTerm_app_of_term M hq, ihf, ihq]
    · rw [ren_app, evalTerm_app_of_ne_term M (headClass_ren ft fc q ▸ hq),
        evalTerm_app_of_ne_term M hq, ihf]
  | lam vs _ _ _ ihb => cases vs with
    | term =>
      rw [ren_lam_term]; exact evalTerm_lam_term_ext M fun a ↦ by
        rw [ihb (liftRen ft) fc (consVal a ρ), consVal_comp_liftRen]
    | ctor => rw [ren_lam_ctor, evalTerm_lam_ctor, evalTerm_lam_ctor, ihb]
@[simp] theorem evalTerm_shiftT1 (t a ρ) : evalTerm M t.shiftT1 (consVal a ρ) = evalTerm M t ρ := by
  rw [shiftT1_def, evalTerm_ren, consVal_comp_succ]
@[simp] theorem evalTerm_shiftC1 (t ρ) : evalTerm M t.shiftC1 ρ = evalTerm M t ρ := by
  rw [shiftC1_def, evalTerm_ren]; rfl

private theorem evalKind_and_evalCtor_ren (E : PTerm) (ft fc : ℕ → ℕ)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    evalKind M (E.ren ft fc) ξ ρ = evalKind M E (ξ ∘ fc) (ρ ∘ ft) ∧
      evalCtor M (E.ren ft fc) ξ ρ = evalCtor M E (ξ ∘ fc) (ρ ∘ ft) := by
  induction E generalizing ft fc ξ ρ with
  | star | box | tvar _ | cvar _ => exact ⟨rfl, rfl⟩
  | pi vs _ _ ihU ihT => cases vs with
    | term =>
      exact ⟨by simp only [ren_pi_term, evalKind_pi_term, (ihU ft fc ξ ρ).2]; congr 1; funext t
                rw [(ihT (liftRen ft) fc ξ (consVal t ρ)).1, consVal_comp_liftRen],
        by simp only [ren_pi_term, evalCtor_pi_term, (ihU ft fc ξ ρ).2]; congr 2; funext t
           rw [(ihT (liftRen ft) fc ξ (consVal t ρ)).2, consVal_comp_liftRen]⟩
    | ctor =>
      refine ⟨rfl, ?_⟩; simp only [ren_pi_ctor, evalCtor_pi_ctor, (ihU ft fc ξ ρ).1]
      congr 1; ext x; simp only [Set.mem_iInter]; exact forall_congr' fun c ↦ forall_congr' fun _ ↦
        by rw [(ihT ft (liftRen fc) (consVal c ξ) ρ).2, consVal_comp_liftRen]
  | lam vs _ _ _ ihP => cases vs with
    | ctor => exact ⟨rfl, rfl⟩
    | term =>
      refine ⟨rfl, ?_⟩; simp only [ren_lam_term, evalCtor_lam_term]; congr 1; funext t
      rw [(ihP (liftRen ft) fc ξ (consVal t ρ)).2, consVal_comp_liftRen]
  | app _ _ ihP _ =>
    exact ⟨rfl, by simp only [ren_app, evalCtor_app, (ihP ft fc ξ ρ).2, evalTerm_ren]⟩
theorem evalKind_ren (ft fc A ξ ρ) :
    evalKind M (A.ren ft fc) ξ ρ = evalKind M A (ξ ∘ fc) (ρ ∘ ft) :=
  (evalKind_and_evalCtor_ren M A ft fc ξ ρ).1
theorem evalCtor_ren (ft fc P ξ ρ) :
    evalCtor M (P.ren ft fc) ξ ρ = evalCtor M P (ξ ∘ fc) (ρ ∘ ft) :=
  (evalKind_and_evalCtor_ren M P ft fc ξ ρ).2
@[simp] theorem evalKind_shiftT1 (A ξ a ρ) :
    evalKind M A.shiftT1 ξ (consVal a ρ) = evalKind M A ξ ρ := by
  rw [shiftT1_def, evalKind_ren, consVal_comp_succ]; rfl
@[simp] theorem evalKind_shiftC1 (A c ξ ρ) :
    evalKind M A.shiftC1 (consVal c ξ) ρ = evalKind M A ξ ρ := by
  rw [shiftC1_def, evalKind_ren, consVal_comp_succ]; rfl
@[simp] theorem evalCtor_shiftT1 (P ξ a ρ) :
    evalCtor M P.shiftT1 ξ (consVal a ρ) = evalCtor M P ξ ρ := by
  rw [shiftT1_def, evalCtor_ren, consVal_comp_succ]; rfl
@[simp] theorem evalCtor_shiftC1 (P c ξ ρ) :
    evalCtor M P.shiftC1 (consVal c ξ) ρ = evalCtor M P ξ ρ := by
  rw [shiftC1_def, evalCtor_ren, consVal_comp_succ]; rfl
@[simp] theorem evalType_shiftT1 (σ ξ a ρ) :
    evalType M σ.shiftT1 ξ (consVal a ρ) = evalType M σ ξ ρ :=
  congrArg ConstructorVal.toSet (evalCtor_shiftT1 M σ ξ a ρ)
@[simp] theorem evalType_shiftC1 (σ c ξ ρ) :
    evalType M σ.shiftC1 (consVal c ξ) ρ = evalType M σ ξ ρ :=
  congrArg ConstructorVal.toSet (evalCtor_shiftC1 M σ c ξ ρ)
@[simp] theorem evalType_arrow (σ τ ξ ρ) :
    evalType M (arrow σ τ) ξ ρ = arrowSet (evalType M σ ξ ρ) (evalType M τ ξ ρ) := by
  rw [arrow_def, evalType_pi_term, CombinatoryAlgebra.arrowSet_def]
  exact congrArg _ (funext fun t ↦ evalType_shiftT1 M τ ξ t ρ)
@[simp] theorem evalKind_arrow (σ B ξ ρ) :
    evalKind M (arrow σ B) ξ ρ = .pi (evalType M σ ξ ρ) (fun _ ↦ evalKind M B ξ ρ) := by
  rw [arrow_def, evalKind_pi_term, evalType_def]
  exact congrArg _ (funext fun t ↦ evalKind_shiftT1 M B ξ t ρ)
end Interpretations

/-- Syntactic well-sortedness predicates `(isKindForm, isCtorForm)` for $\lambda P2$. -/
@[expose] def PTerm.kindCtorProps : PTerm → Prop × Prop
  | .star => (True, False) | .cvar _ => (False, True)
  | .pi .term σ B =>
    ((kindCtorProps σ).2 ∧ (kindCtorProps B).1, (kindCtorProps σ).2 ∧ (kindCtorProps B).2)
  | .pi .ctor A τ => (False, (kindCtorProps A).1 ∧ (kindCtorProps τ).2)
  | .lam .term _ P => (False, (kindCtorProps P).2)
  | .app P t => (False, (kindCtorProps P).2 ∧ t.headClass = .term)
  | .box | .tvar _ | .lam .ctor _ _ => (False, False)
/-- Syntactic well-sortedness predicate for kind expressions of $\lambda P2$. -/
@[expose] def PTerm.isKindForm (E : PTerm) : Prop := E.kindCtorProps.1
/-- Syntactic well-sortedness predicate for constructor expressions of $\lambda P2$. -/
@[expose] def PTerm.isCtorForm (E : PTerm) : Prop := E.kindCtorProps.2

private lemma not_box_and_star {Γ T} (hb : HasType Γ T .box) (hs : HasType Γ T .star) : False :=
  not_betaConv_of_hasType_box_star hb hs (.refl T)
private lemma HasType.type_sort_of_conv {Γ N T U s} (hs : IsSort s)
    (hN : HasType Γ N T) (hU : HasType Γ U s) (hconv : BetaConv T U) : HasType Γ T s := by
  rcases hN.type_correct with rfl | ⟨_, rfl | rfl, hT⟩
  · rcases isChurchRosser_betaStep .box U hconv with ⟨_, hBD, hUD⟩
    exact absurd (eq_box_of_reflTransGen_betaStep hBD ▸ hU.subject_reduction_multi hUD)
      not_hasType_box
  · exact hs.elim (· ▸ hT) fun hE ↦ (not_betaConv_of_hasType_box_star (hE ▸ hU) hT hconv.symm).elim
  · exact hs.elim (fun hE ↦ (not_betaConv_of_hasType_box_star hT (hE ▸ hU) hconv).elim) (· ▸ hT)
private lemma HasType.inv_pi_kind {Γ vs U B} (h : HasType Γ (.pi vs U B) .box) :
    vs = .term ∧ HasType Γ U .star ∧ HasType ((.term, U) :: Γ) B .box := by
  rcases h.kind_shape with hE | ⟨_, _, hE, hU, hB⟩; · cases hE
  injection hE with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, hU, hB⟩
private lemma HasType.inv_pi_term_of_box {Γ U B A} (h : HasType Γ (.pi .term U B) A)
    (hA : HasType Γ A .box) : HasType Γ U .star ∧ HasType ((.term, U) :: Γ) B .star := by
  rcases h.inv_pi_term with ⟨hU, _, rfl | rfl, hB, hc⟩; · exact ⟨hU, hB⟩
  exfalso; rcases hA.kind_shape with rfl | ⟨_, _, rfl, _⟩
  · exact not_betaConv_star_box hc.symm
  · exact not_betaConv_pi_box _ _ _ hc.symm
private lemma HasType.inv_lam_sort {Γ vs U b W s} (hs : IsSort s)
    (h : HasType Γ (.lam vs U b) W) (hW : HasType Γ W s) :
    ∃ B, HasType Γ (.pi vs U B) s ∧ HasType ((vs, U) :: Γ) b B := by cases vs with
  | term => exact let ⟨B, _, hs', hPi, hb, hc⟩ := h.inv_lam_term
      ⟨B, (HasType.lamTerm hPi hs' hb).type_sort_of_conv hs hW hc, hb⟩
  | ctor => exact let ⟨B, _, hs', hPi, hb, hc⟩ := h.inv_lam_ctor
      ⟨B, (HasType.lamCtor hPi hs' hb).type_sort_of_conv hs hW hc, hb⟩
private lemma not_lam_pi_ne {Γ vs₁ vs₂ U b V T} (hne : vs₁ ≠ vs₂)
    (hf : HasType Γ (.lam vs₁ U b) (.pi vs₂ V T)) : False := by cases vs₁ with
  | term => exact let ⟨_, _, _, _, _, hc⟩ := hf.inv_lam_term; hne (pi_inj_of_betaConv hc).1
  | ctor => exact let ⟨_, _, _, _, _, hc⟩ := hf.inv_lam_ctor; hne (pi_inj_of_betaConv hc).1
private lemma not_app_eq_box {Γ f a T} (h : HasType Γ (.app f a) T) : T ≠ .box := by
  rintro rfl; rcases h.kind_shape with hE | ⟨_, _, hE, _⟩ <;> cases hE
private lemma HasType.appTerm_of_conv_sort {Γ f U B a T s} (hs : IsSort s)
    (hf : HasType Γ f (.pi .term U B)) (ha : HasType Γ a U) (hT : HasType Γ T s)
    (hconv : BetaConv (PTerm.substT0 a B) T) :
    HasType Γ (.pi .term U B) s ∧ HasType Γ U .star ∧ HasType ((.term, U) :: Γ) B s := by
  have hsub := (HasType.appTerm hf ha).type_sort_of_conv hs hT hconv
  rcases hf.type_correct with hE | ⟨_, rfl | rfl, hPi⟩; · cases hE
  · rcases hPi.inv_pi_term_of_box hPi.wfCtx.hasType_star with ⟨hU, hB⟩
    exact hs.elim (fun hE ↦ ⟨hE ▸ hPi, hU, hE ▸ hB⟩) fun hE ↦
      (not_box_and_star (hE ▸ hsub) (by simpa [substT0_star] using hB.substT0 ha)).elim
  · rcases hPi.inv_pi_kind.2 with ⟨hU, hB⟩
    exact hs.elim (fun hE ↦ (not_box_and_star (by simpa [substT0_box] using hB.substT0 ha)
      (hE ▸ hsub)).elim) fun hE ↦ ⟨hE ▸ hPi, hU, hE ▸ hB⟩
private lemma HasType.appCtor_inv_types {Γ f U B P}
    (hf : HasType Γ f (.pi .ctor U B)) (hP : HasType Γ P U) :
    HasType Γ (.pi .ctor U B) .star ∧ HasType Γ U .box ∧
      HasType ((.ctor, U) :: Γ) B .star ∧ HasType Γ (PTerm.substC0 P B) .star := by
  rcases hf.type_correct with hE | ⟨_, rfl | rfl, hPi⟩; · cases hE
  · rcases hPi.inv_pi_ctor with ⟨hU, hB, _⟩
    exact ⟨hPi, hU, hB, by simpa [substC0_star] using hB.substC0 hP⟩
  · cases hPi.inv_pi_kind.1
private lemma HasType.inv_app_box {Γ f a T} (h : HasType Γ (.app f a) T) (hT : HasType Γ T .box) :
    ∃ U B, HasType Γ f (.pi .term U B) ∧ HasType Γ a U ∧
      HasType Γ (.pi .term U B) .box ∧ HasType Γ U .star := by
  rcases h.inv_app with ⟨U, B, hf, ha, hconv⟩ | ⟨_, _, hf, hP, hconv⟩
  · rcases hf.appTerm_of_conv_sort isSort_box ha hT hconv with ⟨hPi, hU, _⟩
    exact ⟨U, B, hf, ha, hPi, hU⟩
  · exact (not_betaConv_of_hasType_box_star hT (hf.appCtor_inv_types hP).2.2.2 hconv.symm).elim
private lemma HasType.inv_app_star {Γ f a T} (h : HasType Γ (.app f a) T) (hT : HasType Γ T .star) :
    (∃ U B, HasType Γ f (.pi .term U B) ∧ HasType Γ a U ∧
      HasType Γ (.pi .term U B) .star ∧ HasType Γ U .star) ∨
    (∃ U B, HasType Γ f (.pi .ctor U B) ∧ HasType Γ a U ∧
      HasType Γ (.pi .ctor U B) .star ∧ HasType Γ U .box) := by
  rcases h.inv_app with ⟨U, B, hf, ha, hconv⟩ | ⟨U, B, hf, hP, _⟩
  · rcases hf.appTerm_of_conv_sort isSort_star ha hT hconv with ⟨hPi, hU, _⟩
    exact Or.inl ⟨U, B, hf, ha, hPi, hU⟩
  · rcases hf.appCtor_inv_types hP with ⟨hPi, hU, _⟩; exact Or.inr ⟨U, B, hf, hP, hPi, hU⟩

private theorem isKindForm_and_isCtorForm_aux (E : PTerm) :
    (∀ {Γ}, HasType Γ E .box → E.isKindForm) ∧
      (∀ {Γ A}, HasType Γ E A → HasType Γ A .box → E.isCtorForm) := by induction E with
  | star => exact ⟨fun _ ↦ trivial, fun h hA ↦ (by cases h.headClass_ctor hA)⟩
  | box => exact ⟨fun h ↦ absurd h not_hasType_box, fun h _ ↦ absurd h not_hasType_box⟩
  | tvar _ => exact ⟨fun h ↦ (by cases h.headClass_kind), fun h hA ↦ (by cases h.headClass_ctor hA)⟩
  | cvar _ => exact ⟨fun h ↦ (by cases h.headClass_kind), fun _ _ ↦ trivial⟩
  | pi vs _ _ ihU ihT => cases vs with
    | term =>
      exact ⟨fun h ↦ ⟨ihU.2 h.inv_pi_kind.2.1 h.wfCtx.hasType_star, ihT.1 h.inv_pi_kind.2.2⟩,
        fun h hA ↦ let ⟨hU, hB⟩ := h.inv_pi_term_of_box hA
          ⟨ihU.2 hU hU.wfCtx.hasType_star, ihT.2 hB hB.wfCtx.hasType_star⟩⟩
    | ctor => exact ⟨fun h ↦ (by cases h.inv_pi_kind.1), fun h _ ↦
        ⟨ihU.1 h.inv_pi_ctor.1, ihT.2 h.inv_pi_ctor.2.1 h.inv_pi_ctor.2.1.wfCtx.hasType_star⟩⟩
  | lam vs _ _ _ ihP => cases vs with
    | term =>
      exact ⟨fun h ↦ (by rcases h.kind_shape with hE | ⟨_, _, hE, _⟩ <;> cases hE), fun h hA ↦
        let ⟨_, hPi, hP⟩ := h.inv_lam_sort isSort_box hA; ihP.2 hP hPi.inv_pi_kind.2.2⟩
    | ctor =>
      exact ⟨fun h ↦ (by rcases h.kind_shape with hE | ⟨_, _, hE, _⟩ <;> cases hE), fun h hA ↦
        let ⟨_, hPi, _⟩ := h.inv_lam_sort isSort_box hA; (by cases hPi.inv_pi_kind.1)⟩
  | app _ _ ihP _ => exact ⟨fun h ↦ absurd rfl (not_app_eq_box h), fun h hA ↦
      let ⟨_, _, hf, ht, hPi, hU⟩ := h.inv_app_box hA; ⟨ihP.2 hf hPi, ht.headClass_term hU⟩⟩
theorem HasType.isKindForm {Γ A} (h : HasType Γ A .box) : A.isKindForm :=
  (isKindForm_and_isCtorForm_aux A).1 h
theorem HasType.isCtorForm {Γ P A} (hP : HasType Γ P A) (hA : HasType Γ A .box) : P.isCtorForm :=
  (isKindForm_and_isCtorForm_aux P).2 hP hA
section SubstAndBeta
variable (M : PolysetModel.{u})
private lemma headClass_shiftT1_of {σ : ℕ → PTerm} {c} (h : ∀ n, (σ n).headClass = c) (n) :
    ((σ n).shiftT1).headClass = c := by rw [shiftT1_def, headClass_ren, h]
private lemma headClass_shiftC1_of {σ : ℕ → PTerm} {c} (h : ∀ n, (σ n).headClass = c) (n) :
    ((σ n).shiftC1).headClass = c := by rw [shiftC1_def, headClass_ren, h]
private lemma headClass_liftSubstT_of_term {σt} (ht : ∀ n, (σt n).headClass = .term) :
    ∀ n, (liftSubstT σt n).headClass = .term | 0 => rfl | n + 1 => headClass_shiftT1_of ht n
private lemma headClass_liftSubstC_of_ctor {σc} (hc : ∀ n, (σc n).headClass = .ctor) :
    ∀ n, (liftSubstC σc n).headClass = .ctor | 0 => rfl | n + 1 => headClass_shiftC1_of hc n
private lemma headClass_substT0Env {a} (ha : a.headClass = .term) :
    ∀ n, (substT0Env a n).headClass = .term | 0 => ha | _ + 1 => rfl
private lemma headClass_substC0Env {Q} (hQ : Q.headClass = .ctor) :
    ∀ n, (substC0Env Q n).headClass = .ctor | 0 => hQ | _ + 1 => rfl
private lemma hc_cvar : ∀ n, (cvar n).headClass = .ctor := fun _ ↦ rfl
private lemma ht_tvar : ∀ n, (tvar n).headClass = .term := fun _ ↦ rfl
private lemma evalTerm_substT0Env (a ρ) : (fun n ↦ evalTerm M (substT0Env a n) ρ) =
    consVal (evalTerm M a ρ) ρ := funext fun | 0 => rfl | _ + 1 => rfl
private lemma evalCtor_substC0Env (Q ξ ρ) : (fun n ↦ evalCtor M (substC0Env Q n) ξ ρ) =
    consVal (evalCtor M Q ξ ρ) ξ := funext fun | 0 => rfl | _ + 1 => rfl
private lemma evalTerm_liftSubstT (σt t ρ) : (fun n ↦ evalTerm M (liftSubstT σt n) (consVal t ρ)) =
    consVal t (fun n ↦ evalTerm M (σt n) ρ) :=
  funext fun | 0 => rfl | k + 1 => evalTerm_shiftT1 M (σt k) t ρ
private lemma evalCtor_liftSubstC (σc c ξ ρ) :
    (fun n ↦ evalCtor M (liftSubstC σc n) (consVal c ξ) ρ) =
      consVal c (fun n ↦ evalCtor M (σc n) ξ ρ) :=
  funext fun | 0 => rfl | k + 1 => evalCtor_shiftC1 M (σc k) c ξ ρ
theorem evalTerm_subst {t : PTerm} {σt σc : ℕ → PTerm} (ht_self : t.headClass = .term)
    (ht : ∀ n, (σt n).headClass = .term) (hc : ∀ n, (σc n).headClass = .ctor) (ρ) :
    evalTerm M (t.subst σt σc) ρ = evalTerm M t (fun n ↦ evalTerm M (σt n) ρ) := by
  induction t generalizing σt σc ρ with
  | star | box | cvar _ => cases ht_self
  | pi _ _ _ _ _ => simp only [headClass_pi] at ht_self; split_ifs at ht_self
  | tvar _ => rfl
  | app _ q ihf ihq =>
    by_cases hq : q.headClass = .term
    · rw [subst_app, evalTerm_app_of_term M (headClass_subst ht hc q ▸ hq),
        evalTerm_app_of_term M hq, ihf ht_self ht hc ρ, ihq hq ht hc ρ]
    · rw [subst_app, evalTerm_app_of_ne_term M (headClass_subst ht hc q ▸ hq),
        evalTerm_app_of_ne_term M hq, ihf ht_self ht hc ρ]
  | lam vs _ _ _ ihb => cases vs with
    | term =>
      rw [subst_lam_term]; exact evalTerm_lam_term_ext M fun a ↦ by
        rw [ihb ht_self (headClass_liftSubstT_of_term ht) (headClass_shiftT1_of hc) (consVal a ρ),
          evalTerm_liftSubstT]
    | ctor =>
      rw [subst_lam_ctor, evalTerm_lam_ctor, evalTerm_lam_ctor,
        ihb ht_self (headClass_shiftC1_of ht) (headClass_liftSubstC_of_ctor hc) ρ]
      exact congrArg _ (funext fun n ↦ evalTerm_shiftC1 M (σt n) ρ)
theorem evalTerm_substT0 {a b} (ha : a.headClass = .term) (hb : b.headClass = .term) (ρ) :
    evalTerm M (substT0 a b) ρ = evalTerm M b (consVal (evalTerm M a ρ) ρ) := by
  rw [substT0_def, evalTerm_subst M hb (headClass_substT0Env ha) hc_cvar ρ, evalTerm_substT0Env]
theorem evalTerm_substC0 {P b} (hP : P.headClass = .ctor) (hb : b.headClass = .term) (ρ) :
    evalTerm M (substC0 P b) ρ = evalTerm M b ρ := by
  rw [substC0_def, evalTerm_subst M hb ht_tvar (headClass_substC0Env hP) ρ]; rfl

private theorem evalKind_and_evalCtor_subst (E : PTerm) {σt σc : ℕ → PTerm}
    (ht : ∀ n, (σt n).headClass = .term) (hc : ∀ n, (σc n).headClass = .ctor)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    (E.isKindForm → evalKind M (E.subst σt σc) ξ ρ =
      evalKind M E (fun n ↦ evalCtor M (σc n) ξ ρ) (fun n ↦ evalTerm M (σt n) ρ)) ∧
    (E.isCtorForm → evalCtor M (E.subst σt σc) ξ ρ =
      evalCtor M E (fun n ↦ evalCtor M (σc n) ξ ρ) (fun n ↦ evalTerm M (σt n) ρ)) := by
  induction E generalizing σt σc ξ ρ with
  | star => exact ⟨fun _ ↦ rfl, False.elim⟩
  | box | tvar _ => exact ⟨False.elim, False.elim⟩
  | cvar _ => exact ⟨False.elim, fun _ ↦ rfl⟩
  | pi vs _ _ ihU ihT => cases vs with
    | term =>
      have hξ : ∀ t, (fun n ↦ evalCtor M ((σc n).shiftT1) ξ (consVal t ρ)) =
          fun n ↦ evalCtor M (σc n) ξ ρ := fun t ↦ funext fun _ ↦ evalCtor_shiftT1 M _ ξ t ρ
      exact ⟨fun ⟨hK₁, hK₂⟩ ↦ by
          simp only [subst_pi_term, evalKind_pi_term, (ihU ht hc ξ ρ).2 hK₁]; congr 1; funext t
          rw [(ihT (headClass_liftSubstT_of_term ht) (headClass_shiftT1_of hc) ξ (consVal t ρ)).1
            hK₂, hξ t, evalTerm_liftSubstT],
        fun ⟨hC₁, hC₂⟩ ↦ by
          simp only [subst_pi_term, evalCtor_pi_term, (ihU ht hc ξ ρ).2 hC₁]; congr 2; funext t
          rw [(ihT (headClass_liftSubstT_of_term ht) (headClass_shiftT1_of hc) ξ (consVal t ρ)).2
            hC₂, hξ t, evalTerm_liftSubstT]⟩
    | ctor =>
      have hρ : (fun n ↦ evalTerm M ((σt n).shiftC1) ρ) = fun n ↦ evalTerm M (σt n) ρ :=
        funext fun n ↦ evalTerm_shiftC1 M (σt n) ρ
      refine ⟨False.elim, fun ⟨hC₁, hC₂⟩ ↦ ?_⟩
      simp only [subst_pi_ctor, evalCtor_pi_ctor, (ihU ht hc ξ ρ).1 hC₁]; congr 1; ext x
      simp only [Set.mem_iInter]; exact forall_congr' fun c ↦ forall_congr' fun _ ↦ by
        rw [(ihT (headClass_shiftC1_of ht) (headClass_liftSubstC_of_ctor hc) (consVal c ξ) ρ).2
          hC₂, evalCtor_liftSubstC, hρ]
  | lam vs _ _ _ ihP => cases vs with
    | ctor => exact ⟨False.elim, False.elim⟩
    | term =>
      refine ⟨False.elim, fun hC ↦ ?_⟩; simp only [subst_lam_term, evalCtor_lam_term]; congr 1
      funext t; rw [(ihP (headClass_liftSubstT_of_term ht) (headClass_shiftT1_of hc) ξ
        (consVal t ρ)).2 hC, evalTerm_liftSubstT]
      exact congrArg (evalCtor M _ · _) (funext fun n ↦ evalCtor_shiftT1 M (σc n) ξ t ρ)
  | app _ _ ihP _ => exact ⟨False.elim, fun ⟨hC₁, hC₂⟩ ↦ by
      simp only [subst_app, evalCtor_app, (ihP ht hc ξ ρ).2 hC₁, evalTerm_subst M hC₂ ht hc ρ]⟩
theorem evalKind_subst {A σt σc} (hA : A.isKindForm) (ht : ∀ n, (σt n).headClass = .term)
    (hc : ∀ n, (σc n).headClass = .ctor) (ξ ρ) : evalKind M (A.subst σt σc) ξ ρ =
      evalKind M A (fun n ↦ evalCtor M (σc n) ξ ρ) (fun n ↦ evalTerm M (σt n) ρ) :=
  (evalKind_and_evalCtor_subst M A ht hc ξ ρ).1 hA
theorem evalCtor_subst {P σt σc} (hP : P.isCtorForm) (ht : ∀ n, (σt n).headClass = .term)
    (hc : ∀ n, (σc n).headClass = .ctor) (ξ ρ) : evalCtor M (P.subst σt σc) ξ ρ =
      evalCtor M P (fun n ↦ evalCtor M (σc n) ξ ρ) (fun n ↦ evalTerm M (σt n) ρ) :=
  (evalKind_and_evalCtor_subst M P ht hc ξ ρ).2 hP
theorem evalKind_substT0 {a A} (ha : a.headClass = .term) (hA : A.isKindForm) (ξ ρ) :
    evalKind M (substT0 a A) ξ ρ = evalKind M A ξ (consVal (evalTerm M a ρ) ρ) := by
  rw [substT0_def, evalKind_subst M hA (headClass_substT0Env ha) hc_cvar, evalTerm_substT0Env]; rfl
theorem evalCtor_substT0 {a P} (ha : a.headClass = .term) (hP : P.isCtorForm) (ξ ρ) :
    evalCtor M (substT0 a P) ξ ρ = evalCtor M P ξ (consVal (evalTerm M a ρ) ρ) := by
  rw [substT0_def, evalCtor_subst M hP (headClass_substT0Env ha) hc_cvar, evalTerm_substT0Env]; rfl
theorem evalKind_substC0 {Q A} (hQ : Q.headClass = .ctor) (hA : A.isKindForm) (ξ ρ) :
    evalKind M (substC0 Q A) ξ ρ = evalKind M A (consVal (evalCtor M Q ξ ρ) ξ) ρ := by
  rw [substC0_def, evalKind_subst M hA ht_tvar (headClass_substC0Env hQ), evalCtor_substC0Env]; rfl
theorem evalCtor_substC0 {Q P} (hQ : Q.headClass = .ctor) (hP : P.isCtorForm) (ξ ρ) :
    evalCtor M (substC0 Q P) ξ ρ = evalCtor M P (consVal (evalCtor M Q ξ ρ) ξ) ρ := by
  rw [substC0_def, evalCtor_subst M hP ht_tvar (headClass_substC0Env hQ), evalCtor_substC0Env]; rfl
private def EvalEq (Γ : Ctx) (E E' T : PTerm) : Prop :=
  (T = .box → ∀ ξ ρ, evalKind M E ξ ρ = evalKind M E' ξ ρ) ∧
  (HasType Γ T .box → ∀ ξ ρ, evalCtor M E ξ ρ = evalCtor M E' ξ ρ) ∧
  (HasType Γ T .star → ∀ ρ, evalTerm M E ρ = evalTerm M E' ρ)
private theorem HasType.eval_eq_of_betaStep {Γ E E' T} (h : HasType Γ E T) (hstep : BetaStep E E') :
    EvalEq M Γ E E' T := by induction hstep generalizing Γ T with
  | betaTerm _ b a =>
    refine ⟨fun hEq _ _ ↦ absurd hEq (not_app_eq_box h), fun hTbox ξ ρ ↦ ?_, fun hTstar ρ ↦ ?_⟩
    · rcases h.inv_app_box hTbox with ⟨_, _, hf, ha, hPi, hU₁⟩
      rw [evalCtor_app, evalCtor_lam_term, ConstructorVal.app_lam,
        ← evalCtor_substT0 (P := b) M (ha.headClass_term hU₁) (hf.isCtorForm hPi)]
    · rcases h.inv_app_star hTstar with ⟨_, _, _, ha, _, hU₁⟩ | ⟨_, _, hf, _⟩
      · rw [evalTerm_app_of_term M (ha.headClass_term hU₁), evalTerm_lam_term_mul,
          ← evalTerm_substT0 (b := b) M (ha.headClass_term hU₁) (h.headClass_term hTstar)]
      · exact (not_lam_pi_ne (by decide) hf).elim
  | betaCtor _ b P =>
    refine ⟨fun hEq _ _ ↦ absurd hEq (not_app_eq_box h), fun hTbox _ _ ↦ ?_, fun hTstar ρ ↦ ?_⟩
    · rcases h.inv_app_box hTbox with ⟨_, _, hf, _⟩; exact (not_lam_pi_ne (by decide) hf).elim
    · rcases h.inv_app_star hTstar with ⟨_, _, hf, _⟩ | ⟨_, _, _, hP, _, hU₁⟩
      · exact (not_lam_pi_ne (by decide) hf).elim
      · rw [evalTerm_app_of_ctor M (hP.headClass_ctor hU₁), evalTerm_lam_ctor,
          ← evalTerm_substC0 (b := b) M (hP.headClass_ctor hU₁) (h.headClass_term hTstar)]
  | piDom vs _ _ ihU => cases vs with
    | term =>
      exact let hs := (ihU h.inv_pi_term.1).2.1 h.inv_pi_term.1.wfCtx.hasType_star
        ⟨fun _ ξ ρ ↦ (by simp only [evalKind_pi_term, hs ξ ρ]),
         fun _ ξ ρ ↦ (by simp only [evalCtor_pi_term, hs ξ ρ]), fun _ _ ↦ rfl⟩
    | ctor => exact ⟨fun _ _ _ ↦ rfl, fun _ ξ ρ ↦ (by
        simp only [evalCtor_pi_ctor, (ihU h.inv_pi_ctor.1).1 rfl ξ ρ]), fun _ _ ↦ rfl⟩
  | piBody vs _ _ ihB => cases vs with
    | term =>
      refine ⟨fun hEq ξ ρ ↦ ?_, fun hTbox ξ ρ ↦ ?_, fun _ _ ↦ rfl⟩
      · subst hEq; simp only [evalKind_pi_term]; congr 1; funext t
        exact (ihB h.inv_pi_kind.2.2).1 rfl ξ (consVal t ρ)
      · have hB := (h.inv_pi_term_of_box hTbox).2; simp only [evalCtor_pi_term]; congr 2; funext t
        exact congrArg ConstructorVal.toSet ((ihB hB).2.1 hB.wfCtx.hasType_star ξ (consVal t ρ))
    | ctor =>
      refine ⟨fun _ _ _ ↦ rfl, fun _ ξ ρ ↦ ?_, fun _ _ ↦ rfl⟩
      have hB := h.inv_pi_ctor.2.1; simp only [evalCtor_pi_ctor]; congr 1; ext x
      simp only [Set.mem_iInter]; exact forall_congr' fun c ↦ forall_congr' fun _ ↦ by
        rw [(ihB hB).2.1 hB.wfCtx.hasType_star (consVal c ξ) ρ]
  | lamDom vs _ _ _ => cases vs <;> exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | lamBody vs _ _ ihb => cases vs with
    | term =>
      refine ⟨fun _ _ _ ↦ rfl, fun hTbox ξ ρ ↦ ?_, fun hTstar ρ ↦ ?_⟩
      · rcases h.inv_lam_sort isSort_box hTbox with ⟨_, hPi, hb⟩
        simp only [evalCtor_lam_term]; congr 1; funext t
        exact (ihb hb).2.1 hPi.inv_pi_kind.2.2 ξ (consVal t ρ)
      · rcases h.inv_lam_sort isSort_star hTstar with ⟨_, hPi, hb⟩
        exact evalTerm_lam_term_ext M fun a ↦
          (ihb hb).2.2 (hPi.inv_pi_term_of_box hPi.wfCtx.hasType_star).2 (consVal a ρ)
    | ctor =>
      exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun hTstar ρ ↦
        let ⟨_, hPi, hb⟩ := h.inv_lam_sort isSort_star hTstar
        by rw [evalTerm_lam_ctor, evalTerm_lam_ctor, (ihb hb).2.2 hPi.inv_pi_ctor.2.1 ρ]⟩
  | @appLeft f f' a _ ihf =>
    refine ⟨fun _ _ _ ↦ rfl, fun hTbox ξ ρ ↦ ?_, fun hTstar ρ ↦ ?_⟩
    · rcases h.inv_app_box hTbox with ⟨_, _, hf, _, hPi, _⟩
      simp only [evalCtor_app, (ihf hf).2.1 hPi ξ ρ]
    · have hf_eq : evalTerm M f ρ = evalTerm M f' ρ := by
        rcases h.inv_app_star hTstar with ⟨_, _, hf, _, hPi, _⟩ | ⟨_, _, hf, _, hPi, _⟩ <;>
          exact (ihf hf).2.2 hPi ρ
      by_cases ha_t : a.headClass = .term
      · rw [evalTerm_app_of_term M ha_t, evalTerm_app_of_term M ha_t, hf_eq]
      · rw [evalTerm_app_of_ne_term M ha_t, evalTerm_app_of_ne_term M ha_t, hf_eq]
  | appRight _ hsa iha =>
    refine ⟨fun _ _ _ ↦ rfl, fun hTbox ξ ρ ↦ ?_, fun hTstar ρ ↦ ?_⟩
    · rcases h.inv_app_box hTbox with ⟨_, _, _, ha, _, hU⟩
      simp only [evalCtor_app, (iha ha).2.2 hU ρ]
    · rcases h.inv_app_star hTstar with ⟨_, _, _, ha, _, hU⟩ | ⟨_, _, _, hP, _, hU⟩
      · rw [evalTerm_app_of_term M (ha.headClass_term hU),
          evalTerm_app_of_term M ((ha.subject_reduction hsa).headClass_term hU), (iha ha).2.2 hU ρ]
      · rw [evalTerm_app_of_ctor M (hP.headClass_ctor hU),
          evalTerm_app_of_ctor M ((hP.subject_reduction hsa).headClass_ctor hU)]

private theorem HasType.eval_eq_of_reflTransGen {Γ E E' T} (h : HasType Γ E T)
    (hred : Relation.ReflTransGen BetaStep E E') : EvalEq M Γ E E' T := by induction hred with
  | refl => exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | tail hEB hBC ih =>
    exact let hs := (h.subject_reduction_multi hEB).eval_eq_of_betaStep M hBC
      ⟨fun hT ξ ρ ↦ (ih.1 hT ξ ρ).trans (hs.1 hT ξ ρ),
       fun hT ξ ρ ↦ (ih.2.1 hT ξ ρ).trans (hs.2.1 hT ξ ρ),
       fun hT ρ ↦ (ih.2.2 hT ρ).trans (hs.2.2 hT ρ)⟩
theorem HasType.evalKind_eq_of_betaConv {Γ A₁ A₂} (h₁ : HasType Γ A₁ .box) (h₂ : HasType Γ A₂ .box)
    (hconv : BetaConv A₁ A₂) (ξ ρ) : evalKind M A₁ ξ ρ = evalKind M A₂ ξ ρ :=
  let ⟨_, hD₁, hD₂⟩ := isChurchRosser_betaStep A₁ A₂ hconv
  ((h₁.eval_eq_of_reflTransGen M hD₁).1 rfl ξ ρ).trans
    ((h₂.eval_eq_of_reflTransGen M hD₂).1 rfl ξ ρ).symm
theorem HasType.evalCtor_eq_of_betaConv {Γ P₁ P₂ A₁ A₂} (hP₁ : HasType Γ P₁ A₁)
    (hA₁ : HasType Γ A₁ .box) (hP₂ : HasType Γ P₂ A₂) (hA₂ : HasType Γ A₂ .box)
    (hconv : BetaConv P₁ P₂) (ξ ρ) : evalCtor M P₁ ξ ρ = evalCtor M P₂ ξ ρ :=
  let ⟨_, hD₁, hD₂⟩ := isChurchRosser_betaStep P₁ P₂ hconv
  ((hP₁.eval_eq_of_reflTransGen M hD₁).2.1 hA₁ ξ ρ).trans
    ((hP₂.eval_eq_of_reflTransGen M hD₂).2.1 hA₂ ξ ρ).symm
theorem HasType.evalTerm_eq_of_betaConv {Γ t₁ t₂ σ₁ σ₂} (ht₁ : HasType Γ t₁ σ₁)
    (hσ₁ : HasType Γ σ₁ .star) (ht₂ : HasType Γ t₂ σ₂) (hσ₂ : HasType Γ σ₂ .star)
    (hconv : BetaConv t₁ t₂) (ρ) : evalTerm M t₁ ρ = evalTerm M t₂ ρ :=
  let ⟨_, hD₁, hD₂⟩ := isChurchRosser_betaStep t₁ t₂ hconv
  ((ht₁.eval_eq_of_reflTransGen M hD₁).2.2 hσ₁ ρ).trans
    ((ht₂.eval_eq_of_reflTransGen M hD₂).2.2 hσ₂ ρ).symm
end SubstAndBeta
private lemma eq_box_of_ren {U : PTerm} {ft fc} (h : U.ren ft fc = .box) : U = .box := by
  cases U with | box => rfl | pi vs _ _ | lam vs _ _ => cases vs <;> cases h | _ => cases h
private lemma HasType.of_ren_sort {Γ Δ} {F : PTerm → PTerm} {N T s} (hs : IsSort s)
    (hN : HasType Γ N T) (hB : F .box = .box) (hS : F .star = .star)
    (hw : ∀ U W, HasType Γ U W → HasType Δ (F U) (F W))
    (h : HasType Δ (F T) s) : HasType Γ T s := by
  rcases hN.type_correct with rfl | ⟨_, rfl | rfl, hT⟩
  · exact absurd (hB ▸ h) not_hasType_box
  · exact hs.elim (· ▸ hT) fun hEq ↦ (not_box_and_star (hEq ▸ h) (hS ▸ hw _ _ hT)).elim
  · exact hs.elim (fun hEq ↦ (not_box_and_star (hB ▸ hw _ _ hT) (hEq ▸ h)).elim) (· ▸ hT)
private lemma HasType.of_shiftT1_sort {Γ N T W s} (hs : IsSort s) (hN : HasType Γ N T)
    (hW : HasType Γ W .star) (h : HasType ((.term, W) :: Γ) (shiftT1 T) s) : HasType Γ T s :=
  hN.of_ren_sort hs shiftT1_box shiftT1_star (fun _ _ hT ↦ .weakTerm hT hW) h
private lemma HasType.of_shiftC1_sort {Γ N T A s} (hs : IsSort s) (hN : HasType Γ N T)
    (hA : HasType Γ A .box) (h : HasType ((.ctor, A) :: Γ) (shiftC1 T) s) : HasType Γ T s :=
  hN.of_ren_sort hs shiftC1_box shiftC1_star (fun _ _ hT ↦ .weakCtor hT hA) h
/-- Context satisfaction $\xi, \rho \models \Gamma$ in a polyset model `M` (lines 1135–1150). -/
def ModelsCtx (M : PolysetModel.{u}) (Γ : Ctx)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) : Prop :=
  (∀ n σ, lookupTerm Γ n = some σ →
    (evalCtor M σ ξ ρ).Mem M.polysets .star ∧ ρ n ∈ (evalCtor M σ ξ ρ).toSet) ∧
  (∀ n A, lookupCtor Γ n = some A →
    (evalKind M A ξ ρ).WellFormed M.polysets ∧ (ξ n).Mem M.polysets (evalKind M A ξ ρ))
theorem modelsCtx_def (M : PolysetModel.{u}) (Γ ξ ρ) : ModelsCtx M Γ ξ ρ =
    ((∀ n σ, lookupTerm Γ n = some σ →
      (evalCtor M σ ξ ρ).Mem M.polysets .star ∧ ρ n ∈ (evalCtor M σ ξ ρ).toSet) ∧
    (∀ n A, lookupCtor Γ n = some A →
      (evalKind M A ξ ρ).WellFormed M.polysets ∧ (ξ n).Mem M.polysets (evalKind M A ξ ρ))) := by rfl
theorem modelsCtx_iff {M : PolysetModel.{u}} {Γ ξ ρ} : ModelsCtx M Γ ξ ρ ↔
    (∀ n σ, lookupTerm Γ n = some σ →
      (evalCtor M σ ξ ρ).Mem M.polysets .star ∧ ρ n ∈ (evalCtor M σ ξ ρ).toSet) ∧
    (∀ n A, lookupCtor Γ n = some A →
      (evalKind M A ξ ρ).WellFormed M.polysets ∧ (ξ n).Mem M.polysets (evalKind M A ξ ρ)) := by rfl
theorem ModelsCtx.nil (M : PolysetModel.{u}) (ξ ρ) : ModelsCtx M [] ξ ρ :=
  ⟨(fun _ _ h ↦ by cases h), (fun _ _ h ↦ by cases h)⟩
@[simp] theorem modelsCtx_nil_iff (M : PolysetModel.{u}) (ξ ρ) : ModelsCtx M [] ξ ρ ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ ModelsCtx.nil M ξ ρ⟩
theorem ModelsCtx.consTerm {M : PolysetModel.{u}} {Γ σ ξ ρ a} (hΓ : ModelsCtx M Γ ξ ρ)
    (hσ : (evalCtor M σ ξ ρ).Mem M.polysets .star) (ha : a ∈ (evalCtor M σ ξ ρ).toSet) :
    ModelsCtx M ((.term, σ) :: Γ) ξ (consVal a ρ) := by
  refine ⟨fun | 0, _, h => ?_ | k + 1, _, h => ?_, fun n _ h ↦ ?_⟩
  · cases Option.some.inj h; simpa [evalCtor_shiftT1] using ⟨hσ, ha⟩
  · rcases Option.map_eq_some_iff.mp h with ⟨W₀, hk, rfl⟩
    simpa [evalCtor_shiftT1] using hΓ.1 k W₀ hk
  · rcases Option.map_eq_some_iff.mp h with ⟨A₀, hk, rfl⟩
    simpa [evalKind_shiftT1] using hΓ.2 n A₀ hk
theorem ModelsCtx.consCtor {M : PolysetModel.{u}} {Γ A ξ ρ c} (hΓ : ModelsCtx M Γ ξ ρ)
    (hA : (evalKind M A ξ ρ).WellFormed M.polysets) (hc : c.Mem M.polysets (evalKind M A ξ ρ)) :
    ModelsCtx M ((.ctor, A) :: Γ) (consVal c ξ) ρ := by
  refine ⟨fun n _ h ↦ ?_, fun | 0, _, h => ?_ | k + 1, _, h => ?_⟩
  · rcases Option.map_eq_some_iff.mp h with ⟨W₀, hk, rfl⟩
    simpa [evalCtor_shiftC1] using hΓ.1 n W₀ hk
  · cases Option.some.inj h; simpa [evalKind_shiftC1] using ⟨hA, hc⟩
  · rcases Option.map_eq_some_iff.mp h with ⟨B₀, hk, rfl⟩
    simpa [evalKind_shiftC1] using hΓ.2 k B₀ hk
theorem ModelsCtx.consCtor_star {M : PolysetModel.{u}} {Γ ξ ρ X} (hΓ : ModelsCtx M Γ ξ ρ)
    (hX : X ∈ M.polysets) : ModelsCtx M ((.ctor, .star) :: Γ) (consVal (.polyset X) ξ) ρ :=
  hΓ.consCtor (by simp) (by simpa using hX)
private lemma ModelsCtx.uncons_term {M : PolysetModel.{u}} {Γ W ξ ρ}
    (hΓ : ModelsCtx M ((.term, W) :: Γ) ξ ρ) : ModelsCtx M Γ ξ (fun n ↦ ρ (n + 1)) := by
  have hρ := consVal_head_tail ρ; refine ⟨fun n σ h ↦ ?_, fun n A h ↦ ?_⟩
  · have h' := hΓ.1 (n + 1) (shiftT1 σ) (by simp only [lookupTerm_cons_term_succ, h]; rfl)
    rw [← hρ] at h'; simpa only [evalCtor_shiftT1, consVal_succ] using h'
  · have h' := hΓ.2 n (shiftT1 A) (by simp only [lookupCtor_cons_term, h]; rfl)
    rw [← hρ] at h'; simpa only [evalKind_shiftT1] using h'
private lemma ModelsCtx.uncons_ctor {M : PolysetModel.{u}} {Γ A ξ ρ}
    (hΓ : ModelsCtx M ((.ctor, A) :: Γ) ξ ρ) : ModelsCtx M Γ (fun n ↦ ξ (n + 1)) ρ := by
  have hξ := consVal_head_tail ξ; refine ⟨fun n σ h ↦ ?_, fun n B h ↦ ?_⟩
  · have h' := hΓ.1 n (shiftC1 σ) (by simp only [lookupTerm_cons_ctor, h]; rfl)
    rw [← hξ] at h'; simpa only [evalCtor_shiftC1] using h'
  · have h' := hΓ.2 (n + 1) (shiftC1 B) (by simp only [lookupCtor_cons_ctor_succ, h]; rfl)
    rw [← hξ] at h'; simpa only [evalKind_shiftC1, consVal_succ] using h'
private def CtxHeadSound (M : PolysetModel.{u}) : Ctx → Prop
  | [] => True
  | (.term, U) :: Γ' => ∀ ξ ρ, ModelsCtx M Γ' ξ ρ → (evalCtor M U ξ ρ).Mem M.polysets .star
  | (.ctor, A) :: Γ' => ∀ ξ ρ, ModelsCtx M Γ' ξ ρ → (evalKind M A ξ ρ).WellFormed M.polysets
private theorem HasType.soundness_aux {Γ E T} (h : HasType Γ E T) (M : PolysetModel.{u}) :
    CtxHeadSound M Γ ∧ (∀ ξ ρ, ModelsCtx M Γ ξ ρ →
      (T = .box → (evalKind M E ξ ρ).WellFormed M.polysets) ∧
      (HasType Γ T .box → (evalCtor M E ξ ρ).Mem M.polysets (evalKind M T ξ ρ)) ∧
      (HasType Γ T .star → evalTerm M E ρ ∈ (evalCtor M T ξ ρ).toSet)) := by induction h with
  | ax =>
    exact ⟨trivial, fun _ _ _ ↦ ⟨fun _ ↦ by simp only [evalKind_star, KindVal.wellFormed_star],
      fun hb ↦ absurd hb not_hasType_box, fun hb ↦ absurd hb not_hasType_box⟩⟩
  | @varTerm _ U hU ihU => exact ⟨fun ξ ρ hΓ ↦ (ihU.2 ξ ρ hΓ).2.1 hU.wfCtx.hasType_star,
      fun ξ ρ hΓ ↦ ⟨fun hE ↦ absurd (eq_box_of_ren hE ▸ hU) not_hasType_box,
       fun hb ↦ (not_box_and_star hb (.weakTerm hU hU)).elim,
       fun _ ↦ by rw [evalTerm_tvar]; exact (hΓ.1 0 (shiftT1 U) rfl).2⟩⟩
  | @varCtor _ A hA ihA => exact ⟨fun ξ ρ hΓ ↦ (ihA.2 ξ ρ hΓ).1 rfl, fun ξ ρ hΓ ↦
      ⟨fun hE ↦ absurd (eq_box_of_ren hE ▸ hA) not_hasType_box,
       fun _ ↦ by rw [evalCtor_cvar]; exact (hΓ.2 0 (shiftC1 A) rfl).2,
       fun hs ↦ (not_box_and_star (.weakCtor hA hA) hs).elim⟩⟩
  | @weakTerm _ _ _ W hN hW ihN ihW =>
    refine ⟨fun ξ ρ hΓ ↦ (ihW.2 ξ ρ hΓ).2.1 hW.wfCtx.hasType_star, fun ξ ρ hΓ ↦ ?_⟩
    rcases ihN.2 ξ _ hΓ.uncons_term with ⟨hk, hc, ht⟩; rw [← consVal_head_tail ρ]
    exact ⟨fun hE ↦ by simpa using hk (eq_box_of_ren hE),
      fun hb ↦ by simpa using hc (hN.of_shiftT1_sort isSort_box hW hb),
      fun hs ↦ by simpa using ht (hN.of_shiftT1_sort isSort_star hW hs)⟩
  | @weakCtor _ _ _ A hN hA ihN ihA =>
    refine ⟨fun ξ ρ hΓ ↦ (ihA.2 ξ ρ hΓ).1 rfl, fun ξ ρ hΓ ↦ ?_⟩
    rcases ihN.2 _ ρ hΓ.uncons_ctor with ⟨hk, hc, ht⟩; rw [← consVal_head_tail ξ]
    exact ⟨fun hE ↦ by simpa using hk (eq_box_of_ren hE),
      fun hb ↦ by simpa using hc (hN.of_shiftC1_sort isSort_box hA hb),
      fun hs ↦ by simpa using ht (hN.of_shiftC1_sort isSort_star hA hs)⟩
  | conv hN hU _ hconv ihN _ =>
    refine ⟨ihN.1, fun ξ ρ hΓ ↦ ⟨(fun hE ↦ absurd (hE ▸ hU) not_hasType_box), fun hb ↦ ?_,
      fun hs ↦ ?_⟩⟩
    · have hT := hN.type_sort_of_conv isSort_box hb hconv
      rw [← HasType.evalKind_eq_of_betaConv M hT hb hconv ξ ρ]; exact (ihN.2 ξ ρ hΓ).2.1 hT
    · have hT := hN.type_sort_of_conv isSort_star hs hconv
      rw [← HasType.evalCtor_eq_of_betaConv M hT hT.wfCtx.hasType_star hs hs.wfCtx.hasType_star
        hconv ξ ρ]; exact (ihN.2 ξ ρ hΓ).2.2 hT
  | piTT hU hT ihU ihT =>
    refine ⟨ihU.1, fun ξ ρ hΓ ↦ ⟨(by rintro ⟨⟩), fun _ ↦ ?_,
      fun hs ↦ absurd hs.inv_star not_betaConv_star_box⟩⟩
    have hUm := (ihU.2 ξ ρ hΓ).2.1 hU.wfCtx.hasType_star
    simp only [evalCtor_pi_term, evalKind_star, ConstructorVal.mem_polyset_star_iff]
    exact M.polysets.depProd_mem (ConstructorVal.toSet_mem_of_mem_star hUm) fun t ht ↦
      ConstructorVal.toSet_mem_of_mem_star
        ((ihT.2 ξ (consVal t ρ) (hΓ.consTerm hUm ht)).2.1 hT.wfCtx.hasType_star)
  | piTK hU _ ihU ihB =>
    refine ⟨ihU.1, fun ξ ρ hΓ ↦ ⟨fun _ ↦ ?_,
      fun hb ↦ absurd hb not_hasType_box, fun hb ↦ absurd hb not_hasType_box⟩⟩
    have hUm := (ihU.2 ξ ρ hΓ).2.1 hU.wfCtx.hasType_star
    simp only [evalKind_pi_term, KindVal.wellFormed_pi]; exact ⟨ConstructorVal.toSet_mem_of_mem_star
      hUm, fun t ht ↦ (ihB.2 ξ (consVal t ρ) (hΓ.consTerm hUm ht)).1 rfl⟩
  | piCT _ hT ihA ihT =>
    refine ⟨ihA.1, fun ξ ρ hΓ ↦ ⟨(by rintro ⟨⟩), fun _ ↦ ?_,
      fun hs ↦ absurd hs.inv_star not_betaConv_star_box⟩⟩
    simp only [evalCtor_pi_ctor, evalKind_star, ConstructorVal.mem_polyset_star_iff]
    exact M.polysets.iInter_mem fun c ↦ M.polysets.iInter_mem fun hc ↦
      ConstructorVal.toSet_mem_of_mem_star
        ((ihT.2 (consVal c ξ) ρ (hΓ.consCtor ((ihA.2 ξ ρ hΓ).1 rfl) hc)).2.1 hT.wfCtx.hasType_star)
  | lamTerm _ _ _ ihPi ihb =>
    refine ⟨ihPi.1, fun ξ ρ hΓ ↦ ⟨(by rintro ⟨⟩), fun hb ↦ ?_, fun hs ↦ ?_⟩⟩
    · simp only [evalCtor_lam_term, evalKind_pi_term, ConstructorVal.mem_lam_pi_iff]
      exact fun t ht ↦ (ihb.2 ξ (consVal t ρ) (hΓ.consTerm (ihb.1 ξ ρ hΓ) ht)).2.1
        hb.inv_pi_kind.2.2
    · simp only [evalCtor_pi_term, ConstructorVal.toSet_polyset,
        CombinatoryAlgebra.mem_depProd_iff]; intro t ht; rw [evalTerm_lam_term_mul]
      exact (ihb.2 ξ (consVal t ρ) (hΓ.consTerm (ihb.1 ξ ρ hΓ) ht)).2.2
        (hs.inv_pi_term_of_box hs.wfCtx.hasType_star).2
  | lamCtor _ _ _ ihPi ihb =>
    refine ⟨ihPi.1, fun ξ ρ hΓ ↦ ⟨(by rintro ⟨⟩), fun hb ↦ (by cases hb.inv_pi_kind.1),
      fun hs ↦ ?_⟩⟩
    simp only [evalCtor_pi_ctor, ConstructorVal.toSet_polyset, Set.mem_iInter]; intro c hc
    rw [evalTerm_lam_ctor]
    exact (ihb.2 (consVal c ξ) ρ (hΓ.consCtor (ihb.1 ξ ρ hΓ) hc)).2.2 hs.inv_pi_ctor.2.1
  | appTerm hf ha ihf iha =>
    refine ⟨ihf.1, fun ξ ρ hΓ ↦ ⟨fun hE ↦ absurd hE (not_app_eq_box (.appTerm hf ha)),
      fun hb ↦ ?_, fun hs ↦ ?_⟩⟩
    · rcases hf.appTerm_of_conv_sort isSort_box ha hb (.refl _) with ⟨hPi, hU, hB⟩
      rw [evalCtor_app, evalKind_substT0 M (ha.headClass_term hU) hB.isKindForm]
      exact ConstructorVal.app_mem_of_mem_pi ((ihf.2 ξ ρ hΓ).2.1 hPi) ((iha.2 ξ ρ hΓ).2.2 hU)
    · rcases hf.appTerm_of_conv_sort isSort_star ha hs (.refl _) with ⟨hPi, hU, hB⟩
      have hfm := (ihf.2 ξ ρ hΓ).2.2 hPi
      simp only [evalCtor_pi_term, ConstructorVal.toSet_polyset,
        CombinatoryAlgebra.mem_depProd_iff] at hfm
      rw [evalTerm_app_of_term M (ha.headClass_term hU),
        evalCtor_substT0 M (ha.headClass_term hU) (hB.isCtorForm hB.wfCtx.hasType_star)]
      exact hfm _ ((iha.2 ξ ρ hΓ).2.2 hU)
  | appCtor hf hP ihf ihP =>
    rcases hf.appCtor_inv_types hP with ⟨hPi, hU, hB, hsub⟩
    refine ⟨ihf.1, fun ξ ρ hΓ ↦ ⟨fun hE ↦ absurd hE (not_app_eq_box (.appCtor hf hP)),
      fun hb ↦ (not_box_and_star hb hsub).elim, fun _ ↦ ?_⟩⟩
    have hfm := (ihf.2 ξ ρ hΓ).2.2 hPi
    simp only [evalCtor_pi_ctor, ConstructorVal.toSet_polyset, Set.mem_iInter] at hfm
    rw [evalTerm_app_of_ctor M (hP.headClass_ctor hU),
      evalCtor_substC0 M (hP.headClass_ctor hU) (hB.isCtorForm hB.wfCtx.hasType_star)]
    exact hfm _ ((ihP.2 ξ ρ hΓ).2.1 hU)

theorem HasType.soundness_kind {Γ A} (hA : HasType Γ A .box) (M : PolysetModel.{u}) {ξ ρ}
    (hΓ : ModelsCtx M Γ ξ ρ) : (evalKind M A ξ ρ).WellFormed M.polysets :=
  ((hA.soundness_aux M).2 ξ ρ hΓ).1 rfl
theorem HasType.soundness_ctor {Γ P A} (hP : HasType Γ P A) (hA : HasType Γ A .box)
    (M : PolysetModel.{u}) {ξ ρ} (hΓ : ModelsCtx M Γ ξ ρ) :
    (evalCtor M P ξ ρ).Mem M.polysets (evalKind M A ξ ρ) := ((hP.soundness_aux M).2 ξ ρ hΓ).2.1 hA
theorem HasType.soundness_type {Γ σ} (hσ : HasType Γ σ .star) (M : PolysetModel.{u}) {ξ ρ}
    (hΓ : ModelsCtx M Γ ξ ρ) : (evalCtor M σ ξ ρ).toSet ∈ M.polysets ∧
      evalCtor M σ ξ ρ = .polyset (evalCtor M σ ξ ρ).toSet := by
  have hmem := hσ.soundness_ctor hσ.wfCtx.hasType_star M hΓ; rw [evalKind_star] at hmem
  exact ⟨ConstructorVal.toSet_mem_of_mem_star hmem,
    (ConstructorVal.polyset_toSet_of_mem_star hmem).symm⟩
theorem HasType.soundness_term {Γ t σ} (ht : HasType Γ t σ) (hσ : HasType Γ σ .star)
    (M : PolysetModel.{u}) {ξ ρ} (hΓ : ModelsCtx M Γ ξ ρ) :
    evalTerm M t ρ ∈ (evalCtor M σ ξ ρ).toSet := ((ht.soundness_aux M).2 ξ ρ hΓ).2.2 hσ

/-- Semantic truth $\Gamma \models^{\mathcal{M}} E : T$ in a fixed polyset model `M`. -/
def ModelsIn (M : PolysetModel.{u}) (Γ : Ctx) (E T : PTerm) : Prop :=
  (HasType Γ T .star ∧ ∀ ξ ρ, ModelsCtx M Γ ξ ρ → evalTerm M E ρ ∈ (evalCtor M T ξ ρ).toSet) ∨
  (HasType Γ T .box ∧ ∀ ξ ρ, ModelsCtx M Γ ξ ρ →
    (evalCtor M E ξ ρ).Mem M.polysets (evalKind M T ξ ρ))
theorem modelsIn_def (M : PolysetModel.{u}) (Γ E T) : ModelsIn M Γ E T =
    ((HasType Γ T .star ∧ ∀ ξ ρ, ModelsCtx M Γ ξ ρ → evalTerm M E ρ ∈ (evalCtor M T ξ ρ).toSet) ∨
     (HasType Γ T .box ∧ ∀ ξ ρ, ModelsCtx M Γ ξ ρ →
        (evalCtor M E ξ ρ).Mem M.polysets (evalKind M T ξ ρ))) := by rfl
/-- Universal semantic truth $\Gamma \models E : T$ across all polyset models in universe `u`. -/
def Models (Γ : Ctx) (E T : PTerm) : Prop := ∀ M : PolysetModel.{u}, ModelsIn M Γ E T
theorem models_def (Γ E T) : Models.{u} Γ E T = ∀ M : PolysetModel.{u}, ModelsIn M Γ E T := by rfl
theorem HasType.soundness_in {Γ E T} (h : HasType Γ E T) (hT : T ≠ .box) (M : PolysetModel.{u}) :
    ModelsIn M Γ E T := by
  rcases h.type_correct with rfl | ⟨_, rfl | rfl, hTs⟩
  · exact absurd rfl hT
  · exact Or.inl ⟨hTs, fun _ _ hΓ ↦ h.soundness_term hTs M hΓ⟩
  · exact Or.inr ⟨hTs, fun _ _ hΓ ↦ h.soundness_ctor hTs M hΓ⟩
/-- **Theorem 3.8 (Soundness of $\lambda P2$)**: if `Γ ⊢ E : T` (`T ≠ □`),
then `Γ ⊨ E : T` holds across all polyset models (`SBpaper.tex`, lines 1176–1180). -/
theorem HasType.soundness {Γ E T} (h : HasType Γ E T) (hT : T ≠ .box) : Models.{u} Γ E T :=
  fun M ↦ h.soundness_in hT M
theorem not_exists_hasType_of_evalType_eq_empty {Γ σ} (hσ : HasType Γ σ .star)
    (M : PolysetModel.{u}) {ξ ρ} (hΓ : ModelsCtx M Γ ξ ρ) (hempty : evalType M σ ξ ρ = ∅) :
    ¬ ∃ t : PTerm, HasType Γ t σ := by
  rintro ⟨t, ht⟩; have h := ht.soundness_term hσ M hΓ; rw [← evalType_def, hempty] at h; exact h
end LambdaP2
end Papers.arxiv_2603_04014
