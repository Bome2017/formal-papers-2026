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

public import Papers.arxiv_2603_04014.ExtConfluence

/-!
# Typing Rules, Renaming, and Substitution for Extensions of $\lambda P2$

This module formalizes the configurable typing rules, context well-formedness, transfer from
verbatim conversion (`ExactExtConv`) to left-linear conversion (`ExtConv`), and simultaneous
renaming and substitution admissibility for $\lambda P2$ extended with identity types,
$\mathsf{UIP}$, and $\Sigma$-types under standard Lean axioms, following Herman Geuvers,
*Non-Derivability Results in Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1;
EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.ExtConfig`, `LambdaP2Ext.extArr`, `LambdaP2Ext.uipType`, `LambdaP2Ext.funExtType`:
  extension configuration and types of $\mathsf{UIP}$ and $\mathsf{FunExt}$.
* `LambdaP2Ext.ExtCtx`, `LambdaP2Ext.lookupVar`, `LambdaP2Ext.ConvRel`, `LambdaP2Ext.WfCtx`,
  `LambdaP2Ext.HasType`: typing contexts and configurable deduction rules.
* `LambdaP2Ext.WfCtx.of_exactConv`, `LambdaP2Ext.HasType.of_exactConv`, `LambdaP2Ext.HasType.ren`,
  `LambdaP2Ext.HasType.subst`, `LambdaP2Ext.HasType.substT0`, `LambdaP2Ext.HasType.substC0`,
  `LambdaP2Ext.hasType_uipType`: conversion transfer, renaming, substitution, and well-typedness of
  $\mathsf{UIP}$.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 2.1, `\label{def.extensions}`: `LambdaP2Ext.ExtConfig`,
  `LambdaP2Ext.uipType`, `LambdaP2Ext.funExtType`, `LambdaP2Ext.HasType`, `LambdaP2Ext.WfCtx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

section Typing

/-- Feature configuration selecting which extensions of $\lambda P2$ are enabled. -/
structure ExtConfig where
  /-- Whether intensional identity types (`idTy`, `refl`, `jElim`) are enabled. -/
  hasId : Bool
  /-- Whether strong dependent sum types (`sigma`, `pair`, `fst`, `snd`) are enabled. -/
  hasSigma : Bool
  /-- Whether the Uniqueness of Identity Proofs constant (`uipAx`) is enabled. -/
  hasUIP : Bool
  deriving DecidableEq, Repr

/-- Non-dependent function space $A \to B$ abbreviating $\Pi x : A.\, \mathsf{shiftT1}\, B$. -/
def extArr (A B : ExtTerm) : ExtTerm := .pi .term A (shiftT1 B)
/-- Definitional expansion of `extArr`. -/
theorem extArr_def (A B : ExtTerm) : extArr A B = .pi .term A (shiftT1 B) := rfl

/-- Closed type of Uniqueness of Identity Proofs ($\mathsf{UIP}$) from Definition `def.extensions`:
$\Pi \alpha : \star.\, \Pi x, y : \alpha.\, \Pi p, q : x =^\alpha y.\, p =^{x =^\alpha y} q$. -/
def uipType : ExtTerm :=
  .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (.cvar 0)
    (.pi .term (.idTy (.cvar 0) (.tvar 1) (.tvar 0))
      (.pi .term (.idTy (.cvar 0) (.tvar 2) (.tvar 1))
        (.idTy (.idTy (.cvar 0) (.tvar 3) (.tvar 2)) (.tvar 1) (.tvar 0))))))

/-- Definitional expansion of `uipType`. -/
theorem uipType_def : uipType =
    .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (.cvar 0)
      (.pi .term (.idTy (.cvar 0) (.tvar 1) (.tvar 0))
        (.pi .term (.idTy (.cvar 0) (.tvar 2) (.tvar 1))
          (.idTy (.idTy (.cvar 0) (.tvar 3) (.tvar 2)) (.tvar 1) (.tvar 0)))))) := rfl

@[simp, grind =] theorem ren_uipType (rt rc : ℕ → ℕ) : ren rt rc uipType = uipType := rfl
@[simp, grind =] theorem subst_uipType (st sc : ℕ → ExtTerm) :
    subst st sc uipType = uipType := rfl

/-- Function extensionality type for $\Pi x : \sigma.\, \tau$ from Definition `def.extensions`:
$\Pi f, g : (\Pi x : \sigma.\, \tau).\, (\Pi x : \sigma.\, f\,x =^\tau g\,x) \to
f =^{\Pi x : \sigma.\, \tau} g$, where $\tau$ binds `tvar 0` of type $\sigma$. -/
def funExtType (σ τ : ExtTerm) : ExtTerm :=
  let piTy := ExtTerm.pi .term σ τ
  .pi .term piTy (.pi .term (shiftT1 piTy)
    (extArr (.pi .term (shiftT1 (shiftT1 σ))
        (.idTy (ren (liftRen (Nat.succ ∘ Nat.succ)) id τ)
          (.app (.tvar 2) (.tvar 0)) (.app (.tvar 1) (.tvar 0))))
      (.idTy (shiftT1 (shiftT1 piTy)) (.tvar 1) (.tvar 0))))

/-- Definitional expansion of `funExtType`. -/
theorem funExtType_def (σ τ : ExtTerm) : funExtType σ τ =
    .pi .term (.pi .term σ τ) (.pi .term (shiftT1 (.pi .term σ τ))
      (extArr (.pi .term (shiftT1 (shiftT1 σ))
          (.idTy (ren (liftRen (Nat.succ ∘ Nat.succ)) id τ)
            (.app (.tvar 2) (.tvar 0)) (.app (.tvar 1) (.tvar 0))))
        (.idTy (shiftT1 (shiftT1 (.pi .term σ τ))) (.tvar 1) (.tvar 0)))) := rfl

/-- Typing contexts as snoc-style lists of `(VarSort, ExtTerm)` declarations (head = newest). -/
abbrev ExtCtx := List (VarSort × ExtTerm)

/-- Sort-indexed de Bruijn lookup in an `ExtCtx`, shifting types across skipped binders. -/
def lookupVar : VarSort → ExtCtx → ℕ → Option ExtTerm
  | _, [], _ => none
  | .term, (.term, T) :: _, 0 => some (shiftT1 T)
  | .term, (.term, _) :: Γ, n + 1 => (lookupVar .term Γ n).map shiftT1
  | .term, (.ctor, _) :: Γ, n => (lookupVar .term Γ n).map shiftC1
  | .ctor, (.ctor, K) :: _, 0 => some (shiftC1 K)
  | .ctor, (.ctor, _) :: Γ, n + 1 => (lookupVar .ctor Γ n).map shiftC1
  | .ctor, (.term, _) :: Γ, n => (lookupVar .ctor Γ n).map shiftT1

/-- Definitional expansion of `lookupVar`. -/
theorem lookupVar_def (s : VarSort) (Γ : ExtCtx) (n : ℕ) :
    lookupVar s Γ n = match s, Γ, n with
      | _, [], _ => none
      | .term, (.term, T) :: _, 0 => some (shiftT1 T)
      | .term, (.term, _) :: Γ', k + 1 => (lookupVar .term Γ' k).map shiftT1
      | .term, (.ctor, _) :: Γ', k => (lookupVar .term Γ' k).map shiftC1
      | .ctor, (.ctor, K) :: _, 0 => some (shiftC1 K)
      | .ctor, (.ctor, _) :: Γ', k + 1 => (lookupVar .ctor Γ' k).map shiftC1
      | .ctor, (.term, _) :: Γ', k => (lookupVar .ctor Γ' k).map shiftT1 := by
  cases s <;> cases Γ with
  | nil => rfl
  | cons hd _ => rcases hd with ⟨⟨⟩, _⟩ <;> cases n <;> rfl

@[simp, grind =] theorem lookupVar_nil (s : VarSort) (n : ℕ) : lookupVar s [] n = none := rfl
@[simp, grind =] theorem lookupVar_term_cons_term_zero (T : ExtTerm) (Γ : ExtCtx) :
    lookupVar .term ((.term, T) :: Γ) 0 = some (shiftT1 T) := rfl
@[simp, grind =] theorem lookupVar_term_cons_term_succ (T : ExtTerm) (Γ : ExtCtx) (n : ℕ) :
    lookupVar .term ((.term, T) :: Γ) (n + 1) = (lookupVar .term Γ n).map shiftT1 := rfl
@[simp, grind =] theorem lookupVar_term_cons_ctor (K : ExtTerm) (Γ : ExtCtx) (n : ℕ) :
    lookupVar .term ((.ctor, K) :: Γ) n = (lookupVar .term Γ n).map shiftC1 := rfl
@[simp, grind =] theorem lookupVar_ctor_cons_ctor_zero (K : ExtTerm) (Γ : ExtCtx) :
    lookupVar .ctor ((.ctor, K) :: Γ) 0 = some (shiftC1 K) := rfl
@[simp, grind =] theorem lookupVar_ctor_cons_ctor_succ (K : ExtTerm) (Γ : ExtCtx) (n : ℕ) :
    lookupVar .ctor ((.ctor, K) :: Γ) (n + 1) = (lookupVar .ctor Γ n).map shiftC1 := rfl
@[simp, grind =] theorem lookupVar_ctor_cons_term (T : ExtTerm) (Γ : ExtCtx) (n : ℕ) :
    lookupVar .ctor ((.term, T) :: Γ) n = (lookupVar .ctor Γ n).map shiftT1 := rfl

/-- Conversion relation selected by `exactConv`: `ExactExtConv` if `true`, `ExtConv` if `false`. -/
def ConvRel (exactConv : Bool) : ExtTerm → ExtTerm → Prop :=
  if exactConv then ExactExtConv else ExtConv
/-- Definitional expansion of `ConvRel`. -/
theorem convRel_def (exactConv : Bool) :
    ConvRel exactConv = if exactConv then ExactExtConv else ExtConv := rfl

@[simp, grind =] theorem convRel_true : ConvRel true = ExactExtConv := rfl
@[simp, grind =] theorem convRel_false : ConvRel false = ExtConv := rfl

mutual
  /-- Well-formedness of typing contexts under configuration `cfg` and conversion mode
  `exactConv`. -/
  inductive WfCtx (cfg : ExtConfig) (exactConv : Bool) : ExtCtx → Prop where
    | nil : WfCtx cfg exactConv []
    | consTerm {Γ : ExtCtx} {T : ExtTerm} :
        WfCtx cfg exactConv Γ → HasType cfg exactConv Γ T .star →
        WfCtx cfg exactConv ((.term, T) :: Γ)
    | consCtor {Γ : ExtCtx} {K : ExtTerm} :
        WfCtx cfg exactConv Γ → HasType cfg exactConv Γ K .box →
        WfCtx cfg exactConv ((.ctor, K) :: Γ)

  /-- Configurable typing judgement $\Gamma \vdash M : T$ for $\lambda P2$ and its extensions
  with identity types, $\mathsf{UIP}$, and $\Sigma$-types (Definition `def.extensions`). -/
  inductive HasType (cfg : ExtConfig) (exactConv : Bool) : ExtCtx → ExtTerm → ExtTerm → Prop where
    | ax {Γ : ExtCtx} : WfCtx cfg exactConv Γ → HasType cfg exactConv Γ .star .box
    | varTerm {Γ : ExtCtx} {n : ℕ} {T : ExtTerm} :
        WfCtx cfg exactConv Γ → lookupVar .term Γ n = some T → HasType cfg exactConv Γ (.tvar n) T
    | varCtor {Γ : ExtCtx} {n : ℕ} {K : ExtTerm} :
        WfCtx cfg exactConv Γ → lookupVar .ctor Γ n = some K → HasType cfg exactConv Γ (.cvar n) K
    | piTT {Γ : ExtCtx} {U B : ExtTerm} : HasType cfg exactConv Γ U .star →
        HasType cfg exactConv ((.term, U) :: Γ) B .star →
        HasType cfg exactConv Γ (.pi .term U B) .star
    | piTK {Γ : ExtCtx} {U B : ExtTerm} : HasType cfg exactConv Γ U .star →
        HasType cfg exactConv ((.term, U) :: Γ) B .box →
        HasType cfg exactConv Γ (.pi .term U B) .box
    | piCT {Γ : ExtCtx} {K B : ExtTerm} : HasType cfg exactConv Γ K .box →
        HasType cfg exactConv ((.ctor, K) :: Γ) B .star →
        HasType cfg exactConv Γ (.pi .ctor K B) .star
    | lamTerm {Γ : ExtCtx} {U b T s : ExtTerm} : (s = .star ∨ s = .box) →
        HasType cfg exactConv Γ (.pi .term U T) s →
        HasType cfg exactConv ((.term, U) :: Γ) b T →
        HasType cfg exactConv Γ (.lam .term U b) (.pi .term U T)
    | lamCtor {Γ : ExtCtx} {K b T : ExtTerm} :
        HasType cfg exactConv Γ (.pi .ctor K T) .star →
        HasType cfg exactConv ((.ctor, K) :: Γ) b T →
        HasType cfg exactConv Γ (.lam .ctor K b) (.pi .ctor K T)
    | appTerm {Γ : ExtCtx} {f a U T : ExtTerm} :
        HasType cfg exactConv Γ f (.pi .term U T) → HasType cfg exactConv Γ a U →
        HasType cfg exactConv Γ (.app f a) (substT0 a T)
    | appCtor {Γ : ExtCtx} {f P K T : ExtTerm} :
        HasType cfg exactConv Γ f (.pi .ctor K T) → HasType cfg exactConv Γ P K →
        HasType cfg exactConv Γ (.app f P) (substC0 P T)
    | conv {Γ : ExtCtx} {M T U s : ExtTerm} : (s = .star ∨ s = .box) →
        HasType cfg exactConv Γ M T → HasType cfg exactConv Γ U s → ConvRel exactConv T U →
        HasType cfg exactConv Γ M U
    | idForm {Γ : ExtCtx} {σ a b : ExtTerm} : cfg.hasId = true →
        HasType cfg exactConv Γ σ .star → HasType cfg exactConv Γ a σ →
        HasType cfg exactConv Γ b σ → HasType cfg exactConv Γ (.idTy σ a b) .star
    | reflIntro {Γ : ExtCtx} {σ a : ExtTerm} : cfg.hasId = true →
        HasType cfg exactConv Γ σ .star → HasType cfg exactConv Γ a σ →
        HasType cfg exactConv Γ .refl (.idTy σ a a)
    | jRule {Γ : ExtCtx} {σ a b q τ c : ExtTerm} : cfg.hasId = true →
        HasType cfg exactConv Γ σ .star → HasType cfg exactConv Γ a σ →
        HasType cfg exactConv Γ b σ → HasType cfg exactConv Γ q (.idTy σ a b) →
        HasType cfg exactConv
          ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
            (.term, shiftT1 σ) :: (.term, σ) :: Γ) τ .star →
        HasType cfg exactConv Γ c (.pi .term σ (substJRefl τ)) →
        HasType cfg exactConv Γ (.jElim c a b q) (substJ a b q τ)
    | uipIntro {Γ : ExtCtx} : cfg.hasId = true → cfg.hasUIP = true →
        WfCtx cfg exactConv Γ → HasType cfg exactConv Γ .uipAx uipType
    | sigmaForm {Γ : ExtCtx} {σ τ : ExtTerm} : cfg.hasSigma = true →
        HasType cfg exactConv Γ σ .star → HasType cfg exactConv ((.term, σ) :: Γ) τ .star →
        HasType cfg exactConv Γ (.sigma σ τ) .star
    | pairIntro {Γ : ExtCtx} {σ τ a b : ExtTerm} : cfg.hasSigma = true →
        HasType cfg exactConv Γ (.sigma σ τ) .star → HasType cfg exactConv Γ a σ →
        HasType cfg exactConv Γ b (substT0 a τ) → HasType cfg exactConv Γ (.pair a b) (.sigma σ τ)
    | fstElim {Γ : ExtCtx} {p σ τ : ExtTerm} : cfg.hasSigma = true →
        HasType cfg exactConv Γ p (.sigma σ τ) → HasType cfg exactConv Γ (.fst p) σ
    | sndElim {Γ : ExtCtx} {p σ τ : ExtTerm} : cfg.hasSigma = true →
        HasType cfg exactConv Γ p (.sigma σ τ) →
        HasType cfg exactConv Γ (.snd p) (substT0 (.fst p) τ)
end

/-- Every typing derivation produces a well-formed context. -/
theorem HasType.wfCtx {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg exactConv Γ M T) : WfCtx cfg exactConv Γ :=
  @HasType.rec cfg exactConv (fun Γ _ ↦ WfCtx cfg exactConv Γ) (fun Γ _ _ _ ↦ WfCtx cfg exactConv Γ)
    .nil (fun hwf hT _ _ ↦ .consTerm hwf hT) (fun hwf hK _ _ ↦ .consCtor hwf hK)
    (fun hwf _ ↦ hwf) (fun hwf _ _ ↦ hwf) (fun hwf _ _ ↦ hwf)
    (fun _ _ ih _ ↦ ih) (fun _ _ ih _ ↦ ih) (fun _ _ ih _ ↦ ih)
    (fun _ _ _ ih _ ↦ ih) (fun _ _ ih _ ↦ ih) (fun _ _ ih _ ↦ ih) (fun _ _ ih _ ↦ ih)
    (fun _ _ _ _ ih _ ↦ ih) (fun _ _ _ _ ih _ _ ↦ ih) (fun _ _ _ ih _ ↦ ih)
    (fun _ _ _ _ _ _ _ ih _ _ _ _ _ ↦ ih) (fun _ _ hwf _ ↦ hwf)
    (fun _ _ _ ih _ ↦ ih) (fun _ _ _ _ ih _ _ ↦ ih) (fun _ _ ih ↦ ih) (fun _ _ ih ↦ ih) _ _ _ h

/-- Context well-formedness transfers from `ExactExtConv` (`true`) to `ExtConv` (`false`). -/
theorem WfCtx.of_exactConv {cfg : ExtConfig} {Γ : ExtCtx} (h : WfCtx cfg true Γ) :
    WfCtx cfg false Γ :=
  @WfCtx.rec cfg true (fun Γ _ ↦ WfCtx cfg false Γ) (fun Γ M T _ ↦ HasType cfg false Γ M T)
    .nil (fun _ _ ihwf ihT ↦ .consTerm ihwf ihT) (fun _ _ ihwf ihK ↦ .consCtor ihwf ihK)
    (fun _ ih ↦ .ax ih) (fun _ hl ih ↦ .varTerm ih hl) (fun _ hl ih ↦ .varCtor ih hl)
    (fun _ _ ↦ .piTT) (fun _ _ ↦ .piTK) (fun _ _ ↦ .piCT)
    (fun hs _ _ ↦ .lamTerm hs) (fun _ _ ↦ .lamCtor) (fun _ _ ↦ .appTerm) (fun _ _ ↦ .appCtor)
    (fun hs _ _ hc ihM ihU ↦ .conv hs ihM ihU hc.toExtConv)
    (fun hid _ _ _ ↦ .idForm hid) (fun hid _ _ ↦ .reflIntro hid)
    (fun hid _ _ _ _ _ _ ↦ .jRule hid) (fun hid hu _ ↦ .uipIntro hid hu)
    (fun hsig _ _ ↦ .sigmaForm hsig) (fun hsig _ _ _ ↦ .pairIntro hsig)
    (fun hsig _ ↦ .fstElim hsig) (fun hsig _ ↦ .sndElim hsig) _ h

/-- Typing derivations transfer from `ExactExtConv` (`true`) to `ExtConv` (`false`). -/
theorem HasType.of_exactConv {cfg : ExtConfig} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg true Γ M T) : HasType cfg false Γ M T :=
  @HasType.rec cfg true (fun Γ _ ↦ WfCtx cfg false Γ) (fun Γ M T _ ↦ HasType cfg false Γ M T)
    .nil (fun _ _ ihwf ihT ↦ .consTerm ihwf ihT) (fun _ _ ihwf ihK ↦ .consCtor ihwf ihK)
    (fun _ ih ↦ .ax ih) (fun _ hl ih ↦ .varTerm ih hl) (fun _ hl ih ↦ .varCtor ih hl)
    (fun _ _ ↦ .piTT) (fun _ _ ↦ .piTK) (fun _ _ ↦ .piCT)
    (fun hs _ _ ↦ .lamTerm hs) (fun _ _ ↦ .lamCtor) (fun _ _ ↦ .appTerm) (fun _ _ ↦ .appCtor)
    (fun hs _ _ hc ihM ihU ↦ .conv hs ihM ihU hc.toExtConv)
    (fun hid _ _ _ ↦ .idForm hid) (fun hid _ _ ↦ .reflIntro hid)
    (fun hid _ _ _ _ _ _ ↦ .jRule hid) (fun hid hu _ ↦ .uipIntro hid hu)
    (fun hsig _ _ ↦ .sigmaForm hsig) (fun hsig _ _ _ ↦ .pairIntro hsig)
    (fun hsig _ ↦ .fstElim hsig) (fun hsig _ ↦ .sndElim hsig) _ _ _ h

/-- Well-typed renaming `(rt, rc)` from context `Γ` into context `Δ`. -/
def RenTyped (rt rc : ℕ → ℕ) (Γ Δ : ExtCtx) : Prop :=
  (∀ n T, lookupVar .term Γ n = some T → lookupVar .term Δ (rt n) = some (ren rt rc T)) ∧
  (∀ n K, lookupVar .ctor Γ n = some K → lookupVar .ctor Δ (rc n) = some (ren rt rc K))

/-- Definitional expansion of `RenTyped`. -/
theorem renTyped_def (rt rc : ℕ → ℕ) (Γ Δ : ExtCtx) :
    RenTyped rt rc Γ Δ =
      ((∀ n T, lookupVar .term Γ n = some T → lookupVar .term Δ (rt n) = some (ren rt rc T)) ∧
       (∀ n K, lookupVar .ctor Γ n = some K → lookupVar .ctor Δ (rc n) = some (ren rt rc K))) := rfl

private theorem renTyped_liftTerm {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (U : ExtTerm) : RenTyped (liftRen rt) rc ((.term, U) :: Γ) ((.term, ren rt rc U) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K hn ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn
      simp only [liftRen_zero, lookupVar, Option.some.injEq, shiftT1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) U
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨T₀, hk, rfl⟩
      simp only [liftRen_succ, lookupVar, h.1 k T₀ hk, Option.map_some, Option.some.injEq,
        shiftT1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) T₀
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨K₀, hk, rfl⟩
    simp only [lookupVar, h.2 n K₀ hk, Option.map_some, Option.some.injEq, shiftT1_def, ren_comp]
    exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K₀

private theorem renTyped_liftCtor {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (K : ExtTerm) : RenTyped rt (liftRen rc) ((.ctor, K) :: Γ) ((.ctor, ren rt rc K) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K' hn ↦ ?_⟩
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨T₀, hk, rfl⟩
    simp only [lookupVar, h.1 n T₀ hk, Option.map_some, Option.some.injEq, shiftC1_def, ren_comp]
    exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) T₀
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn
      simp only [liftRen_zero, lookupVar, Option.some.injEq, shiftC1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨K₀, hk, rfl⟩
      simp only [liftRen_succ, lookupVar, h.2 k K₀ hk, Option.map_some, Option.some.injEq,
        shiftC1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K₀

private theorem renTyped_shiftT1 {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (V : ExtTerm) : RenTyped (Nat.succ ∘ rt) rc Γ ((.term, V) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K hn ↦ ?_⟩
  · simp only [Function.comp_apply, lookupVar, h.1 n T hn, Option.map_some, Option.some.injEq,
      shiftT1_def, ren_comp]; rfl
  · simp only [lookupVar, h.2 n K hn, Option.map_some, Option.some.injEq, shiftT1_def, ren_comp]
    rfl

/-- Typing (`exactConv = false`) is preserved under well-typed simultaneous renaming. -/
theorem HasType.ren {cfg : ExtConfig} {Γ Δ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) {rt rc : ℕ → ℕ}
    (hΔ : WfCtx cfg false Δ) (hr : RenTyped rt rc Γ Δ) :
    HasType cfg false Δ (LambdaP2Ext.ren rt rc M) (LambdaP2Ext.ren rt rc T) := by
  let P (Γ₀ : ExtCtx) : Prop := match Γ₀ with
    | [] => True
    | (.term, U) :: Γ' => ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg false Δ →
        RenTyped rt rc Γ' Δ → HasType cfg false Δ (LambdaP2Ext.ren rt rc U) .star
    | (.ctor, K) :: Γ' => ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg false Δ →
        RenTyped rt rc Γ' Δ → HasType cfg false Δ (LambdaP2Ext.ren rt rc K) .box
  refine (@HasType.rec cfg false (fun Γ₀ _ ↦ P Γ₀)
    (fun Γ₀ M₀ T₀ _ ↦ P Γ₀ ∧ ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg false Δ →
      RenTyped rt rc Γ₀ Δ → HasType cfg false Δ (LambdaP2Ext.ren rt rc M₀)
        (LambdaP2Ext.ren rt rc T₀))
    trivial
    (fun _ _ _ ihT _ _ _ hΔ' hr' ↦ ihT.2 hΔ' hr')
    (fun _ _ _ ihK _ _ _ hΔ' hr' ↦ ihK.2 hΔ' hr')
    (fun _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ .ax hΔ'⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun hΔ' hr' ↦ .varTerm hΔ' (hr'.1 _ _ hl)⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun hΔ' hr' ↦ .varCtor hΔ' (hr'.2 _ _ hl)⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hr' ↦
      let hU' := ihU.2 hΔ' hr'
      .piTT hU' (ihB.2 (.consTerm hΔ' hU') (renTyped_liftTerm hr' _))⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hr' ↦
      let hU' := ihU.2 hΔ' hr'
      .piTK hU' (ihB.2 (.consTerm hΔ' hU') (renTyped_liftTerm hr' _))⟩)
    (fun _ _ ihK ihB ↦ ⟨ihK.1, fun hΔ' hr' ↦
      let hK' := ihK.2 hΔ' hr'
      .piCT hK' (ihB.2 (.consCtor hΔ' hK') (renTyped_liftCtor hr' _))⟩)
    (fun {Γ₀ U b T₀ s} hs _ _ ihPi ihb ↦ ⟨ihPi.1, fun {Δ' rt' rc'} hΔ' hr' ↦ by
      have hs' : LambdaP2Ext.ren rt' rc' s = .star ∨ LambdaP2Ext.ren rt' rc' s = .box := by
        rcases hs with rfl | rfl <;> simp
      exact .lamTerm hs' (ihPi.2 hΔ' hr')
        (ihb.2 (.consTerm hΔ' (ihb.1 hΔ' hr')) (renTyped_liftTerm hr' U))⟩)
    (fun _ _ ihPi ihb ↦ ⟨ihPi.1, fun hΔ' hr' ↦
      .lamCtor (ihPi.2 hΔ' hr') (ihb.2 (.consCtor hΔ' (ihb.1 hΔ' hr')) (renTyped_liftCtor hr' _))⟩)
    (fun _ _ ihf iha ↦ ⟨ihf.1, fun hΔ' hr' ↦ by
      rw [ren_substT0]; exact .appTerm (ihf.2 hΔ' hr') (iha.2 hΔ' hr')⟩)
    (fun _ _ ihf ihP ↦ ⟨ihf.1, fun hΔ' hr' ↦ by
      rw [ren_substC0]; exact .appCtor (ihf.2 hΔ' hr') (ihP.2 hΔ' hr')⟩)
    (fun {Γ₀ M₀ T₀ U s} hs _ _ hc ihM ihU ↦ ⟨ihM.1, fun {Δ' rt' rc'} hΔ' hr' ↦ by
      have hs' : LambdaP2Ext.ren rt' rc' s = .star ∨ LambdaP2Ext.ren rt' rc' s = .box := by
        rcases hs with rfl | rfl <;> simp
      exact .conv hs' (ihM.2 hΔ' hr') (ihU.2 hΔ' hr') (ExtConv.ren hc rt' rc')⟩)
    (fun hid _ _ _ ihσ iha ihb ↦ ⟨ihσ.1, fun hΔ' hr' ↦
      .idForm hid (ihσ.2 hΔ' hr') (iha.2 hΔ' hr') (ihb.2 hΔ' hr')⟩)
    (fun hid _ _ ihσ iha ↦ ⟨ihσ.1, fun hΔ' hr' ↦ .reflIntro hid (ihσ.2 hΔ' hr') (iha.2 hΔ' hr')⟩)
    (fun {Γ₀ σ a b q τ c} hid _ _ _ _ _ _ ihσ iha ihb ihq ihτ ihc ↦
      ⟨ihσ.1, fun {Δ' rt' rc'} hΔ' hr' ↦ by
        have hσ' := ihσ.2 hΔ' hr'
        have hΔ1 := WfCtx.consTerm hΔ' hσ'
        have hσ1 : HasType cfg false ((.term, LambdaP2Ext.ren rt' rc' σ) :: Δ')
            (shiftT1 (LambdaP2Ext.ren rt' rc' σ)) .star := by
          simpa [shiftT1_def, ren_comp] using
            ihσ.2 hΔ1 (renTyped_shiftT1 hr' (LambdaP2Ext.ren rt' rc' σ))
        have hΔ2 := WfCtx.consTerm hΔ1 hσ1
        have hσ2 : HasType cfg false
            ((.term, shiftT1 (LambdaP2Ext.ren rt' rc' σ)) ::
              (.term, LambdaP2Ext.ren rt' rc' σ) :: Δ')
            (shiftT1 (shiftT1 (LambdaP2Ext.ren rt' rc' σ))) .star := by
          simpa [shiftT1_def, ren_comp] using ihσ.2 hΔ2
            (renTyped_shiftT1 (renTyped_shiftT1 hr' (LambdaP2Ext.ren rt' rc' σ))
              (shiftT1 (LambdaP2Ext.ren rt' rc' σ)))
        have hid2 : HasType cfg false _
            (.idTy (shiftT1 (shiftT1 (LambdaP2Ext.ren rt' rc' σ))) (.tvar 1) (.tvar 0)) .star :=
          .idForm hid hσ2 (.varTerm hΔ2 rfl) (.varTerm hΔ2 rfl)
        have hΔ3 := WfCtx.consTerm hΔ2 hid2
        have hEq1 : shiftT1 (LambdaP2Ext.ren rt' rc' σ) =
            LambdaP2Ext.ren (liftRen rt') rc' (shiftT1 σ) := by
          simp only [shiftT1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) σ
        have hr2 : RenTyped (liftRen (liftRen rt')) rc' ((.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, shiftT1 (LambdaP2Ext.ren rt' rc' σ)) ::
              (.term, LambdaP2Ext.ren rt' rc' σ) :: Δ') := by
          rw [hEq1]; exact renTyped_liftTerm (renTyped_liftTerm hr' σ) (shiftT1 σ)
        have hEq2 : ExtTerm.idTy (shiftT1 (shiftT1 (LambdaP2Ext.ren rt' rc' σ))) (.tvar 1) (.tvar 0)
            = LambdaP2Ext.ren (liftRen (liftRen rt')) rc'
                (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) := by
          simp only [ren_idTy, ren_tvar, liftRen_zero, liftRen_succ, shiftT1_def, ren_comp]
          exact congrArg (ExtTerm.idTy · (.tvar 1) (.tvar 0))
            (ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) σ)
        have hr3 : RenTyped (liftRen (liftRen (liftRen rt'))) rc'
            ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, .idTy (shiftT1 (shiftT1 (LambdaP2Ext.ren rt' rc' σ))) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 (LambdaP2Ext.ren rt' rc' σ)) ::
              (.term, LambdaP2Ext.ren rt' rc' σ) :: Δ') := by
          rw [hEq2]; exact renTyped_liftTerm hr2 _
        have hc' : HasType cfg false Δ' (LambdaP2Ext.ren rt' rc' c)
            (.pi .term (LambdaP2Ext.ren rt' rc' σ)
              (substJRefl (LambdaP2Ext.ren (liftRen (liftRen (liftRen rt'))) rc' τ))) := by
          rw [← ren_substJRefl]; exact ihc.2 hΔ' hr'
        rw [ren_substJ]
        exact .jRule hid hσ' (iha.2 hΔ' hr') (ihb.2 hΔ' hr') (ihq.2 hΔ' hr') (ihτ.2 hΔ3 hr3) hc'⟩)
    (fun hid hu _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ by rw [ren_uipType]; exact .uipIntro hid hu hΔ'⟩)
    (fun hsig _ _ ihσ ihτ ↦ ⟨ihσ.1, fun hΔ' hr' ↦
      let hσ' := ihσ.2 hΔ' hr'
      .sigmaForm hsig hσ' (ihτ.2 (.consTerm hΔ' hσ') (renTyped_liftTerm hr' _))⟩)
    (fun hsig _ _ _ ihST iha ihb ↦ ⟨ihST.1, fun hΔ' hr' ↦
      .pairIntro hsig (ihST.2 hΔ' hr') (iha.2 hΔ' hr')
        (by rw [← ren_substT0]; exact ihb.2 hΔ' hr')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hr' ↦ .fstElim hsig (ihp.2 hΔ' hr')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hr' ↦ by
      rw [ren_substT0]; exact .sndElim hsig (ihp.2 hΔ' hr')⟩)
    _ _ _ h).2 hΔ hr

/-- Weakening a typing derivation by a well-formed term-variable declaration. -/
theorem HasType.weakenTerm {cfg : ExtConfig} {Γ : ExtCtx} {M T U : ExtTerm}
    (hM : HasType cfg false Γ M T) (hU : HasType cfg false Γ U .star) :
    HasType cfg false ((.term, U) :: Γ) (shiftT1 M) (shiftT1 T) :=
  hM.ren (.consTerm hM.wfCtx hU)
    ⟨fun n A hn ↦ by simp [hn, shiftT1_def], fun n K hn ↦ by simp [hn, shiftT1_def]⟩

/-- Weakening a typing derivation by a well-formed constructor-variable declaration. -/
theorem HasType.weakenCtor {cfg : ExtConfig} {Γ : ExtCtx} {M T K : ExtTerm}
    (hM : HasType cfg false Γ M T) (hK : HasType cfg false Γ K .box) :
    HasType cfg false ((.ctor, K) :: Γ) (shiftC1 M) (shiftC1 T) :=
  hM.ren (.consCtor hM.wfCtx hK)
    ⟨fun n A hn ↦ by simp [hn, shiftC1_def], fun n B hn ↦ by simp [hn, shiftC1_def]⟩

/-- Well-typed simultaneous substitution `(st, sc)` from context `Γ` into context `Δ`. -/
def SubstTyped (cfg : ExtConfig) (st sc : ℕ → ExtTerm) (Γ Δ : ExtCtx) : Prop :=
  (∀ n T, lookupVar .term Γ n = some T → HasType cfg false Δ (st n) (subst st sc T)) ∧
  (∀ n K, lookupVar .ctor Γ n = some K → HasType cfg false Δ (sc n) (subst st sc K))

/-- Definitional expansion of `SubstTyped`. -/
theorem substTyped_def (cfg : ExtConfig) (st sc : ℕ → ExtTerm) (Γ Δ : ExtCtx) :
    SubstTyped cfg st sc Γ Δ =
      ((∀ n T, lookupVar .term Γ n = some T → HasType cfg false Δ (st n) (subst st sc T)) ∧
       (∀ n K, lookupVar .ctor Γ n = some K → HasType cfg false Δ (sc n) (subst st sc K))) := rfl

private theorem shiftT1_subst_comm (st sc : ℕ → ExtTerm) (M : ExtTerm) :
    shiftT1 (subst st sc M) = subst (liftSubstT st) (shiftT1 ∘ sc) (shiftT1 M) := by
  simp only [shiftT1_def, ren_subst, subst_ren]
  exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) M

private theorem shiftC1_subst_comm (st sc : ℕ → ExtTerm) (M : ExtTerm) :
    shiftC1 (subst st sc M) = subst (shiftC1 ∘ st) (liftSubstC sc) (shiftC1 M) := by
  simp only [shiftC1_def, ren_subst, subst_ren]
  exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) M

private theorem substTyped_liftTerm {cfg : ExtConfig} {st sc : ℕ → ExtTerm} {Γ Δ : ExtCtx}
    (h : SubstTyped cfg st sc Γ Δ) {U : ExtTerm} (hU : HasType cfg false Δ (subst st sc U) .star)
    (hΔ : WfCtx cfg false Δ) :
    SubstTyped cfg (liftSubstT st) (shiftT1 ∘ sc) ((.term, U) :: Γ)
      ((.term, subst st sc U) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K hn ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn
      rw [← shiftT1_subst_comm]; exact .varTerm (.consTerm hΔ hU) rfl
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨T₀, hk, rfl⟩
      rw [← shiftT1_subst_comm]; exact (h.1 k T₀ hk).weakenTerm hU
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨K₀, hk, rfl⟩
    rw [← shiftT1_subst_comm]; exact (h.2 n K₀ hk).weakenTerm hU

private theorem substTyped_liftCtor {cfg : ExtConfig} {st sc : ℕ → ExtTerm} {Γ Δ : ExtCtx}
    (h : SubstTyped cfg st sc Γ Δ) {K : ExtTerm} (hK : HasType cfg false Δ (subst st sc K) .box)
    (hΔ : WfCtx cfg false Δ) :
    SubstTyped cfg (shiftC1 ∘ st) (liftSubstC sc) ((.ctor, K) :: Γ)
      ((.ctor, subst st sc K) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K' hn ↦ ?_⟩
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨T₀, hk, rfl⟩
    rw [← shiftC1_subst_comm]; exact (h.1 n T₀ hk).weakenCtor hK
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn
      rw [← shiftC1_subst_comm]; exact .varCtor (.consCtor hΔ hK) rfl
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨K₀, hk, rfl⟩
      rw [← shiftC1_subst_comm]; exact (h.2 k K₀ hk).weakenCtor hK

/-- Typing (`exactConv = false`) is preserved under well-typed simultaneous substitution. -/
theorem HasType.subst {cfg : ExtConfig} {Γ Δ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) {st sc : ℕ → ExtTerm}
    (hΔ : WfCtx cfg false Δ) (hs : SubstTyped cfg st sc Γ Δ) :
    HasType cfg false Δ (LambdaP2Ext.subst st sc M) (LambdaP2Ext.subst st sc T) := by
  let P (Γ₀ : ExtCtx) : Prop := match Γ₀ with
    | [] => True
    | (.term, U) :: Γ' => ∀ {Δ : ExtCtx} {st sc : ℕ → ExtTerm}, WfCtx cfg false Δ →
        SubstTyped cfg st sc Γ' Δ → HasType cfg false Δ (LambdaP2Ext.subst st sc U) .star
    | (.ctor, K) :: Γ' => ∀ {Δ : ExtCtx} {st sc : ℕ → ExtTerm}, WfCtx cfg false Δ →
        SubstTyped cfg st sc Γ' Δ → HasType cfg false Δ (LambdaP2Ext.subst st sc K) .box
  refine (@HasType.rec cfg false (fun Γ₀ _ ↦ P Γ₀)
    (fun Γ₀ M₀ T₀ _ ↦ P Γ₀ ∧ ∀ {Δ : ExtCtx} {st sc : ℕ → ExtTerm}, WfCtx cfg false Δ →
      SubstTyped cfg st sc Γ₀ Δ → HasType cfg false Δ (LambdaP2Ext.subst st sc M₀)
        (LambdaP2Ext.subst st sc T₀))
    trivial
    (fun _ _ _ ihT _ _ _ hΔ' hs' ↦ ihT.2 hΔ' hs')
    (fun _ _ _ ihK _ _ _ hΔ' hs' ↦ ihK.2 hΔ' hs')
    (fun _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ .ax hΔ'⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun _ hs' ↦ hs'.1 _ _ hl⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun _ hs' ↦ hs'.2 _ _ hl⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hs' ↦
      let hU' := ihU.2 hΔ' hs'
      .piTT hU' (ihB.2 (.consTerm hΔ' hU') (substTyped_liftTerm hs' hU' hΔ'))⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hs' ↦
      let hU' := ihU.2 hΔ' hs'
      .piTK hU' (ihB.2 (.consTerm hΔ' hU') (substTyped_liftTerm hs' hU' hΔ'))⟩)
    (fun _ _ ihK ihB ↦ ⟨ihK.1, fun hΔ' hs' ↦
      let hK' := ihK.2 hΔ' hs'
      .piCT hK' (ihB.2 (.consCtor hΔ' hK') (substTyped_liftCtor hs' hK' hΔ'))⟩)
    (fun {Γ₀ U b T₀ s0} hs0 _ _ ihPi ihb ↦ ⟨ihPi.1, fun {Δ' st' sc'} hΔ' hs' ↦ by
      have hs'' : LambdaP2Ext.subst st' sc' s0 = .star ∨ LambdaP2Ext.subst st' sc' s0 = .box := by
        rcases hs0 with rfl | rfl <;> simp
      have hU' := ihb.1 hΔ' hs'
      exact .lamTerm hs'' (ihPi.2 hΔ' hs')
        (ihb.2 (.consTerm hΔ' hU') (substTyped_liftTerm hs' hU' hΔ'))⟩)
    (fun _ _ ihPi ihb ↦ ⟨ihPi.1, fun hΔ' hs' ↦
      let hK' := ihb.1 hΔ' hs'
      .lamCtor (ihPi.2 hΔ' hs') (ihb.2 (.consCtor hΔ' hK') (substTyped_liftCtor hs' hK' hΔ'))⟩)
    (fun _ _ ihf iha ↦ ⟨ihf.1, fun hΔ' hs' ↦ by
      rw [subst_substT0]; exact .appTerm (ihf.2 hΔ' hs') (iha.2 hΔ' hs')⟩)
    (fun _ _ ihf ihP ↦ ⟨ihf.1, fun hΔ' hs' ↦ by
      rw [subst_substC0]; exact .appCtor (ihf.2 hΔ' hs') (ihP.2 hΔ' hs')⟩)
    (fun {Γ₀ M₀ T₀ U s0} hs0 _ _ hc ihM ihU ↦ ⟨ihM.1, fun {Δ' st' sc'} hΔ' hs' ↦ by
      have hs'' : LambdaP2Ext.subst st' sc' s0 = .star ∨ LambdaP2Ext.subst st' sc' s0 = .box := by
        rcases hs0 with rfl | rfl <;> simp
      exact .conv hs'' (ihM.2 hΔ' hs') (ihU.2 hΔ' hs')
        (ExtConv.subst (fun _ ↦ .refl _) (fun _ ↦ .refl _) hc)⟩)
    (fun hid _ _ _ ihσ iha ihb ↦ ⟨ihσ.1, fun hΔ' hs' ↦
      .idForm hid (ihσ.2 hΔ' hs') (iha.2 hΔ' hs') (ihb.2 hΔ' hs')⟩)
    (fun hid _ _ ihσ iha ↦ ⟨ihσ.1, fun hΔ' hs' ↦ .reflIntro hid (ihσ.2 hΔ' hs') (iha.2 hΔ' hs')⟩)
    (fun {Γ₀ σ a b q τ c} hid _ _ _ _ _ _ ihσ iha ihb ihq ihτ ihc ↦
      ⟨ihσ.1, fun {Δ' st' sc'} hΔ' hs' ↦ by
        have hσ' := ihσ.2 hΔ' hs'
        have hΔ1 := WfCtx.consTerm hΔ' hσ'
        have hs1 := substTyped_liftTerm hs' hσ' hΔ'
        have hσ1 := hσ'.weakenTerm hσ'
        have hΔ2 := WfCtx.consTerm hΔ1 hσ1
        have hEq1 := shiftT1_subst_comm st' sc' σ
        have hs2 : SubstTyped cfg (liftSubstT (liftSubstT st')) (shiftT1 ∘ shiftT1 ∘ sc')
            ((.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, shiftT1 (LambdaP2Ext.subst st' sc' σ)) ::
              (.term, LambdaP2Ext.subst st' sc' σ) :: Δ') := by
          rw [hEq1]; exact substTyped_liftTerm hs1 (hEq1 ▸ hσ1) hΔ1
        have hσ2 := hσ1.weakenTerm hσ1
        have hid2 : HasType cfg false _
            (.idTy (shiftT1 (shiftT1 (LambdaP2Ext.subst st' sc' σ))) (.tvar 1) (.tvar 0)) .star :=
          .idForm hid hσ2 (.varTerm hΔ2 rfl) (.varTerm hΔ2 rfl)
        have hΔ3 := WfCtx.consTerm hΔ2 hid2
        have hEq2 : ExtTerm.idTy (shiftT1 (shiftT1 (LambdaP2Ext.subst st' sc' σ)))
              (.tvar 1) (.tvar 0) =
            LambdaP2Ext.subst (liftSubstT (liftSubstT st')) (shiftT1 ∘ shiftT1 ∘ sc')
              (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) := by
          simp only [subst_idTy, subst_tvar, liftSubstT_zero, liftSubstT_succ, shiftT1_def,
            ren_tvar, ren_subst, subst_ren]
          exact congrArg (ExtTerm.idTy · (.tvar 1) (.tvar 0))
            (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) σ)
        have hs3 : SubstTyped cfg (liftSubstT (liftSubstT (liftSubstT st')))
            (shiftT1 ∘ shiftT1 ∘ shiftT1 ∘ sc')
            ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, .idTy (shiftT1 (shiftT1 (LambdaP2Ext.subst st' sc' σ))) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 (LambdaP2Ext.subst st' sc' σ)) ::
              (.term, LambdaP2Ext.subst st' sc' σ) :: Δ') := by
          rw [hEq2]; exact substTyped_liftTerm hs2 (hEq2 ▸ hid2) hΔ2
        have hc' : HasType cfg false Δ' (LambdaP2Ext.subst st' sc' c)
            (.pi .term (LambdaP2Ext.subst st' sc' σ)
              (substJRefl (LambdaP2Ext.subst (liftSubstT (liftSubstT (liftSubstT st')))
                (shiftT1 ∘ shiftT1 ∘ shiftT1 ∘ sc') τ))) := by
          rw [← subst_substJRefl]; exact ihc.2 hΔ' hs'
        rw [subst_substJ]
        exact .jRule hid hσ' (iha.2 hΔ' hs') (ihb.2 hΔ' hs') (ihq.2 hΔ' hs') (ihτ.2 hΔ3 hs3) hc'⟩)
    (fun hid hu _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ by rw [subst_uipType]; exact .uipIntro hid hu hΔ'⟩)
    (fun hsig _ _ ihσ ihτ ↦ ⟨ihσ.1, fun hΔ' hs' ↦
      let hσ' := ihσ.2 hΔ' hs'
      .sigmaForm hsig hσ' (ihτ.2 (.consTerm hΔ' hσ') (substTyped_liftTerm hs' hσ' hΔ'))⟩)
    (fun hsig _ _ _ ihST iha ihb ↦ ⟨ihST.1, fun hΔ' hs' ↦
      .pairIntro hsig (ihST.2 hΔ' hs') (iha.2 hΔ' hs')
        (by rw [← subst_substT0]; exact ihb.2 hΔ' hs')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hs' ↦ .fstElim hsig (ihp.2 hΔ' hs')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hs' ↦ by
      rw [subst_substT0]; exact .sndElim hsig (ihp.2 hΔ' hs')⟩)
    _ _ _ h).2 hΔ hs

/-- Single term-variable substitution lemma for `HasType`. -/
theorem HasType.substT0 {cfg : ExtConfig} {Γ : ExtCtx} {U b T a : ExtTerm}
    (hb : HasType cfg false ((.term, U) :: Γ) b T) (ha : HasType cfg false Γ a U) :
    HasType cfg false Γ (LambdaP2Ext.substT0 a b) (LambdaP2Ext.substT0 a T) := by
  refine hb.subst ha.wfCtx ⟨fun n A hn ↦ ?_, fun n K hn ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn; simpa [← substT0_def] using ha
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨A₀, hk, rfl⟩
      change HasType cfg false Γ (.tvar k) (LambdaP2Ext.substT0 a (shiftT1 A₀))
      rw [substT0_shiftT1]; exact .varTerm ha.wfCtx hk
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨K₀, hk, rfl⟩
    change HasType cfg false Γ (.cvar n) (LambdaP2Ext.substT0 a (shiftT1 K₀))
    rw [substT0_shiftT1]; exact .varCtor ha.wfCtx hk

/-- Single constructor-variable substitution lemma for `HasType`. -/
theorem HasType.substC0 {cfg : ExtConfig} {Γ : ExtCtx} {K b T P : ExtTerm}
    (hb : HasType cfg false ((.ctor, K) :: Γ) b T) (hP : HasType cfg false Γ P K) :
    HasType cfg false Γ (LambdaP2Ext.substC0 P b) (LambdaP2Ext.substC0 P T) := by
  refine hb.subst hP.wfCtx ⟨fun n A hn ↦ ?_, fun n B hn ↦ ?_⟩
  · simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨A₀, hk, rfl⟩
    change HasType cfg false Γ (.tvar n) (LambdaP2Ext.substC0 P (shiftC1 A₀))
    rw [substC0_shiftC1]; exact .varTerm hP.wfCtx hk
  · cases n with
    | zero =>
      simp only [lookupVar, Option.some.injEq] at hn; subst hn; simpa [← substC0_def] using hP
    | succ k =>
      simp only [lookupVar, Option.map_eq_some_iff] at hn; rcases hn with ⟨B₀, hk, rfl⟩
      change HasType cfg false Γ (.cvar k) (LambdaP2Ext.substC0 P (shiftC1 B₀))
      rw [substC0_shiftC1]; exact .varCtor hP.wfCtx hk

/-- Every term variable bound in a well-formed context has a well-sorted type `.star`. -/
theorem WfCtx.lookup_term {cfg : ExtConfig} {Γ : ExtCtx} (hwf : WfCtx cfg false Γ)
    {n : ℕ} {T : ExtTerm} (hl : lookupVar .term Γ n = some T) :
    HasType cfg false Γ T .star := by
  induction Γ generalizing n T with
  | nil => simp at hl
  | cons _ _ ih =>
    cases hwf with
    | consTerm hwf' hU =>
      cases n with
      | zero => simp only [lookupVar, Option.some.injEq] at hl; subst hl; exact hU.weakenTerm hU
      | succ k =>
        simp only [lookupVar, Option.map_eq_some_iff] at hl; rcases hl with ⟨T₀, hk, rfl⟩
        exact (ih hwf' hk).weakenTerm hU
    | consCtor hwf' hK =>
      simp only [lookupVar, Option.map_eq_some_iff] at hl; rcases hl with ⟨T₀, hk, rfl⟩
      exact (ih hwf' hk).weakenCtor hK

/-- Every constructor variable bound in a well-formed context has a well-sorted kind `.box`. -/
theorem WfCtx.lookup_ctor {cfg : ExtConfig} {Γ : ExtCtx} (hwf : WfCtx cfg false Γ)
    {n : ℕ} {K : ExtTerm} (hl : lookupVar .ctor Γ n = some K) :
    HasType cfg false Γ K .box := by
  induction Γ generalizing n K with
  | nil => simp at hl
  | cons _ _ ih =>
    cases hwf with
    | consTerm hwf' hU =>
      simp only [lookupVar, Option.map_eq_some_iff] at hl; rcases hl with ⟨K₀, hk, rfl⟩
      exact (ih hwf' hk).weakenTerm hU
    | consCtor hwf' hK =>
      cases n with
      | zero => simp only [lookupVar, Option.some.injEq] at hl; subst hl; exact hK.weakenCtor hK
      | succ k =>
        simp only [lookupVar, Option.map_eq_some_iff] at hl; rcases hl with ⟨K₀, hk, rfl⟩
        exact (ih hwf' hk).weakenCtor hK

/-- `uipType` has sort `.star` in any well-formed context when `cfg.hasId = true`. -/
theorem hasType_uipType {cfg : ExtConfig} (hid : cfg.hasId = true) {Γ : ExtCtx}
    (hwf : WfCtx cfg false Γ) : HasType cfg false Γ uipType .star := by
  have h0 := WfCtx.consCtor hwf (.ax hwf)
  have hα : HasType cfg false ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor h0 rfl
  have h1 := WfCtx.consTerm h0 hα
  have hα1 : HasType cfg false _ (.cvar 0) .star := .varCtor h1 rfl
  have h2 := WfCtx.consTerm h1 hα1
  have hidxy : HasType cfg false _ (.idTy (.cvar 0) (.tvar 1) (.tvar 0)) .star :=
    .idForm hid (.varCtor h2 rfl) (.varTerm h2 rfl) (.varTerm h2 rfl)
  have h3 := WfCtx.consTerm h2 hidxy
  have hidxy3 : HasType cfg false _ (.idTy (.cvar 0) (.tvar 2) (.tvar 1)) .star :=
    .idForm hid (.varCtor h3 rfl) (.varTerm h3 rfl) (.varTerm h3 rfl)
  have h4 := WfCtx.consTerm h3 hidxy3
  have hidxy4 : HasType cfg false _ (.idTy (.cvar 0) (.tvar 3) (.tvar 2)) .star :=
    .idForm hid (.varCtor h4 rfl) (.varTerm h4 rfl) (.varTerm h4 rfl)
  exact .piCT (.ax hwf) (.piTT hα (.piTT hα1 (.piTT hidxy (.piTT hidxy3
    (.idForm hid hidxy4 (.varTerm h4 rfl) (.varTerm h4 rfl))))))


end Typing

end LambdaP2Ext

end Papers.arxiv_2603_04014
