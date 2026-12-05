module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourValuedDefs
public import Papers.arxiv_2602_20287.ManyLogicsModal

/-!
# Four-Eight Modal Logic: Syntax, Algebraic Bridges, and Semantics

This module formalizes the syntax of the modal consistency language $\mathcal{L}^{\Box,\circ}$,
translations from propositional $\mathcal{L}^\circ$ and classical modal $\mathcal{L}^\Box$,
algebraic ultrafilter and involution bridges on `EightFourVal`, and world, model, frame, and
global semantic consequence for $(8\text{-}4)$ modal structures under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_20287.latticeBallOp`: consistency operator on arbitrary bounded orders.
- `Papers.arxiv_2602_20287.EightFourVal.swapMid`,
  `Papers.arxiv_2602_20287.boolPairToEightFour`,
  `Papers.arxiv_2602_20287.eightFourToBoolPair`,
  `Papers.arxiv_2602_20287.MLFrame.latIdx`: symmetry involution, `Bool × Bool` Boolean-algebra
  embeddings for each subalgebra $B_i$, and subalgebra index projection on `FourEightFrame`.
- `Papers.arxiv_2602_20287.FourEightFrame`, `Papers.arxiv_2602_20287.FourEightModel`:
  $(8\text{-}4)$-frames and $(8\text{-}4)$-models over `eightFourLAT`.
- `Papers.arxiv_2602_20287.ModalBallFormula`: formulas of $\mathcal{L}^{\Box,\circ}$ with
  derived `imp`, `iff`, `dia`, `xor`, `verum`, `falsum`, `conjImp`, `conjNonempty`,
  `BallFormula.substModal`, `toModalBallFormula`, and `ballSubst`.
- `Papers.arxiv_2602_20287.MLModel.evalModalBall`,
  `Papers.arxiv_2602_20287.FourEightModel.Satisfies`,
  `Papers.arxiv_2602_20287.FourEightModel.Valid`,
  `Papers.arxiv_2602_20287.MLFrame.ValidFourEight`,
  `Papers.arxiv_2602_20287.GlobalEntails`: evaluation and semantic consequence relations.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}` and Section 5 `\label{sec_prop}`):
  - Lines 339–345 & 414–420: `FourEightFrame`, `FourEightModel`, `ModalBallFormula`,
    `GlobalEntails`, `boxSet`, `ballSet`, `ModalBallFormula.xor`.
  - Lines 613–685: `toModalBallFormula`, `ballSubst`, `MLFrame.ValidFourEight`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for carrier and calculus remarks).
-/

public section

namespace Papers.arxiv_2602_20287

universe u v w

/-! ### Bounded-order consistency operator and `EightFourVal` algebraic bridges -/

section LatticeBallOp

variable {L : Type v}

/-- Consistency operator on any bounded preorder, mapping $\top$ and $\bot$ to $\top$ and all
other elements to $\bot$. -/
noncomputable def latticeBallOp [Preorder L] [BoundedOrder L] (x : L) : L := by
  classical exact if x = ⊤ ∨ x = ⊥ then ⊤ else ⊥

@[simp, grind =]
theorem latticeBallOp_top [Preorder L] [BoundedOrder L] : latticeBallOp (⊤ : L) = ⊤ := by
  classical simp [latticeBallOp]

@[simp, grind =]
theorem latticeBallOp_bot [Preorder L] [BoundedOrder L] : latticeBallOp (⊥ : L) = ⊤ := by
  classical simp [latticeBallOp]

theorem latticeBallOp_of_ne [Preorder L] [BoundedOrder L] {x : L} (ht : x ≠ ⊤) (hb : x ≠ ⊥) :
    latticeBallOp x = ⊥ := by
  classical simp [latticeBallOp, ht, hb]

theorem latticeBallOp_eq_top_or_bot [Preorder L] [BoundedOrder L] (x : L) :
    latticeBallOp x = ⊤ ∨ latticeBallOp x = ⊥ := by
  by_cases ht : x = ⊤
  · subst ht; exact Or.inl latticeBallOp_top
  · by_cases hb : x = ⊥
    · subst hb; exact Or.inl latticeBallOp_bot
    · exact Or.inr (latticeBallOp_of_ne ht hb)

@[simp]
theorem latticeBallOp_mem [CompleteLattice L] (L' : CompleteSublattice L) (x : L) :
    latticeBallOp x ∈ L' := by
  rcases latticeBallOp_eq_top_or_bot x with h | h
  · rw [h]; exact L'.top_mem
  · rw [h]; exact L'.bot_mem

theorem latticeBallOp_eq_ballOp {B : Type v} [BooleanAlgebra B] (x : B) :
    latticeBallOp x = ballOp x := by
  by_cases ht : x = ⊤
  · subst ht; simp
  · by_cases hb : x = ⊥
    · subst hb; simp
    · rw [latticeBallOp_of_ne ht hb, ballOp_of_ne ht hb]

end LatticeBallOp

section EightFourAlgebraAPI

@[simp]
theorem EightFourVal.bot_le_eq (x : EightFourVal) : EightFourVal.bot ≤ x := by
  rw [EightFourVal.le_iff]; exact Or.inl rfl

@[simp]
theorem EightFourVal.le_top_eq (x : EightFourVal) : x ≤ EightFourVal.top := by
  rw [EightFourVal.le_iff]; exact Or.inr (Or.inl rfl)

theorem EightFourVal.bot_sup (x : EightFourVal) : EightFourVal.bot ⊔ x = x := by
  rw [← EightFourVal.bot_def, bot_sup_eq]

theorem EightFourVal.sup_bot (x : EightFourVal) : x ⊔ EightFourVal.bot = x := by
  rw [← EightFourVal.bot_def, sup_bot_eq]

theorem EightFourVal.top_sup (x : EightFourVal) : EightFourVal.top ⊔ x = .top := by
  rw [← EightFourVal.top_def, top_sup_eq]

theorem EightFourVal.sup_top (x : EightFourVal) : x ⊔ EightFourVal.top = .top := by
  rw [← EightFourVal.top_def, sup_top_eq]

theorem EightFourVal.bot_inf (x : EightFourVal) : EightFourVal.bot ⊓ x = .bot := by
  rw [← EightFourVal.bot_def, bot_inf_eq]

theorem EightFourVal.inf_bot (x : EightFourVal) : x ⊓ EightFourVal.bot = .bot := by
  rw [← EightFourVal.bot_def, inf_bot_eq]

theorem EightFourVal.top_inf (x : EightFourVal) : EightFourVal.top ⊓ x = x := by
  rw [← EightFourVal.top_def, top_inf_eq]

theorem EightFourVal.inf_top (x : EightFourVal) : x ⊓ EightFourVal.top = x := by
  rw [← EightFourVal.top_def, inf_top_eq]

@[simp]
theorem latticeBallOp_eightFour_bot : latticeBallOp EightFourVal.bot = .top := by
  rw [← EightFourVal.bot_def, latticeBallOp_bot, EightFourVal.top_def]

@[simp]
theorem latticeBallOp_eightFour_top : latticeBallOp EightFourVal.top = .top := by
  rw [← EightFourVal.top_def, latticeBallOp_top, EightFourVal.top_def]

@[simp]
theorem latticeBallOp_eightFour_mid (i : Fin 3) (b : Bool) :
    latticeBallOp (EightFourVal.mid i b) = .bot := by
  rw [← EightFourVal.bot_def]
  exact latticeBallOp_of_ne
    (by rw [EightFourVal.top_def]; intro h; cases h)
    (by rw [EightFourVal.bot_def]; intro h; cases h)

@[simp]
theorem EightFourVal.sup_compl_eq_top (x : EightFourVal) : x ⊔ xᶜ = ⊤ := by
  rcases x with _ | _ | ⟨i, _ | _⟩ <;> simp

@[simp]
theorem EightFourVal.inf_compl_eq_bot (x : EightFourVal) : x ⊓ xᶜ = ⊥ := by
  rcases x with _ | _ | ⟨i, _ | _⟩ <;> simp

@[simp]
theorem EightFourVal.compl_sup_eq_top (x : EightFourVal) : xᶜ ⊔ x = ⊤ := by
  rw [sup_comm, EightFourVal.sup_compl_eq_top]

@[simp]
theorem EightFourVal.compl_inf_eq_bot (x : EightFourVal) : xᶜ ⊓ x = ⊥ := by
  rw [inf_comm, EightFourVal.inf_compl_eq_bot]

/-- Underlying function of the symmetry involution on `EightFourVal`. -/
def EightFourVal.swapMidFun : EightFourVal → EightFourVal
  | .bot => .bot
  | .top => .top
  | .mid i b => .mid i (!b)

/-- Order and orthocomplement involution on `EightFourVal` swapping `mid i true` ($z_i$) and
`mid i false` ($-z_i$) across all three subalgebras while fixing `bot` and `top`. -/
def EightFourVal.swapMid : EightFourVal ≃o EightFourVal where
  toFun := EightFourVal.swapMidFun
  invFun := EightFourVal.swapMidFun
  left_inv x := by rcases x with _ | _ | ⟨i, _ | _⟩ <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨i, _ | _⟩ <;> rfl
  map_rel_iff' := by
    rintro (_ | _ | ⟨i, _ | _⟩) (_ | _ | ⟨j, _ | _⟩) <;>
      simp [Equiv.coe_fn_mk, EightFourVal.swapMidFun, EightFourVal.le_iff]

@[simp]
theorem EightFourVal.swapMid_bot : EightFourVal.swapMid .bot = .bot := by rfl

@[simp]
theorem EightFourVal.swapMid_top : EightFourVal.swapMid .top = .top := by rfl

@[simp]
theorem EightFourVal.swapMid_mid (i : Fin 3) (b : Bool) :
    EightFourVal.swapMid (.mid i b) = .mid i (!b) := by rfl

@[simp]
theorem EightFourVal.swapMid_compl (x : EightFourVal) :
    EightFourVal.swapMid xᶜ = (EightFourVal.swapMid x)ᶜ := by
  rcases x with _ | _ | ⟨i, _ | _⟩ <;> simp

theorem EightFourVal.swapMid_mem_subalg {i : Fin 3} {x : EightFourVal} :
    EightFourVal.swapMid x ∈ eightFourSubalg i ↔ x ∈ eightFourSubalg i := by
  rcases x with _ | _ | ⟨j, b⟩
  · simp
  · simp
  · simp only [EightFourVal.swapMid_mid, mem_eightFourSubalg_iff]
    refine ⟨?_, ?_⟩ <;> rintro (h | h | ⟨c, hc⟩)
    · cases h
    · cases h
    · injection hc with hj _; subst hj; exact Or.inr (Or.inr ⟨b, rfl⟩)
    · cases h
    · cases h
    · injection hc with hj _; subst hj; exact Or.inr (Or.inr ⟨!b, rfl⟩)

@[simp]
theorem EightFourVal.swapMid_downInterp (i : Fin 3) (x : EightFourVal) :
    EightFourVal.swapMid (downInterp (eightFourSubalg i) x) =
      downInterp (eightFourSubalg i) (EightFourVal.swapMid x) := by
  by_cases hx : x ∈ eightFourSubalg i
  · have hx' : EightFourVal.swapMid x ∈ eightFourSubalg i :=
      EightFourVal.swapMid_mem_subalg.mpr hx
    rw [downInterp_eq_self hx, downInterp_eq_self hx']
  · have hx' : EightFourVal.swapMid x ∉ eightFourSubalg i :=
      fun h ↦ hx (EightFourVal.swapMid_mem_subalg.mp h)
    rw [downInterp_eightFourSubalg_of_notMem hx, downInterp_eightFourSubalg_of_notMem hx',
      EightFourVal.swapMid_bot]

@[simp]
theorem EightFourVal.swapMid_latticeBallOp (x : EightFourVal) :
    EightFourVal.swapMid (latticeBallOp x) = latticeBallOp (EightFourVal.swapMid x) := by
  rcases x with _ | _ | ⟨i, b⟩ <;> simp

theorem eightFourSubalg_injective : Function.Injective eightFourSubalg := by
  intro i j h
  have hm : EightFourVal.mid i true ∈ eightFourSubalg j := by
    rw [← h, mem_eightFourSubalg_iff]
    exact Or.inr (Or.inr ⟨true, rfl⟩)
  rw [mem_eightFourSubalg_iff] at hm
  rcases hm with hc | hc | ⟨_, hc⟩
  · cases hc
  · cases hc
  · injection hc with hij _

/-- Embedding of the four-element Boolean algebra `Bool × Bool` onto `eightFourSubalg i`. -/
def boolPairToEightFour (i : Fin 3) : Bool × Bool → EightFourVal
  | (false, false) => .bot
  | (true, true) => .top
  | (true, false) => .mid i true
  | (false, true) => .mid i false

/-- Projection from `EightFourVal` onto `Bool × Bool` along `eightFourSubalg i`. -/
def eightFourToBoolPair (i : Fin 3) : EightFourVal → Bool × Bool
  | .bot => (false, false)
  | .top => (true, true)
  | .mid j true => if j = i then (true, false) else (false, false)
  | .mid j false => if j = i then (false, true) else (false, false)

theorem boolPairToEightFour_mem (i : Fin 3) (p : Bool × Bool) :
    boolPairToEightFour i p ∈ eightFourSubalg i := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [boolPairToEightFour]

@[simp]
theorem boolPairToEightFour_eightFourToBoolPair {i : Fin 3} {x : EightFourVal}
    (hx : x ∈ eightFourSubalg i) :
    boolPairToEightFour i (eightFourToBoolPair i x) = x := by
  rw [mem_eightFourSubalg_iff] at hx
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;> simp [eightFourToBoolPair, boolPairToEightFour]

@[simp]
theorem boolPairToEightFour_top (i : Fin 3) :
    boolPairToEightFour i ⊤ = ⊤ := by rfl

@[simp]
theorem boolPairToEightFour_bot (i : Fin 3) :
    boolPairToEightFour i ⊥ = ⊥ := by rfl

@[simp]
theorem boolPairToEightFour_compl (i : Fin 3) (p : Bool × Bool) :
    boolPairToEightFour i pᶜ = (boolPairToEightFour i p)ᶜ := by
  rcases p with ⟨a, b⟩
  change boolPairToEightFour i (aᶜ, bᶜ) = (boolPairToEightFour i (a, b))ᶜ
  cases a <;> cases b <;> simp [boolPairToEightFour]

@[simp]
theorem boolPairToEightFour_sup (i : Fin 3) (p q : Bool × Bool) :
    boolPairToEightFour i (p ⊔ q) = boolPairToEightFour i p ⊔ boolPairToEightFour i q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  change boolPairToEightFour i (a ⊔ c, b ⊔ d) =
    boolPairToEightFour i (a, b) ⊔ boolPairToEightFour i (c, d)
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolPairToEightFour]

@[simp]
theorem boolPairToEightFour_inf (i : Fin 3) (p q : Bool × Bool) :
    boolPairToEightFour i (p ⊓ q) = boolPairToEightFour i p ⊓ boolPairToEightFour i q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  change boolPairToEightFour i (a ⊓ c, b ⊓ d) =
    boolPairToEightFour i (a, b) ⊓ boolPairToEightFour i (c, d)
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolPairToEightFour]

@[simp]
theorem boolPairToEightFour_ballOp (i : Fin 3) (p : Bool × Bool) :
    boolPairToEightFour i (ballOp p) = latticeBallOp (boolPairToEightFour i p) := by
  rcases p with ⟨_ | _, _ | _⟩
  · change boolPairToEightFour i (ballOp (⊥ : Bool × Bool)) =
      latticeBallOp EightFourVal.bot
    simp
  · rw [ballOp_of_ne (by decide) (by decide), boolPairToEightFour_bot]
    simp [boolPairToEightFour]
  · rw [ballOp_of_ne (by decide) (by decide), boolPairToEightFour_bot]
    simp [boolPairToEightFour]
  · change boolPairToEightFour i (ballOp (⊤ : Bool × Bool)) =
      latticeBallOp EightFourVal.top
    simp

/-- Many-logics modal frame over the three four-valued Boolean subalgebras of `EightFourVal`. -/
abbrev FourEightFrame (W : Type w) : Type w :=
  MLFrame eightFourLAT W

/-- Many-logics modal structure over the three four-valued Boolean subalgebras of `EightFourVal`. -/
abbrev FourEightModel (W : Type w) (Var : Type u) : Type (max u w) :=
  MLModel eightFourLAT W Var

/-- Subalgebra index $i \in \mathrm{Fin}\,3$ assigned to world $w$ in a `FourEightFrame`. -/
noncomputable def MLFrame.latIdx {W : Type w} (F : FourEightFrame W) (w : W) : Fin 3 :=
  (mem_eightFourLAT_iff.mp (F.lat_mem w)).choose

@[simp]
theorem MLFrame.eightFourSubalg_latIdx {W : Type w} (F : FourEightFrame W) (w : W) :
    eightFourSubalg (F.latIdx w) = F.lat w :=
  (mem_eightFourLAT_iff.mp (F.lat_mem w)).choose_spec

theorem MLFrame.latIdx_eq_iff {W : Type w} (F : FourEightFrame W) (w : W) (i : Fin 3) :
    F.latIdx w = i ↔ F.lat w = eightFourSubalg i :=
  ⟨fun h ↦ by rw [← h, F.eightFourSubalg_latIdx],
    fun h ↦ eightFourSubalg_injective (by rw [F.eightFourSubalg_latIdx, h])⟩

end EightFourAlgebraAPI

/-! ### Syntax of $\mathcal{L}^{\Box,\circ}$ and modal translations -/

/-- Formulas of the modal consistency language $\mathcal{L}^{\Box,\circ}$ built from variables and
the connectives $\neg$, $\Box$, $\circ$, $\land$, and $\lor$. -/
inductive ModalBallFormula (Var : Type u) : Type u
  /-- Atomic propositional variable. -/
  | var (p : Var) : ModalBallFormula Var
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : ModalBallFormula Var) : ModalBallFormula Var
  /-- Modal necessity $\Box \varphi$. -/
  | box (φ : ModalBallFormula Var) : ModalBallFormula Var
  /-- Consistency operator $\circ \varphi$. -/
  | ball (φ : ModalBallFormula Var) : ModalBallFormula Var
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ModalBallFormula Var) : ModalBallFormula Var
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : ModalBallFormula Var) : ModalBallFormula Var
  deriving DecidableEq

/-- Inhabitation of `ModalBallFormula Var` when `Var` is inhabited. -/
instance instInhabitedModalBallFormula {Var : Type u} [Inhabited Var] :
    Inhabited (ModalBallFormula Var) :=
  ⟨.var default⟩

namespace ModalBallFormula

variable {Var : Type u}

/-- Material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
def imp (φ ψ : ModalBallFormula Var) : ModalBallFormula Var :=
  φ.neg.or ψ

lemma imp_def (φ ψ : ModalBallFormula Var) : φ.imp ψ = φ.neg.or ψ := by rfl

/-- Material biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : ModalBallFormula Var) : ModalBallFormula Var :=
  (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : ModalBallFormula Var) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Modal possibility $\Diamond \varphi := \neg \Box \neg \varphi$. -/
def dia (φ : ModalBallFormula Var) : ModalBallFormula Var :=
  φ.neg.box.neg

lemma dia_def (φ : ModalBallFormula Var) : φ.dia = φ.neg.box.neg := by rfl

/-- Exclusive disjunction
$\varphi \veebar \psi := (\varphi \land \neg \psi) \lor (\neg \varphi \land \psi)$. -/
def xor (φ ψ : ModalBallFormula Var) : ModalBallFormula Var :=
  (φ.and ψ.neg).or (φ.neg.and ψ)

lemma xor_def (φ ψ : ModalBallFormula Var) :
    φ.xor ψ = (φ.and ψ.neg).or (φ.neg.and ψ) := by rfl

/-- Verum constant $p_0 \lor \neg p_0$ formed from a variable $p_0$. -/
def verum (p₀ : Var) : ModalBallFormula Var :=
  (var p₀).or (var p₀).neg

lemma verum_def (p₀ : Var) : verum p₀ = (var p₀).or (var p₀).neg := by rfl

/-- Falsum constant $\neg(p_0 \lor \neg p_0)$ formed from a variable $p_0$. -/
def falsum (p₀ : Var) : ModalBallFormula Var :=
  (verum p₀).neg

lemma falsum_def (p₀ : Var) : falsum p₀ = (verum p₀).neg := by rfl

/-- Iterated implication $\gamma_1 \to (\gamma_2 \to \dots \to (\gamma_n \to \psi))$. -/
def conjImp : List (ModalBallFormula Var) → ModalBallFormula Var → ModalBallFormula Var
  | [], ψ => ψ
  | α :: l, ψ => α.imp (conjImp l ψ)

@[simp]
theorem conjImp_nil (ψ : ModalBallFormula Var) : conjImp [] ψ = ψ := by rfl

@[simp]
theorem conjImp_cons (α : ModalBallFormula Var) (l : List (ModalBallFormula Var))
    (ψ : ModalBallFormula Var) :
    conjImp (α :: l) ψ = α.imp (conjImp l ψ) := by rfl

/-- Nonempty conjunction $\alpha \land \beta_1 \land \dots \land \beta_n$. -/
def conjNonempty : ModalBallFormula Var → List (ModalBallFormula Var) → ModalBallFormula Var
  | α, [] => α
  | α, β :: l => α.and (conjNonempty β l)

@[simp]
theorem conjNonempty_nil (α : ModalBallFormula Var) : conjNonempty α [] = α := by rfl

@[simp]
theorem conjNonempty_cons (α β : ModalBallFormula Var) (l : List (ModalBallFormula Var)) :
    conjNonempty α (β :: l) = α.and (conjNonempty β l) := by rfl

end ModalBallFormula

/-- Set $\Box S = \{\Box \alpha \mid \alpha \in S\}$. -/
def boxSet {Var : Type u} (S : Set (ModalBallFormula Var)) : Set (ModalBallFormula Var) :=
  ModalBallFormula.box '' S

lemma boxSet_def {Var : Type u} (S : Set (ModalBallFormula Var)) :
    boxSet S = (ModalBallFormula.box '' S) := by rfl

@[simp]
theorem mem_boxSet_iff {Var : Type u} {S : Set (ModalBallFormula Var)}
    {ψ : ModalBallFormula Var} :
    ψ ∈ boxSet S ↔ ∃ α ∈ S, α.box = ψ := by rfl

/-- Set $\circ S = \{\circ \alpha \mid \alpha \in S\}$. -/
def ballSet {Var : Type u} (S : Set (ModalBallFormula Var)) : Set (ModalBallFormula Var) :=
  ModalBallFormula.ball '' S

lemma ballSet_def {Var : Type u} (S : Set (ModalBallFormula Var)) :
    ballSet S = (ModalBallFormula.ball '' S) := by rfl

@[simp]
theorem mem_ballSet_iff {Var : Type u} {S : Set (ModalBallFormula Var)}
    {ψ : ModalBallFormula Var} :
    ψ ∈ ballSet S ↔ ∃ α ∈ S, α.ball = ψ := by rfl

/-- Substitution of $\mathcal{L}^{\Box,\circ}$-formulas into a propositional $\mathcal{L}^\circ$
schema. -/
def BallFormula.substModal {Var : Type u} :
    BallFormula (ModalBallFormula Var) → ModalBallFormula Var
  | .var ψ => ψ
  | .neg Φ => Φ.substModal.neg
  | .ball Φ => Φ.substModal.ball
  | .and Φ Ψ => Φ.substModal.and Ψ.substModal
  | .or Φ Ψ => Φ.substModal.or Ψ.substModal

@[simp]
theorem BallFormula.substModal_var {Var : Type u} (ψ : ModalBallFormula Var) :
    (BallFormula.var ψ).substModal = ψ := by rfl

@[simp]
theorem BallFormula.substModal_neg {Var : Type u} (Φ : BallFormula (ModalBallFormula Var)) :
    Φ.neg.substModal = Φ.substModal.neg := by rfl

@[simp]
theorem BallFormula.substModal_ball {Var : Type u} (Φ : BallFormula (ModalBallFormula Var)) :
    Φ.ball.substModal = Φ.substModal.ball := by rfl

@[simp]
theorem BallFormula.substModal_and {Var : Type u} (Φ Ψ : BallFormula (ModalBallFormula Var)) :
    (Φ.and Ψ).substModal = Φ.substModal.and Ψ.substModal := by rfl

@[simp]
theorem BallFormula.substModal_or {Var : Type u} (Φ Ψ : BallFormula (ModalBallFormula Var)) :
    (Φ.or Ψ).substModal = Φ.substModal.or Ψ.substModal := by rfl

@[simp]
theorem BallFormula.substModal_imp {Var : Type u} (Φ Ψ : BallFormula (ModalBallFormula Var)) :
    (Φ.imp Ψ).substModal = Φ.substModal.imp Ψ.substModal := by
  rw [BallFormula.imp_def, ModalBallFormula.imp_def, BallFormula.substModal_or,
    BallFormula.substModal_neg]

@[simp]
theorem BallFormula.substModal_iff {Var : Type u} (Φ Ψ : BallFormula (ModalBallFormula Var)) :
    (Φ.iff Ψ).substModal = Φ.substModal.iff Ψ.substModal := by
  rw [BallFormula.iff_def, ModalBallFormula.iff_def, BallFormula.substModal_and,
    BallFormula.substModal_imp, BallFormula.substModal_imp]

/-- Embedding of $\circ$-free modal formulas `ModalFormula Var` into `ModalBallFormula Var`,
interpreting `.top` and `.bot` via `verum p₀` and `falsum p₀`. -/
def toModalBallFormula {Var : Type u} (p₀ : Var) :
    ModalFormula Var → ModalBallFormula Var
  | .var p => .var p
  | .top => .verum p₀
  | .bot => .falsum p₀
  | .and φ ψ => (toModalBallFormula p₀ φ).and (toModalBallFormula p₀ ψ)
  | .or φ ψ => (toModalBallFormula p₀ φ).or (toModalBallFormula p₀ ψ)
  | .neg φ => (toModalBallFormula p₀ φ).neg
  | .box φ => (toModalBallFormula p₀ φ).box
  | .dia φ => (toModalBallFormula p₀ φ).dia

@[simp] theorem toModalBallFormula_var {Var : Type u} (p₀ p : Var) :
    toModalBallFormula p₀ (.var p) = .var p := by rfl
@[simp] theorem toModalBallFormula_top {Var : Type u} (p₀ : Var) :
    toModalBallFormula p₀ .top = .verum p₀ := by rfl
@[simp] theorem toModalBallFormula_bot {Var : Type u} (p₀ : Var) :
    toModalBallFormula p₀ .bot = .falsum p₀ := by rfl
@[simp] theorem toModalBallFormula_and {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    toModalBallFormula p₀ (φ.and ψ) =
      (toModalBallFormula p₀ φ).and (toModalBallFormula p₀ ψ) := by rfl
@[simp] theorem toModalBallFormula_or {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    toModalBallFormula p₀ (φ.or ψ) =
      (toModalBallFormula p₀ φ).or (toModalBallFormula p₀ ψ) := by rfl
@[simp] theorem toModalBallFormula_neg {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    toModalBallFormula p₀ φ.neg = (toModalBallFormula p₀ φ).neg := by rfl
@[simp] theorem toModalBallFormula_box {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    toModalBallFormula p₀ φ.box = (toModalBallFormula p₀ φ).box := by rfl
@[simp] theorem toModalBallFormula_dia {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    toModalBallFormula p₀ φ.dia = (toModalBallFormula p₀ φ).dia := by rfl
@[simp] theorem toModalBallFormula_imp {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    toModalBallFormula p₀ (φ.imp ψ) =
      (toModalBallFormula p₀ φ).imp (toModalBallFormula p₀ ψ) := by
  rw [ModalFormula.imp_def, ModalBallFormula.imp_def, toModalBallFormula_or,
    toModalBallFormula_neg]

/-- Substitution mapping each variable $x$ of a $\circ$-free `ModalFormula Var` to $\circ x$ in
`ModalBallFormula Var`. -/
def ballSubst {Var : Type u} (p₀ : Var) :
    ModalFormula Var → ModalBallFormula Var
  | .var p => (ModalBallFormula.var p).ball
  | .top => .verum p₀
  | .bot => .falsum p₀
  | .and φ ψ => (ballSubst p₀ φ).and (ballSubst p₀ ψ)
  | .or φ ψ => (ballSubst p₀ φ).or (ballSubst p₀ ψ)
  | .neg φ => (ballSubst p₀ φ).neg
  | .box φ => (ballSubst p₀ φ).box
  | .dia φ => (ballSubst p₀ φ).dia

@[simp] theorem ballSubst_var {Var : Type u} (p₀ p : Var) :
    ballSubst p₀ (.var p) = (ModalBallFormula.var p).ball := by rfl
@[simp] theorem ballSubst_top {Var : Type u} (p₀ : Var) :
    ballSubst p₀ .top = .verum p₀ := by rfl
@[simp] theorem ballSubst_bot {Var : Type u} (p₀ : Var) :
    ballSubst p₀ .bot = .falsum p₀ := by rfl
@[simp] theorem ballSubst_and {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    ballSubst p₀ (φ.and ψ) = (ballSubst p₀ φ).and (ballSubst p₀ ψ) := by rfl
@[simp] theorem ballSubst_or {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    ballSubst p₀ (φ.or ψ) = (ballSubst p₀ φ).or (ballSubst p₀ ψ) := by rfl
@[simp] theorem ballSubst_neg {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    ballSubst p₀ φ.neg = (ballSubst p₀ φ).neg := by rfl
@[simp] theorem ballSubst_box {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    ballSubst p₀ φ.box = (ballSubst p₀ φ).box := by rfl
@[simp] theorem ballSubst_dia {Var : Type u} (p₀ : Var) (φ : ModalFormula Var) :
    ballSubst p₀ φ.dia = (ballSubst p₀ φ).dia := by rfl

/-! ### Evaluation and satisfaction in $(8\text{-}4)$ modal structures -/

section ModalBallSemantics

variable {L : Type v} [CompleteLattice L] [Compl L]
variable {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}

/-- Recursive evaluation of $\mathcal{L}^{\Box,\circ}$-formulas in a many-logic modal structure. -/
noncomputable def MLModel.evalModalBall (M : MLModel LAT W Var) (w : W) :
    ModalBallFormula Var → L
  | .var p => M.val w p
  | .neg α => downInterp (M.lat w) (M.evalModalBall w α)ᶜ
  | .box α =>
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalModalBall u α)) '' {u : W | (w, u) ∈ M.rel})
  | .ball α => latticeBallOp (M.evalModalBall w α)
  | .and α β => downInterp (M.lat w) (M.evalModalBall w α ⊓ M.evalModalBall w β)
  | .or α β => downInterp (M.lat w) (M.evalModalBall w α ⊔ M.evalModalBall w β)

@[simp, grind =]
theorem MLModel.evalModalBall_var (M : MLModel LAT W Var) (w : W) (p : Var) :
    M.evalModalBall w (.var p) = M.val w p := by rfl

@[simp, grind =]
theorem MLModel.evalModalBall_neg (M : MLModel LAT W Var) (w : W) (α : ModalBallFormula Var) :
    M.evalModalBall w α.neg = downInterp (M.lat w) (M.evalModalBall w α)ᶜ := by rfl

@[simp, grind =]
theorem MLModel.evalModalBall_box (M : MLModel LAT W Var) (w : W) (α : ModalBallFormula Var) :
    M.evalModalBall w α.box =
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalModalBall u α)) '' {u : W | (w, u) ∈ M.rel}) := by
  rfl

@[simp, grind =]
theorem MLModel.evalModalBall_ball (M : MLModel LAT W Var) (w : W) (α : ModalBallFormula Var) :
    M.evalModalBall w α.ball = latticeBallOp (M.evalModalBall w α) := by rfl

@[simp, grind =]
theorem MLModel.evalModalBall_and (M : MLModel LAT W Var) (w : W)
    (α β : ModalBallFormula Var) :
    M.evalModalBall w (α.and β) =
      downInterp (M.lat w) (M.evalModalBall w α ⊓ M.evalModalBall w β) := by rfl

@[simp, grind =]
theorem MLModel.evalModalBall_or (M : MLModel LAT W Var) (w : W)
    (α β : ModalBallFormula Var) :
    M.evalModalBall w (α.or β) =
      downInterp (M.lat w) (M.evalModalBall w α ⊔ M.evalModalBall w β) := by rfl

theorem MLModel.evalModalBall_mem (M : MLModel LAT W Var) (w : W) (φ : ModalBallFormula Var) :
    M.evalModalBall w φ ∈ M.lat w := by
  cases φ with
  | var p => simpa using M.val_mem w p
  | neg _ => simp
  | box α =>
    rw [MLModel.evalModalBall_box]
    refine (M.lat w).sInfClosed ?_
    rintro _ ⟨u, -, rfl⟩
    exact downInterp_mem _ _
  | ball _ => simp
  | and _ _ => simp
  | or _ _ => simp

/-- World satisfaction of $\mathcal{L}^{\Box,\circ}$-formulas in a general `MLModel`. -/
def MLModel.SatisfiesBall (D : Set L) (M : MLModel LAT W Var) (w : W)
    (φ : ModalBallFormula Var) : Prop :=
  M.evalModalBall w φ ∈ D ∩ M.lat w

lemma MLModel.satisfiesBall_def (D : Set L) (M : MLModel LAT W Var) (w : W)
    (φ : ModalBallFormula Var) :
    M.SatisfiesBall D w φ = (M.evalModalBall w φ ∈ D ∩ M.lat w) := by rfl

@[simp, grind =]
theorem MLModel.satisfiesBall_iff {D : Set L} {M : MLModel LAT W Var} {w : W}
    {φ : ModalBallFormula Var} :
    M.SatisfiesBall D w φ ↔ M.evalModalBall w φ ∈ D := by
  rw [MLModel.satisfiesBall_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, M.evalModalBall_mem w φ⟩⟩

/-- Model validity of $\mathcal{L}^{\Box,\circ}$-formulas in a general `MLModel`. -/
def MLModel.ValidBall (D : Set L) (M : MLModel LAT W Var) (φ : ModalBallFormula Var) : Prop :=
  ∀ w : W, M.SatisfiesBall D w φ

lemma MLModel.validBall_def (D : Set L) (M : MLModel LAT W Var) (φ : ModalBallFormula Var) :
    M.ValidBall D φ = ∀ w : W, M.SatisfiesBall D w φ := by rfl

@[simp, grind =]
theorem MLModel.validBall_iff {D : Set L} {M : MLModel LAT W Var} {φ : ModalBallFormula Var} :
    M.ValidBall D φ ↔ ∀ w : W, M.evalModalBall w φ ∈ D := by
  simp [MLModel.validBall_def]

/-- Frame validity of $\mathcal{L}^{\Box,\circ}$-formulas on a general `MLFrame`. -/
def MLFrame.ValidBall (D : Set L) (F : MLFrame LAT W) (φ : ModalBallFormula Var) : Prop :=
  ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w),
    (MLModel.mk F v hv).ValidBall D φ

lemma MLFrame.validBall_def (D : Set L) (F : MLFrame LAT W) (φ : ModalBallFormula Var) :
    F.ValidBall D φ = ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w),
      (MLModel.mk F v hv).ValidBall D φ := by rfl

end ModalBallSemantics

section FourEightSemantics

variable {W : Type w} {Var : Type u}

/-- World satisfaction $M, w \vDash \varphi$ in a `FourEightModel`. -/
def FourEightModel.Satisfies (M : FourEightModel W Var) (w : W)
    (φ : ModalBallFormula Var) : Prop :=
  M.SatisfiesBall eightFourDesignated w φ

lemma FourEightModel.satisfies_def (M : FourEightModel W Var) (w : W)
    (φ : ModalBallFormula Var) :
    FourEightModel.Satisfies M w φ = M.SatisfiesBall eightFourDesignated w φ := by rfl

@[simp, grind =]
theorem FourEightModel.satisfies_iff {M : FourEightModel W Var} {w : W}
    {φ : ModalBallFormula Var} :
    FourEightModel.Satisfies M w φ ↔ M.evalModalBall w φ ∈ eightFourDesignated := by
  simp [FourEightModel.satisfies_def]

/-- Model validity $M \vDash \varphi$ in a `FourEightModel`. -/
def FourEightModel.Valid (M : FourEightModel W Var) (φ : ModalBallFormula Var) : Prop :=
  M.ValidBall eightFourDesignated φ

lemma FourEightModel.valid_def (M : FourEightModel W Var) (φ : ModalBallFormula Var) :
    FourEightModel.Valid M φ = M.ValidBall eightFourDesignated φ := by rfl

@[simp, grind =]
theorem FourEightModel.valid_iff {M : FourEightModel W Var} {φ : ModalBallFormula Var} :
    FourEightModel.Valid M φ ↔ ∀ w : W, M.evalModalBall w φ ∈ eightFourDesignated := by
  simp [FourEightModel.valid_def]

/-- Frame validity $F \vDash \varphi$ on a `FourEightFrame`. -/
def MLFrame.ValidFourEight (F : FourEightFrame W) (φ : ModalBallFormula Var) : Prop :=
  F.ValidBall eightFourDesignated φ

lemma MLFrame.validFourEight_def (F : FourEightFrame W) (φ : ModalBallFormula Var) :
    F.ValidFourEight φ = F.ValidBall eightFourDesignated φ := by rfl

/-- Global semantic consequence $S \vDash \varphi$ across all $(8\text{-}4)$-models. -/
def GlobalEntails (S : Set (ModalBallFormula Var)) (φ : ModalBallFormula Var) : Prop :=
  ∀ (W : Type u) (M : FourEightModel W Var),
    (∀ γ ∈ S, FourEightModel.Valid M γ) → FourEightModel.Valid M φ

lemma globalEntails_def (S : Set (ModalBallFormula Var)) (φ : ModalBallFormula Var) :
    GlobalEntails S φ = ∀ (W : Type u) (M : FourEightModel W Var),
      (∀ γ ∈ S, FourEightModel.Valid M γ) → FourEightModel.Valid M φ := by rfl

theorem FourEightModel.evalModalBall_neg_eq (M : FourEightModel W Var) (w : W)
    (α : ModalBallFormula Var) :
    M.evalModalBall w α.neg = (M.evalModalBall w α)ᶜ := by
  rw [MLModel.evalModalBall_neg, ← M.toMLFrame.eightFourSubalg_latIdx w]
  refine downInterp_eq_self (compl_mem_eightFourSubalg ?_)
  rw [M.toMLFrame.eightFourSubalg_latIdx w]
  exact M.evalModalBall_mem w α

theorem FourEightModel.evalModalBall_and_eq (M : FourEightModel W Var) (w : W)
    (α β : ModalBallFormula Var) :
    M.evalModalBall w (α.and β) = M.evalModalBall w α ⊓ M.evalModalBall w β := by
  rw [MLModel.evalModalBall_and]
  exact downInterp_eq_self ((M.lat w).infClosed (M.evalModalBall_mem w α)
    (M.evalModalBall_mem w β))

theorem FourEightModel.evalModalBall_or_eq (M : FourEightModel W Var) (w : W)
    (α β : ModalBallFormula Var) :
    M.evalModalBall w (α.or β) = M.evalModalBall w α ⊔ M.evalModalBall w β := by
  rw [MLModel.evalModalBall_or]
  exact downInterp_eq_self ((M.lat w).supClosed (M.evalModalBall_mem w α)
    (M.evalModalBall_mem w β))

@[simp]
theorem FourEightModel.evalModalBall_imp_eq (M : FourEightModel W Var) (w : W)
    (α β : ModalBallFormula Var) :
    M.evalModalBall w (α.imp β) = (M.evalModalBall w α)ᶜ ⊔ M.evalModalBall w β := by
  rw [ModalBallFormula.imp_def, evalModalBall_or_eq, evalModalBall_neg_eq]

@[simp]
theorem FourEightModel.evalModalBall_dia_eq (M : FourEightModel W Var) (w : W)
    (α : ModalBallFormula Var) :
    M.evalModalBall w α.dia = (M.evalModalBall w α.neg.box)ᶜ := by
  rw [ModalBallFormula.dia_def, evalModalBall_neg_eq]

@[simp]
theorem FourEightModel.evalModalBall_verum (M : FourEightModel W Var) (w : W) (p₀ : Var) :
    M.evalModalBall w (.verum p₀) = ⊤ := by
  rw [ModalBallFormula.verum_def, evalModalBall_or_eq, evalModalBall_neg_eq,
    EightFourVal.sup_compl_eq_top]

@[simp]
theorem FourEightModel.evalModalBall_falsum (M : FourEightModel W Var) (w : W) (p₀ : Var) :
    M.evalModalBall w (.falsum p₀) = ⊥ := by
  rw [ModalBallFormula.falsum_def, evalModalBall_neg_eq, evalModalBall_verum]
  change (EightFourVal.top)ᶜ = ⊥
  simp

/-- Agreement between `MLModel.evalModal` on `ModalFormula` and `MLModel.evalModalBall` on
`toModalBallFormula p₀` in every `FourEightModel`. -/
theorem FourEightModel.evalModalBall_toModalBallFormula (M : FourEightModel W Var) (w : W)
    (p₀ : Var) (φ : ModalFormula Var) :
    M.evalModalBall w (toModalBallFormula p₀ φ) = M.evalModal w φ := by
  induction φ generalizing w with
  | var p => simp
  | top => simp
  | bot => simp
  | and φ ψ ih₁ ih₂ =>
    rw [toModalBallFormula_and, evalModalBall_and_eq, ih₁, ih₂, MLModel.evalModal_and,
      downInterp_eq_self ((M.lat w).infClosed (M.evalModal_mem w φ) (M.evalModal_mem w ψ))]
  | or φ ψ ih₁ ih₂ =>
    rw [toModalBallFormula_or, evalModalBall_or_eq, ih₁, ih₂, MLModel.evalModal_or,
      downInterp_eq_self ((M.lat w).supClosed (M.evalModal_mem w φ) (M.evalModal_mem w ψ))]
  | neg φ ih =>
    rw [toModalBallFormula_neg, evalModalBall_neg_eq, ih, MLModel.evalModal_neg,
      ← M.toMLFrame.eightFourSubalg_latIdx w]
    refine (downInterp_eq_self (compl_mem_eightFourSubalg ?_)).symm
    rw [M.toMLFrame.eightFourSubalg_latIdx w]
    exact M.evalModal_mem w φ
  | box φ ih =>
    rw [toModalBallFormula_box, MLModel.evalModalBall_box, MLModel.evalModal_box]
    congr 1
    ext x
    simp only [Set.mem_image]
    refine ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, by rw [← ih u]; exact hx⟩,
      fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, by rw [ih u]; exact hx⟩⟩
  | dia φ ih =>
    rw [toModalBallFormula_dia, evalModalBall_dia_eq, MLModel.evalModal_dia,
      ← M.toMLFrame.eightFourSubalg_latIdx w]
    have hmem : (M.evalModal w φ.neg.box)ᶜ ∈ eightFourSubalg (M.toMLFrame.latIdx w) := by
      refine compl_mem_eightFourSubalg ?_
      rw [M.toMLFrame.eightFourSubalg_latIdx w]
      exact M.evalModal_mem w φ.neg.box
    rw [M.toMLFrame.eightFourSubalg_latIdx w] at hmem ⊢
    rw [downInterp_eq_self hmem]
    congr 1
    have hneg : ∀ u : W,
        M.evalModalBall u (toModalBallFormula p₀ φ).neg = M.evalModal u φ.neg := fun u ↦ by
      rw [evalModalBall_neg_eq, ih u, MLModel.evalModal_neg,
        ← M.toMLFrame.eightFourSubalg_latIdx u]
      refine (downInterp_eq_self (compl_mem_eightFourSubalg ?_)).symm
      rw [M.toMLFrame.eightFourSubalg_latIdx u]
      exact M.evalModal_mem u φ
    rw [MLModel.evalModalBall_box, MLModel.evalModal_box]
    congr 1
    ext x
    simp [hneg]

/-- Propositional substitution `Φ.substModal` evaluates at world $w$ identically to
`BallFormula.eval` on `Bool × Bool` embedded via `boolPairToEightFour (M.latIdx w)`. -/
theorem FourEightModel.evalModalBall_substModal (M : FourEightModel W Var) (w : W)
    (Φ : BallFormula (ModalBallFormula Var)) :
    M.evalModalBall w Φ.substModal =
      boolPairToEightFour (M.toMLFrame.latIdx w)
        (Φ.eval (fun ψ ↦ eightFourToBoolPair (M.toMLFrame.latIdx w) (M.evalModalBall w ψ))) := by
  induction Φ with
  | var ψ =>
    simp only [BallFormula.substModal_var, BallFormula.eval_var]
    refine (boolPairToEightFour_eightFourToBoolPair ?_).symm
    rw [M.toMLFrame.eightFourSubalg_latIdx w]
    exact M.evalModalBall_mem w ψ
  | neg Φ ih =>
    rw [BallFormula.substModal_neg, evalModalBall_neg_eq, ih, BallFormula.eval_neg,
      boolPairToEightFour_compl]
  | ball Φ ih =>
    rw [BallFormula.substModal_ball, MLModel.evalModalBall_ball, ih, BallFormula.eval_ball,
      boolPairToEightFour_ballOp]
  | and Φ Ψ ih₁ ih₂ =>
    rw [BallFormula.substModal_and, evalModalBall_and_eq, ih₁, ih₂, BallFormula.eval_and,
      boolPairToEightFour_inf]
  | or Φ Ψ ih₁ ih₂ =>
    rw [BallFormula.substModal_or, evalModalBall_or_eq, ih₁, ih₂, BallFormula.eval_or,
      boolPairToEightFour_sup]

end FourEightSemantics

end Papers.arxiv_2602_20287
