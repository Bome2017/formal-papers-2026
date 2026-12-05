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

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.CompleteSublattice

/-!
# Many-Logics Modal Structures and $(8\text{-}4)$ Lattice Carriers

This module formalizes the general semantic framework of many-logics modal logic (MLML) over
complete lattices and families of complete sublattices under standard Lean axioms, together with
the two eight-element lattice carriers studied in the four-eight modal setting:

1. The general MLML definitions on `[CompleteLattice L] [Compl L]`: filtered matrix lattices,
   many-logics modal frames (`MLFrame`) and structures (`MLModel`), down- and up-interpretations
   into a `CompleteSublattice L` (`downInterp`, `upInterp`, plus the literal set-comprehension
   discrepancy `upInterpLiteral` and its counterexample on `Bool`), and world/model/frame
   satisfaction for $\mathcal{L}^\Box$ (`ModalFormula`).
2. `EightFourVal`: the symmetric eight-element $\{0, 1\}$-amalgamated ortholattice
   $B_4 \oplus_{0,1} B_4 \oplus_{0,1} B_4$ ($M_6$) with its three four-element complete
   sublattices `eightFourSubalg i` ($i \in \mathrm{Fin}\,3$), each carrying a four-element
   `BooleanAlgebra` structure and Boolean ultrafilter `{⊤, mid i true}`, where cross-subalgebra
   down-interpretation sends all non-extremal values to $\bot$.
3. `LiteralB8` (`Fin 3 → Bool`): the literal eight-element Boolean algebra with its three
   four-element Boolean subalgebras `literalB8Subalg i` and ultrafilter `literalB8Ultrafilter`,
   recording the atom-below-coatom inequality `downInterp (literalB8Subalg 0) z₂ = z₁ ∈ U` used
   in the counterexamples of `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2602_20287.FilteredMatrix`, `Papers.arxiv_2602_20287.MLFrame`,
  `Papers.arxiv_2602_20287.MLModel`: filtered matrix lattices, many-logics modal frames, and
  many-logics modal structures.
- `Papers.arxiv_2602_20287.downInterp`, `Papers.arxiv_2602_20287.upInterp`,
  `Papers.arxiv_2602_20287.upInterpLiteral`,
  `Papers.arxiv_2602_20287.upInterpLiteral_bool_top_ne_top`: down- and up-interpretations into
  complete sublattices and the `Bool` counterexample for the literal inequality direction.
- `Papers.arxiv_2602_20287.MLModel.evalModal`, `Papers.arxiv_2602_20287.MLModel.Satisfies`,
  `Papers.arxiv_2602_20287.MLModel.Valid`, `Papers.arxiv_2602_20287.MLFrame.Valid`:
  $\mathcal{L}^\Box$-valuation and satisfaction in MLML structures and frames.
- `Papers.arxiv_2602_20287.EightFourVal`, `Papers.arxiv_2602_20287.eightFourSubalg`,
  `Papers.arxiv_2602_20287.eightFourDesignated`: the symmetric $(8\text{-}4)$ lattice carrier,
  its three four-valued Boolean sublattices, and designated truth values.
- `Papers.arxiv_2602_20287.LiteralB8`, `Papers.arxiv_2602_20287.literalB8Subalg`,
  `Papers.arxiv_2602_20287.literalB8Ultrafilter`,
  `Papers.arxiv_2602_20287.literalB8_downInterp_coatom_mem_ultrafilter`: the eight-element
  Boolean algebra `Fin 3 → Bool` and its cross-subalgebra down-interpretation behavior.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 3 `\label{MLML}` and
  Section 4 `\label{sec:four-eight-logics}`):
  - Lines 268–278: `FilteredMatrix`.
  - Definition 3.1 (lines 280–287): `MLFrame`.
  - Definition 3.2 (lines 292–298): `MLModel`.
  - Definition 3.3 (`\label{def.down.int}`, lines 303–313): `downInterp`, `upInterp`,
    `downInterp_eq_self`, `upInterp_eq_self`, `upInterpLiteral`,
    `upInterpLiteral_bool_top_ne_top`.
  - Definition 3.4 (`\label{def.valuation.mlms}`, lines 317–330): `MLModel.evalModal`,
    `MLModel.Satisfies`, `MLModel.Valid`, `MLFrame.Valid`.
  - Section 4 lines 339–412: `EightFourVal`, `eightFourSubalg`,
    `LiteralB8`, `literalB8Subalg`.

## Formalization Notes

- Definition 3.3(ii) (`main.tex`, lines 308 and 313): line 308 writes
  $x_{\mathrm{up}}^{L'} = \bigwedge_{L'} \{y \in L' : y \leqslant x\}$, under which $\bot \in L'$
  gives $a_{\mathrm{up}}^{L'} = \bot \neq \top$ at $a = \top$ (`upInterpLiteral_bool_top_ne_top`),
  contradicting line 313 ($a_{\mathrm{down}}^{L'} = a_{\mathrm{up}}^{L'} = a$ for $a \in L'$).
  `upInterp` uses the dual upper set $\{y \in L' : x \leqslant y\}$ (`upInterp_eq_self`); all
  subsequent sections of the paper use only `downInterp`.
- Section 4 (`main.tex`, line 339): see `README.md#formalization-notes` and
  `literalB8_downInterp_coatom_mem_ultrafilter` for the comparison between `LiteralB8`
  (`Fin 3 → Bool`) and the $\{0, 1\}$-amalgamated lattice `EightFourVal`.
-/

public section

namespace Papers.arxiv_2602_20287

universe u v w

/-! ### Filtered matrix lattices and down- and up-interpretations -/

/-- A filtered matrix lattice $\langle L, D \rangle$ consisting of a complete lattice $L$ with a
unary negation/complement operation and a set $D \subseteq L$ of designated values. -/
structure FilteredMatrix (L : Type v) [CompleteLattice L] [Compl L] where
  /-- Set of designated truth values $D \subseteq L$. -/
  designated : Set L

/-- Submatrix designated set $D \cap L_0$ induced on a complete sublattice $L_0 \subseteq L$. -/
def FilteredMatrix.inducedDesignated {L : Type v} [CompleteLattice L] [Compl L]
    (M : FilteredMatrix L) (L₀ : CompleteSublattice L) : Set L₀ :=
  {x : L₀ | (x : L) ∈ M.designated}

section Interpretations

variable {L : Type v} [CompleteLattice L]

/-- Down-interpretation $x_{\mathrm{down}}^{L'} = \bigvee_{L'} \{y \in L' : y \le x\}$ of an
element $x \in L$ in a complete sublattice $L' \subseteq L$. -/
def downInterp (L' : CompleteSublattice L) (x : L) : L :=
  ((sSup {y : L' | (y : L) ≤ x} : L') : L)

lemma downInterp_def (L' : CompleteSublattice L) (x : L) :
    downInterp L' x = ((sSup {y : L' | (y : L) ≤ x} : L') : L) := by rfl

theorem downInterp_eq_sSup (L' : CompleteSublattice L) (x : L) :
    downInterp L' x = sSup {y : L | y ∈ L' ∧ y ≤ x} := by
  rw [downInterp_def, CompleteSublattice.coe_sSup]
  congr 1
  ext z
  exact ⟨fun ⟨y, hy, hzy⟩ ↦ hzy ▸ ⟨y.2, hy⟩, fun ⟨hzL, hzx⟩ ↦ ⟨⟨z, hzL⟩, hzx, rfl⟩⟩

@[simp]
theorem downInterp_mem (L' : CompleteSublattice L) (x : L) : downInterp L' x ∈ L' :=
  (sSup {y : L' | (y : L) ≤ x} : L').2

theorem downInterp_le (L' : CompleteSublattice L) (x : L) : downInterp L' x ≤ x := by
  rw [downInterp_eq_sSup]
  exact sSup_le fun _ h ↦ h.2

theorem le_downInterp {L' : CompleteSublattice L} {x y : L} (hy : y ∈ L') (hyx : y ≤ x) :
    y ≤ downInterp L' x := by
  rw [downInterp_eq_sSup]
  exact le_sSup ⟨hy, hyx⟩

theorem downInterp_mono (L' : CompleteSublattice L) {x₁ x₂ : L} (h : x₁ ≤ x₂) :
    downInterp L' x₁ ≤ downInterp L' x₂ := by
  rw [downInterp_eq_sSup]
  exact sSup_le fun y hy ↦ le_downInterp hy.1 (hy.2.trans h)

/-- Every element $a \in L'$ is fixed by `downInterp L'`. -/
@[simp, grind =]
theorem downInterp_eq_self {L' : CompleteSublattice L} {a : L} (ha : a ∈ L') :
    downInterp L' a = a :=
  le_antisymm (downInterp_le L' a) (le_downInterp ha le_rfl)

@[simp, grind =]
theorem downInterp_top (L' : CompleteSublattice L) : downInterp L' ⊤ = ⊤ :=
  downInterp_eq_self L'.top_mem

@[simp, grind =]
theorem downInterp_bot (L' : CompleteSublattice L) : downInterp L' ⊥ = ⊥ :=
  downInterp_eq_self L'.bot_mem

/-- Repaired up-interpretation $x_{\mathrm{up}}^{L'} = \bigwedge_{L'} \{y \in L' : x \le y\}$ of
$x \in L$ in a complete sublattice $L' \subseteq L$. -/
def upInterp (L' : CompleteSublattice L) (x : L) : L :=
  ((sInf {y : L' | x ≤ (y : L)} : L') : L)

lemma upInterp_def (L' : CompleteSublattice L) (x : L) :
    upInterp L' x = ((sInf {y : L' | x ≤ (y : L)} : L') : L) := by rfl

theorem upInterp_eq_sInf (L' : CompleteSublattice L) (x : L) :
    upInterp L' x = sInf {y : L | y ∈ L' ∧ x ≤ y} := by
  rw [upInterp_def, CompleteSublattice.coe_sInf]
  congr 1
  ext z
  exact ⟨fun ⟨y, hy, hzy⟩ ↦ hzy ▸ ⟨y.2, hy⟩, fun ⟨hzL, hxz⟩ ↦ ⟨⟨z, hzL⟩, hxz, rfl⟩⟩

@[simp]
theorem upInterp_mem (L' : CompleteSublattice L) (x : L) : upInterp L' x ∈ L' :=
  (sInf {y : L' | x ≤ (y : L)} : L').2

/-- Every element $a \in L'$ satisfies $a_{\mathrm{up}}^{L'} = a$ under `upInterp`. -/
@[simp, grind =]
theorem upInterp_eq_self {L' : CompleteSublattice L} {a : L} (ha : a ∈ L') :
    upInterp L' a = a := by
  rw [upInterp_eq_sInf]
  exact le_antisymm (sInf_le ⟨ha, le_rfl⟩) (le_sInf fun _ h ↦ h.2)

/-- Literal formula $\bigwedge_{L'} \{y \in L' : y \le x\}$ printed in the up-interpretation
clause of the source text. -/
def upInterpLiteral (L' : CompleteSublattice L) (x : L) : L :=
  ((sInf {y : L' | (y : L) ≤ x} : L') : L)

/-- Counterexample showing that the literal inequality $y \le x$ inside $\bigwedge_{L'}$ yields
$\bot = \mathrm{false} \neq \mathrm{true}$ at $x = \mathrm{true} \in \top$ on `Bool`. -/
theorem upInterpLiteral_bool_top_ne_top :
    upInterpLiteral (⊤ : CompleteSublattice Bool) true ≠ true := by
  have hle : upInterpLiteral (⊤ : CompleteSublattice Bool) true ≤ false := by
    rw [upInterpLiteral, CompleteSublattice.coe_sInf]
    exact sInf_le ⟨⟨false, trivial⟩, Bool.false_le true, rfl⟩
  intro h
  rw [h] at hle
  exact absurd hle (by decide)

end Interpretations

/-! ### Many-logics modal frames, structures, and $\mathcal{L}^\Box$-semantics -/

section MLML

variable {L : Type v} [CompleteLattice L] [Compl L]

/-- A many-logics modal frame $\langle W, R, I \rangle$ over a family `LAT` of complete
sublattices of $L$, with nonempty world carrier $W$, accessibility relation $R$, and world-lattice
assignment $I : W \to \mathrm{CompleteSublattice}\,L$ taking values in `LAT`. -/
structure MLFrame (LAT : Set (CompleteSublattice L)) (W : Type w) where
  /-- Nonemptiness of the set of worlds $W$. -/
  nonempty_worlds : Nonempty W
  /-- Accessibility relation $R \subseteq W \times W$. -/
  rel : SetRel W W
  /-- Assignment $I(w)$ of a complete sublattice of $L$ to each world $w \in W$. -/
  lat : W → CompleteSublattice L
  /-- Every assigned lattice $I(w)$ belongs to `LAT`. -/
  lat_mem : ∀ w : W, lat w ∈ LAT

/-- A many-logic modal structure $\langle W, R, I, v \rangle$ over `LAT` extending a frame with an
atomic valuation $v : W \to \mathrm{Var} \to L$ satisfying $v(w, p) \in I(w)$. -/
structure MLModel (LAT : Set (CompleteSublattice L)) (W : Type w) (Var : Type u)
    extends MLFrame LAT W where
  /-- Atomic valuation $v_w(p) \in L$. -/
  val : W → Var → L
  /-- World-sort condition $v_w(p) \in I(w)$. -/
  val_mem : ∀ (w : W) (p : Var), val w p ∈ lat w

namespace MLModel

variable {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}

/-- Recursive evaluation $v_w : \mathrm{Form}(\mathcal{L}^\Box) \to L$ in a many-logic modal
structure $M$ using `downInterp` at each world $w \in W$. -/
def evalModal (M : MLModel LAT W Var) (w : W) : ModalFormula Var → L
  | .var p => M.val w p
  | .top => ⊤
  | .bot => ⊥
  | .neg α => downInterp (M.lat w) (M.evalModal w α)ᶜ
  | .or α β => downInterp (M.lat w) (M.evalModal w α ⊔ M.evalModal w β)
  | .and α β => downInterp (M.lat w) (M.evalModal w α ⊓ M.evalModal w β)
  | .box α => sInf ((fun u ↦ downInterp (M.lat w) (M.evalModal u α)) '' {u : W | (w, u) ∈ M.rel})
  | .dia α =>
      downInterp (M.lat w)
        (sInf ((fun u ↦ downInterp (M.lat w) (downInterp (M.lat u) (M.evalModal u α)ᶜ)) ''
          {u : W | (w, u) ∈ M.rel}))ᶜ

@[simp, grind =]
theorem evalModal_var (M : MLModel LAT W Var) (w : W) (p : Var) :
    M.evalModal w (.var p) = M.val w p := by rfl

@[simp, grind =]
theorem evalModal_top (M : MLModel LAT W Var) (w : W) :
    M.evalModal w .top = ⊤ := by rfl

@[simp, grind =]
theorem evalModal_bot (M : MLModel LAT W Var) (w : W) :
    M.evalModal w .bot = ⊥ := by rfl

@[simp, grind =]
theorem evalModal_neg (M : MLModel LAT W Var) (w : W) (α : ModalFormula Var) :
    M.evalModal w α.neg = downInterp (M.lat w) (M.evalModal w α)ᶜ := by rfl

@[simp, grind =]
theorem evalModal_or (M : MLModel LAT W Var) (w : W) (α β : ModalFormula Var) :
    M.evalModal w (α.or β) = downInterp (M.lat w) (M.evalModal w α ⊔ M.evalModal w β) := by rfl

@[simp, grind =]
theorem evalModal_and (M : MLModel LAT W Var) (w : W) (α β : ModalFormula Var) :
    M.evalModal w (α.and β) = downInterp (M.lat w) (M.evalModal w α ⊓ M.evalModal w β) := by rfl

@[simp, grind =]
theorem evalModal_box (M : MLModel LAT W Var) (w : W) (α : ModalFormula Var) :
    M.evalModal w α.box =
      sInf ((fun u ↦ downInterp (M.lat w) (M.evalModal u α)) '' {u : W | (w, u) ∈ M.rel}) := by
  rfl

@[simp, grind =]
theorem evalModal_dia (M : MLModel LAT W Var) (w : W) (α : ModalFormula Var) :
    M.evalModal w α.dia = downInterp (M.lat w) (M.evalModal w α.neg.box)ᶜ := by rfl

/-- The induced valuation $v_w(\varphi)$ always takes values in $I(w)$. -/
theorem evalModal_mem (M : MLModel LAT W Var) (w : W) (φ : ModalFormula Var) :
    M.evalModal w φ ∈ M.lat w := by
  cases φ with
  | var p => simpa using M.val_mem w p
  | top => simpa using (M.lat w).top_mem
  | bot => simpa using (M.lat w).bot_mem
  | neg _ => simp
  | or _ _ => simp
  | and _ _ => simp
  | box α =>
    rw [evalModal_box]
    refine (M.lat w).sInfClosed ?_
    rintro _ ⟨u, -, rfl⟩
    exact downInterp_mem _ _
  | dia _ => simp

/-- World satisfaction $M, w \vDash \varphi$: $v_w(\varphi) \in D_w = D \cap I(w)$ (equivalently
$v_w(\varphi) \in D$ since $v_w(\varphi) \in I(w)$). -/
def Satisfies (D : Set L) (M : MLModel LAT W Var) (w : W) (φ : ModalFormula Var) : Prop :=
  M.evalModal w φ ∈ D ∩ M.lat w

lemma satisfies_def (D : Set L) (M : MLModel LAT W Var) (w : W) (φ : ModalFormula Var) :
    M.Satisfies D w φ = (M.evalModal w φ ∈ D ∩ M.lat w) := by rfl

@[simp, grind =]
theorem satisfies_iff {D : Set L} {M : MLModel LAT W Var} {w : W} {φ : ModalFormula Var} :
    M.Satisfies D w φ ↔ M.evalModal w φ ∈ D := by
  rw [satisfies_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, M.evalModal_mem w φ⟩⟩

/-- Model validity $M \vDash \varphi$: $M, w \vDash \varphi$ holds at every world $w \in W$. -/
def Valid (D : Set L) (M : MLModel LAT W Var) (φ : ModalFormula Var) : Prop :=
  ∀ w : W, M.Satisfies D w φ

lemma valid_def (D : Set L) (M : MLModel LAT W Var) (φ : ModalFormula Var) :
    M.Valid D φ = ∀ w : W, M.Satisfies D w φ := by rfl

@[simp, grind =]
theorem valid_iff {D : Set L} {M : MLModel LAT W Var} {φ : ModalFormula Var} :
    M.Valid D φ ↔ ∀ w : W, M.evalModal w φ ∈ D := by
  simp [valid_def]

end MLModel

/-- Frame validity $F \vDash \varphi$: $\varphi$ is valid in every many-logic modal structure
based on $F$. -/
def MLFrame.Valid {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (D : Set L) (F : MLFrame LAT W) (φ : ModalFormula Var) : Prop :=
  ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w),
    (MLModel.mk F v hv).Valid D φ

lemma MLFrame.valid_def {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (D : Set L) (F : MLFrame LAT W) (φ : ModalFormula Var) :
    F.Valid D φ = ∀ (v : W → Var → L) (hv : ∀ w p, v w p ∈ F.lat w),
      (MLModel.mk F v hv).Valid D φ := by rfl

end MLML

/-! ### The symmetric $(8\text{-}4)$ lattice `EightFourVal` ($M_6$) -/

/-- Elements of the eight-valued $\{0, 1\}$-amalgamated lattice $M_6$: shared bottom `bot` ($0$),
shared top `top` ($1$), and three pairs of complementary intermediate elements `mid i true` ($z_i$)
and `mid i false` ($-z_i$) for $i \in \mathrm{Fin}\,3$. -/
inductive EightFourVal : Type
  /-- Least truth value $0$. -/
  | bot : EightFourVal
  /-- Greatest truth value $1$. -/
  | top : EightFourVal
  /-- Intermediate truth value $z_i$ (`pos = true`) or $-z_i$ (`pos = false`) in $B_i$. -/
  | mid (idx : Fin 3) (pos : Bool) : EightFourVal
  deriving DecidableEq

namespace EightFourVal

/-- Explicit bijection between `EightFourVal` and `Bool ⊕ (Fin 3 × Bool)`. -/
def equivSum : EightFourVal ≃ Bool ⊕ (Fin 3 × Bool) where
  toFun
    | .bot => .inl false
    | .top => .inl true
    | .mid i b => .inr (i, b)
  invFun
    | .inl false => .bot
    | .inl true => .top
    | .inr (i, b) => .mid i b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (_ | _) | ⟨_, _⟩ <;> rfl

/-- Finite enumeration of `EightFourVal`. -/
instance instFintype : Fintype EightFourVal :=
  Fintype.ofEquiv (Bool ⊕ (Fin 3 × Bool)) equivSum.symm

@[simp]
theorem card_eq_eight : Fintype.card EightFourVal = 8 := by
  rw [Fintype.card_congr equivSum]
  decide

/-- Lattice order on `EightFourVal`: `bot` is least, `top` is greatest, and distinct intermediate
values are incomparable. -/
def leRel (x y : EightFourVal) : Prop :=
  x = .bot ∨ y = .top ∨ x = y

/-- Binary join on `EightFourVal`. -/
def supOp (x y : EightFourVal) : EightFourVal :=
  match x, y with
  | .bot, z => z
  | z, .bot => z
  | .top, _ => .top
  | _, .top => .top
  | .mid i b, .mid j c => if i = j ∧ b = c then .mid i b else .top

/-- Binary meet on `EightFourVal`. -/
def infOp (x y : EightFourVal) : EightFourVal :=
  match x, y with
  | .top, z => z
  | z, .top => z
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid i b, .mid j c => if i = j ∧ b = c then .mid i b else .bot

/-- Orthocomplement on `EightFourVal`: swaps `bot` and `top` and flips `mid i b` to `mid i (!b)`. -/
def complOp : EightFourVal → EightFourVal
  | .bot => .top
  | .top => .bot
  | .mid i b => .mid i (!b)

/-- Bounded lattice structure on `EightFourVal`. -/
instance instLattice : Lattice EightFourVal where
  le := leRel
  lt x y := leRel x y ∧ ¬ leRel y x
  le_refl x := by exact Or.inr (Or.inr rfl)
  le_trans := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) (_ | _ | ⟨k, d⟩) <;>
      (simp only [leRel]; grind)
  le_antisymm := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) <;>
      (simp only [leRel]; grind)
  lt_iff_le_not_ge _ _ := by rfl
  sup := supOp
  le_sup_left := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) <;> (simp only [leRel, supOp]; grind)
  le_sup_right := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) <;> (simp only [leRel, supOp]; grind)
  sup_le := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) (_ | _ | ⟨k, d⟩) <;>
      (simp only [leRel, supOp]; grind)
  inf := infOp
  inf_le_left := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) <;> (simp only [leRel, infOp]; grind)
  inf_le_right := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) <;> (simp only [leRel, infOp]; grind)
  le_inf := by
    rintro (_ | _ | ⟨i, b⟩) (_ | _ | ⟨j, c⟩) (_ | _ | ⟨k, d⟩) <;>
      (simp only [leRel, infOp]; grind)

/-- Bounded order instance on `EightFourVal` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder EightFourVal where
  top := .top
  le_top _ := by exact Or.inr (Or.inl rfl)
  bot := .bot
  bot_le _ := by exact Or.inl rfl

/-- Complement instance on `EightFourVal`. -/
instance instCompl : Compl EightFourVal where
  compl := complOp

@[simp] theorem bot_def : (⊥ : EightFourVal) = .bot := by rfl
@[simp] theorem top_def : (⊤ : EightFourVal) = .top := by rfl
@[simp] theorem compl_bot : (EightFourVal.bot)ᶜ = .top := by rfl
@[simp] theorem compl_top : (EightFourVal.top)ᶜ = .bot := by rfl
@[simp] theorem compl_mid (i : Fin 3) (b : Bool) :
    (.mid i b : EightFourVal)ᶜ = .mid i (!b) := by rfl

@[simp]
theorem sup_mid (i j : Fin 3) (b c : Bool) :
    (.mid i b : EightFourVal) ⊔ .mid j c = if i = j ∧ b = c then .mid i b else .top := by rfl

@[simp]
theorem inf_mid (i j : Fin 3) (b c : Bool) :
    (.mid i b : EightFourVal) ⊓ .mid j c = if i = j ∧ b = c then .mid i b else .bot := by rfl

@[simp]
theorem compl_compl_eq (x : EightFourVal) : xᶜᶜ = x := by
  cases x <;> simp

theorem le_iff (x y : EightFourVal) : x ≤ y ↔ x = .bot ∨ y = .top ∨ x = y := by rfl

/-- Complete lattice structure on the finite bounded lattice `EightFourVal`. -/
noncomputable instance instCompleteLattice : CompleteLattice EightFourVal :=
  Fintype.toCompleteLattice EightFourVal

end EightFourVal

/-- The three four-element complete sublattices $B_0, B_1, B_2$ of `EightFourVal`, with carrier
$\{\bot, \top, z_i, -z_i\}$. -/
noncomputable def eightFourSubalg (i : Fin 3) : CompleteSublattice EightFourVal :=
  CompleteSublattice.mk'
    {x : EightFourVal | x = .bot ∨ x = .top ∨ ∃ b : Bool, x = .mid i b}
    (fun s hs ↦ by
      by_cases htop : EightFourVal.top ∈ s
      · have hle : (⊤ : EightFourVal) ≤ sSup s := le_sSup htop
        exact Or.inr (Or.inl (top_le_iff.mp hle))
      by_cases hboth : EightFourVal.mid i true ∈ s ∧ EightFourVal.mid i false ∈ s
      · have h1 := (EightFourVal.le_iff _ _).mp (le_sSup hboth.1)
        have h2 := (EightFourVal.le_iff _ _).mp (le_sSup hboth.2)
        rcases h1 with h | h | h
        · cases h
        · exact Or.inr (Or.inl h)
        · rcases h2 with h' | h' | h'
          · cases h'
          · exact Or.inr (Or.inl h')
          · rw [← h] at h'; cases h'
      · by_cases ht : EightFourVal.mid i true ∈ s
        · have hf : EightFourVal.mid i false ∉ s := fun hf ↦ hboth ⟨ht, hf⟩
          have hle : sSup s ≤ .mid i true := sSup_le fun y hy ↦ by
            rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
            · exact bot_le
            · exact absurd hy htop
            · exact absurd hy hf
            · exact le_rfl
          exact Or.inr (Or.inr ⟨true, le_antisymm hle (le_sSup ht)⟩)
        · by_cases hf : EightFourVal.mid i false ∈ s
          · have hle : sSup s ≤ .mid i false := sSup_le fun y hy ↦ by
              rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
              · exact bot_le
              · exact absurd hy htop
              · exact le_rfl
              · exact absurd hy ht
            exact Or.inr (Or.inr ⟨false, le_antisymm hle (le_sSup hf)⟩)
          · have hle : sSup s ≤ .bot := sSup_le fun y hy ↦ by
              rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
              · exact le_rfl
              · exact absurd hy htop
              · exact absurd hy hf
              · exact absurd hy ht
            exact Or.inl (le_bot_iff.mp hle))
    (fun s hs ↦ by
      by_cases hbot : EightFourVal.bot ∈ s
      · exact Or.inl (le_bot_iff.mp (sInf_le hbot))
      by_cases hboth : EightFourVal.mid i true ∈ s ∧ EightFourVal.mid i false ∈ s
      · have h1 := (EightFourVal.le_iff _ _).mp (sInf_le hboth.1)
        have h2 := (EightFourVal.le_iff _ _).mp (sInf_le hboth.2)
        rcases h1 with h | h | h
        · exact Or.inl h
        · cases h
        · rcases h2 with h' | h' | h'
          · exact Or.inl h'
          · cases h'
          · rw [h] at h'; cases h'
      · by_cases ht : EightFourVal.mid i true ∈ s
        · have hf : EightFourVal.mid i false ∉ s := fun hf ↦ hboth ⟨ht, hf⟩
          have hge : .mid i true ≤ sInf s := le_sInf fun y hy ↦ by
            rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
            · exact absurd hy hbot
            · exact le_top
            · exact absurd hy hf
            · exact le_rfl
          exact Or.inr (Or.inr ⟨true, le_antisymm (sInf_le ht) hge⟩)
        · by_cases hf : EightFourVal.mid i false ∈ s
          · have hge : .mid i false ≤ sInf s := le_sInf fun y hy ↦ by
              rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
              · exact absurd hy hbot
              · exact le_top
              · exact le_rfl
              · exact absurd hy ht
            exact Or.inr (Or.inr ⟨false, le_antisymm (sInf_le hf) hge⟩)
          · have hge : .top ≤ sInf s := le_sInf fun y hy ↦ by
              rcases hs hy with rfl | rfl | ⟨_ | _, rfl⟩
              · exact absurd hy hbot
              · exact le_rfl
              · exact absurd hy hf
              · exact absurd hy ht
            exact Or.inr (Or.inl (top_le_iff.mp hge)))

@[simp, grind =]
theorem mem_eightFourSubalg_iff {i : Fin 3} {x : EightFourVal} :
    x ∈ eightFourSubalg i ↔ x = .bot ∨ x = .top ∨ ∃ b : Bool, x = .mid i b := by rfl

theorem compl_mem_eightFourSubalg {i : Fin 3} {x : EightFourVal} (hx : x ∈ eightFourSubalg i) :
    xᶜ ∈ eightFourSubalg i := by
  rcases hx with rfl | rfl | ⟨b, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨!b, rfl⟩)

/-- Order isomorphism between each subalgebra `↥(eightFourSubalg i)` and the canonical
four-element Boolean algebra `Bool × Bool`. -/
def eightFourSubalgOrderIso (i : Fin 3) : ↥(eightFourSubalg i) ≃o Bool × Bool where
  toFun x :=
    match x.1 with
    | .bot => (false, false)
    | .top => (true, true)
    | .mid _ true => (true, false)
    | .mid _ false => (false, true)
  invFun p :=
    match p with
    | (false, false) => ⟨.bot, Or.inl rfl⟩
    | (true, true) => ⟨.top, Or.inr (Or.inl rfl)⟩
    | (true, false) => ⟨.mid i true, Or.inr (Or.inr ⟨true, rfl⟩)⟩
    | (false, true) => ⟨.mid i false, Or.inr (Or.inr ⟨false, rfl⟩)⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;> rfl
  right_inv := by
    rintro ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change _ ≤ _ ↔ x ≤ y
    rw [EightFourVal.le_iff]
    rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;>
      rcases hy with rfl | rfl | ⟨_ | _, rfl⟩ <;> simp

/-- Finite enumeration of `↥(eightFourSubalg i)` with cardinality $4$. -/
instance instFintypeEightFourSubalg (i : Fin 3) : Fintype ↥(eightFourSubalg i) :=
  Fintype.ofEquiv (Bool × Bool) (eightFourSubalgOrderIso i).toEquiv.symm

theorem card_eightFourSubalg (i : Fin 3) : Fintype.card ↥(eightFourSubalg i) = 4 := by
  rw [Fintype.card_congr (eightFourSubalgOrderIso i).toEquiv]
  decide

/-- Family `LAT = {B₀, B₁, B₂}` of the three four-valued sublattices of `EightFourVal`. -/
noncomputable def eightFourLAT : Set (CompleteSublattice EightFourVal) :=
  Set.range eightFourSubalg

@[simp, grind =]
theorem mem_eightFourLAT_iff {L' : CompleteSublattice EightFourVal} :
    L' ∈ eightFourLAT ↔ ∃ i : Fin 3, eightFourSubalg i = L' := by rfl

/-- Designated truth values $D = \{1, z_0, z_1, z_2\}$ on `EightFourVal`, whose intersection with
each $B_i$ is the ultrafilter $\{1, z_i\}$. -/
def eightFourDesignated : Set EightFourVal :=
  {x | x = .top ∨ ∃ i : Fin 3, x = .mid i true}

@[simp, grind =]
theorem mem_eightFourDesignated_iff {x : EightFourVal} :
    x ∈ eightFourDesignated ↔ x = .top ∨ ∃ i : Fin 3, x = .mid i true := by rfl

/-- Cross-subalgebra down-interpretation in `EightFourVal` maps every $x \notin B_i$ to $\bot$. -/
theorem downInterp_eightFourSubalg_of_notMem {i : Fin 3} {x : EightFourVal}
    (hx : x ∉ eightFourSubalg i) :
    downInterp (eightFourSubalg i) x = .bot := by
  refine le_bot_iff.mp ?_
  rw [downInterp_eq_sSup]
  refine sSup_le fun y ⟨hyL, hyx⟩ ↦ ?_
  rcases x with _ | _ | ⟨j, b⟩
  · exact absurd (Or.inl rfl) hx
  · exact absurd (Or.inr (Or.inl rfl)) hx
  · have hij : j ≠ i := fun h ↦ hx (Or.inr (Or.inr ⟨b, by subst h; rfl⟩))
    rcases hyL with rfl | rfl | ⟨c, rfl⟩
    · exact le_rfl
    · rcases EightFourVal.le_iff _ _ |>.mp hyx with h | h | h <;> cases h
    · rcases EightFourVal.le_iff _ _ |>.mp hyx with h | h | h
      · cases h
      · cases h
      · injection h with hji _; exact absurd hji.symm hij

@[simp, grind =]
theorem downInterp_eightFourSubalg_mid (i j : Fin 3) (b : Bool) :
    downInterp (eightFourSubalg i) (.mid j b) = if j = i then .mid i b else .bot := by
  split_ifs with h
  · subst h
    exact downInterp_eq_self (Or.inr (Or.inr ⟨b, rfl⟩))
  · refine downInterp_eightFourSubalg_of_notMem fun hm ↦ h ?_
    rcases hm with hc | hc | ⟨c, hc⟩
    · cases hc
    · cases hc
    · cases hc
      rfl

/-! ### Comparison carrier: the literal eight-element Boolean algebra `Fin 3 → Bool` -/

/-- The eight-element Boolean algebra $\mathrm{Fin}\,3 \to \mathrm{Bool}$. -/
abbrev LiteralB8 : Type := Fin 3 → Bool

/-- The $i$-th atom $e_i$ of `LiteralB8`, sending $j \mapsto (j = i)$. -/
def literalB8Atom (i : Fin 3) : LiteralB8 :=
  fun j ↦ decide (j = i)

@[simp]
theorem literalB8Atom_apply (i j : Fin 3) : literalB8Atom i j = decide (j = i) := by rfl

/-- Complete sublattice of `LiteralB8` generated by atom $e_i$ and its complement $e_iᶜ$, forming
the three four-element Boolean subalgebras $\{0, 1, e_i, e_iᶜ\}$ ($i \in \mathrm{Fin}\,3$). -/
noncomputable def literalB8Subalg (i : Fin 3) : CompleteSublattice LiteralB8 :=
  let a : LiteralB8 := literalB8Atom i
  CompleteSublattice.mk'
    {x : LiteralB8 | x = ⊥ ∨ x = ⊤ ∨ x = a ∨ x = aᶜ}
    (fun s hs ↦ by
      by_cases htop : (⊤ : LiteralB8) ∈ s
      · exact Or.inr (Or.inl (top_le_iff.mp (le_sSup htop)))
      by_cases hboth : a ∈ s ∧ aᶜ ∈ s
      · have htop_eq : a ⊔ aᶜ = ⊤ := sup_compl_eq_top
        have hle : ⊤ ≤ sSup s := htop_eq ▸ sup_le (le_sSup hboth.1) (le_sSup hboth.2)
        exact Or.inr (Or.inl (top_le_iff.mp hle))
      · by_cases ha : a ∈ s
        · have hac : aᶜ ∉ s := fun hc ↦ hboth ⟨ha, hc⟩
          have hle : sSup s ≤ a := sSup_le fun y hy ↦ by
            rcases hs hy with rfl | rfl | rfl | rfl
            · exact bot_le
            · exact absurd hy htop
            · exact le_rfl
            · exact absurd hy hac
          exact Or.inr (Or.inr (Or.inl (le_antisymm hle (le_sSup ha))))
        · by_cases hac : aᶜ ∈ s
          · have hle : sSup s ≤ aᶜ := sSup_le fun y hy ↦ by
              rcases hs hy with rfl | rfl | rfl | rfl
              · exact bot_le
              · exact absurd hy htop
              · exact absurd hy ha
              · exact le_rfl
            exact Or.inr (Or.inr (Or.inr (le_antisymm hle (le_sSup hac))))
          · have hle : sSup s ≤ ⊥ := sSup_le fun y hy ↦ by
              rcases hs hy with rfl | rfl | rfl | rfl
              · exact le_rfl
              · exact absurd hy htop
              · exact absurd hy ha
              · exact absurd hy hac
            exact Or.inl (le_bot_iff.mp hle))
    (fun s hs ↦ by
      by_cases hbot : (⊥ : LiteralB8) ∈ s
      · exact Or.inl (le_bot_iff.mp (sInf_le hbot))
      by_cases hboth : a ∈ s ∧ aᶜ ∈ s
      · have hbot_eq : a ⊓ aᶜ = ⊥ := inf_compl_eq_bot
        have hle : sInf s ≤ ⊥ := hbot_eq ▸ le_inf (sInf_le hboth.1) (sInf_le hboth.2)
        exact Or.inl (le_bot_iff.mp hle)
      · by_cases ha : a ∈ s
        · have hac : aᶜ ∉ s := fun hc ↦ hboth ⟨ha, hc⟩
          have hge : a ≤ sInf s := le_sInf fun y hy ↦ by
            rcases hs hy with rfl | rfl | rfl | rfl
            · exact absurd hy hbot
            · exact le_top
            · exact le_rfl
            · exact absurd hy hac
          exact Or.inr (Or.inr (Or.inl (le_antisymm (sInf_le ha) hge)))
        · by_cases hac : aᶜ ∈ s
          · have hge : aᶜ ≤ sInf s := le_sInf fun y hy ↦ by
              rcases hs hy with rfl | rfl | rfl | rfl
              · exact absurd hy hbot
              · exact le_top
              · exact absurd hy ha
              · exact le_rfl
            exact Or.inr (Or.inr (Or.inr (le_antisymm (sInf_le hac) hge)))
          · have hge : ⊤ ≤ sInf s := le_sInf fun y hy ↦ by
              rcases hs hy with rfl | rfl | rfl | rfl
              · exact absurd hy hbot
              · exact le_rfl
              · exact absurd hy ha
              · exact absurd hy hac
            exact Or.inr (Or.inl (top_le_iff.mp hge)))

@[simp, grind =]
theorem mem_literalB8Subalg_iff {i : Fin 3} {x : LiteralB8} :
    x ∈ literalB8Subalg i ↔
      x = ⊥ ∨ x = ⊤ ∨ x = literalB8Atom i ∨ x = (literalB8Atom i)ᶜ := by rfl

/-- Family of the three four-element Boolean subalgebras of `LiteralB8`. -/
noncomputable def literalB8LAT : Set (CompleteSublattice LiteralB8) :=
  Set.range literalB8Subalg

@[simp, grind =]
theorem mem_literalB8LAT_iff {L' : CompleteSublattice LiteralB8} :
    L' ∈ literalB8LAT ↔ ∃ i : Fin 3, literalB8Subalg i = L' := by rfl

/-- Principal ultrafilter on `LiteralB8` generated by `literalB8Atom 0`. -/
def literalB8Ultrafilter : Order.PFilter LiteralB8 :=
  Order.PFilter.principal (literalB8Atom 0)

@[simp]
theorem mem_literalB8Ultrafilter_iff {x : LiteralB8} :
    x ∈ literalB8Ultrafilter ↔ x 0 = true := by
  simp only [literalB8Ultrafilter, Order.PFilter.mem_principal]
  refine ⟨fun h ↦ ?_, fun h0 j ↦ ?_⟩
  · have h0 : true ≤ x 0 := h 0
    cases hx0 : x 0
    · rw [hx0] at h0; exact absurd h0 (by decide)
    · rfl
  · fin_cases j <;> simp [h0]

/-- `literalB8Ultrafilter` is a Boolean ultrafilter on `LiteralB8`. -/
instance instIsUltrafilterLiteralB8 : literalB8Ultrafilter.IsUltrafilter where
  isProper := by
    rw [Order.PFilter.isProper_iff_bot_notMem, mem_literalB8Ultrafilter_iff]
    decide
  mem_or_compl x := by
    simp only [mem_literalB8Ultrafilter_iff, Pi.compl_apply]
    cases x 0 <;> simp

/-- In `LiteralB8`, the designated coatom $z_1 = (\mathrm{literalB8Atom}\,1)ᶜ$ of subalgebra
$B_1$ belongs to `literalB8Ultrafilter`, and its down-interpretation into $B_0$ equals the atom
$z_0 = \mathrm{literalB8Atom}\,0 \in \mathrm{literalB8Ultrafilter}$ rather than $\bot$. -/
theorem literalB8_downInterp_coatom_mem_ultrafilter :
    let z₁ : LiteralB8 := (literalB8Atom 1)ᶜ
    z₁ ∈ literalB8Subalg 1 ∧ z₁ ∉ literalB8Subalg 0 ∧
      z₁ ∈ literalB8Ultrafilter ∧
      downInterp (literalB8Subalg 0) z₁ = literalB8Atom 0 ∧
      downInterp (literalB8Subalg 0) z₁ ∈ literalB8Ultrafilter := by
  intro z₁
  have hmem0 : literalB8Atom 0 ≤ z₁ := by
    intro j; fin_cases j <;> decide
  have heq : downInterp (literalB8Subalg 0) z₁ = literalB8Atom 0 := by
    apply le_antisymm
    · rw [downInterp_eq_sSup]
      refine sSup_le fun y ⟨hy, hyz⟩ ↦ ?_
      rcases hy with rfl | rfl | rfl | rfl
      · exact bot_le
      · exact absurd (hyz 1) (by decide)
      · exact le_rfl
      · exact absurd (hyz 1) (by decide)
    · exact le_downInterp (Or.inr (Or.inr (Or.inl rfl))) hmem0
  refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, heq, ?_⟩
  · rintro (h | h | h | h)
    · have := congr_fun h 0; simp [z₁] at this
    · have := congr_fun h 1; simp [z₁] at this
    · have := congr_fun h 2; simp [z₁] at this
    · have := congr_fun h 0; simp [z₁] at this
  · rw [mem_literalB8Ultrafilter_iff]; decide
  · rw [heq, mem_literalB8Ultrafilter_iff]; decide

end Papers.arxiv_2602_20287
