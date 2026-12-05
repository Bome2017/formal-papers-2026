module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2604_18766.Syntax

/-!
# Swap Structures, Non-Deterministic Matrices, and Restricted Nmatrices

This module defines the semantic carriers of Coniglio and Ongaratto (`arXiv:2604.18766`):
non-deterministic matrices (Nmatrices), restricted Nmatrices (RNmatrices,
Definition `\label{def:RNmatrix}`), the 5-element snapshot domain $\mathbb{B}_1^0$ (`Snapshot3`),
the 3-element snapshot domain $\mathbb{B}_0$ (`Snapshot2`), the swap-structure Nmatrices
$\mathcal{M}_1^0, \mathcal{M}_1^1, \mathcal{M}_1^2, \mathcal{M}_0, \mathcal{M}_0^0,
\mathcal{M}_0^1, \mathcal{M}_1$, and the uniform RNmatrices $\mathcal{R}_n^k$.

## Main definitions

* `NMatrix`, `IsNMatrixVal`, `NMatrixEntails`: non-deterministic matrices over $\Sigma$.
* `RNMatrix`, `RNMatrixEntails`: restricted Nmatrices (Definition `\label{def:RNmatrix}`).
* `Snapshot3`, `D10`: 5-valued snapshot domain $\mathbb{B}_1^0 = \{T, t, b, f, F\}$ and
  designated set $D_1^0 = \{T, t, b\}$ (Definition `\label{semantica_1}`).
* `Snapshot2`, `D0`: 3-valued snapshot domain $\mathbb{B}_0 = \{T, t, F\}$ and designated set
  $D_0 = \{T, t\}$ (Definition `\label{swap-mbCciw}`).
* `nmatrixM10`, `nmatrixM11`, `nmatrixM12`, `nmatrixM0`, `nmatrixM00`, `nmatrixM01`, `nmatrixM1`:
  swap-structure Nmatrices for $L_1^0, L_1^1, L_1^2, \mathrm{mbCciw}, L_0^0, L_0^1, \mathrm{Cbr}$.
* `rnMatrixRn0`, `rnMatrixRn1`, `rnMatrixRn2`, `rnMatrixRnk`: RNmatrices $\mathcal{R}_n^k$.

## Main results

* `Snapshot3.card_eq_five`, `Snapshot2.card_eq_three`: exact finite cardinalities of the domains.
* `NMatrix.soundness_of_axioms`, `RNMatrix.soundness_of_axioms`: general Hilbert soundness criteria.
* `mbCciw_sound_of_bool_clauses`: shared soundness of $\mathrm{mbCciw}$ for all swap-structure
  Nmatrices.
-/

public section

namespace Papers.arxiv_2604_18766

universe u v

/-! ### Non-Deterministic Matrices and Restricted Nmatrices -/

/-- A non-deterministic matrix (Nmatrix) $\mathcal{M} = \langle \mathcal{A}, D \rangle$ over the
LFI signature $\Sigma = \{\neg, \circ, \land, \lor, \to\}$. -/
structure NMatrix (A : Type u) where
  /-- Multioperation interpreting conjunction $\land$. -/
  andOp : A → A → Set A
  /-- Multioperation interpreting disjunction $\lor$. -/
  orOp : A → A → Set A
  /-- Multioperation interpreting implication $\to$. -/
  impOp : A → A → Set A
  /-- Multioperation interpreting negation $\neg$. -/
  negOp : A → Set A
  /-- Multioperation interpreting consistency $\circ$. -/
  circOp : A → Set A
  /-- Set of designated truth values $D \subseteq A$. -/
  designated : Set A

/-- A function $h : \mathcal{L}_\Sigma \to A$ is a valuation over an Nmatrix $\mathcal{M}$
(i.e. $h \in \mathbf{Val}(\mathcal{M})$) if it respects every multioperation of $\mathcal{M}$. -/
structure IsNMatrixVal {A : Type u} {Atom : Type v} (M : NMatrix A)
    (h : Formula Atom → A) : Prop where
  /-- Respects conjunction. -/
  map_and : ∀ α β, h (.and α β) ∈ M.andOp (h α) (h β)
  /-- Respects disjunction. -/
  map_or : ∀ α β, h (.or α β) ∈ M.orOp (h α) (h β)
  /-- Respects implication. -/
  map_imp : ∀ α β, h (.imp α β) ∈ M.impOp (h α) (h β)
  /-- Respects negation. -/
  map_neg : ∀ α, h (.neg α) ∈ M.negOp (h α)
  /-- Respects consistency. -/
  map_circ : ∀ α, h (.circ α) ∈ M.circOp (h α)

/-- Consequence relation $\Gamma \vDash_{\mathcal{M}} \alpha$ associated with an Nmatrix
$\mathcal{M}$. -/
@[expose]
def NMatrixEntails {A : Type u} {Atom : Type v} (M : NMatrix A)
    (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ∀ h : Formula Atom → A, IsNMatrixVal M h →
    (∀ γ ∈ Γ, h γ ∈ M.designated) → h α ∈ M.designated

/-- Definition `\label{def:RNmatrix}`: a restricted Nmatrix (RNmatrix)
$\mathcal{R} = \langle \mathcal{M}, \mathcal{F} \rangle$ based on an Nmatrix $\mathcal{M}$ with
$\mathcal{F} \subseteq \mathbf{Val}(\mathcal{M})$. -/
structure RNMatrix (A : Type u) (Atom : Type v) where
  /-- Underlying Nmatrix $\mathcal{M}$. -/
  base : NMatrix A
  /-- Restricted set of valuations $\mathcal{F} \subseteq \mathbf{Val}(\mathcal{M})$. -/
  restricted : Set (Formula Atom → A)
  /-- Every valuation in $\mathcal{F}$ is a valid valuation over the underlying Nmatrix. -/
  subset_val : ∀ h ∈ restricted, IsNMatrixVal base h

/-- Consequence relation $\Gamma \vDash_{\mathcal{R}} \alpha$ associated with an RNmatrix
$\mathcal{R} = \langle \mathcal{M}, \mathcal{F} \rangle$. -/
@[expose]
def RNMatrixEntails {A : Type u} {Atom : Type v} (R : RNMatrix A Atom)
    (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ∀ h ∈ R.restricted, (∀ γ ∈ Γ, h γ ∈ R.base.designated) → h α ∈ R.base.designated

/-- General soundness theorem for a Hilbert calculus with respect to an Nmatrix: if Modus Ponens
preserves designated values and every axiom is valid, then $\Gamma \vdash_{\mathrm{Ax}} \alpha$
implies $\Gamma \vDash_{\mathcal{M}} \alpha$. -/
theorem NMatrix.soundness_of_axioms {A : Type u} {Atom : Type v} {M : NMatrix A}
    {Ax Γ : Set (Formula Atom)} {α : Formula Atom}
    (hmp : ∀ x y z, z ∈ M.impOp x y → z ∈ M.designated → x ∈ M.designated → y ∈ M.designated)
    (hax : ∀ φ ∈ Ax, ∀ h : Formula Atom → A, IsNMatrixVal M h → h φ ∈ M.designated)
    (hderiv : HilbertDeriv Ax Γ α) : NMatrixEntails M Γ α := by
  intro h hval hΓ
  induction hderiv with
  | prem hmem => exact hΓ _ hmem
  | ax hmem => exact hax _ hmem h hval
  | mp _ _ ih₁ ih₂ => exact hmp _ _ _ (hval.map_imp _ _) ih₁ ih₂

/-- General soundness theorem for a Hilbert calculus with respect to an RNmatrix. -/
theorem RNMatrix.soundness_of_axioms {A : Type u} {Atom : Type v} {R : RNMatrix A Atom}
    {Ax Γ : Set (Formula Atom)} {α : Formula Atom}
    (hmp : ∀ x y z, z ∈ R.base.impOp x y → z ∈ R.base.designated →
      x ∈ R.base.designated → y ∈ R.base.designated)
    (hax : ∀ φ ∈ Ax, ∀ h ∈ R.restricted, h φ ∈ R.base.designated)
    (hderiv : HilbertDeriv Ax Γ α) : RNMatrixEntails R Γ α := by
  intro h hres hΓ
  have hval := R.subset_val h hres
  induction hderiv with
  | prem hmem => exact hΓ _ hmem
  | ax hmem => exact hax _ hmem h hres
  | mp _ _ ih₁ ih₂ => exact hmp _ _ _ (hval.map_imp _ _) ih₁ ih₂

/-- Boolean implication $a \to b = {\sim}a \lor b$ on $\mathbf{2} = \{\mathrm{false},
\mathrm{true}\}$. -/
@[expose]
def boolImp (a b : Bool) : Bool :=
  !a || b

@[simp]
theorem boolImp_true (b : Bool) : boolImp true b = b := by
  cases b <;> rfl

@[simp]
theorem boolImp_false (b : Bool) : boolImp false b = true := rfl

/-- Characterization of `boolImp a b = true`. -/
theorem boolImp_eq_true_iff (a b : Bool) : boolImp a b = true ↔ a = false ∨ b = true := by
  cases a <;> cases b <;> decide

/-- Shared soundness of $\mathrm{mbCciw}$ for any valuation whose first Boolean coordinate satisfies
the standard swap-structure clauses. -/
theorem mbCciw_val_sound {Atom : Type v} {v : Formula Atom → Bool}
    (hand : ∀ α β, v (.and α β) = (v α && v β))
    (hor : ∀ α β, v (.or α β) = (v α || v β))
    (himp : ∀ α β, v (.imp α β) = boolImp (v α) (v β))
    (hneg : ∀ α, (v α || v (.neg α)) = true)
    (hcirc : ∀ α, v (.circ α) = !(v α && v (.neg α)))
    {φ : Formula Atom} (hφ : φ ∈ mbCciwAx) : v φ = true := by
  rcases hφ with ((hcpl | htnd) | hbc1) | hciw
  · cases hcpl with
    | k α β =>
      simp only [himp, boolImp]
      cases v α <;> cases v β <;> rfl
    | s α β γ =>
      simp only [himp, boolImp]
      cases v α <;> cases v β <;> cases v γ <;> rfl
    | andIntro α β =>
      simp only [himp, hand, boolImp]
      cases v α <;> cases v β <;> rfl
    | andLeft α β =>
      simp only [himp, hand, boolImp]
      cases v α <;> cases v β <;> rfl
    | andRight α β =>
      simp only [himp, hand, boolImp]
      cases v α <;> cases v β <;> rfl
    | orLeft α β =>
      simp only [himp, hor, boolImp]
      cases v α <;> cases v β <;> rfl
    | orRight α β =>
      simp only [himp, hor, boolImp]
      cases v α <;> cases v β <;> rfl
    | orElim α β γ =>
      simp only [himp, hor, boolImp]
      cases v α <;> cases v β <;> cases v γ <;> rfl
    | clOrImp α β =>
      simp only [hor, himp, boolImp]
      cases v α <;> cases v β <;> rfl
  · rcases htnd with ⟨α, rfl⟩
    rw [hor, hneg]
  · rcases hbc1 with ⟨α, β, rfl⟩
    simp only [himp, hcirc, boolImp]
    cases v α <;> cases v (.neg α) <;> cases v β <;> rfl
  · rcases hciw with ⟨α, rfl⟩
    simp only [hor, hcirc, hand]
    cases v α <;> cases v (.neg α) <;> rfl

/-! ### 5-Element Snapshot Domain $\mathbb{B}_1^0$ (`Snapshot3`) -/

/-- Definition `\label{semantica_1}`: snapshots in
$\mathbb{B}_1^0 = \{x \in \mathbf{2}^3 : x_1 \lor x_2 = 1 \land x_3 \lor {\sim}(x_1 \land x_2) =
1\}$, representing truth values for $(\alpha, \neg\alpha, \neg\circ\alpha)$. -/
@[ext]
structure Snapshot3 where
  /-- First coordinate $x_1$: value of $\alpha$. -/
  val : Bool
  /-- Second coordinate $x_2$: value of $\neg\alpha$. -/
  negVal : Bool
  /-- Third coordinate $x_3$: value of $\neg\circ\alpha$. -/
  inconsVal : Bool
  /-- Excluded middle constraint $x_1 \lor x_2 = 1$. -/
  val_or_negVal : (val || negVal) = true
  /-- Consistency excluded middle constraint $x_3 \lor {\sim}(x_1 \land x_2) = 1$. -/
  inconsVal_or_not_both : (inconsVal || !(val && negVal)) = true
  deriving DecidableEq

namespace Snapshot3

/-- Reliable truth $T = (1, 0, 0)$. -/
@[expose]
def T : Snapshot3 := ⟨true, false, false, rfl, rfl⟩

/-- Unreliably consistent positive information $t = (1, 0, 1)$. -/
@[expose]
def t : Snapshot3 := ⟨true, false, true, rfl, rfl⟩

/-- Contradictory information $b = (1, 1, 1)$. -/
@[expose]
def b : Snapshot3 := ⟨true, true, true, rfl, rfl⟩

/-- Unreliably consistent negative information $f = (0, 1, 1)$. -/
@[expose]
def f : Snapshot3 := ⟨false, true, true, rfl, rfl⟩

/-- Reliable falsity $F = (0, 1, 0)$. -/
@[expose]
def F : Snapshot3 := ⟨false, true, false, rfl, rfl⟩

@[simp] theorem T_val : T.val = true := rfl
@[simp] theorem T_negVal : T.negVal = false := rfl
@[simp] theorem T_inconsVal : T.inconsVal = false := rfl
@[simp] theorem F_val : F.val = false := rfl
@[simp] theorem F_negVal : F.negVal = true := rfl
@[simp] theorem F_inconsVal : F.inconsVal = false := rfl

instance : Inhabited Snapshot3 := ⟨T⟩

/-- Every element of $\mathbb{B}_1^0$ is one of the five snapshots $T, t, b, f, F$. -/
theorem eq_T_or_t_or_b_or_f_or_F (x : Snapshot3) :
    x = T ∨ x = t ∨ x = b ∨ x = f ∨ x = F := by
  rcases x with ⟨v, nv, iv, h1, h2⟩
  cases v <;> cases nv <;> cases iv
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd h2 (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Finite enumeration of `Snapshot3` via `Fin 5`. -/
@[expose]
def equivFin5 : Snapshot3 ≃ Fin 5 where
  toFun
    | ⟨false, true, false, _, _⟩ => 0
    | ⟨false, true, true, _, _⟩ => 1
    | ⟨true, true, true, _, _⟩ => 2
    | ⟨true, false, true, _, _⟩ => 3
    | ⟨true, false, false, _, _⟩ => 4
  invFun
    | 0 => F
    | 1 => f
    | 2 => b
    | 3 => t
    | 4 => T
  left_inv x := by
    rcases eq_T_or_t_or_b_or_f_or_F x with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl

instance : Fintype Snapshot3 := Fintype.ofEquiv (Fin 5) equivFin5.symm

/-- $\mathbb{B}_1^0$ has cardinality 5. -/
theorem card_eq_five : Fintype.card Snapshot3 = 5 := by
  rw [Fintype.card_congr equivFin5, Fintype.card_fin]

/-- Deterministic consistency operation
$\circ x = ({\sim}(x_1 \land x_2), x_3, x_3 \land {\sim}(x_1 \land x_2))$ on $\mathbb{B}_1^0$. -/
@[expose]
def circDet (x : Snapshot3) : Snapshot3 where
  val := !(x.val && x.negVal)
  negVal := x.inconsVal
  inconsVal := x.inconsVal && !(x.val && x.negVal)
  val_or_negVal := by
    rcases x with ⟨v, nv, iv, h1, h2⟩
    cases v <;> cases nv <;> cases iv <;> first | rfl | exact absurd h2 (by decide)
  inconsVal_or_not_both := by
    cases x.val <;> cases x.negVal <;> cases x.inconsVal <;> rfl

/-- Deterministic negation $\neg(x_1, x_2, x_3) = (x_2, x_1, x_3)$ on $\mathbb{B}_1^0$. -/
@[expose]
def negDet (x : Snapshot3) : Snapshot3 where
  val := x.negVal
  negVal := x.val
  inconsVal := x.inconsVal
  val_or_negVal := by
    rcases x with ⟨v, nv, iv, h1, _⟩
    cases v <;> cases nv <;> first | rfl | exact absurd h1 (by decide)
  inconsVal_or_not_both := by
    rcases x with ⟨v, nv, iv, _, h2⟩
    cases v <;> cases nv <;> cases iv <;> first | rfl | exact absurd h2 (by decide)

@[simp] theorem circDet_T : circDet T = T := rfl
@[simp] theorem circDet_t : circDet t = b := rfl
@[simp] theorem circDet_b : circDet b = F := rfl
@[simp] theorem circDet_f : circDet f = b := rfl
@[simp] theorem circDet_F : circDet F = T := rfl

@[simp] theorem negDet_T : negDet T = F := rfl
@[simp] theorem negDet_t : negDet t = f := rfl
@[simp] theorem negDet_b : negDet b = b := rfl
@[simp] theorem negDet_f : negDet f = t := rfl
@[simp] theorem negDet_F : negDet F = T := rfl

/-- Applying `circDet` three times always yields $T$. -/
@[simp]
theorem circDet_three (x : Snapshot3) : circDet (circDet (circDet x)) = T := by
  rcases eq_T_or_t_or_b_or_f_or_F x with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `negDet` is an involution on $\mathbb{B}_1^0$. -/
@[simp]
theorem negDet_negDet (x : Snapshot3) : negDet (negDet x) = x := by
  ext <;> rfl

end Snapshot3

/-- Set of designated truth values $D_1^0 = \{x \in \mathbb{B}_1^0 : x_1 = 1\} = \{T, t, b\}$. -/
@[expose]
def D10 : Set Snapshot3 :=
  {x | x.val = true}

/-- Membership characterization $D_1^0 = \{T, t, b\}$. -/
theorem mem_D10_iff (x : Snapshot3) : x ∈ D10 ↔ x = .T ∨ x = .t ∨ x = .b := by
  rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F x with rfl | rfl | rfl | rfl | rfl <;>
    simp [D10, Snapshot3.T, Snapshot3.t, Snapshot3.b, Snapshot3.f, Snapshot3.F]

/-- Definition `\label{semantica_1}`: the 5-valued swap-structure Nmatrix
$\mathcal{M}_1^0 = (\mathcal{B}_1^0, D_1^0)$ for $L_1^0$. -/
@[expose]
def nmatrixM10 : NMatrix Snapshot3 where
  andOp x y := {z | z.val = (x.val && y.val)}
  orOp x y := {z | z.val = (x.val || y.val)}
  impOp x y := {z | z.val = boolImp x.val y.val}
  negOp x := {z | z.val = x.negVal}
  circOp x := {Snapshot3.circDet x}
  designated := D10

/-- The 5-valued swap-structure Nmatrix $\mathcal{M}_1^1 = (\mathcal{B}_1^1, D_1^0)$ for $L_1^1$,
restricting negation to $\{z \in \mathbb{B}_1^0 : z_1 = x_2 \land z_2 = x_1\}$. -/
@[expose]
def nmatrixM11 : NMatrix Snapshot3 where
  andOp := nmatrixM10.andOp
  orOp := nmatrixM10.orOp
  impOp := nmatrixM10.impOp
  negOp x := {z | z.val = x.negVal ∧ z.negVal = x.val}
  circOp := nmatrixM10.circOp
  designated := D10

/-- The 5-valued swap-structure Nmatrix $\mathcal{M}_1^2 = (\mathcal{B}_1^2, D_1^0)$ for $L_1^2$,
with deterministic negation $\neg x = \{(x_2, x_1, x_3)\}$. -/
@[expose]
def nmatrixM12 : NMatrix Snapshot3 where
  andOp := nmatrixM10.andOp
  orOp := nmatrixM10.orOp
  impOp := nmatrixM10.impOp
  negOp x := {Snapshot3.negDet x}
  circOp := nmatrixM10.circOp
  designated := D10

/-- Every $\mathcal{M}_1^1$-valuation is an $\mathcal{M}_1^0$-valuation. -/
theorem IsNMatrixVal.of_M11_to_M10 {Atom : Type v} {h : Formula Atom → Snapshot3}
    (hv : IsNMatrixVal nmatrixM11 h) : IsNMatrixVal nmatrixM10 h where
  map_and := hv.map_and
  map_or := hv.map_or
  map_imp := hv.map_imp
  map_neg α := (hv.map_neg α).1
  map_circ := hv.map_circ

/-- Every $\mathcal{M}_1^2$-valuation is an $\mathcal{M}_1^1$-valuation. -/
theorem IsNMatrixVal.of_M12_to_M11 {Atom : Type v} {h : Formula Atom → Snapshot3}
    (hv : IsNMatrixVal nmatrixM12 h) : IsNMatrixVal nmatrixM11 h where
  map_and := hv.map_and
  map_or := hv.map_or
  map_imp := hv.map_imp
  map_neg α := by
    have hneg : h (.neg α) = Snapshot3.negDet (h α) := hv.map_neg α
    rw [hneg]
    exact ⟨rfl, rfl⟩
  map_circ := hv.map_circ

/-! ### 3-Element Snapshot Domain $\mathbb{B}_0$ (`Snapshot2`) -/

/-- Definition `\label{swap-mbCciw}`: snapshots in
$\mathbb{B}_0 = \{x \in \mathbf{2}^2 : x_1 \lor x_2 = 1\} = \{T, t, F\}$, representing truth
values for $(\alpha, \neg\alpha)$. -/
@[ext]
structure Snapshot2 where
  /-- First coordinate $x_1$: value of $\alpha$. -/
  val : Bool
  /-- Second coordinate $x_2$: value of $\neg\alpha$. -/
  negVal : Bool
  /-- Excluded middle constraint $x_1 \lor x_2 = 1$. -/
  val_or_negVal : (val || negVal) = true
  deriving DecidableEq

namespace Snapshot2

/-- True snapshot $T = (1, 0)$. -/
@[expose]
def T : Snapshot2 := ⟨true, false, rfl⟩

/-- Contradictory snapshot $t = (1, 1)$. -/
@[expose]
def t : Snapshot2 := ⟨true, true, rfl⟩

/-- False snapshot $F = (0, 1)$. -/
@[expose]
def F : Snapshot2 := ⟨false, true, rfl⟩

@[simp] theorem T_val : T.val = true := rfl
@[simp] theorem T_negVal : T.negVal = false := rfl
@[simp] theorem t_val : t.val = true := rfl
@[simp] theorem t_negVal : t.negVal = true := rfl
@[simp] theorem F_val : F.val = false := rfl
@[simp] theorem F_negVal : F.negVal = true := rfl

instance : Inhabited Snapshot2 := ⟨T⟩

/-- Every element of $\mathbb{B}_0$ is $T$, $t$, or $F$. -/
theorem eq_T_or_t_or_F (x : Snapshot2) : x = T ∨ x = t ∨ x = F := by
  rcases x with ⟨v, nv, h⟩
  cases v <;> cases nv
  · exact absurd h (by decide)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Finite enumeration of `Snapshot2` via `Fin 3`. -/
@[expose]
def equivFin3 : Snapshot2 ≃ Fin 3 where
  toFun
    | ⟨false, true, _⟩ => 0
    | ⟨true, true, _⟩ => 1
    | ⟨true, false, _⟩ => 2
  invFun
    | 0 => F
    | 1 => t
    | 2 => T
  left_inv x := by
    rcases eq_T_or_t_or_F x with rfl | rfl | rfl <;> rfl
  right_inv
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

instance : Fintype Snapshot2 := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- $\mathbb{B}_0$ has cardinality 3. -/
theorem card_eq_three : Fintype.card Snapshot2 = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Deterministic consistency operation
$\circ x = ({\sim}(x_1 \land x_2), x_1 \land x_2)$ on $\mathbb{B}_0$ (for $L_0^0 = \mathrm{mbCci}$).
-/
@[expose]
def circDet (x : Snapshot2) : Snapshot2 where
  val := !(x.val && x.negVal)
  negVal := x.val && x.negVal
  val_or_negVal := by
    cases x.val <;> cases x.negVal <;> rfl

/-- Deterministic negation $\neg(x_1, x_2) = (x_2, x_1)$ on $\mathbb{B}_0$
(for $\mathrm{Cbr}$ and $L_0^1 = \mathrm{Cie}$). -/
@[expose]
def negDet (x : Snapshot2) : Snapshot2 where
  val := x.negVal
  negVal := x.val
  val_or_negVal := by
    rcases x with ⟨v, nv, h⟩
    cases v <;> cases nv <;> first | rfl | exact absurd h (by decide)

@[simp] theorem circDet_T : circDet T = T := rfl
@[simp] theorem circDet_t : circDet t = F := rfl
@[simp] theorem circDet_F : circDet F = T := rfl

@[simp] theorem negDet_T : negDet T = F := rfl
@[simp] theorem negDet_t : negDet t = t := rfl
@[simp] theorem negDet_F : negDet F = T := rfl

/-- `negDet` is an involution on $\mathbb{B}_0$. -/
@[simp]
theorem negDet_negDet (x : Snapshot2) : negDet (negDet x) = x := by
  ext <;> rfl

end Snapshot2

/-- Set of designated truth values $D_0 = \{x \in \mathbb{B}_0 : x_1 = 1\} = \{T, t\}$. -/
@[expose]
def D0 : Set Snapshot2 :=
  {x | x.val = true}

/-- Membership characterization $D_0 = \{T, t\}$. -/
theorem mem_D0_iff (x : Snapshot2) : x ∈ D0 ↔ x = .T ∨ x = .t := by
  rcases Snapshot2.eq_T_or_t_or_F x with rfl | rfl | rfl <;>
    simp [D0, Snapshot2.T, Snapshot2.t, Snapshot2.F]

/-- Definition `\label{swap-mbCciw}`: the 3-valued swap-structure Nmatrix
$\mathcal{M}_0 = (\mathcal{B}_0, D_0)$ for $\mathrm{mbCciw}$. -/
@[expose]
def nmatrixM0 : NMatrix Snapshot2 where
  andOp x y := {z | z.val = (x.val && y.val)}
  orOp x y := {z | z.val = (x.val || y.val)}
  impOp x y := {z | z.val = boolImp x.val y.val}
  negOp x := {z | z.val = x.negVal}
  circOp x := {z | z.val = !(x.val && x.negVal)}
  designated := D0

/-- Swap-structure Nmatrix $\mathcal{M}_0^0 = (\mathcal{B}_0^0, D_0)$ for
$L_0^0 = \mathrm{mbCci}$, with deterministic $\circ$. -/
@[expose]
def nmatrixM00 : NMatrix Snapshot2 where
  andOp := nmatrixM0.andOp
  orOp := nmatrixM0.orOp
  impOp := nmatrixM0.impOp
  negOp := nmatrixM0.negOp
  circOp x := {Snapshot2.circDet x}
  designated := D0

/-- Swap-structure Nmatrix $\mathcal{M}_0^1 = (\mathcal{B}_0^1, D_0)$ for
$L_0^1 = \mathrm{Cie}$, with deterministic $\circ$ and $\neg$. -/
@[expose]
def nmatrixM01 : NMatrix Snapshot2 where
  andOp := nmatrixM0.andOp
  orOp := nmatrixM0.orOp
  impOp := nmatrixM0.impOp
  negOp x := {Snapshot2.negDet x}
  circOp x := {Snapshot2.circDet x}
  designated := D0

/-- Swap-structure Nmatrix $\mathcal{M}_1$ for $\mathrm{Cbr}$ (used as the base Nmatrix for
$\mathcal{R}_n^k$, $k \ge 1$), obtained from $\mathcal{M}_0$ with deterministic negation
$\neg x = \{(x_2, x_1)\}$. -/
@[expose]
def nmatrixM1 : NMatrix Snapshot2 where
  andOp := nmatrixM0.andOp
  orOp := nmatrixM0.orOp
  impOp := nmatrixM0.impOp
  negOp x := {Snapshot2.negDet x}
  circOp := nmatrixM0.circOp
  designated := D0

/-- Every $\mathcal{M}_0^0$-valuation is an $\mathcal{M}_0$-valuation. -/
theorem IsNMatrixVal.of_M00_to_M0 {Atom : Type v} {h : Formula Atom → Snapshot2}
    (hv : IsNMatrixVal nmatrixM00 h) : IsNMatrixVal nmatrixM0 h where
  map_and := hv.map_and
  map_or := hv.map_or
  map_imp := hv.map_imp
  map_neg := hv.map_neg
  map_circ α := by
    have hc : h (.circ α) = Snapshot2.circDet (h α) := hv.map_circ α
    rw [hc]
    rfl

/-- Every $\mathcal{M}_0^1$-valuation is an $\mathcal{M}_0^0$-valuation. -/
theorem IsNMatrixVal.of_M01_to_M00 {Atom : Type v} {h : Formula Atom → Snapshot2}
    (hv : IsNMatrixVal nmatrixM01 h) : IsNMatrixVal nmatrixM00 h where
  map_and := hv.map_and
  map_or := hv.map_or
  map_imp := hv.map_imp
  map_neg α := by
    have hn : h (.neg α) = Snapshot2.negDet (h α) := hv.map_neg α
    rw [hn]
    rfl
  map_circ := hv.map_circ

/-- Every $\mathcal{M}_1$-valuation is an $\mathcal{M}_0$-valuation. -/
theorem IsNMatrixVal.of_M1_to_M0 {Atom : Type v} {h : Formula Atom → Snapshot2}
    (hv : IsNMatrixVal nmatrixM1 h) : IsNMatrixVal nmatrixM0 h where
  map_and := hv.map_and
  map_or := hv.map_or
  map_imp := hv.map_imp
  map_neg α := by
    have hn : h (.neg α) = Snapshot2.negDet (h α) := hv.map_neg α
    rw [hn]
    rfl
  map_circ := hv.map_circ

/-! ### Uniform RNmatrices $\mathcal{R}_n^k$ -/

/-- RNmatrix restriction condition $(vCc^n)$: if $\vartheta(\circ^n\alpha) \in \{T, F\}$, then
$\vartheta(\circ^{n+1}\alpha) = T$. -/
@[expose]
def SatisfiesVCc {Atom : Type v} (n : ℕ) (h : Formula Atom → Snapshot2) : Prop :=
  ∀ α : Formula Atom,
    (h (Formula.circIter n α) = .T ∨ h (Formula.circIter n α) = .F) →
    h (Formula.circIter (n + 1) α) = .T

/-- RNmatrix restriction condition $(vip^j)$:
$\vartheta(\circ^j\alpha) = \vartheta(\circ^j\neg\alpha)$. -/
@[expose]
def SatisfiesVIp {Atom : Type v} (j : ℕ) (h : Formula Atom → Snapshot2) : Prop :=
  ∀ α : Formula Atom, h (Formula.circIter j α) = h (Formula.circIter j (.neg α))

/-- RNmatrix $\mathcal{R}_n^0 = \langle \mathcal{M}_0, \mathcal{F}_n^0 \rangle$ for $L_n^0$. -/
@[expose]
def rnMatrixRn0 (Atom : Type v) (n : ℕ) : RNMatrix Snapshot2 Atom where
  base := nmatrixM0
  restricted := {h | IsNMatrixVal nmatrixM0 h ∧ SatisfiesVCc n h}
  subset_val _ hh := hh.1

/-- RNmatrix $\mathcal{R}_n^1 = \langle \mathcal{M}_1, \mathcal{F}_n^1 \rangle$ for $L_n^1$. -/
@[expose]
def rnMatrixRn1 (Atom : Type v) (n : ℕ) : RNMatrix Snapshot2 Atom where
  base := nmatrixM1
  restricted := {h | IsNMatrixVal nmatrixM1 h ∧ SatisfiesVCc n h}
  subset_val _ hh := hh.1

/-- RNmatrix $\mathcal{R}_n^2 = \langle \mathcal{M}_1, \mathcal{F}_n^2 \rangle$ for $L_n^2$. -/
@[expose]
def rnMatrixRn2 (Atom : Type v) (n : ℕ) : RNMatrix Snapshot2 Atom where
  base := nmatrixM1
  restricted := {h | IsNMatrixVal nmatrixM1 h ∧ SatisfiesVCc n h ∧ SatisfiesVIp 1 h}
  subset_val _ hh := hh.1

/-- Uniform RNmatrix $\mathcal{R}_n^k$ for all $n, k \in \mathbb{N}$:
- for $k = 0$, $\mathcal{R}_n^0 = \langle \mathcal{M}_0, \mathcal{F}_n^0 \rangle$;
- for $k \ge 1$, $\mathcal{R}_n^k = \langle \mathcal{M}_1, \mathcal{F}_n^k \rangle$ enforcing
  $(vCc^n)$ and $(vip^j)$ for $1 \le j < k$. -/
@[expose]
def rnMatrixRnk (Atom : Type v) (n : ℕ) : ℕ → RNMatrix Snapshot2 Atom
  | 0 => rnMatrixRn0 Atom n
  | k + 1 =>
    { base := nmatrixM1
      restricted := {h | IsNMatrixVal nmatrixM1 h ∧ SatisfiesVCc n h ∧
        ∀ j, 1 ≤ j → j < k + 1 → SatisfiesVIp j h}
      subset_val := fun _ hh => hh.1 }

/-- `rnMatrixRnk Atom n 1` has the exact same restricted valuation set as `rnMatrixRn1 Atom n`. -/
theorem rnMatrixRnk_one_restricted (Atom : Type v) (n : ℕ) :
    (rnMatrixRnk Atom n 1).restricted = (rnMatrixRn1 Atom n).restricted := by
  ext h
  simp only [rnMatrixRnk, rnMatrixRn1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, fun j hj1 hj2 => by omega⟩

/-- `rnMatrixRnk Atom n 2` has the exact same restricted valuation set as `rnMatrixRn2 Atom n`. -/
theorem rnMatrixRnk_two_restricted (Atom : Type v) (n : ℕ) :
    (rnMatrixRnk Atom n 2).restricted = (rnMatrixRn2 Atom n).restricted := by
  ext h
  simp only [rnMatrixRnk, rnMatrixRn2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3 1 le_rfl (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j hj1 hj2 => ?_⟩
    have hj : j = 1 := by omega
    subst hj
    exact h3

end Papers.arxiv_2604_18766
