module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.CycleSet
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Pointed Magmas, τ-Groups, Socles, and Magma Automorphisms

Core definitions for Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and Quasi-Linear Cycle
Sets* (`arXiv:2609.20028`), built on canonical `Mathlib` additive abelian groups, permutation
groups, and `PaperLib`'s `YangBaxter.CycleSet`.

## Main declarations

- `PointedMagma`, `PointedMagmaHom`, `PointedMagmaEquiv`, `Submagma`: the category of pointed
  magmas, their automorphisms, generated submagmas, and cyclic pointed magmas (Definitions 2.1,
  4.3).
- `symo`, `addAutSubgroup`, `addAutSubgroupEquiv`: the group $\mathrm{Sym}_0(A)$ of permutations
  of an abelian group $A$ fixing $0$, together with the subgroup $\mathrm{Aut}_{\mathrm{gp}}(A)$.
- `tauMul`, `tauMagma`, `tauLeftPerm`, `tauTilde`: the $\tau$-group binary operation
  $a \cdot_\tau b = \tau(b - a) - \tau(-a)$, its left translations $\pi_a$, and the involution
  $\tilde{\tau}(a) = -\tau(-a)$.
- `socle`, `autMag`, `autMagEquiv`: the socle $\mathrm{Soc}(A, \tau) \le A$ and the magma
  automorphism group $\mathrm{Aut}_{\mathrm{mag}}(A, \tau) \le \mathrm{Sym}_0(A)$.
- `isCycleSetMul_tauMul_iff`, `toCycleSet`: equivalence between $\tau$-group quasi-linear cycle
  sets and `YangBaxter.CycleSet` via $\tau \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$.
- `RumpQuestion`, `ConjectureHoldsFor`, `IsCounterexample`, `IsSpecial`: Question 1.1,
  Conjecture 1.2, Definition 1.3, and Definition 5.4.
-/

public section

namespace Papers.arxiv_2609_20028

/-! ### Pointed magmas, homomorphisms, automorphisms, and submagmas (Definitions 2.1, 4.3) -/

/-- A pointed magma $(X, \cdot, 0)$ consists of a carrier type $X$, a binary operation `mul`,
and a distinguished element `zero` (Definition 2.1(i)). -/
@[ext]
structure PointedMagma (X : Type*) where
  /-- The binary operation on $X$. -/
  mul : X → X → X
  /-- The distinguished element $0 \in X$. -/
  zero : X

/-- A homomorphism of pointed magmas $f : (X, \cdot_X, 0_X) \to (Y, \cdot_Y, 0_Y)$ preserves the
binary operation and the distinguished element (Definition 2.1(ii)). -/
structure PointedMagmaHom {X Y : Type*} (M : PointedMagma X) (N : PointedMagma Y) where
  /-- The underlying function $X \to Y$. -/
  toFun : X → Y
  /-- Preservation of the binary operation. -/
  map_mul' : ∀ u v : X, toFun (M.mul u v) = N.mul (toFun u) (toFun v)
  /-- Preservation of the distinguished element. -/
  map_zero' : toFun M.zero = N.zero

namespace PointedMagmaHom

variable {X Y Z : Type*} {M : PointedMagma X} {N : PointedMagma Y} {P : PointedMagma Z}

instance instFunLike : FunLike (PointedMagmaHom M N) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : PointedMagmaHom M N} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : X → Y) (hmul : ∀ u v, f (M.mul u v) = N.mul (f u) (f v))
    (hzero : f M.zero = N.zero) :
    ((⟨f, hmul, hzero⟩ : PointedMagmaHom M N) : X → Y) = f := by rfl

@[simp]
theorem map_mul (f : PointedMagmaHom M N) (u v : X) :
    f (M.mul u v) = N.mul (f u) (f v) := f.map_mul' u v

@[simp]
theorem map_zero (f : PointedMagmaHom M N) : f M.zero = N.zero := f.map_zero'

/-- The identity homomorphism of a pointed magma. -/
def id (M : PointedMagma X) : PointedMagmaHom M M where
  toFun := _root_.id
  map_mul' _ _ := rfl
  map_zero' := rfl

@[simp]
theorem id_apply (x : X) : PointedMagmaHom.id M x = x := by rfl

/-- Composition of pointed magma homomorphisms. -/
def comp (g : PointedMagmaHom N P) (f : PointedMagmaHom M N) : PointedMagmaHom M P where
  toFun x := g (f x)
  map_mul' u v := by rw [f.map_mul, g.map_mul]
  map_zero' := by rw [f.map_zero, g.map_zero]

@[simp]
theorem comp_apply (g : PointedMagmaHom N P) (f : PointedMagmaHom M N) (x : X) :
    g.comp f x = g (f x) := by rfl

end PointedMagmaHom

/-- An isomorphism of pointed magmas is a bijective pointed magma homomorphism
(Section 2.1). -/
structure PointedMagmaEquiv {X Y : Type*} (M : PointedMagma X) (N : PointedMagma Y)
    extends X ≃ Y where
  /-- Preservation of the binary operation. -/
  map_mul' : ∀ u v : X, toFun (M.mul u v) = N.mul (toFun u) (toFun v)
  /-- Preservation of the distinguished element. -/
  map_zero' : toFun M.zero = N.zero

namespace PointedMagmaEquiv

variable {X Y Z : Type*} {M : PointedMagma X} {N : PointedMagma Y} {P : PointedMagma Z}

instance instEquivLike : EquivLike (PointedMagmaEquiv M N) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂
    congr
    exact Equiv.ext (congrFun h₁)

@[ext]
theorem ext {e₁ e₂ : PointedMagmaEquiv M N} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem coe_toEquiv (e : PointedMagmaEquiv M N) : (e.toEquiv : X → Y) = e := by rfl

@[simp]
theorem map_mul (e : PointedMagmaEquiv M N) (u v : X) :
    e (M.mul u v) = N.mul (e u) (e v) := e.map_mul' u v

@[simp]
theorem map_zero (e : PointedMagmaEquiv M N) : e M.zero = N.zero := e.map_zero'

/-- View a pointed magma isomorphism as a pointed magma homomorphism. -/
def toHom (e : PointedMagmaEquiv M N) : PointedMagmaHom M N where
  toFun := e
  map_mul' := e.map_mul'
  map_zero' := e.map_zero'

@[simp]
theorem toHom_apply (e : PointedMagmaEquiv M N) (x : X) : e.toHom x = e x := by rfl

/-- The identity isomorphism of a pointed magma. -/
def refl (M : PointedMagma X) : PointedMagmaEquiv M M where
  toEquiv := Equiv.refl X
  map_mul' _ _ := rfl
  map_zero' := rfl

@[simp]
theorem refl_apply (x : X) : PointedMagmaEquiv.refl M x = x := by rfl

/-- The inverse of a pointed magma isomorphism. -/
def symm (e : PointedMagmaEquiv M N) : PointedMagmaEquiv N M where
  toEquiv := e.toEquiv.symm
  map_mul' u v := by
    apply e.toEquiv.injective
    change e (e.toEquiv.symm (N.mul u v)) = e (M.mul (e.toEquiv.symm u) (e.toEquiv.symm v))
    rw [e.map_mul]
    simp only [← coe_toEquiv, Equiv.apply_symm_apply]
  map_zero' := by
    apply e.toEquiv.injective
    change e (e.toEquiv.symm N.zero) = e M.zero
    rw [e.map_zero]
    simp only [← coe_toEquiv, Equiv.apply_symm_apply]

@[simp]
theorem symm_apply (e : PointedMagmaEquiv M N) (y : Y) :
    e.symm y = e.toEquiv.symm y := by rfl

/-- Composition of pointed magma isomorphisms (`e₁.trans e₂` applies `e₁` then `e₂`). -/
def trans (e₁ : PointedMagmaEquiv M N) (e₂ : PointedMagmaEquiv N P) : PointedMagmaEquiv M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mul' u v := by
    change e₂ (e₁ (M.mul u v)) = P.mul (e₂ (e₁ u)) (e₂ (e₁ v))
    rw [e₁.map_mul, e₂.map_mul]
  map_zero' := by
    change e₂ (e₁ M.zero) = P.zero
    rw [e₁.map_zero, e₂.map_zero]

@[simp]
theorem trans_apply (e₁ : PointedMagmaEquiv M N) (e₂ : PointedMagmaEquiv N P) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- The group structure on automorphisms of a pointed magma, with multiplication given by
function composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (PointedMagmaEquiv M M) where
  one := refl M
  mul e₁ e₂ := e₂.trans e₁
  inv := symm
  mul_assoc e₁ e₂ e₃ := ext fun x ↦ by
    change (e₃.trans (e₂.trans e₁)) x = ((e₃.trans e₂).trans e₁) x
    simp only [trans_apply]
  one_mul e := ext fun x ↦ by
    change (e.trans (refl M)) x = e x
    simp only [trans_apply, refl_apply]
  mul_one e := ext fun x ↦ by
    change ((refl M).trans e) x = e x
    simp only [trans_apply, refl_apply]
  inv_mul_cancel e := ext fun x ↦ by
    change (e.trans e.symm) x = refl M x
    simp only [trans_apply, symm_apply, refl_apply, ← coe_toEquiv, Equiv.symm_apply_apply]

@[simp]
theorem one_apply (x : X) : (1 : PointedMagmaEquiv M M) x = x := by
  change refl M x = x
  rfl

@[simp]
theorem mul_apply (e₁ e₂ : PointedMagmaEquiv M M) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := by
  change (e₂.trans e₁) x = e₁ (e₂ x)
  rfl

@[simp]
theorem inv_apply (e : PointedMagmaEquiv M M) (x : X) : e⁻¹ x = e.symm x := by
  change e.symm x = e.symm x
  rfl

end PointedMagmaEquiv

/-- A pointed submagma of a pointed magma $(X, \cdot, 0)$ is a subset containing $0$ and closed
under $\cdot$ (Definition 2.1(iii)). -/
structure Submagma {X : Type*} (M : PointedMagma X) where
  /-- The underlying carrier set. -/
  carrier : Set X
  /-- Closure under the distinguished element $0$. -/
  zero_mem' : M.zero ∈ carrier
  /-- Closure under the binary operation. -/
  mul_mem' : ∀ ⦃u v : X⦄, u ∈ carrier → v ∈ carrier → M.mul u v ∈ carrier

namespace Submagma

variable {X : Type*} {M : PointedMagma X}

instance instSetLike : SetLike (Submagma M) X where
  coe := carrier
  coe_injective s t h := by cases s; cases t; congr

@[ext]
theorem ext {s t : Submagma M} (h : ∀ x : X, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

@[simp]
theorem mem_carrier {s : Submagma M} {x : X} : x ∈ s.carrier ↔ x ∈ s := Iff.rfl

@[simp]
theorem zero_mem (s : Submagma M) : M.zero ∈ s := s.zero_mem'

theorem mul_mem (s : Submagma M) {u v : X} (hu : u ∈ s) (hv : v ∈ s) : M.mul u v ∈ s :=
  s.mul_mem' hu hv

instance instInfSet : InfSet (Submagma M) where
  sInf S :=
    { carrier := ⋂ s ∈ S, (s : Set X)
      zero_mem' := Set.mem_biInter fun s _ ↦ s.zero_mem
      mul_mem' := fun _ _ hu hv ↦
        Set.mem_biInter fun s hs ↦
          s.mul_mem (Set.mem_iInter₂.mp hu s hs) (Set.mem_iInter₂.mp hv s hs) }

@[simp]
theorem mem_sInf {S : Set (Submagma M)} {x : X} : x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s := by
  change x ∈ ⋂ s ∈ S, (s : Set X) ↔ ∀ s ∈ S, x ∈ s
  exact Set.mem_iInter₂

instance instPartialOrder : PartialOrder (Submagma M) :=
  PartialOrder.lift (fun s : Submagma M ↦ (s : Set X)) SetLike.coe_injective

@[simp]
theorem le_iff {s t : Submagma M} : s ≤ t ↔ ∀ ⦃x : X⦄, x ∈ s → x ∈ t := Iff.rfl

/-- The complete lattice of pointed submagmas of $M$, ordered by inclusion, with `sInf` given by
set-theoretic intersection. -/
instance instCompleteLattice : CompleteLattice (Submagma M) :=
  completeLatticeOfInf (Submagma M) fun _ ↦
    ⟨fun s hs _ hx ↦ (mem_sInf.mp hx) s hs,
     fun _ ht _ hx ↦ mem_sInf.mpr fun _ hs ↦ ht hs hx⟩

@[simp]
theorem coe_top : ((⊤ : Submagma M) : Set X) = Set.univ := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
  exact (le_top (a :=
    ({ carrier := Set.univ
       zero_mem' := Set.mem_univ _
       mul_mem' := fun _ _ _ _ ↦ Set.mem_univ _ } : Submagma M))) (Set.mem_univ x)

@[simp]
theorem mem_top (x : X) : x ∈ (⊤ : Submagma M) := by
  rw [← SetLike.mem_coe, coe_top]
  exact Set.mem_univ x

@[simp]
theorem mem_inf {s t : Submagma M} {x : X} : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := by
  constructor
  · intro hx
    exact ⟨(inf_le_left : s ⊓ t ≤ s) hx, (inf_le_right : s ⊓ t ≤ t) hx⟩
  · rintro ⟨hs, ht⟩
    let B : Submagma M :=
      { carrier := (s : Set X) ∩ (t : Set X)
        zero_mem' := ⟨s.zero_mem, t.zero_mem⟩
        mul_mem' := fun _ _ hu hv ↦ ⟨s.mul_mem hu.1 hv.1, t.mul_mem hu.2 hv.2⟩ }
    have hle : B ≤ s ⊓ t := le_inf (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    exact hle ⟨hs, ht⟩

/-- The submagma generated by a subset $S \subseteq X$ is the smallest submagma containing $S$
(Definition 4.3). -/
def closure (M : PointedMagma X) (S : Set X) : Submagma M :=
  sInf {B : Submagma M | S ⊆ (B : Set X)}

theorem closure_def (M : PointedMagma X) (S : Set X) :
    closure M S = sInf {B : Submagma M | S ⊆ (B : Set X)} := by rfl

theorem subset_closure (M : PointedMagma X) (S : Set X) : S ⊆ (closure M S : Set X) := by
  intro x hx
  exact mem_sInf.mpr fun B hB ↦ hB hx

theorem closure_le {S : Set X} {B : Submagma M} : closure M S ≤ B ↔ S ⊆ (B : Set X) :=
  ⟨fun h _ hx ↦ h (subset_closure M S hx), fun h ↦ sInf_le h⟩

theorem mem_closure_iff {S : Set X} {x : X} :
    x ∈ closure M S ↔ ∀ B : Submagma M, S ⊆ (B : Set X) → x ∈ B :=
  mem_sInf

/-- Induction principle for membership in the submagma generated by $S$. -/
theorem closure_induction {S : Set X} {p : X → Prop} {x : X} (hx : x ∈ closure M S)
    (hmem : ∀ s ∈ S, p s) (hzero : p M.zero)
    (hmul : ∀ u v, p u → p v → p (M.mul u v)) : p x := by
  let B : Submagma M :=
    { carrier := {y | p y}
      zero_mem' := hzero
      mul_mem' := fun _ _ hu hv ↦ hmul _ _ hu hv }
  exact mem_closure_iff.mp hx B hmem

/-- A submagma $B$ is proper if $B \neq \top$ (Section 2.1). -/
def IsProper (B : Submagma M) : Prop := B ≠ ⊤

theorem isProper_def (B : Submagma M) : B.IsProper = (B ≠ ⊤) := by rfl

@[simp]
theorem isProper_iff (B : Submagma M) : B.IsProper ↔ B ≠ ⊤ := Iff.rfl

/-- A submagma $B$ is nontrivial if its carrier is not $\{0\}$ (Section 2.1). -/
def IsNontrivial (B : Submagma M) : Prop := (B : Set X) ≠ {M.zero}

theorem isNontrivial_def (B : Submagma M) : B.IsNontrivial = ((B : Set X) ≠ {M.zero}) := by rfl

@[simp]
theorem isNontrivial_iff (B : Submagma M) : B.IsNontrivial ↔ (B : Set X) ≠ {M.zero} := Iff.rfl

end Submagma

/-- A pointed magma is cyclic if it is generated by a single element (Definition 4.3). -/
def PointedMagma.IsCyclic {X : Type*} (M : PointedMagma X) : Prop :=
  ∃ a : X, Submagma.closure M {a} = ⊤

theorem PointedMagma.isCyclic_def {X : Type*} (M : PointedMagma X) :
    M.IsCyclic = ∃ a : X, Submagma.closure M {a} = ⊤ := by rfl

@[simp]
theorem PointedMagma.isCyclic_iff {X : Type*} (M : PointedMagma X) :
    M.IsCyclic ↔ ∃ a : X, Submagma.closure M {a} = ⊤ := Iff.rfl

/-! ### $\mathrm{Sym}_0(A)$, $\tau$-groups, socles, and $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ -/

section TauGroups

variable {A : Type*} [AddCommGroup A]

variable (A) in
/-- The group $\mathrm{Sym}_0(A)$ of permutations of $A$ fixing $0$ (Equation (1.5)). -/
def symo : Subgroup (Equiv.Perm A) where
  carrier := {τ : Equiv.Perm A | τ 0 = 0}
  mul_mem' {τ σ} hτ hσ := by
    change τ (σ 0) = 0
    rw [Set.mem_ofPred_eq] at hτ hσ
    rw [hσ, hτ]
  one_mem' := rfl
  inv_mem' {τ} hτ := by
    change τ.symm 0 = 0
    rw [Set.mem_ofPred_eq] at hτ
    exact (Equiv.symm_apply_eq τ).mpr hτ.symm

variable (A) in
theorem symo_eq_stabilizer :
    symo A = MulAction.stabilizer (Equiv.Perm A) (0 : A) := by
  ext τ
  rfl

@[simp]
theorem mem_symo_iff {τ : Equiv.Perm A} : τ ∈ symo A ↔ τ 0 = 0 := by rfl

@[simp]
theorem symo_apply_zero (τ : symo A) : τ.1 0 = 0 := τ.2

@[simp]
theorem symo_symm_apply_zero (τ : symo A) : τ.1.symm 0 = 0 :=
  (Equiv.symm_apply_eq τ.1).mpr τ.2.symm

@[simp]
theorem symo_one_apply (a : A) : ((1 : symo A).1 : A → A) a = a := by rfl

@[simp]
theorem symo_mul_apply (τ σ : symo A) (a : A) : ((τ * σ).1 : A → A) a = τ.1 (σ.1 a) := by rfl

@[simp]
theorem symo_inv_apply (τ : symo A) (a : A) : (τ⁻¹.1 : A → A) a = τ.1.symm a := by rfl

variable (A) in
/-- The negation involution $\mathrm{inv}(x) = -x$ as an element of $\mathrm{Sym}_0(A)$. -/
def negSymo : symo A :=
  ⟨Equiv.neg A, neg_zero⟩

@[simp]
theorem negSymo_apply (a : A) : (negSymo A).1 a = -a := by rfl

@[simp]
theorem negSymo_mul_self : negSymo A * negSymo A = 1 := by
  ext a
  simp

@[simp]
theorem negSymo_inv : (negSymo A)⁻¹ = negSymo A := by
  rw [inv_eq_iff_mul_eq_one, negSymo_mul_self]

variable (A) in
/-- The subgroup $\mathrm{Aut}_{\mathrm{gp}}(A) \le \mathrm{Sym}_0(A)$ of additive group
automorphisms of $A$. -/
def addAutSubgroup : Subgroup (symo A) where
  carrier := {α : symo A | ∀ a b : A, α.1 (a + b) = α.1 a + α.1 b}
  mul_mem' {α β} hα hβ := by
    rw [Set.mem_ofPred_eq] at hα hβ ⊢
    intro a b
    simp only [symo_mul_apply, hβ, hα]
  one_mem' _ _ := rfl
  inv_mem' {α} hα := by
    rw [Set.mem_ofPred_eq] at hα ⊢
    intro a b
    apply α.1.injective
    simp only [symo_inv_apply, Equiv.apply_symm_apply, hα]

@[simp]
theorem mem_addAutSubgroup_iff {α : symo A} :
    α ∈ addAutSubgroup A ↔ ∀ a b : A, α.1 (a + b) = α.1 a + α.1 b := by rfl

theorem addAutSubgroup_map_neg {α : symo A} (hα : α ∈ addAutSubgroup A) (a : A) :
    α.1 (-a) = -α.1 a := by
  have h := hα (-a) a
  rw [neg_add_cancel, symo_apply_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem addAutSubgroup_map_sub {α : symo A} (hα : α ∈ addAutSubgroup A) (a b : A) :
    α.1 (a - b) = α.1 a - α.1 b := by
  rw [sub_eq_add_neg, hα, addAutSubgroup_map_neg hα, ← sub_eq_add_neg]

theorem negSymo_mem_addAutSubgroup : negSymo A ∈ addAutSubgroup A := by
  rw [mem_addAutSubgroup_iff]
  intro a b
  simp [add_comm]

variable (A) in
/-- Canonical group isomorphism between Mathlib's `Multiplicative (AddAut A)` and
`addAutSubgroup A`. -/
def addAutSubgroupEquiv :
    Multiplicative (AddAut A) ≃* addAutSubgroup A where
  toFun α :=
    ⟨⟨(Multiplicative.toAdd α).toEquiv, (Multiplicative.toAdd α).map_zero⟩,
      fun a b ↦ (Multiplicative.toAdd α).map_add a b⟩
  invFun α :=
    Multiplicative.ofAdd
      { toEquiv := α.1.1
        map_add' := α.2 }
  left_inv α := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl
  right_inv α := by
    ext x
    rfl
  map_mul' α β := by
    ext x
    rfl

@[simp]
theorem addAutSubgroupEquiv_apply (α : Multiplicative (AddAut A)) (a : A) :
    ((addAutSubgroupEquiv A α).1.1 : A → A) a = (Multiplicative.toAdd α) a := by rfl

/-- The $\tau$-group binary operation $a \cdot_\tau b = \tau(b - a) - \tau(-a)$
(Equation (1.6)). -/
def tauMul (τ : symo A) (a b : A) : A :=
  τ.1 (b - a) - τ.1 (-a)

theorem tauMul_def (τ : symo A) : tauMul τ = fun a b ↦ τ.1 (b - a) - τ.1 (-a) := by rfl

@[simp]
theorem tauMul_apply (τ : symo A) (a b : A) : tauMul τ a b = τ.1 (b - a) - τ.1 (-a) := by rfl

theorem tauMul_zero_left (τ : symo A) (b : A) : tauMul τ 0 b = τ.1 b := by
  simp [tauMul_apply]

theorem tauMul_zero_right (τ : symo A) (a : A) : tauMul τ a 0 = 0 := by
  simp [tauMul_apply]

/-- The pointed magma $(A, \cdot_\tau, 0)$ associated to a $\tau$-group $(A, \tau)$
(Section 2.2). -/
def tauMagma (τ : symo A) : PointedMagma A where
  mul := tauMul τ
  zero := 0

@[simp]
theorem tauMagma_mul (τ : symo A) (a b : A) : (tauMagma τ).mul a b = tauMul τ a b := by rfl

@[simp]
theorem tauMagma_zero (τ : symo A) : (tauMagma τ).zero = 0 := by rfl

/-- In $(A, \tau)$, the minimal submagma is $\{0\}$ because $0 \cdot_\tau 0 = 0$. -/
@[simp]
theorem tauMagma_bot_carrier (τ : symo A) :
    ((⊥ : Submagma (tauMagma τ)) : Set A) = {0} := by
  apply Set.Subset.antisymm
  · let B : Submagma (tauMagma τ) :=
      { carrier := {0}
        zero_mem' := rfl
        mul_mem' := fun u v hu hv ↦ by
          rw [Set.mem_singleton_iff] at hu hv ⊢
          subst hu; subst hv; simp }
    intro x hx
    exact (bot_le (a := B)) hx
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (⊥ : Submagma (tauMagma τ)).zero_mem

/-- The left translation permutation $\pi_a : b \mapsto a \cdot_\tau b$ (Section 2.2). -/
def tauLeftPerm (τ : symo A) (a : A) : Equiv.Perm A where
  toFun b := tauMul τ a b
  invFun c := τ.1.symm (c + τ.1 (-a)) + a
  left_inv b := by
    simp only [tauMul_apply, sub_add_cancel, Equiv.symm_apply_apply]
  right_inv c := by
    simp only [tauMul_apply, add_sub_cancel_right, Equiv.apply_symm_apply]

@[simp]
theorem tauLeftPerm_apply (τ : symo A) (a b : A) : tauLeftPerm τ a b = tauMul τ a b := by rfl

@[simp]
theorem tauLeftPerm_zero (τ : symo A) : tauLeftPerm τ 0 = τ.1 := by
  ext b
  simp

/-- The permutation $\tilde{\tau} \in \mathrm{Sym}_0(A)$ defined by
$\tilde{\tau}(a) = -\tau(-a)$ (Equation (2.1)). -/
def tauTilde (τ : symo A) : symo A :=
  negSymo A * τ * negSymo A

theorem tauTilde_def (τ : symo A) : tauTilde τ = negSymo A * τ * negSymo A := by rfl

@[simp]
theorem tauTilde_apply (τ : symo A) (a : A) : (tauTilde τ).1 a = -τ.1 (-a) := by rfl

theorem tauMul_self (τ : symo A) (a : A) : tauMul τ a a = (tauTilde τ).1 a := by
  simp [tauMul_apply, tauTilde_apply]

@[simp]
theorem tauTilde_tauTilde (τ : symo A) : tauTilde (tauTilde τ) = τ := by
  ext a
  simp

@[simp]
theorem tauTilde_one : tauTilde (1 : symo A) = 1 := by
  ext a
  simp

@[simp]
theorem tauTilde_mul (τ σ : symo A) : tauTilde (τ * σ) = tauTilde τ * tauTilde σ := by
  ext a
  simp

@[simp]
theorem tauTilde_inv (τ : symo A) : tauTilde τ⁻¹ = (tauTilde τ)⁻¹ := by
  ext a
  simp only [tauTilde_apply, symo_inv_apply]
  apply (tauTilde τ).1.injective
  simp

@[simp]
theorem tauTilde_pow (τ : symo A) (n : ℕ) : tauTilde (τ ^ n) = (tauTilde τ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, tauTilde_mul, ih]

theorem tauTilde_eq_self_of_mem_addAut {α : symo A} (hα : α ∈ addAutSubgroup A) :
    tauTilde α = α := by
  ext a
  simp [addAutSubgroup_map_neg hα]

/-- The socle $\mathrm{Soc}(A, \tau) = \{a \in A : \forall b,\; \tau(b + a) = \tau(b) + \tau(a)\}$
as an additive subgroup of $A$ (Equation (1.8), Rump [2016, Prop. 5]). -/
def socle (τ : symo A) : AddSubgroup A where
  carrier := {a : A | ∀ b : A, τ.1 (b + a) = τ.1 b + τ.1 a}
  zero_mem' b := by simp
  add_mem' {a₁ a₂} ha₁ ha₂ := by
    rw [Set.mem_ofPred_eq] at ha₁ ha₂ ⊢
    intro b
    rw [← add_assoc, ha₂, ha₁, ha₂ a₁, add_assoc]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    intro b
    have h0 : τ.1 (-a) = -τ.1 a := by
      have h1 := ha (-a)
      rw [neg_add_cancel, symo_apply_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    have h2 := ha (b + -a)
    rw [add_assoc, neg_add_cancel, add_zero] at h2
    rw [h0, eq_add_neg_iff_add_eq, ← h2]

@[simp]
theorem mem_socle_iff {τ : symo A} {a : A} :
    a ∈ socle τ ↔ ∀ b : A, τ.1 (b + a) = τ.1 b + τ.1 a := by rfl

theorem mem_socle_iff_tauMul {τ : symo A} {a : A} :
    a ∈ socle τ ↔ ∀ b : A, tauMul τ a b = tauMul τ 0 b := by
  constructor
  · intro ha b
    have hneg : -a ∈ socle τ := (socle τ).neg_mem ha
    have h := hneg b
    rw [tauMul_zero_left, tauMul_apply, sub_eq_add_neg b a, h, add_sub_cancel_right]
  · intro h
    have hsub : ∀ b : A, τ.1 (b - a) = τ.1 b + τ.1 (-a) := fun b ↦ by
      have hb := h b
      rw [tauMul_zero_left, tauMul_apply] at hb
      exact eq_add_of_sub_eq hb
    have hneg : τ.1 (-a) = -τ.1 a := by
      have h1 := hsub a
      rw [sub_self, symo_apply_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    intro b
    have h2 := hsub (b + a)
    rw [add_sub_cancel_right, hneg] at h2
    exact eq_add_of_sub_eq (by rw [sub_eq_add_neg, h2])

theorem mem_socle_iff_sub {τ : symo A} {a : A} :
    a ∈ socle τ ↔ ∀ b : A, τ.1 (b - a) = τ.1 b + τ.1 (-a) := by
  rw [mem_socle_iff_tauMul]
  constructor
  · intro h b
    have hb := h b
    rw [tauMul_zero_left, tauMul_apply] at hb
    exact eq_add_of_sub_eq hb
  · intro h b
    rw [tauMul_zero_left, tauMul_apply, h, add_sub_cancel_right]

theorem socle_eq_top_iff {τ : symo A} : socle τ = ⊤ ↔ τ ∈ addAutSubgroup A := by
  constructor
  · intro h a b
    have hb : b ∈ socle τ := h.symm ▸ trivial
    exact hb a
  · intro h
    ext a
    simp only [mem_socle_iff, AddSubgroup.mem_top, iff_true]
    intro b
    exact h b a

@[simp]
theorem socle_one : socle (1 : symo A) = ⊤ :=
  socle_eq_top_iff.mpr (addAutSubgroup A).one_mem

/-- The magma automorphism group $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ as a subgroup of
$\mathrm{Sym}_0(A)$ (Section 2.2). -/
def autMag (τ : symo A) : Subgroup (symo A) where
  carrier := {σ : symo A | ∀ a b : A, σ.1 (tauMul τ a b) = tauMul τ (σ.1 a) (σ.1 b)}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    intro a b
    simp only [symo_mul_apply, h₂, h₁]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq] at hσ ⊢
    intro a b
    apply σ.1.injective
    simp only [symo_inv_apply, Equiv.apply_symm_apply, hσ]

@[simp]
theorem mem_autMag_iff {τ σ : symo A} :
    σ ∈ autMag τ ↔ ∀ a b : A, σ.1 (tauMul τ a b) = tauMul τ (σ.1 a) (σ.1 b) := by rfl

/-- Canonical group isomorphism between `autMag τ` and the pointed magma automorphism group
`PointedMagmaEquiv (tauMagma τ) (tauMagma τ)`. -/
def autMagEquiv (τ : symo A) :
    autMag τ ≃* PointedMagmaEquiv (tauMagma τ) (tauMagma τ) where
  toFun σ :=
    { toEquiv := σ.1.1
      map_mul' := σ.2
      map_zero' := σ.1.2 }
  invFun e :=
    ⟨⟨e.toEquiv, e.map_zero⟩, e.map_mul⟩
  left_inv σ := by ext x; rfl
  right_inv e := by ext x; rfl
  map_mul' σ₁ σ₂ := by
    ext x
    simp only [PointedMagmaEquiv.mul_apply]
    rfl

@[simp]
theorem autMagEquiv_apply (τ : symo A) (σ : autMag τ) (a : A) :
    autMagEquiv τ σ a = σ.1.1 a := by rfl

/-! ### Equivalence with `YangBaxter.CycleSet` (Section 1, Equation (1.7)) -/

/-- A $\tau$-group $(A, \tau)$ defines a cycle set (in the canonical sense of
`YangBaxter.IsCycleSetMul`) if and only if $\tau \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$
(Equation (1.7), Rump [2016]). -/
theorem isCycleSetMul_tauMul_iff (τ : symo A) :
    YangBaxter.IsCycleSetMul (tauMul τ) ↔ τ ∈ autMag τ := by
  rw [YangBaxter.isCycleSetMul_iff, mem_autMag_iff]
  constructor
  · rintro ⟨_, hcyc⟩ a b
    have h := hcyc 0 a b
    simp only [tauMul_zero_left, tauMul_zero_right] at h
    exact h.symm
  · intro hτ
    refine ⟨fun a ↦ (tauLeftPerm τ a).bijective, fun a b c ↦ ?_⟩
    have h1 := hτ (b - a) (c - a)
    have h2 := hτ (b - a) (-a)
    simp only [tauMul_apply] at h1 h2 ⊢
    have hsub1 : c - a - (b - a) = c - b := by abel
    have hsub2 : -(b - a) = a - b := by abel
    have hsub3 : -a - (b - a) = -b := by abel
    have hsub4 : (τ.1 (c - a) - τ.1 (-a)) - (τ.1 (b - a) - τ.1 (-a)) =
        τ.1 (c - a) - τ.1 (b - a) := by abel
    have hsub5 : -(τ.1 (b - a) - τ.1 (-a)) = τ.1 (-a) - τ.1 (b - a) := by abel
    rw [hsub1, hsub2] at h1
    rw [hsub3, hsub2] at h2
    rw [hsub4, hsub5]
    have hdiff := congrArg₂ (· - ·) h1 h2
    simpa [sub_sub_sub_cancel_right] using hdiff.symm

/-- The canonical `YangBaxter.CycleSet` structure on a quasi-linear cycle set $(A, \tau)$. -/
@[instance_reducible]
def toCycleSet (τ : symo A) (h : τ ∈ autMag τ) : YangBaxter.CycleSet A where
  sigma := tauLeftPerm τ
  cycle_eq := ((isCycleSetMul_tauMul_iff τ).mpr h).2

@[simp]
theorem toCycleSet_sigma_apply (τ : symo A) (h : τ ∈ autMag τ) (a b : A) :
    @YangBaxter.CycleSet.sigma A (toCycleSet τ h) a b = tauMul τ a b := by rfl

/-! ### Question 1.1, Conjecture 1.2, Definition 1.3, and Definition 5.4 -/

/-- A $\tau$-group $(A, \tau)$ is a quasi-linear cycle set iff
$\tau \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ (Section 1, Equation (1.7)). -/
def IsQuasiLinearCycleSet (τ : symo A) : Prop :=
  τ ∈ autMag τ

theorem isQuasiLinearCycleSet_def (τ : symo A) :
    IsQuasiLinearCycleSet τ = (τ ∈ autMag τ) := by rfl

@[simp]
theorem isQuasiLinearCycleSet_iff (τ : symo A) :
    IsQuasiLinearCycleSet τ ↔ τ ∈ autMag τ := Iff.rfl

/-- Question 1.1 (Rump [2016, Problem 2]): does every finite quasi-linear cycle set of size $> 1$
have non-trivial socle? -/
def RumpQuestion.{u} : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Finite A] [Nontrivial A] (τ : symo A),
    IsQuasiLinearCycleSet τ → socle τ ≠ ⊥

theorem rumpQuestion_def.{u} :
    RumpQuestion.{u} =
      (∀ (A : Type u) [AddCommGroup A] [Finite A] [Nontrivial A] (τ : symo A),
        IsQuasiLinearCycleSet τ → socle τ ≠ ⊥) := by rfl

/-- Definition 1.3: $\tau \in \mathrm{Sym}_0(A)$ is a *counterexample for* $A$ if
$\mathrm{Soc}(A, \tau) = \{0\}$ and there exists $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$
with $\mathrm{Soc}(A, \sigma) = \{0\}$. -/
def IsCounterexample (τ : symo A) : Prop :=
  socle τ = ⊥ ∧ ∃ σ : symo A, σ ∈ autMag τ ∧ socle σ = ⊥

theorem isCounterexample_def (τ : symo A) :
    IsCounterexample τ = (socle τ = ⊥ ∧ ∃ σ : symo A, σ ∈ autMag τ ∧ socle σ = ⊥) := by rfl

@[simp]
theorem isCounterexample_iff (τ : symo A) :
    IsCounterexample τ ↔ socle τ = ⊥ ∧ ∃ σ : symo A, σ ∈ autMag τ ∧ socle σ = ⊥ := Iff.rfl

/-- Conjecture 1.2 restricted to a fixed $\tau$-group $(A, \tau)$: every
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ satisfies $\mathrm{Soc}(A, \tau) \neq \{0\}$ or
$\mathrm{Soc}(A, \sigma) \neq \{0\}$. -/
def ConjectureHoldsForPair (τ : symo A) : Prop :=
  ∀ σ ∈ autMag τ, socle τ ≠ ⊥ ∨ socle σ ≠ ⊥

theorem conjectureHoldsForPair_def (τ : symo A) :
    ConjectureHoldsForPair τ = (∀ σ ∈ autMag τ, socle τ ≠ ⊥ ∨ socle σ ≠ ⊥) := by rfl

@[simp]
theorem conjectureHoldsForPair_iff (τ : symo A) :
    ConjectureHoldsForPair τ ↔ ∀ σ ∈ autMag τ, socle τ ≠ ⊥ ∨ socle σ ≠ ⊥ := Iff.rfl

theorem conjectureHoldsForPair_iff_not_isCounterexample (τ : symo A) :
    ConjectureHoldsForPair τ ↔ ¬ IsCounterexample τ := by
  simp only [ConjectureHoldsForPair, IsCounterexample, not_and, not_exists]
  constructor
  · intro h hτ σ hσ
    rcases h σ hσ with hne | hne
    · exact absurd hτ hne
    · exact hne
  · intro h σ hσ
    by_cases hτ : socle τ = ⊥
    · exact Or.inr (h hτ σ hσ)
    · exact Or.inl hτ

variable (A) in
/-- Conjecture 1.2 for an abelian group $A$: for all $\tau, \sigma \in \mathrm{Sym}_0(A)$, if
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ then $\mathrm{Soc}(A, \tau) \neq \{0\}$ or
$\mathrm{Soc}(A, \sigma) \neq \{0\}$. -/
def ConjectureHoldsFor : Prop :=
  ∀ τ σ : symo A, σ ∈ autMag τ → socle τ ≠ ⊥ ∨ socle σ ≠ ⊥

variable (A) in
theorem conjectureHoldsFor_def :
    ConjectureHoldsFor A = (∀ τ σ : symo A, σ ∈ autMag τ → socle τ ≠ ⊥ ∨ socle σ ≠ ⊥) := by rfl

variable (A) in
theorem conjectureHoldsFor_iff_forall_pair :
    ConjectureHoldsFor A ↔ ∀ τ : symo A, ConjectureHoldsForPair τ := Iff.rfl

variable (A) in
/-- Conjecture 1.2 holds for $A$ if and only if there is no counterexample for $A$
(Section 1, after Definition 1.3). -/
theorem conjectureHoldsFor_iff_not_exists_counterexample :
    ConjectureHoldsFor A ↔ ¬ ∃ τ : symo A, IsCounterexample τ := by
  rw [conjectureHoldsFor_iff_forall_pair]
  simp only [conjectureHoldsForPair_iff_not_isCounterexample, not_exists]

/-- Conjecture 1.2 for all nontrivial finite abelian groups implies an affirmative answer to
Rump's Question 1.1 (Section 1). -/
theorem rumpQuestion_of_conjecture.{u}
    (h : ∀ (A : Type u) [AddCommGroup A] [Finite A] [Nontrivial A], ConjectureHoldsFor A) :
    RumpQuestion.{u} := by
  intro A _ _ _ τ hτ
  rcases h A τ τ hτ with hne | hne <;> exact hne

/-- Definition 5.4: $\sigma \in \mathrm{Sym}_0(A)$ is *special* if $\sigma$ has prime-power order
$q^e$ with $q$ prime and $e \ge 2$, and $\mathrm{Soc}(A, \sigma^q) \neq \{0\}$. -/
def IsSpecial (σ : symo A) : Prop :=
  ∃ (q e : ℕ), Nat.Prime q ∧ 2 ≤ e ∧ orderOf σ = q ^ e ∧ socle (σ ^ q) ≠ ⊥

theorem isSpecial_def (σ : symo A) :
    IsSpecial σ =
      (∃ (q e : ℕ), Nat.Prime q ∧ 2 ≤ e ∧ orderOf σ = q ^ e ∧ socle (σ ^ q) ≠ ⊥) := by rfl

@[simp]
theorem isSpecial_iff (σ : symo A) :
    IsSpecial σ ↔
      ∃ (q e : ℕ), Nat.Prime q ∧ 2 ≤ e ∧ orderOf σ = q ^ e ∧ socle (σ ^ q) ≠ ⊥ := Iff.rfl

end TauGroups

end Papers.arxiv_2609_20028
