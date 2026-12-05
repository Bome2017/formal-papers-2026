module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Order.BooleanAlgebra.Basic
public import Papers.arxiv_2606_08176.PartialGelfand
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Swap Algebras of Type (I) and Type (II)

Section 6 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under standard Lean
axioms.

## Main declarations

- `SwapAlgebra`, `SwapAlgebraI`, `SwapAlgebraII`: swap algebras over `SetExtIneq`, swap algebras
  of type `(I)` (`(a ∨ b) ∧ a =_A a`) and type `(II)` (`0_a ∨ b =_A 1_a ∧ b`), bundled `BMap`
  operations, and element predicates (`IsTotalElem`, `IsUnitElem`, `IsInhabitedElem`,
  `IsCoinhabitedElem`).
- `complSetSwapAlgebraI`, `complSetSwapAlgebraII`: type-`(I)` and type-`(II)` swap algebras of
  complemented subsets `ℰ^)( (X)` of an inhabited `X : SetExtIneq`.
- `DivisorCarrier`, `divisorSwapAlgebraI`: the divisor swap algebra `D_m` of type `(I)` for `m > 1`.
- Algebraic laws for general swap algebras, type-`(I)` swap algebras (including the Boolean
  isomorphism `{0, 1} ≃ 𝔻2`), and type-`(II)` swap algebras.
- `SetoidBooleanAlgebra`, `totalExtSet`: setoid Boolean algebras, equivalence with nontrivial
  `BooleanAlgebra` quotients, realization of Boolean algebras as swap algebras of both types,
  and Boolean algebra structure on the total elements `T(A)` of any swap algebra of type `(I)` or
  `(II)`.

## Source correspondence

- Section 6: `\label{def: swapalgebra}`,
  `\label{prp: totala}`.

## Formalization Notes

In `\label{def: swapalgebra}` (`arXiv:2606.08176`), `(swapa_10)` prints only `a =_A 0_a ∨ a`,
omitting the companion neutrality law `0 ∨ a =_A a` (proved for complemented subsets in
`\label{prp: isswapa1}`(iv) and listed as `\label{prp: swapalg1}`(9)). Without `0 ∨ a =_A a`,
the global constants `0, 1` appear only in `0 ≠_A 1` and `-0 =_A 1`, so reassigning `0, 1` to any
complementary pair `(c, -c)` in `D_6` (`c = 2, -c = 3`) satisfies the remaining axioms while
violating `0_0 =_A 0` and `0 ∨ a =_A a`. Here `SwapAlgebra` includes `zero_sup : 0 ∨ a =_A a`.
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Swap algebras and their types -/

/-- A swap algebra `(A, ∨, ∧, 0, 1, -, 0_-, 1_-)` over a set with extensional inequality. -/
structure SwapAlgebra : Type (u + 1) extends SetExtIneq.{u} where
  /-- Join operation `a ∨ b`. -/
  sup : carrier → carrier → carrier
  /-- Meet operation `a ∧ b`. -/
  inf : carrier → carrier → carrier
  /-- Global zero element `0`. -/
  zero : carrier
  /-- Global unit element `1`. -/
  one : carrier
  /-- Swap complement `-a`. -/
  compl : carrier → carrier
  /-- Local zero `0_a`. -/
  zeroOf : carrier → carrier
  /-- Local unit `1_a`. -/
  oneOf : carrier → carrier
  /-- Setoid congruence of `sup`. -/
  sup_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (sup a b) (sup a' b')
  /-- Setoid congruence of `inf`. -/
  inf_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (inf a b) (inf a' b')
  /-- Setoid congruence of `compl`. -/
  compl_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (compl a) (compl a')
  /-- Setoid congruence of `zeroOf`. -/
  zeroOf_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (zeroOf a) (zeroOf a')
  /-- Setoid congruence of `oneOf`. -/
  oneOf_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (oneOf a) (oneOf a')
  /-- Idempotence `a ∨ a =_A a` (`swapa_1`). -/
  sup_idem : ∀ a : carrier, toBSet.eqv (sup a a) a
  /-- Commutativity `a ∨ b =_A b ∨ a` (`swapa_2`). -/
  sup_comm : ∀ a b : carrier, toBSet.eqv (sup a b) (sup b a)
  /-- Associativity `a ∨ (b ∨ c) =_A (a ∨ b) ∨ c` (`swapa_3`). -/
  sup_assoc : ∀ a b c : carrier, toBSet.eqv (sup a (sup b c)) (sup (sup a b) c)
  /-- Left distributivity `a ∨ (b ∧ c) =_A (a ∨ b) ∧ (a ∨ c)` (`swapa_4`). -/
  sup_inf_left : ∀ a b c : carrier, toBSet.eqv (sup a (inf b c)) (inf (sup a b) (sup a c))
  /-- Non-degeneracy `0 ≠_A 1` (`swapa_5`). -/
  zero_ineq_one : ineq zero one
  /-- Complement of zero `-0 =_A 1` (`swapa_6`). -/
  compl_zero : toBSet.eqv (compl zero) one
  /-- Involution `-(-a) =_A a` (`swapa_7`). -/
  compl_compl : ∀ a : carrier, toBSet.eqv (compl (compl a)) a
  /-- De Morgan law `-(a ∨ b) =_A (-a) ∧ (-b)` (`swapa_8`). -/
  compl_sup : ∀ a b : carrier, toBSet.eqv (compl (sup a b)) (inf (compl a) (compl b))
  /-- Local excluded middle `a ∨ (-a) =_A 1_a` (`swapa_9`). -/
  sup_compl_self : ∀ a : carrier, toBSet.eqv (sup a (compl a)) (oneOf a)
  /-- Local non-contradiction `a ∧ (-a) =_A 0_a` (`swapa_9`). -/
  inf_compl_self : ∀ a : carrier, toBSet.eqv (inf a (compl a)) (zeroOf a)
  /-- Global zero neutrality `0 ∨ a =_A a` (`swapa_10`). -/
  zero_sup : ∀ a : carrier, toBSet.eqv (sup zero a) a
  /-- Local zero neutrality `0_a ∨ a =_A a` (`swapa_10`). -/
  zeroOf_sup : ∀ a : carrier, toBSet.eqv (sup (zeroOf a) a) a

/-- Coercion from `SwapAlgebra` to its carrier type. -/
instance instCoeSortSwapAlgebra : CoeSort SwapAlgebra.{u} (Type u) := ⟨fun A ↦ A.carrier⟩

/-- A swap algebra of type `(I)`, satisfying absorption `(a ∨ b) ∧ a =_A a`. -/
structure SwapAlgebraI : Type (u + 1) extends SwapAlgebra.{u} where
  /-- Absorption law `(a ∨ b) ∧ a =_A a` (`swapa_I`). -/
  sup_inf_self : ∀ a b : carrier, toBSet.eqv (inf (sup a b) a) a

/-- Coercion from `SwapAlgebraI` to its carrier type. -/
instance instCoeSortSwapAlgebraI : CoeSort SwapAlgebraI.{u} (Type u) := ⟨fun A ↦ A.carrier⟩

/-- A swap algebra of type `(II)`, satisfying `0_a ∨ b =_A 1_a ∧ b`. -/
structure SwapAlgebraII : Type (u + 1) extends SwapAlgebra.{u} where
  /-- Local zero/unit compatibility `0_a ∨ b =_A 1_a ∧ b` (`swapa_II`). -/
  zeroOf_sup_eq_oneOf_inf : ∀ a b : carrier, toBSet.eqv (sup (zeroOf a) b) (inf (oneOf a) b)

/-- Coercion from `SwapAlgebraII` to its carrier type. -/
instance instCoeSortSwapAlgebraII : CoeSort SwapAlgebraII.{u} (Type u) := ⟨fun A ↦ A.carrier⟩

section SwapAlgebraBMapAndPreds
variable (A : SwapAlgebra.{u})

/-- Join `∨ : A × A → A` bundled as a Bishop map. -/
def SwapAlgebra.supBMap : BMap (A.toBSet.prod A.toBSet) A.toBSet :=
  ⟨fun p ↦ A.sup p.1 p.2, fun _ _ ⟨h₁, h₂⟩ ↦ A.sup_congr h₁ h₂⟩

/-- Meet `∧ : A × A → A` bundled as a Bishop map. -/
def SwapAlgebra.infBMap : BMap (A.toBSet.prod A.toBSet) A.toBSet :=
  ⟨fun p ↦ A.inf p.1 p.2, fun _ _ ⟨h₁, h₂⟩ ↦ A.inf_congr h₁ h₂⟩

/-- Complement `- : A → A` bundled as a Bishop map. -/
def SwapAlgebra.complBMap : BMap A.toBSet A.toBSet := ⟨A.compl, A.compl_congr⟩

/-- Local zero `0_- : A → A` bundled as a Bishop map. -/
def SwapAlgebra.zeroOfBMap : BMap A.toBSet A.toBSet := ⟨A.zeroOf, A.zeroOf_congr⟩

/-- Local unit `1_- : A → A` bundled as a Bishop map. -/
def SwapAlgebra.oneOfBMap : BMap A.toBSet A.toBSet := ⟨A.oneOf, A.oneOf_congr⟩

/-- An element `a ∈ A` is total if `1_a =_A 1`. -/
def SwapAlgebra.IsTotalElem (a : A) : Prop := A.eqv (A.oneOf a) A.one

/-- An element `a ∈ A` is a unit if `a =_A 1_a`. -/
def SwapAlgebra.IsUnitElem (a : A) : Prop := A.eqv a (A.oneOf a)

/-- An element `a ∈ A` is inhabited if `a ≠_A 0_a`. -/
def SwapAlgebra.IsInhabitedElem (a : A) : Prop := A.ineq a (A.zeroOf a)

/-- An element `a ∈ A` is coinhabited (a counit) if `a ≠_A 1_a`. -/
def SwapAlgebra.IsCoinhabitedElem (a : A) : Prop := A.ineq a (A.oneOf a)

end SwapAlgebraBMapAndPreds

/-! ### Complemented subsets as swap algebras of types `(I)` and `(II)` -/

section ComplSetSwapAlgebras

/-- For any inhabited `X : SetExtIneq`, `0_𝑿 ≠_{ℰ^)( (X)} 1_𝑿`. -/
theorem ComplSet.zeroX_ineq_oneX (X : SetExtIneq.{u}) [hX : Nonempty X] :
    ComplSet.Ineq (ComplSet.zeroX X) (ComplSet.oneX X) := by
  obtain ⟨x₀⟩ := hX
  exact (complSetSetExtIneq X).ineq_symm
    ((ComplSet.ineq_zeroX_iff (ComplSet.oneX X)).mpr ⟨x₀, Or.inr (X.eqv_refl x₀)⟩)

/-- Complemented subsets `ℰ^)( (X)` of an inhabited `X : SetExtIneq` with `(∪, ∩)` form a
`SwapAlgebraI`. -/
def complSetSwapAlgebraI (X : SetExtIneq.{u}) [Nonempty X] : SwapAlgebraI.{u} :=
  { toSetExtIneq := complSetSetExtIneq X
    sup := ComplSet.union1
    inf := ComplSet.inter1
    zero := ComplSet.zeroX X
    one := ComplSet.oneX X
    compl := fun (A : ComplSet X.toSetIneq) ↦ -A
    zeroOf := ComplSet.zeroOf
    oneOf := ComplSet.oneOf
    sup_congr := fun (a a' b b' : ComplSet X.toSetIneq) ha hb ↦ by
      change ComplSet.Eqv _ _ at ha hb ⊢
      rw [← ComplSet.ext_iff_eqv] at ha hb ⊢; rw [ha, hb]
    inf_congr := fun (a a' b b' : ComplSet X.toSetIneq) ha hb ↦ by
      change ComplSet.Eqv _ _ at ha hb ⊢
      rw [← ComplSet.ext_iff_eqv] at ha hb ⊢; rw [ha, hb]
    compl_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    zeroOf_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    oneOf_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    sup_idem := fun (A : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by ext x <;> simp)
    sup_comm := fun (A B : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (by ext x <;> simp [or_comm, and_comm])
    sup_assoc := fun (A B C : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (by ext x <;> simp [or_assoc, and_assoc])
    sup_inf_left := fun (A B C : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x <;> simp only [ComplSet.pos_union1, ComplSet.neg_union1, ComplSet.pos_inter1,
        ComplSet.neg_inter1, ExtSet.mem_union, ExtSet.mem_inter] <;> tauto)
    zero_ineq_one := ComplSet.zeroX_ineq_oneX X
    compl_zero := ComplSet.ext_iff_eqv.mp rfl
    compl_compl := fun (_ : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp rfl
    compl_sup := fun (_ _ : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp rfl
    sup_compl_self := fun (A : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x
      · rfl
      · exact ⟨fun ⟨h₀, h₁⟩ ↦ A.disj h₁ h₀, fun hx ↦ False.elim (X.not_ineq_self x hx)⟩)
    inf_compl_self := fun (A : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x
      · exact ⟨fun ⟨h₁, h₀⟩ ↦ A.disj h₁ h₀, fun hx ↦ False.elim (X.not_ineq_self x hx)⟩
      · exact or_comm)
    zero_sup := fun (A : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x
      · exact ⟨fun h ↦ h.elim (fun hx ↦ False.elim (X.not_ineq_self x hx)) id, Or.inr⟩
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨X.eqv_refl x, h⟩⟩)
    zeroOf_sup := fun (A : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x
      · exact ⟨fun h ↦ h.elim (fun hx ↦ False.elim (X.not_ineq_self x hx)) id, Or.inr⟩
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr h, h⟩⟩)
    sup_inf_self := fun (A B : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp (by
      ext x <;> simp only [ComplSet.pos_union1, ComplSet.neg_union1, ComplSet.pos_inter1,
        ComplSet.neg_inter1, ExtSet.mem_union, ExtSet.mem_inter] <;> tauto) }

/-- Complemented subsets `ℰ^)( (X)` of an inhabited `X : SetExtIneq` with `(⊔, ⊓)` form a
`SwapAlgebraII`. -/
def complSetSwapAlgebraII (X : SetExtIneq.{u}) [Nonempty X] : SwapAlgebraII.{u} :=
  { toSetExtIneq := complSetSetExtIneq X
    sup := ComplSet.sup
    inf := ComplSet.inf
    zero := ComplSet.zeroX X
    one := ComplSet.oneX X
    compl := ComplSet.compl
    zeroOf := ComplSet.zeroOf
    oneOf := ComplSet.oneOf
    sup_congr := fun (a a' b b' : ComplSet X.toSetIneq) ha hb ↦ by
      change ComplSet.Eqv _ _ at ha hb ⊢
      rw [← ComplSet.ext_iff_eqv] at ha hb ⊢; rw [ha, hb]
    inf_congr := fun (a a' b b' : ComplSet X.toSetIneq) ha hb ↦ by
      change ComplSet.Eqv _ _ at ha hb ⊢
      rw [← ComplSet.ext_iff_eqv] at ha hb ⊢; rw [ha, hb]
    compl_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    zeroOf_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    oneOf_congr := fun (a a' : ComplSet X.toSetIneq) ha ↦ by
      change ComplSet.Eqv _ _ at ha ⊢
      rw [← ComplSet.ext_iff_eqv] at ha ⊢; rw [ha]
    sup_idem := fun (A : ComplSet X.toSetIneq) ↦ show ComplSet.Eqv (A ⊔ A) A from
      ComplSet.ext_iff_eqv.mp (by
        ext x
        · simp only [ComplSet.pos_sup, ExtSet.mem_union, ExtSet.mem_inter]
          have hA : ¬(x ∈ A.pos ∧ x ∈ A.neg) := fun h ↦ A.not_mem_pos_and_neg h.1 h.2; tauto
        · simp)
    sup_comm := fun (A B : ComplSet X.toSetIneq) ↦ show ComplSet.Eqv (A ⊔ B) (B ⊔ A) from
      ComplSet.ext_iff_eqv.mp (by
        ext x <;> simp only [ComplSet.pos_sup, ComplSet.neg_sup, ExtSet.mem_union,
          ExtSet.mem_inter] <;> tauto)
    sup_assoc := fun (A B C : ComplSet X.toSetIneq) ↦
      show ComplSet.Eqv (A ⊔ (B ⊔ C)) ((A ⊔ B) ⊔ C) from ComplSet.ext_iff_eqv.mp (by
        ext x <;> simp only [ComplSet.pos_sup, ComplSet.neg_sup, ExtSet.mem_union,
          ExtSet.mem_inter] <;> tauto)
    sup_inf_left := fun (A B C : ComplSet X.toSetIneq) ↦
      show ComplSet.Eqv (A ⊔ (B ⊓ C)) ((A ⊔ B) ⊓ (A ⊔ C)) from ComplSet.ext_iff_eqv.mp (by
        ext x <;> simp only [ComplSet.pos_sup, ComplSet.neg_sup, ComplSet.pos_inf,
          ComplSet.neg_inf, ExtSet.mem_union, ExtSet.mem_inter]
        · tauto
        · have hA : ¬(x ∈ A.pos ∧ x ∈ A.neg) := fun h ↦ A.not_mem_pos_and_neg h.1 h.2; tauto)
    zero_ineq_one := ComplSet.zeroX_ineq_oneX X
    compl_zero := ComplSet.ext_iff_eqv.mp rfl
    compl_compl := fun (_ : ComplSet X.toSetIneq) ↦ ComplSet.ext_iff_eqv.mp rfl
    compl_sup := fun (A B : ComplSet X.toSetIneq) ↦
      show ComplSet.Eqv (-(A ⊔ B)) ((-A) ⊓ (-B)) from ComplSet.ext_iff_eqv.mp (by
        ext x <;> simp only [ComplSet.pos_compl, ComplSet.neg_compl, ComplSet.pos_sup,
          ComplSet.neg_sup, ComplSet.pos_inf, ComplSet.neg_inf, ExtSet.mem_union,
          ExtSet.mem_inter]; tauto)
    sup_compl_self := fun (A : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (ComplSet.sup_and_inf_compl_self A).1
    inf_compl_self := fun (A : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (ComplSet.sup_and_inf_compl_self A).2
    zero_sup := fun (A : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (ComplSet.zeroX_and_zeroOf_sup A).1
    zeroOf_sup := fun (A : ComplSet X.toSetIneq) ↦
      ComplSet.ext_iff_eqv.mp (ComplSet.zeroX_and_zeroOf_sup A).2
    zeroOf_sup_eq_oneOf_inf := fun (A B : ComplSet X.toSetIneq) ↦
      show ComplSet.Eqv (ComplSet.zeroOf A ⊔ B) (ComplSet.oneOf A ⊓ B) from
        ComplSet.ext_iff_eqv.mp (by
          ext x <;> (simp only [ComplSet.pos_sup, ComplSet.neg_sup, ComplSet.pos_inf,
            ComplSet.neg_inf, ComplSet.pos_zeroOf, ComplSet.neg_zeroOf, ComplSet.pos_oneOf,
            ComplSet.neg_oneOf, ComplSet.mem_dom, ExtSet.mem_union, ExtSet.mem_inter,
            mem_strongEmpty]; have hn := X.not_ineq_self x; tauto)) }

end ComplSetSwapAlgebras

/-! ### Divisor swap algebra `D_m` -/

/-- Extensional subset `D_m := {n ∈ ℕ | n ∣ m}` of positive divisors of `m`. -/
def divisorExtSet (m : ℕ) : ExtSet natSetExtIneq.toBSet :=
  ⟨fun n ↦ n ∣ m, fun _ _ hxy h ↦ hxy ▸ h⟩

/-- Carrier `{n : ℕ // n ∣ m}` of divisors of `m`. -/
abbrev DivisorCarrier (m : ℕ) : Type := {n : ℕ // n ∈ divisorExtSet m}

/-- For `m > 1`, the divisors `D_m = {n ∈ ℕ | n ∣ m}` form a swap algebra of type `(I)`. -/
def divisorSwapAlgebraI (m : ℕ) (hm : 1 < m) : SwapAlgebraI.{0} :=
  { toSetExtIneq := (divisorExtSet m).toSetExtIneq
    sup := fun (a b : DivisorCarrier m) ↦ ⟨Nat.lcm a.1 b.1, Nat.lcm_dvd a.2 b.2⟩
    inf := fun (a b : DivisorCarrier m) ↦
      ⟨Nat.gcd a.1 b.1, Nat.dvd_trans (Nat.gcd_dvd_left a.1 b.1) a.2⟩
    zero := ⟨1, Nat.one_dvd m⟩
    one := ⟨m, Nat.dvd_refl m⟩
    compl := fun (a : DivisorCarrier m) ↦ ⟨m / a.1, Nat.div_dvd_of_dvd a.2⟩
    zeroOf := fun (a : DivisorCarrier m) ↦
      ⟨Nat.gcd a.1 (m / a.1), Nat.dvd_trans (Nat.gcd_dvd_left _ _) a.2⟩
    oneOf := fun (a : DivisorCarrier m) ↦
      ⟨Nat.lcm a.1 (m / a.1), Nat.lcm_dvd a.2 (Nat.div_dvd_of_dvd a.2)⟩
    sup_congr := fun (a a' b b' : DivisorCarrier m) (ha : a.1 = a'.1) (hb : b.1 = b'.1) ↦
      congrArg₂ Nat.lcm ha hb
    inf_congr := fun (a a' b b' : DivisorCarrier m) (ha : a.1 = a'.1) (hb : b.1 = b'.1) ↦
      congrArg₂ Nat.gcd ha hb
    compl_congr := fun (a a' : DivisorCarrier m) (ha : a.1 = a'.1) ↦ congrArg (m / ·) ha
    zeroOf_congr := fun (a a' : DivisorCarrier m) (ha : a.1 = a'.1) ↦
      show Nat.gcd a.1 (m / a.1) = Nat.gcd a'.1 (m / a'.1) by rw [ha]
    oneOf_congr := fun (a a' : DivisorCarrier m) (ha : a.1 = a'.1) ↦
      show Nat.lcm a.1 (m / a.1) = Nat.lcm a'.1 (m / a'.1) by rw [ha]
    sup_idem := fun (a : DivisorCarrier m) ↦ Nat.lcm_self a.1
    sup_comm := fun (a b : DivisorCarrier m) ↦ Nat.lcm_comm a.1 b.1
    sup_assoc := fun (a b c : DivisorCarrier m) ↦ (Nat.lcm_assoc a.1 b.1 c.1).symm
    sup_inf_left := fun (a b c : DivisorCarrier m) ↦ by
      change Nat.lcm a.1 (Nat.gcd b.1 c.1) = Nat.gcd (Nat.lcm a.1 b.1) (Nat.lcm a.1 c.1)
      have ha : a.1 ≠ 0 := fun h0 ↦ absurd (zero_dvd_iff.mp (h0 ▸ a.2)) (by omega)
      have hb : b.1 ≠ 0 := fun h0 ↦ absurd (zero_dvd_iff.mp (h0 ▸ b.2)) (by omega)
      have hc : c.1 ≠ 0 := fun h0 ↦ absurd (zero_dvd_iff.mp (h0 ▸ c.2)) (by omega)
      have hbc : Nat.gcd b.1 c.1 ≠ 0 := (Nat.gcd_pos_of_pos_left c.1 (Nat.pos_of_ne_zero hb)).ne'
      have hab : Nat.lcm a.1 b.1 ≠ 0 := Nat.lcm_ne_zero ha hb
      have hac : Nat.lcm a.1 c.1 ≠ 0 := Nat.lcm_ne_zero ha hc
      apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ha hbc)
        (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hab)).ne'
      intro p
      simp only [Nat.factorization_lcm ha hbc, Nat.factorization_gcd hb hc,
        Nat.factorization_gcd hab hac, Nat.factorization_lcm ha hb, Nat.factorization_lcm ha hc,
        Finsupp.sup_apply, Finsupp.inf_apply]
      omega
    zero_ineq_one := hm.ne
    compl_zero := Nat.div_one m
    compl_compl := fun (a : DivisorCarrier m) ↦ Nat.div_div_self a.2 (by omega)
    compl_sup := fun (a b : DivisorCarrier m) ↦ by
      change m / Nat.lcm a.1 b.1 = Nat.gcd (m / a.1) (m / b.1)
      have hm0 : m ≠ 0 := by omega
      have ha0 : a.1 ≠ 0 := fun h ↦ hm0 (zero_dvd_iff.mp (h ▸ a.2))
      have hb0 : b.1 ≠ 0 := fun h ↦ hm0 (zero_dvd_iff.mp (h ▸ b.2))
      have hlcm : Nat.lcm a.1 b.1 ∣ m := Nat.lcm_dvd a.2 b.2
      have hl0 : Nat.lcm a.1 b.1 ≠ 0 := Nat.lcm_ne_zero ha0 hb0
      have hda : m / a.1 ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) a.2) (Nat.pos_of_ne_zero ha0)).ne'
      have hdb : m / b.1 ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) b.2) (Nat.pos_of_ne_zero hb0)).ne'
      have hdl : m / Nat.lcm a.1 b.1 ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) hlcm) (Nat.pos_of_ne_zero hl0)).ne'
      apply Nat.eq_of_factorization_eq hdl (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hda)).ne'
      intro p
      simp only [Nat.factorization_div hlcm, Nat.factorization_lcm ha0 hb0,
        Nat.factorization_gcd hda hdb, Nat.factorization_div a.2, Nat.factorization_div b.2,
        Finsupp.tsub_apply, Finsupp.sup_apply, Finsupp.inf_apply]
      omega
    sup_compl_self := fun (_ : DivisorCarrier m) ↦ rfl
    inf_compl_self := fun (_ : DivisorCarrier m) ↦ rfl
    zero_sup := fun (a : DivisorCarrier m) ↦ Nat.lcm_one_left a.1
    zeroOf_sup := fun (a : DivisorCarrier m) ↦ Nat.lcm_eq_right (Nat.gcd_dvd_left _ _)
    sup_inf_self := fun (a b : DivisorCarrier m) ↦ Nat.gcd_eq_right (Nat.dvd_lcm_left a.1 b.1) }

/-! ### Equational theory of general swap algebras -/

section SwapAlgebraLaws
variable (A : SwapAlgebra.{u})

/-- Complement of unit: `-1 =_A 0`. -/
theorem SwapAlgebra.compl_one : A.eqv (A.compl A.one) A.zero :=
  A.eqv_trans (A.compl_congr (A.eqv_symm A.compl_zero)) (A.compl_compl A.zero)

/-- Dual De Morgan law: `-(a ∧ b) =_A (-a) ∨ (-b)`. -/
theorem SwapAlgebra.compl_inf (a b : A) :
    A.eqv (A.compl (A.inf a b)) (A.sup (A.compl a) (A.compl b)) :=
  A.eqv_symm <| A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.compl_congr <| A.eqv_trans (A.compl_sup (A.compl a) (A.compl b))
      (A.inf_congr (A.compl_compl a) (A.compl_compl b))

/-- Meet idempotence: `a ∧ a =_A a`. -/
theorem SwapAlgebra.inf_idem (a : A) : A.eqv (A.inf a a) a :=
  A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.eqv_trans (A.compl_congr (A.eqv_trans (A.compl_inf a a) (A.sup_idem (A.compl a))))
      (A.compl_compl a)

/-- Meet commutativity: `a ∧ b =_A b ∧ a`. -/
theorem SwapAlgebra.inf_comm (a b : A) : A.eqv (A.inf a b) (A.inf b a) :=
  A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.eqv_trans (A.compl_congr (A.eqv_trans (A.compl_inf a b)
      (A.eqv_trans (A.sup_comm _ _) (A.eqv_symm (A.compl_inf b a))))) (A.compl_compl _)

/-- Meet associativity: `a ∧ (b ∧ c) =_A (a ∧ b) ∧ c`. -/
theorem SwapAlgebra.inf_assoc (a b c : A) :
    A.eqv (A.inf a (A.inf b c)) (A.inf (A.inf a b) c) := by
  refine A.eqv_trans (A.eqv_symm (A.compl_compl _)) (A.eqv_trans (A.compl_congr ?_)
    (A.compl_compl _))
  refine A.eqv_trans (A.compl_inf a (A.inf b c)) ?_
  refine A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.compl_inf b c)) ?_
  refine A.eqv_trans (A.sup_assoc _ _ _) ?_
  exact A.eqv_trans (A.sup_congr (A.eqv_symm (A.compl_inf a b)) (A.eqv_refl _))
    (A.eqv_symm (A.compl_inf (A.inf a b) c))

/-- Left distributivity of meet over join: `a ∧ (b ∨ c) =_A (a ∧ b) ∨ (a ∧ c)`. -/
theorem SwapAlgebra.inf_sup_left (a b c : A) :
    A.eqv (A.inf a (A.sup b c)) (A.sup (A.inf a b) (A.inf a c)) := by
  refine A.eqv_trans (A.eqv_symm (A.compl_compl _)) (A.eqv_trans (A.compl_congr ?_)
    (A.compl_compl _))
  refine A.eqv_trans (A.compl_inf a (A.sup b c)) ?_
  refine A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.compl_sup b c)) ?_
  refine A.eqv_trans (A.sup_inf_left _ _ _) ?_
  exact A.eqv_trans (A.inf_congr (A.eqv_symm (A.compl_inf a b)) (A.eqv_symm (A.compl_inf a c)))
    (A.eqv_symm (A.compl_sup _ _))

/-- Complement of local zero: `-0_a =_A 1_a`. -/
theorem SwapAlgebra.compl_zeroOf (a : A) : A.eqv (A.compl (A.zeroOf a)) (A.oneOf a) :=
  A.eqv_trans (A.compl_congr (A.eqv_symm (A.inf_compl_self a))) <|
    A.eqv_trans (A.compl_inf a (A.compl a)) <|
      A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.compl_compl a)) <|
        A.eqv_trans (A.sup_comm _ a) (A.sup_compl_self a)

/-- Complement of local unit: `-1_a =_A 0_a`. -/
theorem SwapAlgebra.compl_oneOf (a : A) : A.eqv (A.compl (A.oneOf a)) (A.zeroOf a) :=
  A.eqv_trans (A.compl_congr (A.eqv_symm (A.compl_zeroOf a))) (A.compl_compl _)

/-- Local zero of complement: `0_{-a} =_A 0_a`. -/
theorem SwapAlgebra.zeroOf_compl (a : A) : A.eqv (A.zeroOf (A.compl a)) (A.zeroOf a) :=
  A.eqv_trans (A.eqv_symm (A.inf_compl_self (A.compl a))) <|
    A.eqv_trans (A.inf_congr (A.eqv_refl _) (A.compl_compl a)) <|
      A.eqv_trans (A.inf_comm _ a) (A.inf_compl_self a)

/-- Local unit of complement: `1_{-a} =_A 1_a`. -/
theorem SwapAlgebra.oneOf_compl (a : A) : A.eqv (A.oneOf (A.compl a)) (A.oneOf a) :=
  A.eqv_trans (A.eqv_symm (A.sup_compl_self (A.compl a))) <|
    A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.compl_compl a)) <|
      A.eqv_trans (A.sup_comm _ a) (A.sup_compl_self a)

/-- Global unit meet neutrality: `1 ∧ a =_A a`. -/
theorem SwapAlgebra.one_inf (a : A) : A.eqv (A.inf A.one a) a :=
  A.eqv_trans (A.inf_congr (A.eqv_symm A.compl_zero) (A.eqv_symm (A.compl_compl a))) <|
    A.eqv_trans (A.eqv_symm (A.compl_sup A.zero (A.compl a))) <|
      A.eqv_trans (A.compl_congr (A.zero_sup (A.compl a))) (A.compl_compl a)

/-- Local zero of global zero: `0_0 =_A 0`. -/
theorem SwapAlgebra.zeroOf_zero : A.eqv (A.zeroOf A.zero) A.zero :=
  A.eqv_trans (A.eqv_symm (A.inf_compl_self A.zero)) <|
    A.eqv_trans (A.inf_congr (A.eqv_refl _) A.compl_zero) <|
      A.eqv_trans (A.inf_comm A.zero A.one) (A.one_inf A.zero)

/-- Local unit of global unit: `1_1 =_A 1`. -/
theorem SwapAlgebra.oneOf_one : A.eqv (A.oneOf A.one) A.one :=
  A.eqv_trans (A.eqv_symm (A.sup_compl_self A.one)) <|
    A.eqv_trans (A.sup_congr (A.eqv_refl _) A.compl_one) <|
      A.eqv_trans (A.sup_comm A.one A.zero) (A.zero_sup A.one)

/-- Local unit of global zero: `1_0 =_A 1`. -/
theorem SwapAlgebra.oneOf_zero : A.eqv (A.oneOf A.zero) A.one :=
  A.eqv_trans (A.eqv_symm (A.compl_zeroOf A.zero)) <|
    A.eqv_trans (A.compl_congr A.zeroOf_zero) A.compl_zero

/-- Local zero of global unit: `0_1 =_A 0`. -/
theorem SwapAlgebra.zeroOf_one : A.eqv (A.zeroOf A.one) A.zero :=
  A.eqv_trans (A.eqv_symm (A.compl_oneOf A.one)) <|
    A.eqv_trans (A.compl_congr A.oneOf_one) A.compl_one

/-- Absorption of `a` by `0_a`: `0_a ∧ a =_A 0_a`. -/
theorem SwapAlgebra.zeroOf_inf_self (a : A) : A.eqv (A.inf (A.zeroOf a) a) (A.zeroOf a) :=
  A.eqv_trans (A.inf_congr (A.eqv_trans (A.eqv_symm (A.inf_compl_self a)) (A.inf_comm a _))
    (A.eqv_refl a)) <|
    A.eqv_trans (A.eqv_symm (A.inf_assoc (A.compl a) a a)) <|
      A.eqv_trans (A.inf_congr (A.eqv_refl _) (A.inf_idem a)) <|
        A.eqv_trans (A.inf_comm _ a) (A.inf_compl_self a)

/-- Local unit meet neutrality: `1_a ∧ a =_A a`. -/
theorem SwapAlgebra.oneOf_inf_self (a : A) : A.eqv (A.inf (A.oneOf a) a) a :=
  A.eqv_trans (A.inf_congr (A.eqv_symm (A.compl_zeroOf a)) (A.eqv_symm (A.compl_compl a))) <|
    A.eqv_trans (A.eqv_symm (A.compl_sup (A.zeroOf a) (A.compl a))) <|
      A.eqv_trans (A.compl_congr (A.eqv_trans
        (A.sup_congr (A.eqv_symm (A.zeroOf_compl a)) (A.eqv_refl _)) (A.zeroOf_sup (A.compl a))))
        (A.compl_compl a)

/-- Absorption of `a` by `1_a`: `1_a ∨ a =_A 1_a`. -/
theorem SwapAlgebra.oneOf_sup_self (a : A) : A.eqv (A.sup (A.oneOf a) a) (A.oneOf a) :=
  A.eqv_trans (A.sup_congr (A.eqv_trans (A.eqv_symm (A.sup_compl_self a)) (A.sup_comm a _))
    (A.eqv_refl a)) <|
    A.eqv_trans (A.eqv_symm (A.sup_assoc (A.compl a) a a)) <|
      A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.sup_idem a)) <|
        A.eqv_trans (A.sup_comm _ a) (A.sup_compl_self a)

/-- Iterated local zero: `0_{0_a} =_A 0_a`. -/
theorem SwapAlgebra.zeroOf_zeroOf (a : A) : A.eqv (A.zeroOf (A.zeroOf a)) (A.zeroOf a) := by
  refine A.eqv_trans (A.eqv_symm (A.inf_compl_self (A.zeroOf a))) ?_
  refine A.eqv_trans (A.inf_congr (A.eqv_refl _)
    (A.eqv_trans (A.compl_zeroOf a) (A.eqv_symm (A.sup_compl_self a)))) ?_
  refine A.eqv_trans (A.inf_sup_left (A.zeroOf a) a (A.compl a)) ?_
  have h₂ : A.eqv (A.inf (A.zeroOf a) (A.compl a)) (A.zeroOf a) :=
    A.eqv_trans (A.inf_congr (A.eqv_symm (A.zeroOf_compl a)) (A.eqv_refl _))
      (A.eqv_trans (A.zeroOf_inf_self (A.compl a)) (A.zeroOf_compl a))
  exact A.eqv_trans (A.sup_congr (A.zeroOf_inf_self a) h₂) (A.sup_idem (A.zeroOf a))

/-- Local zero of local unit: `0_{1_a} =_A 0_a`. -/
theorem SwapAlgebra.zeroOf_oneOf (a : A) : A.eqv (A.zeroOf (A.oneOf a)) (A.zeroOf a) :=
  A.eqv_trans (A.zeroOf_congr (A.eqv_symm (A.compl_zeroOf a)))
    (A.eqv_trans (A.zeroOf_compl (A.zeroOf a)) (A.zeroOf_zeroOf a))

end SwapAlgebraLaws

/-! ### Equational theory of swap algebras of type `(I)` -/

section SwapAlgebraILaws
variable (A : SwapAlgebraI.{u})

/-- Annihilation by global zero in type `(I)`: `0 ∧ a =_A 0`. -/
theorem SwapAlgebraI.zero_inf (a : A) : A.eqv (A.inf A.zero a) A.zero :=
  A.eqv_trans (A.inf_comm A.zero a) <|
    A.eqv_trans (A.inf_congr (A.eqv_symm (A.zero_sup a)) (A.eqv_refl _)) (A.sup_inf_self A.zero a)

/-- Annihilation by global unit in type `(I)`: `1 ∨ a =_A 1`. -/
theorem SwapAlgebraI.one_sup (a : A) : A.eqv (A.sup A.one a) A.one :=
  A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.eqv_trans (A.compl_congr (A.eqv_trans (A.compl_sup A.one a)
      (A.eqv_trans (A.inf_congr A.compl_one (A.eqv_refl _)) (A.zero_inf (A.compl a)))))
      A.compl_zero

/-- Dual absorption law in type `(I)`: `(a ∧ b) ∨ a =_A a`. -/
theorem SwapAlgebraI.inf_sup_self (a b : A) : A.eqv (A.sup (A.inf a b) a) a :=
  A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.eqv_trans (A.compl_congr (A.eqv_trans (A.compl_sup (A.inf a b) a)
      (A.eqv_trans (A.inf_congr (A.compl_inf a b) (A.eqv_refl _))
        (A.sup_inf_self (A.compl a) (A.compl b))))) (A.compl_compl a)

/-- Extensional subset `{0, 1} := {a ∈ A | a =_A 0 ∨ a =_A 1}` of `A`. -/
def SwapAlgebra.zeroOneExtSet (A : SwapAlgebra.{u}) : ExtSet A.toBSet where
  pred a := A.eqv a A.zero ∨ A.eqv a A.one
  ext_prop' _ _ hxy h := h.imp (fun h0 ↦ A.eqv_trans (A.eqv_symm hxy) h0)
    (fun h1 ↦ A.eqv_trans (A.eqv_symm hxy) h1)

/-- Canonical forward map `𝔻2 → {0, 1} ⊆ A` mapping `0 ↦ 0_A` and `1 ↦ 1_A`. -/
def SwapAlgebraI.twoToZeroOne :
    BMap twoSet.toBSet (A.toSwapAlgebra.zeroOneExtSet).toBSet :=
  ⟨fun x ↦ if x = twoOne then ⟨A.one, Or.inr (A.eqv_refl _)⟩ else ⟨A.zero, Or.inl (A.eqv_refl _)⟩,
   fun _ _ h ↦ by rw [Subtype.ext h]⟩

@[simp] theorem SwapAlgebraI.twoToZeroOne_val (x : TwoElem) :
    (A.twoToZeroOne x).1 = if x = twoOne then A.one else A.zero := by
  dsimp [SwapAlgebraI.twoToZeroOne]; split_ifs <;> rfl

/-- Canonical inverse map `{0, 1} ⊆ A → 𝔻2` mapping `0_A ↦ 0` and `1_A ↦ 1`. -/
noncomputable def SwapAlgebraI.zeroOneToTwo :
    BMap (A.toSwapAlgebra.zeroOneExtSet).toBSet twoSet.toBSet :=
  ⟨fun a ↦ @ite TwoElem (A.eqv a.1 A.one) (Classical.propDecidable _) twoOne twoZero,
   fun a b hab ↦ by
    have hiff : A.eqv a.1 A.one ↔ A.eqv b.1 A.one :=
      ⟨fun ha ↦ A.eqv_trans (A.eqv_symm hab) ha, fun hb ↦ A.eqv_trans hab hb⟩
    exact congrArg Subtype.val
      (by by_cases ha : A.eqv a.1 A.one <;> simp [ha, hiff.mp, mt hiff.mpr])⟩

@[simp] theorem SwapAlgebraI.zeroOneToTwo_apply (a : (A.toSwapAlgebra.zeroOneExtSet).toBSet) :
    A.zeroOneToTwo a =
      @ite TwoElem (A.eqv a.1 A.one) (Classical.propDecidable _) twoOne twoZero := rfl

/-- The subset `{0, 1}` of `A : SwapAlgebraI` is Bishop-isomorphic to `𝔻2`, and `twoToZeroOne`
preserves `0, 1, -, ∨, ∧`. -/
noncomputable def SwapAlgebraI.zeroOneEquivTwo :
    BSetEquiv (A.toSwapAlgebra.zeroOneExtSet).toBSet twoSet.toBSet where
  toFun := A.zeroOneToTwo
  invFun := A.twoToZeroOne
  left_inv a := by
    have hne : ¬ A.eqv A.zero A.one := fun h ↦ A.ineq_irrefl_eqv h A.zero_ineq_one
    change A.eqv (A.twoToZeroOne (A.zeroOneToTwo a)).1 a.1
    rcases a.2 with ha0 | ha1
    · have hna1 : ¬ A.eqv a.1 A.one := fun h1 ↦ hne (A.eqv_trans (A.eqv_symm ha0) h1)
      simpa [hna1] using A.eqv_symm ha0
    · simpa [ha1] using A.eqv_symm ha1
  right_inv x := by
    have hne : ¬ A.eqv A.zero A.one := fun h ↦ A.ineq_irrefl_eqv h A.zero_ineq_one
    change twoSet.eqv (A.zeroOneToTwo (A.twoToZeroOne x)) x
    rcases twoElem_dichotomy x with rfl | rfl
    · simp [hne]
    · simp

/-- Compatibility of `twoToZeroOne` with `0, 1, -, ∨, ∧` on `𝔻2`. -/
theorem SwapAlgebraI.twoToZeroOne_hom (x y : TwoElem) :
    A.eqv (A.twoToZeroOne twoZero).1 A.zero ∧
      A.eqv (A.twoToZeroOne twoOne).1 A.one ∧
      A.eqv (A.compl (A.twoToZeroOne x).1) (A.twoToZeroOne (twoSwap x)).1 ∧
      A.eqv (A.sup (A.twoToZeroOne x).1 (A.twoToZeroOne y).1) (A.twoToZeroOne (twoSup x y)).1 ∧
      A.eqv (A.inf (A.twoToZeroOne x).1 (A.twoToZeroOne y).1) (A.twoToZeroOne (twoInf x y)).1 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · rcases twoElem_dichotomy x with rfl | rfl
    · simpa using A.compl_zero
    · simpa using A.compl_one
  · rcases twoElem_dichotomy x with rfl | rfl <;> rcases twoElem_dichotomy y with rfl | rfl
    · have h : twoSup twoZero twoZero = twoZero := by decide
      rw [h]; simpa using A.sup_idem A.zero
    · have h : twoSup twoZero twoOne = twoOne := by decide
      rw [h]; simpa using A.zero_sup A.one
    · have h : twoSup twoOne twoZero = twoOne := by decide
      rw [h]; simpa using A.one_sup A.zero
    · have h : twoSup twoOne twoOne = twoOne := by decide
      rw [h]; simpa using A.sup_idem A.one
  · rcases twoElem_dichotomy x with rfl | rfl <;> rcases twoElem_dichotomy y with rfl | rfl
    · have h : twoInf twoZero twoZero = twoZero := by decide
      rw [h]; simpa using A.inf_idem A.zero
    · have h : twoInf twoZero twoOne = twoZero := by decide
      rw [h]; simpa using A.zero_inf A.one
    · have h : twoInf twoOne twoZero = twoZero := by decide
      rw [h]; simpa using A.one_inf A.zero
    · have h : twoInf twoOne twoOne = twoOne := by decide
      rw [h]; simpa using A.inf_idem A.one

end SwapAlgebraILaws

/-! ### Equational theory of swap algebras of type `(II)` -/

section SwapAlgebraIILaws
variable (A : SwapAlgebraII.{u})

/-- Absorption of `-a` in `a ∧ (-a ∨ b) =_A a ∧ b`. -/
theorem SwapAlgebraII.inf_compl_sup_self (a b : A) :
    A.eqv (A.inf a (A.sup (A.compl a) b)) (A.inf a b) :=
  A.eqv_trans (A.inf_sup_left a (A.compl a) b) <|
    A.eqv_trans (A.sup_congr (A.inf_compl_self a) (A.eqv_refl _)) <|
      A.eqv_trans (A.zeroOf_sup_eq_oneOf_inf a (A.inf a b)) <|
        A.eqv_trans (A.inf_assoc (A.oneOf a) a b) <|
          A.inf_congr (A.oneOf_inf_self a) (A.eqv_refl b)

/-- Dual absorption of `-a` in `a ∨ (-a ∧ b) =_A a ∨ b`. -/
theorem SwapAlgebraII.sup_compl_inf_self (a b : A) :
    A.eqv (A.sup a (A.inf (A.compl a) b)) (A.sup a b) :=
  A.eqv_trans (A.sup_inf_left a (A.compl a) b) <|
    A.eqv_trans (A.inf_congr (A.sup_compl_self a) (A.eqv_refl _)) <|
      A.eqv_trans (A.eqv_symm (A.zeroOf_sup_eq_oneOf_inf a (A.sup a b))) <|
        A.eqv_trans (A.sup_assoc (A.zeroOf a) a b) <|
          A.sup_congr (A.zeroOf_sup a) (A.eqv_refl b)

/-- Meet with global zero in type `(II)`: `0 ∧ a =_A 0_a`. -/
theorem SwapAlgebraII.zero_inf_eq_zeroOf (a : A) : A.eqv (A.inf A.zero a) (A.zeroOf a) := by
  have h₁ : A.eqv (A.sup (A.zeroOf a) (A.inf A.zero a)) (A.zeroOf a) :=
    A.eqv_trans (A.sup_inf_left (A.zeroOf a) A.zero a) <|
      A.eqv_trans (A.inf_congr
        (A.eqv_trans (A.sup_comm _ _) (A.zero_sup (A.zeroOf a))) (A.zeroOf_sup a))
        (A.zeroOf_inf_self a)
  have h₂ : A.eqv (A.sup (A.zeroOf a) (A.inf A.zero a)) (A.inf A.zero a) :=
    A.eqv_trans (A.zeroOf_sup_eq_oneOf_inf a (A.inf A.zero a)) <|
      A.eqv_trans (A.inf_congr (A.eqv_refl _) (A.inf_comm A.zero a)) <|
        A.eqv_trans (A.inf_assoc (A.oneOf a) a A.zero) <|
          A.eqv_trans (A.inf_congr (A.oneOf_inf_self a) (A.eqv_refl _)) (A.inf_comm a A.zero)
  exact A.eqv_trans (A.eqv_symm h₂) h₁

/-- Join with global unit in type `(II)`: `1 ∨ a =_A 1_a`. -/
theorem SwapAlgebraII.one_sup_eq_oneOf (a : A) : A.eqv (A.sup A.one a) (A.oneOf a) :=
  A.eqv_trans (A.eqv_symm (A.compl_compl _)) <|
    A.eqv_trans (A.compl_congr (A.eqv_trans (A.compl_sup A.one a) <|
      A.eqv_trans (A.inf_congr A.compl_one (A.eqv_refl _)) <|
        A.eqv_trans (A.zero_inf_eq_zeroOf (A.compl a)) (A.zeroOf_compl a))) (A.compl_zeroOf a)

/-- Meet of local zero with `b`: `0_a ∧ b =_A 0_{a ∧ b}`. -/
theorem SwapAlgebraII.zeroOf_inf_eq_zeroOf_inf (a b : A) :
    A.eqv (A.inf (A.zeroOf a) b) (A.zeroOf (A.inf a b)) :=
  A.eqv_trans (A.inf_congr (A.eqv_symm (A.zero_inf_eq_zeroOf a)) (A.eqv_refl b)) <|
    A.eqv_trans (A.eqv_symm (A.inf_assoc A.zero a b)) (A.zero_inf_eq_zeroOf (A.inf a b))

/-- Join of local zeros: `0_a ∨ 0_b =_A 0_{a ∨ b}`. -/
theorem SwapAlgebraII.zeroOf_sup_zeroOf_eq_zeroOf_sup (a b : A) :
    A.eqv (A.sup (A.zeroOf a) (A.zeroOf b)) (A.zeroOf (A.sup a b)) :=
  A.eqv_trans (A.sup_congr (A.eqv_symm (A.zero_inf_eq_zeroOf a))
    (A.eqv_symm (A.zero_inf_eq_zeroOf b))) <|
    A.eqv_trans (A.eqv_symm (A.inf_sup_left A.zero a b)) (A.zero_inf_eq_zeroOf (A.sup a b))

/-- Meet of local zeros: `0_a ∧ 0_b =_A 0_{a ∧ b}`. -/
theorem SwapAlgebraII.zeroOf_inf_zeroOf_eq_zeroOf_inf (a b : A) :
    A.eqv (A.inf (A.zeroOf a) (A.zeroOf b)) (A.zeroOf (A.inf a b)) :=
  A.eqv_trans (A.zeroOf_inf_eq_zeroOf_inf a (A.zeroOf b)) <|
    A.eqv_trans (A.zeroOf_congr (A.eqv_trans (A.inf_comm a (A.zeroOf b))
      (A.zeroOf_inf_eq_zeroOf_inf b a))) <|
      A.eqv_trans (A.zeroOf_zeroOf (A.inf b a)) (A.zeroOf_congr (A.inf_comm b a))

/-- Equality `0_{a ∨ b} =_A 0_{a ∧ b} =_A 0_a ∨ 0_b =_A 0_a ∧ 0_b`. -/
theorem SwapAlgebraII.zeroOf_sup_eq_zeroOf_inf (a b : A) :
    A.eqv (A.zeroOf (A.sup a b)) (A.zeroOf (A.inf a b)) ∧
      A.eqv (A.zeroOf (A.inf a b)) (A.sup (A.zeroOf a) (A.zeroOf b)) ∧
      A.eqv (A.sup (A.zeroOf a) (A.zeroOf b)) (A.inf (A.zeroOf a) (A.zeroOf b)) := by
  have hmid : A.eqv (A.sup (A.zeroOf a) (A.zeroOf b)) (A.zeroOf (A.inf a b)) := by
    refine A.eqv_trans (A.zeroOf_sup_eq_oneOf_inf a (A.zeroOf b)) ?_
    refine A.eqv_trans (A.inf_congr (A.eqv_refl _) (A.eqv_symm (A.zero_inf_eq_zeroOf b))) ?_
    refine A.eqv_trans (A.inf_assoc (A.oneOf a) A.zero b) ?_
    refine A.eqv_trans (A.inf_congr (A.eqv_trans (A.inf_comm _ _)
      (A.eqv_trans (A.zero_inf_eq_zeroOf (A.oneOf a)) (A.zeroOf_oneOf a))) (A.eqv_refl b)) ?_
    exact A.zeroOf_inf_eq_zeroOf_inf a b
  exact ⟨A.eqv_trans (A.eqv_symm (A.zeroOf_sup_zeroOf_eq_zeroOf_sup a b)) hmid,
    A.eqv_symm hmid, A.eqv_trans hmid (A.eqv_symm (A.zeroOf_inf_zeroOf_eq_zeroOf_inf a b))⟩

/-- Dual equality `1_{a ∨ b} =_A 1_{a ∧ b} =_A 1_a ∧ 1_b =_A 1_a ∨ 1_b`. -/
theorem SwapAlgebraII.oneOf_sup_eq_oneOf_inf (a b : A) :
    A.eqv (A.oneOf (A.sup a b)) (A.oneOf (A.inf a b)) ∧
      A.eqv (A.oneOf (A.sup a b)) (A.inf (A.oneOf a) (A.oneOf b)) ∧
      A.eqv (A.oneOf (A.sup a b)) (A.sup (A.oneOf a) (A.oneOf b)) := by
  have h₀ := A.zeroOf_sup_eq_zeroOf_inf a b
  have hc1 : A.eqv (A.oneOf (A.sup a b)) (A.oneOf (A.inf a b)) :=
    A.eqv_trans (A.eqv_symm (A.compl_zeroOf _)) <|
      A.eqv_trans (A.compl_congr h₀.1) (A.compl_zeroOf _)
  have hc2 : A.eqv (A.oneOf (A.sup a b)) (A.inf (A.oneOf a) (A.oneOf b)) :=
    A.eqv_trans (A.eqv_symm (A.compl_zeroOf _)) <|
      A.eqv_trans (A.compl_congr (A.eqv_symm (A.zeroOf_sup_zeroOf_eq_zeroOf_sup a b))) <|
        A.eqv_trans (A.compl_sup _ _) (A.inf_congr (A.compl_zeroOf a) (A.compl_zeroOf b))
  have hc3 : A.eqv (A.oneOf (A.sup a b)) (A.sup (A.oneOf a) (A.oneOf b)) :=
    A.eqv_trans hc1 <| A.eqv_trans (A.eqv_symm (A.compl_zeroOf _)) <|
      A.eqv_trans (A.compl_congr (A.eqv_symm (A.zeroOf_inf_zeroOf_eq_zeroOf_inf a b))) <|
        A.eqv_trans (A.compl_inf _ _) (A.sup_congr (A.compl_zeroOf a) (A.compl_zeroOf b))
  exact ⟨hc1, hc2, hc3⟩

/-- Equality `0_a ∧ b =_A 0_a ∧ (-b) =_A 0_{a ∧ b}`. -/
theorem SwapAlgebraII.zeroOf_inf_eq_zeroOf_inf_compl (a b : A) :
    A.eqv (A.inf (A.zeroOf a) b) (A.inf (A.zeroOf a) (A.compl b)) ∧
      A.eqv (A.inf (A.zeroOf a) (A.compl b)) (A.zeroOf (A.inf a b)) := by
  have h₂ : A.eqv (A.inf (A.zeroOf a) (A.compl b)) (A.zeroOf (A.inf a b)) :=
    A.eqv_trans (A.zeroOf_inf_eq_zeroOf_inf a (A.compl b)) <|
      A.eqv_trans (A.eqv_symm (A.zeroOf_inf_zeroOf_eq_zeroOf_inf a (A.compl b))) <|
        A.eqv_trans (A.inf_congr (A.eqv_refl _) (A.zeroOf_compl b))
          (A.zeroOf_inf_zeroOf_eq_zeroOf_inf a b)
  exact ⟨A.eqv_trans (A.zeroOf_inf_eq_zeroOf_inf a b) (A.eqv_symm h₂), h₂⟩

/-- Relativized absorption `(a ∨ b) ∧ a =_A 1_b ∧ a =_A (a ∧ b) ∨ a`. -/
theorem SwapAlgebraII.sup_inf_self_eq_oneOf_inf (a b : A) :
    A.eqv (A.inf (A.sup a b) a) (A.inf (A.oneOf b) a) ∧
      A.eqv (A.inf (A.oneOf b) a) (A.sup (A.inf a b) a) := by
  have habs : A.eqv (A.inf (A.sup a b) a) (A.sup (A.inf a b) a) :=
    A.eqv_trans (A.inf_comm (A.sup a b) a) <|
      A.eqv_trans (A.inf_sup_left a a b) <|
        A.eqv_trans (A.sup_congr (A.inf_idem a) (A.eqv_refl _)) (A.sup_comm a (A.inf a b))
  have hone : A.eqv (A.inf (A.oneOf b) a) (A.sup (A.inf a b) a) :=
    A.eqv_trans (A.inf_congr (A.eqv_symm (A.one_sup_eq_oneOf b)) (A.eqv_refl a)) <|
      A.eqv_trans (A.inf_comm _ a) <|
        A.eqv_trans (A.inf_sup_left a A.one b) <|
          A.eqv_trans (A.sup_congr (A.eqv_trans (A.inf_comm a A.one) (A.one_inf a))
            (A.eqv_refl _)) (A.sup_comm a (A.inf a b))
  exact ⟨A.eqv_trans habs (A.eqv_symm hone), hone⟩

end SwapAlgebraIILaws

/-! ### Boolean algebras and total elements `T(A)` -/

/-- A Bishop-setoid Boolean algebra `(B, ∨, ∧, -, 0, 1)` over a `SetExtIneq`. -/
structure SetoidBooleanAlgebra : Type (u + 1) extends SetExtIneq.{u} where
  /-- Join `a ∨ b`. -/
  sup : carrier → carrier → carrier
  /-- Meet `a ∧ b`. -/
  inf : carrier → carrier → carrier
  /-- Complement `-a`. -/
  compl : carrier → carrier
  /-- Bottom element `0`. -/
  zero : carrier
  /-- Top element `1`. -/
  one : carrier
  /-- Setoid congruence of `sup`. -/
  sup_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (sup a b) (sup a' b')
  /-- Setoid congruence of `inf`. -/
  inf_congr : ∀ ⦃a a' b b' : carrier⦄, toBSet.eqv a a' → toBSet.eqv b b' →
    toBSet.eqv (inf a b) (inf a' b')
  /-- Setoid congruence of `compl`. -/
  compl_congr : ∀ ⦃a a' : carrier⦄, toBSet.eqv a a' → toBSet.eqv (compl a) (compl a')
  /-- Idempotence `a ∨ a =_B a`. -/
  sup_idem : ∀ a : carrier, toBSet.eqv (sup a a) a
  /-- Commutativity `a ∨ b =_B b ∨ a`. -/
  sup_comm : ∀ a b : carrier, toBSet.eqv (sup a b) (sup b a)
  /-- Associativity `a ∨ (b ∨ c) =_B (a ∨ b) ∨ c`. -/
  sup_assoc : ∀ a b c : carrier, toBSet.eqv (sup a (sup b c)) (sup (sup a b) c)
  /-- Left distributivity `a ∨ (b ∧ c) =_B (a ∨ b) ∧ (a ∨ c)`. -/
  sup_inf_left : ∀ a b c : carrier, toBSet.eqv (sup a (inf b c)) (inf (sup a b) (sup a c))
  /-- Non-degeneracy `0 ≠_B 1`. -/
  zero_ineq_one : ineq zero one
  /-- Involution `-(-a) =_B a`. -/
  compl_compl : ∀ a : carrier, toBSet.eqv (compl (compl a)) a
  /-- De Morgan law `-(a ∨ b) =_B (-a) ∧ (-b)`. -/
  compl_sup : ∀ a b : carrier, toBSet.eqv (compl (sup a b)) (inf (compl a) (compl b))
  /-- Excluded middle `a ∨ (-a) =_B 1`. -/
  sup_compl_eq_one : ∀ a : carrier, toBSet.eqv (sup a (compl a)) one
  /-- Non-contradiction `a ∧ (-a) =_B 0`. -/
  inf_compl_eq_zero : ∀ a : carrier, toBSet.eqv (inf a (compl a)) zero
  /-- Bottom join neutrality `0 ∨ a =_B a`. -/
  zero_sup : ∀ a : carrier, toBSet.eqv (sup zero a) a

/-- Coercion from `SetoidBooleanAlgebra` to its carrier type. -/
instance instCoeSortSetoidBooleanAlgebra : CoeSort SetoidBooleanAlgebra.{u} (Type u) :=
  ⟨fun B ↦ B.carrier⟩

/-- Every `SetoidBooleanAlgebra` is a `SwapAlgebra` with `0_a := 0` and `1_a := 1`. -/
def SetoidBooleanAlgebra.toSwapAlgebra (B : SetoidBooleanAlgebra.{u}) : SwapAlgebra.{u} :=
  { toSetExtIneq := B.toSetExtIneq
    sup := B.sup
    inf := B.inf
    zero := B.zero
    one := B.one
    compl := B.compl
    zeroOf := fun _ ↦ B.zero
    oneOf := fun _ ↦ B.one
    sup_congr := B.sup_congr
    inf_congr := B.inf_congr
    compl_congr := B.compl_congr
    zeroOf_congr := fun _ _ _ ↦ B.eqv_refl B.zero
    oneOf_congr := fun _ _ _ ↦ B.eqv_refl B.one
    sup_idem := B.sup_idem
    sup_comm := B.sup_comm
    sup_assoc := B.sup_assoc
    sup_inf_left := B.sup_inf_left
    zero_ineq_one := B.zero_ineq_one
    compl_zero :=
      B.eqv_trans (B.eqv_symm (B.zero_sup (B.compl B.zero))) (B.sup_compl_eq_one B.zero)
    compl_compl := B.compl_compl
    compl_sup := B.compl_sup
    sup_compl_self := B.sup_compl_eq_one
    inf_compl_self := B.inf_compl_eq_zero
    zero_sup := B.zero_sup
    zeroOf_sup := B.zero_sup }

/-- Every `SetoidBooleanAlgebra` is a swap algebra of type `(II)`. -/
def SetoidBooleanAlgebra.toSwapAlgebraII (B : SetoidBooleanAlgebra.{u}) :
    SwapAlgebraII.{u} :=
  { toSwapAlgebra := B.toSwapAlgebra
    zeroOf_sup_eq_oneOf_inf := fun _ b ↦
      B.eqv_trans (B.zero_sup b) (B.eqv_symm (B.toSwapAlgebra.one_inf b)) }

/-- Every `SetoidBooleanAlgebra` is a swap algebra of type `(I)`. -/
def SetoidBooleanAlgebra.toSwapAlgebraI (B : SetoidBooleanAlgebra.{u}) :
    SwapAlgebraI.{u} :=
  { toSwapAlgebra := B.toSwapAlgebra
    sup_inf_self := fun a b ↦
      B.eqv_trans (B.toSwapAlgebraII.sup_inf_self_eq_oneOf_inf a b).1 (B.toSwapAlgebra.one_inf a) }

/-- Canonical `SetoidBooleanAlgebra` structure on any nontrivial Mathlib `BooleanAlgebra`. -/
def SetoidBooleanAlgebra.ofBooleanAlgebra (B : Type u) [BooleanAlgebra B]
    [Nontrivial B] : SetoidBooleanAlgebra.{u} :=
  { toSetExtIneq := SetExtIneq.ofType B
    sup := (· ⊔ ·)
    inf := (· ⊓ ·)
    compl := Compl.compl
    zero := ⊥
    one := ⊤
    sup_congr := fun (_ _ _ _ : B) ha hb ↦ congrArg₂ (· ⊔ ·) ha hb
    inf_congr := fun (_ _ _ _ : B) ha hb ↦ congrArg₂ (· ⊓ ·) ha hb
    compl_congr := fun (_ _ : B) ha ↦ congrArg Compl.compl ha
    sup_idem := fun (a : B) ↦ _root_.sup_idem a
    sup_comm := fun (a b : B) ↦ _root_.sup_comm a b
    sup_assoc := fun (a b c : B) ↦ (_root_.sup_assoc a b c).symm
    sup_inf_left := fun (a b c : B) ↦ _root_.sup_inf_left a b c
    zero_ineq_one := bot_ne_top
    compl_compl := fun (a : B) ↦ _root_.compl_compl a
    compl_sup := fun (_ _ : B) ↦ _root_.compl_sup
    sup_compl_eq_one := fun (_ : B) ↦ sup_compl_eq_top
    inf_compl_eq_zero := fun (_ : B) ↦ inf_compl_eq_bot
    zero_sup := fun (a : B) ↦ bot_sup_eq a }

/-- Two-element Boolean carrier `𝔻2` as a `SetoidBooleanAlgebra`. -/
def twoSetoidBooleanAlgebra : SetoidBooleanAlgebra.{0} :=
  { toSetExtIneq := twoSet
    sup := twoSup
    inf := twoInf
    compl := twoSwap
    zero := twoZero
    one := twoOne
    sup_congr := fun (_ _ _ _ : TwoElem) ha hb ↦
      congrArg Subtype.val (congrArg₂ twoSup (Subtype.ext ha) (Subtype.ext hb))
    inf_congr := fun (_ _ _ _ : TwoElem) ha hb ↦
      congrArg Subtype.val (congrArg₂ twoInf (Subtype.ext ha) (Subtype.ext hb))
    compl_congr := fun (_ _ : TwoElem) ha ↦
      congrArg Subtype.val (congrArg twoSwap (Subtype.ext ha))
    sup_idem := fun (a : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> decide)
    sup_comm := fun (a b : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;>
        rcases twoElem_dichotomy b with rfl | rfl <;> decide)
    sup_assoc := fun (a b c : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;>
        rcases twoElem_dichotomy c with rfl | rfl <;> decide)
    sup_inf_left := fun (a b c : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> rcases twoElem_dichotomy b with rfl | rfl <;>
        rcases twoElem_dichotomy c with rfl | rfl <;> decide)
    zero_ineq_one := by decide
    compl_compl := fun (a : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> decide)
    compl_sup := fun (a b : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;>
        rcases twoElem_dichotomy b with rfl | rfl <;> decide)
    sup_compl_eq_one := fun (a : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> decide)
    inf_compl_eq_zero := fun (a : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> decide)
    zero_sup := fun (a : TwoElem) ↦ (twoSet_eqv_eq _ _).mpr (by
      rcases twoElem_dichotomy a with rfl | rfl <;> decide) }

/-- Two-element Boolean carrier `𝔻2` as a `SwapAlgebraI`. -/
def twoSwapAlgebraI : SwapAlgebraI.{0} := twoSetoidBooleanAlgebra.toSwapAlgebraI

/-- Two-element Boolean carrier `𝔻2` as a `SwapAlgebraII`. -/
def twoSwapAlgebraII : SwapAlgebraII.{0} := twoSetoidBooleanAlgebra.toSwapAlgebraII

/-- Underlying quotient carrier `B / =_B` of a `SetoidBooleanAlgebra`. -/
abbrev SetoidBooleanAlgebra.Quot (B : SetoidBooleanAlgebra.{u}) : Type u := Quotient B.setoid

/-- Quotient `Max` (`⊔`) instance on `B.Quot`. -/
instance instMaxSetoidBooleanQuot (B : SetoidBooleanAlgebra.{u}) : Max B.Quot :=
  ⟨Quotient.lift₂ (fun a b ↦ Quotient.mk B.setoid (B.sup a b))
    (fun _ _ _ _ ha hb ↦ Quotient.sound (B.sup_congr ha hb))⟩

/-- Quotient `Min` (`⊓`) instance on `B.Quot`. -/
instance instMinSetoidBooleanQuot (B : SetoidBooleanAlgebra.{u}) : Min B.Quot :=
  ⟨Quotient.lift₂ (fun a b ↦ Quotient.mk B.setoid (B.inf a b))
    (fun _ _ _ _ ha hb ↦ Quotient.sound (B.inf_congr ha hb))⟩

/-- Lattice structure on `B.Quot` constructed via `Lattice.mk'`. -/
@[instance_reducible]
def SetoidBooleanAlgebra.quotLattice (B : SetoidBooleanAlgebra.{u}) : Lattice B.Quot :=
  Lattice.mk'
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound (B.sup_comm a b))
    (fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦
      Quotient.sound (B.eqv_symm (B.sup_assoc a b c)))
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound (B.toSwapAlgebra.inf_comm a b))
    (fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦
      Quotient.sound (B.eqv_symm (B.toSwapAlgebra.inf_assoc a b c)))
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound <|
      B.eqv_trans (B.sup_comm a (B.inf a b)) (B.toSwapAlgebraI.inf_sup_self a b))
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound <|
      B.eqv_trans (B.toSwapAlgebra.inf_comm a (B.sup a b)) (B.toSwapAlgebraI.sup_inf_self a b))

/-- Genuine Mathlib `BooleanAlgebra` structure on the setoid quotient `B.Quot`. -/
instance instBooleanAlgebraSetoidQuot (B : SetoidBooleanAlgebra.{u}) : BooleanAlgebra B.Quot where
  __ := B.quotLattice
  compl := Quotient.lift (fun a ↦ Quotient.mk B.setoid (B.compl a))
    (fun _ _ ha ↦ Quotient.sound (B.compl_congr ha))
  top := Quotient.mk B.setoid B.one
  bot := Quotient.mk B.setoid B.zero
  le_sup_inf x y z :=
    let _ := B.quotLattice
    le_of_eq (Quotient.inductionOn₃ x y z fun a b c ↦
      Quotient.sound (B.eqv_symm (B.sup_inf_left a b c)))
  inf_compl_le_bot x :=
    let _ := B.quotLattice
    le_of_eq (Quotient.inductionOn x fun a ↦ Quotient.sound (B.inf_compl_eq_zero a))
  top_le_sup_compl x :=
    let _ := B.quotLattice
    le_of_eq (Quotient.inductionOn x fun a ↦ Quotient.sound (B.eqv_symm (B.sup_compl_eq_one a)))
  le_top x :=
    let _ := B.quotLattice
    sup_eq_right.mp (Quotient.inductionOn x fun a ↦ Quotient.sound <|
      B.eqv_trans (B.sup_comm a B.one) (B.toSwapAlgebraI.one_sup a))
  bot_le x :=
    let _ := B.quotLattice
    sup_eq_right.mp (Quotient.inductionOn x fun a ↦ Quotient.sound (B.zero_sup a))

/-- Nontriviality of `B.Quot` witnessed by `[0] ≠ [1]`. -/
instance instNontrivialSetoidQuot (B : SetoidBooleanAlgebra.{u}) : Nontrivial B.Quot :=
  ⟨⟨Quotient.mk B.setoid B.zero, Quotient.mk B.setoid B.one,
    fun h ↦ B.ineq_irrefl_eqv (Quotient.exact h) B.zero_ineq_one⟩⟩

/-- Extensional subset `T(A) := {a ∈ A | 1_a =_A 1}` of total elements of a swap algebra `A`. -/
def totalExtSet (A : SwapAlgebra.{u}) : ExtSet A.toBSet where
  pred := A.IsTotalElem
  ext_prop' _ _ hxy ha := A.eqv_trans (A.oneOf_congr (A.eqv_symm hxy)) ha

@[simp] theorem mem_totalExtSet {A : SwapAlgebra.{u}} (a : A) :
    a ∈ totalExtSet A ↔ A.IsTotalElem a := Iff.rfl

theorem zero_mem_totalExtSet (A : SwapAlgebra.{u}) : A.zero ∈ totalExtSet A := A.oneOf_zero
theorem one_mem_totalExtSet (A : SwapAlgebra.{u}) : A.one ∈ totalExtSet A := A.oneOf_one
theorem compl_mem_totalExtSet {A : SwapAlgebra.{u}} {a : A} (ha : a ∈ totalExtSet A) :
    A.compl a ∈ totalExtSet A := A.eqv_trans (A.oneOf_compl a) ha

/-- Whenever `T(A)` is closed under `∨`, it forms a `SetoidBooleanAlgebra`. -/
def SwapAlgebra.totalSetoidBooleanAlgebraOfSupClosed (A : SwapAlgebra.{u})
    (hsup : ∀ ⦃a b : A⦄, a ∈ totalExtSet A → b ∈ totalExtSet A → A.sup a b ∈ totalExtSet A) :
    SetoidBooleanAlgebra.{u} :=
  { toSetExtIneq := (totalExtSet A).toSetExtIneq
    sup := fun a b ↦ ⟨A.sup a.1 b.1, hsup a.2 b.2⟩
    inf := fun a b ↦ ⟨A.inf a.1 b.1, (totalExtSet A).mem_of_eqv
      (A.eqv_trans (A.compl_congr (A.eqv_symm (A.compl_inf a.1 b.1))) (A.compl_compl _))
      (compl_mem_totalExtSet (hsup (compl_mem_totalExtSet a.2) (compl_mem_totalExtSet b.2)))⟩
    compl := fun a ↦ ⟨A.compl a.1, compl_mem_totalExtSet a.2⟩
    zero := ⟨A.zero, zero_mem_totalExtSet A⟩
    one := ⟨A.one, one_mem_totalExtSet A⟩
    sup_congr := fun _ _ _ _ ha hb ↦ A.sup_congr ha hb
    inf_congr := fun _ _ _ _ ha hb ↦ A.inf_congr ha hb
    compl_congr := fun _ _ ha ↦ A.compl_congr ha
    sup_idem := fun a ↦ A.sup_idem a.1
    sup_comm := fun a b ↦ A.sup_comm a.1 b.1
    sup_assoc := fun a b c ↦ A.sup_assoc a.1 b.1 c.1
    sup_inf_left := fun a b c ↦ A.sup_inf_left a.1 b.1 c.1
    zero_ineq_one := A.zero_ineq_one
    compl_compl := fun a ↦ A.compl_compl a.1
    compl_sup := fun a b ↦ A.compl_sup a.1 b.1
    sup_compl_eq_one := fun a ↦ A.eqv_trans (A.sup_compl_self a.1) a.2
    inf_compl_eq_zero := fun a ↦ A.eqv_trans (A.inf_compl_self a.1) <|
      A.eqv_trans (A.eqv_symm (A.compl_oneOf a.1)) <|
        A.eqv_trans (A.compl_congr a.2) A.compl_one
    zero_sup := fun a ↦ A.zero_sup a.1 }

/-- Total elements `T(A)` of a `SwapAlgebraI` are closed under `∨`. -/
theorem SwapAlgebraI.sup_mem_totalExtSet (A : SwapAlgebraI.{u}) {a b : A}
    (ha : a ∈ totalExtSet A.toSwapAlgebra) (hb : b ∈ totalExtSet A.toSwapAlgebra) :
    A.sup a b ∈ totalExtSet A.toSwapAlgebra := by
  have h₁ : A.eqv (A.sup (A.sup a b) (A.compl a)) A.one :=
    A.eqv_trans (A.sup_congr (A.sup_comm a b) (A.eqv_refl _)) <|
      A.eqv_trans (A.eqv_symm (A.sup_assoc b a (A.compl a))) <|
        A.eqv_trans (A.sup_congr (A.eqv_refl b) (A.eqv_trans (A.sup_compl_self a) ha)) <|
          A.eqv_trans (A.sup_comm b A.one) (A.one_sup b)
  have h₂ : A.eqv (A.sup (A.sup a b) (A.compl b)) A.one :=
    A.eqv_trans (A.eqv_symm (A.sup_assoc a b (A.compl b))) <|
      A.eqv_trans (A.sup_congr (A.eqv_refl a) (A.eqv_trans (A.sup_compl_self b) hb)) <|
        A.eqv_trans (A.sup_comm a A.one) (A.one_sup a)
  exact A.eqv_trans (A.eqv_symm (A.sup_compl_self (A.sup a b))) <|
    A.eqv_trans (A.sup_congr (A.eqv_refl _) (A.compl_sup a b)) <|
      A.eqv_trans (A.sup_inf_left (A.sup a b) (A.compl a) (A.compl b)) <|
        A.eqv_trans (A.inf_congr h₁ h₂) (A.inf_idem A.one)

/-- Total elements `T(A)` of `A : SwapAlgebraI` form a `SetoidBooleanAlgebra`. -/
def SwapAlgebraI.totalSetoidBooleanAlgebra (A : SwapAlgebraI.{u}) :
    SetoidBooleanAlgebra.{u} :=
  A.toSwapAlgebra.totalSetoidBooleanAlgebraOfSupClosed fun _ _ ha hb ↦ A.sup_mem_totalExtSet ha hb

/-- Total elements `T(A)` of `A : SwapAlgebraI` form a swap algebra of both types
`(I)` and `(II)`. -/
def SwapAlgebraI.totalSwapAlgebraI (A : SwapAlgebraI.{u}) : SwapAlgebraI.{u} :=
  A.totalSetoidBooleanAlgebra.toSwapAlgebraI

/-- Type-`(II)` swap algebra structure on `T(A)` for `A : SwapAlgebraI`. -/
def SwapAlgebraI.totalSwapAlgebraII (A : SwapAlgebraI.{u}) : SwapAlgebraII.{u} :=
  A.totalSetoidBooleanAlgebra.toSwapAlgebraII

/-- Total elements `T(A)` of a `SwapAlgebraII` are closed under `∨`. -/
theorem SwapAlgebraII.sup_mem_totalExtSet (A : SwapAlgebraII.{u}) {a b : A}
    (ha : a ∈ totalExtSet A.toSwapAlgebra) (hb : b ∈ totalExtSet A.toSwapAlgebra) :
    A.sup a b ∈ totalExtSet A.toSwapAlgebra :=
  A.eqv_trans (A.oneOf_sup_eq_oneOf_inf a b).2.1 <|
    A.eqv_trans (A.inf_congr ha hb) (A.inf_idem A.one)

/-- Total elements `T(A)` of `A : SwapAlgebraII` form a `SetoidBooleanAlgebra`. -/
def SwapAlgebraII.totalSetoidBooleanAlgebra (A : SwapAlgebraII.{u}) :
    SetoidBooleanAlgebra.{u} :=
  A.toSwapAlgebra.totalSetoidBooleanAlgebraOfSupClosed fun _ _ ha hb ↦ A.sup_mem_totalExtSet ha hb

/-- Type-`(I)` swap algebra structure on `T(A)` for `A : SwapAlgebraII`. -/
def SwapAlgebraII.totalSwapAlgebraI (A : SwapAlgebraII.{u}) : SwapAlgebraI.{u} :=
  A.totalSetoidBooleanAlgebra.toSwapAlgebraI

/-- Type-`(II)` swap algebra structure on `T(A)` for `A : SwapAlgebraII`. -/
def SwapAlgebraII.totalSwapAlgebraII (A : SwapAlgebraII.{u}) : SwapAlgebraII.{u} :=
  A.totalSetoidBooleanAlgebra.toSwapAlgebraII

end Papers.arxiv_2606_08176
