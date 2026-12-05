module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Separation.Basic
public import PaperLib.Order.UpperLower.Antichain

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Basic
import Mathlib.Topology.Basic

/-!
# Core Definitions for `arXiv:2606.31526v1`

Core counting functions (`posetCount`, `topologyCount`, `t0TopologyCount`, `idealCount`,
`antichainCount`, `moment`, `unlabeledPosetCount`, `autOrder`, `labelingWeight`), finiteness
infrastructure on finite preorders, partial orders, topologies, and order ideals, the CRT
primes, and reported constants from Rafael Ayala's *"The number of labeled partial orders
and topologies on 19 points"* (`arXiv:2606.31526v1`).
-/

namespace Papers.arxiv_2606_31526

public section

/-! ### Finiteness of Order and Topological Structures on Finite Types -/

section Finiteness

/-- On a finite type `α`, the type of `Preorder α` structures is finite. -/
theorem finite_preorder (α : Type*) [Finite α] : Finite (Preorder α) := by
  refine Finite.of_injective (fun P (a b : α) => @LE.le α P.toLE a b) ?_
  intro P₁ P₂ h
  exact Preorder.ext fun x y => by
    have hxy := congr_fun (congr_fun h x) y
    exact eq_iff_iff.mp hxy

/-- On a finite type `α`, the type of `PartialOrder α` structures is finite. -/
theorem finite_partialOrder (α : Type*) [Finite α] : Finite (PartialOrder α) := by
  have : Finite (Preorder α) := finite_preorder α
  exact Finite.of_injective (fun P : PartialOrder α => P.toPreorder) fun P₁ P₂ h =>
    PartialOrder.ext fun x y => by
      have hxy := congr_arg (fun P : Preorder α => @LE.le α P.toLE x y) h
      exact eq_iff_iff.mp hxy

/-- On a finite type `α`, the type of `TopologicalSpace α` structures is finite. -/
theorem finite_topologicalSpace (α : Type*) [Finite α] : Finite (TopologicalSpace α) := by
  refine Finite.of_injective (fun t s => @IsOpen α t s) ?_
  intro t₁ t₂ h
  exact TopologicalSpace.ext (funext fun s => congr_fun h s)

/-- On a finite ordered type `α`, `LowerSet α` is finite. -/
private theorem finite_lowerSet (α : Type*) [LE α] [Finite α] : Finite (LowerSet α) :=
  Finite.of_injective (fun I : LowerSet α => (I : Set α)) SetLike.coe_injective

/-- On a finite ordered type `α`, `UpperSet α` is finite. -/
private theorem finite_upperSet (α : Type*) [LE α] [Finite α] : Finite (UpperSet α) :=
  Finite.of_injective (fun U : UpperSet α => (U : Set α)) SetLike.coe_injective

/-- On a finite ordered type `α`, `Order.Antichain α` is finite. -/
private theorem finite_antichain (α : Type*) [LE α] [Finite α] : Finite (Order.Antichain α) :=
  Finite.of_injective (fun A : Order.Antichain α => (A : Set α)) SetLike.coe_injective

scoped instance instFinitePreorder (α : Type*) [Finite α] : Finite (Preorder α) :=
  finite_preorder α

scoped instance instFinitePartialOrder (α : Type*) [Finite α] : Finite (PartialOrder α) :=
  finite_partialOrder α

scoped instance instFiniteTopologicalSpace (α : Type*) [Finite α] :
    Finite (TopologicalSpace α) :=
  finite_topologicalSpace α

scoped instance instFiniteLowerSet (α : Type*) [LE α] [Finite α] : Finite (LowerSet α) :=
  finite_lowerSet α

scoped instance instFiniteUpperSet (α : Type*) [LE α] [Finite α] : Finite (UpperSet α) :=
  finite_upperSet α

scoped instance instFiniteAntichain (α : Type*) [LE α] [Finite α] :
    Finite (Order.Antichain α) :=
  finite_antichain α

/-- Decidably-computable-free finite enumeration of `Preorder α` on a finite type. -/
noncomputable scoped instance instFintypePreorder (α : Type*) [Finite α] :
    Fintype (Preorder α) :=
  Fintype.ofFinite _

/-- Finite enumeration of `PartialOrder α` on a finite type. -/
noncomputable scoped instance instFintypePartialOrder (α : Type*) [Finite α] :
    Fintype (PartialOrder α) :=
  Fintype.ofFinite _

/-- Finite enumeration of `TopologicalSpace α` on a finite type. -/
noncomputable scoped instance instFintypeTopologicalSpace (α : Type*) [Finite α] :
    Fintype (TopologicalSpace α) :=
  Fintype.ofFinite _

/-- Finite enumeration of `LowerSet α` on a finite ordered type. -/
noncomputable scoped instance instFintypeLowerSet (α : Type*) [LE α] [Finite α] :
    Fintype (LowerSet α) :=
  Fintype.ofFinite _

/-- Classical decidable equality on `LowerSet α`. -/
noncomputable scoped instance instDecidableEqLowerSet (α : Type*) [LE α] :
    DecidableEq (LowerSet α) :=
  Classical.decEq _

/-- Classical decidable inclusion on `LowerSet α`. -/
noncomputable scoped instance instDecidableLELowerSet (α : Type*) [LE α] :
    DecidableLE (LowerSet α) :=
  Classical.decRel _

/-- Classical decidable strict inclusion on `LowerSet α`. -/
noncomputable scoped instance instDecidableLTLowerSet (α : Type*) [Preorder α] :
    DecidableLT (LowerSet α) :=
  Classical.decRel _

/-- Locally finite order structure on `LowerSet α` when `α` is a finite preorder. -/
noncomputable scoped instance instLocallyFiniteOrderLowerSet (α : Type*)
    [Preorder α] [Finite α] : LocallyFiniteOrder (LowerSet α) :=
  let _ : Fintype (LowerSet α) := instFintypeLowerSet α
  let _ : DecidableLT (LowerSet α) := instDecidableLTLowerSet α
  let _ : DecidableLE (LowerSet α) := instDecidableLELowerSet α
  Fintype.toLocallyFiniteOrder

/-- Finite enumeration of `UpperSet α` on a finite ordered type. -/
noncomputable scoped instance instFintypeUpperSet (α : Type*) [LE α] [Finite α] :
    Fintype (UpperSet α) :=
  Fintype.ofFinite _

/-- Finite enumeration of `Order.Antichain α` on a finite ordered type. -/
noncomputable scoped instance instFintypeAntichain (α : Type*) [LE α] [Finite α] :
    Fintype (Order.Antichain α) :=
  Fintype.ofFinite _

end Finiteness

/-! ### Labeled Counts, Ideal Counts, Moments, and Isomorphism Classes -/

section Counts

/-- `posetCount n` (`P(n)`, OEIS A001035) is the number of labeled partial orders on `Fin n`. -/
noncomputable def posetCount (n : ℕ) : ℕ :=
  Nat.card (PartialOrder (Fin n))

theorem posetCount_def (n : ℕ) : posetCount n = Nat.card (PartialOrder (Fin n)) := by
  rfl

/-- `topologyCount n` (`T(n)`, OEIS A000798) is the number of labeled topologies on `Fin n`. -/
noncomputable def topologyCount (n : ℕ) : ℕ :=
  Nat.card (TopologicalSpace (Fin n))

theorem topologyCount_def (n : ℕ) : topologyCount n = Nat.card (TopologicalSpace (Fin n)) := by
  rfl

/-- `t0TopologyCount n` is the number of labeled `T₀` topologies on `Fin n`. -/
noncomputable def t0TopologyCount (n : ℕ) : ℕ :=
  Nat.card { t : TopologicalSpace (Fin n) // @T0Space (Fin n) t }

theorem t0TopologyCount_def (n : ℕ) :
    t0TopologyCount n = Nat.card { t : TopologicalSpace (Fin n) // @T0Space (Fin n) t } := by
  rfl

/-- `idealCount Q` (`d(Q)`) is the number of order ideals (down-sets) of a poset `Q`. -/
noncomputable def idealCount (Q : Type*) [PartialOrder Q] : ℕ :=
  Nat.card (LowerSet Q)

theorem idealCount_def (Q : Type*) [PartialOrder Q] :
    idealCount Q = Nat.card (LowerSet Q) := by
  rfl

/-- `antichainCount Q` is the number of antichains of a poset `Q`. -/
noncomputable def antichainCount (Q : Type*) [PartialOrder Q] : ℕ :=
  Nat.card (Order.Antichain Q)

theorem antichainCount_def (Q : Type*) [PartialOrder Q] :
    antichainCount Q = Nat.card (Order.Antichain Q) := by
  rfl

/-- `idealCount Q` is strictly positive for finite `Q` because `⊥ : LowerSet Q` exists. -/
theorem idealCount_pos (Q : Type*) [PartialOrder Q] [Finite Q] : 0 < idealCount Q := by
  have : Finite (LowerSet Q) := finite_lowerSet Q
  have : Nonempty (LowerSet Q) := ⟨⊥⟩
  rw [idealCount_def]
  exact Nat.card_pos

/-- `idealCount Q` equals `Fintype.card (LowerSet Q)` for any `Fintype` instance. -/
theorem idealCount_eq_card (Q : Type*) [PartialOrder Q] [Fintype (LowerSet Q)] :
    idealCount Q = Fintype.card (LowerSet Q) := by
  rw [idealCount_def, Nat.card_eq_fintype_card]

/-- Order-isomorphic posets have the same number of order ideals. -/
theorem orderIso_idealCount_eq {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    (e : Q ≃o R) : idealCount Q = idealCount R := by
  rw [idealCount_def, idealCount_def]
  refine Nat.card_congr ?_
  exact
    { toFun := fun I => ⟨e.symm ⁻¹' (I : Set Q), I.lower.preimage e.symm.monotone⟩
      invFun := fun J => ⟨e ⁻¹' (J : Set R), J.lower.preimage e.monotone⟩
      left_inv := fun I => SetLike.coe_injective (by
        ext x
        simp)
      right_inv := fun J => SetLike.coe_injective (by
        ext y
        simp) }

/-- `moment m k` (`G(m, k)`) is the sum of `d(Q)^k` over all labeled posets `Q` on `Fin m`. -/
noncomputable def moment (m k : ℕ) : ℕ :=
  ∑ᶠ Q : PartialOrder (Fin m), @idealCount (Fin m) Q ^ k

theorem moment_def (m k : ℕ) :
    moment m k = ∑ᶠ Q : PartialOrder (Fin m), @idealCount (Fin m) Q ^ k := by
  rfl

/-- `moment m k` as a finite sum over any `Fintype (PartialOrder (Fin m))`. -/
theorem moment_eq_sum (m k : ℕ) [Fintype (PartialOrder (Fin m))] :
    moment m k = ∑ Q : PartialOrder (Fin m), @idealCount (Fin m) Q ^ k := by
  rw [moment_def, finsum_eq_sum_of_fintype]

/-- Order isomorphism equivalence relation on labeled partial orders on `Fin m`. -/
def posetIsoSetoid (m : ℕ) : Setoid (PartialOrder (Fin m)) where
  r Q₁ Q₂ := Nonempty (@OrderIso (Fin m) (Fin m) Q₁.toLE Q₂.toLE)
  iseqv :=
    { refl := fun Q => ⟨@OrderIso.refl (Fin m) Q.toLE⟩
      symm := fun {Q₁ Q₂} ⟨e⟩ => ⟨@OrderIso.symm (Fin m) (Fin m) Q₁.toLE Q₂.toLE e⟩
      trans := fun {Q₁ Q₂ Q₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@OrderIso.trans (Fin m) (Fin m) (Fin m) Q₁.toLE Q₂.toLE Q₃.toLE e₁ e₂⟩ }

theorem posetIsoSetoid_rel_iff {m : ℕ} {Q₁ Q₂ : PartialOrder (Fin m)} :
    (posetIsoSetoid m).r Q₁ Q₂ ↔ Nonempty (@OrderIso (Fin m) (Fin m) Q₁.toLE Q₂.toLE) := by
  rfl

/-- `PosetClass m` (`𝒫_m`) is the set of isomorphism classes of `m`-point posets. -/
abbrev PosetClass (m : ℕ) : Type :=
  Quotient (posetIsoSetoid m)

scoped instance instFinitePosetClass (m : ℕ) : Finite (PosetClass m) :=
  Finite.of_surjective _ Quotient.mk_surjective

/-- Finite enumeration of isomorphism classes `PosetClass m`. -/
noncomputable scoped instance instFintypePosetClass (m : ℕ) : Fintype (PosetClass m) :=
  Fintype.ofFinite _

/-- `unlabeledPosetCount m` (OEIS A000112) is the number of unlabeled posets on `m` points. -/
noncomputable def unlabeledPosetCount (m : ℕ) : ℕ :=
  Nat.card (PosetClass m)

theorem unlabeledPosetCount_def (m : ℕ) :
    unlabeledPosetCount m = Nat.card (PosetClass m) := by
  rfl

/-- `autOrder m Q` (`|Aut Q|`) is the cardinality of the automorphism group of `Q`. -/
noncomputable def autOrder (m : ℕ) (Q : PartialOrder (Fin m)) : ℕ :=
  Nat.card (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE)

theorem autOrder_def (m : ℕ) (Q : PartialOrder (Fin m)) :
    autOrder m Q = Nat.card (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE) := by
  rfl

/-- Every poset has at least the identity automorphism, so `0 < autOrder m Q`. -/
theorem autOrder_pos (m : ℕ) (Q : PartialOrder (Fin m)) : 0 < autOrder m Q := by
  have : Finite (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE) :=
    Finite.of_injective (fun f => f.toEquiv) fun f₁ f₂ h => by
      exact RelIso.ext (fun x => congr_arg (fun e : Fin m ≃ Fin m => e x) h)
  have : Nonempty (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE) :=
    ⟨@OrderIso.refl (Fin m) Q.toLE⟩
  rw [autOrder_def]
  exact Nat.card_pos

/-- Order-isomorphic posets on `Fin m` have equal automorphism-group cardinalities. -/
theorem orderIso_autOrder_eq {m : ℕ} {Q₁ Q₂ : PartialOrder (Fin m)}
    (e : @OrderIso (Fin m) (Fin m) Q₁.toLE Q₂.toLE) :
    autOrder m Q₁ = autOrder m Q₂ := by
  rw [autOrder_def, autOrder_def]
  let es := @OrderIso.symm (Fin m) (Fin m) Q₁.toLE Q₂.toLE e
  refine Nat.card_congr ?_
  exact
    { toFun := fun f =>
        @OrderIso.trans _ _ _ Q₂.toLE Q₁.toLE Q₂.toLE
          (@OrderIso.trans _ _ _ Q₂.toLE Q₁.toLE Q₁.toLE es f) e
      invFun := fun g =>
        @OrderIso.trans _ _ _ Q₁.toLE Q₂.toLE Q₁.toLE
          (@OrderIso.trans _ _ _ Q₁.toLE Q₂.toLE Q₂.toLE e g) es
      left_inv := fun f => RelIso.ext fun x => by
        change es (e (f (es (e x)))) = f x
        have h1 : es (e x) = x := e.toEquiv.symm_apply_apply x
        have h2 : es (e (f x)) = f x := e.toEquiv.symm_apply_apply (f x)
        rw [h1, h2]
      right_inv := fun g => RelIso.ext fun y => by
        change e (es (g (e (es y)))) = g y
        have h1 : e (es y) = y := e.toEquiv.apply_symm_apply y
        have h2 : e (es (g y)) = g y := e.toEquiv.apply_symm_apply (g y)
        rw [h1, h2] }

/-- `labelingWeight m Q` (`m! / |Aut Q|`) is the number of distinct labelings of `Q` on `Fin m`. -/
noncomputable def labelingWeight (m : ℕ) (Q : PartialOrder (Fin m)) : ℕ :=
  m.factorial / autOrder m Q

theorem labelingWeight_def (m : ℕ) (Q : PartialOrder (Fin m)) :
    labelingWeight m Q = m.factorial / autOrder m Q := by
  rfl

theorem orderIso_labelingWeight_eq {m : ℕ} {Q₁ Q₂ : PartialOrder (Fin m)}
    (e : @OrderIso (Fin m) (Fin m) Q₁.toLE Q₂.toLE) :
    labelingWeight m Q₁ = labelingWeight m Q₂ := by
  rw [labelingWeight_def, labelingWeight_def, orderIso_autOrder_eq e]

/-- Ideal count lifted to isomorphism classes `PosetClass m`. -/
noncomputable def classIdealCount {m : ℕ} : PosetClass m → ℕ :=
  Quotient.lift (fun Q : PartialOrder (Fin m) => @idealCount (Fin m) Q)
    fun Q₁ Q₂ ⟨e⟩ => @orderIso_idealCount_eq (Fin m) (Fin m) Q₁ Q₂ e

@[simp]
theorem classIdealCount_mk {m : ℕ} (Q : PartialOrder (Fin m)) :
    classIdealCount (Quotient.mk (posetIsoSetoid m) Q) = @idealCount (Fin m) Q := by
  rfl

/-- Labeling weight `m! / |Aut Q|` lifted to isomorphism classes `PosetClass m`. -/
noncomputable def classWeight {m : ℕ} : PosetClass m → ℕ :=
  Quotient.lift (labelingWeight m) fun _ _ ⟨e⟩ => orderIso_labelingWeight_eq e

@[simp]
theorem classWeight_mk {m : ℕ} (Q : PartialOrder (Fin m)) :
    classWeight (Quotient.mk (posetIsoSetoid m) Q) = labelingWeight m Q := by
  rfl

end Counts

/-! ### CRT Primes and Reported Numerical Constants (`arXiv:2606.31526v1`) -/

section Constants

/-- First 61-bit CRT prime `p₁ = 2^61 - 1` (Mersenne prime `M_61`). -/
def crtPrime1 : ℕ := 2305843009213693951

/-- Second 61-bit CRT prime `p₂`. -/
def crtPrime2 : ℕ := 2305843009213693921

/-- Third 61-bit CRT prime `p₃`. -/
def crtPrime3 : ℕ := 2305843009213693907

/-- Fourth 61-bit CRT prime `p₄`. -/
def crtPrime4 : ℕ := 2305843009213693723

/-- Family of the four 61-bit CRT primes used in Section 2.3 and Algorithm 1. -/
def crtPrime : Fin 4 → ℕ
  | 0 => crtPrime1
  | 1 => crtPrime2
  | 2 => crtPrime3
  | 3 => crtPrime4

theorem crtPrime1_def : crtPrime1 = 2305843009213693951 := by rfl
theorem crtPrime2_def : crtPrime2 = 2305843009213693921 := by rfl
theorem crtPrime3_def : crtPrime3 = 2305843009213693907 := by rfl
theorem crtPrime4_def : crtPrime4 = 2305843009213693723 := by rfl

@[simp] theorem crtPrime_zero : crtPrime 0 = crtPrime1 := by rfl
@[simp] theorem crtPrime_one : crtPrime 1 = crtPrime2 := by rfl
@[simp] theorem crtPrime_two : crtPrime 2 = crtPrime3 := by rfl
@[simp] theorem crtPrime_three : crtPrime 3 = crtPrime4 := by rfl

/-- Reported supporting constant `A` in `eq:Adef` (`p19.tex`, Section 2.1). -/
def reportedA : ℕ := 5325468436052842213619347019464238237629

/-- Reported labeled 15-point poset count `P(15)` (Section 3.2). -/
def reportedP15 : ℕ := 77567171020440688353049939

/-- Reported unlabeled 15-point poset count `A000112(15)` (Sections 2.2, 3.2). -/
def reportedUnlabeled15 : ℕ := 68275077901156

/-- Reported headline count `P(19) = A001035(19)` (Abstract, Section 4, Table 1). -/
def reportedP19 : ℕ := 646099441937791106493755218560442089979

/-- Reported labeled topology count `T(17) = A000798(17)` (Table 1). -/
def reportedT17 : ℕ := 134137950093337880672321868725846

/-- Reported labeled topology count `T(19) = A000798(19)` (Abstract, Table 1). -/
def reportedT19 : ℕ := 689054943207246404281592791142107048261

/-- Reported moment `G(15, 4)` (Section 2.1). -/
def reportedG15_4 : ℕ := 846002793378179474085677125510787278

/-- Reported moment `G(16, 0) = P(16)` (Table 1). -/
def reportedG16_0 : ℕ := 83480529785490157813844256579

/-- Reported moment `G(16, 1)` (Table 1). -/
def reportedG16_1 : ℕ := 28441643117705315333254490986318

/-- Reported moment `G(16, 2)` (Table 1). -/
def reportedG16_2 : ℕ := 11344858065618251316427764256980898

/-- Reported frontier moment `G(16, 3)` (Table 1). -/
def reportedG16_3 : ℕ := 5322963351172775869497071016032650486

/-- Reported fourth-power moment `G(16, 4)` (Table 1). -/
def reportedG16_4 : ℕ := 2954997625790351969485154266039478036626

/-- OEIS `A001035` modular periodicity modulus `lcm(1..20)`. -/
def oeisModulus : ℕ := 232792560

/-- Predicted residue `P(19) mod lcm(1..20)` recorded on OEIS `A001035`. -/
def oeisResidue : ℕ := 163279579

theorem reportedA_def : reportedA = 5325468436052842213619347019464238237629 := by rfl
theorem reportedP15_def : reportedP15 = 77567171020440688353049939 := by rfl
theorem reportedUnlabeled15_def : reportedUnlabeled15 = 68275077901156 := by rfl
theorem reportedP19_def : reportedP19 = 646099441937791106493755218560442089979 := by rfl
theorem reportedT17_def : reportedT17 = 134137950093337880672321868725846 := by rfl
theorem reportedT19_def : reportedT19 = 689054943207246404281592791142107048261 := by rfl
theorem reportedG15_4_def : reportedG15_4 = 846002793378179474085677125510787278 := by rfl
theorem reportedG16_0_def : reportedG16_0 = 83480529785490157813844256579 := by rfl
theorem reportedG16_1_def : reportedG16_1 = 28441643117705315333254490986318 := by rfl
theorem reportedG16_2_def : reportedG16_2 = 11344858065618251316427764256980898 := by rfl
theorem reportedG16_3_def : reportedG16_3 = 5322963351172775869497071016032650486 := by rfl
theorem reportedG16_4_def : reportedG16_4 = 2954997625790351969485154266039478036626 := by rfl
theorem oeisModulus_def : oeisModulus = 232792560 := by rfl
theorem oeisResidue_def : oeisResidue = 163279579 := by rfl

end Constants

end

end Papers.arxiv_2606_31526
