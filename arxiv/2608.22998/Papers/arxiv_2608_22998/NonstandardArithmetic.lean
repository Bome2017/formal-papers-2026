module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Lattice.Order

/-!
# Nonstandard Models of Arithmetic, Dedekind Categoricity, and Fixpoint Induction

Section 5 (`sec:NonstandardModelsArithmetics`, `main.tex:103-132`), the first-order compactness
remark in Section 9 (`main.tex:280`), and the ordinal-vs-Skolem remark in Section 15
(`main.tex:370-371`) of Patrick Cousot, *Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.PeanoModel`, `PeanoHom`, `PeanoIso`: models of Peano's zero and
  successor axioms (`main.tex:104`).
- `Papers.arxiv_2608_22998.SatisfiesRecurrence`, `SatisfiesInfiniteDescent`: Dedekind's
  second-order recurrence principle and Fermat's contrapositive infinite descent (`main.tex:108`).
- `Papers.arxiv_2608_22998.skolemModel`: Skolem's nonstandard model `ℕ ⊕ ℤ` (`main.tex:105-106`).
- `Papers.arxiv_2608_22998.peanoStep`, `natLfp`: Tarski least-fixpoint definition
  `ℕ = lfp_⊆ (λ X. {0} ∪ S(X))` (`eq:def:nat:lfp`, `main.tex:112-116`).

## Main results

- `Papers.arxiv_2608_22998.satisfiesRecurrence_iff_infiniteDescent`: equivalence of recurrence
  and Fermat's infinite descent (`main.tex:108`).
- `Papers.arxiv_2608_22998.skolemModel_not_satisfiesRecurrence`, `skolemModel_not_iso_nat`:
  Skolem's model satisfies Peano's axioms yet violates recurrence and is non-isomorphic to `ℕ`
  (`main.tex:105-108`).
- `Papers.arxiv_2608_22998.dedekind_categoricity`: any two Dedekind–Peano models are uniquely
  isomorphic (`main.tex:108, 131`).
- `Papers.arxiv_2608_22998.nat_erase_not_peano_closed`: removing any element from `ℕ` destroys
  closure under `0` and successor (`main.tex:110`).
- `Papers.arxiv_2608_22998.park_fixpoint_induction_iff` and
  `eq_natLfp_iff_closed_and_recurrence`: Park's fixpoint induction derivation and equivalence
  with Dedekind's recurrence characterization (`main.tex:118-129`).
- `Papers.arxiv_2608_22998.exists_nonstandard_elementary_model_nat`: by first-order compactness,
  every first-order language on `ℕ` admits a non-isomorphic elementarily equivalent model
  (`main.tex:280`).
- `Papers.arxiv_2608_22998.ordinal_omega0_no_pred`: `Ordinal` is not a Skolem Peano model
  because the limit ordinal `ω ≠ 0` has no predecessor (`main.tex:370-371`).
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Peano models, recurrence, Skolem's model, and Dedekind categoricity -/

/-- A model `(Carrier, zero, succ)` of Peano's first-order zero/successor axioms
(`main.tex:104`). -/
structure PeanoModel : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Distinguished zero element `0`. -/
  zero : Carrier
  /-- Successor function `S`. -/
  succ : Carrier → Carrier
  /-- Zero is not a successor (`∀ n, S n ≠ 0`). -/
  succ_ne_zero : ∀ n : Carrier, succ n ≠ zero
  /-- Successor is injective (`∀ n m, S n = S m → n = m`). -/
  succ_injective : Function.Injective succ

/-- Structure-preserving homomorphism between Peano models. -/
@[ext]
structure PeanoHom (M : PeanoModel.{u}) (N : PeanoModel.{v}) : Type (max u v) where
  /-- Underlying function between carriers. -/
  toFun : M.Carrier → N.Carrier
  /-- Preservation of zero. -/
  map_zero : toFun M.zero = N.zero
  /-- Preservation of successor. -/
  map_succ : ∀ n : M.Carrier, toFun (M.succ n) = N.succ (toFun n)

/-- Isomorphism between Peano models. -/
@[ext]
structure PeanoIso (M : PeanoModel.{u}) (N : PeanoModel.{v}) : Type (max u v) where
  /-- Underlying bijection between carriers. -/
  toEquiv : M.Carrier ≃ N.Carrier
  /-- Preservation of zero. -/
  map_zero : toEquiv M.zero = N.zero
  /-- Preservation of successor. -/
  map_succ : ∀ n : M.Carrier, toEquiv (M.succ n) = N.succ (toEquiv n)

/-- Canonical Peano model on `ℕ`. -/
@[expose] def natPeanoModel : PeanoModel.{0} where
  Carrier := ℕ
  zero := 0
  succ := Nat.succ
  succ_ne_zero := Nat.succ_ne_zero
  succ_injective := Nat.succ_injective

/-- Dedekind's second-order induction / recurrence principle on a Peano model (`main.tex:108`). -/
def SatisfiesRecurrence (M : PeanoModel.{u}) : Prop :=
  ∀ P : Set M.Carrier, M.zero ∈ P → (∀ n ∈ P, M.succ n ∈ P) → ∀ n : M.Carrier, n ∈ P

/-- Fermat's infinite descent principle as the contrapositive of recurrence (`main.tex:108`). -/
def SatisfiesInfiniteDescent (M : PeanoModel.{u}) : Prop :=
  ∀ P : Set M.Carrier, M.zero ∈ P → (∀ n : M.Carrier, M.succ n ∉ P → n ∉ P) →
    ∀ n : M.Carrier, n ∈ P

/-- Equivalence between Dedekind's recurrence principle and Fermat's infinite descent
(`main.tex:108`). -/
theorem satisfiesRecurrence_iff_infiniteDescent (M : PeanoModel.{u}) :
    SatisfiesRecurrence M ↔ SatisfiesInfiniteDescent M := by
  constructor
  · intro hrec P h0 hdesc
    refine hrec P h0 (fun n hn => ?_)
    by_contra hns
    exact hdesc n hns hn
  · intro hdesc P h0 hstep
    exact hdesc P h0 (fun n hns hn => hns (hstep n hn))

/-- `ℕ` satisfies Dedekind's recurrence principle. -/
theorem natPeanoModel_satisfiesRecurrence : SatisfiesRecurrence natPeanoModel := by
  intro P h0 hstep n
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-- Skolem's nonstandard model `S = ℕ ⊕ ℤ` (`0 < 1 < 2 < … < … -2 < -1 < 0' < 1' < 2' …`,
`main.tex:105-106`). -/
@[expose] def skolemModel : PeanoModel.{0} where
  Carrier := ℕ ⊕ ℤ
  zero := Sum.inl 0
  succ x := match x with
    | Sum.inl n => Sum.inl (n + 1)
    | Sum.inr z => Sum.inr (z + 1)
  succ_ne_zero x := by
    cases x with
    | inl n => simp
    | inr z => simp
  succ_injective x y h := by
    cases x <;> cases y
    · simp only [Sum.inl.injEq] at h
      exact congrArg Sum.inl (Nat.succ.inj h)
    · cases h
    · cases h
    · simp only [Sum.inr.injEq] at h
      exact congrArg Sum.inr (by omega)

/-- Skolem's model violates Dedekind's recurrence principle, witnessed by the standard part
`P = {0, 1, 2, …}` (`main.tex:108`). -/
theorem skolemModel_not_satisfiesRecurrence : ¬ SatisfiesRecurrence skolemModel := by
  intro hrec
  have hmem : Sum.inr (0 : ℤ) ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ ℤ) := by
    apply hrec (Set.range Sum.inl)
    · exact ⟨0, rfl⟩
    · rintro x ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩
  rcases hmem with ⟨n, hn⟩
  cases hn

/-- The canonical recursion homomorphism from `ℕ` to any Peano model `M`. -/
def natToPeanoHom (M : PeanoModel.{u}) : PeanoHom natPeanoModel M where
  toFun n := Nat.rec M.zero (fun _ acc => M.succ acc) n
  map_zero := rfl
  map_succ _ := rfl

/-- Any Peano homomorphism out of a model satisfying recurrence is unique. -/
theorem peanoHom_unique {M : PeanoModel.{u}} {N : PeanoModel.{v}} (hM : SatisfiesRecurrence M)
    (f g : PeanoHom M N) : f = g := by
  apply PeanoHom.ext
  funext n
  have hmem : n ∈ { x : M.Carrier | f.toFun x = g.toFun x } := by
    apply hM
    · change f.toFun M.zero = g.toFun M.zero
      rw [f.map_zero, g.map_zero]
    · intro k hk
      change f.toFun (M.succ k) = g.toFun (M.succ k)
      rw [f.map_succ, g.map_succ, hk]
  exact hmem

/-- The canonical homomorphism `natToPeanoHom M` is injective for every Peano model `M`. -/
theorem natToPeanoHom_injective (M : PeanoModel.{u}) :
    Function.Injective (natToPeanoHom M).toFun := by
  intro m n hmn
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      exfalso
      exact M.succ_ne_zero _ hmn.symm
  | succ k ih =>
    cases n with
    | zero =>
      exfalso
      exact M.succ_ne_zero _ hmn
    | succ j =>
      exact congrArg Nat.succ (ih (M.succ_injective hmn))

/-- Skolem's model is not isomorphic to `ℕ`, showing that Peano's first-order zero/successor
axioms are not categorical (`main.tex:105-106`). -/
theorem skolemModel_not_iso_nat : IsEmpty (PeanoIso natPeanoModel skolemModel) := by
  refine ⟨fun e => ?_⟩
  let h : PeanoHom natPeanoModel skolemModel :=
    ⟨e.toEquiv, e.map_zero, e.map_succ⟩
  have heq : h = natToPeanoHom skolemModel :=
    peanoHom_unique natPeanoModel_satisfiesRecurrence h (natToPeanoHom skolemModel)
  have hval : ∀ n : ℕ, (natToPeanoHom skolemModel).toFun n = Sum.inl n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change skolemModel.succ ((natToPeanoHom skolemModel).toFun k) = Sum.inl (k + 1)
      rw [ih]
      rfl
  obtain ⟨n, hn⟩ := e.toEquiv.surjective (Sum.inr (0 : ℤ))
  have hfn : e.toEquiv n = (Sum.inl n : ℕ ⊕ ℤ) := by
    have h1 : e.toEquiv n = (natToPeanoHom skolemModel).toFun n :=
      congrFun (congrArg PeanoHom.toFun heq) n
    exact h1.trans (hval n)
  rw [hfn] at hn
  cases hn

/-- Every Peano model satisfying Dedekind's recurrence principle is isomorphic to `ℕ`
(`main.tex:108, 131`). -/
noncomputable def dedekindIsoNat (M : PeanoModel.{u}) (hM : SatisfiesRecurrence M) :
    PeanoIso natPeanoModel M :=
  have hsurj : Function.Surjective (natToPeanoHom M).toFun := by
    intro y
    apply hM (Set.range (natToPeanoHom M).toFun)
    · exact ⟨natPeanoModel.zero, (natToPeanoHom M).map_zero⟩
    · rintro x ⟨n, rfl⟩
      exact ⟨natPeanoModel.succ n, (natToPeanoHom M).map_succ n⟩
  have hbij : Function.Bijective (natToPeanoHom M).toFun :=
    ⟨natToPeanoHom_injective M, hsurj⟩
  { toEquiv := Equiv.ofBijective (natToPeanoHom M).toFun hbij
    map_zero := (natToPeanoHom M).map_zero
    map_succ := (natToPeanoHom M).map_succ }

/-- Symmetry of Peano model isomorphisms. -/
def PeanoIso.symm {M : PeanoModel.{u}} {N : PeanoModel.{v}} (e : PeanoIso M N) : PeanoIso N M where
  toEquiv := e.toEquiv.symm
  map_zero := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_zero]
  map_succ n := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_succ, e.toEquiv.apply_symm_apply]

/-- Composition of Peano model isomorphisms. -/
def PeanoIso.trans {M : PeanoModel.{u}} {N : PeanoModel.{v}} {K : PeanoModel.{w}}
    (e₁ : PeanoIso M N) (e₂ : PeanoIso N K) : PeanoIso M K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero := by simp [e₁.map_zero, e₂.map_zero]
  map_succ n := by simp [e₁.map_succ, e₂.map_succ]

/-- Dedekind's categoricity theorem (`main.tex:108, 131`): any two Peano models satisfying
second-order recurrence are uniquely isomorphic. -/
theorem dedekind_categoricity (M₁ : PeanoModel.{u}) (M₂ : PeanoModel.{v})
    (h₁ : SatisfiesRecurrence M₁) (h₂ : SatisfiesRecurrence M₂) :
    Nonempty (PeanoIso M₁ M₂) ∧ Subsingleton (PeanoIso M₁ M₂) := by
  refine ⟨⟨(dedekindIsoNat M₁ h₁).symm.trans (dedekindIsoNat M₂ h₂)⟩, ⟨fun e₁ e₂ => ?_⟩⟩
  let f₁ : PeanoHom M₁ M₂ := ⟨e₁.toEquiv, e₁.map_zero, e₁.map_succ⟩
  let f₂ : PeanoHom M₁ M₂ := ⟨e₂.toEquiv, e₂.map_zero, e₂.map_succ⟩
  have hfun : f₁ = f₂ := peanoHom_unique h₁ f₁ f₂
  apply PeanoIso.ext
  apply Equiv.ext
  exact congrFun (congrArg PeanoHom.toFun hfun)

/-- Minimality of `ℕ` (`main.tex:110`): deleting any natural number `n` breaks closure under `0`
and `Nat.succ`. -/
theorem nat_erase_not_peano_closed (n : ℕ) :
    ¬ (0 ∈ (Set.univ \ {n} : Set ℕ) ∧
        ∀ k ∈ (Set.univ \ {n} : Set ℕ), k + 1 ∈ (Set.univ \ {n} : Set ℕ)) := by
  rintro ⟨h0, hstep⟩
  have hall : ∀ m : ℕ, m ∈ (Set.univ \ {n} : Set ℕ) := by
    intro m
    induction m with
    | zero => exact h0
    | succ k ih => exact hstep k ih
  exact (hall n).2 rfl

/-! ### Fixpoint definition of `ℕ` and Park's fixpoint induction (`main.tex:112-129`) -/

section FixpointNat

variable {U : Type u}

/-- Monotone Peano transformer `F(X) ≜ {z} ∪ {s n | n ∈ X}` on `wp(U)` (`main.tex:115-116`). -/
def peanoStep (z : U) (s : U → U) : Set U →o Set U where
  toFun X := {z} ∪ s '' X
  monotone' _ _ hXY := Set.union_subset_union_right _ (Set.image_mono hXY)

/-- Least-fixpoint natural numbers `ℕ_U ≜ lfp_⊆ F` inside a universe `U`
(`eq:def:nat:lfp`, `main.tex:113`). -/
def natLfp (z : U) (s : U → U) : Set U := (peanoStep z s).lfp

/-- Park's fixpoint induction equivalence (`main.tex:118-128`):
`lfp_⊆ F ⊆ P ↔ ∃ I, F(I) ⊆ I ∧ I ⊆ P ↔ ∃ I, z ∈ I ∧ (∀ n ∈ I, s n ∈ I) ∧ I ⊆ P`. -/
theorem park_fixpoint_induction_iff (z : U) (s : U → U) (P : Set U) :
    (natLfp z s ⊆ P ↔ ∃ I : Set U, peanoStep z s I ⊆ I ∧ I ⊆ P) ∧
    (natLfp z s ⊆ P ↔ ∃ I : Set U, z ∈ I ∧ (∀ n ∈ I, s n ∈ I) ∧ I ⊆ P) := by
  have h1 : natLfp z s ⊆ P ↔ ∃ I : Set U, peanoStep z s I ⊆ I ∧ I ⊆ P := by
    constructor
    · intro hsub
      exact ⟨natLfp z s, le_of_eq (OrderHom.map_lfp (peanoStep z s)), hsub⟩
    · rintro ⟨I, hFI, hIP⟩
      exact (OrderHom.lfp_le (peanoStep z s) hFI).trans hIP
  have h2 : (∃ I : Set U, peanoStep z s I ⊆ I ∧ I ⊆ P) ↔
      (∃ I : Set U, z ∈ I ∧ (∀ n ∈ I, s n ∈ I) ∧ I ⊆ P) := by
    constructor
    · rintro ⟨I, hFI, hIP⟩
      refine ⟨I, hFI (Or.inl rfl), fun n hn => hFI (Or.inr ⟨n, hn, rfl⟩), hIP⟩
    · rintro ⟨I, hz, hs, hIP⟩
      refine ⟨I, ?_, hIP⟩
      rintro x (rfl | ⟨n, hn, rfl⟩)
      · exact hz
      · exact hs n hn
  exact ⟨h1, h1.trans h2⟩

/-- Equivalence between the fixpoint definition `N = lfp_⊆ F` and requiring `z ∈ N`, closure
under `s`, and validity of the recurrence principle on `N` (`main.tex:129`). -/
theorem eq_natLfp_iff_closed_and_recurrence (z : U) (s : U → U) (N : Set U) :
    N = natLfp z s ↔
      z ∈ N ∧ (∀ n ∈ N, s n ∈ N) ∧
        ∀ P : Set U, z ∈ P → (∀ n ∈ N, n ∈ P → s n ∈ P) → N ⊆ P := by
  constructor
  · rintro rfl
    have hfix : peanoStep z s (natLfp z s) = natLfp z s := OrderHom.map_lfp (peanoStep z s)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hfix]; exact Or.inl rfl
    · intro n hn; rw [← hfix]; exact Or.inr ⟨n, hn, rfl⟩
    · intro P hz hstep
      have hsub : peanoStep z s (natLfp z s ∩ P) ⊆ natLfp z s ∩ P := by
        rintro x (rfl | ⟨n, ⟨hn, hnP⟩, rfl⟩)
        · exact ⟨by rw [← hfix]; exact Or.inl rfl, hz⟩
        · exact ⟨by rw [← hfix]; exact Or.inr ⟨n, hn, rfl⟩, hstep n hn hnP⟩
      exact (OrderHom.lfp_le (peanoStep z s) hsub).trans Set.inter_subset_right
  · rintro ⟨hz, hs, hrec⟩
    apply Set.Subset.antisymm
    · have hfix : peanoStep z s (natLfp z s) = natLfp z s := OrderHom.map_lfp (peanoStep z s)
      exact hrec (natLfp z s) (by rw [← hfix]; exact Or.inl rfl)
        (fun n _ hn => by rw [← hfix]; exact Or.inr ⟨n, hn, rfl⟩)
    · apply OrderHom.lfp_le (peanoStep z s)
      rintro x (rfl | ⟨n, hn, rfl⟩)
      · exact hz
      · exact hs n hn

/-- When `s` is injective and omits `z`, `natLfp z s` forms a Peano model satisfying Dedekind's
recurrence principle (`main.tex:111-116`). -/
def natLfpPeanoModel (z : U) (s : U → U) (hne : ∀ u : U, s u ≠ z)
    (hinj : Function.Injective s) : PeanoModel.{u} where
  Carrier := natLfp z s
  zero := ⟨z, by change z ∈ (peanoStep z s).lfp; rw [← OrderHom.map_lfp]; exact Or.inl rfl⟩
  succ x := ⟨s x.1, by
    change s x.1 ∈ (peanoStep z s).lfp
    rw [← OrderHom.map_lfp]
    exact Or.inr ⟨x.1, x.2, rfl⟩⟩
  succ_ne_zero x h := hne x.1 (congrArg Subtype.val h)
  succ_injective x y h := Subtype.ext (hinj (congrArg Subtype.val h))

/-- `natLfpPeanoModel` satisfies Dedekind's recurrence principle. -/
theorem natLfpPeanoModel_satisfiesRecurrence (z : U) (s : U → U) (hne : ∀ u : U, s u ≠ z)
    (hinj : Function.Injective s) :
    SatisfiesRecurrence (natLfpPeanoModel z s hne hinj) := by
  intro P h0 hstep ⟨x, hx⟩
  have hrec := ((eq_natLfp_iff_closed_and_recurrence z s (natLfp z s)).mp rfl).2.2
  have hsub : natLfp z s ⊆ { u : U | ∃ hu : u ∈ natLfp z s, (⟨u, hu⟩ : natLfp z s) ∈ P } := by
    apply hrec
    · exact ⟨by change z ∈ (peanoStep z s).lfp; rw [← OrderHom.map_lfp]; exact Or.inl rfl, h0⟩
    · rintro n _ ⟨hn, hnP⟩
      refine ⟨?_, hstep ⟨n, hn⟩ hnP⟩
      change s n ∈ (peanoStep z s).lfp
      rw [← OrderHom.map_lfp]
      exact Or.inr ⟨n, hn, rfl⟩
  rcases hsub hx with ⟨_, hmem⟩
  exact hmem

end FixpointNat

/-! ### First-order compactness and nonstandard models (`main.tex:280`) -/

/-- By the compactness theorem of first-order logic (`main.tex:280`), for any first-order
language `L` interpreted on `ℕ`, there exists a model `N` that is elementarily equivalent to `ℕ`
(satisfying every first-order sentence true in `ℕ`) yet not bijective with `ℕ` (and in
particular non-isomorphic to `ℕ`). -/
theorem exists_nonstandard_elementary_model_nat (L : FirstOrder.Language.{u, v})
    [L.Structure ℕ] :
    ∃ (N : Type (max u v)) (_ : L.Structure N),
      FirstOrder.Language.ElementarilyEquivalent L ℕ N ∧ IsEmpty (ℕ ≃ N) := by
  classical
  obtain ⟨N, hcard⟩ :=
    FirstOrder.Language.Theory.exists_large_model_of_infinite_model
      (L := L) (L.completeTheory ℕ) (Order.succ Cardinal.aleph0.{max u v}) ℕ
  refine ⟨N, inferInstance, ?_, ?_⟩
  · rw [FirstOrder.Language.elementarilyEquivalent_iff]
    intro φ
    exact (FirstOrder.Language.realize_iff_of_model_completeTheory (L := L) (M := ℕ) (N := N)
      φ).symm
  · refine ⟨fun e => ?_⟩
    have hcard_eq : Cardinal.lift.{max u v} (Cardinal.mk ℕ) = Cardinal.mk N :=
      Cardinal.mk_congr (Equiv.ulift.trans e)
    have hcard' : Order.succ Cardinal.aleph0.{max u v} ≤ Cardinal.mk N := by
      simpa only [Cardinal.lift_id] using hcard
    rw [← hcard_eq, Cardinal.mk_denumerable, Cardinal.lift_aleph0] at hcard'
    exact not_lt_of_ge hcard' (Order.lt_succ Cardinal.aleph0.{max u v})

/-! ### Ordinals vs. Skolem models (`main.tex:370-371`) -/

/-- `Ordinal` is not a Skolem model of Peano arithmetic (`main.tex:370-371`): the first infinite
limit ordinal `ω` is nonzero yet has no immediate predecessor `α + 1 = ω`. -/
theorem ordinal_omega0_no_pred :
    (Ordinal.omega0 : Ordinal.{u}) ≠ 0 ∧ ¬ ∃ α : Ordinal.{u}, α + 1 = Ordinal.omega0 := by
  refine ⟨Ordinal.omega0_ne_zero, ?_⟩
  rintro ⟨α, hα⟩
  have hlt : α < Ordinal.omega0 := by
    rw [← hα]
    exact Order.lt_succ α
  rcases Ordinal.lt_omega0.mp hlt with ⟨n, rfl⟩
  have hsucc : ((n : Ordinal.{u}) + 1) < Ordinal.omega0 := by
    have : ((n + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 (n + 1)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  rw [hα] at hsucc
  exact lt_irrefl _ hsucc

end Papers.arxiv_2608_22998
