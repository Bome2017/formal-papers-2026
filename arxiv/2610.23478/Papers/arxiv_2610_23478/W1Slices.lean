module

public import PaperLib.Algebra.Semiring.LimitVariety
public import Mathlib.Order.WellQuasiOrder
public import Papers.arxiv_2610_23478.W1Basis

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# The Six-Element Semiring `SR_6` and the `λ`-Slice of `W_1` (§5.2–§5.3)

This module formalizes the well-quasi-order finite-basis criterion, the explicit 6-element
semiring `SR_6`, the `λ`-branch of Proposition `lem:limit-small-slices` of `arXiv:2610.23478`,
and shared generators/bridges for the remaining slices:

1. `exists_finset_wqo_cover` and `isFinitelyBasedClass_of_wqo_absorb`: finite generator
   extraction from well-quasi-ordered absorption encodings.
2. Six-element semiring `SR6` (`AddIdempSemiring.SR6`), proof of `lem:sr6-hsp`
   (`AddIdempSemiring.variety SR6 ⊆ W_1`), and refutations of `η`, `σ`, `λ`, `ρ`, and
   `xy + yx ≈ yx + y^2` in `SR6`.
3. `varietyW1With` (`W_1[ε]`), concrete generators `ENil` and `RCh`, bundled law unpacking
   (`bundled_w1_laws`, `bundled_varietyW1With_laws`), and the `λ`-branch:
   `W_1[λ] = V(E_nil)` and `IsHereditarilyFinitelyBasedClass (varietyW1With lambdaEq)`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### WQO Finite-Basis Extraction -/

section WQOFiniteness

/-- Every subset of a well-quasi-ordered type admits a finite generating subset under `r`. -/
theorem exists_finset_wqo_cover {α : Type*} {r : α → α → Prop}
    (hr : WellQuasiOrdered r) (S : Set α) :
    ∃ F : Finset α, (F : Set α) ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ F, r y x := by
  classical
  by_contra! hno
  let Bad := {l : List α // (∀ x ∈ l, x ∈ S) ∧ l.Pairwise (fun x y ↦ ¬ r y x)}
  have hnext (p : Bad) : ∃ z, z ∈ S ∧ ∀ y ∈ p.1, ¬ r y z := by
    have hsub : (p.1.toFinset : Set α) ⊆ S := fun x hx ↦ p.2.1 x (List.mem_toFinset.mp hx)
    obtain ⟨z, hzS, hz⟩ := hno p.1.toFinset hsub
    exact ⟨z, hzS, fun y hy ↦ hz y (List.mem_toFinset.mpr hy)⟩
  let step (p : Bad) : Bad :=
    let z := Classical.choose (hnext p)
    let hz := Classical.choose_spec (hnext p)
    ⟨z :: p.1,
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hz.1) (p.2.1 x),
      List.pairwise_cons.mpr ⟨hz.2, p.2.2⟩⟩
  let base : Bad := ⟨[], ⟨(fun _ h ↦ nomatch h), List.Pairwise.nil⟩⟩
  let seqP : ℕ → Bad := Nat.rec (motive := fun _ ↦ Bad) base (fun _ p ↦ step p)
  let f (n : ℕ) : α := Classical.choose (hnext (seqP n))
  have hmem : ∀ m n : ℕ, m < n → f m ∈ (seqP n).1 := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero m hmn).elim
    | succ k ih =>
      change f m ∈ f k :: (seqP k).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  obtain ⟨m, n, hmn, hrmn⟩ := hr f
  exact (Classical.choose_spec (hnext (seqP n))).2 (f m) (hmem m n hmn) hrmn

/-- Any equational subvariety of `V = Mod(E₀)` (`E₀` finite) whose valid equations reduce modulo
`V` to finite sets of WQO-upward-closed finitary equations is finitely based. -/
theorem isFinitelyBasedClass_of_wqo_absorb
    {V : Set (Bundled.{0} addIdempSemiring.Structure)}
    {E₀ : Set addIdempSemiring.FinEquation} (hE₀ : E₀.Finite) (hV : V = modelsFinEquations E₀)
    {K : Set (Bundled.{0} addIdempSemiring.Structure)} (hKvar : IsEquationalVariety K)
    (hKV : K ⊆ V) {Enc : Type*} {r : Enc → Enc → Prop} (hr : WellQuasiOrdered r)
    (toEq : Enc → addIdempSemiring.FinEquation)
    (hred : ∀ e ∈ finEquationalTheory K, ∃ S : Finset Enc,
      (∀ c ∈ S, toEq c ∈ finEquationalTheory K) ∧
      ∀ A ∈ V, (∀ c ∈ S, SatisfiesEquation A (toEq c).2.1 (toEq c).2.2) →
        SatisfiesEquation A e.2.1 e.2.2)
    (hmono : ∀ ⦃c₁ c₂ : Enc⦄, r c₁ c₂ → ∀ A ∈ V,
      SatisfiesEquation A (toEq c₁).2.1 (toEq c₁).2.2 →
      SatisfiesEquation A (toEq c₂).2.1 (toEq c₂).2.2) :
    IsFinitelyBasedClass K := by
  classical
  let S : Set Enc := {c : Enc | toEq c ∈ finEquationalTheory K}
  obtain ⟨F, hFS, hcov⟩ := exists_finset_wqo_cover hr S
  refine ⟨E₀ ∪ (F.image toEq : Set addIdempSemiring.FinEquation),
    hE₀.union (F.image toEq).finite_toSet, ?_⟩
  rw [modelsFinEquations_union, ← hV]
  refine Set.Subset.antisymm (Set.subset_inter hKV ?_) ?_
  · intro A hAK
    rw [mem_modelsFinEquations_iff]
    rintro e he
    rw [Finset.mem_coe, Finset.mem_image] at he
    rcases he with ⟨c, hcF, rfl⟩
    exact hFS hcF A hAK
  · rintro A ⟨hAV, hAF⟩
    rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hKvar,
      mem_modelsFinEquations_iff]
    intro e heK
    obtain ⟨Se, hSeK, hSe⟩ := hred e heK
    refine hSe A hAV fun c hcSe ↦ ?_
    obtain ⟨c₀, hc₀F, hrc⟩ := hcov c (hSeK c hcSe)
    refine hmono hrc A hAV ?_
    exact mem_modelsFinEquations_iff.mp hAF (toEq c₀)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc₀F))

end WQOFiniteness

/-! ### Section 5.2: The Six-Element Semiring `SR6`, `lem:sr6-hsp`, and Slices -/

section SR6Model

private lemma sr6_comm : ∀ a b : SR6, a * b = b * a := SR6.mul_comm
private lemma sr6_cubic : ∀ a b c : SR6, a * b * c = a * a * a * b * c := by
  simp only [SR6.mul_eq_mulOp, SR6.mulOp_def]; decide
private lemma sr6_square : ∀ a : SR6, a + a * a = a * a * a := by
  simp only [SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def]; decide
private lemma sr6_mixed : ∀ a b : SR6, a + a * b = a + a * b + a * a * a * b := by
  simp only [SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def]; decide
private lemma sr6_absorb : ∀ a b : SR6, a * a * a + a * b = a * a * a := by
  simp only [SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def]; decide
private lemma sr6_quad : ∀ a b : SR6, a * a + b * b = a * a + b * b + a * b := by
  simp only [SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def]; decide

theorem sr6_satisfies_w1RelAxioms :
    ∀ e ∈ w1RelAxioms, SatisfiesEquation SR6 e.2.1 e.2.2 := by
  intro e he
  simp only [w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [w1CommEq_def]; exact fun v ↦ by simpa using sr6_comm (v 0) (v 1)
  · rw [w1CubicEq_def]; exact fun v ↦ by simpa [mul_assoc] using sr6_cubic (v 0) (v 1) (v 2)
  · rw [w1SquareEq_def]; exact fun v ↦ by simpa using sr6_square (v 0)
  · rw [w1MixedEq_def]; exact fun v ↦ by simpa using sr6_mixed (v 0) (v 1)
  · rw [w1AbsorbEq_def]; exact fun v ↦ by simpa using sr6_absorb (v 0) (v 1)
  · rw [w1QuadraticEq_def]; exact fun v ↦ by simpa using sr6_quad (v 0) (v 1)

/-- **Proposition `lem:sr6-hsp`**: `V(SR_6) ⊆ W_1`. -/
theorem variety_sr6_subset_varietyW_one :
    AddIdempSemiring.variety SR6 ⊆ varietyW 1 := by
  rw [varietyW_one_eq_modelsFinEquations]
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_modelsFinEquations (L := addIdempSemiring) w1Basis)
  rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
    Set.singleton_subset_iff, mem_modelsFinEquations_iff]
  rintro e (he | he)
  · exact satisfies_aiAxioms (S := SR6) e (Finset.mem_coe.mp he)
  · exact sr6_satisfies_w1RelAxioms e (Finset.mem_coe.mp he)

/-- Additional identity `λ : x + xy ≈ xy`. -/
def lambdaEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)), mulTerm (.var 0) (.var 1)⟩
theorem lambdaEq_def : lambdaEq =
    ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)), mulTerm (.var 0) (.var 1)⟩ := rfl

/-- Additional identity `σ : xy ≈ x^2 + y^2`. -/
def sigmaEq : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1)⟩
theorem sigmaEq_def : sigmaEq =
    ⟨2, mulTerm (.var 0) (.var 1),
      addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1)⟩ := rfl

/-- Additional identity `ρ : xy ≈ x^2 y`. -/
def rhoEq : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (powSuccTerm (.var 0) 1) (.var 1)⟩
theorem rhoEq_def : rhoEq =
    ⟨2, mulTerm (.var 0) (.var 1), mulTerm (powSuccTerm (.var 0) 1) (.var 1)⟩ := rfl

/-- Additional identity `η : x₁x₂ + x₂x₃ + x₃x₄ ≈ x₁x₂ + x₂x₃ + x₃x₄ + x₁x₄`. -/
def etaEq : addIdempSemiring.FinEquation :=
  ⟨4,
    addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
      (mulTerm (.var 2) (.var 3)),
    addTerm (addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
      (mulTerm (.var 2) (.var 3))) (mulTerm (.var 0) (.var 3))⟩
theorem etaEq_def : etaEq =
    ⟨4,
      addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
        (mulTerm (.var 2) (.var 3)),
      addTerm (addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
        (mulTerm (.var 2) (.var 3))) (mulTerm (.var 0) (.var 3))⟩ := rfl

/-- Refutation identity `xy + yx ≈ yx + y^2` failing in `SR_6` at `(2, 6)`. -/
def sqMixedEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 0)),
    addTerm (mulTerm (.var 1) (.var 0)) (powSuccTerm (.var 1) 1)⟩
theorem sqMixedEq_def : sqMixedEq =
    ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 0)),
      addTerm (mulTerm (.var 1) (.var 0)) (powSuccTerm (.var 1) 1)⟩ := rfl

/-- `SR_6` fails `η` at `(2, 6, 5, 4)`. -/
theorem not_satisfies_etaEq_sr6 :
    ¬ SatisfiesEquation SR6 etaEq.2.1 etaEq.2.2 := by
  intro h
  have hv := h ![SR6.e2, SR6.e6, SR6.e5, SR6.e4]
  simp only [etaEq_def, realize_addTerm, realize_mulTerm, Term.realize_var,
    SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def] at hv
  revert hv; decide

/-- `SR_6` fails `xy + yx ≈ yx + y^2` at `(2, 6)`. -/
theorem not_satisfies_sqMixedEq_sr6 :
    ¬ SatisfiesEquation SR6 sqMixedEq.2.1 sqMixedEq.2.2 := by
  intro h
  have hv := h ![SR6.e2, SR6.e6]
  simp only [sqMixedEq_def, realize_addTerm, realize_mulTerm, realize_powSuccTerm,
    Term.realize_var, powSucc_succ, powSucc_zero, SR6.add_eq_addOp, SR6.addOp_def,
    SR6.mul_eq_mulOp, SR6.mulOp_def] at hv
  revert hv; decide

/-- `SR_6` fails `λ`, `σ`, and `ρ` at `(2, 6)`. -/
theorem not_satisfies_small_slices_sr6 :
    ¬ SatisfiesEquation SR6 lambdaEq.2.1 lambdaEq.2.2 ∧
    ¬ SatisfiesEquation SR6 sigmaEq.2.1 sigmaEq.2.2 ∧
    ¬ SatisfiesEquation SR6 rhoEq.2.1 rhoEq.2.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := h ![SR6.e2, SR6.e6]
    simp only [lambdaEq_def, realize_addTerm, realize_mulTerm, Term.realize_var,
      SR6.add_eq_addOp, SR6.addOp_def, SR6.mul_eq_mulOp, SR6.mulOp_def] at hv
    revert hv; decide
  · have hv := h ![SR6.e2, SR6.e6]
    simp only [sigmaEq_def, realize_addTerm, realize_mulTerm, realize_powSuccTerm,
      Term.realize_var, powSucc_succ, powSucc_zero, SR6.add_eq_addOp, SR6.addOp_def,
      SR6.mul_eq_mulOp, SR6.mulOp_def] at hv
    revert hv; decide
  · have hv := h ![SR6.e2, SR6.e6]
    simp only [rhoEq_def, realize_mulTerm, realize_powSuccTerm, Term.realize_var, powSucc_succ,
      powSucc_zero, SR6.mul_eq_mulOp, SR6.mulOp_def] at hv
    revert hv; decide

/-- The subvariety `W_1[ε]` of `W_1` cut out by an additional equation `ε`. -/
def varietyW1With (eq : addIdempSemiring.FinEquation) :
    Set (Bundled.{0} addIdempSemiring.Structure) :=
  modelsFinEquations (w1Basis ∪ {eq})

theorem varietyW1With_def (eq : addIdempSemiring.FinEquation) :
    varietyW1With eq = modelsFinEquations (w1Basis ∪ {eq}) := rfl

theorem isEquationalVariety_varietyW1With (eq : addIdempSemiring.FinEquation) :
    IsEquationalVariety (varietyW1With eq) :=
  isEquationalVariety_modelsFinEquations _

theorem varietyW1With_subset_varietyW_one (eq : addIdempSemiring.FinEquation) :
    varietyW1With eq ⊆ varietyW 1 := by
  rw [varietyW1With_def, varietyW_one_eq_modelsFinEquations]
  exact modelsFinEquations_anti Set.subset_union_left

theorem mem_varietyW1With_iff {eq : addIdempSemiring.FinEquation}
    {A : Bundled.{0} addIdempSemiring.Structure} :
    A ∈ varietyW1With eq ↔ A ∈ varietyW 1 ∧ SatisfiesEquation A eq.2.1 eq.2.2 := by
  rw [varietyW1With_def, modelsFinEquations_union, Set.mem_inter_iff,
    varietyW_one_eq_modelsFinEquations, mem_modelsFinEquations_iff]
  exact and_congr Iff.rfl
    ⟨fun h ↦ h eq (Set.mem_singleton eq), fun h _ he ↦ Set.mem_singleton_iff.mp he ▸ h⟩

end SR6Model

/-! ### Concrete Generators `E_nil` and `R_ch` -/

section SmallGenerators

/-- Two-element semiring `E_nil = {e, ∞}` with `e + ∞ = ∞` and all products equal to `∞`. -/
inductive ENil : Type
  | e | infty
  deriving DecidableEq

namespace ENil

instance instFintype : Fintype ENil := ⟨{.e, .infty}, fun x ↦ by cases x <;> simp⟩
instance instNonempty : Nonempty ENil := ⟨.e⟩

instance instAddIdempSemiring : AddIdempSemiring ENil where
  add
    | .e, .e => .e
    | _, _ => .infty
  mul _ _ := .infty
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Explicit isomorphism `ENil ≃ T2`. -/
def equivT2 : ENil ≃[addIdempSemiring] T2 :=
  AddIdempSemiring.mkEquiv
    { toFun := fun | .e => .zero | .infty => .one
      invFun := fun | .zero => .e | .one => .infty
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

theorem satisfies_w1Basis_and_lambda :
    (∀ eq ∈ w1Basis, SatisfiesEquation ENil eq.2.1 eq.2.2) ∧
      SatisfiesEquation ENil lambdaEq.2.1 lambdaEq.2.2 := by
  refine ⟨?_, ?_⟩
  · rintro eq (heq | heq)
    · exact satisfies_aiAxioms eq (Finset.mem_coe.mp heq)
    · simp only [Finset.mem_coe, w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
      rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [w1CommEq_def]; exact fun v ↦ (by decide : ∀ x y : ENil, x * y = y * x) (v 0) (v 1)
      · rw [w1CubicEq_def]; exact fun v ↦ by
          simpa [mul_assoc] using (by decide : ∀ x y z : ENil, x * y * z = x * x * x * y * z)
            (v 0) (v 1) (v 2)
      · rw [w1SquareEq_def]; exact fun v ↦ (by decide : ∀ x : ENil, x + x * x = x * x * x) (v 0)
      · rw [w1MixedEq_def]; exact fun v ↦
          (by decide : ∀ x y : ENil, x + x * y = x + x * y + x * x * x * y) (v 0) (v 1)
      · rw [w1AbsorbEq_def]; exact fun v ↦
          (by decide : ∀ x y : ENil, x * x * x + x * y = x * x * x) (v 0) (v 1)
      · rw [w1QuadraticEq_def]; exact fun v ↦
          (by decide : ∀ x y : ENil, x * x + y * y = x * x + y * y + x * y) (v 0) (v 1)
  · rw [lambdaEq_def]
    exact fun v ↦ (by decide : ∀ x y : ENil, x + x * y = x * y) (v 0) (v 1)

end ENil

/-- Three-element chain semiring `R_ch = {0, e, ∞}` (`0 < e < ∞`) with multiplicative zero `0`
and all products of elements in `{e, ∞}` equal to `∞`. -/
inductive RCh : Type
  | zero | e | infty
  deriving DecidableEq

namespace RCh

instance instFintype : Fintype RCh := ⟨{.zero, .e, .infty}, fun x ↦ by cases x <;> simp⟩
instance instNonempty : Nonempty RCh := ⟨.zero⟩

instance instAddIdempSemiring : AddIdempSemiring RCh where
  add
    | .zero, y => y
    | x, .zero => x
    | .e, .e => .e
    | _, _ => .infty
  mul
    | .zero, _ => .zero
    | _, .zero => .zero
    | _, _ => .infty
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

theorem satisfies_w1Basis_and_rho :
    (∀ eq ∈ w1Basis, SatisfiesEquation RCh eq.2.1 eq.2.2) ∧
      SatisfiesEquation RCh rhoEq.2.1 rhoEq.2.2 := by
  refine ⟨?_, ?_⟩
  · rintro eq (heq | heq)
    · exact satisfies_aiAxioms eq (Finset.mem_coe.mp heq)
    · simp only [Finset.mem_coe, w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
      rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [w1CommEq_def]; exact fun v ↦ (by decide : ∀ x y : RCh, x * y = y * x) (v 0) (v 1)
      · rw [w1CubicEq_def]; exact fun v ↦ by
          simpa [mul_assoc] using (by decide : ∀ x y z : RCh, x * y * z = x * x * x * y * z)
            (v 0) (v 1) (v 2)
      · rw [w1SquareEq_def]; exact fun v ↦ (by decide : ∀ x : RCh, x + x * x = x * x * x) (v 0)
      · rw [w1MixedEq_def]; exact fun v ↦
          (by decide : ∀ x y : RCh, x + x * y = x + x * y + x * x * x * y) (v 0) (v 1)
      · rw [w1AbsorbEq_def]; exact fun v ↦
          (by decide : ∀ x y : RCh, x * x * x + x * y = x * x * x) (v 0) (v 1)
      · rw [w1QuadraticEq_def]; exact fun v ↦
          (by decide : ∀ x y : RCh, x * x + y * y = x * x + y * y + x * y) (v 0) (v 1)
  · rw [rhoEq_def]
    exact fun v ↦ (by decide : ∀ x y : RCh, x * y = x * x * y) (v 0) (v 1)

end RCh

end SmallGenerators

/-! ### Helper: Unpacking Bundled `W_1` Members -/

section BundledBridge

/-- Transfer `SatisfiesEquation` across `@toStructure A inst = A.str`. -/
theorem satisfiesEquation_iff_of_toStructure_eq {A : Bundled.{0} addIdempSemiring.Structure}
    {inst : AddIdempSemiring A} (hstr : @toStructure A inst = A.str)
    {α : Type*} (t₁ t₂ : addIdempSemiring.Term α) :
    SatisfiesEquation A t₁ t₂ ↔ @SatisfiesEquation _ A (@toStructure A inst) _ t₁ t₂ := by
  rcases A with ⟨α₀, str₀⟩
  dsimp only at inst hstr ⊢
  subst hstr
  rfl

/-- Extract the underlying `AddIdempSemiring` instance and `w1RelAxioms` laws for `A ∈ W_1`. -/
theorem bundled_w1_laws (A : Bundled.{0} addIdempSemiring.Structure) (hA : A ∈ varietyW 1) :
    ∃ (inst : AddIdempSemiring A), @toStructure A inst = A.str ∧
      (∀ eq ∈ w1RelAxioms, @SatisfiesEquation _ A (@toStructure A inst) _ eq.2.1 eq.2.2) := by
  rw [varietyW_one_eq_modelsFinEquations, mem_modelsFinEquations_iff] at hA
  have hai : ∀ eq ∈ aiAxioms, SatisfiesEquation A eq.2.1 eq.2.2 :=
    fun eq heq ↦ hA eq (Or.inl (Finset.mem_coe.mpr heq))
  let inst : AddIdempSemiring A := addIdempSemiringOfModels A hai
  have hcomp := compatible_addIdempSemiringOfModels A hai
  refine ⟨inst, toStructure_ofMemAiSemiringClass
    (aiSemiringClass_def ▸ mem_modelsFinEquations_iff.mpr fun eq heq ↦
      hai eq (Finset.mem_coe.mp heq)),
    fun eq heq ↦ ?_⟩
  rw [@satisfiesEquation_iff_of_compatible _ A inst.toAdd inst.toMul (@toStructure A inst) A.str
    (@instCompatibleToStructure A inst) hcomp]
  exact hA eq (Or.inr (Finset.mem_coe.mpr heq))

/-- Extract the underlying `AddIdempSemiring` instance, `w1RelAxioms`, and `eq0` for
`A ∈ W_1[eq0]`. -/
theorem bundled_varietyW1With_laws {eq0 : addIdempSemiring.FinEquation}
    (A : Bundled.{0} addIdempSemiring.Structure) (hA : A ∈ varietyW1With eq0) :
    ∃ (inst : AddIdempSemiring A), @toStructure A inst = A.str ∧
      (∀ eq ∈ w1RelAxioms, @SatisfiesEquation _ A (@toStructure A inst) _ eq.2.1 eq.2.2) ∧
      @SatisfiesEquation _ A (@toStructure A inst) _ eq0.2.1 eq0.2.2 := by
  rw [mem_varietyW1With_iff] at hA
  obtain ⟨inst, hstr, hw1⟩ := bundled_w1_laws A hA.1
  exact ⟨inst, hstr, hw1, (satisfiesEquation_iff_of_toStructure_eq hstr _ _).mp hA.2⟩

private lemma nontrivial_variety_subsingleton_isFinitelyBased
    {X : Set (Bundled.{0} addIdempSemiring.Structure)} (hX : IsEquationalVariety X)
    (htriv : ∀ A ∈ X, ∀ x y : A, x = y) : IsFinitelyBasedClass X := by
  let trivEq : addIdempSemiring.FinEquation := ⟨2, .var 0, .var 1⟩
  refine ⟨{trivEq}, Set.finite_singleton trivEq, ?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [mem_modelsFinEquations_iff]
    intro eq0 heq
    rw [Set.mem_singleton_iff.mp heq]
    exact fun v ↦ htriv A hA (v 0) (v 1)
  · rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hX]
    intro A hA
    rw [mem_modelsFinEquations_iff]
    intro eq0 _
    have htrA : ∀ x y : A, x = y := fun x y ↦ by
      have := mem_modelsFinEquations_iff.mp hA trivEq (Set.mem_singleton trivEq) ![x, y]
      simpa [trivEq] using this
    exact fun v ↦ htrA _ _

/-- A finite sum of equal elements equals that common value. -/
theorem finsetSum_const_val {S ι : Type*} [AddIdempSemiring S] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → S} {c : S} (hfc : ∀ x ∈ s, f x = c) :
    finsetSum s hs f = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs f).mpr fun x hx ↦ hfc x hx ▸ natLE_refl c)
    (let ⟨x, hx⟩ := hs; hfc x hx ▸ natLE_finsetSum hs f hx)

/-- Decompose a word of length `1` into `FreeSemigroup.of w.head`. -/
theorem word_length_one_eq {α : Type*} (w : FreeSemigroup α) (hw : w.length = 1) :
    w = FreeSemigroup.of w.head := by
  have hlen : w.tail.length = 0 := by
    have : (w.head :: w.tail).length = 1 := by
      rw [← FreeSemigroup.toList_def, FreeSemigroup.length_toList]; exact hw
    simpa using this
  exact FreeSemigroup.ext rfl (List.length_eq_zero_iff.mp hlen)

/-- Decompose a word of length `2` into a product of two letters. -/
theorem word_length_two_cases {α : Type*} (w : FreeSemigroup α) (hw : w.length = 2) :
    ∃ a b : α, w = FreeSemigroup.of a * FreeSemigroup.of b := by
  have hlen : w.tail.length = 1 := by
    have : (w.head :: w.tail).length = 2 := by
      rw [← FreeSemigroup.toList_def, FreeSemigroup.length_toList]; exact hw
    simpa using this
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨w.head, b, FreeSemigroup.toList_injective (by
    rw [FreeSemigroup.toList_def, hb, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, FreeSemigroup.toList_of, List.singleton_append])⟩

private lemma realize_not_isProper_finsetSum {S α : Type*} [AddIdempSemiring S]
    [DecidableEq α] {t : addIdempSemiring.Term α} (ht : ¬ t.IsProper) (v : α → S) :
    t.realize v = finsetSum t.varFinset (varFinset_nonempty t) v := by
  induction t using term_ind with
  | var _ => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm,
      ih₁ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))),
      ih₂ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))), ← finsetSum_union]
    exact finsetSum_congr _ _ (varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
  | mul t₁ t₂ _ _ => exact (ht ((Term.isProper_mulTerm t₁ t₂).mpr trivial)).elim

end BundledBridge

/-! ### Branch 1: `W_1[λ] = V(E_nil)` and Hereditary Finite Basability -/

section LambdaSlice

private lemma lambda_algebra {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hlam : SatisfiesEquation T lambdaEq.2.1 lambdaEq.2.2) :
    (∀ x y : T, x * x = y * y) ∧ (∀ x y z w : T, x * y = z * w) ∧
    (∀ x y z : T, x + y * z = y * z) := by
  obtain ⟨hcomm, hcub, hsq, hmix, habs, _⟩ := w1_laws_of_sat hW1
  have hl : ∀ x y : T, x + x * y = x * y := fun x y ↦ by
    have := hlam ![x, y]; simpa [lambdaEq_def] using this
  have hsq_cube : ∀ x : T, x * x = x * x * x := fun x ↦ (hl x x).symm.trans (hsq x)
  have hsq_absorb : ∀ x y : T, x * x * y = x * x := fun x y ↦ by
    have h1 : x * x + x * x * y = x * x * y := by
      calc x * x + x * x * y = x * (x + x * y) := by rw [left_distrib, mul_assoc]
        _ = x * (x * y) := by rw [hl x y]
        _ = x * x * y := (mul_assoc _ _ _).symm
    have h2 : x * x + x * x * y = x * x := by
      calc x * x + x * x * y = x * x * x + x * (x * y) := by rw [← hsq_cube x, mul_assoc]
        _ = x * x * x := habs x (x * y)
        _ = x * x := (hsq_cube x).symm
    exact h1.symm.trans h2
  have hsw := w1_sq_swap hcomm hcub (w1_derived_power hsq)
  have hsq_eq : ∀ x y : T, x * x = y * y := fun x y ↦ by
    calc x * x = x * x * y := (hsq_absorb x y).symm
      _ = x * (y * y) := hsw x y
      _ = y * y * x := hcomm _ _
      _ = y * y := hsq_absorb y x
  have hmul_const : ∀ x y : T, x * y = x * x := fun x y ↦ by
    have hcube : x * x * x * y = x * x := by rw [← hsq_cube x]; exact hsq_absorb x y
    calc x * y = x + x * y := (hl x y).symm
      _ = x + x * y + x * x * x * y := hmix x y
      _ = x + x * y + x * x := by rw [hcube]
      _ = (x + x * x) + x * y := by rw [add_assoc, add_comm (x * y), ← add_assoc]
      _ = x * x * x + x * y := by rw [hsq x]
      _ = x * x * x := habs x y
      _ = x * x := (hsq_cube x).symm
  have hconst4 : ∀ x y z w : T, x * y = z * w := fun x y z w ↦
    (hmul_const x y).trans ((hsq_eq x z).trans (hmul_const z w).symm)
  have htop : ∀ x y z : T, x + y * z = y * z := fun x y z ↦ by
    rw [hconst4 y z x x, hsq_cube x, ← hsq x, ← add_assoc, add_self]
  exact ⟨hsq_eq, hconst4, htop⟩

private lemma realize_isProper_of_lambda {T α : Type*} [AddIdempSemiring T]
    (hconst : ∀ x y z w : T, x * y = z * w) (htop : ∀ x y z : T, x + y * z = y * z)
    {t : addIdempSemiring.Term α} (ht : t.IsProper) (v : α → T) (z : T) :
    t.realize v = z * z := by
  induction t using term_ind with
  | var i => exact ((Term.isProper_var i).mp ht).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm]
    rcases (Term.isProper_addTerm t₁ t₂).mp ht with h1 | h2
    · rw [ih₁ h1, add_comm, htop]
    · rw [ih₂ h2, htop]
  | mul _ _ _ _ => rw [realize_mulTerm]; exact hconst _ _ z z

/-- `W_1[λ] = V(E_nil)`. -/
theorem varietyW1_lambda_eq_variety_ENil :
    varietyW1With lambdaEq = AddIdempSemiring.variety ENil := by
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [AddIdempSemiring.mem_variety_iff]
    intro eq0 heq
    rw [ENil.equivT2.satisfiesEquation_iff, satisfiesEquation_T2_iff] at heq
    obtain ⟨inst, hstr, hw1, hlam⟩ := bundled_varietyW1With_laws A hA
    rw [satisfiesEquation_iff_of_toStructure_eq hstr]
    let _ : AddIdempSemiring A := inst
    obtain ⟨_, hconst, htop⟩ := lambda_algebra hw1 hlam
    rcases heq with ⟨hp1, hp2⟩ | ⟨hnp1, hnp2, hvars⟩
    · intro v
      rcases varFinset_nonempty eq0.2.1 with ⟨i, _⟩
      exact (realize_isProper_of_lambda hconst htop hp1 v (v i)).trans
        (realize_isProper_of_lambda hconst htop hp2 v (v i)).symm
    · intro v
      rw [realize_not_isProper_finsetSum hnp1, realize_not_isProper_finsetSum hnp2]
      exact finsetSum_congr _ _ hvars fun _ _ ↦ rfl
  · have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW1With lambdaEq)
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff, varietyW1With_def, mem_modelsFinEquations_iff]
    rintro eq0 (heq | heq)
    · exact ENil.satisfies_w1Basis_and_lambda.1 eq0 heq
    · rw [Set.mem_singleton_iff.mp heq]
      exact ENil.satisfies_w1Basis_and_lambda.2

private lemma lambda_hmix_no {T : Type*} [AddIdempSemiring T]
    (hconst : ∀ x y z w : T, x * y = z * w) (htop : ∀ x y z : T, x + y * z = y * z)
    {p q : T} (hpq : p ≠ q) {n : ℕ} {u v : addIdempSemiring.Term (Fin n)}
    (hu : u.IsProper) (hv : ¬ v.IsProper) (huv : SatisfiesEquation T u v) : False := by
  have h1 := huv (fun _ ↦ p)
  have h2 := huv (fun _ ↦ q)
  rw [realize_isProper_of_lambda hconst htop hu _ p,
    realize_not_isProper_finsetSum hv,
    finsetSum_const_val (varFinset_nonempty v) (fun _ _ ↦ rfl)] at h1
  rw [realize_isProper_of_lambda hconst htop hu _ p,
    realize_not_isProper_finsetSum hv,
    finsetSum_const_val (varFinset_nonempty v) (fun _ _ ↦ rfl)] at h2
  exact hpq (h1.symm.trans h2)

private lemma lambda_hvar_sub {T : Type*} [AddIdempSemiring T]
    {n : ℕ} {u v : addIdempSemiring.Term (Fin n)}
    (hu : ¬ u.IsProper) (hv : ¬ v.IsProper) (huv : SatisfiesEquation T u v)
    {x y : T} (hnxy : ¬ natLE x y) : u.varFinset ⊆ v.varFinset := by
  intro i hi
  by_contra hni
  have hv1 := huv (fun j ↦ if j ∈ v.varFinset then y else x)
  rw [realize_not_isProper_finsetSum hu, realize_not_isProper_finsetSum hv] at hv1
  have hr : finsetSum v.varFinset (varFinset_nonempty v)
      (fun j ↦ if j ∈ v.varFinset then y else x) = y :=
    finsetSum_const_val (varFinset_nonempty v) fun j hj ↦ by simp [hj]
  have hl : natLE x (finsetSum u.varFinset (varFinset_nonempty u)
      (fun j ↦ if j ∈ v.varFinset then y else x)) := by
    simpa [hni] using natLE_finsetSum (varFinset_nonempty u)
      (fun j ↦ if j ∈ v.varFinset then y else x) hi
  rw [hv1, hr] at hl
  exact hnxy hl

/-- Every subvariety of `W_1[λ] = V(E_nil)` is finitely based. -/
theorem isHereditarilyFinitelyBased_varietyW1_lambda :
    IsHereditarilyFinitelyBasedClass (varietyW1With lambdaEq) := by
  rw [isHereditarilyFinitelyBasedClass_iff]
  intro X hXvar hXW
  by_cases hsub : ∀ A ∈ X, ∀ x y : A, x = y
  · exact nontrivial_variety_subsingleton_isFinitelyBased hXvar hsub
  · push Not at hsub
    obtain ⟨A, hAX, p, q, hpq⟩ := hsub
    obtain ⟨inst, hstr, hw1, hlam⟩ := bundled_varietyW1With_laws A (hXW hAX)
    let _ : AddIdempSemiring A := inst
    obtain ⟨_, hconst, htop⟩ := lambda_algebra hw1 hlam
    have hnot : ¬ natLE p q ∨ ¬ natLE q p := by
      by_contra h; push Not at h; exact hpq (natLE_antisymm h.1 h.2)
    have hX_eq : X = varietyW1With lambdaEq := by
      refine Set.Subset.antisymm hXW ?_
      rw [varietyW1_lambda_eq_variety_ENil]
      have hcl := isEquationalVariety_iff_closed.mp hXvar
      rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
        Set.singleton_subset_iff,
        isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hXvar,
        mem_modelsFinEquations_iff]
      intro eq0 heq
      have hAeq : SatisfiesEquation A eq0.2.1 eq0.2.2 := heq A hAX
      rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq
      have hAeq_symm : @SatisfiesEquation _ A (@toStructure A inst) _ eq0.2.2 eq0.2.1 :=
        fun v ↦ (hAeq v).symm
      change SatisfiesEquation ENil eq0.2.1 eq0.2.2
      rw [ENil.equivT2.satisfiesEquation_iff, satisfiesEquation_T2_iff]
      by_cases hp1 : eq0.2.1.IsProper <;> by_cases hp2 : eq0.2.2.IsProper
      · exact Or.inl ⟨hp1, hp2⟩
      · exact (lambda_hmix_no hconst htop hpq hp1 hp2 hAeq).elim
      · exact (lambda_hmix_no hconst htop hpq hp2 hp1 hAeq_symm).elim
      · refine Or.inr ⟨hp1, hp2, Finset.Subset.antisymm ?_ ?_⟩
        · rcases hnot with hnpq | hnqp
          · exact lambda_hvar_sub hp1 hp2 hAeq hnpq
          · exact lambda_hvar_sub hp1 hp2 hAeq hnqp
        · rcases hnot with hnpq | hnqp
          · exact lambda_hvar_sub hp2 hp1 hAeq_symm hnpq
          · exact lambda_hvar_sub hp2 hp1 hAeq_symm hnqp
    rw [hX_eq, varietyW1With_def]
    exact isFinitelyBasedClass_modelsFinEquations_of_finite
      (finite_w1Basis.union (Set.finite_singleton lambdaEq))

end LambdaSlice

end Papers.arxiv_2610_23478
