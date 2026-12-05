module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import PaperLib.Geometry.ScatteringDiagram.BakerCampbellHausdorff
public import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Lie.Free.Grading

import TauCeti.Algebra.Lie.Rat
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra

/-!
# All-Order Universal Dynkin BCHD Theorem

Right-nested Dynkin operator, PBW/free-monoid algebra realization on two generators, and the
all-order Baker-Campbell-Hausdorff-Dynkin theorem in `TruncatedEnveloping R L (M + 1)`
(`\eqref{Dynkin}`, `\eqref{eXY}`, `\eqref{Fk}`) for `arXiv:2603.20935v3`.

## Main declarations

* `bchDynkinHomog_freeTwo_mem_homog`: homogeneity of `bchDynkinHomog d` on two free generators.
* `truncatedEnvelopingLieHom_bchDynkinTrunc`: `bchDynkinTrunc M x y` maps to
  `log (exp x̄ * exp ȳ)`.
* `truncatedEnvelopingLieHom_bchMultiStepLie`: `bchMultiStepLie M fs` maps to `log (∏ exp z̄)`.
* `bchDynkinTrunc_eq_bchMul`, `bchDynkinHomog_smul`: nilpotent agreement and scaling homogeneity.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2603_20935

universe u v

/-! ### 1. Right-Nested Dynkin Operator on Hopf Algebras -/

section RightDynkin

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def rightDynkinOperator {R A : Type*} [CommRing R] [Ring A]
    [_root_.HopfAlgebra R A] (Y : TauCeti.derivationLieAlgebra R A) : A →ₗ[R] A :=
  (toConv (Y : Module.End R A) * toConv (_root_.HopfAlgebraStruct.antipode R (A := A))).ofConv

private lemma rightDynkinOperator_apply {R A : Type*} [CommRing R] [Ring A]
    [_root_.HopfAlgebra R A] (Y : TauCeti.derivationLieAlgebra R A) (a : A) :
    rightDynkinOperator Y a = LinearMap.mul' R A (TensorProduct.map (Y : Module.End R A)
      (_root_.HopfAlgebraStruct.antipode R) (Coalgebra.comul a)) :=
  LinearMap.convMul_apply _ _ a

private lemma rightDynkinOperator_of_isPrimitiveElem {R A : Type*} [CommRing R] [Ring A]
    [_root_.HopfAlgebra R A] (Y : TauCeti.derivationLieAlgebra R A) {p : A}
    (hp : Bialgebra.IsPrimitiveElem R p) :
    rightDynkinOperator Y p = (Y : Module.End R A) p := by
  rw [rightDynkinOperator_apply, hp.comul_eq_tmul_add_tmul]
  simp [TauCeti.derivationLieAlgebra.apply_one_eq_zero]

private lemma tensor_dynkin_left_primitive {R A : Type*} [CommRing R] [Ring A]
    [_root_.HopfAlgebra R A] (Y : TauCeti.derivationLieAlgebra R A) {x : A}
    (hx : Bialgebra.IsPrimitiveElem R x) (t : A ⊗[R] A) :
    LinearMap.mul' R A (TensorProduct.map (Y : Module.End R A)
      (_root_.HopfAlgebraStruct.antipode R) ((1 ⊗ₜ[R] x + x ⊗ₜ[R] 1) * t)) =
      (Y : Module.End R A) x * LinearMap.mul' R A (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
        (_root_.HopfAlgebraStruct.antipode R) t) +
        x * LinearMap.mul' R A (TensorProduct.map (Y : Module.End R A)
          (_root_.HopfAlgebraStruct.antipode R) t) -
        LinearMap.mul' R A (TensorProduct.map (Y : Module.End R A)
          (_root_.HopfAlgebraStruct.antipode R) t) * x := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply, _root_.HopfAlgebra.antipode_mul_antidistrib,
      hx.antipode_eq_neg, TauCeti.derivationLieAlgebra.leibniz, LinearMap.id_apply]
    noncomm_ring
  | add t u ht hu => simp only [mul_add, map_add, ht, hu]; noncomm_ring

private lemma rightDynkinOperator_primitive_mul {R A : Type*} [CommRing R] [Ring A]
    [_root_.HopfAlgebra R A] (Y : TauCeti.derivationLieAlgebra R A) {x : A}
    (hx : Bialgebra.IsPrimitiveElem R x) (b : A) :
    rightDynkinOperator Y (x * b) = Coalgebra.counit (R := R) b • (Y : Module.End R A) x +
      ⁅x, rightDynkinOperator Y b⁆ := by
  rw [rightDynkinOperator_apply, Bialgebra.comul_mul, hx.comul_eq_tmul_add_tmul,
    tensor_dynkin_left_primitive Y hx, ← rightDynkinOperator_apply, ← LinearMap.lTensor_def,
    _root_.HopfAlgebra.mul_antipode_lTensor_comul_apply, ← Algebra.commutes, ← Algebra.smul_def,
    LieRing.of_associative_ring_bracket, add_sub_assoc]

private lemma rightDynkinOperator_prod {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (D : LieDerivation R L L) : ∀ (xs : List L), (∀ x ∈ xs, D x = x) →
      rightDynkinOperator (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D)
        ((xs.map (UniversalEnvelopingAlgebra.ι R)).prod) =
        UniversalEnvelopingAlgebra.ι R (iteratedLieBracketRight xs)
  | [], _ => by
    rw [List.map_nil, List.prod_nil, iteratedLieBracketRight_nil, map_zero,
      rightDynkinOperator_apply]
    simp [Algebra.TensorProduct.one_def, TauCeti.derivationLieAlgebra.apply_one_eq_zero]
  | [x], hxs => by
    have hp : Bialgebra.IsPrimitiveElem R (UniversalEnvelopingAlgebra.ι R x) :=
      ⟨TauCeti.UniversalEnvelopingAlgebra.counit_ι R L x,
        by rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι]; exact add_comm _ _⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      iteratedLieBracketRight_singleton]
    rw [rightDynkinOperator_of_isPrimitiveElem _ hp,
      TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι, hxs x List.mem_cons_self]
  | x :: y :: rest, hxs => by
    have hp : Bialgebra.IsPrimitiveElem R (UniversalEnvelopingAlgebra.ι R x) :=
      ⟨TauCeti.UniversalEnvelopingAlgebra.counit_ι R L x,
        by rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι]; exact add_comm _ _⟩
    have hc : Coalgebra.counit (R := R)
        (((y :: rest).map (UniversalEnvelopingAlgebra.ι R)).prod) = 0 := by
      simp [List.map_cons, List.prod_cons, Bialgebra.counit_mul]
    have ih := rightDynkinOperator_prod D (y :: rest)
      fun z hz ↦ hxs z (List.mem_cons_of_mem x hz)
    rw [List.map_cons, List.prod_cons, rightDynkinOperator_primitive_mul _ hp, hc, zero_smul,
      zero_add, ih, iteratedLieBracketRight_cons_cons, LieHom.map_lie,
      LieRing.of_associative_ring_bracket]

end RightDynkin

/-! ### 2. Free Two-Generator Realization and All-Order Dynkin Theorem -/

section UniversalDynkin

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev FreeTwo := FreeLieAlgebra ℚ Bool
private noncomputable abbrev FreeTwoHomog : ℕ → Submodule ℚ FreeTwo :=
  TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool
private abbrev EnvelFreeTwo := UniversalEnvelopingAlgebra ℚ FreeTwo

/-- Canonical isomorphism from `UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool)` to the
free monoid algebra `MonoidAlgebra ℚ (FreeMonoid Bool)`. -/
noncomputable def freeTwoToMonoidAlg :
    UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) ≃ₐ[ℚ]
      MonoidAlgebra ℚ (FreeMonoid Bool) :=
  (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℚ Bool).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid

/-- Definitional expansion of `freeTwoToMonoidAlg`. -/
theorem freeTwoToMonoidAlg_def :
    freeTwoToMonoidAlg =
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra ℚ Bool).trans
        FreeAlgebra.equivMonoidAlgebraFreeMonoid := by
  rfl

/-- Ordered word product of Bool generators in `UniversalEnvelopingAlgebra ℚ FreeTwo`. -/
noncomputable def freeTwoWordProd (bs : List Bool) :
    UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) :=
  (bs.map fun b ↦ UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b)).prod

/-- Definitional expansion of `freeTwoWordProd`. -/
theorem freeTwoWordProd_def (bs : List Bool) :
    freeTwoWordProd bs =
      (bs.map fun b ↦ UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b)).prod := by
  rfl

/-- MonoidAlgebra coefficient of a finite sum equals the sum of coefficients. -/
theorem coeff_sum_apply {ι R M : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (w : M) : (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- Image of a generator `ι (of b)` under `freeTwoToMonoidAlg`. -/
theorem freeTwoToMonoidAlg_ι_of (b : Bool) :
    freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b)) =
      MonoidAlgebra.single (FreeMonoid.of b) 1 := by
  simp [freeTwoToMonoidAlg_def, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Image of a word product `freeTwoWordProd bs` under `freeTwoToMonoidAlg`. -/
theorem freeTwoToMonoidAlg_wordProd (bs : List Bool) :
    freeTwoToMonoidAlg (freeTwoWordProd bs) = MonoidAlgebra.single (FreeMonoid.ofList bs) 1 := by
  induction bs with
  | nil => simp [freeTwoWordProd_def, MonoidAlgebra.one_def]
  | cons b bs ih =>
    rw [show freeTwoWordProd (b :: bs) = UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b) *
      freeTwoWordProd bs from rfl, map_mul, freeTwoToMonoidAlg_ι_of, ih,
      MonoidAlgebra.single_mul_single, one_mul, FreeMonoid.ofList_cons]

private lemma eq_sum_coeff_wordProd (u : EnvelFreeTwo) :
    u = ∑ w ∈ (freeTwoToMonoidAlg u).coeff.support,
      (freeTwoToMonoidAlg u).coeff w • freeTwoWordProd w.toList := by
  classical
  apply freeTwoToMonoidAlg.injective; apply MonoidAlgebra.coeff_inj.mp; ext w
  rw [map_sum, coeff_sum_apply]
  simp only [map_smul, freeTwoToMonoidAlg_wordProd, FreeMonoid.ofList_toList,
    MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  by_cases hw : w ∈ (freeTwoToMonoidAlg u).coeff.support
  · simp [hw]
  · simp [hw, Finsupp.notMem_support_iff.mp hw]

private noncomputable def freeTwoEulerDerivation : LieDerivation ℚ FreeTwo FreeTwo where
  toLinearMap :=
    (DirectSum.toModule ℚ ℕ FreeTwo fun n : ℕ ↦ (n : ℚ) • (FreeTwoHomog n).subtype).comp
      (DirectSum.decomposeLinearEquiv FreeTwoHomog).toLinearMap
  leibniz' x y := by
    have hm : ∀ {n : ℕ} {z : FreeTwo}, z ∈ FreeTwoHomog n →
        ((DirectSum.toModule ℚ ℕ FreeTwo fun n : ℕ ↦ (n : ℚ) • (FreeTwoHomog n).subtype).comp
          (DirectSum.decomposeLinearEquiv FreeTwoHomog).toLinearMap) z = (n : ℚ) • z := fun hz ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem FreeTwoHomog hz,
        ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]; rfl
    induction x using DirectSum.Decomposition.inductionOn FreeTwoHomog with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [add_lie, lie_add, map_add, h₁, h₂]; abel
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn FreeTwoHomog with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [lie_add, add_lie, map_add, h₁, h₂]; abel
      | @homogeneous j y =>
        have hxy := SetLike.GradedBracket.bracket_mem x.2 y.2
        simp only [vadd_eq_add] at hxy
        rw [hm x.2, hm y.2, hm hxy, Nat.cast_add, add_smul, lie_smul, lie_smul,
          ← lie_skew y.1 x.1, smul_neg, sub_neg_eq_add, add_comm]

private lemma freeTwoEulerDerivation_of (b : Bool) :
    freeTwoEulerDerivation (FreeLieAlgebra.of ℚ b) = FreeLieAlgebra.of ℚ b := by
  have hb : FreeLieAlgebra.of ℚ b ∈ FreeTwoHomog 1 := by
    change FreeLieAlgebra.of ℚ b ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨b, rfl⟩
  change ((DirectSum.toModule ℚ ℕ FreeTwo fun n : ℕ ↦ (n : ℚ) • (FreeTwoHomog n).subtype)
    (DirectSum.decomposeLinearEquiv FreeTwoHomog (FreeLieAlgebra.of ℚ b))) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem FreeTwoHomog hb,
    ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]; simp

private lemma envelopingEuler_wordProd (bs : List Bool) :
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation ℚ FreeTwo freeTwoEulerDerivation :
      Module.End ℚ EnvelFreeTwo) (freeTwoWordProd bs) = (bs.length : ℚ) • freeTwoWordProd bs := by
  induction bs with
  | nil => simp [freeTwoWordProd_def, TauCeti.derivationLieAlgebra.apply_one_eq_zero]
  | cons b bs ih =>
    rw [show freeTwoWordProd (b :: bs) = UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b) *
      freeTwoWordProd bs from rfl, TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul,
      TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι, freeTwoEulerDerivation_of, ih,
      mul_smul_comm, List.length_cons, Nat.cast_add, add_smul, Nat.cast_one, one_smul, add_comm]

private lemma coeff_mul_eq_zero_of_homog {k₁ k₂ : ℕ}
    {f₁ f₂ : MonoidAlgebra ℚ (FreeMonoid Bool)}
    (hf₁ : ∀ w : FreeMonoid Bool, f₁.coeff w ≠ 0 → w.toList.length = k₁)
    (hf₂ : ∀ w : FreeMonoid Bool, f₂.coeff w ≠ 0 → w.toList.length = k₂)
    {w : FreeMonoid Bool} (hw : w.toList.length ≠ k₁ + k₂) : (f₁ * f₂).coeff w = 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
  dsimp only; split_ifs with heq
  · have := hf₁ m₁ (Finsupp.mem_support_iff.mp hm₁)
    have := hf₂ m₂ (Finsupp.mem_support_iff.mp hm₂)
    have hlen : w.toList.length = m₁.toList.length + m₂.toList.length := by
      rw [← heq, FreeMonoid.toList_mul, List.length_append]
    omega
  · rfl

/-- Any homogeneous element `z` of degree `k` in `FreeLieAlgebra ℚ Bool` expands exclusively over
words of length `k` under `freeTwoToMonoidAlg ∘ ι`. -/
theorem coeff_freeTwoToMonoidAlg_ι_homog {k : ℕ} {z : FreeLieAlgebra ℚ Bool}
    (hz : z ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool k) :
    ∀ w : FreeMonoid Bool,
      (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ z)).coeff w ≠ 0 →
      w.toList.length = k := by
  classical
  change z ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool k at hz
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hz
  have hword : ∀ u : FreeMagma Bool, ∀ w : FreeMonoid Bool,
      (freeTwoToMonoidAlg (UniversalEnvelopingAlgebra.ι ℚ
        (TauCeti.FreeLieAlgebra.word ℚ u))).coeff w ≠ 0 → w.toList.length = u.length := by
    intro u; induction u with
    | ih1 b =>
      intro w hw
      rw [TauCeti.FreeLieAlgebra.word_of, freeTwoToMonoidAlg_ι_of, MonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hw
      split_ifs at hw with h
      · rw [← h]; simp
      · exact absurd rfl hw
    | ih2 u₁ u₂ ih₁ ih₂ =>
      intro w hw
      rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
        MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hw
      by_contra hne
      rw [coeff_mul_eq_zero_of_homog ih₁ ih₂ (by simpa [FreeMagma.length] using hne),
        coeff_mul_eq_zero_of_homog ih₂ ih₁ (by simpa [FreeMagma.length, Nat.add_comm] using hne),
        sub_self] at hw
      exact hw rfl
  refine Submodule.span_induction (by rintro _ ⟨u, hu, rfl⟩ w hw; exact (hword u w hw).trans hu)
    (by simp) (fun a b _ _ ha hb w hw ↦ by
      rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw; by_contra hne
      rw [not_not.mp fun hc ↦ hne (ha w hc), not_not.mp fun hc ↦ hne (hb w hc), add_zero] at hw
      exact hw rfl)
    (fun q a _ ha w hw ↦ by
      rw [map_smul, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
      exact ha w (right_ne_zero_of_mul hw)) hz

private lemma counit_eq_coeff_one (u : EnvelFreeTwo) :
    Coalgebra.counit (R := ℚ) u = (freeTwoToMonoidAlg u).coeff 1 := by
  classical
  conv_lhs => rw [eq_sum_coeff_wordProd u]
  rw [map_sum, Finset.sum_eq_single 1]
  · simp [freeTwoWordProd_def]
  · intro w _ hw
    obtain ⟨b, bs, h⟩ := List.exists_cons_of_ne_nil fun h0 ↦ hw (FreeMonoid.ext h0)
    simp [freeTwoWordProd_def, h, Bialgebra.counit_mul]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma mem_envelopingAugIdeal_pow_iff {N : ℕ} {u : EnvelFreeTwo} :
    u ∈ (TauCeti.envelopingAugIdeal ℚ FreeTwo) ^ N ↔
      ∀ w : FreeMonoid Bool, w.toList.length < N → (freeTwoToMonoidAlg u).coeff w = 0 := by
  constructor
  · intro hu
    have h1 : ∀ a ∈ TauCeti.envelopingAugIdeal ℚ FreeTwo, (freeTwoToMonoidAlg a).coeff 1 = 0 :=
      fun a ha ↦ counit_eq_coeff_one a ▸ (TauCeti.mem_envelopingAugIdeal_iff ℚ FreeTwo).mp ha
    have hmul : ∀ {i j : ℕ} {a b : EnvelFreeTwo},
        (∀ w : FreeMonoid Bool, w.toList.length < i → (freeTwoToMonoidAlg a).coeff w = 0) →
        (∀ w : FreeMonoid Bool, w.toList.length < j → (freeTwoToMonoidAlg b).coeff w = 0) →
        ∀ w : FreeMonoid Bool, w.toList.length < j + i →
          (freeTwoToMonoidAlg (a * b)).coeff w = 0 := by
      classical
      intro i j a b ha hb w hw; rw [map_mul, MonoidAlgebra.coeff_mul]
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      dsimp only; split_ifs with heq
      · have hl : w.toList.length = m₁.toList.length + m₂.toList.length := by
          rw [← heq, FreeMonoid.toList_mul, List.length_append]
        by_cases hm : m₁.toList.length < i
        · rw [ha m₁ hm, zero_mul]
        · rw [hb m₂ (by omega), mul_zero]
      · rfl
    induction N generalizing u with
    | zero => intro _ hw; omega
    | succ N ih =>
      rw [Ideal.IsTwoSided.pow_succ] at hu
      refine Submodule.mul_induction_on hu (fun a ha b hb ↦ hmul (i := 1) (j := N) (fun w hw ↦
        (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)) : w = 1) ▸ h1 a ha) (ih hb))
        fun _ _ h₁ h₂ w hw ↦ by
          rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁ w hw, h₂ w hw, add_zero]
  · intro h; rw [eq_sum_coeff_wordProd u]
    refine sum_mem fun w hw ↦ ?_
    rw [Algebra.smul_def]; refine Ideal.mul_mem_left _ _ ?_
    have hlen : N ≤ w.toList.length := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hw (h w hlt)
    have hpow : freeTwoWordProd w.toList ∈
        (TauCeti.envelopingAugIdeal ℚ FreeTwo) ^ w.toList.length := by
      clear hw hlen h; induction w.toList with
      | nil => rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | cons b bs ih =>
        rw [List.length_cons, Ideal.IsTwoSided.pow_succ]
        exact Submodule.mul_mem_mul (TauCeti.ι_mem_envelopingAugIdeal ℚ FreeTwo _) ih
    exact Ideal.pow_le_pow_right hlen hpow

/-- Projection onto the degree-`d` homogeneous word component in `EnvelFreeTwo`. -/
noncomputable def envelWordProj (d : ℕ) :
    UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) →ₗ[ℚ]
      UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) where
  toFun u := freeTwoToMonoidAlg.symm (MonoidAlgebra.ofCoeff
    ((freeTwoToMonoidAlg u).coeff.filter fun w ↦ w.toList.length = d))
  map_add' x y := by apply freeTwoToMonoidAlg.injective; ext w; simp [Finsupp.filter_add]
  map_smul' q x := by apply freeTwoToMonoidAlg.injective; ext w; simp [Finsupp.filter_smul]

/-- Definitional expansion of `envelWordProj`. -/
theorem envelWordProj_def (d : ℕ) (u : UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool)) :
    envelWordProj d u = freeTwoToMonoidAlg.symm (MonoidAlgebra.ofCoeff
      ((freeTwoToMonoidAlg u).coeff.filter fun w ↦ w.toList.length = d)) := by
  rfl

/-- Coefficient evaluation of `envelWordProj d u` at word `w`. -/
theorem coeff_envelWordProj (d : ℕ)
    (u : UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool)) (w : FreeMonoid Bool) :
    (freeTwoToMonoidAlg (envelWordProj d u)).coeff w =
      if w.toList.length = d then (freeTwoToMonoidAlg u).coeff w else 0 := by
  rw [envelWordProj_def, freeTwoToMonoidAlg.apply_symm_apply, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.filter_apply]

private lemma envelWordProj_wordProd (d : ℕ) (bs : List Bool) :
    envelWordProj d (freeTwoWordProd bs) = if bs.length = d then freeTwoWordProd bs else 0 := by
  classical
  apply freeTwoToMonoidAlg.injective; apply MonoidAlgebra.coeff_inj.mp; ext w
  rw [coeff_envelWordProj]; split_ifs with hwd hbd hbd
  · rfl
  · rw [freeTwoToMonoidAlg_wordProd, MonoidAlgebra.coeff_single, Finsupp.single_apply, map_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ite_eq_right_iff]
    intro heq; exact absurd (by rw [← heq] at hwd; simpa using hwd) hbd
  · rw [freeTwoToMonoidAlg_wordProd, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      eq_comm, ite_eq_right_iff]
    intro heq; exact absurd (by rw [← heq]; simpa using hbd) hwd
  · simp

private lemma envelWordProj_ι_decompose (d : ℕ) (z : FreeTwo) :
    envelWordProj d (UniversalEnvelopingAlgebra.ι ℚ z) =
      UniversalEnvelopingAlgebra.ι ℚ (DirectSum.decompose FreeTwoHomog z d : FreeTwo) := by
  have him : ∀ {k : ℕ} {v : FreeTwo}, v ∈ FreeTwoHomog k →
      envelWordProj d (UniversalEnvelopingAlgebra.ι ℚ v) =
        if k = d then UniversalEnvelopingAlgebra.ι ℚ v else 0 := fun {k} {v} hv ↦ by
    apply freeTwoToMonoidAlg.injective; apply MonoidAlgebra.coeff_inj.mp; ext w
    rw [coeff_envelWordProj]; split_ifs with hwd hkd hkd
    · rfl
    · simp only [map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne; exact hkd (coeff_freeTwoToMonoidAlg_ι_homog hv w hne ▸ hwd)
    · rw [← hkd] at hwd; by_contra hne
      exact hwd (coeff_freeTwoToMonoidAlg_ι_homog hv w (Ne.symm hne))
    · simp
  induction z using DirectSum.Decomposition.inductionOn FreeTwoHomog with
  | zero => simp
  | add a b ha hb => simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ha, hb]
  | @homogeneous k z =>
    rw [him z.2]; split_ifs with hkd
    · subst hkd; rw [DirectSum.decompose_of_mem_same FreeTwoHomog z.2]
    · rw [DirectSum.decompose_of_mem_ne FreeTwoHomog z.2 hkd]; simp

/-- Order-`< N` truncated exponential `∑ r < N, ι(x)^r / r!` in `EnvelFreeTwo`. -/
noncomputable def freeTruncExp (N : ℕ) (x : FreeLieAlgebra ℚ Bool) :
    UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) :=
  ∑ r ∈ Finset.range N, TauCeti.Associative.dividedPower r (UniversalEnvelopingAlgebra.ι ℚ x)

/-- Definitional expansion of `freeTruncExp`. -/
theorem freeTruncExp_def (N : ℕ) (x : FreeLieAlgebra ℚ Bool) :
    freeTruncExp N x = ∑ r ∈ Finset.range N,
      TauCeti.Associative.dividedPower r (UniversalEnvelopingAlgebra.ι ℚ x) := by
  rfl

/-- Order-`< N` truncated BCH logarithm series `log (freeTruncExp N X * freeTruncExp N Y)` in
`EnvelFreeTwo`. -/
noncomputable def freeBCHSeries (N : ℕ) :
    UniversalEnvelopingAlgebra ℚ (FreeLieAlgebra ℚ Bool) :=
  let u := freeTruncExp N (FreeLieAlgebra.of ℚ false) *
      freeTruncExp N (FreeLieAlgebra.of ℚ true) - 1
  ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ (j + 1) / j) • u ^ j

/-- Definitional expansion of `freeBCHSeries`. -/
theorem freeBCHSeries_def (N : ℕ) :
    freeBCHSeries N =
      let u := freeTruncExp N (FreeLieAlgebra.of ℚ false) *
        freeTruncExp N (FreeLieAlgebra.of ℚ true) - 1
      ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ (j + 1) / j) • u ^ j := by
  rfl

private lemma freeTruncExp_eq_trunc (N : ℕ) (x : FreeTwo) :
    TauCeti.truncatedEnvelopingMk ℚ FreeTwo N (freeTruncExp N x) =
      IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℚ FreeTwo N x) := by
  rw [IsNilpotent.exp_eq_sum (TauCeti.pow_truncatedEnvelopingLieHom_eq_zero ℚ FreeTwo N x),
    freeTruncExp_def, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [TauCeti.Associative.dividedPower_def, map_smul, map_pow,
      TauCeti.truncatedEnvelopingLieHom_apply]

private lemma freeBCHSeries_sub_mem (N : ℕ) :
    ∃ Z : FreeTwo, freeBCHSeries N - UniversalEnvelopingAlgebra.ι ℚ Z ∈
      (TauCeti.envelopingAugIdeal ℚ FreeTwo) ^ N := by
  obtain ⟨Z, hZ⟩ := TauCeti.log_exp_mul_exp_mem_range_truncatedEnvelopingLieHom ℚ FreeTwo N
    (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)
  refine ⟨Z, ?_⟩
  rw [← TauCeti.truncatedEnvelopingMk_eq_zero_iff, map_sub,
    ← TauCeti.truncatedEnvelopingLieHom_apply, hZ, IsNilpotent.log_eq_sum
      (TauCeti.pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ FreeTwo N _ _),
    freeBCHSeries_def, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_pow, map_sub, map_mul, map_one, freeTruncExp_eq_trunc, freeTruncExp_eq_trunc]

/-- Expansion of `freeTruncExp N X * freeTruncExp N Y - 1` into ordered `false^r ++ true^s`
monomials. -/
theorem freeBCHSeries_u_eq_sum {N : ℕ} (hN : 1 ≤ N) :
    freeTruncExp N (FreeLieAlgebra.of ℚ false) *
        freeTruncExp N (FreeLieAlgebra.of ℚ true) - 1 =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ 0 < p.1 + p.2),
        ((p.1.factorial * p.2.factorial : ℕ) : ℚ)⁻¹ •
          freeTwoWordProd (List.replicate p.1 false ++ List.replicate p.2 true) := by
  have hpow : ∀ (b : Bool) (n : ℕ), UniversalEnvelopingAlgebra.ι ℚ (FreeLieAlgebra.of ℚ b) ^ n =
      freeTwoWordProd (List.replicate n b) := fun b n ↦ by
    simp [freeTwoWordProd_def, List.map_replicate]
  have hprod : freeTruncExp N (FreeLieAlgebra.of ℚ false) *
      freeTruncExp N (FreeLieAlgebra.of ℚ true) = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      ((p.1.factorial * p.2.factorial : ℕ) : ℚ)⁻¹ •
        freeTwoWordProd (List.replicate p.1 false ++ List.replicate p.2 true) := by
    rw [freeTruncExp_def, freeTruncExp_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [TauCeti.Associative.dividedPower_def, smul_mul_smul_comm, ← mul_inv,
      ← Nat.cast_mul, hpow]
    congr 1; simp [freeTwoWordProd_def, List.map_append, List.prod_append]
  have hfilt : Finset.range N ×ˢ Finset.range N = insert (0, 0)
      ((Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ 0 < p.1 + p.2)) := by
    ext p; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Prod.ext_iff]; omega
  conv_lhs => rw [hprod, hfilt, Finset.sum_insert (by simp)]
  simp [freeTwoWordProd_def]

private lemma wordProd_dynkinWordList_eq_prod_replicate (rs : List (ℕ × ℕ)) :
    freeTwoWordProd (dynkinWordList false true rs) =
      (rs.map fun p ↦
        freeTwoWordProd (List.replicate p.1 false ++ List.replicate p.2 true)).prod := by
  induction rs with
  | nil => simp [freeTwoWordProd_def]
  | cons p rs ih =>
    rw [dynkinWordList_cons, List.map_cons, List.prod_cons, ← ih]
    simp [freeTwoWordProd_def, List.map_append, List.prod_append, mul_assoc]

private noncomputable def finsetWords {κ : Type*} [DecidableEq κ] (s : Finset κ) :
    ℕ → Finset (List κ)
  | 0 => {[]}
  | n + 1 => s.biUnion fun a ↦ (finsetWords s n).image (a :: ·)

private lemma mem_finsetWords {κ : Type*} [DecidableEq κ] {s : Finset κ} :
    ∀ {n : ℕ} {rs : List κ}, rs ∈ finsetWords s n ↔ rs.length = n ∧ ∀ a ∈ rs, a ∈ s
  | 0, [] => by simp [finsetWords]
  | 0, _ :: _ => by simp [finsetWords]
  | n + 1, [] => by simp [finsetWords]
  | n + 1, a :: rs => by
    simp only [finsetWords, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq,
      List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp,
      mem_finsetWords (n := n)]
    exact ⟨by rintro ⟨x, hx, t, ⟨ht1, ht2⟩, rfl, rfl⟩; exact ⟨ht1, hx, ht2⟩,
      by rintro ⟨h1, ha, h2⟩; exact ⟨a, ha, rs, ⟨h1, h2⟩, rfl, rfl⟩⟩

private lemma sum_pow_finsetWords {κ R : Type*} [DecidableEq κ] [Semiring R]
    (s : Finset κ) (f : κ → R) : ∀ n : ℕ,
    (∑ a ∈ s, f a) ^ n = ∑ rs ∈ finsetWords s n, (rs.map f).prod
  | 0 => by simp [finsetWords]
  | n + 1 => by
    rw [pow_succ', sum_pow_finsetWords s f n, Finset.sum_mul, finsetWords, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]; simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h₂
        exact hab (List.cons.inj (h1.trans h2.symm)).1

private lemma envelWordProj_freeBCHSeries_u_pow {d N n : ℕ} (hN : 1 ≤ N) (hdN : d < N)
    (_hn : 1 ≤ n) :
    envelWordProj d ((freeTruncExp N (FreeLieAlgebra.of ℚ false) *
        freeTruncExp N (FreeLieAlgebra.of ℚ true) - 1) ^ n) =
      ∑ rs ∈ (dynkinCompositions d).toFinset.filter (fun rs ↦ rs.length = n),
        ((rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod)⁻¹ •
          freeTwoWordProd (dynkinWordList false true rs) := by
  let S := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ 0 < p.1 + p.2)
  rw [freeBCHSeries_u_eq_sum hN, sum_pow_finsetWords, map_sum]
  have hprod : ∀ rs : List (ℕ × ℕ),
      (rs.map fun p ↦ ((p.1.factorial * p.2.factorial : ℕ) : ℚ)⁻¹ •
        freeTwoWordProd (List.replicate p.1 false ++ List.replicate p.2 true)).prod =
        ((rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod)⁻¹ •
          freeTwoWordProd (dynkinWordList false true rs) := fun rs ↦ by
    induction rs with
    | nil => simp [freeTwoWordProd_def]
    | cons p rs ih =>
      rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, ← mul_inv, Nat.cast_mul]
      congr 1
      rw [wordProd_dynkinWordList_eq_prod_replicate (p :: rs), List.map_cons, List.prod_cons,
        wordProd_dynkinWordList_eq_prod_replicate rs]
  simp_rw [hprod, map_smul, envelWordProj_wordProd]
  have hite : ∀ rs ∈ finsetWords S n,
      ((rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod)⁻¹ •
        (if (dynkinWordList false true rs).length = d then
          freeTwoWordProd (dynkinWordList false true rs) else 0) =
      if (dynkinWordList false true rs).length = d then
        ((rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod)⁻¹ •
          freeTwoWordProd (dynkinWordList false true rs) else 0 := fun _ _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]; congr 1; ext rs
  simp only [Finset.mem_filter, mem_finsetWords, List.mem_toFinset, mem_dynkinCompositions_iff,
    dynkinWordList_length, S, Finset.mem_product, Finset.mem_range]
  refine ⟨fun ⟨⟨hlen, hmem⟩, hsum⟩ ↦ ⟨⟨fun p hp ↦ (hmem p hp).2, hsum⟩, hlen⟩,
    fun ⟨⟨hpos, hsum⟩, hlen⟩ ↦ ⟨⟨hlen, fun p hp ↦ ?_⟩, hsum⟩⟩
  have hle : p.1 + p.2 ≤ d := hsum ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  exact ⟨⟨by omega, by omega⟩, hpos p hp⟩

/-- The homogeneous degree-`d` component of `freeBCHSeries N` (`1 ≤ d < N`) equals the
universal enveloping image of `bchDynkinHomog d (of false) (of true)`. -/
theorem envelWordProj_freeBCHSeries {d N : ℕ} (hd : 1 ≤ d) (hdN : d < N) :
    envelWordProj d (freeBCHSeries N) =
      UniversalEnvelopingAlgebra.ι ℚ
        (bchDynkinHomog d (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)) := by
  let X := FreeLieAlgebra.of ℚ false; let Y := FreeLieAlgebra.of ℚ true
  let D := TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation ℚ FreeTwo freeTwoEulerDerivation
  obtain ⟨Z, hZ⟩ := freeBCHSeries_sub_mem N
  have hdiff_zero : envelWordProj d (freeBCHSeries N - UniversalEnvelopingAlgebra.ι ℚ Z) = 0 := by
    apply freeTwoToMonoidAlg.injective; apply MonoidAlgebra.coeff_inj.mp; ext w
    rw [coeff_envelWordProj, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hwd
    · exact mem_envelopingAugIdeal_pow_iff.mp hZ w (hwd.symm ▸ hdN)
    · rfl
  have hprim : Bialgebra.IsPrimitiveElem ℚ (envelWordProj d (freeBCHSeries N)) := by
    have hEq : envelWordProj d (freeBCHSeries N) =
        UniversalEnvelopingAlgebra.ι ℚ (DirectSum.decompose FreeTwoHomog Z d : FreeTwo) := by
      rw [← envelWordProj_ι_decompose, ← sub_eq_zero, ← map_sub, hdiff_zero]
    rw [hEq]
    exact ⟨TauCeti.UniversalEnvelopingAlgebra.counit_ι ℚ FreeTwo _,
      by rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι]; exact add_comm _ _⟩
  have hlen_le : ∀ rs ∈ dynkinCompositions d, rs.length ≤ d := fun rs hrs ↦ by
    have hm := (mem_dynkinCompositions_iff d rs).mp hrs
    have hle : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 0 < p.1 + p.2) →
        l.length ≤ (l.map fun p ↦ p.1 + p.2).sum := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons p l ih =>
        have h1 := hl p List.mem_cons_self
        have h2 := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact hm.2 ▸ hle rs hm.1
  have hproj_sum : envelWordProj d (freeBCHSeries N) =
      ∑ rs ∈ (dynkinCompositions d).toFinset,
        ((d : ℚ) * dynkinTermCoeff rs) • freeTwoWordProd (dynkinWordList false true rs) := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [freeBCHSeries_def, map_sum, Finset.sum_range_succ', Nat.cast_zero, div_zero, zero_smul,
      map_zero, add_zero]
    have hsplit : Finset.range N' = Finset.range d ∪ Finset.Ico d N' := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
    have hvan : ∑ j ∈ Finset.Ico d N', envelWordProj d
        (((-1 : ℚ) ^ (j + 1 + 1) / ↑(j + 1)) •
          (freeTruncExp (N' + 1) X * freeTruncExp (N' + 1) Y - 1) ^ (j + 1)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        rw [map_smul, envelWordProj_freeBCHSeries_u_pow (by omega) hdN (Nat.succ_pos j),
          smul_eq_zero]
        right; refine Finset.sum_eq_zero fun rs hrs ↦ ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hrs; have := hlen_le rs hrs.1; omega
    rw [hvan, add_zero]
    have hterm : ∀ j ∈ Finset.range d, envelWordProj d
        (((-1 : ℚ) ^ (j + 1 + 1) / ↑(j + 1)) •
          (freeTruncExp (N' + 1) X * freeTruncExp (N' + 1) Y - 1) ^ (j + 1)) =
        ∑ rs ∈ (dynkinCompositions d).toFinset.filter (fun rs ↦ rs.length = j + 1),
          ((d : ℚ) * dynkinTermCoeff rs) • freeTwoWordProd (dynkinWordList false true rs) :=
        fun j _ ↦ by
      rw [map_smul, envelWordProj_freeBCHSeries_u_pow (by omega) hdN (Nat.succ_pos j),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun rs hrs ↦ ?_
      simp only [Finset.mem_filter, List.mem_toFinset, mem_dynkinCompositions_iff] at hrs
      rw [smul_smul]; congr 1
      have hne : rs ≠ [] := fun h ↦ by rw [h] at hrs; simp at hrs
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [dynkinTermCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hrs.1.2, hrs.2]
      simp only [Nat.add_sub_cancel, pow_add, pow_one, mul_neg, mul_one, neg_neg]
      field_simp [hd0]
    rw [Finset.sum_congr rfl hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (dynkinCompositions d).toFinset)
      (t := Finset.Icc 1 d) (g := List.length) (f := fun rs ↦
        ((d : ℚ) * dynkinTermCoeff rs) • freeTwoWordProd (dynkinWordList false true rs))
      (fun rs hrs ↦ by
        simp only [List.mem_toFinset] at hrs
        have hne : rs ≠ [] := fun h ↦ by
          have := (mem_dynkinCompositions_iff d rs).mp hrs; rw [h] at this; simp at this; omega
        exact Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hne, hlen_le rs hrs⟩)
    rw [← hfib]
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by
      simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, hj⟩)
      (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hT_lhs : rightDynkinOperator D (envelWordProj d (freeBCHSeries N)) =
      (d : ℚ) • envelWordProj d (freeBCHSeries N) := by
    rw [rightDynkinOperator_of_isPrimitiveElem D hprim, hproj_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun rs hrs ↦ ?_
    rw [map_smul, envelopingEuler_wordProd,
      dynkinWordList_length_of_mem_dynkinCompositions false true (List.mem_toFinset.mp hrs),
      smul_comm]
  have hT_rhs : rightDynkinOperator D (envelWordProj d (freeBCHSeries N)) =
      (d : ℚ) • UniversalEnvelopingAlgebra.ι ℚ (bchDynkinHomog d X Y) := by
    have hlist_sum : ∀ {α M : Type} [DecidableEq α] [AddCommMonoid M] (f : α → M)
        {l : List α}, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x := fun f l hl ↦ by
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        simp [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih hl']
    rw [hproj_sum, map_sum, bchDynkinHomog_def,
      hlist_sum _ (dynkinCompositions_nodup d), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    have hdwl : freeTwoWordProd (dynkinWordList false true rs) =
        ((dynkinWordList X Y rs).map (UniversalEnvelopingAlgebra.ι ℚ)).prod := by
      rw [freeTwoWordProd_def, ← map_dynkinWordList (FreeLieAlgebra.of ℚ) false true rs,
        List.map_map]
      rfl
    rw [map_smul, hdwl, rightDynkinOperator_prod freeTwoEulerDerivation _ (fun z hz ↦ by
      rcases mem_dynkinWordList hz with rfl | rfl <;> exact freeTwoEulerDerivation_of _),
      map_smul, smul_smul]
  exact smul_right_injective EnvelFreeTwo (Nat.cast_ne_zero.mpr (by omega))
    (hT_lhs.symm.trans hT_rhs)

/-- Each degree-`d` Dynkin term on the two free generators is homogeneous of degree `d`. -/
theorem bchDynkinHomog_freeTwo_mem_homog (d : ℕ) :
    bchDynkinHomog d (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true) ∈
      TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool d := by
  rw [bchDynkinHomog_def]
  have hmem1 : ∀ b : Bool, FreeLieAlgebra.of ℚ b ∈
      TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1 := fun b ↦ by
    rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨b, rfl⟩
  have hbr : ∀ xs : List FreeTwo,
      (∀ z ∈ xs, z ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool 1) →
      iteratedLieBracketRight xs ∈
        TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool xs.length := fun xs hxs ↦ by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      cases rest with
      | nil => simpa using hxs x List.mem_cons_self
      | cons y tail =>
        rw [iteratedLieBracketRight_cons_cons, List.length_cons, Nat.add_comm]
        exact SetLike.GradedBracket.bracket_mem (hxs x List.mem_cons_self)
          (ih fun z hz ↦ hxs z (List.mem_cons_of_mem x hz))
  have hlist : ∀ l : List (List (ℕ × ℕ)), (∀ rs ∈ l, rs ∈ dynkinCompositions d) →
      (l.map fun rs ↦ dynkinTermCoeff rs • iteratedLieBracketRight
        (dynkinWordList (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true) rs)).sum ∈
        TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ Bool d := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons rs l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (ih fun r hr ↦ hl r (List.mem_cons_of_mem rs hr))
      rw [← dynkinWordList_length_of_mem_dynkinCompositions
        (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true) (hl rs List.mem_cons_self)]
      exact hbr _ fun z hz ↦ by rcases mem_dynkinWordList hz with rfl | rfl <;> exact hmem1 _
  exact hlist _ fun _ h ↦ h

private lemma freeBCHSeries_sub_ι_bchDynkinTrunc_mem (M : ℕ) :
    freeBCHSeries (M + 1) - UniversalEnvelopingAlgebra.ι ℚ
      (bchDynkinTrunc M (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)) ∈
      (TauCeti.envelopingAugIdeal ℚ FreeTwo) ^ (M + 1) := by
  rw [mem_envelopingAugIdeal_pow_iff]; intro w hw
  rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero]
  by_cases hw0 : w.toList.length = 0
  · have h1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hw0)
    subst h1; rw [← counit_eq_coeff_one, ← counit_eq_coeff_one,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι]
    have hE : ∀ x : FreeTwo, (Bialgebra.counitAlgHom ℚ EnvelFreeTwo) (freeTruncExp (M + 1) x) = 1 :=
      fun x ↦ by
        rw [freeTruncExp_def, map_sum, Finset.sum_range_succ',
          TauCeti.Associative.dividedPower_zero, map_one]
        simp [TauCeti.Associative.dividedPower_def, pow_succ]
    rw [← Bialgebra.counitAlgHom_apply, freeBCHSeries_def, map_sum, Finset.sum_range_succ',
      Nat.cast_zero, div_zero, zero_smul, map_zero, add_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, map_pow, map_sub, map_mul, map_one, hE, hE, mul_one, sub_self,
        zero_pow (Nat.succ_ne_zero j), smul_zero]
  · set d := w.toList.length
    have hcoeff : (freeTwoToMonoidAlg (freeBCHSeries (M + 1))).coeff w =
        (freeTwoToMonoidAlg (envelWordProj d (freeBCHSeries (M + 1)))).coeff w := by
      rw [coeff_envelWordProj, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hcoeff, envelWordProj_freeBCHSeries (Nat.pos_of_ne_zero hw0) hw, bchDynkinTrunc_def,
      map_sum, map_sum, coeff_sum_apply]
    exact (Finset.sum_eq_single d (fun k _ hkd ↦ by_contra fun hne ↦
      hkd (coeff_freeTwoToMonoidAlg_ι_homog (bchDynkinHomog_freeTwo_mem_homog k) w hne).symm)
      (fun hc ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hw0, Nat.lt_succ_iff.mp hw⟩)
        hc)).symm

/-- In any truncated enveloping algebra `TruncatedEnveloping R L (M + 1)` over a commutative
`ℚ`-algebra `R`, `bchDynkinTrunc M x y` maps to `log (exp x̄ * exp ȳ)`. -/
theorem truncatedEnvelopingLieHom_bchDynkinTrunc (R : Type u) [CommRing R] [Algebra ℚ R]
    {L : Type v} [LieRing L] [LieAlgebra R L] (M : ℕ) (x y : L) :
    let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
    TauCeti.truncatedEnvelopingLieHom R L (M + 1) (bchDynkinTrunc M x y) =
      IsNilpotent.log
        (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) x) *
          IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) y)) := by
  dsimp only
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
  let _ : LieAlgebra ℚ L := TauCeti.lieAlgebraRatOfModule L
  have hsm : ∀ (q : ℚ) (z : L), q • z = algebraMap ℚ R q • z := fun _ _ ↦ rfl
  let φ : FreeTwo →ₗ⁅ℚ⁆ L := FreeLieAlgebra.lift ℚ fun b : Bool ↦ cond b y x
  let ψ : EnvelFreeTwo →ₐ[ℚ] TauCeti.TruncatedEnveloping R L (M + 1) :=
    UniversalEnvelopingAlgebra.lift ℚ
      { toFun := fun w ↦ TauCeti.truncatedEnvelopingLieHom R L (M + 1) (φ w)
        map_add' := fun a b ↦ by rw [map_add, map_add]
        map_smul' := fun q a ↦ by
          rw [RingHom.id_apply, map_smul, hsm, map_smul, ← IsScalarTower.algebraMap_smul R]; rfl
        map_lie' := fun {a b} ↦ by rw [LieHom.map_lie, LieHom.map_lie] }
  have hψ_ι : ∀ w : FreeTwo,
      ψ (UniversalEnvelopingAlgebra.ι ℚ w) =
        TauCeti.truncatedEnvelopingLieHom R L (M + 1) (φ w) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℚ _
  have hker : (TauCeti.envelopingAugIdeal ℚ FreeTwo) ^ (M + 1) ≤ RingHom.ker ψ.toRingHom := by
    rw [TauCeti.envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow,
      Ideal.span_le]
    intro u hu; obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
    choose g hg using fun i : Fin (M + 1) ↦ (f i).property
    have hprod : ψ ((List.ofFn fun i : Fin (M + 1) ↦ (f i : EnvelFreeTwo)).prod) =
        TauCeti.truncatedEnvelopingMk R L (M + 1) ((List.ofFn fun i : Fin (M + 1) ↦
          UniversalEnvelopingAlgebra.ι R (φ (g i))).prod) := by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      change ψ (f i : EnvelFreeTwo) = TauCeti.truncatedEnvelopingLieHom R L (M + 1) (φ (g i))
      rw [← hg i]; exact hψ_ι (g i)
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod,
      TauCeti.truncatedEnvelopingMk_eq_zero_iff, TauCeti.envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow]
    exact Ideal.subset_span (Set.mem_pow.mpr
      ⟨fun i ↦ ⟨UniversalEnvelopingAlgebra.ι R (φ (g i)), ⟨φ (g i), rfl⟩⟩, rfl⟩)
  have hzero := RingHom.mem_ker.mp (hker (freeBCHSeries_sub_ι_bchDynkinTrunc_mem M))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at hzero
  have hφ_bch : φ (bchDynkinTrunc M (FreeLieAlgebra.of ℚ false) (FreeLieAlgebra.of ℚ true)) =
      bchDynkinTrunc M x y := by rw [map_bchDynkinTrunc]; simp [φ]
  have hE : ∀ (b : Bool) (z : L), φ (FreeLieAlgebra.of ℚ b) = z →
      ψ (freeTruncExp (M + 1) (FreeLieAlgebra.of ℚ b)) =
        IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) z) := fun b z hbz ↦ by
    rw [IsNilpotent.exp_eq_sum (TauCeti.pow_truncatedEnvelopingLieHom_eq_zero R L (M + 1) z),
      freeTruncExp_def, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [TauCeti.Associative.dividedPower_def, map_smul, map_pow, hψ_ι, hbz]
  rw [← hφ_bch, ← hψ_ι, ← hzero,
    IsNilpotent.log_eq_sum
      (TauCeti.pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L (M + 1) x y),
    freeBCHSeries_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_pow, map_sub, map_mul, map_one, hE false x (by simp [φ]),
      hE true y (by simp [φ])]

/-- In `TruncatedEnveloping R L (M + 1)`, the multi-step BCHD Lie composition `bchMultiStepLie`
maps to `log (∏ exp z̄)`. -/
theorem truncatedEnvelopingLieHom_bchMultiStepLie (R : Type u) [CommRing R] [Algebra ℚ R]
    {L : Type v} [LieRing L] [LieAlgebra R L] (M : ℕ) (fs : List L) :
    let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
    TauCeti.truncatedEnvelopingLieHom R L (M + 1) (bchMultiStepLie M fs) =
      IsNilpotent.log ((fs.map fun z ↦
        IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) z)).prod) := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ R)
  dsimp only; cases fs with
  | nil => simp
  | cons x xs =>
    rw [bchMultiStepLie_def]; dsimp only
    have hfold : ∀ (ys : List L) (acc : L),
        TauCeti.truncatedEnvelopingLieHom R L (M + 1) (ys.foldl (bchDynkinTrunc M) acc) =
          IsNilpotent.log (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) acc) *
            (ys.map fun z ↦
              IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom R L (M + 1) z)).prod) := by
      intro ys; induction ys with
      | nil =>
        intro acc; simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
        exact (IsNilpotent.log_exp
          (TauCeti.isNilpotent_truncatedEnvelopingLieHom R L (M + 1) acc)).symm
      | cons y ys ih =>
        intro acc
        rw [List.foldl_cons, ih (bchDynkinTrunc M acc y), truncatedEnvelopingLieHom_bchDynkinTrunc,
          IsNilpotent.exp_log
            (TauCeti.isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom R L (M + 1) acc y)]
        simp [mul_assoc]
    exact hfold xs x

/-- In any nilpotent `ℚ`-Lie algebra with `lowerCentralSeries ℚ L L M = ⊥`, the degree-`M`
Dynkin truncation agrees identically with `TauCeti.bchMul`. -/
theorem bchDynkinTrunc_eq_bchMul {L : Type v} [LieRing L] [LieAlgebra ℚ L]
    [LieRing.IsNilpotent L] (M : ℕ) (hL : LieModule.lowerCentralSeries ℚ L L M = ⊥)
    (x y : L) : bchDynkinTrunc M x y = TauCeti.bchMul x y := by
  apply TauCeti.truncatedEnvelopingLieHom_injective ℚ L (Nat.succ_pos M) hL
  have h1 := truncatedEnvelopingLieHom_bchDynkinTrunc ℚ M x y; dsimp only at h1
  convert h1.trans (TauCeti.truncatedEnvelopingLieHom_rat_bchMul (M + 1) x y).symm

/-- Homogeneity of `bchDynkinHomog d` under simultaneous scalar multiplication. -/
theorem bchDynkinHomog_smul {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L]
    [LieAlgebra R L] [Module ℚ L] (d : ℕ) (t : R) (x y : L) :
    bchDynkinHomog d (t • x) (t • y) = t ^ d • bchDynkinHomog d x y := by
  have hbr : ∀ xs : List L,
      iteratedLieBracketRight (xs.map (t • ·)) = t ^ xs.length • iteratedLieBracketRight xs := by
    intro xs; induction xs with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b tail =>
        simp only [List.map_cons, List.length_cons, iteratedLieBracketRight_cons_cons] at ih ⊢
        rw [ih, smul_lie, lie_smul, smul_smul]; congr 1; ring
  have hq : ∀ (q : ℚ) (r : R) (z : L), q • (r • z) = r • (q • z) := fun q r z ↦ by
    have hsm : ∀ (c : ℚ) (v : L), c • v = algebraMap ℚ R c • v := fun c v ↦
      congrArg (fun (m : Module ℚ L) ↦ @HSMul.hSMul ℚ L L (@instHSMul ℚ L m.toSMul) c v)
        (Subsingleton.elim _ (Module.compHom L (algebraMap ℚ R)))
    rw [hsm q (r • z), hsm q z, smul_smul, mul_comm, ← smul_smul]
  rw [bchDynkinHomog_def, bchDynkinHomog_def]
  have hsum : ∀ l : List (List (ℕ × ℕ)), (∀ rs ∈ l, rs ∈ dynkinCompositions d) →
      (l.map fun rs ↦ dynkinTermCoeff rs •
        iteratedLieBracketRight (dynkinWordList (t • x) (t • y) rs)).sum =
      t ^ d • (l.map fun rs ↦ dynkinTermCoeff rs •
        iteratedLieBracketRight (dynkinWordList x y rs)).sum := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons rs l ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [← ih fun r hr ↦ hl r (List.mem_cons_of_mem rs hr), ← map_dynkinWordList (t • ·) x y rs,
        hbr, dynkinWordList_length_of_mem_dynkinCompositions x y (hl rs List.mem_cons_self), hq]
  exact hsum _ fun _ h ↦ h

end UniversalDynkin

end Papers.arxiv_2603_20935
