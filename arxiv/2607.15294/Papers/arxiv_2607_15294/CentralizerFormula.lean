module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15294.RationalCanonicalTypes
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Centralizer Dimension and `GL_n(𝔽₂)`-Centralizer Order Formula

This module formalizes the rational canonical centralizer formulas over `𝔽₂` under standard Lean
axioms (`arXiv:2607.15294`):

* Part multiplicities `partMultiplicity` and total rational canonical block count `totalBlockCount`,
  including `totalBlockCount_eq_sum_partMultiplicity` and `totalBlockCount_le`.
* The matrix centralizer dimension formula `finrank_matrixCentralizerSubmodule`.
* The `GL_n(𝔽₂)`-centralizer cardinality formula `natCard_glCentralizer_eq` with product factor
  `glCentralizerOrderFactor`, and the exponential lower bound
  `two_zpow_sub_le_natCard_glCentralizer`.

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Subsections 5.1 and 5.3 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open Polynomial
open scoped Matrix

/-! ## Part multiplicities and total block count -/

/-- The multiplicity `m_i(λ_φ)` of part size `i` in the partition `Λ.partition φ`. -/
def partMultiplicity {n : ℕ} (Λ : RationalCanonicalType n) (φ : MonicIrreducibleF2)
    (i : ℕ) : ℕ :=
  (Λ.partition φ).parts.count i

/-- Definitional unfolding of `partMultiplicity`. -/
theorem partMultiplicity_def {n : ℕ} (Λ : RationalCanonicalType n) (φ : MonicIrreducibleF2)
    (i : ℕ) :
    partMultiplicity Λ φ i = (Λ.partition φ).parts.count i := by
  rfl

/-- Total number `R(Λ)` of rational canonical blocks of type `Λ`. -/
def totalBlockCount {n : ℕ} (Λ : RationalCanonicalType n) : ℕ :=
  ∑ φ : Λ.partSize.support, (Λ.sortedParts φ.1).length

/-- Definitional unfolding of `totalBlockCount`. -/
theorem totalBlockCount_def {n : ℕ} (Λ : RationalCanonicalType n) :
    totalBlockCount Λ = ∑ φ : Λ.partSize.support, (Λ.sortedParts φ.1).length := by
  rfl

private theorem partSize_le_size {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) : Λ.partSize φ.1 ≤ n := by
  have h1 : Λ.partSize φ.1 ≤ φ.1.1.natDegree * Λ.partSize φ.1 :=
    Nat.le_mul_of_pos_left _ φ.1.natDegree_pos
  have h2 : φ.1.1.natDegree * Λ.partSize φ.1 ≤
      ∑ ψ ∈ Λ.partSize.support, ψ.1.natDegree * Λ.partSize ψ :=
    Finset.single_le_sum (f := fun ψ ↦ ψ.1.natDegree * Λ.partSize ψ)
      (fun _ _ ↦ Nat.zero_le _) φ.2
  have h3 : (∑ ψ ∈ Λ.partSize.support, ψ.1.natDegree * Λ.partSize ψ) = n := by
    simpa [Finsupp.sum] using Λ.sum_deg_mul_size
  exact h1.trans (h2.trans h3.le)

private theorem mem_Icc_of_mem_parts {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) {a : ℕ} (ha : a ∈ (Λ.partition φ.1).parts) :
    a ∈ Finset.Icc 1 n := by
  rw [Finset.mem_Icc]
  refine ⟨(Λ.partition φ.1).parts_pos ha, ?_⟩
  exact (Multiset.le_sum_of_mem ha).trans
    ((Λ.partition φ.1).parts_sum.le.trans (partSize_le_size Λ φ))

private theorem multiset_card_eq_sum_count {s : Multiset ℕ} {B : Finset ℕ}
    (hs : ∀ a ∈ s, a ∈ B) : s.card = ∑ i ∈ B, s.count i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ∈ B := hs a (Multiset.mem_cons_self _ _)
    have hs' : ∀ x ∈ s, x ∈ B := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, ih hs']
    have hcnt : ∑ i ∈ B, (a ::ₘ s).count i =
        ∑ i ∈ B, (s.count i + if i = a then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Multiset.count_cons, eq_comm]
    rw [hcnt, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h ha).elim, add_comm]

/-- The total block count equals the sum of all part multiplicities `m_i(λ_φ)` over
`1 ≤ i ≤ n` and `φ ∈ Λ.partSize.support`. -/
theorem totalBlockCount_eq_sum_partMultiplicity {n : ℕ} (Λ : RationalCanonicalType n) :
    totalBlockCount Λ =
      ∑ φ : Λ.partSize.support, ∑ i ∈ Finset.Icc 1 n, partMultiplicity Λ φ.1 i := by
  rw [totalBlockCount_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Λ.length_sortedParts]
  exact multiset_card_eq_sum_count fun a ha ↦ mem_Icc_of_mem_parts Λ φ ha

private theorem list_length_le_sum_of_pos : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: l, hl => by
    have ha : 1 ≤ a := hl a (by simp)
    have hl' : l.length ≤ l.sum :=
      list_length_le_sum_of_pos l fun x hx ↦ hl x (by simp [hx])
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The total number of rational canonical blocks of type `Λ` is at most `n`. -/
theorem totalBlockCount_le {n : ℕ} (Λ : RationalCanonicalType n) : totalBlockCount Λ ≤ n := by
  rw [totalBlockCount_def]
  calc
    ∑ φ : Λ.partSize.support, (Λ.sortedParts φ.1).length
        ≤ ∑ φ : Λ.partSize.support, (Λ.sortedParts φ.1).sum := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          exact list_length_le_sum_of_pos _ fun _ ha ↦ Λ.pos_of_mem_sortedParts φ.1 ha
    _ = ∑ φ : Λ.partSize.support, Λ.partSize φ.1 := by
          refine Finset.sum_congr rfl fun φ _ ↦ Λ.sum_sortedParts φ.1
    _ ≤ ∑ φ : Λ.partSize.support, φ.1.1.natDegree * Λ.partSize φ.1 := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          exact Nat.le_mul_of_pos_left _ φ.1.natDegree_pos
    _ = n := by
          rw [Finset.univ_eq_attach]
          refine (Finset.sum_attach Λ.partSize.support
            fun φ ↦ φ.1.natDegree * Λ.partSize φ).trans ?_
          simpa [Finsupp.sum] using Λ.sum_deg_mul_size

/-! ## Matrix centralizer dimension formula -/

private abbrev PrimQuot (φ : MonicIrreducibleF2) (a : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))

private noncomputable abbrev powSmul (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Module (Polynomial (ZMod 2)) W] [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) W]
    (φ : MonicIrreducibleF2) (k : ℕ) : W →ₗ[ZMod 2] W :=
  Algebra.lsmul (ZMod 2) (ZMod 2) W (φ.1 ^ k)

private abbrev PrimaryComp {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : MonicIrreducibleF2) : Type :=
  ∀ i : Fin (Λ.sortedParts φ).length, PrimQuot φ (Λ.sortedParts φ)[i]

private noncomputable def homPrimQuotEquivKer (φ : MonicIrreducibleF2) (a : ℕ) (W : Type*)
    [AddCommGroup W] [Module (ZMod 2) W] [Module (Polynomial (ZMod 2)) W]
    [IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) W] :
    (PrimQuot φ a →ₗ[Polynomial (ZMod 2)] W) ≃ₗ[ZMod 2] LinearMap.ker (powSmul W φ a) where
  toFun f := ⟨f (Ideal.Quotient.mk _ 1), by
    rw [LinearMap.mem_ker, Algebra.lsmul_coe]
    dsimp only
    rw [← f.map_smul]
    have hzero : (φ.1 ^ a) •
        (Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) 1) = 0 := by
      change Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2))))
        (φ.1 ^ a * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [hzero, map_zero]⟩
  invFun w :=
    Submodule.liftQ (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2))))
      { toFun := fun p ↦ p • w.1
        map_add' := fun p q ↦ add_smul p q w.1
        map_smul' := fun p q ↦ mul_smul p q w.1 }
      fun p hp ↦ by
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        rw [LinearMap.mem_ker]
        change (φ.1 ^ a * q) • w.1 = 0
        rw [mul_comm, mul_smul]
        have hw : (φ.1 ^ a) • w.1 = 0 := w.2
        rw [hw, smul_zero]
  left_inv f := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hp : Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) p =
        p • Ideal.Quotient.mk (Ideal.span ({φ.1 ^ a} : Set (Polynomial (ZMod 2)))) 1 := by
      change Ideal.Quotient.mk _ p = Ideal.Quotient.mk _ (p * 1)
      rw [mul_one]
    conv_rhs => rw [hp, f.map_smul]
    rfl
  right_inv w := by
    ext1
    change (1 : Polynomial (ZMod 2)) • w.1 = w.1
    exact one_smul _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def homPiEquiv (R S : Type*) [CommRing R] [Semiring S]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (W₁ : ι₁ → Type*) (W₂ : ι₂ → Type*)
    [∀ i, AddCommGroup (W₁ i)] [∀ i, Module R (W₁ i)]
    [∀ j, AddCommGroup (W₂ j)] [∀ j, Module R (W₂ j)]
    [∀ j, Module S (W₂ j)] [∀ j, SMulCommClass R S (W₂ j)] :
    ((∀ i, W₁ i) →ₗ[R] (∀ j, W₂ j)) ≃ₗ[S] ∀ i j, (W₁ i →ₗ[R] W₂ j) :=
  (LinearMap.lsum R W₁ S).symm.trans
    (LinearEquiv.piCongrRight fun _ ↦ (LinearEquiv.linearMapPi S).symm)

private theorem moduleFinite_hom_primQuot (φ ψ : MonicIrreducibleF2) (a b : ℕ) :
    Module.Finite (ZMod 2) (PrimQuot φ a →ₗ[Polynomial (ZMod 2)] PrimQuot ψ b) := by
  have hfin : Module.Finite (ZMod 2) (PrimQuot ψ b) :=
    moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ ψ.ne_zero)
  exact Module.Finite.equiv (homPrimQuotEquivKer φ a (PrimQuot ψ b)).symm

private theorem hom_primQuot_eq_zero_of_ne {φ ψ : MonicIrreducibleF2} (hne : φ ≠ ψ)
    (a b : ℕ) (f : PrimQuot φ a →ₗ[Polynomial (ZMod 2)] PrimQuot ψ b) : f = 0 := by
  let e := homPrimQuotEquivKer φ a (PrimQuot ψ b)
  have hfin : Module.Finite (ZMod 2) (PrimQuot ψ b) :=
    moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ ψ.ne_zero)
  have hrank : Module.finrank (ZMod 2) (PrimQuot φ a →ₗ[Polynomial (ZMod 2)] PrimQuot ψ b) = 0 := by
    rw [e.finrank_eq, finrank_ker_pow_smul_quotient,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
  have hfin' : Module.Finite (ZMod 2) (PrimQuot φ a →ₗ[Polynomial (ZMod 2)] PrimQuot ψ b) :=
    moduleFinite_hom_primQuot φ ψ a b
  have hsub : Subsingleton (PrimQuot φ a →ₗ[Polynomial (ZMod 2)] PrimQuot ψ b) :=
    Module.finrank_zero_iff.mp hrank
  exact Subsingleton.elim f 0

private theorem subsingleton_hom_primaryComp_of_ne {n : ℕ} (Λ : RationalCanonicalType n)
    {φ ψ : Λ.partSize.support} (hne : φ ≠ ψ) :
    Subsingleton (PrimaryComp Λ φ.1 →ₗ[Polynomial (ZMod 2)] PrimaryComp Λ ψ.1) := by
  classical
  let e' := homPiEquiv (Polynomial (ZMod 2)) (ZMod 2)
    (fun i : Fin (Λ.sortedParts φ.1).length ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[i])
    (fun j : Fin (Λ.sortedParts ψ.1).length ↦ PrimQuot ψ.1 (Λ.sortedParts ψ.1)[j])
  refine ⟨fun u v ↦ e'.injective ?_⟩
  funext i j
  have hne1 : φ.1 ≠ ψ.1 := fun h ↦ hne (Subtype.ext h)
  rw [hom_primQuot_eq_zero_of_ne hne1 _ _ (e' u i j),
    hom_primQuot_eq_zero_of_ne hne1 _ _ (e' v i j)]

private theorem finrank_end_primaryComp {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) :
    Module.finrank (ZMod 2)
      (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1)) =
      φ.1.1.natDegree *
        ∑ i : Fin (Λ.sortedParts φ.1).length,
          ∑ j : Fin (Λ.sortedParts φ.1).length,
            min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j] := by
  let r := (Λ.sortedParts φ.1).length
  let W : Fin r → Type := fun i ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[i]
  have hfin : ∀ i j : Fin r, Module.Finite (ZMod 2) (W i →ₗ[Polynomial (ZMod 2)] W j) :=
    fun _ _ ↦ moduleFinite_hom_primQuot φ.1 φ.1 _ _
  have hfinPi : ∀ i : Fin r,
      Module.Finite (ZMod 2) (∀ j : Fin r, W i →ₗ[Polynomial (ZMod 2)] W j) :=
    fun _ ↦ inferInstance
  let e := homPiEquiv (Polynomial (ZMod 2)) (ZMod 2) W W
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hinner : ∀ i : Fin r,
      Module.finrank (ZMod 2) (∀ j : Fin r, W i →ₗ[Polynomial (ZMod 2)] W j) =
        φ.1.1.natDegree * ∑ j : Fin r, min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j] := by
    intro i
    have hfree : ∀ j : Fin r, Module.Free (ZMod 2) (W i →ₗ[Polynomial (ZMod 2)] W j) :=
      fun _ ↦ inferInstance
    rw [Module.finrank_pi_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(homPrimQuotEquivKer φ.1 (Λ.sortedParts φ.1)[i] (W j)).finrank_eq,
      finrank_ker_pow_smul_quotient, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp_rw [hinner]
  rw [← Finset.mul_sum]

/-- Dimension of the full matrix centralizer of `T` in `M_n(𝔽₂)` in terms of its rational
canonical type `Λ`, under standard Lean axioms. -/
theorem finrank_matrixCentralizerSubmodule {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    Module.finrank (ZMod 2) (matrixCentralizerSubmodule T) = centralizerDim Λ := by
  classical
  rcases hasRationalCanonicalType_iff.mp hT with ⟨e⟩
  have hfinComp : ∀ φ ψ : Λ.partSize.support,
      Module.Finite (ZMod 2)
        (PrimaryComp Λ φ.1 →ₗ[Polynomial (ZMod 2)] PrimaryComp Λ ψ.1) := by
    intro φ ψ
    have hfinij : ∀ (i : Fin (Λ.sortedParts φ.1).length) (j : Fin (Λ.sortedParts ψ.1).length),
        Module.Finite (ZMod 2)
          (PrimQuot φ.1 (Λ.sortedParts φ.1)[i] →ₗ[Polynomial (ZMod 2)]
            PrimQuot ψ.1 (Λ.sortedParts ψ.1)[j]) :=
      fun _ _ ↦ moduleFinite_hom_primQuot φ.1 ψ.1 _ _
    let e' := homPiEquiv (Polynomial (ZMod 2)) (ZMod 2)
      (fun i : Fin (Λ.sortedParts φ.1).length ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[i])
      (fun j : Fin (Λ.sortedParts ψ.1).length ↦ PrimQuot ψ.1 (Λ.sortedParts ψ.1)[j])
    exact Module.Finite.equiv e'.symm
  have hfinPi : ∀ φ : Λ.partSize.support,
      Module.Finite (ZMod 2)
        (∀ ψ : Λ.partSize.support,
          PrimaryComp Λ φ.1 →ₗ[Polynomial (ZMod 2)] PrimaryComp Λ ψ.1) :=
    fun _ ↦ inferInstance
  let e1 := matrixCentralizerEquivEnd T
  let e2 : Module.End (Polynomial (ZMod 2)) (Module.AEval' (Matrix.toLin' T)) ≃ₗ[ZMod 2]
      Module.End (Polynomial (ZMod 2)) (RationalCanonicalModel Λ) :=
    (LinearEquiv.conj e).restrictScalars (ZMod 2)
  let e3 := homPiEquiv (Polynomial (ZMod 2)) (ZMod 2)
    (fun φ : Λ.partSize.support ↦ PrimaryComp Λ φ.1)
    (fun ψ : Λ.partSize.support ↦ PrimaryComp Λ ψ.1)
  rw [e1.finrank_eq, e2.finrank_eq, e3.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype]
  have hdiag : ∀ φ : Λ.partSize.support,
      (∑ ψ : Λ.partSize.support,
        Module.finrank (ZMod 2)
          (PrimaryComp Λ φ.1 →ₗ[Polynomial (ZMod 2)] PrimaryComp Λ ψ.1)) =
        Module.finrank (ZMod 2) (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1)) := by
    intro φ
    refine Finset.sum_eq_single φ (fun ψ _ hne ↦ ?_) fun h ↦ absurd (Finset.mem_univ φ) h
    have hsub : Subsingleton (PrimaryComp Λ φ.1 →ₗ[Polynomial (ZMod 2)] PrimaryComp Λ ψ.1) :=
      subsingleton_hom_primaryComp_of_ne Λ hne.symm
    exact Module.finrank_zero_of_subsingleton
  simp_rw [hdiag, finrank_end_primaryComp]
  exact (centralizerDim_eq_sum_min Λ).symm

/-! ## `GL_n(𝔽₂)`-centralizer cardinality formula -/

/-- The finite product correction factor `∏_φ ∏_{i=1}^n ∏_{j=1}^{m_i(λ_φ)} (1 - 2^{-j deg φ})`
appearing in the `GL_n(𝔽₂)`-centralizer cardinality formula. -/
noncomputable def glCentralizerOrderFactor {n : ℕ} (Λ : RationalCanonicalType n) : ℝ :=
  ∏ φ : Λ.partSize.support, ∏ i ∈ Finset.Icc 1 n,
    ∏ j ∈ Finset.Icc 1 (partMultiplicity Λ φ.1 i),
      (1 - (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ)))

/-- Definitional unfolding of `glCentralizerOrderFactor`. -/
theorem glCentralizerOrderFactor_def {n : ℕ} (Λ : RationalCanonicalType n) :
    glCentralizerOrderFactor Λ =
      ∏ φ : Λ.partSize.support, ∏ i ∈ Finset.Icc 1 n,
        ∏ j ∈ Finset.Icc 1 (partMultiplicity Λ φ.1 i),
          (1 - (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ))) := by
  rfl

private noncomputable def endRationalCanonicalModelRingEquiv {n : ℕ}
    (Λ : RationalCanonicalType n) :
    Module.End (Polynomial (ZMod 2)) (RationalCanonicalModel Λ) ≃+*
      ∀ φ : Λ.partSize.support, Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1) where
  toFun f φ := LinearMap.proj φ ∘ₗ f ∘ₗ
    LinearMap.single (Polynomial (ZMod 2)) (fun ψ : Λ.partSize.support ↦ PrimaryComp Λ ψ.1) φ
  invFun g := LinearMap.pi fun φ ↦ g φ ∘ₗ LinearMap.proj φ
  left_inv f := by
    classical
    apply LinearMap.pi_ext'
    intro φ
    apply LinearMap.ext
    intro x
    funext ψ
    dsimp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rcases eq_or_ne ψ φ with rfl | hne
    · simp
    · have hsub := subsingleton_hom_primaryComp_of_ne Λ hne.symm
      have hzero : LinearMap.proj ψ ∘ₗ f ∘ₗ
          LinearMap.single (Polynomial (ZMod 2))
            (fun χ : Λ.partSize.support ↦ PrimaryComp Λ χ.1) φ = 0 :=
        @Subsingleton.elim _ hsub _ 0
      simp only [Pi.single_eq_of_ne hne, Pi.single_zero, map_zero, Pi.zero_apply]
      have hx0 : (LinearMap.proj ψ ∘ₗ f ∘ₗ
          LinearMap.single (Polynomial (ZMod 2))
            (fun χ : Λ.partSize.support ↦ PrimaryComp Λ χ.1) φ) x = 0 := by
        rw [hzero]
        rfl
      exact hx0.symm
  right_inv g := by
    classical
    funext φ
    apply LinearMap.ext
    intro x
    funext i
    simp
  map_mul' f g := by
    classical
    funext φ
    apply LinearMap.ext
    intro x
    funext i
    dsimp only [Pi.mul_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    have hg : g (Pi.single φ x) = Pi.single φ ((g (Pi.single φ x)) φ) := by
      ext ψ j
      rcases eq_or_ne ψ φ with rfl | hne
      · simp
      · have hsub := subsingleton_hom_primaryComp_of_ne Λ hne.symm
        have hcomp : LinearMap.proj ψ ∘ₗ g ∘ₗ
            LinearMap.single (Polynomial (ZMod 2))
              (fun χ : Λ.partSize.support ↦ PrimaryComp Λ χ.1) φ = 0 :=
          @Subsingleton.elim _ hsub _ 0
        rw [Pi.single_eq_of_ne hne]
        exact congrFun (LinearMap.congr_fun hcomp x) j
    change f (g (Pi.single φ x)) φ i = f (Pi.single φ (g (Pi.single φ x) φ)) φ i
    conv_lhs => rw [hg]
  map_add' _ _ := by
    funext φ
    apply LinearMap.ext
    intro x
    funext i
    simp

private abbrev QuotField (φ : MonicIrreducibleF2) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({φ.1} : Set (Polynomial (ZMod 2)))

private noncomputable def toQuotField (φ : MonicIrreducibleF2) {b : ℕ} (hb : 1 ≤ b) :
    PrimQuot φ b →+* QuotField φ :=
  Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (by simpa only [pow_one] using pow_dvd_pow φ.1 hb))

private theorem toQuotField_mk (φ : MonicIrreducibleF2) {b : ℕ} (hb : 1 ≤ b)
    (p : Polynomial (ZMod 2)) :
    toQuotField φ hb (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  rfl

private theorem toQuotField_smul (φ : MonicIrreducibleF2) {b : ℕ} (hb : 1 ≤ b)
    (p : Polynomial (ZMod 2)) (x : PrimQuot φ b) :
    toQuotField φ hb (p • x) = Ideal.Quotient.mk _ p * toQuotField φ hb x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change toQuotField φ hb (Ideal.Quotient.mk _ (p * q)) = _
  rw [toQuotField_mk, map_mul, toQuotField_mk]

private theorem toQuotField_eq_zero_of_pow_smul_eq_zero (φ : MonicIrreducibleF2)
    {a b : ℕ} (hab : a < b) {w : PrimQuot φ b} (hw : (φ.1 ^ a) • w = 0) :
    toQuotField φ (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le a) hab)) w = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  change Ideal.Quotient.mk _ (φ.1 ^ a * p) = 0 at hw
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hw
  have hpow : φ.1 ^ b = φ.1 ^ a * φ.1 ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab.le]
  rw [hpow, mul_dvd_mul_iff_left (pow_ne_zero a φ.ne_zero)] at hw
  have hdvd : φ.1 ∣ p := by
    simpa [pow_one] using (pow_dvd_pow φ.1 (Nat.sub_pos_of_lt hab)).trans hw
  rw [toQuotField_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hdvd

private theorem pow_sub_one_dvd_of_mul_smul_eq_zero (φ : MonicIrreducibleF2)
    {b : ℕ} (hb : 1 ≤ b) {p : Polynomial (ZMod 2)}
    (hp : φ.1 • (Ideal.Quotient.mk (Ideal.span ({φ.1 ^ b} : Set (Polynomial (ZMod 2)))) p) = 0) :
    φ.1 ^ (b - 1) ∣ p := by
  change Ideal.Quotient.mk _ (φ.1 * p) = 0 at hp
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hp
  have hpow : φ.1 ^ b = φ.1 * φ.1 ^ (b - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hb, pow_add, pow_one]
  rw [hpow, mul_dvd_mul_iff_left φ.ne_zero] at hp
  exact hp

private theorem exists_annihilated_nonzero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (φ : R) (f : Module.End R M) :
    ∀ m : ℕ, ∀ x : M, x ≠ 0 → f x = 0 → (φ ^ m) • x = 0 →
      ∃ y : M, y ≠ 0 ∧ φ • y = 0 ∧ f y = 0
  | 0, x, hx, _, hpow => by
    rw [pow_zero, one_smul] at hpow
    exact absurd hpow hx
  | m + 1, x, _, hfx, hpow => by
    by_cases hφx : φ • x = 0
    · exact ⟨x, ‹x ≠ 0›, hφx, hfx⟩
    · have hpow' : (φ ^ m) • (φ • x) = 0 := by
        rw [← mul_smul, ← pow_succ]
        exact hpow
      have hfφx : f (φ • x) = 0 := by
        rw [f.map_smul, hfx, smul_zero]
      exact exists_annihilated_nonzero φ f m (φ • x) hφx hfφx hpow'

private abbrev GroupedComp (φ : MonicIrreducibleF2) (N r : ℕ) (a : Fin r → ℕ) : Type :=
  ∀ i : Finset.Icc 1 N, {idx : Fin r // a idx = i.1} → PrimQuot φ i.1

private noncomputable def singleBasis (φ : MonicIrreducibleF2) (N r : ℕ) (a : Fin r → ℕ)
    (j : Finset.Icc 1 N) (idx : {idx : Fin r // a idx = j.1}) : GroupedComp φ N r a := by
  classical
  exact Pi.single j (Pi.single idx (1 : PrimQuot φ j.1))

private theorem singleBasis_killed (φ : MonicIrreducibleF2) (N r : ℕ) (a : Fin r → ℕ)
    (j : Finset.Icc 1 N) (idx : {idx : Fin r // a idx = j.1}) :
    (φ.1 ^ j.1) • singleBasis φ N r a j idx = 0 := by
  classical
  ext k l
  rcases eq_or_ne k j with rfl | hkj
  · simp only [singleBasis, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply]
    rcases eq_or_ne l idx with rfl | hl
    · simp only [Pi.single_eq_same]
      change Ideal.Quotient.mk _ (φ.1 ^ k.1 * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    · simp [Pi.single_eq_of_ne hl]
  · simp [singleBasis, Pi.single_eq_of_ne hkj]

private theorem expand_groupedComp (φ : MonicIrreducibleF2) (N r : ℕ) (a : Fin r → ℕ)
    (z : GroupedComp φ N r a) :
    ∃ p : (j : Finset.Icc 1 N) → {idx : Fin r // a idx = j.1} → Polynomial (ZMod 2),
      (∀ j idx, Ideal.Quotient.mk _ (p j idx) = z j idx) ∧
      z = ∑ j : Finset.Icc 1 N, ∑ idx : {idx : Fin r // a idx = j.1},
        p j idx • singleBasis φ N r a j idx := by
  classical
  choose p hp using fun (j : Finset.Icc 1 N) (idx : {idx : Fin r // a idx = j.1}) ↦
    Ideal.Quotient.mk_surjective (z j idx)
  refine ⟨p, hp, ?_⟩
  ext j₀ idx₀
  rw [Finset.sum_apply, Finset.sum_apply]
  have hj₀ : ∀ j : Finset.Icc 1 N,
      (∑ idx : {idx : Fin r // a idx = j.1},
        (p j idx • singleBasis φ N r a j idx) j₀ idx₀) =
      if j = j₀ then z j₀ idx₀ else 0 := by
    intro j
    rcases eq_or_ne j j₀ with rfl | hne
    · simp only [singleBasis, Pi.smul_apply, Pi.single_eq_same, ↓reduceIte]
      refine (Finset.sum_eq_single idx₀ (fun idx₁ _ hne' ↦ ?_) fun h ↦
        absurd (Finset.mem_univ _) h).trans ?_
      · simp [Pi.single_eq_of_ne hne'.symm]
      · simp only [Pi.single_eq_same]
        change Ideal.Quotient.mk _ (p j idx₀ * 1) = z j idx₀
        rw [mul_one, hp j idx₀]
    · simp [singleBasis, hne]
  have hsum : ∑ j : Finset.Icc 1 N,
      (∑ idx : {idx : Fin r // a idx = j.1}, p j idx • singleBasis φ N r a j idx) j₀ idx₀ =
      ∑ j : Finset.Icc 1 N, if j = j₀ then z j₀ idx₀ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply, Finset.sum_apply]
    exact hj₀ j
  rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j₀)).elim]

private noncomputable def gradedReductionMatrix (φ : MonicIrreducibleF2) (N r : ℕ)
    (a : Fin r → ℕ) (f : Module.End (Polynomial (ZMod 2)) (GroupedComp φ N r a))
    (i : Finset.Icc 1 N) :
    Matrix {idx : Fin r // a idx = i.1} {idx : Fin r // a idx = i.1} (QuotField φ) :=
  fun idx₂ idx₁ ↦
    toQuotField φ (Finset.mem_Icc.mp i.2).1 (f (singleBasis φ N r a i idx₁) i idx₂)

private theorem toQuotField_eval_eq_mulVec (φ : MonicIrreducibleF2) (N r : ℕ)
    (a : Fin r → ℕ) (f : Module.End (Polynomial (ZMod 2)) (GroupedComp φ N r a))
    (i : Finset.Icc 1 N) (z : GroupedComp φ N r a)
    (hkill_hi : ∀ j : Finset.Icc 1 N, i.1 < j.1 → ∀ idx,
      toQuotField φ (Finset.mem_Icc.mp j.2).1 (z j idx) = 0)
    (idx₂ : {idx : Fin r // a idx = i.1}) :
    toQuotField φ (Finset.mem_Icc.mp i.2).1 (f z i idx₂) =
      (gradedReductionMatrix φ N r a f i).mulVec
        (fun idx₁ ↦ toQuotField φ (Finset.mem_Icc.mp i.2).1 (z i idx₁)) idx₂ := by
  classical
  obtain ⟨p, hp, hz⟩ := expand_groupedComp φ N r a z
  conv_lhs => rw [hz]
  have hsum_push : toQuotField φ (Finset.mem_Icc.mp i.2).1
      (f (∑ j : Finset.Icc 1 N, ∑ idx₁ : {idx : Fin r // a idx = j.1},
        p j idx₁ • singleBasis φ N r a j idx₁) i idx₂) =
      ∑ j : Finset.Icc 1 N, ∑ idx₁ : {idx : Fin r // a idx = j.1},
        Ideal.Quotient.mk (Ideal.span ({φ.1} : Set (Polynomial (ZMod 2)))) (p j idx₁) *
          toQuotField φ (Finset.mem_Icc.mp i.2).1 (f (singleBasis φ N r a j idx₁) i idx₂) := by
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [f.map_smul, Pi.smul_apply, Pi.smul_apply, toQuotField_smul]
  rw [hsum_push]
  have hterm : ∀ j : Finset.Icc 1 N,
      (∑ idx₁ : {idx : Fin r // a idx = j.1},
        Ideal.Quotient.mk (Ideal.span ({φ.1} : Set (Polynomial (ZMod 2)))) (p j idx₁) *
          toQuotField φ (Finset.mem_Icc.mp i.2).1 (f (singleBasis φ N r a j idx₁) i idx₂)) =
      if j = i then
        (gradedReductionMatrix φ N r a f i).mulVec
          (fun idx₁ ↦ toQuotField φ (Finset.mem_Icc.mp i.2).1 (z i idx₁)) idx₂
      else 0 := by
    intro j
    rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
    · have hne : j ≠ i := fun h ↦ hlt.ne (congrArg Subtype.val h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      refine Finset.sum_eq_zero fun idx₁ _ ↦ ?_
      have hkill : (φ.1 ^ j.1) • (f (singleBasis φ N r a j idx₁) i idx₂) = 0 := by
        have hf0 := congrFun (congrFun (f.map_smul (φ.1 ^ j.1)
          (singleBasis φ N r a j idx₁)) i) idx₂
        rw [singleBasis_killed, map_zero] at hf0
        exact hf0.symm
      rw [toQuotField_eq_zero_of_pow_smul_eq_zero φ hlt hkill, mul_zero]
    · have heq' : j = i := Subtype.ext heq
      subst heq'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
      rw [← hp j idx₁, toQuotField_mk, mul_comm]
      rfl
    · have hne : j ≠ i := fun h ↦ hgt.ne' (congrArg Subtype.val h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      refine Finset.sum_eq_zero fun idx₁ _ ↦ ?_
      have hz0 := hkill_hi j hgt idx₁
      rw [← hp j idx₁, toQuotField_mk] at hz0
      rw [hz0, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i)).elim]

private noncomputable def gradedReductionHom (φ : MonicIrreducibleF2) (N r : ℕ)
    (a : Fin r → ℕ) :
    Module.End (Polynomial (ZMod 2)) (GroupedComp φ N r a) →+*
      ∀ i : Finset.Icc 1 N,
        Matrix {idx : Fin r // a idx = i.1} {idx : Fin r // a idx = i.1} (QuotField φ) where
  toFun := gradedReductionMatrix φ N r a
  map_one' := by
    classical
    ext i idx₂ idx₁
    dsimp only [gradedReductionMatrix, Pi.one_apply, Matrix.one_apply]
    change toQuotField φ (Finset.mem_Icc.mp i.2).1
      (singleBasis φ N r a i idx₁ i idx₂) = if idx₂ = idx₁ then 1 else 0
    rcases eq_or_ne idx₂ idx₁ with rfl | hne
    · simp [singleBasis, Pi.single_eq_same]
    · simp [singleBasis, hne]
  map_zero' := by
    ext i idx₂ idx₁
    simp [gradedReductionMatrix]
  map_add' f g := by
    ext i idx₂ idx₁
    dsimp only [gradedReductionMatrix, LinearMap.add_apply, Pi.add_apply, Matrix.add_apply]
    rw [map_add]
  map_mul' f g := by
    ext i idx₂ idx₁
    dsimp only [gradedReductionMatrix]
    have hkill_hi : ∀ j : Finset.Icc 1 N, i.1 < j.1 → ∀ idx₃,
        toQuotField φ (Finset.mem_Icc.mp j.2).1
          (g (singleBasis φ N r a i idx₁) j idx₃) = 0 := by
      intro j hgt idx₃
      have hkill : (φ.1 ^ i.1) • (g (singleBasis φ N r a i idx₁) j idx₃) = 0 := by
        have hg0 := congrFun (congrFun (g.map_smul (φ.1 ^ i.1)
          (singleBasis φ N r a i idx₁)) j) idx₃
        rw [singleBasis_killed, map_zero] at hg0
        exact hg0.symm
      exact toQuotField_eq_zero_of_pow_smul_eq_zero φ hgt hkill
    have hev := toQuotField_eval_eq_mulVec φ N r a f i (g (singleBasis φ N r a i idx₁))
      hkill_hi idx₂
    simpa [mul_apply_eq_comp, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      gradedReductionMatrix] using hev

private theorem gradedReductionHom_surjective (φ : MonicIrreducibleF2) (N r : ℕ)
    (a : Fin r → ℕ) : Function.Surjective (gradedReductionHom φ N r a) := by
  classical
  intro A
  choose P hP using fun (i : Finset.Icc 1 N) (idx₂ idx₁ : {idx : Fin r // a idx = i.1}) ↦
    Ideal.Quotient.mk_surjective (A i idx₂ idx₁)
  let f : Module.End (Polynomial (ZMod 2)) (GroupedComp φ N r a) :=
    { toFun := fun x i idx₂ ↦ ∑ idx₁ : {idx : Fin r // a idx = i.1}, P i idx₂ idx₁ • x i idx₁
      map_add' := fun x y ↦ by
        ext i idx₂
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i idx₂
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm c] }
  refine ⟨f, ?_⟩
  ext i idx₂ idx₁
  change toQuotField φ (Finset.mem_Icc.mp i.2).1
    (∑ idx₃ : {idx : Fin r // a idx = i.1},
      P i idx₂ idx₃ • singleBasis φ N r a i idx₁ i idx₃) = A i idx₂ idx₁
  simp only [singleBasis, Pi.single_eq_same]
  rw [Finset.sum_eq_single idx₁]
  · simp only [Pi.single_eq_same]
    have h1 : P i idx₂ idx₁ • (1 : PrimQuot φ i.1) = Ideal.Quotient.mk _ (P i idx₂ idx₁) := by
      change Ideal.Quotient.mk _ (P i idx₂ idx₁ * 1) = Ideal.Quotient.mk _ (P i idx₂ idx₁)
      rw [mul_one]
    rw [h1, toQuotField_mk, hP]
  · intro idx₃ _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact absurd (Finset.mem_univ idx₁) h

private theorem isUnit_iff_isUnit_gradedReductionHom (φ : MonicIrreducibleF2) (N r : ℕ)
    (a : Fin r → ℕ) (f : Module.End (Polynomial (ZMod 2)) (GroupedComp φ N r a)) :
    IsUnit f ↔ IsUnit (gradedReductionHom φ N r a f) := by
  classical
  constructor
  · exact RingHom.isUnit_map (gradedReductionHom φ N r a)
  · intro hf
    have hfinI : ∀ i : Finset.Icc 1 N, Module.Finite (ZMod 2) (PrimQuot φ i.1) :=
      fun i ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ φ.ne_zero)
    have hfinM' : Module.Finite (ZMod 2) (GroupedComp φ N r a) := inferInstance
    have hfinM : Finite (GroupedComp φ N r a) := Module.finite_of_finite (ZMod 2)
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hpowN : (φ.1 ^ N) • x = 0 := by
        ext j idx
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x j idx)
        rw [Pi.smul_apply, Pi.smul_apply, ← hp]
        change Ideal.Quotient.mk _ (φ.1 ^ N * p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (pow_dvd_pow φ.1 (Finset.mem_Icc.mp j.2).2).trans (dvd_mul_right _ _)
      obtain ⟨y, hy0, hφy, hfy⟩ := exists_annihilated_nonzero φ.1 f N x hx0 hx hpowN
      let S := Finset.univ.filter fun j : Finset.Icc 1 N ↦ y j ≠ 0
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hy0
        ext j idx
        have hj : j ∉ S := h ▸ Finset.notMem_empty j
        dsimp only [S] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj]
        rfl
      obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S Subtype.val hSne
      have hyi : y i ≠ 0 := (Finset.mem_filter.mp hiS).2
      have hylt : ∀ j : Finset.Icc 1 N, j.1 < i.1 → y j = 0 := by
        intro j hjlt
        by_contra hynz
        exact hjlt.not_ge (himin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hynz⟩))
      choose p hp using fun (j : Finset.Icc 1 N) (idx : {idx : Fin r // a idx = j.1}) ↦
        Ideal.Quotient.mk_surjective (y j idx)
      have hdvd : ∀ j : Finset.Icc 1 N, ∀ idx : {idx : Fin r // a idx = j.1},
          φ.1 ^ (j.1 - 1) ∣ p j idx := by
        intro j idx
        refine pow_sub_one_dvd_of_mul_smul_eq_zero φ (Finset.mem_Icc.mp j.2).1 ?_
        rw [hp j idx]
        exact congrFun (congrFun hφy j) idx
      choose q hq using hdvd
      let z : GroupedComp φ N r a := fun j idx ↦
        if j = i then Ideal.Quotient.mk _ (q j idx)
        else if i.1 < j.1 then Ideal.Quotient.mk _ (φ.1 ^ (j.1 - i.1) * q j idx)
        else 0
      have hzy : (φ.1 ^ (i.1 - 1)) • z = y := by
        ext j idx
        rw [Pi.smul_apply, Pi.smul_apply, ← hp j idx]
        dsimp only [z]
        split_ifs with hji hlt
        · subst hji
          change Ideal.Quotient.mk _ (φ.1 ^ (j.1 - 1) * q j idx) = Ideal.Quotient.mk _ (p j idx)
          rw [← hq j idx]
        · change Ideal.Quotient.mk _ (φ.1 ^ (i.1 - 1) * (φ.1 ^ (j.1 - i.1) * q j idx)) =
            Ideal.Quotient.mk _ (p j idx)
          have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
          rw [← mul_assoc, ← pow_add, show i.1 - 1 + (j.1 - i.1) = j.1 - 1 by omega, ← hq j idx]
        · have hjlt : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hji (Subtype.ext h)
          rw [smul_zero, hp j idx, hylt j hjlt]
          rfl
      have hkill_hi : ∀ j : Finset.Icc 1 N, i.1 < j.1 → ∀ idx,
          toQuotField φ (Finset.mem_Icc.mp j.2).1 (z j idx) = 0 := by
        intro j hgt idx
        have hne : j ≠ i := fun h ↦ hgt.ne' (congrArg Subtype.val h)
        have hzj : z j idx = Ideal.Quotient.mk _ (φ.1 ^ (j.1 - i.1) * q j idx) := by
          dsimp only [z]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        rw [hzj, toQuotField_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        simpa only [pow_one] using
          (pow_dvd_pow φ.1 (Nat.sub_pos_of_lt hgt)).trans (dvd_mul_right _ _)
      let v : {idx : Fin r // a idx = i.1} → QuotField φ :=
        fun idx ↦ toQuotField φ (Finset.mem_Icc.mp i.2).1 (z i idx)
      have hv0 : v ≠ 0 := by
        intro hv
        apply hyi
        ext idx
        have hvidx : v idx = 0 := congrFun hv idx
        dsimp only [v, z] at hvidx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, toQuotField_mk,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hvidx
        rcases hvidx with ⟨s, hs⟩
        have hpi : p i idx = φ.1 ^ i.1 * s := by
          calc
            p i idx = φ.1 ^ (i.1 - 1) * q i idx := hq i idx
            _ = φ.1 ^ (i.1 - 1) * (φ.1 * s) := by rw [hs]
            _ = (φ.1 ^ (i.1 - 1) * φ.1) * s := by rw [mul_assoc]
            _ = φ.1 ^ i.1 * s := by
              rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp i.2).1]
        rw [← hp i idx, hpi]
        change Ideal.Quotient.mk _ (φ.1 ^ i.1 * s) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      have hmulVec : (gradedReductionHom φ N r a f i).mulVec v = 0 := by
        ext idx₂
        change (gradedReductionMatrix φ N r a f i).mulVec v idx₂ = 0
        rw [← toQuotField_eval_eq_mulVec φ N r a f i z hkill_hi idx₂]
        have hfz0 : (φ.1 ^ (i.1 - 1)) • (f z i idx₂) = 0 := by
          have hf0 := congrFun (congrFun (f.map_smul (φ.1 ^ (i.1 - 1)) z) i) idx₂
          rw [hzy, hfy, Pi.zero_apply, Pi.zero_apply] at hf0
          exact hf0.symm
        exact toQuotField_eq_zero_of_pow_smul_eq_zero φ
          (Nat.sub_lt (Finset.mem_Icc.mp i.2).1 Nat.one_pos) hfz0
      have hunit_i : IsUnit (gradedReductionHom φ N r a f i) := Pi.isUnit_iff.mp hf i
      exact hv0 (Matrix.mulVec_injective_of_isUnit hunit_i
        (hmulVec.trans (Matrix.mulVec_zero _).symm))
    exact (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))).isUnit

private theorem natCard_units_eq_of_surjective_isUnit_iff
    {E B : Type*} [Ring E] [Ring B]
    (Ψ : E →+* B) (hsurj : Function.Surjective Ψ)
    (hunit : ∀ f : E, IsUnit f ↔ IsUnit (Ψ f)) :
    Nat.card Eˣ * Nat.card B = Nat.card E * Nat.card Bˣ := by
  let uMap : Eˣ →* Bˣ := Units.map Ψ.toMonoidHom
  have hsurj_grp : Function.Surjective uMap := by
    intro b
    obtain ⟨f, hf⟩ := hsurj b.val
    have hfu : IsUnit f := (hunit f).mpr (hf ▸ b.isUnit)
    refine ⟨hfu.unit, Units.ext ?_⟩
    simpa [uMap] using hf
  have hkerEquiv : uMap.ker ≃ Ψ.toAddMonoidHom.ker :=
    { toFun := fun g ↦ ⟨g.1.val - 1, by
        change Ψ (g.1.val - 1) = 0
        have hg : Ψ g.1.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp g.2)
        rw [map_sub, map_one, hg, sub_self]⟩
      invFun := fun h ↦
        let hu : IsUnit (1 + h.1) := (hunit (1 + h.1)).mpr (by
          have hh : Ψ h.1 = 0 := h.2
          rw [map_add, map_one, hh, add_zero]
          exact isUnit_one)
        ⟨hu.unit, by
          rw [MonoidHom.mem_ker]
          ext1
          have hh : Ψ h.1 = 0 := h.2
          simp [uMap, map_add, hh]⟩
      left_inv := fun g ↦ by ext1; ext1; simp
      right_inv := fun h ↦ by ext1; simp }
  have hE : Nat.card Ψ.toAddMonoidHom.ker * Nat.card B = Nat.card E := by
    have h1 := AddSubgroup.card_mul_index Ψ.toAddMonoidHom.ker
    have h2 : Ψ.toAddMonoidHom.ker.index = Nat.card B := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective Ψ.toAddMonoidHom hsurj).toEquiv
    rw [h2] at h1
    exact h1
  have hE_units : Nat.card uMap.ker * Nat.card Bˣ = Nat.card Eˣ := by
    have h1 := Subgroup.card_mul_index uMap.ker
    have h2 : uMap.ker.index = Nat.card Bˣ := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective uMap hsurj_grp).toEquiv
    rw [h2] at h1
    exact h1
  have hker : Nat.card uMap.ker = Nat.card Ψ.toAddMonoidHom.ker :=
    Nat.card_congr hkerEquiv
  calc
    Nat.card Eˣ * Nat.card B
        = (Nat.card uMap.ker * Nat.card Bˣ) * Nat.card B := by rw [hE_units]
    _ = (Nat.card Ψ.toAddMonoidHom.ker * Nat.card B) * Nat.card Bˣ := by
        rw [hker, mul_right_comm]
    _ = Nat.card E * Nat.card Bˣ := by rw [hE]

private theorem natCard_quotField (φ : MonicIrreducibleF2) :
    Nat.card (QuotField φ) = 2 ^ φ.1.natDegree := by
  have hfin : Module.Finite (ZMod 2) (QuotField φ) :=
    moduleFinite_quotient_span_of_ne_zero φ.ne_zero
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := QuotField φ), Nat.card_zmod]
  congr 1
  have h := finrank_quotient_span_monic_pow φ 1
  rw [pow_one, mul_one] at h
  exact h

private theorem natCard_end_primaryComp_eq {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) :
    Nat.card (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1)) =
      2 ^ (φ.1.1.natDegree *
        ∑ i : Fin (Λ.sortedParts φ.1).length,
          ∑ j : Fin (Λ.sortedParts φ.1).length,
            min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j]) := by
  have hfin : Module.Finite (ZMod 2) (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1)) := by
    let r := (Λ.sortedParts φ.1).length
    have hfinij : ∀ i j : Fin r, Module.Finite (ZMod 2)
        (PrimQuot φ.1 (Λ.sortedParts φ.1)[i] →ₗ[Polynomial (ZMod 2)]
          PrimQuot φ.1 (Λ.sortedParts φ.1)[j]) :=
      fun _ _ ↦ moduleFinite_hom_primQuot φ.1 φ.1 _ _
    have hfinPi : ∀ i : Fin r, Module.Finite (ZMod 2)
        (∀ j : Fin r, PrimQuot φ.1 (Λ.sortedParts φ.1)[i] →ₗ[Polynomial (ZMod 2)]
          PrimQuot φ.1 (Λ.sortedParts φ.1)[j]) :=
      fun _ ↦ inferInstance
    let e := homPiEquiv (Polynomial (ZMod 2)) (ZMod 2)
      (fun i : Fin r ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[i])
      (fun j : Fin r ↦ PrimQuot φ.1 (Λ.sortedParts φ.1)[j])
    exact Module.Finite.equiv e.symm
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_end_primaryComp]

private theorem primaryComp_equiv_grouped {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) :
    Nonempty
      (PrimaryComp Λ φ.1 ≃ₗ[Polynomial (ZMod 2)]
        GroupedComp φ.1 n (Λ.sortedParts φ.1).length (fun idx ↦ (Λ.sortedParts φ.1)[idx])) := by
  let r := (Λ.sortedParts φ.1).length
  let a : Fin r → ℕ := fun idx ↦ (Λ.sortedParts φ.1)[idx]
  have ha_mem : ∀ idx : Fin r, a idx ∈ Finset.Icc 1 n := by
    intro idx
    refine mem_Icc_of_mem_parts Λ φ ?_
    rw [← Λ.ofList_sortedParts φ.1, Multiset.mem_coe]
    exact List.getElem_mem _
  let f : Fin r → Finset.Icc 1 n := fun idx ↦ ⟨a idx, ha_mem idx⟩
  let eIdx : (Σ i : Finset.Icc 1 n, {idx : Fin r // a idx = i.1}) ≃ Fin r :=
    (Equiv.sigmaCongrRight fun _ ↦
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff.symm).trans
      (Equiv.sigmaFiberEquiv f)
  let e1 : PrimaryComp Λ φ.1 ≃ₗ[Polynomial (ZMod 2)]
      ∀ p : (Σ i : Finset.Icc 1 n, {idx : Fin r // a idx = i.1}), PrimQuot φ.1 (a (eIdx p)) :=
    (LinearEquiv.piCongrLeft (Polynomial (ZMod 2))
      (fun idx : Fin r ↦ PrimQuot φ.1 (a idx)) eIdx).symm
  let e2 : (∀ p : (Σ i : Finset.Icc 1 n, {idx : Fin r // a idx = i.1}),
        PrimQuot φ.1 (a (eIdx p))) ≃ₗ[Polynomial (ZMod 2)]
      ∀ i : Finset.Icc 1 n, ∀ idx : {idx : Fin r // a idx = i.1},
        PrimQuot φ.1 (a (eIdx ⟨i, idx⟩)) :=
    LinearEquiv.piCurry (Polynomial (ZMod 2))
      fun i idx ↦ PrimQuot φ.1 (a (eIdx ⟨i, idx⟩))
  let e3 : (∀ i : Finset.Icc 1 n, ∀ idx : {idx : Fin r // a idx = i.1},
        PrimQuot φ.1 (a (eIdx ⟨i, idx⟩))) ≃ₗ[Polynomial (ZMod 2)]
      GroupedComp φ.1 n r a :=
    LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun idx ↦
      Submodule.quotEquivOfEq _ _ (congrArg (fun k ↦
        Ideal.span ({φ.1.1 ^ k} : Set (Polynomial (ZMod 2)))) idx.2)
  exact ⟨(e1.trans e2).trans e3⟩

private theorem card_filter_list_eq_count : ∀ (L : List ℕ) (x : ℕ),
    (Finset.univ.filter fun idx : Fin L.length ↦ L[idx] = x).card = L.count x
  | [], _ => by simp
  | a :: L, x => by
    rw [Finset.card_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have ih := card_filter_list_eq_count L x
    simp only [Fin.getElem_fin] at ih
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.count_cons, beq_iff_eq, ← Finset.card_filter, ih]
    by_cases hax : a = x <;> simp [hax, add_comm]

private theorem card_fiber_eq_partMultiplicity {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) (i : Finset.Icc 1 n) :
    Fintype.card {idx : Fin (Λ.sortedParts φ.1).length // (Λ.sortedParts φ.1)[idx] = i.1} =
      partMultiplicity Λ φ.1 i.1 := by
  classical
  rw [Fintype.card_subtype, partMultiplicity_def, ← Λ.ofList_sortedParts φ.1, Multiset.coe_count]
  exact card_filter_list_eq_count (Λ.sortedParts φ.1) i.1

private theorem natCard_aut_primaryComp_eq {n : ℕ} (Λ : RationalCanonicalType n)
    (φ : Λ.partSize.support) :
    (Nat.card (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1))ˣ : ℝ) =
      (2 : ℝ) ^ (φ.1.1.natDegree *
          ∑ i : Fin (Λ.sortedParts φ.1).length,
            ∑ j : Fin (Λ.sortedParts φ.1).length,
              min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j]) *
        ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 (partMultiplicity Λ φ.1 i),
          (1 - (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ))) := by
  classical
  rcases primaryComp_equiv_grouped Λ φ with ⟨eComp⟩
  let r := (Λ.sortedParts φ.1).length
  let a : Fin r → ℕ := fun idx ↦ (Λ.sortedParts φ.1)[idx]
  let M' := GroupedComp φ.1 n r a
  let E := Module.End (Polynomial (ZMod 2)) M'
  let K := QuotField φ.1
  have hmax : (Ideal.span ({φ.1.1} : Set (Polynomial (ZMod 2)))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible φ.1.irreducible
  let _instFieldK : Field K := Ideal.Quotient.field _
  have hfinK' : Module.Finite (ZMod 2) K :=
    moduleFinite_quotient_span_of_ne_zero φ.1.ne_zero
  have hfinK : Finite K := Module.finite_of_finite (ZMod 2)
  let _instFintypeK : Fintype K := Fintype.ofFinite K
  let B := ∀ i : Finset.Icc 1 n,
    Matrix {idx : Fin r // a idx = i.1} {idx : Fin r // a idx = i.1} K
  have hfinI : ∀ i : Finset.Icc 1 n, Module.Finite (ZMod 2) (PrimQuot φ.1 i.1) :=
    fun i ↦ moduleFinite_quotient_span_of_ne_zero (pow_ne_zero _ φ.1.ne_zero)
  have hfinM' : Module.Finite (ZMod 2) M' := inferInstance
  have hfinM : Finite M' := Module.finite_of_finite (ZMod 2)
  have hfinE : Finite E := Finite.of_injective _ DFunLike.coe_injective
  have hfinB : Finite B := inferInstance
  have hEndRing : Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1) ≃+* E :=
    LinearEquiv.conjRingEquiv eComp
  have hAutEquiv : (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1))ˣ ≃* Eˣ :=
    Units.mapEquiv hEndRing.toMulEquiv
  have hcard_rel := natCard_units_eq_of_surjective_isUnit_iff
    (gradedReductionHom φ.1 n r a)
    (gradedReductionHom_surjective φ.1 n r a)
    (fun f ↦ by simpa using isUnit_iff_isUnit_gradedReductionHom φ.1 n r a f)
  have hcardE_units : Nat.card (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1))ˣ =
      Nat.card Eˣ :=
    Nat.card_congr hAutEquiv.toEquiv
  have hcardE : Nat.card E =
      2 ^ (φ.1.1.natDegree * ∑ i : Fin r, ∑ j : Fin r, min (a i) (a j)) := by
    rw [← Nat.card_congr hEndRing.toEquiv]
    exact natCard_end_primaryComp_eq Λ φ
  let m : Finset.Icc 1 n → ℕ := fun i ↦ partMultiplicity Λ φ.1 i.1
  let q : ℕ := 2 ^ φ.1.1.natDegree
  have hq : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_quotField φ.1
  have hq_nat : Nat.card K = q := by rw [Nat.card_eq_fintype_card, hq]
  have hcardB : Nat.card B = ∏ i : Finset.Icc 1 n, q ^ (m i * m i) := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.card_matrix, hq_nat, Nat.card_eq_fintype_card, card_fiber_eq_partMultiplicity]
  have hcardB_units : Nat.card Bˣ =
      ∏ i : Finset.Icc 1 n, ∏ j : Fin (m i), (q ^ m i - q ^ j.val) := by
    rw [Nat.card_congr (MulEquiv.piUnits (M := fun i : Finset.Icc 1 n ↦
      Matrix {idx : Fin r // a idx = i.1} {idx : Fin r // a idx = i.1} K)).toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let eFin : {idx : Fin r // a idx = i.1} ≃ Fin (m i) :=
      (Fintype.equivFin _).trans (finCongr (card_fiber_eq_partMultiplicity Λ φ i))
    let eGL : GL {idx : Fin r // a idx = i.1} K ≃* GL (Fin (m i)) K :=
      Units.mapEquiv (Matrix.reindexAlgEquiv K K eFin).toRingEquiv.toMulEquiv
    rw [Nat.card_congr eGL.toEquiv, Matrix.card_GL_field (m i), hq]
  rw [hcardE_units]
  have hrelR : (Nat.card Eˣ : ℝ) * (Nat.card B : ℝ) = (Nat.card E : ℝ) * (Nat.card Bˣ : ℝ) := by
    exact_mod_cast hcard_rel
  have hBpos : (0 : ℝ) < (Nat.card B : ℝ) := by
    rw [hcardB]
    push_cast
    exact Finset.prod_pos fun i _ ↦ pow_pos (by positivity) _
  have hdiv : (Nat.card Eˣ : ℝ) = (Nat.card E : ℝ) * ((Nat.card Bˣ : ℝ) / (Nat.card B : ℝ)) := by
    rw [← mul_div_assoc, eq_div_iff hBpos.ne']
    linarith [hrelR]
  rw [hdiv, hcardE, hcardB, hcardB_units]
  push_cast
  have hprod_div :
      (∏ i : Finset.Icc 1 n, ∏ j : Fin (m i), ((q ^ m i - q ^ j.val : ℕ) : ℝ)) /
        (∏ i : Finset.Icc 1 n, (q : ℝ) ^ (m i * m i)) =
      ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 (partMultiplicity Λ φ.1 i),
        (1 - (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ))) := by
    rw [← Finset.prod_div_distrib]
    have hattach := Finset.prod_attach (Finset.Icc 1 n) fun i ↦
      ∏ j ∈ Finset.Icc 1 (partMultiplicity Λ φ.1 i),
        (1 - (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ)))
    rw [← Finset.univ_eq_attach] at hattach
    rw [← hattach]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow_prod : (q : ℝ) ^ (m i * m i) = ∏ _j : Fin (m i), (q : ℝ) ^ m i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hpow_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_bij (fun j _ ↦ m i - j.val)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt j.2, Nat.sub_le _ _⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨m i - k, by
        have hk' := Finset.mem_Icc.mp hk
        change 1 ≤ k ∧ k ≤ m i at hk'
        omega⟩, Finset.mem_univ _, by
        have hk' := Finset.mem_Icc.mp hk
        change 1 ≤ k ∧ k ≤ m i at hk'
        dsimp only
        omega⟩)
      (fun j _ ↦ ?_)
    have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
    have hle : q ^ j.val ≤ q ^ m i := Nat.pow_le_pow_right hq_pos j.2.le
    rw [Nat.cast_sub hle]
    push_cast
    have hq_ne : (q : ℝ) ^ m i ≠ 0 := pow_ne_zero _ (by positivity)
    rw [sub_div, div_self hq_ne]
    congr 1
    dsimp only [q]
    push_cast
    rw [← pow_mul, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
    congr 1
    have hj_le : j.val ≤ m i := j.2.le
    rw [Nat.cast_sub hj_le]
    push_cast
    ring
  rw [hprod_div]
  rfl

/-- Exact order formula for the `GL_n(𝔽₂)`-centralizer of a matrix `T ∈ M_n(𝔽₂)` of rational
canonical type `Λ`, under standard Lean axioms. -/
theorem natCard_glCentralizer_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    (Nat.card (glCentralizer T) : ℝ) =
      (2 : ℝ) ^ centralizerDim Λ * glCentralizerOrderFactor Λ := by
  classical
  rcases hasRationalCanonicalType_iff.mp hT with ⟨e⟩
  let eGL : glCentralizer T ≃*
      ∀ φ : Λ.partSize.support,
        (Module.End (Polynomial (ZMod 2)) (PrimaryComp Λ φ.1))ˣ :=
    ((glCentralizerEquivAut T).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (Polynomial (ZMod 2)) _).symm.trans
        (LinearMap.GeneralLinearGroup.congrLinearEquiv e))).trans
      ((Units.mapEquiv (endRationalCanonicalModelRingEquiv Λ).toMulEquiv).trans
        MulEquiv.piUnits)
  rw [Nat.card_congr eGL.toEquiv, Nat.card_pi]
  push_cast
  simp_rw [natCard_aut_primaryComp_eq, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum Finset.univ, Finset.univ_eq_attach]
  have hsum : (∑ φ ∈ Λ.partSize.support.attach,
      φ.1.1.natDegree * ∑ i : Fin (Λ.sortedParts φ.1).length,
        ∑ j : Fin (Λ.sortedParts φ.1).length,
          min (Λ.sortedParts φ.1)[i] (Λ.sortedParts φ.1)[j]) = centralizerDim Λ := by
    rw [← Finset.univ_eq_attach]
    exact (centralizerDim_eq_sum_min Λ).symm
  rw [hsum, glCentralizerOrderFactor_def]
  congr 1

/-- Exponential lower bound `|C_{GL_n}(T)| ≥ 2^{c(Λ) - n}` for a matrix `T ∈ M_n(𝔽₂)` of
rational canonical type `Λ`, under standard Lean axioms. -/
theorem two_zpow_sub_le_natCard_glCentralizer {n : ℕ} {T : Matrix (Fin n) (Fin n) (ZMod 2)}
    {Λ : RationalCanonicalType n} (hT : HasRationalCanonicalType T Λ) :
    (2 : ℝ) ^ ((centralizerDim Λ : ℤ) - (n : ℤ)) ≤ (Nat.card (glCentralizer T) : ℝ) := by
  rw [natCard_glCentralizer_eq hT]
  have hfactor : (1 / 2 : ℝ) ^ (totalBlockCount Λ) ≤ glCentralizerOrderFactor Λ := by
    rw [glCentralizerOrderFactor_def, totalBlockCount_eq_sum_partMultiplicity,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun φ _ ↦ ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hcard : partMultiplicity Λ φ.1 i = (Finset.Icc 1 (partMultiplicity Λ φ.1 i)).card := by
      simp
    conv_lhs => rw [hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hd1 : 1 ≤ φ.1.1.natDegree := φ.1.natDegree_pos
    have hmul1 : 1 ≤ j * φ.1.1.natDegree := Nat.mul_pos hj1 hd1
    have hexp : -((j * φ.1.1.natDegree : ℕ) : ℤ) ≤ -1 := by omega
    have hzpow : (2 : ℝ) ^ (-((j * φ.1.1.natDegree : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    have hhalf : (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) := by norm_num
    have hle := hzpow.trans_eq hhalf
    linarith
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (totalBlockCount Λ) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (totalBlockCount_le Λ)
  have hmain : (2 : ℝ) ^ ((centralizerDim Λ : ℤ) - (n : ℤ)) =
      (2 : ℝ) ^ centralizerDim Λ * (1 / 2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  rw [hmain]
  exact mul_le_mul_of_nonneg_left (hpow_le.trans hfactor) (by positivity)

end Papers.arxiv_2607_15294
