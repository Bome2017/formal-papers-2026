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

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2607_15294.RationalCanonicalTypes
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Enumeration and Euler Product of Rational Canonical Types over `𝔽₂`

This module enumerates rational canonical types of size `n` over `𝔽₂`, identifies them with
`GL_n(𝔽₂)`-similarity classes in `M_n(𝔽₂)`, proves their Euler product generating function
identity, and establishes the exponential upper bound `k_n ≤ exp(8 / 3) * 4 ^ n` under standard
Lean axioms (`arXiv:2607.15294`):

* Finiteness instance `instFintypeRationalCanonicalType` and type count `rationalCanonicalTypeCount`
  (`k_n`).
* Similarity equivalence `glSimilaritySetoid` and bijection
  `card_similarityClasses_eq_rationalCanonicalTypeCount`.
* Convergence and exponential asymptotics: `summable_rationalCanonicalTypeCount_mul_pow`,
  `rationalCanonicalTypeCount_le_exp_mul_four_pow`, `isBigO_rationalCanonicalTypeCount`, and
  `isBigO_rationalCanonicalTypeCount_two_pow`.
* Euler product identities: `multipliable_eulerProduct_irred`,
  `tsum_rationalCanonicalTypeCount_eq_tprod_irred`, and
  `tsum_rationalCanonicalTypeCount_eq_tprod_deg`.

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Subsection 5.4 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open Polynomial
open scoped Matrix

/-! ## Fintype instance and similarity classes for rational canonical types -/

private noncomputable def allowedPolyFinset (n : ℕ) : Finset (Polynomial (ZMod 2)) :=
  (Finset.Icc 1 n).biUnion (Polynomial.monicIrreduciblesFinset (ZMod 2))

private theorem mem_allowedPolyFinset_iff {n : ℕ} {f : Polynomial (ZMod 2)} :
    f ∈ allowedPolyFinset n ↔ f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ n := by
  simp only [allowedPolyFinset, Finset.mem_biUnion, Finset.mem_Icc,
    Polynomial.mem_monicIrreduciblesFinset]
  constructor
  · rintro ⟨d, ⟨hd1, hdn⟩, hmon, hirr, rfl⟩
    exact ⟨hmon, hirr, hd1, hdn⟩
  · rintro ⟨hmon, hirr, hd1, hdn⟩
    exact ⟨f.natDegree, ⟨hd1, hdn⟩, hmon, hirr, rfl⟩

private theorem deg_le_of_mem_partSize_support {n : ℕ} (Λ : RationalCanonicalType n)
    {φ : MonicIrreducibleF2} (hφ : φ ∈ Λ.partSize.support) :
    φ.1.natDegree ≤ n := by
  have hpos : 1 ≤ Λ.partSize φ := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hφ).bot_lt
  calc
    φ.1.natDegree = φ.1.natDegree * 1 := (mul_one _).symm
    _ ≤ φ.1.natDegree * Λ.partSize φ := Nat.mul_le_mul_left _ hpos
    _ ≤ ∑ ψ ∈ Λ.partSize.support, ψ.1.natDegree * Λ.partSize ψ :=
      Finset.single_le_sum (f := fun ψ ↦ ψ.1.natDegree * Λ.partSize ψ)
        (fun _ _ ↦ Nat.zero_le _) hφ
    _ = n := by rw [← Finsupp.sum]; exact Λ.sum_deg_mul_size

private theorem partSize_le {n : ℕ} (Λ : RationalCanonicalType n) (φ : MonicIrreducibleF2) :
    Λ.partSize φ ≤ n := by
  by_cases hφ : φ ∈ Λ.partSize.support
  · calc
      Λ.partSize φ = 1 * Λ.partSize φ := (one_mul _).symm
      _ ≤ φ.1.natDegree * Λ.partSize φ := Nat.mul_le_mul_right _ φ.natDegree_pos
      _ ≤ ∑ ψ ∈ Λ.partSize.support, ψ.1.natDegree * Λ.partSize ψ :=
        Finset.single_le_sum (f := fun ψ ↦ ψ.1.natDegree * Λ.partSize ψ)
          (fun _ _ ↦ Nat.zero_le _) hφ
      _ = n := by rw [← Finsupp.sum]; exact Λ.sum_deg_mul_size
  · rw [Finsupp.notMem_support_iff.mp hφ]
    exact Nat.zero_le n

private noncomputable def toTypeCode {n : ℕ} (Λ : RationalCanonicalType n)
    (f : allowedPolyFinset n) : Σ m : Fin (n + 1), Nat.Partition m.1 :=
  let hf := mem_allowedPolyFinset_iff.mp f.2
  let φ : MonicIrreducibleF2 := ⟨f.1, hf.1, hf.2.1⟩
  ⟨⟨Λ.partSize φ, Nat.lt_succ_of_le (partSize_le Λ φ)⟩, Λ.partition φ⟩

private theorem toTypeCode_injective {n : ℕ} :
    Function.Injective (toTypeCode (n := n)) := by
  intro Λ₁ Λ₂ hEq
  apply RationalCanonicalType.ext
  intro φ
  by_cases hdeg : φ.1.natDegree ≤ n
  · have hmem : φ.1 ∈ allowedPolyFinset n :=
      mem_allowedPolyFinset_iff.mpr ⟨φ.monic, φ.irreducible, φ.natDegree_pos, hdeg⟩
    exact congrArg (fun x : Σ m : Fin (n + 1), Nat.Partition m.1 ↦ x.2.parts)
      (congr_fun hEq ⟨φ.1, hmem⟩)
  · have h1 : φ ∉ Λ₁.partSize.support := fun h ↦ hdeg (deg_le_of_mem_partSize_support Λ₁ h)
    have h2 : φ ∉ Λ₂.partSize.support := fun h ↦ hdeg (deg_le_of_mem_partSize_support Λ₂ h)
    rw [Λ₁.parts_eq_zero_of_notMem_support h1, Λ₂.parts_eq_zero_of_notMem_support h2]

/-- There are only finitely many rational canonical types of size `n` over `𝔽₂`. -/
theorem finite_rationalCanonicalType (n : ℕ) : Finite (RationalCanonicalType n) := by
  classical
  exact Finite.of_injective (toTypeCode (n := n)) toTypeCode_injective

/-- Finite type instance for rational canonical types of size `n` over `𝔽₂`. -/
noncomputable instance instFintypeRationalCanonicalType (n : ℕ) :
    Fintype (RationalCanonicalType n) :=
  @Fintype.ofFinite (RationalCanonicalType n) (finite_rationalCanonicalType n)

/-- The number of rational canonical types of size `n` over `𝔽₂`. -/
noncomputable def rationalCanonicalTypeCount (n : ℕ) : ℕ :=
  Fintype.card (RationalCanonicalType n)

/-- Definitional unfolding of `rationalCanonicalTypeCount`. -/
theorem rationalCanonicalTypeCount_def (n : ℕ) :
    rationalCanonicalTypeCount n = Fintype.card (RationalCanonicalType n) := by
  rfl

/-- Similarity equivalence relation on `M_n(𝔽₂)` induced by conjugation by `GL_n(𝔽₂)`. -/
def glSimilaritySetoid (n : ℕ) : Setoid (Matrix (Fin n) (Fin n) (ZMod 2)) where
  r T₁ T₂ := ∃ g : GL (Fin n) (ZMod 2),
    (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T₁ * (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = T₂
  iseqv :=
    { refl := fun T ↦ ⟨1, by simp⟩
      symm := by
        rintro T₁ T₂ ⟨g, rfl⟩
        refine ⟨g⁻¹, ?_⟩
        simp [mul_assoc]
      trans := by
        rintro T₁ T₂ T₃ ⟨g, rfl⟩ ⟨h, rfl⟩
        refine ⟨g * h, ?_⟩
        simp [mul_assoc] }

/-- Definitional unfolding of `glSimilaritySetoid`. -/
theorem glSimilaritySetoid_def (n : ℕ) (T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (glSimilaritySetoid n).r T₁ T₂ =
      (∃ g : GL (Fin n) (ZMod 2),
        (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T₁ *
          (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = T₂) := by
  rfl

/-- Characterization of similarity in `glSimilaritySetoid`. -/
@[simp]
theorem glSimilaritySetoid_iff {n : ℕ} {T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)} :
    (glSimilaritySetoid n).r T₁ T₂ ↔
      ∃ g : GL (Fin n) (ZMod 2),
        (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) * T₁ *
          (↑g : Matrix (Fin n) (Fin n) (ZMod 2)) = T₂ := by
  rfl

private theorem rationalCanonicalTypeOf_eq_of_glSimilarity {n : ℕ}
    {T₁ T₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h : (glSimilaritySetoid n).r T₁ T₂) :
    rationalCanonicalTypeOf T₁ = rationalCanonicalTypeOf T₂ := by
  have hT₂ : HasRationalCanonicalType T₂ (rationalCanonicalTypeOf T₁) :=
    (hasRationalCanonicalType_iff_exists_gl_conj (rationalCanonicalTypeOf_spec T₁)).mpr
      (glSimilaritySetoid_iff.mp h)
  exact (rationalCanonicalTypeOf_eq_iff.mpr hT₂).symm

/-- Canonical bijection between `GL_n(𝔽₂)`-similarity classes in `M_n(𝔽₂)` and rational canonical
types of size `n` over `𝔽₂`. -/
noncomputable def similarityClassesEquiv (n : ℕ) :
    Quotient (glSimilaritySetoid n) ≃ RationalCanonicalType n :=
  Equiv.ofBijective
    (Quotient.lift rationalCanonicalTypeOf fun _ _ h ↦
      rationalCanonicalTypeOf_eq_of_glSimilarity h)
    ⟨by
      intro q₁ q₂ hEq
      induction q₁ using Quotient.inductionOn with | _ T₁ =>
      induction q₂ using Quotient.inductionOn with | _ T₂ =>
      apply Quotient.sound
      have hT₂ : HasRationalCanonicalType T₂ (rationalCanonicalTypeOf T₁) :=
        rationalCanonicalTypeOf_eq_iff.mp hEq.symm
      exact glSimilaritySetoid_iff.mpr
        ((hasRationalCanonicalType_iff_exists_gl_conj (rationalCanonicalTypeOf_spec T₁)).mp hT₂),
     by
      intro Λ
      rcases exists_matrix_hasRationalCanonicalType Λ with ⟨T, hT⟩
      exact ⟨Quotient.mk (glSimilaritySetoid n) T, rationalCanonicalTypeOf_eq_iff.mpr hT⟩⟩

/-- Evaluation of `similarityClassesEquiv` on a quotient class `⟦T⟧`. -/
@[simp]
theorem similarityClassesEquiv_mk (n : ℕ) (T : Matrix (Fin n) (Fin n) (ZMod 2)) :
    similarityClassesEquiv n (Quotient.mk (glSimilaritySetoid n) T) =
      rationalCanonicalTypeOf T := by
  rfl

/-- The number of `GL_n(𝔽₂)`-similarity classes in `M_n(𝔽₂)` equals
`rationalCanonicalTypeCount n`. -/
theorem card_similarityClasses_eq_rationalCanonicalTypeCount (n : ℕ) :
    Nat.card (Quotient (glSimilaritySetoid n)) = rationalCanonicalTypeCount n := by
  rw [Nat.card_congr (similarityClassesEquiv n), Nat.card_eq_fintype_card,
    rationalCanonicalTypeCount_def]

/-! ## Bijection with finitely supported multiplicity maps -/

private def irredPairWeight (p : MonicIrreducibleF2 × ℕ+) : ℕ :=
  p.1.1.natDegree * (p.2 : ℕ)

private theorem irredPairWeight_pos (p : MonicIrreducibleF2 × ℕ+) :
    0 < irredPairWeight p :=
  Nat.mul_pos p.1.natDegree_pos p.2.pos

private def codeWeight (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ) : ℕ :=
  c.sum fun p k ↦ k * irredPairWeight p

private def pnatIcc (n : ℕ) : Finset ℕ+ :=
  (Finset.range n).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

private theorem mem_pnatIcc_iff {n : ℕ} {j : ℕ+} :
    j ∈ pnatIcc n ↔ (j : ℕ) ≤ n := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [Nat.succPNat_coe] using hk
  · intro hj
    refine ⟨j.natPred, ?_, PNat.succPNat_natPred j⟩
    have hpred : j.natPred + 1 = (j : ℕ) := by
      simp
    omega

private noncomputable def typeSupportFinset {n : ℕ} (Λ : RationalCanonicalType n) :
    Finset (MonicIrreducibleF2 × ℕ+) :=
  Λ.partSize.support ×ˢ pnatIcc n

private noncomputable def typeToCode {n : ℕ} (Λ : RationalCanonicalType n) :
    (MonicIrreducibleF2 × ℕ+) →₀ ℕ :=
  Finsupp.onFinset (typeSupportFinset Λ)
    (fun p ↦ (Λ.partition p.1).parts.count (p.2 : ℕ))
    fun p hp ↦ by
      have hmem : (p.2 : ℕ) ∈ (Λ.partition p.1).parts := Multiset.count_ne_zero.mp hp
      have hle_size : (p.2 : ℕ) ≤ Λ.partSize p.1 := by
        rw [← (Λ.partition p.1).parts_sum]
        exact Multiset.le_sum_of_mem hmem
      have hsupp : p.1 ∈ Λ.partSize.support :=
        Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (p.2.pos.trans_le hle_size))
      exact Finset.mem_product.mpr
        ⟨hsupp, mem_pnatIcc_iff.mpr (hle_size.trans (partSize_le Λ p.1))⟩

@[simp]
private theorem typeToCode_apply {n : ℕ} (Λ : RationalCanonicalType n)
    (p : MonicIrreducibleF2 × ℕ+) :
    typeToCode Λ p = (Λ.partition p.1).parts.count (p.2 : ℕ) :=
  rfl

private theorem codeWeight_typeToCode {n : ℕ} (Λ : RationalCanonicalType n) :
    codeWeight (typeToCode Λ) = n := by
  have hsub : (typeToCode Λ).support ⊆ typeSupportFinset Λ := Finsupp.support_onFinset_subset
  rw [codeWeight, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ by simp)]
  simp only [typeSupportFinset, Finset.sum_product, typeToCode_apply, irredPairWeight]
  have hφ : ∀ φ ∈ Λ.partSize.support,
      ∑ j ∈ pnatIcc n, (Λ.partition φ).parts.count (j : ℕ) * (φ.1.natDegree * (j : ℕ)) =
        φ.1.natDegree * Λ.partSize φ := by
    intro φ _
    have hpull :
        ∑ j ∈ pnatIcc n, (Λ.partition φ).parts.count (j : ℕ) * (φ.1.natDegree * (j : ℕ)) =
          φ.1.natDegree * ∑ j ∈ pnatIcc n, (Λ.partition φ).parts.count (j : ℕ) * (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]
    congr 1
    let toNat : ℕ+ ↪ ℕ := ⟨PNat.val, PNat.coe_injective⟩
    have hmap : ∑ j ∈ pnatIcc n, (Λ.partition φ).parts.count (j : ℕ) * (j : ℕ) =
        ∑ m ∈ (pnatIcc n).map toNat, (Λ.partition φ).parts.count m * m := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    conv_rhs => rw [← (Λ.partition φ).parts_sum, Finset.sum_multiset_count]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      rw [Multiset.mem_toFinset] at hm
      have hm_pos : 0 < m := (Λ.partition φ).parts_pos hm
      have hm_le : m ≤ n := by
        have h1 : m ≤ (Λ.partition φ).parts.sum := Multiset.le_sum_of_mem hm
        rw [(Λ.partition φ).parts_sum] at h1
        exact h1.trans (partSize_le Λ φ)
      rw [Finset.mem_map]
      exact ⟨⟨m, hm_pos⟩, mem_pnatIcc_iff.mpr hm_le, rfl⟩
    · intro m _ hmNot
      rw [Multiset.mem_toFinset] at hmNot
      simp [Multiset.count_eq_zero.mpr hmNot]
  rw [Finset.sum_congr rfl hφ]
  exact Λ.sum_deg_mul_size

private noncomputable def codeFiberPNat (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ)
    (φ : MonicIrreducibleF2) : Finset ℕ+ :=
  by
    classical
    exact (c.support.filter fun p ↦ p.1 = φ).image Prod.snd

private noncomputable def partsOfCode (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ)
    (φ : MonicIrreducibleF2) : Multiset ℕ :=
  ∑ j ∈ codeFiberPNat c φ, Multiset.replicate (c (φ, j)) (j : ℕ)

private theorem mem_partsOfCode_pos {c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ}
    {φ : MonicIrreducibleF2} {a : ℕ} (ha : a ∈ partsOfCode c φ) :
    0 < a := by
  classical
  have hgen : ∀ s : Finset ℕ+,
      a ∈ (∑ j ∈ s, Multiset.replicate (c (φ, j)) (j : ℕ)) → 0 < a := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Multiset.mem_add] at hs
      rcases hs with hs | hs
      · rw [Multiset.mem_replicate] at hs
        exact hs.2 ▸ j.pos
      · exact ih hs
  exact hgen (codeFiberPNat c φ) ha

private theorem count_partsOfCode_pnat (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ)
    (φ : MonicIrreducibleF2) (k : ℕ+) :
    (partsOfCode c φ).count (k : ℕ) = c (φ, k) := by
  classical
  have hsum : ∀ s : Finset ℕ+,
      (∑ j ∈ s, Multiset.replicate (c (φ, j)) (j : ℕ)).count (k : ℕ) =
        ∑ j ∈ s, if j = k then c (φ, j) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Multiset.count_add, Finset.sum_insert hj, ih]
      congr 1
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (PNat.coe_injective h)
        simp [hjk, Multiset.count_replicate, hne]
  dsimp only [partsOfCode]
  rw [hsum (codeFiberPNat c φ), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · symm
    rw [← Finsupp.notMem_support_iff]
    intro hsupp
    apply hk
    dsimp only [codeFiberPNat]
    exact Finset.mem_image.mpr ⟨(φ, k), Finset.mem_filter.mpr ⟨hsupp, rfl⟩, rfl⟩

private theorem sum_partsOfCode (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ)
    (φ : MonicIrreducibleF2) :
    (partsOfCode c φ).sum = ∑ j ∈ codeFiberPNat c φ, c (φ, j) * (j : ℕ) := by
  classical
  dsimp only [partsOfCode]
  induction codeFiberPNat c φ using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Multiset.sum_add, Finset.sum_insert hj, ih,
      Multiset.sum_replicate, smul_eq_mul]

private noncomputable def codeToType (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ) :
    RationalCanonicalType (codeWeight c) := by
  classical
  let partSize : MonicIrreducibleF2 →₀ ℕ :=
    Finsupp.onFinset (c.support.image Prod.fst) (fun φ ↦ (partsOfCode c φ).sum)
      fun φ hne ↦ by
        rw [sum_partsOfCode] at hne
        have hne_fib : (codeFiberPNat c φ).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hne
          rw [hempty, Finset.sum_empty]
        rcases hne_fib with ⟨j, hj⟩
        dsimp only [codeFiberPNat] at hj
        rcases Finset.mem_image.mp hj with ⟨p, hp, _⟩
        exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  refine
    { partSize := partSize
      partition := fun φ ↦ ⟨partsOfCode c φ, fun h ↦ mem_partsOfCode_pos h, rfl⟩
      sum_deg_mul_size := ?_ }
  have hsub : partSize.support ⊆ c.support.image Prod.fst := Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ by simp)]
  simp only [partSize, Finsupp.onFinset_apply, sum_partsOfCode]
  have hfib : ∀ φ ∈ c.support.image Prod.fst,
      φ.1.natDegree * ∑ j ∈ codeFiberPNat c φ, c (φ, j) * (j : ℕ) =
        ∑ p ∈ c.support with p.1 = φ, c p * irredPairWeight p := by
    intro φ _
    rw [Finset.mul_sum]
    dsimp only [codeFiberPNat]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 = φ := (Finset.mem_filter.mp hp).2
      rcases p with ⟨ψ, j⟩
      dsimp only at hp1 ⊢
      subst hp1
      dsimp only [irredPairWeight]
      ring
    · intro p hp q hq hEq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hEq
  rw [Finset.sum_congr rfl hfib,
    Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp)]
  rfl

private theorem codeToType_partition_parts (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ)
    (φ : MonicIrreducibleF2) :
    ((codeToType c).partition φ).parts = partsOfCode c φ :=
  rfl

private theorem sigma_type_eq {n₁ n₂ : ℕ} {Λ₁ : RationalCanonicalType n₁}
    {Λ₂ : RationalCanonicalType n₂} (hn : n₁ = n₂)
    (hparts : ∀ φ, (Λ₁.partition φ).parts = (Λ₂.partition φ).parts) :
    (⟨n₁, Λ₁⟩ : Σ n, RationalCanonicalType n) = ⟨n₂, Λ₂⟩ := by
  subst hn
  exact congrArg (Sigma.mk n₁) (RationalCanonicalType.ext hparts)

private noncomputable def sigmaTypeEquivCode :
    (Σ n : ℕ, RationalCanonicalType n) ≃ ((MonicIrreducibleF2 × ℕ+) →₀ ℕ) where
  toFun x := typeToCode x.2
  invFun c := ⟨codeWeight c, codeToType c⟩
  left_inv := by
    rintro ⟨n, Λ⟩
    refine sigma_type_eq (codeWeight_typeToCode Λ) fun φ ↦ ?_
    rw [codeToType_partition_parts]
    ext a
    rcases a with _ | m
    · have h1 : 0 ∉ partsOfCode (typeToCode Λ) φ :=
        fun h ↦ (Nat.lt_irrefl 0) (mem_partsOfCode_pos h)
      have h2 : 0 ∉ (Λ.partition φ).parts :=
        fun h ↦ (Nat.lt_irrefl 0) ((Λ.partition φ).parts_pos h)
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
    · have hsucc : (m.succPNat : ℕ) = m + 1 := Nat.succPNat_coe m
      rw [← hsucc, count_partsOfCode_pnat, typeToCode_apply]
  right_inv c := by
    ext ⟨φ, j⟩
    dsimp only
    rw [typeToCode_apply, codeToType_partition_parts, count_partsOfCode_pnat]

private noncomputable def finsetFunToCode (S : Finset (MonicIrreducibleF2 × ℕ+)) (g : S → ℕ) :
    (MonicIrreducibleF2 × ℕ+) →₀ ℕ := by
  classical
  exact Finsupp.onFinset S (fun p ↦ if h : p ∈ S then g ⟨p, h⟩ else 0) fun p hp ↦ by
    by_contra h
    simp [h] at hp

private theorem finsetFunToCode_injective (S : Finset (MonicIrreducibleF2 × ℕ+)) :
    Function.Injective (finsetFunToCode S) := by
  intro g₁ g₂ hEq
  funext p
  have h := DFunLike.congr_fun hEq p.1
  simpa [finsetFunToCode, p.2] using h

private theorem codeWeight_finsetFunToCode (S : Finset (MonicIrreducibleF2 × ℕ+))
    (g : S → ℕ) :
    codeWeight (finsetFunToCode S g) = ∑ p : S, g p * irredPairWeight p.1 := by
  have hsub : (finsetFunToCode S g).support ⊆ S := Finsupp.support_onFinset_subset
  rw [codeWeight, Finsupp.sum_of_support_subset _ hsub (fun p k ↦ k * irredPairWeight p)
    (fun _ _ ↦ zero_mul _)]
  rw [← Finset.sum_attach S fun p ↦ finsetFunToCode S g p * irredPairWeight p,
    ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [finsetFunToCode, p.2]

private noncomputable def truncPairFinset (N : ℕ) : Finset (MonicIrreducibleF2 × ℕ+) :=
  (allowedPolyFinset N).attach.biUnion fun f ↦
    (pnatIcc N).image fun j ↦
      (⟨f.1, (mem_allowedPolyFinset_iff.mp f.2).1, (mem_allowedPolyFinset_iff.mp f.2).2.1⟩, j)

private theorem typeToCode_support_subset_trunc {n N : ℕ} (Λ : RationalCanonicalType n)
    (hn : n ≤ N) :
    (typeToCode Λ).support ⊆ truncPairFinset N := by
  intro ⟨φ, j⟩ hp
  have hne : typeToCode Λ (φ, j) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hle : irredPairWeight (φ, j) ≤ codeWeight (typeToCode Λ) := by
    have hc : 1 ≤ typeToCode Λ (φ, j) := Nat.succ_le_of_lt hne.bot_lt
    calc
      irredPairWeight (φ, j) = 1 * irredPairWeight (φ, j) := (one_mul _).symm
      _ ≤ typeToCode Λ (φ, j) * irredPairWeight (φ, j) := Nat.mul_le_mul_right _ hc
      _ ≤ ∑ p ∈ (typeToCode Λ).support, typeToCode Λ p * irredPairWeight p :=
        Finset.single_le_sum (f := fun p ↦ typeToCode Λ p * irredPairWeight p)
          (fun _ _ ↦ Nat.zero_le _) hp
      _ = codeWeight (typeToCode Λ) := rfl
  rw [codeWeight_typeToCode] at hle
  have hdeg_le : φ.1.natDegree ≤ N := by
    calc
      φ.1.natDegree = φ.1.natDegree * 1 := (mul_one _).symm
      _ ≤ φ.1.natDegree * (j : ℕ) := Nat.mul_le_mul_left _ j.pos
      _ ≤ N := hle.trans hn
  have hj_le : (j : ℕ) ≤ N := by
    calc
      (j : ℕ) = 1 * (j : ℕ) := (one_mul _).symm
      _ ≤ φ.1.natDegree * (j : ℕ) := Nat.mul_le_mul_right _ φ.natDegree_pos
      _ ≤ N := hle.trans hn
  have hmemPoly : φ.1 ∈ allowedPolyFinset N :=
    mem_allowedPolyFinset_iff.mpr ⟨φ.monic, φ.irreducible, φ.natDegree_pos, hdeg_le⟩
  refine Finset.mem_biUnion.mpr ⟨⟨φ.1, hmemPoly⟩, Finset.mem_attach _ _, ?_⟩
  exact Finset.mem_image.mpr ⟨j, mem_pnatIcc_iff.mpr hj_le, rfl⟩

/-! ## Analytic bounds, summability, and Euler product identity -/

private theorem inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have hpos : 0 < 1 - t := by linarith
  have hmul : (1 + 2 * t) * (1 - t) = 1 + t * (1 - 2 * t) := by ring
  have hge : 1 ≤ (1 + 2 * t) * (1 - t) := by
    rw [hmul]
    nlinarith
  have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    exact hge
  exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * t))

private theorem sum_inv_four_pow_weight_le (S : Finset (MonicIrreducibleF2 × ℕ+)) :
    ∑ p ∈ S, (1 / 4 : ℝ) ^ irredPairWeight p ≤ 4 / 3 := by
  classical
  let D := S.sup fun p ↦ p.1.1.natDegree
  let J := S.sup fun p ↦ (p.2 : ℕ)
  let irreds := (Finset.Icc 1 D).biUnion (Polynomial.monicIrreduciblesFinset (ZMod 2))
  let jset := Finset.Icc 1 J
  let toPolyNat : MonicIrreducibleF2 × ℕ+ → Polynomial (ZMod 2) × ℕ :=
    fun p ↦ (p.1.1, (p.2 : ℕ))
  have hInj : Function.Injective toPolyNat := by
    intro p q hEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
      (PNat.coe_injective (congrArg Prod.snd hEq))
  have hSub : S.image toPolyNat ⊆ irreds ×ˢ jset := by
    rintro ⟨f, j⟩ hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hpS, hpEq⟩
    have hp1 : p.1.1 = f := congrArg Prod.fst hpEq
    have hp2 : (p.2 : ℕ) = j := congrArg Prod.snd hpEq
    have hD : f.natDegree ≤ D := hp1 ▸ Finset.le_sup (f := fun q ↦ q.1.1.natDegree) hpS
    have hJ : j ≤ J := hp2 ▸ Finset.le_sup (f := fun q ↦ (q.2 : ℕ)) hpS
    have hposD : 1 ≤ f.natDegree := hp1 ▸ p.1.natDegree_pos
    have hposJ : 1 ≤ j := hp2 ▸ p.2.pos
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hposJ, hJ⟩⟩
    refine Finset.mem_biUnion.mpr ⟨f.natDegree, Finset.mem_Icc.mpr ⟨hposD, hD⟩, ?_⟩
    rw [Polynomial.mem_monicIrreduciblesFinset]
    exact ⟨hp1 ▸ p.1.monic, hp1 ▸ p.1.irreducible, rfl⟩
  have hStep1 :
      ∑ p ∈ S, (1 / 4 : ℝ) ^ irredPairWeight p ≤
        ∑ q ∈ irreds ×ˢ jset, (1 / 4 : ℝ) ^ (q.1.natDegree * q.2) := by
    calc
      ∑ p ∈ S, (1 / 4 : ℝ) ^ irredPairWeight p =
          ∑ q ∈ S.image toPolyNat, (1 / 4 : ℝ) ^ (q.1.natDegree * q.2) := by
        rw [Finset.sum_image (fun p _ q _ h ↦ hInj h)]
        rfl
      _ ≤ ∑ q ∈ irreds ×ˢ jset, (1 / 4 : ℝ) ^ (q.1.natDegree * q.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ by positivity
  have hStep2 :
      ∑ q ∈ irreds ×ˢ jset, (1 / 4 : ℝ) ^ (q.1.natDegree * q.2) =
        ∑ d ∈ Finset.Icc 1 D,
          (Polynomial.monicIrreducibleCount (ZMod 2) d : ℝ) *
            ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) := by
    rw [Finset.sum_product]
    dsimp only [irreds]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hconst : ∀ f ∈ Polynomial.monicIrreduciblesFinset (ZMod 2) d,
          ∑ j ∈ jset, (1 / 4 : ℝ) ^ (f.natDegree * j) = ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) := by
        intro f hf
        rw [(Polynomial.mem_monicIrreduciblesFinset.mp hf).2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Polynomial.card_monicIrreduciblesFinset,
        nsmul_eq_mul]
    · intro d₁ _ d₂ _ hne
      exact Polynomial.disjoint_monicIrreduciblesFinset hne
  have hTerm : ∀ d ∈ Finset.Icc 1 D,
      (Polynomial.monicIrreducibleCount (ZMod 2) d : ℝ) * ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) ≤
        (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := by
    intro d hdMem
    have hd : 1 ≤ d := (Finset.mem_Icc.mp hdMem).1
    have hI : (Polynomial.monicIrreducibleCount (ZMod 2) d : ℝ) ≤ (2 : ℝ) ^ d := by
      have hmul := Polynomial.mul_monicIrreducibleCount_le_natCard_pow (K := ZMod 2) hd
      rw [Nat.card_zmod] at hmul
      have hle : Polynomial.monicIrreducibleCount (ZMod 2) d ≤ 2 ^ d :=
        (Nat.le_mul_of_pos_left _ hd).trans hmul
      exact_mod_cast hle
    have hJmap : jset = (Finset.range J).map ⟨(· + 1), Nat.succ_injective⟩ := by
      ext j
      simp only [jset, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hj1, hjJ⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    have hgeom :
        ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) ≤ (1 / 4 : ℝ) ^ d * (4 / 3 : ℝ) := by
      rw [hJmap, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hpow : ∀ k : ℕ, (1 / 4 : ℝ) ^ (d * (k + 1)) = (1 / 4 : ℝ) ^ d * ((1 / 4 : ℝ) ^ d) ^ k :=
        fun k ↦ by rw [mul_add, mul_one, pow_add, pow_mul, mul_comm ((1 / 4 : ℝ) ^ d)]
      simp_rw [hpow, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hr : (1 / 4 : ℝ) ^ d ≤ 1 / 4 :=
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          hd).trans_eq (pow_one (1 / 4 : ℝ))
      calc
        ∑ k ∈ Finset.range J, ((1 / 4 : ℝ) ^ d) ^ k ≤
            ∑ k ∈ Finset.range J, (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity) hr k
        _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
            (Finset.range J) (fun _ _ ↦ by positivity)
        _ = (1 - (1 / 4 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
        _ = 4 / 3 := by norm_num
    calc
      (Polynomial.monicIrreducibleCount (ZMod 2) d : ℝ) * ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) ≤
          (2 : ℝ) ^ d * ((1 / 4 : ℝ) ^ d * (4 / 3 : ℝ)) :=
        mul_le_mul hI hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (4 / 3 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ d := by rw [mul_pow]; ring
      _ = (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := by norm_num
  have hDmap : Finset.Icc 1 D = (Finset.range D).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hd1, hdD⟩
      exact ⟨d - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by omega⟩
  have hsum2 : ∑ d ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ d ≤ 1 := by
    rw [hDmap, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
    have h2 : ∑ k ∈ Finset.range D, (1 / (2 : ℝ)) ^ k ≤ 2 := sum_geometric_two_le D
    linarith
  calc
    ∑ p ∈ S, (1 / 4 : ℝ) ^ irredPairWeight p ≤
        ∑ d ∈ Finset.Icc 1 D,
          (Polynomial.monicIrreducibleCount (ZMod 2) d : ℝ) *
            ∑ j ∈ jset, (1 / 4 : ℝ) ^ (d * j) := hStep2 ▸ hStep1
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := Finset.sum_le_sum hTerm
    _ = (4 / 3 : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ d := by rw [Finset.mul_sum]
    _ ≤ (4 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum2 (by norm_num)
    _ = 4 / 3 := mul_one _

private theorem prod_inv_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (S : Finset (MonicIrreducibleF2 × ℕ+)) :
    ∏ p ∈ S, (1 - u ^ irredPairWeight p)⁻¹ ≤ Real.exp (8 / 3) := by
  have hfactor : ∀ p ∈ S,
      (1 - u ^ irredPairWeight p)⁻¹ ≤ Real.exp (2 * (1 / 4 : ℝ) ^ irredPairWeight p) := by
    intro p _
    have hle4 : u ^ irredPairWeight p ≤ (1 / 4 : ℝ) ^ irredPairWeight p :=
      pow_le_pow_left₀ hu0 hu1 _
    have h4_le : (1 / 4 : ℝ) ^ irredPairWeight p ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (irredPairWeight_pos p)).trans_eq (pow_one (1 / 4 : ℝ))
    have hsub_pos : 0 < 1 - (1 / 4 : ℝ) ^ irredPairWeight p := by linarith
    have hmono : (1 - u ^ irredPairWeight p)⁻¹ ≤ (1 - (1 / 4 : ℝ) ^ irredPairWeight p)⁻¹ :=
      inv_anti₀ hsub_pos (sub_le_sub_left hle4 1)
    exact hmono.trans (inv_one_sub_le_exp_two_mul (by positivity) (by linarith))
  have hnonneg : ∀ p ∈ S, 0 ≤ (1 - u ^ irredPairWeight p)⁻¹ := by
    intro p _
    have hu_lt1 : u < 1 := hu1.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    have hlt1 : u ^ irredPairWeight p < 1 :=
      ((pow_le_pow_of_le_one hu0 hu_lt1.le (irredPairWeight_pos p)).trans_eq (pow_one u)).trans_lt
        hu_lt1
    exact inv_nonneg.mpr (sub_nonneg.mpr hlt1.le)
  calc
    ∏ p ∈ S, (1 - u ^ irredPairWeight p)⁻¹ ≤
        ∏ p ∈ S, Real.exp (2 * (1 / 4 : ℝ) ^ irredPairWeight p) :=
      Finset.prod_le_prod₀ hnonneg hfactor
    _ = Real.exp (∑ p ∈ S, 2 * (1 / 4 : ℝ) ^ irredPairWeight p) := (Real.exp_sum _ _).symm
    _ = Real.exp (2 * ∑ p ∈ S, (1 / 4 : ℝ) ^ irredPairWeight p) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (2 * (4 / 3)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_inv_four_pow_weight_le S) (by norm_num))
    _ = Real.exp (8 / 3) := by norm_num

private theorem prod_inv_one_sub_eq_tsum_finset {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (S : Finset (MonicIrreducibleF2 × ℕ+)) :
    Summable (fun g : S → ℕ ↦ u ^ (∑ p : S, g p * irredPairWeight p.1)) ∧
      ∏ p ∈ S, (1 - u ^ irredPairWeight p)⁻¹ =
        ∑' g : S → ℕ, u ^ (∑ p : S, g p * irredPairWeight p.1) := by
  let f : S → ℕ → ℝ := fun p k ↦ u ^ (k * irredPairWeight p.1)
  have hf_eq : ∀ (p : S) (k : ℕ), f p k = (u ^ irredPairWeight p.1) ^ k := fun p k ↦ by
    dsimp only [f]
    rw [← pow_mul, mul_comm]
  have hp_lt : ∀ p : S, u ^ irredPairWeight p.1 < 1 := fun p ↦
    ((pow_le_pow_of_le_one hu0 hu1.le (irredPairWeight_pos p.1)).trans_eq (pow_one u)).trans_lt hu1
  have hsn : ∀ p : S, Summable fun k : ℕ ↦ ‖f p k‖ := by
    intro p
    have hsum : Summable (f p) := by
      have hf_fun : f p = fun k : ℕ ↦ (u ^ irredPairWeight p.1) ^ k := funext (hf_eq p)
      rw [hf_fun]
      exact summable_geometric_of_lt_one (pow_nonneg hu0 _) (hp_lt p)
    exact hsum.congr fun k ↦ (Real.norm_of_nonneg (pow_nonneg hu0 _)).symm
  have hprod_pow : ∀ g : S → ℕ,
      (∏ p : S, f p (g p)) = u ^ (∑ p : S, g p * irredPairWeight p.1) := fun g ↦ by
    simp only [f, ← Finset.prod_pow_eq_pow_sum]
  have hSumm : Summable (fun g : S → ℕ ↦ u ^ (∑ p : S, g p * irredPairWeight p.1)) := by
    simpa only [hprod_pow] using (TauCeti.summable_norm_prod_of_summable_norm hsn).of_norm
  refine ⟨hSumm, ?_⟩
  have hts : ∀ p : S, ∑' k : ℕ, f p k = (1 - u ^ irredPairWeight p.1)⁻¹ := fun p ↦ by
    have hf_fun : f p = fun k : ℕ ↦ (u ^ irredPairWeight p.1) ^ k := funext (hf_eq p)
    rw [hf_fun]
    exact tsum_geometric_of_lt_one (pow_nonneg hu0 _) (hp_lt p)
  have hmain := TauCeti.prod_tsum_of_summable_norm hsn
  simp_rw [hts, hprod_pow] at hmain
  rw [← Finset.prod_coe_sort S fun p ↦ (1 - u ^ irredPairWeight p)⁻¹]
  exact hmain

private noncomputable def truncCodeMap (N : ℕ)
    (x : Σ n : Fin (N + 1), RationalCanonicalType n.1) : truncPairFinset N → ℕ :=
  fun p ↦ typeToCode x.2 p.1

private theorem truncCodeMap_injective (N : ℕ) :
    Function.Injective (truncCodeMap N) := by
  rintro ⟨⟨m₁, hm₁⟩, Λ₁⟩ ⟨⟨m₂, hm₂⟩, Λ₂⟩ hEq
  have hsupp₁ : (typeToCode Λ₁).support ⊆ truncPairFinset N :=
    typeToCode_support_subset_trunc Λ₁ (Nat.le_of_lt_succ hm₁)
  have hsupp₂ : (typeToCode Λ₂).support ⊆ truncPairFinset N :=
    typeToCode_support_subset_trunc Λ₂ (Nat.le_of_lt_succ hm₂)
  have hcode : typeToCode Λ₁ = typeToCode Λ₂ := by
    ext p
    by_cases hp : p ∈ truncPairFinset N
    · exact congr_fun hEq ⟨p, hp⟩
    · have h1 : p ∉ (typeToCode Λ₁).support := fun h ↦ hp (hsupp₁ h)
      have h2 : p ∉ (typeToCode Λ₂).support := fun h ↦ hp (hsupp₂ h)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  have hsig : (⟨m₁, Λ₁⟩ : Σ n : ℕ, RationalCanonicalType n) = ⟨m₂, Λ₂⟩ :=
    sigmaTypeEquivCode.injective hcode
  exact Sigma.ext (Fin.ext (congrArg Sigma.fst hsig)) (Sigma.ext_iff.mp hsig).2

private theorem sum_truncCodeMap_mul_weight (N : ℕ)
    (x : Σ n : Fin (N + 1), RationalCanonicalType n.1) :
    (∑ p : truncPairFinset N, truncCodeMap N x p * irredPairWeight p.1) = x.1.1 := by
  have hsupp : (typeToCode x.2).support ⊆ truncPairFinset N :=
    typeToCode_support_subset_trunc x.2 (Nat.le_of_lt_succ x.1.isLt)
  have hsum₁ :
      (∑ p : truncPairFinset N, truncCodeMap N x p * irredPairWeight p.1) =
        ∑ p ∈ truncPairFinset N, typeToCode x.2 p * irredPairWeight p := by
    rw [← Finset.sum_attach (truncPairFinset N) fun p ↦ typeToCode x.2 p * irredPairWeight p,
      ← Finset.univ_eq_attach]
    rfl
  have hsum₂ : (typeToCode x.2).sum (fun p k ↦ k * irredPairWeight p) =
      ∑ p ∈ truncPairFinset N, typeToCode x.2 p * irredPairWeight p :=
    Finsupp.sum_of_support_subset (typeToCode x.2) hsupp (fun p k ↦ k * irredPairWeight p)
      (fun _ _ ↦ zero_mul _)
  exact hsum₁.trans (hsum₂.symm.trans (codeWeight_typeToCode x.2))

private theorem sum_range_count_mul_pow_le_prod {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (rationalCanonicalTypeCount n : ℝ) * u ^ n ≤
      ∏ p ∈ truncPairFinset N, (1 - u ^ irredPairWeight p)⁻¹ := by
  have hExp := prod_inv_one_sub_eq_tsum_finset hu0 hu1 (truncPairFinset N)
  rw [hExp.2]
  have hsum_eq :
      ∑ n ∈ Finset.range (N + 1), (rationalCanonicalTypeCount n : ℝ) * u ^ n =
        ∑ x : (Σ n : Fin (N + 1), RationalCanonicalType n.1), u ^ x.1.1 := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rationalCanonicalTypeCount_def]
  rw [hsum_eq]
  calc
    ∑ x : (Σ n : Fin (N + 1), RationalCanonicalType n.1), u ^ x.1.1 =
        ∑' x : (Σ n : Fin (N + 1), RationalCanonicalType n.1), u ^ x.1.1 :=
      (tsum_fintype _).symm
    _ ≤ ∑' g : truncPairFinset N → ℕ,
          u ^ (∑ p : truncPairFinset N, g p * irredPairWeight p.1) :=
      (hasSum_fintype _).summable.tsum_le_tsum_of_inj (truncCodeMap N)
        (truncCodeMap_injective N) (fun _ _ ↦ pow_nonneg hu0 _)
        (fun x ↦ by rw [sum_truncCodeMap_mul_weight N x]) hExp.1

/-- The generating series `∑ k_n u^n` of rational canonical type counts converges for all
`0 ≤ u ≤ 1 / 4`. -/
theorem summable_rationalCanonicalTypeCount_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Summable (fun n : ℕ ↦ (rationalCanonicalTypeCount n : ℝ) * u ^ n) := by
  refine summable_of_sum_range_le (c := Real.exp (8 / 3))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) fun N ↦ ?_
  calc
    ∑ n ∈ Finset.range N, (rationalCanonicalTypeCount n : ℝ) * u ^ n ≤
        ∑ n ∈ Finset.range (N + 1), (rationalCanonicalTypeCount n : ℝ) * u ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)
    _ ≤ ∏ p ∈ truncPairFinset N, (1 - u ^ irredPairWeight p)⁻¹ :=
      sum_range_count_mul_pow_le_prod hu0 (hu1.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)) N
    _ ≤ Real.exp (8 / 3) := prod_inv_one_sub_le_exp hu0 hu1 (truncPairFinset N)

/-- Explicit exponential upper bound `k_n ≤ exp(8 / 3) * 4^n` for the number of rational
canonical types (equivalently similarity classes) of size `n` over `𝔽₂`. -/
theorem rationalCanonicalTypeCount_le_exp_mul_four_pow (n : ℕ) :
    (rationalCanonicalTypeCount n : ℝ) ≤ Real.exp (8 / 3) * (4 : ℝ) ^ n := by
  have hu0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hu1 : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have hsingle : (rationalCanonicalTypeCount n : ℝ) * (1 / 4 : ℝ) ^ n ≤ Real.exp (8 / 3) := by
    calc
      (rationalCanonicalTypeCount n : ℝ) * (1 / 4 : ℝ) ^ n ≤
          ∑ m ∈ Finset.range (n + 1), (rationalCanonicalTypeCount m : ℝ) * (1 / 4 : ℝ) ^ m :=
        Finset.single_le_sum (f := fun m : ℕ ↦ (rationalCanonicalTypeCount m : ℝ) * (1 / 4 : ℝ) ^ m)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      _ ≤ ∏ p ∈ truncPairFinset n, (1 - (1 / 4 : ℝ) ^ irredPairWeight p)⁻¹ :=
        sum_range_count_mul_pow_le_prod hu0 (by norm_num) n
      _ ≤ Real.exp (8 / 3) := prod_inv_one_sub_le_exp hu0 hu1 (truncPairFinset n)
  calc
    (rationalCanonicalTypeCount n : ℝ) =
        ((rationalCanonicalTypeCount n : ℝ) * (1 / 4 : ℝ) ^ n) * (4 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ Real.exp (8 / 3) * (4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hsingle (by positivity)

/-- Big-O exponential upper bound `k_n = O(4^n)`. -/
theorem isBigO_rationalCanonicalTypeCount :
    (fun n : ℕ ↦ (rationalCanonicalTypeCount n : ℝ)) =O[Filter.atTop] fun n ↦ (4 : ℝ) ^ n := by
  refine Asymptotics.IsBigO.of_bound (Real.exp (8 / 3)) ?_
  filter_upwards with n
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h4] using
    rationalCanonicalTypeCount_le_exp_mul_four_pow n

/-- Big-O exponential upper bound `k_n = O(2^(2n))`. -/
theorem isBigO_rationalCanonicalTypeCount_two_pow :
    (fun n : ℕ ↦ (rationalCanonicalTypeCount n : ℝ)) =O[Filter.atTop]
      fun n ↦ (2 : ℝ) ^ (2 * n) := by
  have hpow : (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n)) = fun n : ℕ ↦ (4 : ℝ) ^ n := by
    funext n
    rw [pow_mul]
    norm_num
  rw [hpow]
  exact isBigO_rationalCanonicalTypeCount

/-- Unconditional convergence of the Euler product over monic irreducibles and positive part
sizes for `0 ≤ u ≤ 1 / 4`. -/
theorem multipliable_eulerProduct_irred {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Multipliable (fun p : MonicIrreducibleF2 × ℕ+ ↦
      (1 - u ^ (p.1.1.natDegree * (p.2 : ℕ)))⁻¹) := by
  classical
  let f : MonicIrreducibleF2 × ℕ+ → ℝ := fun p ↦ (1 - u ^ irredPairWeight p)⁻¹
  have h1le : ∀ p, 1 ≤ f p := by
    intro p
    have hu_lt1 : u < 1 := hu1.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    have hlt1 : u ^ irredPairWeight p < 1 :=
      ((pow_le_pow_of_le_one hu0 hu_lt1.le (irredPairWeight_pos p)).trans_eq (pow_one u)).trans_lt
        hu_lt1
    have hpos : 0 < 1 - u ^ irredPairWeight p := sub_pos.mpr hlt1
    have hle1 : 1 - u ^ irredPairWeight p ≤ 1 := sub_le_self 1 (pow_nonneg hu0 _)
    exact (one_le_inv₀ hpos).mpr hle1
  have hmono : Monotone (fun S : Finset (MonicIrreducibleF2 × ℕ+) ↦ ∏ p ∈ S, f p) := by
    intro S T hST
    dsimp only
    rw [← Finset.prod_sdiff hST]
    have hnonneg : 0 ≤ ∏ p ∈ S, f p :=
      Finset.prod_nonneg fun p _ ↦ zero_le_one.trans (h1le p)
    have hge1 : 1 ≤ ∏ p ∈ T \ S, f p := Finset.one_le_prod₀ fun p _ ↦ h1le p
    exact le_mul_of_one_le_left hnonneg hge1
  have hbdd : BddAbove (Set.range fun S : Finset (MonicIrreducibleF2 × ℕ+) ↦ ∏ p ∈ S, f p) := by
    refine ⟨Real.exp (8 / 3), ?_⟩
    rintro _ ⟨S, rfl⟩
    exact prod_inv_one_sub_le_exp hu0 hu1 S
  have hne : (Set.range fun S : Finset (MonicIrreducibleF2 × ℕ+) ↦ ∏ p ∈ S, f p).Nonempty :=
    ⟨1, ∅, Finset.prod_empty⟩
  rcases Real.exists_isLUB hne hbdd with ⟨L, hL⟩
  exact ⟨L, tendsto_atTop_isLUB hmono hL⟩

private theorem sigmaTypeEquivCode_symm_fst (c : (MonicIrreducibleF2 × ℕ+) →₀ ℕ) :
    (sigmaTypeEquivCode.symm c).1 = codeWeight c :=
  rfl

/-- Euler product identity `∑' n, k_n u^n = ∏' (φ, j), (1 - u^{deg(φ) * j})⁻¹` for
`0 ≤ u ≤ 1 / 4`. -/
theorem tsum_rationalCanonicalTypeCount_eq_tprod_irred {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n =
      ∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ (p.1.1.natDegree * (p.2 : ℕ)))⁻¹ := by
  have hmult := multipliable_eulerProduct_irred hu0 hu1
  have hu_lt1 : u < 1 := hu1.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have h1le : ∀ p : MonicIrreducibleF2 × ℕ+, 1 ≤ (1 - u ^ irredPairWeight p)⁻¹ := by
    intro p
    have hlt1 : u ^ irredPairWeight p < 1 :=
      ((pow_le_pow_of_le_one hu0 hu_lt1.le (irredPairWeight_pos p)).trans_eq (pow_one u)).trans_lt
        hu_lt1
    exact (one_le_inv₀ (sub_pos.mpr hlt1)).mpr (sub_le_self 1 (pow_nonneg hu0 _))
  have hle :
      ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n ≤
        ∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ irredPairWeight p)⁻¹ := by
    refine Real.tsum_le_of_sum_range_le
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, (rationalCanonicalTypeCount n : ℝ) * u ^ n ≤
          ∑ n ∈ Finset.range (N + 1), (rationalCanonicalTypeCount n : ℝ) * u ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)
      _ ≤ ∏ p ∈ truncPairFinset N, (1 - u ^ irredPairWeight p)⁻¹ :=
        sum_range_count_mul_pow_le_prod hu0 hu_lt1 N
      _ ≤ ∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ irredPairWeight p)⁻¹ :=
        hmult.prod_le_tprod_of_nonneg (fun p _ ↦ zero_le_one.trans (h1le p)) fun p _ ↦ h1le p
  have hge :
      ∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ irredPairWeight p)⁻¹ ≤
        ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n := by
    have hSum : Summable (fun n : ℕ ↦ (rationalCanonicalTypeCount n : ℝ) * u ^ n) :=
      summable_rationalCanonicalTypeCount_mul_pow hu0 hu1
    have hSigma : Summable (fun x : Σ n : ℕ, RationalCanonicalType n ↦ u ^ x.1) := by
      refine (summable_sigma_of_nonneg fun x ↦ pow_nonneg hu0 _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      simpa [tsum_fintype, rationalCanonicalTypeCount_def] using hSum
    have hSigma_eq :
        ∑' x : Σ n : ℕ, RationalCanonicalType n, u ^ x.1 =
          ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n := by
      rw [hSigma.tsum_sigma]
      simp [tsum_fintype, rationalCanonicalTypeCount_def]
    refine hmult.tprod_le_of_prod_le fun S ↦ ?_
    change ∏ p ∈ S, (1 - u ^ irredPairWeight p)⁻¹ ≤
      ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n
    have hExp := prod_inv_one_sub_eq_tsum_finset hu0 hu_lt1 S
    rw [hExp.2, ← hSigma_eq]
    let emb : (S → ℕ) → Σ n : ℕ, RationalCanonicalType n :=
      fun g ↦ sigmaTypeEquivCode.symm (finsetFunToCode S g)
    have hEmb : Function.Injective emb :=
      sigmaTypeEquivCode.symm.injective.comp (finsetFunToCode_injective S)
    have hwt : ∀ g : S → ℕ, (emb g).1 = ∑ p : S, g p * irredPairWeight p.1 := fun g ↦
      (sigmaTypeEquivCode_symm_fst _).trans (codeWeight_finsetFunToCode S g)
    refine hExp.1.tsum_le_tsum_of_inj emb hEmb (fun _ _ ↦ pow_nonneg hu0 _) (fun g ↦ ?_) hSigma
    rw [hwt g]
  exact le_antisymm hle hge

private def irredDegPairMap (p : MonicIrreducibleF2 × ℕ+) : ℕ+ × ℕ+ :=
  (⟨p.1.1.natDegree, p.1.natDegree_pos⟩, p.2)

private noncomputable def irredDegFiberEquiv (d j : ℕ+) :
    Polynomial.monicIrreduciblesFinset (ZMod 2) (d : ℕ) ≃ (irredDegPairMap ⁻¹' {(d, j)}) where
  toFun f :=
    ⟨(⟨f.1, (Polynomial.mem_monicIrreduciblesFinset.mp f.2).1,
        (Polynomial.mem_monicIrreduciblesFinset.mp f.2).2.1⟩, j),
      by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, irredDegPairMap]
        exact Prod.ext (Subtype.ext (Polynomial.mem_monicIrreduciblesFinset.mp f.2).2.2) rfl⟩
  invFun p :=
    ⟨p.1.1.1, Polynomial.mem_monicIrreduciblesFinset.mpr
      ⟨p.1.1.monic, p.1.1.irreducible,
        congrArg (fun x : ℕ+ × ℕ+ ↦ (x.1 : ℕ)) p.2⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨φ, k⟩, hk⟩
    have hk' : k = j := (Prod.ext_iff.mp hk).2
    subst hk'
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

private theorem hasProd_irredDegFiber (u : ℝ) (d j : ℕ+) :
    HasProd
      (fun p : irredDegPairMap ⁻¹' {(d, j)} ↦ (1 - u ^ (p.1.1.1.natDegree * (p.1.2 : ℕ)))⁻¹)
      ((1 - u ^ ((d : ℕ) * (j : ℕ))) ^
        (-((Polynomial.monicIrreducibleCount (ZMod 2) d : ℤ)))) := by
  refine ((irredDegFiberEquiv d j).hasProd_iff).mp ?_
  have hconst : ∀ f : Polynomial.monicIrreduciblesFinset (ZMod 2) (d : ℕ),
      (1 - u ^ (((irredDegFiberEquiv d j f).1.1.1.natDegree) *
        ((irredDegFiberEquiv d j f).1.2 : ℕ)))⁻¹ =
        (1 - u ^ ((d : ℕ) * (j : ℕ)))⁻¹ := fun f ↦ by
    have hdeg : f.1.natDegree = (d : ℕ) := (Polynomial.mem_monicIrreduciblesFinset.mp f.2).2.2
    change (1 - u ^ (f.1.natDegree * (j : ℕ)))⁻¹ = _
    rw [hdeg]
  have hprod :
      (∏ f : Polynomial.monicIrreduciblesFinset (ZMod 2) (d : ℕ),
        (1 - u ^ (((irredDegFiberEquiv d j f).1.1.1.natDegree) *
          ((irredDegFiberEquiv d j f).1.2 : ℕ)))⁻¹) =
        (1 - u ^ ((d : ℕ) * (j : ℕ))) ^
          (-((Polynomial.monicIrreducibleCount (ZMod 2) d : ℤ))) := by
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Polynomial.card_monicIrreduciblesFinset, zpow_neg, zpow_natCast, inv_pow]
  rw [← hprod]
  exact hasProd_fintype _

private theorem multipliable_eulerProduct_deg_slice {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (d : ℕ+) :
    Multipliable (fun j : ℕ+ ↦
      (1 - u ^ ((d : ℕ) * (j : ℕ))) ^ (-((Polynomial.monicIrreducibleCount (ZMod 2) d : ℤ)))) := by
  classical
  have hu_lt1 : u < 1 := hu1.trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  let g : ℕ+ → ℝ := fun j ↦ (1 - u ^ ((d : ℕ) * (j : ℕ)))⁻¹
  have h1le : ∀ j : ℕ+, 1 ≤ g j := by
    intro j
    have hpos_dj : 0 < (d : ℕ) * (j : ℕ) := Nat.mul_pos d.pos j.pos
    have hlt1 : u ^ ((d : ℕ) * (j : ℕ)) < 1 :=
      ((pow_le_pow_of_le_one hu0 hu_lt1.le hpos_dj).trans_eq (pow_one u)).trans_lt hu_lt1
    exact (one_le_inv₀ (sub_pos.mpr hlt1)).mpr (sub_le_self 1 (pow_nonneg hu0 _))
  have hmono : Monotone (fun S : Finset ℕ+ ↦ ∏ j ∈ S, g j) := by
    intro S T hST
    dsimp only
    rw [← Finset.prod_sdiff hST]
    have hnonneg : 0 ≤ ∏ j ∈ S, g j := Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (h1le j)
    have hge1 : 1 ≤ ∏ j ∈ T \ S, g j := Finset.one_le_prod₀ fun j _ ↦ h1le j
    exact le_mul_of_one_le_left hnonneg hge1
  let φ₀ : MonicIrreducibleF2 := ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩
  have hdeg0 : φ₀.1.natDegree = 1 := Polynomial.natDegree_X
  have hbdd : BddAbove (Set.range fun S : Finset ℕ+ ↦ ∏ j ∈ S, g j) := by
    refine ⟨Real.exp (8 / 3), ?_⟩
    rintro _ ⟨S, rfl⟩
    have hle_j : ∀ j ∈ S, g j ≤ (1 - u ^ irredPairWeight (φ₀, j))⁻¹ := by
      intro j _
      have hpow : u ^ ((d : ℕ) * (j : ℕ)) ≤ u ^ irredPairWeight (φ₀, j) := by
        simp only [irredPairWeight, hdeg0, one_mul]
        exact pow_le_pow_of_le_one hu0 hu_lt1.le (Nat.le_mul_of_pos_left (j : ℕ) d.pos)
      have hlt1 : u ^ irredPairWeight (φ₀, j) < 1 :=
        ((pow_le_pow_of_le_one hu0 hu_lt1.le (irredPairWeight_pos (φ₀, j))).trans_eq
          (pow_one u)).trans_lt hu_lt1
      exact inv_anti₀ (sub_pos.mpr hlt1) (sub_le_sub_left hpow 1)
    have hprod_le :
        ∏ j ∈ S, g j ≤ ∏ j ∈ S, (1 - u ^ irredPairWeight (φ₀, j))⁻¹ :=
      Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one.trans (h1le j)) hle_j
    have himg :
        ∏ j ∈ S, (1 - u ^ irredPairWeight (φ₀, j))⁻¹ =
          ∏ p ∈ S.image (Prod.mk φ₀), (1 - u ^ irredPairWeight p)⁻¹ := by
      rw [Finset.prod_image]
      intro a _ b _ h
      exact (Prod.ext_iff.mp h).2
    rw [himg] at hprod_le
    exact hprod_le.trans (prod_inv_one_sub_le_exp hu0 hu1 (S.image (Prod.mk φ₀)))
  have hne : (Set.range fun S : Finset ℕ+ ↦ ∏ j ∈ S, g j).Nonempty :=
    ⟨1, ∅, Finset.prod_empty⟩
  rcases Real.exists_isLUB hne hbdd with ⟨L, hL⟩
  have hpow :
      HasProd (fun j : ℕ+ ↦ g j ^ Polynomial.monicIrreducibleCount (ZMod 2) d)
        (L ^ Polynomial.monicIrreducibleCount (ZMod 2) d) :=
    HasProd.pow (tendsto_atTop_isLUB hmono hL) _
  refine ⟨L ^ Polynomial.monicIrreducibleCount (ZMod 2) d, hpow.congr_fun fun j ↦ ?_⟩
  simp only [g, zpow_neg, zpow_natCast, inv_pow]

/-- Degree-grouped Euler product identity
`∑' n, k_n u^n = ∏' d : ℕ+, ∏' j : ℕ+, (1 - u^{d * j})^{-I_d}` for `0 ≤ u ≤ 1 / 4`. -/
theorem tsum_rationalCanonicalTypeCount_eq_tprod_deg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    ∑' n : ℕ, (rationalCanonicalTypeCount n : ℝ) * u ^ n =
      ∏' d : ℕ+, ∏' j : ℕ+,
        (1 - u ^ ((d : ℕ) * (j : ℕ))) ^ (-((Polynomial.monicIrreducibleCount (ZMod 2) d : ℤ))) := by
  rw [tsum_rationalCanonicalTypeCount_eq_tprod_irred hu0 hu1]
  have hmult := multipliable_eulerProduct_irred hu0 hu1
  have hsigma :
      HasProd
        (fun x : Σ dj : ℕ+ × ℕ+, irredDegPairMap ⁻¹' {dj} ↦
          (1 - u ^ (x.2.1.1.1.natDegree * (x.2.1.2 : ℕ)))⁻¹)
        (∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ (p.1.1.natDegree * (p.2 : ℕ)))⁻¹) :=
    (Equiv.sigmaFiberEquiv irredDegPairMap).hasProd_iff.mpr hmult.hasProd
  have hHasProdDeg :
      HasProd
        (fun dj : ℕ+ × ℕ+ ↦
          (1 - u ^ ((dj.1 : ℕ) * (dj.2 : ℕ))) ^
            (-((Polynomial.monicIrreducibleCount (ZMod 2) dj.1 : ℤ))))
        (∏' p : MonicIrreducibleF2 × ℕ+, (1 - u ^ (p.1.1.natDegree * (p.2 : ℕ)))⁻¹) :=
    hsigma.sigma fun ⟨d, j⟩ ↦ hasProd_irredDegFiber u d j
  rw [← hHasProdDeg.tprod_eq]
  exact hHasProdDeg.multipliable.tprod_prod' (multipliable_eulerProduct_deg_slice hu0 hu1)

end Papers.arxiv_2607_15294
