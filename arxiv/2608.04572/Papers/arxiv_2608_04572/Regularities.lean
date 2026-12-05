module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Normalisers, Polar Decomposition, and Notions of Regularity for $C^*$-Inclusions

This module formalizes normalisers, groupoid normalisers, unitary normalisers, polar decomposition
of normalisers, and regularity notions for inclusions of complex $C^*$-algebras in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2608_04572.normalizer`, `Papers.arxiv_2608_04572.groupoidNormalizer`,
  `Papers.arxiv_2608_04572.unitaryNormalizer`, `Papers.arxiv_2608_04572.IsAbelianSubalgebra`.
* `Papers.arxiv_2608_04572.span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian` (and
  its non-unital counterpart).
* `Papers.arxiv_2608_04572.cstarAbs`, `Papers.arxiv_2608_04572.polarPartialIsometry`,
  `Papers.arxiv_2608_04572.IsPolarDecomposition`,
  `Papers.arxiv_2608_04572.polar_mem_normalizer_and_cstarAbs_mem`.
* `Papers.arxiv_2608_04572.cstarGen`, `Papers.arxiv_2608_04572.IsRegular`,
  `Papers.arxiv_2608_04572.IsUnitaryRegular`, `Papers.arxiv_2608_04572.IsGroupoidRegular`,
  `Papers.arxiv_2608_04572.isRegular_iff_isGroupoidRegular`,
  `Papers.arxiv_2608_04572.abelian_regularity_tfae`.

## Source correspondence

* `sections/regularities.tex`:
  * Normalisers & Remark 3.3 (`regularities.tex:7-43`): `normalizer`, `groupoidNormalizer`,
    `existsUnique_generalizedInverse_groupoidNormalizer_of_isAbelianSubalgebra`,
    `unitaryNormalizer`.
  * Prop. 3.5 (`\label{prop:abel-equi-reg}`, `regularities.tex:44-49`):
    `span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian` (and non-unital version).
  * Prop. 3.6 (`\label{prop:polar-normaliser}`, `regularities.tex:54-95`): `cstarAbs`,
    `polarPartialIsometry`, `IsPolarDecomposition`, `polar_mem_normalizer_and_cstarAbs_mem`.
  * Def. 3.7, Remark 3.8 & Prop. 3.9 (`regularities.tex:97-128`): `cstarGen`, `IsRegular`,
    `IsUnitaryRegular`, `IsGroupoidRegular`, span characterizations, and `image_*_starAlgEquiv`
    covariance.
  * Thm. 3.10 & Cor. 3.11 (`regularities.tex:131-179`):
    `span_normalizer_eq_span_groupoidNormalizer`, `isRegular_iff_isGroupoidRegular`,
    `abelian_regularity_tfae`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2608_04572
open scoped ComplexOrder CStarAlgebra

/-! ### Section 1: Normalisers, Groupoid Normalisers, and Unitary Normalisers -/
/-- The *normaliser* $\mathcal{N}_{\mathcal{A}}(\mathcal{B})$ of $B$ in $A$. -/
def normalizer {A S : Type*} [Mul A] [Star A] [SetLike S A] (B : S) : Set A :=
  {n : A | (∀ b ∈ B, n * b * star n ∈ B) ∧ (∀ b ∈ B, star n * b * n ∈ B)}
/-- Definitional unfolding of `normalizer`. -/
theorem normalizer_def {A S : Type*} [Mul A] [Star A] [SetLike S A] (B : S) :
    normalizer B = {n : A | (∀ b ∈ B, n * b * star n ∈ B) ∧ (∀ b ∈ B, star n * b * n ∈ B)} := rfl
/-- Membership characterization for `normalizer`. -/
@[simp, grind =] theorem mem_normalizer_iff {A S : Type*} [Mul A] [Star A] [SetLike S A] {B : S}
    {n : A} : n ∈ normalizer B ↔ (∀ b ∈ B, n * b * star n ∈ B) ∧ (∀ b ∈ B, star n * b * n ∈ B) :=
  Iff.rfl
/-- Every $\ast$-closed multiplicatively closed subobject $B \subseteq A$ lies in `normalizer B`. -/
theorem subset_normalizer {A S : Type*} [Semigroup A] [StarMul A] [SetLike S A]
    [MulMemClass S A] [StarMemClass S A] (B : S) : (B : Set A) ⊆ normalizer B := fun _ hn ↦
  ⟨fun _ hb ↦ mul_mem (mul_mem hn hb) (star_mem hn),
   fun _ hb ↦ mul_mem (mul_mem (star_mem hn) hb) hn⟩
/-- The multiplicative identity $1 \in A$ normalises every $B$. -/
theorem one_mem_normalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A] (B : S) :
    (1 : A) ∈ normalizer B := by simp
/-- The normaliser of $B$ is closed under multiplication. -/
theorem mul_mem_normalizer {A S : Type*} [Semigroup A] [StarMul A] [SetLike S A] {B : S} {m n : A}
    (hm : m ∈ normalizer B) (hn : n ∈ normalizer B) : m * n ∈ normalizer B :=
  ⟨fun b hb ↦ (show (m * n) * b * star (m * n) = m * (n * b * star n) * star m by
      simp [mul_assoc]) ▸ hm.1 _ (hn.1 b hb),
   fun b hb ↦ (show star (m * n) * b * (m * n) = star n * (star m * b * m) * n by
      simp [mul_assoc]) ▸ hn.2 _ (hm.2 b hb)⟩
/-- The normaliser of $B$ is closed under the $\ast$-involution. -/
theorem star_mem_normalizer {A S : Type*} [Mul A] [InvolutiveStar A] [SetLike S A] {B : S} {n : A}
    (hn : n ∈ normalizer B) : star n ∈ normalizer B := by simpa [and_comm] using hn
/-- The normaliser of $B$ is closed under scalar multiplication. -/
theorem smul_mem_normalizer {𝕜 A S : Type*} [Monoid 𝕜] [Star 𝕜] [Mul A] [Star A] [MulAction 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A] [SetLike S A] [SMulMemClass S 𝕜 A]
    {B : S} (c : 𝕜) {n : A} (hn : n ∈ normalizer B) : c • n ∈ normalizer B :=
  ⟨fun b hb ↦ by rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
                 exact SMulMemClass.smul_mem c (SMulMemClass.smul_mem (star c) (hn.1 b hb)),
   fun b hb ↦ by rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
                 exact SMulMemClass.smul_mem (star c) (SMulMemClass.smul_mem c (hn.2 b hb))⟩
/-- If $B \subseteq A$ is closed under continuous multiplication and star, `normalizer B` is
closed. -/
theorem isClosed_normalizer {A S : Type*} [TopologicalSpace A] [Mul A] [Star A] [ContinuousMul A]
    [ContinuousStar A] [SetLike S A] {B : S} (hB : IsClosed (B : Set A)) :
    IsClosed (normalizer B) := by
  rw [show normalizer B = (⋂ b ∈ (B : Set A), (fun n : A ↦ n * b * star n) ⁻¹' (B : Set A)) ∩
      (⋂ b ∈ (B : Set A), (fun n : A ↦ star n * b * n) ⁻¹' (B : Set A)) by ext n; simp]
  exact (isClosed_biInter fun _ _ ↦ hB.preimage
      ((continuous_id.mul continuous_const).mul continuous_star)).inter
    (isClosed_biInter fun _ _ ↦ hB.preimage
      ((continuous_star.mul continuous_const).mul continuous_id))
/-- The *groupoid normaliser* $\mathcal{GN}_{\mathcal{A}}(\mathcal{B})$ of $B$ in $A$. -/
def groupoidNormalizer {A S : Type*} [Mul A] [Star A] [SetLike S A] (B : S) : Set A :=
  {v ∈ normalizer B | v * star v * v = v}
/-- Definitional unfolding of `groupoidNormalizer`. -/
theorem groupoidNormalizer_def {A S : Type*} [Mul A] [Star A] [SetLike S A] (B : S) :
    groupoidNormalizer B = {v ∈ normalizer B | v * star v * v = v} := rfl
/-- Membership characterization for `groupoidNormalizer`. -/
@[simp, grind =] theorem mem_groupoidNormalizer_iff {A S : Type*} [Mul A] [Star A] [SetLike S A]
    {B : S} {v : A} : v ∈ groupoidNormalizer B ↔ v ∈ normalizer B ∧ v * star v * v = v := Iff.rfl
/-- Every groupoid normaliser is a normaliser. -/
theorem groupoidNormalizer_subset_normalizer {A S : Type*} [Mul A] [Star A] [SetLike S A] {B : S} :
    groupoidNormalizer B ⊆ normalizer B := fun _ hv ↦ hv.1
/-- The multiplicative identity $1 \in A$ belongs to `groupoidNormalizer B`. -/
theorem one_mem_groupoidNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    (B : S) : (1 : A) ∈ groupoidNormalizer B := ⟨one_mem_normalizer B, by simp⟩
/-- The groupoid normaliser of $B$ is closed under the $\ast$-involution. -/
theorem star_mem_groupoidNormalizer {A S : Type*} [Semigroup A] [StarMul A] [SetLike S A] {B : S}
    {v : A} (hv : v ∈ groupoidNormalizer B) : star v ∈ groupoidNormalizer B :=
  ⟨star_mem_normalizer hv.1, by simpa [star_mul, mul_assoc] using congrArg star hv.2⟩
/-- If $v \in A$ satisfies $v v^* v = v$, then $v^* v$ is a $\ast$-projection. -/
theorem isStarProjection_star_mul_self_of_partialIsometry {A : Type*} [Semigroup A] [StarMul A]
    {v : A} (hv : v * star v * v = v) : IsStarProjection (star v * v) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc v, hv], by rw [IsSelfAdjoint]; simp⟩
/-- If $v \in A$ satisfies $v v^* v = v$, then $v v^*$ is a $\ast$-projection. -/
theorem isStarProjection_mul_star_self_of_partialIsometry {A : Type*} [Semigroup A] [StarMul A]
    {v : A} (hv : v * star v * v = v) : IsStarProjection (v * star v) :=
  ⟨by rw [IsIdempotentElem, ← mul_assoc, hv], by rw [IsSelfAdjoint]; simp⟩
/-- When $1 \in B$ and $v \in \mathrm{groupoidNormalizer}\ B$, $v^* v \in B$. -/
theorem star_mul_self_mem_of_mem_groupoidNormalizer {A S : Type*} [Monoid A] [Star A] [SetLike S A]
    [OneMemClass S A] {B : S} {v : A} (hv : v ∈ groupoidNormalizer B) : star v * v ∈ B := by
  simpa using hv.1.2 1 (one_mem B)
/-- When $1 \in B$ and $v \in \mathrm{groupoidNormalizer}\ B$, $v v^* \in B$. -/
theorem mul_star_self_mem_of_mem_groupoidNormalizer {A S : Type*} [Monoid A] [Star A] [SetLike S A]
    [OneMemClass S A] {B : S} {v : A} (hv : v ∈ groupoidNormalizer B) : v * star v ∈ B := by
  simpa using hv.1.1 1 (one_mem B)
/-- Compressing $v \in \mathrm{groupoidNormalizer}\ B$ by central projections $z_1, z_2 \in B$. -/
theorem mul_center_mem_groupoidNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    [MulMemClass S A] [StarMemClass S A] [OneMemClass S A] {B : S} {v z₁ z₂ : A}
    (hv : v ∈ groupoidNormalizer B) (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∈ B)
    (hp₁ : IsStarProjection z₁) (hp₂ : IsStarProjection z₂)
    (hc₁ : ∀ b ∈ B, z₁ * b = b * z₁) (hc₂ : ∀ b ∈ B, z₂ * b = b * z₂) :
    z₂ * v * z₁ ∈ groupoidNormalizer B := by
  refine ⟨mul_mem_normalizer (mul_mem_normalizer (subset_normalizer B hz₂) hv.1)
    (subset_normalizer B hz₁), ?_⟩
  rw [show star (z₂ * v * z₁) = z₁ * star v * z₂ by
    simp [star_mul, hp₁.isSelfAdjoint.star_eq, hp₂.isSelfAdjoint.star_eq, mul_assoc]]
  calc (z₂ * v * z₁) * (z₁ * star v * z₂) * (z₂ * v * z₁)
      = (z₂ * (v * (z₁ * z₁) * star v)) * (z₂ * z₂) * v * z₁ := by simp only [mul_assoc]
    _ = ((v * z₁ * star v) * z₂) * z₂ * v * z₁ := by
        rw [hp₁.isIdempotentElem.eq, hp₂.isIdempotentElem.eq, hc₂ _ (hv.1.1 z₁ hz₁)]
    _ = v * z₁ * star v * (z₂ * z₂) * v * z₁ := by simp only [mul_assoc]
    _ = v * (z₁ * (star v * z₂ * v)) * z₁ := by rw [hp₂.isIdempotentElem.eq]; simp only [mul_assoc]
    _ = ((v * star v) * z₂) * v * (z₁ * z₁) := by
        rw [hc₁ _ (hv.1.2 z₂ hz₂)]; simp only [mul_assoc]
    _ = z₂ * (v * star v * v) * z₁ := by
        rw [hp₁.isIdempotentElem.eq, ← hc₂ _ (mul_star_self_mem_of_mem_groupoidNormalizer hv)]
        simp only [mul_assoc]
    _ = z₂ * v * z₁ := by rw [hv.2]
/-- Right-multiplying $v \in \mathrm{groupoidNormalizer}\ B$ by a unitary $u \in B$. -/
theorem mul_unitary_mem_groupoidNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    [MulMemClass S A] [StarMemClass S A] {B : S} {v u : A} (hv : v ∈ groupoidNormalizer B)
    (huB : u ∈ B) (hu : u ∈ unitary A) : v * u ∈ groupoidNormalizer B :=
  ⟨mul_mem_normalizer hv.1 (subset_normalizer B huB), by
    calc (v * u) * star (v * u) * (v * u)
        = ((v * (u * star u)) * star v * v) * u := by simp only [star_mul, mul_assoc]
      _ = (v * star v * v) * u := by rw [(Unitary.mem_iff.mp hu).2, mul_one]
      _ = v * u := by rw [hv.2]⟩
/-- Left-multiplying $v \in \mathrm{groupoidNormalizer}\ B$ by a unitary $u \in B$. -/
theorem unitary_mul_mem_groupoidNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    [MulMemClass S A] [StarMemClass S A] {B : S} {u v : A} (huB : u ∈ B) (hu : u ∈ unitary A)
    (hv : v ∈ groupoidNormalizer B) : u * v ∈ groupoidNormalizer B :=
  ⟨mul_mem_normalizer (subset_normalizer B huB) hv.1, by
    calc (u * v) * star (u * v) * (u * v)
        = u * v * star v * (star u * u) * v := by simp [star_mul, mul_assoc]
      _ = u * (v * star v * v) := by rw [(Unitary.mem_iff.mp hu).1, mul_one]; simp [mul_assoc]
      _ = u * v := by rw [hv.2]⟩
/-- Predicate asserting that $B \subseteq A$ is commutative ($x y = y x$ for all $x, y \in B$). -/
def IsAbelianSubalgebra {A S : Type*} [Mul A] [SetLike S A] (B : S) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x * y = y * x
/-- Definitional unfolding of `IsAbelianSubalgebra`. -/
theorem isAbelianSubalgebra_def {A S : Type*} [Mul A] [SetLike S A] (B : S) :
    IsAbelianSubalgebra B = (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) := rfl
/-- Membership characterization of `IsAbelianSubalgebra`. -/
@[simp, grind =] theorem isAbelianSubalgebra_iff {A S : Type*} [Mul A] [SetLike S A] {B : S} :
    IsAbelianSubalgebra B ↔ ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := Iff.rfl
/-- When $B$ is abelian and contains $1$, `groupoidNormalizer B` is closed under multiplication. -/
theorem mul_mem_groupoidNormalizer_of_isAbelianSubalgebra {A S : Type*} [Monoid A] [StarMul A]
    [SetLike S A] [OneMemClass S A] {B : S} (hB : IsAbelianSubalgebra B) {v w : A}
    (hv : v ∈ groupoidNormalizer B) (hw : w ∈ groupoidNormalizer B) :
    v * w ∈ groupoidNormalizer B :=
  ⟨mul_mem_normalizer hv.1 hw.1, by
    have hcomm := hB _ (mul_star_self_mem_of_mem_groupoidNormalizer hw) _
      (star_mul_self_mem_of_mem_groupoidNormalizer hv)
    calc (v * w) * star (v * w) * (v * w)
        = v * ((w * star w) * (star v * v)) * w := by simp [star_mul, mul_assoc]
      _ = (v * star v * v) * (w * star w * w) := by rw [hcomm]; simp [mul_assoc]
      _ = v * w := by rw [hv.2, hw.2]⟩
private lemma eq_star_mul_self_of_idempotent_of_partialIsometry {A : Type*} [NonUnitalNormedRing A]
    [StarRing A] [CStarRing A] {e : A} (hidem : e * e = e) (hpi : e * star e * e = e) :
    e = star e * e := by
  have hst_idem : star e * star e = star e := by simpa [star_mul] using congrArg star hidem
  exact sub_eq_zero.mp <| star_mul_self_eq_zero.mp <|
    calc star (e - star e * e) * (e - star e * e)
        = star e * e - (star e * star e) * e - star e * (e * e) + star e * (e * star e * e) := by
          rw [star_sub, star_mul, star_star]; noncomm_ring
      _ = 0 := by rw [hst_idem, hidem, hpi]; abel
/-- **Inverse-semigroup property of the groupoid normaliser.** For an abelian unital subalgebra
$B \subseteq A$, every $v \in \mathrm{groupoidNormalizer}\ B$ admits $v^*$ as its unique generalized
inverse in `groupoidNormalizer B`. -/
theorem existsUnique_generalizedInverse_groupoidNormalizer_of_isAbelianSubalgebra
    {A S : Type*} [CStarAlgebra A] [SetLike S A] [OneMemClass S A] {B : S}
    (hB : IsAbelianSubalgebra B) {v : A} (hv : v ∈ groupoidNormalizer B) :
    ∃! y : A, y ∈ groupoidNormalizer B ∧ v * y * v = v ∧ y * v * y = y := by
  have hv_st : star v * v * star v = star v := by
    simpa [star_star] using (star_mem_groupoidNormalizer hv).2
  refine ⟨star v, ⟨star_mem_groupoidNormalizer hv, hv.2, hv_st⟩, fun y ⟨hy, hvyv, hyvy⟩ ↦ ?_⟩
  have hvy_gn := mul_mem_groupoidNormalizer_of_isAbelianSubalgebra hB hv hy
  have hyv_gn := mul_mem_groupoidNormalizer_of_isAbelianSubalgebra hB hy hv
  have hvy_mem : v * y ∈ B := by
    rw [eq_star_mul_self_of_idempotent_of_partialIsometry (by rw [← mul_assoc, hvyv]) hvy_gn.2]
    exact star_mul_self_mem_of_mem_groupoidNormalizer hvy_gn
  have hyv_mem : y * v ∈ B := by
    rw [eq_star_mul_self_of_idempotent_of_partialIsometry (by rw [← mul_assoc, hyvy]) hyv_gn.2]
    exact star_mul_self_mem_of_mem_groupoidNormalizer hyv_gn
  have h1 : v * y = v * star v := by
    rw [show v * y = (v * star v) * (v * y) by rw [← mul_assoc, hv.2],
      hB _ (mul_star_self_mem_of_mem_groupoidNormalizer hv) _ hvy_mem, ← mul_assoc, hvyv]
  have h2 : y * v = star v * v := by
    rw [show y * v = (y * v) * (star v * v) by rw [mul_assoc, ← mul_assoc v, hv.2],
      hB _ hyv_mem _ (star_mul_self_mem_of_mem_groupoidNormalizer hv), mul_assoc, ← mul_assoc v,
      hvyv]
  rw [← hyvy, h2, mul_assoc, h1, ← mul_assoc, hv_st]

/-- The *unitary normaliser* $\mathcal{U}_{\mathcal{A}}(\mathcal{B})$ of $B$ in $A$, consisting of
all unitaries $u \in \mathcal{U}(A)$ satisfying $u B u^* = B$. -/
def unitaryNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A] (B : S) : Set A :=
  {u : A | u ∈ unitary A ∧ (fun b ↦ u * b * star u) '' (B : Set A) = (B : Set A)}
/-- Definitional unfolding of `unitaryNormalizer`. -/
theorem unitaryNormalizer_def {A S : Type*} [Monoid A] [StarMul A] [SetLike S A] (B : S) :
    unitaryNormalizer B =
      {u : A | u ∈ unitary A ∧ (fun b ↦ u * b * star u) '' (B : Set A) = (B : Set A)} := rfl
/-- Membership characterization for `unitaryNormalizer`. -/
@[simp, grind =] theorem mem_unitaryNormalizer_iff {A S : Type*} [Monoid A] [StarMul A]
    [SetLike S A] {B : S} {u : A} : u ∈ unitaryNormalizer B ↔
      u ∈ unitary A ∧ (fun b ↦ u * b * star u) '' (B : Set A) = (B : Set A) := Iff.rfl
/-- Characterization $\mathcal{U}_A(B) = \mathcal{U}(A) \cap \mathcal{N}_A(B)$ of the unitary
normaliser. -/
theorem unitaryNormalizer_eq_unitary_inter_normalizer {A S : Type*} [Monoid A] [StarMul A]
    [SetLike S A] (B : S) : unitaryNormalizer B = (unitary A : Set A) ∩ normalizer B := by
  ext u
  simp only [mem_unitaryNormalizer_iff, Set.mem_inter_iff, SetLike.mem_coe, mem_normalizer_iff]
  refine ⟨fun ⟨hu, himg⟩ ↦ ⟨hu, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hu, h1, h2⟩ ↦ ⟨hu, ?_⟩⟩
  · rw [← SetLike.mem_coe, ← himg]; exact ⟨b, hb, rfl⟩
  · obtain ⟨hu1, _⟩ := Unitary.mem_iff.mp hu
    obtain ⟨x, hxB, rfl⟩ : b ∈ (fun x ↦ u * x * star u) '' (B : Set A) := by rwa [himg]
    have hux : star u * (u * x * star u) * u = x := by
      calc star u * (u * x * star u) * u = (star u * u) * x * (star u * u) := by simp [mul_assoc]
        _ = x := by rw [hu1, one_mul, mul_one]
    rw [hux]; exact hxB
  · obtain ⟨_, hu2⟩ := Unitary.mem_iff.mp hu
    refine Set.Subset.antisymm (by rintro _ ⟨b, hb, rfl⟩; exact h1 b hb) fun b hb ↦
      ⟨star u * b * u, h2 b hb, by
        calc u * (star u * b * u) * star u = (u * star u) * b * (u * star u) := by simp [mul_assoc]
          _ = b := by rw [hu2, one_mul, mul_one]⟩
/-- Every unitary normaliser is a groupoid normaliser. -/
theorem unitaryNormalizer_subset_groupoidNormalizer {A S : Type*} [Monoid A] [StarMul A]
    [SetLike S A] {B : S} : unitaryNormalizer B ⊆ groupoidNormalizer B := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer]
  exact fun _ ⟨hu, hun⟩ ↦ ⟨hun, by rw [(Unitary.mem_iff.mp hu).2, one_mul]⟩
/-- The multiplicative identity $1 \in A$ belongs to `unitaryNormalizer B`. -/
theorem one_mem_unitaryNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    (B : S) : (1 : A) ∈ unitaryNormalizer B := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer]
  exact ⟨one_mem (unitary A), one_mem_normalizer B⟩
/-- The unitary normaliser of $B$ is closed under multiplication. -/
theorem mul_mem_unitaryNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    {B : S} {u v : A} (hu : u ∈ unitaryNormalizer B) (hv : v ∈ unitaryNormalizer B) :
    u * v ∈ unitaryNormalizer B := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu hv ⊢
  exact ⟨Submonoid.mul_mem _ hu.1 hv.1, mul_mem_normalizer hu.2 hv.2⟩
/-- The unitary normaliser of $B$ is closed under the $\ast$-involution. -/
theorem star_mem_unitaryNormalizer {A S : Type*} [Monoid A] [StarMul A] [SetLike S A]
    {B : S} {u : A} (hu : u ∈ unitaryNormalizer B) : star u ∈ unitaryNormalizer B := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu ⊢
  exact ⟨Unitary.star_mem hu.1, star_mem_normalizer hu.2⟩

/-! ### Section 2: Finite-Dimensional Spectrum, Modulus, and Polar Decomposition -/

/-- Every element of a finite-dimensional $C^*$-algebra has finite real spectrum. -/
theorem finite_spectrum_real {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (a : A) :
    (spectrum ℝ a).Finite := by
  obtain ⟨P, hPmonic, hPa⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) a
  change Polynomial.aeval a P = 0 at hPa
  refine (P.roots.toFinset.finite_toSet.subset ?_).of_finite_image Complex.ofReal_injective.injOn
  rintro _ ⟨r, hr, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPmonic.ne_zero]; by_contra hne
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
    (by simp : (P - Polynomial.C (P.eval (r : ℂ))).IsRoot (r : ℂ))
  have haev := congrArg (Polynomial.aeval a) hQ
  simp only [map_sub, hPa, zero_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at haev
  have hmul : (algebraMap ℂ A (r : ℂ) - a) * Polynomial.aeval a Q =
      algebraMap ℂ A (P.eval (r : ℂ)) := by rw [← neg_sub a, neg_mul, ← haev, neg_neg]
  have hcomm : Commute (algebraMap ℂ A (r : ℂ) - a) (Polynomial.aeval a Q) :=
    (Algebra.commute_algebraMap_left (r : ℂ) _).sub_left (calc
      a * Polynomial.aeval a Q = Polynomial.aeval a (Polynomial.X * Q) := by simp
      _ = Polynomial.aeval a Q * a := by rw [mul_comm]; simp)
  have hrC : (r : ℂ) ∈ spectrum ℂ a :=
    by simpa using (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := a)).mpr hr
  refine hrC ⟨⟨algebraMap ℂ A (r : ℂ) - a, (P.eval (r : ℂ))⁻¹ • Polynomial.aeval a Q, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, hmul]; simp [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne]
  · rw [smul_mul_assoc, ← hcomm.eq, hmul]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne]
private lemma continuousOn_spectrum_real {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (a : A) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ a) := by
  have : Finite (spectrum ℝ a) := (finite_spectrum_real a).to_subtype
  have : DiscreteTopology (spectrum ℝ a) := Finite.instDiscreteTopology
  exact continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
private lemma continuousOn_quasispectrum_real {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (a : A) (f : ℝ → ℝ) : ContinuousOn f (quasispectrum ℝ a) := by
  rw [quasispectrum_eq_spectrum_union_zero ℝ a]
  have : Finite ↑(spectrum ℝ a ∪ {0}) :=
    ((finite_spectrum_real a).union (Set.finite_singleton 0)).to_subtype
  have : DiscreteTopology ↑(spectrum ℝ a ∪ {0}) := Finite.instDiscreteTopology
  exact continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology

/-- The $C^*$-algebraic modulus $|x| = (x^* x)^{1/2}$ of an element $x \in A$. -/
noncomputable def cstarAbs {A : Type*} [CStarAlgebra A] (x : A) : A := cfc Real.sqrt (star x * x)
/-- Definitional unfolding of `cstarAbs`. -/
theorem cstarAbs_def {A : Type*} [CStarAlgebra A] (x : A) :
    cstarAbs x = cfc Real.sqrt (star x * x) := rfl
/-- The modulus $|x|$ is self-adjoint for every $x \in A$. -/
theorem isSelfAdjoint_cstarAbs {A : Type*} [CStarAlgebra A] (x : A) :
    IsSelfAdjoint (cstarAbs x) := by rw [IsSelfAdjoint, cstarAbs_def, ← cfc_star]; rfl
/-- Squaring the modulus recovers $x^* x$: $|x|^2 = x^* x$. -/
@[simp] theorem cstarAbs_mul_self {A : Type*} [CStarAlgebra A] (x : A) :
    cstarAbs x * cstarAbs x = star x * x := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have ha : 0 ≤ star x * x := star_mul_self_nonneg x
  rw [cstarAbs_def, ← cfc_mul Real.sqrt Real.sqrt (star x * x)]
  exact (cfc_congr fun _ ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg ha ht)).trans
    (cfc_id ℝ (a := star x * x) ha.isSelfAdjoint)
/-- For a closed unital $\ast$-subalgebra $B \subseteq A$ and $x \in \mathrm{normalizer}\ B$,
$|x| \in B$. -/
theorem cstarAbs_mem_of_mem_normalizer {A : Type*} [CStarAlgebra A] {B : StarSubalgebra ℂ A}
    [IsClosed (B : Set A)] {x : A} (hx : x ∈ normalizer B) : cstarAbs x ∈ B :=
  cfc_mem (𝕜' := ℂ) Real.sqrt (by simpa using hx.2 1 B.one_mem)

/-- Functional-calculus support projection $\mathbf{1}_{\mathbb{R} \setminus \{0\}}(a)$ (evaluated
via continuous functional calculus when $a$ has isolated/finite spectrum, e.g. in finite
dimensions). -/
noncomputable def supportProj {A : Type*} [CStarAlgebra A] (a : A) : A :=
  cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) a
/-- Definitional unfolding of `supportProj`. -/
theorem supportProj_def {A : Type*} [CStarAlgebra A] (a : A) :
    supportProj a = cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) a := rfl
private noncomputable abbrev suppFn : ℝ → ℝ := fun t ↦ if t = 0 then (0 : ℝ) else 1
private noncomputable abbrev pinvFn : ℝ → ℝ := fun t ↦ if t = 0 then (0 : ℝ) else t⁻¹
private lemma isStarProjection_supportProj {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    {a : A} (_ : IsSelfAdjoint a) : IsStarProjection (supportProj a) := by
  have hf := continuousOn_spectrum_real a suppFn
  exact ⟨by rw [IsIdempotentElem, supportProj_def, ← cfc_mul suppFn suppFn a hf hf]
            exact cfc_congr fun _ _ ↦ by dsimp [suppFn]; split_ifs <;> norm_num,
         by rw [IsSelfAdjoint, supportProj_def, ← cfc_star suppFn a]; rfl⟩
private lemma supportProj_mul_self {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    {a : A} (ha : IsSelfAdjoint a) : supportProj a * a = a := by
  rw [supportProj_def]
  calc cfc suppFn a * a = cfc suppFn a * cfc (id : ℝ → ℝ) a := by rw [cfc_id ℝ (a := a) ha]
    _ = cfc (fun t ↦ suppFn t * t) a :=
        (cfc_mul suppFn id a (continuousOn_spectrum_real a suppFn) continuousOn_id).symm
    _ = cfc (id : ℝ → ℝ) a := cfc_congr fun _ _ ↦ by dsimp [suppFn]; split_ifs with h <;> simp [h]
    _ = a := cfc_id ℝ (a := a) ha

/-- Canonical polar partial isometry $u = x \, \mathrm{pinv}(|x|)$ for elements with isolated/finite
real spectrum (such as in finite-dimensional $C^*$-algebras). -/
noncomputable def polarPartialIsometry {A : Type*} [CStarAlgebra A]
    (x : A) : A := x * cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else t⁻¹) (cstarAbs x)
/-- Definitional unfolding of `polarPartialIsometry`. -/
theorem polarPartialIsometry_def {A : Type*} [CStarAlgebra A] (x : A) :
    polarPartialIsometry x = x * cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else t⁻¹) (cstarAbs x) :=
  rfl
/-- Polar-decomposition predicate $x = u |x|$ with $u^* u = s(|x|)$ (for finite-dimensional
$C^*$-algebras). -/
def IsPolarDecomposition {A : Type*} [CStarAlgebra A] (x u : A) : Prop :=
  x = u * cstarAbs x ∧ star u * u = supportProj (cstarAbs x)
/-- Definitional unfolding of `IsPolarDecomposition`. -/
theorem isPolarDecomposition_def {A : Type*} [CStarAlgebra A] (x u : A) :
    IsPolarDecomposition x u = (x = u * cstarAbs x ∧ star u * u = supportProj (cstarAbs x)) := rfl
/-- Characterization of `IsPolarDecomposition`. -/
@[simp, grind =] theorem isPolarDecomposition_iff {A : Type*} [CStarAlgebra A] {x u : A} :
    IsPolarDecomposition x u ↔ x = u * cstarAbs x ∧ star u * u = supportProj (cstarAbs x) := Iff.rfl
private lemma mul_supportProj_cstarAbs {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (x : A) : x * supportProj (cstarAbs x) = x := by
  have ha := isSelfAdjoint_cstarAbs x; have hp := isStarProjection_supportProj ha
  have hz : star (x * (1 - supportProj (cstarAbs x))) * (x * (1 - supportProj (cstarAbs x))) = 0 :=
    calc star (x * (1 - supportProj (cstarAbs x))) * (x * (1 - supportProj (cstarAbs x)))
        = ((1 - supportProj (cstarAbs x)) * cstarAbs x) *
            (cstarAbs x * (1 - supportProj (cstarAbs x))) := by
            rw [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_assoc _ (star x),
              ← mul_assoc (star x), ← cstarAbs_mul_self x]; simp only [mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, supportProj_mul_self ha, sub_self, zero_mul]
  have hsub := star_mul_self_eq_zero.mp hz
  rw [mul_sub, mul_one, sub_eq_zero] at hsub; exact hsub.symm
private lemma cstarAbs_mul_pinv {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (x : A) :
    cstarAbs x * cfc pinvFn (cstarAbs x) = supportProj (cstarAbs x) ∧
      cfc pinvFn (cstarAbs x) * cstarAbs x = supportProj (cstarAbs x) := by
  have ha := isSelfAdjoint_cstarAbs x; have hg := continuousOn_spectrum_real (cstarAbs x) pinvFn
  rw [supportProj_def]
  exact ⟨(by rw [cfc_id ℝ (a := cstarAbs x) ha] : cstarAbs x * _ = cfc (id : ℝ → ℝ) _ * _).trans <|
      (cfc_mul id pinvFn _ continuousOn_id hg).symm.trans <| cfc_congr fun _ _ ↦ by
        dsimp [pinvFn, suppFn]; split_ifs with h <;> simp [h],
    (by rw [cfc_id ℝ (a := cstarAbs x) ha] : _ * cstarAbs x = _ * cfc (id : ℝ → ℝ) _).trans <|
      (cfc_mul pinvFn id _ hg continuousOn_id).symm.trans <| cfc_congr fun _ _ ↦ by
        dsimp [pinvFn, suppFn]; split_ifs with h <;> simp [h]⟩
/-- The canonical `polarPartialIsometry x` satisfies `IsPolarDecomposition x`. -/
theorem isPolarDecomposition_polarPartialIsometry {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (x : A) : IsPolarDecomposition x (polarPartialIsometry x) := by
  obtain ⟨h1, h2⟩ := cstarAbs_mul_pinv x
  have hp := isStarProjection_supportProj (isSelfAdjoint_cstarAbs x)
  refine ⟨by rw [polarPartialIsometry_def, mul_assoc, h2, mul_supportProj_cstarAbs], ?_⟩
  rw [polarPartialIsometry_def, star_mul,
    show star (cfc pinvFn (cstarAbs x)) = cfc pinvFn (cstarAbs x) by rw [← cfc_star]; rfl]
  calc cfc pinvFn (cstarAbs x) * star x * (x * cfc pinvFn (cstarAbs x))
      = (cfc pinvFn (cstarAbs x) * cstarAbs x) * (cstarAbs x * cfc pinvFn (cstarAbs x)) := by
        rw [mul_assoc _ (star x), ← mul_assoc (star x), ← cstarAbs_mul_self x]
        simp only [mul_assoc]
    _ = supportProj (cstarAbs x) := by rw [h2, h1, hp.isIdempotentElem.eq]
/-- Any $u$ satisfying `IsPolarDecomposition x u` coincides with `polarPartialIsometry x`. -/
theorem IsPolarDecomposition.eq_polarPartialIsometry {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] {x u : A} (hu : IsPolarDecomposition x u) :
    u = polarPartialIsometry x := by
  have hp := isStarProjection_supportProj (isSelfAdjoint_cstarAbs x)
  have h0 := star_mul_self_eq_zero.mp <|
    calc star (u * (1 - supportProj (cstarAbs x))) * (u * (1 - supportProj (cstarAbs x)))
        = (1 - supportProj (cstarAbs x)) * (star u * u) * (1 - supportProj (cstarAbs x)) := by
            rw [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = 0 := by rw [hu.2, sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero] at h0
  rw [polarPartialIsometry_def]; nth_rw 1 [hu.1]; rw [mul_assoc, (cstarAbs_mul_pinv x).1, ← h0]
/-- Every polar-decomposition factor $u$ of $x$ is a partial isometry ($u u^* u = u$). -/
theorem IsPolarDecomposition.isPartialIsometry {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    {x u : A} (hu : IsPolarDecomposition x u) : u * star u * u = u := by
  have heq := hu.eq_polarPartialIsometry
  rw [mul_assoc, hu.2]; nth_rw 1 [heq]; rw [polarPartialIsometry_def, mul_assoc,
    show cfc pinvFn (cstarAbs x) * supportProj (cstarAbs x) = cfc pinvFn (cstarAbs x) by
      rw [supportProj_def, ← cfc_mul pinvFn suppFn (cstarAbs x)
        (continuousOn_spectrum_real _ pinvFn) (continuousOn_spectrum_real _ suppFn)]
      exact cfc_congr fun _ _ ↦ by dsimp [pinvFn, suppFn]; split_ifs <;> simp,
    ← polarPartialIsometry_def, ← heq]
/-- Existence and uniqueness of the polar decomposition $x = u |x|$ with $u^* u = s(|x|)$. -/
theorem existsUnique_isPolarDecomposition {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (x : A) : ∃! u : A, IsPolarDecomposition x u :=
  ⟨polarPartialIsometry x, isPolarDecomposition_polarPartialIsometry x,
    fun _ hu ↦ hu.eq_polarPartialIsometry⟩
/-- **Polar decomposition of normalisers.** For a unital inclusion $B \subseteq A$ of
finite-dimensional $C^*$-algebras, if $x \in \mathrm{normalizer}\ B$ has polar decomposition
$x = u |x|$, then $u \in \mathrm{normalizer}\ B$, $u \in \mathrm{groupoidNormalizer}\ B$, and
$|x| \in B$. -/
theorem polar_mem_normalizer_and_cstarAbs_mem {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    {B : StarSubalgebra ℂ A} {x u : A} (hx : x ∈ normalizer B) (hu : IsPolarDecomposition x u) :
    u ∈ normalizer B ∧ u ∈ groupoidNormalizer B ∧ cstarAbs x ∈ B := by
  have : IsClosed (B : Set A) := B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have habs : cstarAbs x ∈ B := cstarAbs_mem_of_mem_normalizer hx
  have hu_norm : u ∈ normalizer B := by
    rw [hu.eq_polarPartialIsometry, polarPartialIsometry_def]
    exact mul_mem_normalizer hx (subset_normalizer B (cfc_mem (𝕜' := ℂ) pinvFn habs))
  exact ⟨hu_norm, ⟨hu_norm, hu.isPartialIsometry⟩, habs⟩

/-! ### Section 3: Span of Unitary and Groupoid Normalisers for Abelian Subalgebras -/

private def projCorner {A : Type*} [NonUnitalCStarAlgebra A] {p : A} (hp : IsStarProjection p) :
    NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | p * x * p = x}
  mul_mem' {x y} hx hy := by
    change p * (x * y) * p = x * y
    calc p * (x * y) * p = (p * x) * (y * p) := by noncomm_ring
      _ = x * y := by
        rw [show p * x = x by rw [← hx, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq],
          show y * p = y by rw [← hy, mul_assoc, hp.isIdempotentElem.eq]]
  add_mem' {x y} hx hy := by change p * (x + y) * p = x + y; rw [mul_add, add_mul, hx, hy]
  zero_mem' := by change p * 0 * p = 0; simp
  smul_mem' c {x} hx := by change p * (c • x) * p = c • x; rw [mul_smul_comm, smul_mul_assoc, hx]
  star_mem' {x} hx := by
    change p * star x * p = star x
    rw [show p * star x * p = star (p * x * p) by simp [mul_assoc, hp.isSelfAdjoint.star_eq], hx]
private lemma isClosed_projCorner {A : Type*} [NonUnitalCStarAlgebra A] {p : A}
    (hp : IsStarProjection p) : IsClosed (projCorner hp : Set A) :=
  isClosed_eq ((continuous_const_mul p).mul_const p) continuous_id
private lemma mul_mem_projCorner {A : Type*} [NonUnitalCStarAlgebra A] {p : A}
    (hp : IsStarProjection p) (y : A) : p * y * p ∈ projCorner hp := by
  change p * (p * y * p) * p = p * y * p
  rw [show p * (p * y * p) * p = (p * p) * y * (p * p) by noncomm_ring, hp.isIdempotentElem.eq]
private noncomputable instance instCStarAlgebraProjCorner {A : Type*} [NonUnitalCStarAlgebra A]
    {p : A} (hp : IsStarProjection p) : CStarAlgebra (projCorner hp) := by
  have : IsClosed (projCorner hp : Set A) := isClosed_projCorner hp
  let instOne : One (projCorner hp) :=
    ⟨⟨p, by simpa [hp.isIdempotentElem.eq] using mul_mem_projCorner hp p⟩⟩
  let instRing : Ring (projCorner hp) :=
    { (inferInstance : NonUnitalRing (projCorner hp)), instOne with
      one_mul := fun x ↦ Subtype.ext (by
        change p * (x : A) = x; rw [← x.2, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq])
      mul_one := fun x ↦ Subtype.ext (by
        change (x : A) * p = x; rw [← x.2, mul_assoc, hp.isIdempotentElem.eq]) }
  let instNormedRing : NormedRing (projCorner hp) :=
    { instRing, (inferInstance : NonUnitalNormedRing (projCorner hp)) with }
  let instAlg : Algebra ℂ (projCorner hp) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let instNormedAlg : NormedAlgebra ℂ (projCorner hp) :=
    { instAlg with norm_smul_le := norm_smul_le }
  exact { instNormedRing, instNormedAlg, (inferInstance : NonUnitalCStarAlgebra (projCorner hp))
    with }
private def rightIdealSub {A : Type*} [CStarAlgebra A] (B : StarSubalgebra ℂ A) (r : A) :
    Submodule ℂ A where
  carrier := {x : A | x ∈ B ∧ x * r = x}
  add_mem' hx hy := ⟨B.add_mem hx.1 hy.1, by rw [add_mul, hx.2, hy.2]⟩
  zero_mem' := ⟨B.zero_mem, by simp⟩
  smul_mem' c {_} hx := ⟨SMulMemClass.smul_mem c hx.1, by rw [smul_mul_assoc, hx.2]⟩
private lemma exists_subproj_of_not_scalar_of_abelian {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] {B : StarSubalgebra ℂ A} (hB : IsAbelianSubalgebra B)
    {r : A} (hrB : r ∈ B) (hr : IsStarProjection r) (hr_ne : r ≠ 0)
    (hnot : ¬ ∀ b ∈ B, ∃ c : ℂ, b * r = c • r) :
    ∃ q ∈ B, IsStarProjection q ∧ q * r = q ∧ q ≠ 0 ∧ q ≠ r := by
  classical
  have : IsClosed (B : Set A) := B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  obtain ⟨a, haB, ha_sa, ha_not⟩ : ∃ a ∈ B, IsSelfAdjoint a ∧ ¬ ∃ c : ℂ, a * r = c • r := by
    by_contra hall; push Not at hall; apply hnot; intro b hb
    let b₁ : A := (2⁻¹ : ℂ) • (b + star b)
    let b₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (b - star b)
    obtain ⟨c₁, hc₁⟩ := hall b₁ (SMulMemClass.smul_mem _ (B.add_mem hb (B.star_mem' hb)))
      (by rw [IsSelfAdjoint]; simp [b₁, star_smul, star_add, add_comm])
    obtain ⟨c₂, hc₂⟩ := hall b₂ (SMulMemClass.smul_mem _ (B.sub_mem hb (B.star_mem' hb)))
      (by rw [IsSelfAdjoint]; simp [b₂, star_smul, neg_mul, smul_sub, sub_eq_add_neg, add_comm])
    have hb_eq : b = b₁ + Complex.I • b₂ := by
      simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
      rw [show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) by
        rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring]; module
    exact ⟨c₁ + Complex.I * c₂, by
      rw [show b * r = b₁ * r + Complex.I • (b₂ * r) by rw [← smul_mul_assoc, ← add_mul, ← hb_eq],
        hc₁, hc₂, smul_smul, ← add_smul]⟩
  let x : A := a * r
  have hxB : x ∈ B := B.mul_mem haB hrB
  have hx_sa : IsSelfAdjoint x := by
    rw [IsSelfAdjoint, star_mul, hr.isSelfAdjoint.star_eq, ha_sa.star_eq, hB r hrB a haB]
  have hxr : x * r = x := by simp [x, mul_assoc, hr.isIdempotentElem.eq]
  let S := (finite_spectrum_real x).toFinset
  have hS : (S : Set ℝ) = spectrum ℝ x := (finite_spectrum_real x).coe_toFinset
  let ind : ℝ → ℝ → ℝ := fun μ ↦ Set.indicator {μ} (fun _ ↦ (1 : ℝ))
  have hind : ∀ μ, ContinuousOn (ind μ) (spectrum ℝ x) := fun _ ↦ continuousOn_spectrum_real x _
  have hsum_pt : ∀ {g : ℝ → ℝ → ℝ} {t : ℝ}, t ∈ spectrum ℝ x →
      (∀ b ∈ S, b ≠ t → g b t = 0) → (∑ μ ∈ S, g μ) t = g t t := fun ht hz ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single _ hz
      (fun hn ↦ (hn (Finset.mem_coe.mp (hS.symm ▸ ht))).elim)]
  have hsum1 : ∑ μ ∈ S, cfc (ind μ) x = 1 := by
    rw [← cfc_sum ind x S (fun μ _ ↦ hind μ), cfc_congr (g := fun _ ↦ (1 : ℝ)) (fun t ht ↦ by
      rw [hsum_pt ht fun b _ hbt ↦ by simp [ind, Ne.symm hbt]]; simp [ind]),
      cfc_const_one (R := ℝ) (a := x) hx_sa]
  have hsumx : ∑ μ ∈ S, (μ : ℂ) • cfc (ind μ) x = x := by
    simp_rw [show ∀ μ : ℝ, (μ : ℂ) • cfc (ind μ) x = cfc (fun t ↦ μ * ind μ t) x from fun μ ↦ by
      rw [Complex.coe_smul, ← cfc_const_mul μ (ind μ) x (hind μ)]]
    rw [← cfc_sum (fun μ t ↦ μ * ind μ t) x S (fun _ _ ↦ continuousOn_spectrum_real x _),
      cfc_congr (g := id) (fun t ht ↦ by
        rw [hsum_pt ht fun b _ hbt ↦ by simp [ind, Ne.symm hbt]]; simp [ind]),
      cfc_id ℝ (a := x) hx_sa]
  let qf : ℝ → A := fun μ ↦ cfc (ind μ) x * r
  have hqf_mem : ∀ μ, qf μ ∈ B := fun μ ↦ mul_mem (cfc_mem (𝕜' := ℂ) (ind μ) hxB) hrB
  have hqf_proj : ∀ μ, IsStarProjection (qf μ) := fun μ ↦ by
    have hpμ : IsStarProjection (cfc (ind μ) x) :=
      ⟨by rw [IsIdempotentElem, ← cfc_mul (ind μ) (ind μ) x (hind μ) (hind μ)]
          exact cfc_congr fun t _ ↦ by by_cases ht : t = μ <;> simp [ind, ht],
       by rw [IsSelfAdjoint, ← cfc_star]; simp [ind]⟩
    have hcomm := hB _ (cfc_mem (𝕜' := ℂ) (ind μ) hxB) r hrB
    exact ⟨by dsimp only [qf]; rw [IsIdempotentElem, ← mul_assoc _ _ r,
                mul_assoc (cfc (ind μ) x) r, ← hcomm, ← mul_assoc, hpμ.isIdempotentElem.eq,
                mul_assoc, hr.isIdempotentElem.eq],
           by rw [IsSelfAdjoint, star_mul, hr.isSelfAdjoint.star_eq, hpμ.isSelfAdjoint.star_eq,
                hcomm.symm]⟩
  have hqf_r : ∀ μ, qf μ * r = qf μ := fun μ ↦ by simp [qf, mul_assoc, hr.isIdempotentElem.eq]
  have hqf_orth : ∀ μ ν, μ ≠ ν → qf μ * qf ν = 0 := fun μ ν hne ↦ by
    have horth_c : cfc (ind μ) x * cfc (ind ν) x = 0 := by
      rw [← cfc_mul (ind μ) (ind ν) x (hind μ) (hind ν), cfc_congr (g := fun _ ↦ (0 : ℝ))
        (fun t _ ↦ by by_cases htm : t = μ <;> simp [ind, htm, hne]), cfc_const_zero]
    rw [show qf μ * qf ν = (cfc (ind μ) x * cfc (ind ν) x) * (r * r) by
      dsimp only [qf]; rw [mul_assoc (cfc (ind μ) x), ← mul_assoc r,
        hB r hrB _ (cfc_mem (𝕜' := ℂ) (ind ν) hxB)]; simp [mul_assoc], horth_c, zero_mul]
  have hqf_sum : ∑ μ ∈ S, qf μ = r := by rw [← Finset.sum_mul, hsum1, one_mul]
  by_contra hno; push Not at hno
  obtain ⟨μ₀, hμ₀S, hμ₀_ne⟩ : ∃ μ ∈ S, qf μ ≠ 0 := by
    by_contra hz; push Not at hz; exact hr_ne (hqf_sum.symm.trans (Finset.sum_eq_zero hz))
  have hμ₀_r : qf μ₀ = r := hno (qf μ₀) (hqf_mem μ₀) (hqf_proj μ₀) (hqf_r μ₀) hμ₀_ne
  refine ha_not ⟨(μ₀ : ℂ), (?_ : ∑ μ ∈ S, (μ : ℂ) • qf μ = x).symm.trans ?_⟩
  · rw [← hxr, ← hsumx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc ..).symm
  · rw [Finset.sum_eq_single μ₀ (fun ν _ hν ↦ ?_) (fun h ↦ (h hμ₀S).elim), hμ₀_r]
    rw [show qf ν = 0 by rw [← hqf_r ν, ← hμ₀_r, hqf_orth ν μ₀ hν], smul_zero]
private lemma exists_minimalProj_decomp_of_abelian_starSubalgebra {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) (hB : IsAbelianSubalgebra B) :
    ∃ (k : ℕ) (e : Fin k → A),
      (∀ i, e i ∈ B) ∧ (∀ i, IsStarProjection (e i)) ∧ (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ (∑ i, e i = 1) ∧
      (∀ i, ∀ b ∈ B, ∃ c : ℂ, b * e i = c • e i) := by
  suffices h : ∀ (d : ℕ) (r : A), r ∈ B → IsStarProjection r →
      Module.finrank ℂ (rightIdealSub B r) = d →
      ∃ (k : ℕ) (e : Fin k → A),
        (∀ i, e i ∈ B) ∧ (∀ i, IsStarProjection (e i)) ∧ (∀ i, e i ≠ 0) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧ (∑ i, e i = r) ∧
        (∀ i, ∀ b ∈ B, ∃ c : ℂ, b * e i = c • e i) from
    h _ 1 B.one_mem (IsStarProjection.one A) rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hrB hr hd
    by_cases hr0 : r = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, by simp [hr0], fun i ↦ i.elim0⟩
    · by_cases hscal : ∀ b ∈ B, ∃ c : ℂ, b * r = c • r
      · exact ⟨1, fun _ ↦ r, fun _ ↦ hrB, fun _ ↦ hr, fun _ ↦ hr0,
          fun i j hne ↦ (hne (Subsingleton.elim i j)).elim, by simp, fun _ ↦ hscal⟩
      · obtain ⟨q, hqB, hq, hqr, hq0, hqne⟩ :=
          exists_subproj_of_not_scalar_of_abelian hB hrB hr hr0 hscal
        have hrq : r * q = q := (hB r hrB q hqB).trans hqr
        let q' : A := r - q
        have hq'B : q' ∈ B := B.sub_mem hrB hqB
        have hq' : IsStarProjection q' :=
          ⟨by dsimp only [q']; rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub,
                hr.isIdempotentElem.eq, hrq, hqr, hq.isIdempotentElem.eq]; abel,
           by dsimp only [q']; rw [IsSelfAdjoint, star_sub, hr.isSelfAdjoint.star_eq,
                hq.isSelfAdjoint.star_eq]⟩
        have hqq' : q * q' = 0 := by simp [q', mul_sub, hqr, hq.isIdempotentElem.eq]
        have hq'q : q' * q = 0 := by simp [q', sub_mul, hrq, hq.isIdempotentElem.eq]
        have hq'r : q' * r = q' := by simp [q', sub_mul, hr.isIdempotentElem.eq, hqr]
        have hlt : ∀ {s t : A}, s * r = s → t ∈ B → t ≠ 0 → t * r = t → t * s = 0 →
            Module.finrank ℂ (rightIdealSub B s) < d := fun {_ t} hsr htB ht0 htr hts ↦
          hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
            (fun _ hx ↦ ⟨hx.1, by rw [← hx.2, mul_assoc, hsr]⟩)
            (fun heq ↦ by
              have hm : t ∈ rightIdealSub B r := ⟨htB, htr⟩
              rw [← heq] at hm; exact ht0 (hm.2.symm.trans hts)))
        obtain ⟨k₁, e₁, heB₁, hp₁, hne₁, horth₁, hsum₁, hsc₁⟩ :=
          ih _ (hlt hqr hq'B (sub_ne_zero.mpr hqne.symm) hq'r hq'q) q hqB hq rfl
        obtain ⟨k₂, e₂, heB₂, hp₂, hne₂, horth₂, hsum₂, hsc₂⟩ :=
          ih _ (hlt hq'r hqB hq0 hqr hqq') q' hq'B hq' rfl
        have h₁_mul : ∀ i, e₁ i * q = e₁ i := fun i ↦ by
          rw [← hsum₁, Finset.mul_sum, Finset.sum_eq_single i
            (fun m _ hmi ↦ horth₁ i m hmi.symm) (fun h ↦ (h (Finset.mem_univ i)).elim),
            (hp₁ i).isIdempotentElem.eq]
        have h₂_mul : ∀ j, q' * e₂ j = e₂ j := fun j ↦ by
          rw [← hsum₂, Finset.sum_mul, Finset.sum_eq_single j
            (fun m _ hmj ↦ horth₂ m j hmj) (fun h ↦ (h (Finset.mem_univ j)).elim),
            (hp₂ j).isIdempotentElem.eq]
        refine ⟨k₁ + k₂, Fin.append e₁ e₂,
          fun k ↦ Fin.addCases (fun i ↦ by simpa using heB₁ i) (fun j ↦ by simpa using heB₂ j) k,
          fun k ↦ Fin.addCases (fun i ↦ by simpa using hp₁ i) (fun j ↦ by simpa using hp₂ j) k,
          fun k ↦ Fin.addCases (fun i ↦ by simpa using hne₁ i) (fun j ↦ by simpa using hne₂ j) k,
          fun k l ↦ ?_,
          by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hsum₁, hsum₂, q'],
          fun k ↦ Fin.addCases (fun i ↦ by simpa using hsc₁ i) (fun j ↦ by simpa using hsc₂ j) k⟩
        refine Fin.addCases (fun i ↦ Fin.addCases (fun j hne ↦ ?_) (fun j _ ↦ ?_) l)
          (fun i ↦ Fin.addCases (fun j _ ↦ ?_) (fun j hne ↦ ?_) l) k
        · simpa [Fin.append_left] using horth₁ i j fun h ↦ hne (congrArg (Fin.castAdd k₂) h)
        · simp only [Fin.append_left, Fin.append_right]
          rw [← h₁_mul i, ← h₂_mul j, mul_assoc (e₁ i), ← mul_assoc q, hqq', zero_mul, mul_zero]
        · simp only [Fin.append_right, Fin.append_left]
          rw [← (hB _ (heB₂ i) q' hq'B).trans (h₂_mul i),
            ← (hB q hqB _ (heB₁ j)).trans (h₁_mul j), mul_assoc (e₂ i), ← mul_assoc q', hq'q,
            zero_mul, mul_zero]
        · simpa [Fin.append_right] using horth₂ i j fun h ↦ hne (congrArg (Fin.natAdd k₁) h)
private lemma proj_mul_atom_eq_zero_or_self {A : Type*} [CStarAlgebra A] {B : StarSubalgebra ℂ A}
    (hB : IsAbelianSubalgebra B) {q e : A} (hqB : q ∈ B) (hq : IsStarProjection q)
    (heB : e ∈ B) (he : IsStarProjection e) (hene : e ≠ 0)
    (hscal : ∀ b ∈ B, ∃ c : ℂ, b * e = c • e) : q * e = 0 ∨ q * e = e := by
  obtain ⟨c, hc⟩ := hscal q hqB
  have hqe_idem : (q * e) * (q * e) = q * e := by
    calc (q * e) * (q * e) = (q * q) * (e * e) := by
          rw [mul_assoc q e, ← mul_assoc e, hB e heB q hqB]; simp [mul_assoc]
      _ = q * e := by rw [hq.isIdempotentElem.eq, he.isIdempotentElem.eq]
  rw [hc, smul_mul_assoc, mul_smul_comm, smul_smul, he.isIdempotentElem.eq] at hqe_idem
  have hc0 : (c * c - c) • e = 0 := by rw [sub_smul, hqe_idem, sub_self]
  rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hc0).resolve_right hene :
      c * (c - 1) = 0) with rfl | hc1
  · left; simp [hc]
  · right; simp [hc, sub_eq_zero.mp hc1]
private lemma mem_unitaryNormalizer_of_unitary_conj_atoms {A : Type*} [CStarAlgebra A]
    {B : StarSubalgebra ℂ A} {k : ℕ} {e : Fin k → A} (he_sum : ∑ i, e i = 1)
    (he_scal : ∀ i, ∀ b ∈ B, ∃ c : ℂ, b * e i = c • e i) {u : A} (hu_unit : u ∈ unitary A)
    (hconj1 : ∀ i, u * e i * star u ∈ B) (hconj2 : ∀ i, star u * e i * u ∈ B) :
    u ∈ unitaryNormalizer B := by
  rw [unitaryNormalizer_eq_unitary_inter_normalizer]
  have hspan : ∀ (x y : A), (∀ i, x * e i * y ∈ B) → ∀ b ∈ B, x * b * y ∈ B :=
    fun x y hxy b hb ↦ by
      rw [show b = ∑ i, b * e i by rw [← Finset.mul_sum, he_sum, mul_one],
        Finset.mul_sum, Finset.sum_mul]
      refine B.sum_mem fun i _ ↦ ?_
      obtain ⟨c, hc⟩ := he_scal i b hb
      rw [hc, mul_smul_comm, smul_mul_assoc]; exact SMulMemClass.smul_mem c (hxy i)
  exact ⟨hu_unit, hspan u (star u) hconj1, hspan (star u) u hconj2⟩

/-- **Linear-span coincidence for unital abelian subalgebras.** For any unital inclusion
$B \subseteq A$ of finite-dimensional $C^*$-algebras with $B$ abelian, the linear spans of the
unitary normaliser and the groupoid normaliser coincide. -/
theorem span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) (hB : IsAbelianSubalgebra B) :
    Submodule.span ℂ (unitaryNormalizer B) = Submodule.span ℂ (groupoidNormalizer B) := by
  classical
  refine le_antisymm (Submodule.span_mono unitaryNormalizer_subset_groupoidNormalizer) ?_
  rw [Submodule.span_le]; intro v hv
  obtain ⟨k, e, heB, he_proj, he_ne, he_orth, he_sum, he_scal⟩ :=
    exists_minimalProj_decomp_of_abelian_starSubalgebra B hB
  rw [show v = ∑ j, v * e j by rw [← Finset.mul_sum, he_sum, mul_one]]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  let p : A := star v * v
  rcases proj_mul_atom_eq_zero_or_self hB (star_mul_self_mem_of_mem_groupoidNormalizer hv)
    (isStarProjection_star_mul_self_of_partialIsometry hv.2) (heB j) (he_proj j) (he_ne j)
    (he_scal j) with hp0 | hpej
  · rw [show v * e j = 0 by
      nth_rw 1 [← hv.2]; rw [mul_assoc, mul_assoc v, ← mul_assoc (star v), hp0, mul_zero]]
    exact Submodule.zero_mem _
  · let w : A := v * e j
    have hw_ej : w * e j = w := by simp [w, mul_assoc, (he_proj j).isIdempotentElem.eq]
    have hstarw_w : star w * w = e j := by
      calc star w * w = e j * (p * e j) := by
            simp [w, p, star_mul, (he_proj j).isSelfAdjoint.star_eq, mul_assoc]
        _ = e j := by rw [hpej, (he_proj j).isIdempotentElem.eq]
    have hw_pi : w * star w * w = w := by rw [mul_assoc, hstarw_w, hw_ej]
    let q : A := w * star w
    have hqB : q ∈ B := by
      rw [show q = v * e j * star v by
        calc q = v * (e j * e j) * star v := by
              simp [q, w, star_mul, (he_proj j).isSelfAdjoint.star_eq, mul_assoc]
          _ = v * e j * star v := by rw [(he_proj j).isIdempotentElem.eq]]
      exact hv.1.1 (e j) (heB j)
    have hq_proj : IsStarProjection q := isStarProjection_mul_star_self_of_partialIsometry hw_pi
    have hq_ne : q ≠ 0 := fun hq0 ↦ he_ne j <| by
      have hw0 : w = 0 := by rw [← hw_pi, show w * star w = q from rfl, hq0, zero_mul]
      rw [← hstarw_w, hw0, mul_zero]
    obtain ⟨m, hqm_ne⟩ : ∃ m, q * e m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq_ne ((by rw [← Finset.mul_sum, he_sum, mul_one] : q = ∑ m, q * e m).trans
        (Finset.sum_eq_zero fun m _ ↦ hall m))
    have hqm_eq : q * e m = e m :=
      (proj_mul_atom_eq_zero_or_self hB hqB hq_proj (heB m) (he_proj m) (he_ne m)
        (he_scal m)).resolve_left hqm_ne
    have hw_starw : w * star w = e m := by
      obtain ⟨c, hc⟩ := he_scal j (star v * e m * v) (hv.1.2 (e m) (heB m))
      have hwbw : star w * e m * w = c • e j := by
        calc star w * e m * w = e j * ((star v * e m * v) * e j) := by
              simp [w, star_mul, (he_proj j).isSelfAdjoint.star_eq, mul_assoc]
          _ = c • e j := by rw [hc, mul_smul_comm, (he_proj j).isIdempotentElem.eq]
      have hqbq : e m = c • q := by
        calc e m = e m * q := ((hB (e m) (heB m) q hqB).trans hqm_eq).symm
          _ = (q * e m) * q := by rw [hqm_eq]
          _ = w * (star w * e m * w) * star w := by dsimp only [q]; simp only [mul_assoc]
          _ = c • q := by rw [hwbw, mul_smul_comm, smul_mul_assoc, hw_ej]
      have hidem := (he_proj m).isIdempotentElem.eq
      rw [hqbq, smul_mul_assoc, mul_smul_comm, smul_smul, hq_proj.isIdempotentElem.eq] at hidem
      have hc0 : (c * c - c) • q = 0 := by rw [sub_smul, hidem, sub_self]
      rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hc0).resolve_right hq_ne :
          c * (c - 1) = 0) with rfl | hc1
      · rw [zero_smul] at hqbq; exact (he_ne m hqbq).elim
      · rw [sub_eq_zero.mp hc1, one_smul] at hqbq; exact hqbq.symm
    have hem_w : e m * w = w := by rw [← hw_starw]; exact hw_pi
    have hw_ei : ∀ i, i ≠ j → w * e i = 0 := fun i hij ↦ by
      simp [w, mul_assoc, he_orth j i hij.symm]
    have hei_w : ∀ i, i ≠ m → e i * w = 0 := fun i him ↦ by
      rw [← hem_w, ← mul_assoc, he_orth i m him, zero_mul]
    have hstarw_ei : ∀ i, i ≠ m → star w * e i = 0 := fun i him ↦ by
      simpa [star_mul, (he_proj i).isSelfAdjoint.star_eq] using congrArg star (hei_w i him)
    have hei_starw : ∀ i, i ≠ j → e i * star w = 0 := fun i hij ↦ by
      simpa [star_mul, (he_proj i).isSelfAdjoint.star_eq] using congrArg star (hw_ei i hij)
    have hstarw_em : star w * e m = star w := by
      simpa [star_mul, (he_proj m).isSelfAdjoint.star_eq] using congrArg star hem_w
    have hej_starw : e j * star w = star w := by
      simpa [star_mul, (he_proj j).isSelfAdjoint.star_eq] using congrArg star hw_ej
    by_cases hmj : m = j
    · subst hmj
      let r : A := 1 - e m
      have hr_sa : star r = r := by simp [r, (he_proj m).isSelfAdjoint.star_eq]
      have hr_sq : r * r = r := by simp [r, sub_mul, mul_sub, (he_proj m).isIdempotentElem.eq]
      have hdiag : ∀ (x : A), x * star x = e m → x * e m = x →
          (∀ i, i ≠ m → x * e i = 0 ∧ e i * star x = 0) →
          (x + r) * star (x + r) = 1 ∧ ∀ i, (x + r) * e i * star (x + r) ∈ B := by
        intro x hxx hxem hxo
        have hxr : x * r = 0 := by simp [r, mul_sub, hxem]
        have hrxs : r * star x = 0 := by
          have h1 : e m * star x = star x := by
            simpa [star_mul, (he_proj m).isSelfAdjoint.star_eq] using congrArg star hxem
          simp [r, sub_mul, h1]
        refine ⟨by rw [star_add, hr_sa, add_mul, mul_add, mul_add, hxx, hxr, hrxs, hr_sq]
                   simp [r], fun i ↦ ?_⟩
        by_cases him : i = m
        · subst him
          rw [add_mul, hxem, show r * e i = 0 by simp [r, sub_mul, (he_proj i).isIdempotentElem.eq],
            add_zero, star_add, hr_sa, mul_add, hxx, hxr, add_zero]; exact heB i
        · rw [add_mul, (hxo i him).1, zero_add,
            show r * e i = e i by simp [r, sub_mul, he_orth m i (Ne.symm him)], star_add, hr_sa,
            mul_add, (hxo i him).2, zero_add,
            show e i * r = e i by simp [r, mul_sub, he_orth i m him]]; exact heB i
      have hu_mem : ∀ (c : ℂ), c * star c = 1 → c • w + r ∈ unitaryNormalizer B := fun c hc ↦ by
        have hcs : star c * c = 1 := by rw [mul_comm, hc]
        obtain ⟨h1, hc1⟩ := hdiag (c • w)
          (by rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul, hw_starw])
          (by rw [smul_mul_assoc, hw_ej])
          (fun i him ↦ ⟨by rw [smul_mul_assoc, hw_ei i him, smul_zero],
            by rw [star_smul, mul_smul_comm, hei_starw i him, smul_zero]⟩)
        obtain ⟨h2, hc2⟩ := hdiag (star c • star w)
          (by rw [star_smul, star_star, star_star, smul_mul_assoc, mul_smul_comm, smul_smul,
                hcs, one_smul, hstarw_w]) (by rw [smul_mul_assoc, hstarw_em])
          (fun i him ↦ ⟨by rw [smul_mul_assoc, hstarw_ei i him, smul_zero],
            by rw [star_smul, star_star, star_star, mul_smul_comm, hei_w i him, smul_zero]⟩)
        have hst : star (c • w + r) = star c • star w + r := by rw [star_add, star_smul, hr_sa]
        exact mem_unitaryNormalizer_of_unitary_conj_atoms he_sum he_scal
          (Unitary.mem_iff.mpr ⟨by simpa [hst, star_add, star_smul, hr_sa] using h2, h1⟩) hc1
          fun i ↦ by simpa [hst, star_add, star_smul, hr_sa] using hc2 i
      rw [show v * e m = w from rfl,
        show w = (2⁻¹ : ℂ) • ((1 : ℂ) • w + r) - (2⁻¹ : ℂ) • ((-1 : ℂ) • w + r) by
          simp only [one_smul, neg_one_smul, smul_add, smul_neg]; module]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (hu_mem 1 (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (hu_mem (-1) (by simp))))
    · have hww : w * w = 0 := by
        nth_rw 1 [← hw_ej]; rw [mul_assoc w, hei_w j (Ne.symm hmj), mul_zero]
      have hstarw_starw : star w * star w = 0 := by simpa [star_mul] using congrArg star hww
      let r : A := 1 - e j - e m
      have hr_sa : star r = r := by
        simp [r, (he_proj j).isSelfAdjoint.star_eq, (he_proj m).isSelfAdjoint.star_eq]
      have hr_sq : r * r = r := by
        calc (1 - e j - e m) * (1 - e j - e m)
            = 1 - e j - e m - e j + e j * e j + e j * e m - e m + e m * e j + e m * e m := by
              noncomm_ring
          _ = 1 - e j - e m := by
              rw [(he_proj j).isIdempotentElem.eq, (he_proj m).isIdempotentElem.eq,
                he_orth j m (Ne.symm hmj), he_orth m j hmj]; abel
      have hwr : w * r = 0 := by simp [r, mul_sub, hw_ej, hw_ei m hmj]
      have hrw : r * w = 0 := by simp [r, sub_mul, hei_w j (Ne.symm hmj), hem_w]
      have hstarwr : star w * r = 0 := by simp [r, mul_sub, hstarw_ei j (Ne.symm hmj), hstarw_em]
      have hrstarw : r * star w = 0 := by simp [r, sub_mul, hej_starw, hei_starw m hmj]
      let u : ℂ → A := fun z ↦ z • w + star z • star w + r
      have hu_mem : ∀ z : ℂ, z * star z = 1 → u z ∈ unitaryNormalizer B := fun z hz ↦ by
        have hzs : star z * z = 1 := by rw [mul_comm, hz]
        have hu_sa : star (u z) = u z := by
          simp only [u, star_add, star_smul, star_star, hr_sa]; abel
        have hu_sq : u z * u z = 1 := by
          dsimp only [u]
          rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
            smul_mul_assoc, mul_smul_comm, smul_smul, hww, smul_zero, smul_mul_assoc, mul_smul_comm,
            smul_smul, hz, one_smul, hw_starw, smul_mul_assoc, hwr, smul_zero, smul_mul_assoc,
            mul_smul_comm, smul_smul, hzs, one_smul, hstarw_w, smul_mul_assoc, mul_smul_comm,
            smul_smul, hstarw_starw, smul_zero, smul_mul_assoc, hstarwr, smul_zero, mul_smul_comm,
            hrw, smul_zero, mul_smul_comm, hrstarw, smul_zero, hr_sq]; dsimp only [r]; abel
        have hconj : ∀ i, u z * e i * u z ∈ B := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            rw [show u z * e i = z • w by
              dsimp only [u]; rw [add_mul, add_mul, smul_mul_assoc, hw_ej, smul_mul_assoc,
                hstarw_ei i (Ne.symm hmj), smul_zero,
                show r * e i = 0 by simp [r, sub_mul, (he_proj i).isIdempotentElem.eq,
                  he_orth m i hmj], add_zero, add_zero]]
            dsimp only [u]; rw [mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hww,
              smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul, hz, one_smul, hw_starw,
              smul_mul_assoc, hwr, smul_zero, zero_add, add_zero]; exact heB m
          · by_cases him : i = m
            · subst him
              rw [show u z * e i = star z • star w by
                dsimp only [u]; rw [add_mul, add_mul, smul_mul_assoc, hw_ei i hmj, smul_zero,
                  zero_add, smul_mul_assoc, hstarw_em,
                  show r * e i = 0 by simp [r, sub_mul, (he_proj i).isIdempotentElem.eq,
                    he_orth j i (Ne.symm hmj)], add_zero]]
              dsimp only [u]; rw [mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hzs,
                one_smul, hstarw_w, smul_mul_assoc, mul_smul_comm, smul_smul, hstarw_starw,
                smul_zero, smul_mul_assoc, hstarwr, smul_zero, add_zero, add_zero]; exact heB j
            · rw [show u z * e i = e i by
                dsimp only [u]; rw [add_mul, add_mul, smul_mul_assoc, hw_ei i hij, smul_zero,
                  smul_mul_assoc, hstarw_ei i him, smul_zero, add_zero, zero_add,
                  show r * e i = e i by simp [r, sub_mul, he_orth j i (Ne.symm hij),
                    he_orth m i (Ne.symm him)]]]
              dsimp only [u]; rw [mul_add, mul_add, mul_smul_comm, hei_w i him, smul_zero,
                mul_smul_comm, hei_starw i hij, smul_zero, add_zero, zero_add,
                show e i * r = e i by simp [r, mul_sub, he_orth i j hij, he_orth i m him]]
              exact heB i
        exact mem_unitaryNormalizer_of_unitary_conj_atoms he_sum he_scal
          (Unitary.mem_iff.mpr ⟨by rw [hu_sa, hu_sq], by rw [hu_sa, hu_sq]⟩)
          (fun i ↦ by rw [hu_sa]; exact hconj i) (fun i ↦ by rw [hu_sa]; exact hconj i)
      rw [show v * e j = w from rfl, show w = (4⁻¹ : ℂ) • u 1 - (4⁻¹ : ℂ) • u (-1) -
          (4⁻¹ * Complex.I) • u Complex.I + (4⁻¹ * Complex.I) • u (-Complex.I) by
        simp only [u, map_one, map_neg, Complex.star_def, Complex.conj_I,
          smul_add, smul_smul, mul_neg, neg_neg, mul_assoc, Complex.I_mul_I, mul_one]; module]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (hu_mem 1 (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (hu_mem (-1) (by simp)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (hu_mem Complex.I (by simp [Complex.conj_I, Complex.I_mul_I])))))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (hu_mem (-Complex.I) (by simp [Complex.conj_I, Complex.I_mul_I]))))

private lemma exists_identity_proj_of_nonUnitalStarSubalgebra {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : NonUnitalStarSubalgebra ℂ A) :
    ∃ p ∈ B, IsStarProjection p ∧ ∀ b ∈ B, p * b = b ∧ b * p = b := by
  have : IsClosed (B : Set A) := B.toNonUnitalSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  suffices h : ∀ (d : ℕ) (p : A) (_ : p ∈ B) (hp : IsStarProjection p),
      Module.finrank ℂ A - Module.finrank ℂ (projCorner hp).toNonUnitalSubalgebra.toSubmodule = d →
      ∃ q ∈ B, IsStarProjection q ∧ ∀ b ∈ B, q * b = b ∧ b * q = b from
    h _ 0 B.zero_mem (IsStarProjection.zero A) rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hpB hp hd
    by_cases hall : ∀ x ∈ B, (1 - p) * x * (1 - p) = 0
    · refine ⟨p, hpB, hp, fun b hb ↦ ⟨?_, ?_⟩⟩
      · have h2 : (1 - p) * b = 0 := star_eq_zero.mp <| star_mul_self_eq_zero.mp <| by
          simpa [star_mul, star_sub, hp.isSelfAdjoint.star_eq, mul_assoc] using
            hall _ (B.mul_mem hb (B.star_mem' hb))
        rw [sub_mul, one_mul, sub_eq_zero] at h2; exact h2.symm
      · have h2 : b * (1 - p) = 0 := star_mul_self_eq_zero.mp <| by
          simpa [star_mul, star_sub, hp.isSelfAdjoint.star_eq, mul_assoc] using
            hall _ (B.mul_mem (B.star_mem' hb) hb)
        rw [mul_sub, mul_one, sub_eq_zero] at h2; exact h2.symm
    · push Not at hall; obtain ⟨x, hxB, hy_ne⟩ := hall
      let y : A := (1 - p) * x * (1 - p)
      have hyB : y ∈ B := by
        rw [show y = x - p * x - x * p + p * x * p by simp [y, sub_mul, mul_sub]; abel]
        exact B.add_mem (B.sub_mem (B.sub_mem hxB (B.mul_mem hpB hxB)) (B.mul_mem hxB hpB))
          (B.mul_mem (B.mul_mem hpB hxB) hpB)
      let a : A := star y * y
      have haB : a ∈ B := B.mul_mem (B.star_mem' hyB) hyB
      have ha_ne : a ≠ 0 := star_mul_self_eq_zero.not.mpr hy_ne
      have ha_sa : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self y
      have hp1 : IsStarProjection (1 - p) := hp.one_sub
      have : IsClosed (projCorner hp1 : Set A) := isClosed_projCorner hp1
      have ha_corner : a ∈ projCorner hp1 := by
        change (1 - p) * (star y * y) * (1 - p) = star y * y
        rw [show (1 - p) * (star y * y) * (1 - p) = star (y * (1 - p)) * (y * (1 - p)) by
          simp [star_mul, hp1.isSelfAdjoint.star_eq, mul_assoc],
          show y * (1 - p) = y by simp [y, mul_assoc, hp1.isIdempotentElem.eq]]
      let q : A := supportProj a
      have hq_cfcₙ : q = cfcₙ suppFn a := (cfcₙ_eq_cfc
        (hf := continuousOn_quasispectrum_real a suppFn) (hf0 := by simp [suppFn])).symm
      have hqB : q ∈ B := hq_cfcₙ ▸ cfcₙ_mem (𝕜' := ℂ) suppFn haB
      have hq_corner : (1 - p) * q * (1 - p) = q := hq_cfcₙ ▸ cfcₙ_mem (𝕜' := ℂ) suppFn ha_corner
      have hq : IsStarProjection q := isStarProjection_supportProj ha_sa
      have hq_ne : q ≠ 0 := fun hq0 ↦ ha_ne (by
        rw [← supportProj_mul_self ha_sa, show supportProj a = q from rfl, hq0, zero_mul])
      have hpq : p * q = 0 := by
        rw [← hq_corner, show p * ((1 - p) * q * (1 - p)) = (p - p * p) * (q * (1 - p)) by
          noncomm_ring, hp.isIdempotentElem.eq, sub_self, zero_mul]
      have hqp : q * p = 0 := by
        simpa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hpq
      let p' : A := p + q
      have hp' : IsStarProjection p' :=
        ⟨by rw [IsIdempotentElem, add_mul, mul_add, mul_add, hp.isIdempotentElem.eq,
              hq.isIdempotentElem.eq, hpq, hqp, add_zero, zero_add],
         by rw [IsSelfAdjoint, star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩
      have hlt_sub : (projCorner hp).toNonUnitalSubalgebra.toSubmodule <
          (projCorner hp').toNonUnitalSubalgebra.toSubmodule := by
        refine lt_of_le_of_ne (fun z hz ↦ ?_) (fun heq ↦ ?_)
        · change (p + q) * z * (p + q) = z
          have hzpz : p * z * p = z := hz
          have hpz : p * z = z := by rw [← hzpz, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
          have hzp : z * p = z := by rw [← hzpz, mul_assoc, hp.isIdempotentElem.eq]
          rw [add_mul, hpz, show q * z = 0 by rw [← hpz, ← mul_assoc, hqp, zero_mul], add_zero,
            mul_add, hzp, show z * q = 0 by rw [← hzp, mul_assoc, hpq, mul_zero], add_zero]
        · have hq_in_p' : q ∈ (projCorner hp').toNonUnitalSubalgebra.toSubmodule := by
            change (p + q) * q * (p + q) = q; rw [add_mul, hpq, hq.isIdempotentElem.eq, zero_add,
              mul_add, hqp, hq.isIdempotentElem.eq, zero_add]
          rw [← heq] at hq_in_p'
          exact hq_ne ((by rw [hpq, zero_mul] : p * q * p = 0).symm.trans hq_in_p').symm
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hfin_le := Submodule.finrank_le (projCorner hp').toNonUnitalSubalgebra.toSubmodule
      exact ih _ (hd ▸ Nat.sub_lt_sub_left (lt_of_lt_of_le hfin_lt hfin_le) hfin_lt)
        p' (B.add_mem hpB hqB) hp' rfl

/-- **Linear-span coincidence for possibly non-unital abelian subalgebras.** For any inclusion
$B \subseteq A$ of finite-dimensional $C^*$-algebras with $B$ abelian (not necessarily containing
$1_A$), the linear spans of the unitary normaliser and the groupoid normaliser coincide. -/
theorem span_unitaryNormalizer_eq_span_groupoidNormalizer_of_nonUnital_abelian
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : NonUnitalStarSubalgebra ℂ A) (hB : IsAbelianSubalgebra B) :
    Submodule.span ℂ (unitaryNormalizer B) = Submodule.span ℂ (groupoidNormalizer B) := by
  refine le_antisymm (Submodule.span_mono unitaryNormalizer_subset_groupoidNormalizer) ?_
  obtain ⟨p, hpB, hp, hp_id⟩ := exists_identity_proj_of_nonUnitalStarSubalgebra B
  let q : A := 1 - p
  have hq : IsStarProjection q := hp.one_sub
  have hpq : p * q = 0 := by simp [q, mul_sub, hp.isIdempotentElem.eq]
  have hqp : q * p = 0 := by simp [q, sub_mul, hp.isIdempotentElem.eq]
  have hqb : ∀ b ∈ B, q * b = 0 ∧ b * q = 0 := fun b hb ↦
    ⟨by simp [q, sub_mul, (hp_id b hb).1], by simp [q, mul_sub, (hp_id b hb).2]⟩
  have horth_u : ∀ {r s : A} (hr : IsStarProjection r) (_ : IsStarProjection s),
      r * s = 0 → s * r = 0 → ∀ u : projCorner hr,
        r * (u : A) = (u : A) ∧ (u : A) * r = (u : A) ∧ (u : A) * s = 0 ∧ s * (u : A) = 0 ∧
        star (u : A) * s = 0 ∧ s * star (u : A) = 0 := fun {r s} hr hs hrs hsr u ↦ by
    have hru : r * (u : A) = (u : A) := by
      rw [← u.2, ← mul_assoc, ← mul_assoc, hr.isIdempotentElem.eq]
    have hur : (u : A) * r = (u : A) := by rw [← u.2, mul_assoc, hr.isIdempotentElem.eq]
    have hus : (u : A) * s = 0 := by rw [← hur, mul_assoc, hrs, mul_zero]
    have hsu : s * (u : A) = 0 := by rw [← hru, ← mul_assoc, hsr, zero_mul]
    exact ⟨hru, hur, hus, hsu,
      by simpa [star_mul, hs.isSelfAdjoint.star_eq] using congrArg star hsu,
      by simpa [star_mul, hs.isSelfAdjoint.star_eq] using congrArg star hus⟩
  have hunit_sum : ∀ {r s : A} (hr : IsStarProjection r) (_ : IsStarProjection s),
      r + s = 1 → r * s = 0 → s * r = 0 → ∀ u ∈ unitary (projCorner hr),
        ((u : A) + s) ∈ unitary A := fun {r s} hr hs hrs1 hrs hsr u hu ↦ by
    obtain ⟨_, _, hus, hsu, hst_s, hs_st⟩ := horth_u hr hs hrs hsr u
    obtain ⟨hul, hur'⟩ := Unitary.mem_iff.mp hu
    have hulA : star (u : A) * (u : A) = r := congrArg Subtype.val hul
    have hurA : (u : A) * star (u : A) = r := congrArg Subtype.val hur'
    exact Unitary.mem_iff.mpr
      ⟨by rw [star_add, hs.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add, hulA, hst_s, hsu,
            hs.isIdempotentElem.eq, add_zero, zero_add, hrs1],
       by rw [star_add, hs.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add, hurA, hus, hs_st,
            hs.isIdempotentElem.eq, add_zero, zero_add, hrs1]⟩
  have hrefl_mem : p - q ∈ unitaryNormalizer B := by
    rw [unitaryNormalizer_eq_unitary_inter_normalizer]
    have hsa : star (p - q) = p - q := by
      rw [star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
    have hsq : (p - q) * (p - q) = 1 := by
      rw [show (p - q) * (p - q) = p * p - p * q - q * p + q * q by noncomm_ring,
        hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp]; dsimp only [q]; abel
    have hconj : ∀ b ∈ B, (p - q) * b * (p - q) = b := fun b hb ↦ by
      rw [sub_mul, (hp_id b hb).1, (hqb b hb).1, sub_zero, mul_sub, (hp_id b hb).2,
        (hqb b hb).2, sub_zero]
    exact ⟨Unitary.mem_iff.mpr ⟨by rw [hsa, hsq], by rw [hsa, hsq]⟩,
      fun b hb ↦ by rw [hsa, hconj b hb]; exact hb, fun b hb ↦ by rw [hsa, hconj b hb]; exact hb⟩
  have hone_mem : (1 : A) ∈ unitaryNormalizer B := one_mem_unitaryNormalizer B
  have hp_span : p ∈ Submodule.span ℂ (unitaryNormalizer B) := by
    rw [show p = (2⁻¹ : ℂ) • (1 : A) + (2⁻¹ : ℂ) • (p - q) by simp only [q]; module]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hone_mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span hrefl_mem))
  have hq_span : q ∈ Submodule.span ℂ (unitaryNormalizer B) :=
    Submodule.sub_mem _ (Submodule.subset_span hone_mem) hp_span
  let A₁ := projCorner hp
  let A₀ := projCorner hq
  have : FiniteDimensional ℂ A₁ := FiniteDimensional.of_injective
    A₁.toNonUnitalSubalgebra.toSubmodule.subtype Subtype.coe_injective
  let B₁ : StarSubalgebra ℂ A₁ :=
    { carrier := {x : A₁ | (x : A) ∈ B}, mul_mem' := fun hx hy ↦ B.mul_mem hx hy,
      one_mem' := hpB, add_mem' := fun hx hy ↦ B.add_mem hx hy, zero_mem' := B.zero_mem,
      algebraMap_mem' := fun c ↦ B.smul_mem c hpB, star_mem' := fun hx ↦ B.star_mem' hx }
  have hB₁_abel : IsAbelianSubalgebra B₁ := fun x hx y hy ↦ Subtype.ext (hB x.1 hx y.1 hy)
  have hu₁_lift : ∀ u₁ ∈ unitaryNormalizer B₁, (u₁ : A) + q ∈ unitaryNormalizer B := by
    intro u₁ hu₁; rw [unitaryNormalizer_eq_unitary_inter_normalizer] at hu₁ ⊢
    refine ⟨hunit_sum hp hq (by dsimp only [q]; abel) hpq hqp u₁ hu₁.1,
      fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rw [star_add, hq.isSelfAdjoint.star_eq, add_mul, (hqb b hb).1, add_zero,
        mul_add, mul_assoc _ b q, (hqb b hb).2, mul_zero, add_zero]
      exact hu₁.2.1 ⟨b, by change p * b * p = b; rw [(hp_id b hb).1, (hp_id b hb).2]⟩ hb
    · rw [star_add, hq.isSelfAdjoint.star_eq, add_mul, (hqb b hb).1, add_zero,
        mul_add, mul_assoc _ b q, (hqb b hb).2, mul_zero, add_zero]
      exact hu₁.2.2 ⟨b, by change p * b * p = b; rw [(hp_id b hb).1, (hp_id b hb).2]⟩ hb
  have hu₀_lift : ∀ u₀ ∈ unitary A₀, (u₀ : A) + p ∈ unitaryNormalizer B := by
    intro u₀ hu₀; rw [unitaryNormalizer_eq_unitary_inter_normalizer]
    obtain ⟨hqu₀, hu₀q, _, _, hst_p, hp_st⟩ := horth_u hq hp hqp hpq u₀
    refine ⟨hunit_sum hq hp (by dsimp only [q]; abel) hqp hpq u₀ hu₀,
      fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rw [star_add, hp.isSelfAdjoint.star_eq, add_mul,
        show (u₀ : A) * b = 0 by rw [← hu₀q, mul_assoc, (hqb b hb).1, mul_zero],
        (hp_id b hb).1, zero_add, mul_add,
        show b * star (u₀ : A) = 0 by rw [← (hp_id b hb).2, mul_assoc, hp_st, mul_zero],
        (hp_id b hb).2, zero_add]; exact hb
    · rw [star_add, hp.isSelfAdjoint.star_eq, add_mul,
        show star (u₀ : A) * b = 0 by rw [← (hp_id b hb).1, ← mul_assoc, hst_p, zero_mul],
        (hp_id b hb).1, zero_add, mul_add,
        show b * (u₀ : A) = 0 by rw [← hqu₀, ← mul_assoc, (hqb b hb).2, zero_mul],
        (hp_id b hb).2, zero_add]; exact hb
  have hlift_span : ∀ {r s : A} (hr : IsStarProjection r) (M : Set (projCorner hr)),
      s ∈ Submodule.span ℂ (unitaryNormalizer B) →
      (∀ u ∈ M, (u : A) + s ∈ unitaryNormalizer B) →
      ∀ w ∈ Submodule.span ℂ M, (w : A) ∈ Submodule.span ℂ (unitaryNormalizer B) :=
    fun {r s} hr M hs_sp hM w hw ↦ by
      let ι : projCorner hr →ₗ[ℂ] A := (projCorner hr).toNonUnitalSubalgebra.toSubmodule.subtype
      change ι w ∈ Submodule.span ℂ (unitaryNormalizer B)
      refine Submodule.span_induction
        (p := fun x _ ↦ ι x ∈ Submodule.span ℂ (unitaryNormalizer B)) (fun u hu ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hw
      rw [show ι u = ((u : A) + s) - s by change (u : A) = ((u : A) + s) - s; abel]
      exact Submodule.sub_mem _ (Submodule.subset_span (hM u hu)) hs_sp
  rw [Submodule.span_le]; intro v hv
  have hqv_p : q * v * p = 0 := by
    refine star_eq_zero.mp (star_mul_self_eq_zero.mp ?_); rw [star_star]
    calc (q * v * p) * star (q * v * p) = q * v * (p * p) * star v * q := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
      _ = (q * (v * p * star v)) * q := by rw [hp.isIdempotentElem.eq]; simp only [mul_assoc]
      _ = 0 := by rw [(hqb _ (hv.1.1 p hpB)).1, zero_mul]
  have hpv_q : p * v * q = 0 := star_mul_self_eq_zero.mp <|
    calc star (p * v * q) * (p * v * q) = q * star v * (p * p) * v * q := by
          simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
      _ = (q * (star v * p * v)) * q := by rw [hp.isIdempotentElem.eq]; simp only [mul_assoc]
      _ = 0 := by rw [(hqb _ (hv.1.2 p hpB)).1, zero_mul]
  have hv_split : v = p * v * p + q * v * q := by
    have hpq1 : p + q = 1 := by dsimp only [q]; abel
    calc v = (p + q) * v * (p + q) := by rw [hpq1, one_mul, mul_one]
      _ = p * v * p + p * v * q + q * v * p + q * v * q := by noncomm_ring
      _ = p * v * p + q * v * q := by rw [hpv_q, hqv_p, add_zero, add_zero]
  have hpv_eq : p * v = p * v * p := by
    nth_rw 1 [hv_split]; rw [show p * (p * v * p + q * v * q) = (p * p) * v * p + (p * q) * v * q
      by noncomm_ring, hp.isIdempotentElem.eq, hpq, zero_mul, zero_mul, add_zero]
  have hvp_eq : v * p = p * v * p := by
    nth_rw 1 [hv_split]; rw [show (p * v * p + q * v * q) * p = p * v * (p * p) + q * v * (q * p)
      by noncomm_ring, hp.isIdempotentElem.eq, hqp, mul_zero, add_zero]
  let w₁ : A₁ := ⟨p * v * p, mul_mem_projCorner hp v⟩
  have hw₁_gn : w₁ ∈ groupoidNormalizer B₁ := by
    have hst₁ : star (p * v * p) = p * star v := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc] using (congrArg star hvp_eq).symm
    have hst₂ : star (p * v * p) = star v * p := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc] using (congrArg star hpv_eq).symm
    refine ⟨⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, Subtype.ext ?_⟩
    · change (p * v * p) * (b : A) * star (p * v * p) ∈ B; rw [hst₁, ← hvp_eq]
      rw [show (v * p) * (b : A) * (p * star v) = v * (b : A) * star v by
        calc (v * p) * (b : A) * (p * star v)
            = v * (p * (b : A) * p) * star v := by simp [mul_assoc]
          _ = v * (b : A) * star v := by rw [b.2]]; exact hv.1.1 b.1 hb
    · change star (p * v * p) * (b : A) * (p * v * p) ∈ B; rw [hst₂, ← hpv_eq]
      rw [show (star v * p) * (b : A) * (p * v) = star v * (b : A) * v by
        calc (star v * p) * (b : A) * (p * v)
            = star v * (p * (b : A) * p) * v := by simp [mul_assoc]
          _ = star v * (b : A) * v := by rw [b.2]]; exact hv.1.2 b.1 hb
    · change (p * v * p) * star (p * v * p) * (p * v * p) = p * v * p
      rw [hst₁]; nth_rw 1 [← hpv_eq]; nth_rw 1 [← hpv_eq]
      calc (p * v) * (p * star v) * (p * v)
          = ((v * (p * p)) * star v * v) * p := by rw [hpv_eq, ← hvp_eq]; simp only [mul_assoc]
        _ = ((v * p) * star v * v) * p := by rw [hp.isIdempotentElem.eq]
        _ = p * (v * star v * v) * p := by rw [hvp_eq, ← hpv_eq]; simp only [mul_assoc]
        _ = p * v * p := by rw [hv.2]
  have hw₁_span : w₁ ∈ Submodule.span ℂ (unitaryNormalizer B₁) := by
    rw [span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian B₁ hB₁_abel]
    exact Submodule.subset_span hw₁_gn
  let w₀ : A₀ := ⟨q * v * q, mul_mem_projCorner hq v⟩
  have hw₀_span : w₀ ∈ Submodule.span ℂ (unitary A₀ : Set A₀) := by
    rw [CStarAlgebra.span_unitary A₀]; trivial
  rw [hv_split]
  exact Submodule.add_mem _ (hlift_span hp (unitaryNormalizer B₁) hq_span hu₁_lift w₁ hw₁_span)
    (hlift_span hq (unitary A₀ : Set A₀) hp_span hu₀_lift w₀ hw₀_span)

/-! ### Section 4: Regularity Notions, Automorphism Covariance, and Equivalence Theorems -/

/-- The $C^*$-subalgebra $C^*(S) \subseteq A$ generated by a subset $S \subseteq A$. -/
def cstarGen {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) : NonUnitalStarSubalgebra ℂ A :=
  (NonUnitalStarAlgebra.adjoin ℂ S).topologicalClosure
/-- Definitional unfolding of `cstarGen`. -/
theorem cstarGen_def {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    cstarGen S = (NonUnitalStarAlgebra.adjoin ℂ S).topologicalClosure := rfl
/-- Every generating set $S$ is contained in `cstarGen S`. -/
theorem subset_cstarGen {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    S ⊆ (cstarGen S : Set A) :=
  (NonUnitalStarAlgebra.subset_adjoin ℂ S).trans (NonUnitalStarSubalgebra.le_topologicalClosure _)
/-- The generated $C^*$-subalgebra `cstarGen S` is norm-closed. -/
theorem isClosed_cstarGen {A : Type*} [NonUnitalCStarAlgebra A] (S : Set A) :
    IsClosed (cstarGen S : Set A) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
/-- Monotonicity of `cstarGen` with respect to subset inclusion. -/
theorem cstarGen_mono {A : Type*} [NonUnitalCStarAlgebra A] {S T : Set A} (h : S ⊆ T) :
    cstarGen S ≤ cstarGen T := NonUnitalStarSubalgebra.topologicalClosure_mono
  (NonUnitalStarAlgebra.adjoin_le (h.trans (NonUnitalStarAlgebra.subset_adjoin ℂ T)))
/-- A subalgebra $B \subseteq A$ is *regular* in $A$ (Renault) if $C^*(\mathcal{N}_A(B)) = A$. -/
def IsRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) : Prop :=
  cstarGen (normalizer B) = ⊤
/-- Definitional unfolding of `IsRegular`. -/
theorem isRegular_def {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) :
    IsRegular B = (cstarGen (normalizer B) = ⊤) := rfl
/-- Characterization of `IsRegular`. -/
@[simp, grind =] theorem isRegular_iff {A S : Type*} [CStarAlgebra A] [SetLike S A] {B : S} :
    IsRegular B ↔ cstarGen (normalizer B) = ⊤ := Iff.rfl
/-- A subalgebra $B \subseteq A$ is *unitary regular* (Dixmier) if $C^*(\mathcal{U}_A(B)) = A$. -/
def IsUnitaryRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) : Prop :=
  cstarGen (unitaryNormalizer B) = ⊤
/-- Definitional unfolding of `IsUnitaryRegular`. -/
theorem isUnitaryRegular_def {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) :
    IsUnitaryRegular B = (cstarGen (unitaryNormalizer B) = ⊤) := rfl
/-- Characterization of `IsUnitaryRegular`. -/
@[simp, grind =] theorem isUnitaryRegular_iff {A S : Type*} [CStarAlgebra A] [SetLike S A] {B : S} :
    IsUnitaryRegular B ↔ cstarGen (unitaryNormalizer B) = ⊤ := Iff.rfl
/-- A subalgebra $B \subseteq A$ is *groupoid regular* in $A$ if $C^*(\mathcal{GN}_A(B)) = A$. -/
def IsGroupoidRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) : Prop :=
  cstarGen (groupoidNormalizer B) = ⊤
/-- Definitional unfolding of `IsGroupoidRegular`. -/
theorem isGroupoidRegular_def {A S : Type*} [CStarAlgebra A] [SetLike S A] (B : S) :
    IsGroupoidRegular B = (cstarGen (groupoidNormalizer B) = ⊤) := rfl
/-- Characterization of `IsGroupoidRegular`. -/
@[simp, grind =] theorem isGroupoidRegular_iff {A S : Type*} [CStarAlgebra A] [SetLike S A]
    {B : S} : IsGroupoidRegular B ↔ cstarGen (groupoidNormalizer B) = ⊤ := Iff.rfl
/-- Unitary regularity implies groupoid regularity in any $C^*$-algebra. -/
theorem IsUnitaryRegular.isGroupoidRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] {B : S}
    (h : IsUnitaryRegular B) : IsGroupoidRegular B :=
  eq_top_iff.mpr <| h.symm ▸ cstarGen_mono unitaryNormalizer_subset_groupoidNormalizer
/-- Groupoid regularity implies regularity in any $C^*$-algebra. -/
theorem IsGroupoidRegular.isRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] {B : S}
    (h : IsGroupoidRegular B) : IsRegular B :=
  eq_top_iff.mpr <| h.symm ▸ cstarGen_mono groupoidNormalizer_subset_normalizer
/-- Unitary regularity implies regularity in any $C^*$-algebra. -/
theorem IsUnitaryRegular.isRegular {A S : Type*} [CStarAlgebra A] [SetLike S A] {B : S}
    (h : IsUnitaryRegular B) : IsRegular B := h.isGroupoidRegular.isRegular
/-- The full $C^*$-algebra $\top \subseteq A$ is unitary regular. -/
theorem isUnitaryRegular_top {A : Type*} [CStarAlgebra A] :
    IsUnitaryRegular (⊤ : StarSubalgebra ℂ A) := by
  rw [isUnitaryRegular_iff, eq_top_iff]; intro x _
  exact Submodule.span_le (p := (cstarGen _).toNonUnitalSubalgebra.toSubmodule).mpr
    (subset_cstarGen _) (by
      rw [show unitaryNormalizer (⊤ : StarSubalgebra ℂ A) = (unitary A : Set A) by
        rw [unitaryNormalizer_eq_unitary_inter_normalizer]; ext u; simp,
        CStarAlgebra.span_unitary A]
      trivial)
private lemma cstarGen_eq_top_iff_span_eq_top_of_mul_star_closed {A : Type*}
    [NonUnitalCStarAlgebra A] [FiniteDimensional ℂ A] {M : Set A}
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) (hstar : ∀ x ∈ M, star x ∈ M) :
    cstarGen M = ⊤ ↔ Submodule.span ℂ M = ⊤ := by
  let L : NonUnitalStarSubalgebra ℂ A :=
    { carrier := (Submodule.span ℂ M : Set A), add_mem' := Submodule.add_mem _,
      zero_mem' := Submodule.zero_mem _, smul_mem' := fun c {_} hx ↦ Submodule.smul_mem _ c hx,
      mul_mem' := fun {_ b} ha hb ↦ Submodule.span_induction
        (p := fun x _ ↦ x * b ∈ Submodule.span ℂ M)
        (fun x hx ↦ Submodule.span_induction (p := fun y _ ↦ x * y ∈ Submodule.span ℂ M)
          (fun y hy ↦ Submodule.subset_span (hmul x hx y hy)) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun c _ _ hy' ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy') hb) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ hx' ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx') ha,
      star_mem' := fun {_} ha ↦ Submodule.span_induction
        (p := fun x _ ↦ star x ∈ Submodule.span ℂ M)
        (fun x hx ↦ Submodule.subset_span (hstar x hx)) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem _ hx hy)
        (fun c _ _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hx) ha }
  have hle₁ : cstarGen M ≤ L := NonUnitalStarSubalgebra.topologicalClosure_minimal _
    (NonUnitalStarAlgebra.adjoin_le Submodule.subset_span)
    (Submodule.span ℂ M).isClosed_of_finiteDimensional
  have hle₂ : Submodule.span ℂ M ≤ (cstarGen M).toNonUnitalSubalgebra.toSubmodule :=
    Submodule.span_le.mpr (subset_cstarGen M)
  have heq : (cstarGen M : Set A) = (Submodule.span ℂ M : Set A) := Set.Subset.antisymm hle₁ hle₂
  refine ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun x ↦ ?_, fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rw [← SetLike.mem_coe, ← heq, h]; trivial
  · rw [← SetLike.mem_coe, heq, h]; trivial
/-- In finite dimensions, $B$ is regular iff $\mathrm{span}_{\mathbb{C}}(\mathcal{N}_A(B)) = A$. -/
theorem isRegular_iff_span_normalizer_eq_top {A S : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [SetLike S A] (B : S) :
    IsRegular B ↔ Submodule.span ℂ (normalizer B) = ⊤ :=
  cstarGen_eq_top_iff_span_eq_top_of_mul_star_closed
    (fun _ hx _ hy ↦ mul_mem_normalizer hx hy) (fun _ hx ↦ star_mem_normalizer hx)
/-- In finite dimensions, $B$ is unitary regular iff
$\mathrm{span}_{\mathbb{C}}(\mathcal{U}_A(B)) = A$. -/
theorem isUnitaryRegular_iff_span_unitaryNormalizer_eq_top {A S : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [SetLike S A] (B : S) :
    IsUnitaryRegular B ↔ Submodule.span ℂ (unitaryNormalizer B) = ⊤ :=
  cstarGen_eq_top_iff_span_eq_top_of_mul_star_closed
    (fun _ hx _ hy ↦ mul_mem_unitaryNormalizer hx hy) (fun _ hx ↦ star_mem_unitaryNormalizer hx)
private lemma image_normalizer_of_coe_eq_image {A₁ A₂ S₁ S₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] [SetLike S₁ A₁] [SetLike S₂ A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B₁ : S₁) (B₂ : S₂)
    (hB : (B₂ : Set A₂) = σ '' (B₁ : Set A₁)) : σ '' normalizer B₁ = normalizer B₂ := by
  have hinj : Function.Injective (σ : A₁ → A₂) := σ.injective
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨b, hb, rfl⟩ : c ∈ σ '' (B₁ : Set A₁) := hB ▸ hc
      exact SetLike.mem_coe.mp (hB.symm ▸ ⟨x * b * star x, hx.1 b hb, by simp [map_mul, map_star]⟩)
    · obtain ⟨b, hb, rfl⟩ : c ∈ σ '' (B₁ : Set A₁) := hB ▸ hc
      exact SetLike.mem_coe.mp (hB.symm ▸ ⟨star x * b * x, hx.2 b hb, by simp [map_mul, map_star]⟩)
  · intro hy; refine ⟨σ.symm y, ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, σ.apply_symm_apply y⟩
    · obtain ⟨c, hcB, hce⟩ : y * σ b * star y ∈ σ '' (B₁ : Set A₁) :=
        hB ▸ hy.1 (σ b) (SetLike.mem_coe.mp (hB.symm ▸ ⟨b, hb, rfl⟩))
      exact hinj (by rw [map_mul, map_mul, map_star, σ.apply_symm_apply, hce] :
        σ (σ.symm y * b * star (σ.symm y)) = σ c) ▸ hcB
    · obtain ⟨c, hcB, hce⟩ : star y * σ b * y ∈ σ '' (B₁ : Set A₁) :=
        hB ▸ hy.2 (σ b) (SetLike.mem_coe.mp (hB.symm ▸ ⟨b, hb, rfl⟩))
      exact hinj (by rw [map_mul, map_mul, map_star, σ.apply_symm_apply, hce] :
        σ (star (σ.symm y) * b * σ.symm y) = σ c) ▸ hcB
private lemma image_groupoidNormalizer_of_coe_eq_image {A₁ A₂ S₁ S₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] [SetLike S₁ A₁] [SetLike S₂ A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B₁ : S₁) (B₂ : S₂)
    (hB : (B₂ : Set A₂) = σ '' (B₁ : Set A₁)) :
    σ '' groupoidNormalizer B₁ = groupoidNormalizer B₂ := by
  have hinj : Function.Injective (σ : A₁ → A₂) := σ.injective
  ext y; constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨by rw [← image_normalizer_of_coe_eq_image σ B₁ B₂ hB]; exact ⟨x, hx1, rfl⟩,
           by simpa [map_mul, map_star] using congrArg σ hx2⟩
  · rintro ⟨hy1, hy2⟩
    rw [← image_normalizer_of_coe_eq_image σ B₁ B₂ hB] at hy1; rcases hy1 with ⟨x, hx1, rfl⟩
    exact ⟨x, ⟨hx1, hinj (by rw [map_mul, map_mul, map_star]; exact hy2)⟩, rfl⟩
private lemma image_unitaryNormalizer_of_coe_eq_image {A₁ A₂ S₁ S₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] [SetLike S₁ A₁] [SetLike S₂ A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B₁ : S₁) (B₂ : S₂)
    (hB : (B₂ : Set A₂) = σ '' (B₁ : Set A₁)) :
    σ '' unitaryNormalizer B₁ = unitaryNormalizer B₂ := by
  have hinj : Function.Injective (σ : A₁ → A₂) := σ.injective
  have h_one : σ 1 = 1 := by
    calc σ 1 = σ 1 * σ (σ.symm 1) := by rw [σ.apply_symm_apply, mul_one]
      _ = 1 := by rw [← map_mul, one_mul, σ.apply_symm_apply]
  rw [unitaryNormalizer_eq_unitary_inter_normalizer, unitaryNormalizer_eq_unitary_inter_normalizer]
  have hunit : σ '' (unitary A₁ : Set A₁) = (unitary A₂ : Set A₂) := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨hu1, hu2⟩ := Unitary.mem_iff.mp hu
      exact Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, hu1, h_one],
        by rw [← map_star, ← map_mul, hu2, h_one]⟩
    · intro hy; obtain ⟨hy1, hy2⟩ := Unitary.mem_iff.mp hy
      exact ⟨σ.symm y, Unitary.mem_iff.mpr
        ⟨hinj (by rw [map_mul, map_star, σ.apply_symm_apply, hy1, h_one]),
         hinj (by rw [map_mul, map_star, σ.apply_symm_apply, hy2, h_one])⟩, σ.apply_symm_apply y⟩
  rw [Set.image_inter hinj, hunit, image_normalizer_of_coe_eq_image σ B₁ B₂ hB]
private lemma cstarGen_image_starAlgEquiv_eq_top_iff {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁]
    [NonUnitalCStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (T : Set A₁) :
    cstarGen (σ '' T) = ⊤ ↔ cstarGen T = ⊤ := by
  let h : A₁ ≃ₜ A₂ :=
    { toEquiv := σ.toEquiv, continuous_toFun := (StarAlgEquiv.isometry σ).continuous,
      continuous_invFun := (StarAlgEquiv.isometry σ.symm).continuous }
  have hadj : NonUnitalStarAlgebra.adjoin ℂ (σ '' T) =
      (NonUnitalStarAlgebra.adjoin ℂ T).map σ.toNonUnitalStarAlgHom :=
    le_antisymm
      (NonUnitalStarAlgebra.adjoin_le <| by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x, NonUnitalStarAlgebra.subset_adjoin ℂ T hx, rfl⟩)
      (NonUnitalStarSubalgebra.map_le.mpr <| NonUnitalStarAlgebra.adjoin_le fun x hx ↦
        NonUnitalStarAlgebra.subset_adjoin ℂ (σ '' T) ⟨x, hx, rfl⟩)
  rw [cstarGen_def, cstarGen_def, hadj,
    NonUnitalStarSubalgebra.topologicalClosure_map _ h.isClosedMap h.continuous]
  refine ⟨fun htop ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨z, hz, hzx⟩ : σ x ∈ (cstarGen T).map σ.toNonUnitalStarAlgHom := by
      rw [cstarGen_def, htop]; trivial
    exact σ.injective hzx ▸ hz
  · rw [htop, eq_top_iff]; exact fun y _ ↦ ⟨σ.symm y, trivial, σ.apply_symm_apply y⟩
/-- Covariance of `unitaryNormalizer` under a $\ast$-isomorphism for unital $\ast$-subalgebras. -/
theorem image_unitaryNormalizer_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    σ '' unitaryNormalizer B = unitaryNormalizer (B.map σ.toStarAlgHom) :=
  image_unitaryNormalizer_of_coe_eq_image σ B (B.map σ.toStarAlgHom) rfl
/-- Covariance of `groupoidNormalizer` under a $\ast$-isomorphism for unital $\ast$-subalgebras. -/
theorem image_groupoidNormalizer_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    σ '' groupoidNormalizer B = groupoidNormalizer (B.map σ.toStarAlgHom) :=
  image_groupoidNormalizer_of_coe_eq_image σ B (B.map σ.toStarAlgHom) rfl
/-- Covariance of `normalizer` under a $\ast$-isomorphism for unital $\ast$-subalgebras. -/
theorem image_normalizer_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    σ '' normalizer B = normalizer (B.map σ.toStarAlgHom) :=
  image_normalizer_of_coe_eq_image σ B (B.map σ.toStarAlgHom) rfl
/-- Regularity is preserved under $\ast$-isomorphisms for unital $\ast$-subalgebras. -/
theorem isRegular_map_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    IsRegular (B.map σ.toStarAlgHom) ↔ IsRegular B := by
  rw [isRegular_iff, isRegular_iff, ← image_normalizer_starAlgEquiv,
    cstarGen_image_starAlgEquiv_eq_top_iff]
/-- Unitary regularity is preserved under $\ast$-isomorphisms for unital $\ast$-subalgebras. -/
theorem isUnitaryRegular_map_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    IsUnitaryRegular (B.map σ.toStarAlgHom) ↔ IsUnitaryRegular B := by
  rw [isUnitaryRegular_iff, isUnitaryRegular_iff, ← image_unitaryNormalizer_starAlgEquiv,
    cstarGen_image_starAlgEquiv_eq_top_iff]
/-- Groupoid regularity is preserved under $\ast$-isomorphisms for unital $\ast$-subalgebras. -/
theorem isGroupoidRegular_map_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : StarSubalgebra ℂ A₁) :
    IsGroupoidRegular (B.map σ.toStarAlgHom) ↔ IsGroupoidRegular B := by
  rw [isGroupoidRegular_iff, isGroupoidRegular_iff, ← image_groupoidNormalizer_starAlgEquiv,
    cstarGen_image_starAlgEquiv_eq_top_iff]
/-- Covariance of `unitaryNormalizer` under a $\ast$-isomorphism for non-unital subalgebras. -/
theorem image_unitaryNormalizer_nonUnital_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    σ '' unitaryNormalizer B = unitaryNormalizer (B.map σ.toNonUnitalStarAlgHom) :=
  image_unitaryNormalizer_of_coe_eq_image σ B (B.map σ.toNonUnitalStarAlgHom) rfl
/-- Covariance of `groupoidNormalizer` under a $\ast$-isomorphism for non-unital subalgebras. -/
theorem image_groupoidNormalizer_nonUnital_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    σ '' groupoidNormalizer B = groupoidNormalizer (B.map σ.toNonUnitalStarAlgHom) :=
  image_groupoidNormalizer_of_coe_eq_image σ B (B.map σ.toNonUnitalStarAlgHom) rfl
/-- Covariance of `normalizer` under a $\ast$-isomorphism for non-unital $\ast$-subalgebras. -/
theorem image_normalizer_nonUnital_starAlgEquiv {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    σ '' normalizer B = normalizer (B.map σ.toNonUnitalStarAlgHom) :=
  image_normalizer_of_coe_eq_image σ B (B.map σ.toNonUnitalStarAlgHom) rfl
/-- Regularity is preserved under $\ast$-isomorphisms for non-unital $\ast$-subalgebras. -/
theorem isRegular_map_nonUnital_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    IsRegular (B.map σ.toNonUnitalStarAlgHom) ↔ IsRegular B := by
  rw [isRegular_iff, isRegular_iff, ← image_normalizer_nonUnital_starAlgEquiv,
    cstarGen_image_starAlgEquiv_eq_top_iff]
/-- Unitary regularity is preserved under $\ast$-isomorphisms for non-unital subalgebras. -/
theorem isUnitaryRegular_map_nonUnital_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    IsUnitaryRegular (B.map σ.toNonUnitalStarAlgHom) ↔ IsUnitaryRegular B := by
  rw [isUnitaryRegular_iff, isUnitaryRegular_iff, ← image_unitaryNormalizer_nonUnital_starAlgEquiv,
    cstarGen_image_starAlgEquiv_eq_top_iff]
/-- Groupoid regularity is preserved under $\ast$-isomorphisms for non-unital subalgebras. -/
theorem isGroupoidRegular_map_nonUnital_starAlgEquiv_iff {A₁ A₂ : Type*} [CStarAlgebra A₁]
    [CStarAlgebra A₂] (σ : A₁ ≃⋆ₐ[ℂ] A₂) (B : NonUnitalStarSubalgebra ℂ A₁) :
    IsGroupoidRegular (B.map σ.toNonUnitalStarAlgHom) ↔ IsGroupoidRegular B := by
  rw [isGroupoidRegular_iff, isGroupoidRegular_iff,
    ← image_groupoidNormalizer_nonUnital_starAlgEquiv, cstarGen_image_starAlgEquiv_eq_top_iff]
/-- **Linear-span equality of normalisers and groupoid normalisers** for unital inclusions. -/
theorem span_normalizer_eq_span_groupoidNormalizer {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) :
    Submodule.span ℂ (normalizer B) = Submodule.span ℂ (groupoidNormalizer B) := by
  refine le_antisymm ?_ (Submodule.span_mono groupoidNormalizer_subset_normalizer)
  rw [Submodule.span_le]; intro x hx
  have : IsClosed (B : Set A) := B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  let u := polarPartialIsometry x; have hu_pol := isPolarDecomposition_polarPartialIsometry x
  obtain ⟨_, hu_gn, habs⟩ := polar_mem_normalizer_and_cstarAbs_mem hx hu_pol
  obtain ⟨v, c, hv_sum, -⟩ := CStarAlgebra.exists_sum_four_unitary (⟨cstarAbs x, habs⟩ : B)
  have habs_sum : cstarAbs x = ∑ i : Fin 4, c i • ((v i : B) : A) := by
    simpa using congrArg Subtype.val hv_sum
  rw [show x = ∑ i : Fin 4, c i • (u * ((v i : B) : A)) by
    calc x = u * ∑ i : Fin 4, c i • ((v i : B) : A) := by rw [← habs_sum, ← hu_pol.1]
      _ = ∑ i : Fin 4, c i • (u * ((v i : B) : A)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm (c i) u _]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (Submodule.subset_span ?_)
  obtain ⟨hv1, hv2⟩ := Unitary.mem_iff.mp (v i).2
  exact mul_unitary_mem_groupoidNormalizer hu_gn (v i : B).2
    (Unitary.mem_iff.mpr ⟨congrArg Subtype.val hv1, congrArg Subtype.val hv2⟩)
/-- **Regularity as groupoid-normaliser span** for unital finite-dimensional inclusions. -/
theorem isRegular_iff_span_groupoidNormalizer_eq_top {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) :
    IsRegular B ↔ Submodule.span ℂ (groupoidNormalizer B) = ⊤ := by
  rw [isRegular_iff_span_normalizer_eq_top, span_normalizer_eq_span_groupoidNormalizer]
/-- **Equivalence of regularity and groupoid regularity** for unital finite-dimensional
inclusions. -/
theorem isRegular_iff_isGroupoidRegular {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) : IsRegular B ↔ IsGroupoidRegular B := by
  refine ⟨fun h ↦ ?_, IsGroupoidRegular.isRegular⟩
  rw [isRegular_iff_span_groupoidNormalizer_eq_top] at h
  rw [isGroupoidRegular_iff, eq_top_iff]; intro x _
  exact Submodule.span_le (p := (cstarGen _).toNonUnitalSubalgebra.toSubmodule).mpr
    (subset_cstarGen _) (by rw [h]; trivial)
/-- For a unital abelian subalgebra $B \subseteq A$ in finite dimensions, regularity and unitary
regularity coincide. -/
theorem isRegular_iff_isUnitaryRegular_of_isAbelianSubalgebra {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (B : StarSubalgebra ℂ A) (hB : IsAbelianSubalgebra B) :
    IsRegular B ↔ IsUnitaryRegular B :=
  ⟨fun h ↦ by
    rw [isUnitaryRegular_iff_span_unitaryNormalizer_eq_top,
      span_unitaryNormalizer_eq_span_groupoidNormalizer_of_abelian B hB]
    exact (isRegular_iff_span_groupoidNormalizer_eq_top B).mp h, IsUnitaryRegular.isRegular⟩
/-- **Equivalence of regularity, groupoid regularity, and unitary regularity** in the unital
abelian case. -/
theorem abelian_regularity_tfae {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) (hB : IsAbelianSubalgebra B) :
    List.TFAE [IsRegular B, IsGroupoidRegular B, IsUnitaryRegular B] := by
  tfae_have 1 → 3 := (isRegular_iff_isUnitaryRegular_of_isAbelianSubalgebra B hB).mp
  tfae_have 3 → 2 := IsUnitaryRegular.isGroupoidRegular
  tfae_have 2 → 1 := IsGroupoidRegular.isRegular
  tfae_finish
end Papers.arxiv_2608_04572
