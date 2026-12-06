module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.DjokovicPolynomial
public import PaperLib.Analysis.Real.CauchyFunctional
public import PaperLib.Analysis.Real.OpenInterval
public import PaperLib.Topology.Baire.BaireClassOne
public import PaperLib.Topology.GeneralizedOpen.Preopen
public import PaperLib.Topology.Metrizable.DenseMetrizable
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Core Definitions, Topologies, and Basic Inclusions

This module formalizes the foundational definitions, candidate weak continuity notions,
topological constructions, and basic inclusion and regularity theorems from
Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of Real Functions"* (`arXiv:2608.16942`):

1. **Preliminaries**: symmetric $k$-additive functions (`IsSymmetrickAdditive`), Hamel basis
   coordinates and finite-support strata (`hamelCoord`, `hamelSupp`, `hamelSuppCard`,
   `hamelBoundedSupp`), rational affine lines and segments (`ratLine`, `ratSeg`), Darboux,
   strongly Darboux, and uniform limits of Darboux functions (`IsDarboux`, `IsStronglyDarboux`,
   `IsUnifLimDarboux`), Baire's continuity theorem (`baire_continuity_real`), and $Q$-spaces /
   $Q$-set spaces (`IsQSpace`, `IsQSetSpace`, reusing Mathlib's `IsDiscrete` and
   `TopologicalSpace.IsSigmaDiscreteSubspace`).
2. **Candidate notions of weak continuity**: symmetric points (`IsSymmetricAt`), local almost
   continuity (`IsLocallyAlmostContinuous`), local almost quasicontinuity
   (`IsLocallyAlmostQuasicontinuous`), graph continuity (`IsGraphContinuous`), one-sided,
   pointwise, global, and bilateral $\mathbb{Q}$-continuity (`IsLeftQContinuousAt`,
   `IsRightQContinuousAt`, `IsQContinuousAt`, `IsQContinuous`, `IsBilaterallyQContinuousAt`,
   `IsBilaterallyQContinuous`), algebraic closure of $\mathbb{Q}$-continuity, and the two
   topologies `tauH` ($\tau_{\mathcal{H}}$) and `tauQ` ($\tau_{\mathbb{Q}}$) with their
   associated continuity predicates (`IsTauHContinuous`, `IsTauQContinuous`).
3. **First inclusion and regularity results**: $\tau_{\mathbb{Q}}$-continuity of additive
   homomorphisms, $\tau_{\mathbb{Q}} \le \tau_{\mathcal{H}} \le \tau_{\mathrm{std}}$,
   inclusions from ordinary continuity through bilateral $\mathbb{Q}$-continuity,
   $\mathbb{Q}$-continuity, $\tau_{\mathbb{Q}}$-continuity, and local almost continuity, preopenness
   of $\tau_{\mathbb{Q}}$-open sets, and bilateral $\mathbb{Q}$-continuity of every additive
   homomorphism.

## Main declarations

* `IsSymmetrickAdditive`.
* `hamelCoord`, `hamelSupp`, `hamelSuppCard`, `hamelBoundedSupp`.
* `ratLine`, `ratSeg`, `IsDarboux`, `IsStronglyDarboux`, `IsUnifLimDarboux`.
* `baire_continuity_real`, `IsQSpace`, `IsQSetSpace`.
* `IsSymmetricAt`, `IsLocallyAlmostContinuous`, `IsLocallyAlmostQuasicontinuous`,
  `IsGraphContinuous`.
* `IsLeftQContinuousAt`, `IsRightQContinuousAt`, `IsQContinuousAt`, `IsQContinuous`,
  `IsBilaterallyQContinuousAt`, `IsBilaterallyQContinuous`.
* `tauH`, `tauQ`, `IsTauQContinuous`, `IsTauHContinuous`.
* `addMonoidHom_isTauQContinuous`, `tauQ_le_tauH`, `IsTauHContinuous.isTauQContinuous`,
  `IsBilaterallyQContinuous.isQContinuous`, `IsQContinuous.isTauQContinuous`,
  `isPreopen_of_isOpen_tauQ`, `IsTauQContinuous.isLocallyAlmostContinuous`,
  `addMonoidHom_isBilaterallyQContinuous`.

## Source correspondence

* `s02_preliminaries.tex`:
  - Discrete and $\sigma$-discrete spaces: reused directly from Mathlib's `IsDiscrete` /
    `DiscreteTopology` and `TopologicalSpace.IsSigmaDiscreteSubspace`
    (`PaperLib.Topology.Metrizable.DenseMetrizable`).
  - Preopen sets: reused directly from `TopologicalSpace.IsPreopen`.
  - Additive and symmetric $k$-additive functions: `ℝ →+ ℝ` and `IsSymmetrickAdditive`.
  - Hamel coordinates and $S_{n,\mathcal{B}}$: `hamelCoord`, `hamelSupp`, `hamelSuppCard`,
    `hamelBoundedSupp`, `iUnion_ge_one_hamelBoundedSupp`.
  - Rational lines and segments: `ratLine`, `ratSeg`.
  - Darboux, strongly Darboux, and class $\mathcal{U}$ (Definition 2.8): `IsDarboux`,
    `IsStronglyDarboux`, `IsUnifLimDarboux`.
  - Baire's continuity theorem (Theorem 2.9): `baire_continuity_real`.
  - $Q$-spaces and $Q$-set spaces: `IsQSpace`, `isQSpace_iff_forall_isGδ`, `IsQSetSpace`.
  - Forward differences $\Delta_h^n$: reused directly via `Δ_[h]^[n]`.
* `s03_candidates.tex`:
  - Candidate properties: `IsSymmetricAt`, `IsLocallyAlmostContinuous`,
    `IsLocallyAlmostQuasicontinuous`, `IsGraphContinuous`.
  - $\mathbb{Q}$-continuity (Definition 3.5) and bilateral $\mathbb{Q}$-continuity
    (Definition 3.7): `IsLeftQContinuousAt`, `IsRightQContinuousAt`, `IsQContinuousAt`,
    `IsQContinuous`, `IsBilaterallyQContinuousAt`, `IsBilaterallyQContinuous`.
  - Algebraic closure and additive examples: `.add`, `.smul`, `.mul` for the
    $\mathbb{Q}$-continuity predicates, `addMonoidHom_isQContinuous`.
  - Topologies $\tau_{\mathcal{H}}$ and $\tau_{\mathbb{Q}}$ (Definition 3.12):
    `tauH`, `tauQ`, `IsTauHContinuous`, `IsTauQContinuous`.
* `first_results.tex`:
  - Lemma 4.3: `addMonoidHom_isTauQContinuous`.
  - $\tau_{\mathcal{H}}$-continuity implies $\tau_{\mathbb{Q}}$-continuity: `tauQ_le_tauH`,
    `IsTauHContinuous.isTauQContinuous`.
  - Theorem 4.4: `IsBilaterallyQContinuous.isQContinuous`,
    `IsQContinuous.isTauQContinuous`.
  - Preopenness of $\tau_{\mathbb{Q}}$-open sets and local almost continuity:
    `isPreopen_of_isOpen_tauQ`, `IsTauQContinuous.isLocallyAlmostContinuous`.
  - Bilateral $\mathbb{Q}$-continuity of additive functions:
    `addMonoidHom_isBilaterallyQContinuous`.

-/

public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open scoped Topology

/-! ### 1. Preliminaries (`s02_preliminaries.tex`) -/

section SymmetrickAdditive

/-- A function `F : (Fin k → ℝ) → ℝ` is *symmetric $k$-additive* if it is additive in each
coordinate separately and invariant under all coordinate permutations. -/
@[expose]
def IsSymmetrickAdditive {k : ℕ} (F : (Fin k → ℝ) → ℝ) : Prop :=
  GroupPolynomial.IsMultiadditive F ∧ ∀ (σ : Equiv.Perm (Fin k)) v, F (v ∘ σ) = F v

theorem isSymmetrickAdditive_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) :
    IsSymmetrickAdditive F =
      (GroupPolynomial.IsMultiadditive F ∧ ∀ (σ : Equiv.Perm (Fin k)) v, F (v ∘ σ) = F v) := rfl

@[simp, grind =]
theorem isSymmetrickAdditive_iff {k : ℕ} {F : (Fin k → ℝ) → ℝ} :
    IsSymmetrickAdditive F ↔
      GroupPolynomial.IsMultiadditive F ∧ ∀ (σ : Equiv.Perm (Fin k)) v, F (v ∘ σ) = F v := Iff.rfl

theorem IsSymmetrickAdditive.isSymmetric_toMultilinearMap {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSymmetrickAdditive F) : hF.1.toMultilinearMap.IsSymmetric :=
  hF.1.isSymmetric_toMultilinearMap_iff.mpr hF.2

theorem IsSymmetrickAdditive.map_update_rat_smul {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSymmetrickAdditive F) (v : Fin k → ℝ) (i : Fin k) (q : ℚ) (x : ℝ) :
    F (Function.update v i ((q : ℝ) * x)) = (q : ℝ) * F (Function.update v i x) := by
  simpa [Rat.smul_def] using hF.1.toMultilinearMap.map_update_rat_smul v i q x

/-- Symmetric $k$-additive functions `ℝ^k → ℝ` coincide with symmetric `ℤ`-multilinear maps. -/
theorem isSymmetrickAdditive_iff_multilinearMap {k : ℕ} {F : (Fin k → ℝ) → ℝ} :
    IsSymmetrickAdditive F ↔
      ∃ a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ ℝ) ℝ, a.IsSymmetric ∧ ⇑a = F := by
  refine ⟨fun hF ↦ ⟨hF.1.toMultilinearMap, hF.isSymmetric_toMultilinearMap, funext fun _ ↦ rfl⟩,
    ?_⟩
  rintro ⟨a, ha, rfl⟩
  exact ⟨GroupPolynomial.isMultiadditive_multilinearMap a, fun σ v ↦ ha.apply_comp σ v⟩

end SymmetrickAdditive

section HamelCoordinates

variable {ι : Type*} (B : Module.Basis ι ℚ ℝ)

/-- The rational coordinate `π_{B, b}(x)` of `x : ℝ` with respect to a Hamel basis `B`. -/
@[expose]
noncomputable def hamelCoord (b : ι) (x : ℝ) : ℚ := B.repr x b

theorem hamelCoord_def (b : ι) (x : ℝ) : hamelCoord B b x = B.repr x b := rfl
@[simp] theorem hamelCoord_zero (b : ι) : hamelCoord B b 0 = 0 := by simp [hamelCoord]
@[simp] theorem hamelCoord_add (b : ι) (x y : ℝ) :
    hamelCoord B b (x + y) = hamelCoord B b x + hamelCoord B b y := by simp [hamelCoord]
@[simp] theorem hamelCoord_neg (b : ι) (x : ℝ) :
    hamelCoord B b (-x) = -hamelCoord B b x := by simp [hamelCoord]
@[simp] theorem hamelCoord_sub (b : ι) (x y : ℝ) :
    hamelCoord B b (x - y) = hamelCoord B b x - hamelCoord B b y := by simp [hamelCoord]
@[simp] theorem hamelCoord_rat_smul (b : ι) (q : ℚ) (x : ℝ) :
    hamelCoord B b ((q : ℝ) * x) = q * hamelCoord B b x := by
  have hsmul : (q : ℝ) * x = q • x := (Rat.smul_def q x).symm
  simp [hamelCoord, hsmul, smul_eq_mul]
@[simp] theorem hamelCoord_basis_self (b : ι) : hamelCoord B b (B b) = 1 := by
  simp [hamelCoord, Module.Basis.repr_self]

theorem hamelCoord_basis_ne {b b' : ι} (h : b' ≠ b) : hamelCoord B b' (B b) = 0 := by
  simp [hamelCoord, Module.Basis.repr_self, h.symm]

/-- Viewing the `b`-th Hamel coordinate as a real-valued additive homomorphism `ℝ →+ ℝ`. -/
@[expose]
noncomputable def hamelCoordAddMonoidHom (b : ι) : ℝ →+ ℝ where
  toFun x := (hamelCoord B b x : ℝ)
  map_zero' := by simp
  map_add' x y := by simp [Rat.cast_add]

/-- The finite support `Supp_B(x)` of `x : ℝ` in the Hamel basis `B`. -/
@[expose]
noncomputable def hamelSupp (x : ℝ) : Finset ι := (B.repr x).support

theorem hamelSupp_def (x : ℝ) : hamelSupp B x = (B.repr x).support := rfl
@[simp, grind =] theorem mem_hamelSupp {b : ι} {x : ℝ} :
    b ∈ hamelSupp B x ↔ hamelCoord B b x ≠ 0 := Finsupp.mem_support_iff
@[simp] theorem hamelSupp_zero : hamelSupp B 0 = ∅ := by simp [hamelSupp]
@[simp] theorem hamelSupp_eq_empty_iff {x : ℝ} : hamelSupp B x = ∅ ↔ x = 0 := by
  simp [hamelSupp, Finsupp.support_eq_empty]
@[simp] theorem hamelSupp_basis (b : ι) : hamelSupp B (B b) = {b} := by
  simp [hamelSupp, Module.Basis.repr_self]

theorem sum_hamelCoord_smul_basis (x : ℝ) :
    ∑ b ∈ hamelSupp B x, (hamelCoord B b x : ℝ) * B b = x := by
  have h := B.linearCombination_repr x
  simpa [hamelSupp, hamelCoord, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def]
    using h

theorem hamelSupp_add_subset [DecidableEq ι] (x y : ℝ) :
    hamelSupp B (x + y) ⊆ hamelSupp B x ∪ hamelSupp B y := by
  intro b hb
  rw [mem_hamelSupp, hamelCoord_add] at hb
  rw [Finset.mem_union, mem_hamelSupp, mem_hamelSupp]
  by_contra h; push Not at h; exact hb (by simp [h.1, h.2])

theorem hamelSupp_rat_smul_subset (q : ℚ) (x : ℝ) :
    hamelSupp B ((q : ℝ) * x) ⊆ hamelSupp B x := by
  intro b hb; rw [mem_hamelSupp, hamelCoord_rat_smul] at hb
  exact (mem_hamelSupp B).mpr (right_ne_zero_of_mul hb)

theorem hamelSupp_rat_smul_of_ne_zero {q : ℚ} (hq : q ≠ 0) (x : ℝ) :
    hamelSupp B ((q : ℝ) * x) = hamelSupp B x := by ext b; simp [mem_hamelSupp, hq]

/-- The cardinality `s_B(x) = |Supp_B(x)|` of the Hamel support of `x : ℝ`. -/
@[expose]
noncomputable def hamelSuppCard (x : ℝ) : ℕ := (hamelSupp B x).card

theorem hamelSuppCard_def (x : ℝ) : hamelSuppCard B x = (hamelSupp B x).card := rfl
@[simp] theorem hamelSuppCard_eq_zero_iff {x : ℝ} : hamelSuppCard B x = 0 ↔ x = 0 := by
  simp [hamelSuppCard, Finset.card_eq_zero]
@[simp] theorem hamelSuppCard_basis (b : ι) : hamelSuppCard B (B b) = 1 := by
  simp [hamelSuppCard]

/-- The bounded-support Hamel stratum `S_{n, B} = {x : ℝ | s_B(x) ≤ n}`. -/
@[expose]
def hamelBoundedSupp (n : ℕ) : Set ℝ := {x : ℝ | hamelSuppCard B x ≤ n}

theorem hamelBoundedSupp_def (n : ℕ) :
    hamelBoundedSupp B n = {x : ℝ | hamelSuppCard B x ≤ n} := rfl
@[simp, grind =] theorem mem_hamelBoundedSupp {n : ℕ} {x : ℝ} :
    x ∈ hamelBoundedSupp B n ↔ hamelSuppCard B x ≤ n := Iff.rfl

theorem hamelBoundedSupp_mono {m n : ℕ} (h : m ≤ n) :
    hamelBoundedSupp B m ⊆ hamelBoundedSupp B n := fun _ hx ↦ hx.trans h

theorem iUnion_hamelBoundedSupp : (⋃ n : ℕ, hamelBoundedSupp B n) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_hamelBoundedSupp, Set.mem_univ, iff_true]
  exact ⟨hamelSuppCard B x, le_rfl⟩

theorem iUnion_ge_one_hamelBoundedSupp :
    (⋃ n : ℕ, ⋃ (_ : 1 ≤ n), hamelBoundedSupp B n) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_hamelBoundedSupp, Set.mem_univ, iff_true]
  exact ⟨max 1 (hamelSuppCard B x), le_max_left _ _, le_max_right _ _⟩

end HamelCoordinates

section RationalLines

/-- The rational affine line `L(x, y) = {q * x + (1 - q) * y | q ∈ ℚ}` through `x, y : ℝ`. -/
@[expose]
def ratLine (x y : ℝ) : Set ℝ :=
  {t : ℝ | ∃ q : ℚ, t = (q : ℝ) * x + (1 - (q : ℝ)) * y}

theorem ratLine_def (x y : ℝ) :
    ratLine x y = {t : ℝ | ∃ q : ℚ, t = (q : ℝ) * x + (1 - (q : ℝ)) * y} := rfl
@[simp, grind =] theorem mem_ratLine {x y t : ℝ} :
    t ∈ ratLine x y ↔ ∃ q : ℚ, t = (q : ℝ) * x + (1 - (q : ℝ)) * y := Iff.rfl

/-- The rational affine segment `S(x, y) = {q * x + (1 - q) * y | q ∈ ℚ ∩ [0, 1]}`. -/
@[expose]
def ratSeg (x y : ℝ) : Set ℝ :=
  {t : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ t = (q : ℝ) * x + (1 - (q : ℝ)) * y}

theorem ratSeg_def (x y : ℝ) :
    ratSeg x y = {t : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ t = (q : ℝ) * x + (1 - (q : ℝ)) * y} := rfl
@[simp, grind =] theorem mem_ratSeg {x y t : ℝ} :
    t ∈ ratSeg x y ↔ ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ t = (q : ℝ) * x + (1 - (q : ℝ)) * y := Iff.rfl

theorem left_mem_ratLine (x y : ℝ) : x ∈ ratLine x y := ⟨1, by ring⟩
theorem right_mem_ratLine (x y : ℝ) : y ∈ ratLine x y := ⟨0, by ring⟩
theorem left_mem_ratSeg (x y : ℝ) : x ∈ ratSeg x y := ⟨1, zero_le_one, le_rfl, by ring⟩
theorem right_mem_ratSeg (x y : ℝ) : y ∈ ratSeg x y := ⟨0, le_rfl, zero_le_one, by ring⟩

theorem ratLine_comm (x y : ℝ) : ratLine x y = ratLine y x := by
  ext t; simp only [mem_ratLine]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨1 - q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨1 - q, ?_⟩⟩ <;> · push_cast; linarith

theorem ratSeg_comm (x y : ℝ) : ratSeg x y = ratSeg y x := by
  ext t; simp only [mem_ratSeg]
  refine ⟨fun ⟨q, h0, h1, hq⟩ ↦ ⟨1 - q, sub_nonneg.mpr h1, sub_le_self _ h0, ?_⟩,
    fun ⟨q, h0, h1, hq⟩ ↦ ⟨1 - q, sub_nonneg.mpr h1, sub_le_self _ h0, ?_⟩⟩ <;>
    · push_cast; linarith

theorem ratSeg_subset_ratLine (x y : ℝ) : ratSeg x y ⊆ ratLine x y :=
  fun _ ⟨q, _, _, hq⟩ ↦ ⟨q, hq⟩

theorem ratSeg_subset_Icc {x y : ℝ} (hxy : x ≤ y) : ratSeg x y ⊆ Set.Icc x y := by
  rintro t ⟨q, hq0, hq1, rfl⟩
  have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  constructor <;> nlinarith

theorem ratSeg_subset_uIcc (x y : ℝ) : ratSeg x y ⊆ Set.uIcc x y := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy]; exact ratSeg_subset_Icc hxy
  · rw [Set.uIcc_of_ge hyx, ratSeg_comm]; exact ratSeg_subset_Icc hyx

theorem mem_ratLine_iff_exists_add_mul {x y t : ℝ} :
    t ∈ ratLine x y ↔ ∃ q : ℚ, t = x + (q : ℝ) * (y - x) := by
  rw [mem_ratLine]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨1 - q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨1 - q, ?_⟩⟩ <;> · push_cast; linarith

theorem ratLine_eq_image_affine (x y : ℝ) :
    ratLine x y = Set.range (fun q : ℚ ↦ x + (q : ℝ) * (y - x)) := by
  ext t; rw [mem_ratLine_iff_exists_add_mul, Set.mem_range]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩

theorem ratSeg_eq_image_affine (x y : ℝ) :
    ratSeg x y = (fun q : ℚ ↦ x + (q : ℝ) * (y - x)) '' Set.Icc (0 : ℚ) 1 := by
  ext t; simp only [mem_ratSeg, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨q, h0, h1, rfl⟩
    refine ⟨1 - q, ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩, ?_⟩; push_cast; ring
  · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
    refine ⟨1 - q, sub_nonneg.mpr h1, sub_le_self _ h0, ?_⟩; push_cast; ring

/-- Any two distinct points `u ≠ v` on `ratLine x y` span the same rational affine line. -/
theorem ratLine_eq_of_mem {x y u v : ℝ} (hu : u ∈ ratLine x y) (hv : v ∈ ratLine x y)
    (huv : u ≠ v) : ratLine u v = ratLine x y := by
  rw [mem_ratLine_iff_exists_add_mul] at hu hv
  obtain ⟨qu, rfl⟩ := hu; obtain ⟨qv, rfl⟩ := hv
  have hq_ne : qv - qu ≠ 0 := fun h ↦ huv (by rw [sub_eq_zero.mp h])
  ext t; rw [mem_ratLine_iff_exists_add_mul, mem_ratLine_iff_exists_add_mul]
  constructor
  · rintro ⟨r, rfl⟩; refine ⟨qu + r * (qv - qu), ?_⟩; push_cast; ring
  · rintro ⟨q, rfl⟩; refine ⟨(q - qu) / (qv - qu), ?_⟩
    have hqR : ((qv - qu : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
    have hdiv : ((q - qu : ℚ) : ℝ) / ((qv - qu : ℚ) : ℝ) * ((qv - qu : ℚ) : ℝ) =
        ((q - qu : ℚ) : ℝ) := div_mul_cancel₀ _ hqR
    push_cast at hdiv ⊢
    calc
      x + (q : ℝ) * (y - x)
          = x + (qu : ℝ) * (y - x) + ((q : ℝ) - (qu : ℝ)) * (y - x) := by ring
      _ = x + (qu : ℝ) * (y - x) + (((q : ℝ) - (qu : ℝ)) / ((qv : ℝ) - (qu : ℝ)) *
            ((qv : ℝ) - (qu : ℝ))) * (y - x) := by rw [hdiv]
      _ = x + (qu : ℝ) * (y - x) + ((q : ℝ) - (qu : ℝ)) / ((qv : ℝ) - (qu : ℝ)) *
            (x + (qv : ℝ) * (y - x) - (x + (qu : ℝ) * (y - x))) := by ring

theorem ratSeg_eq_ratLine_inter_Icc {x y : ℝ} (hxy : x ≤ y) :
    ratSeg x y = ratLine x y ∩ Set.Icc x y := by
  refine Subset.antisymm (subset_inter (ratSeg_subset_ratLine x y) (ratSeg_subset_Icc hxy)) ?_
  rintro t ⟨htL, htx, hty⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [le_antisymm hty htx]; exact left_mem_ratSeg x x
  · rw [mem_ratLine] at htL; obtain ⟨q, rfl⟩ := htL
    have hpos : (0 : ℝ) < y - x := sub_pos.mpr hlt
    have hq0 : (0 : ℚ) ≤ q := by
      exact_mod_cast nonneg_of_mul_nonneg_left (show 0 ≤ (q : ℝ) * (y - x) by linarith) hpos
    have hq1 : q ≤ 1 := by
      have h1' : (0 : ℝ) ≤ 1 - (q : ℝ) :=
        nonneg_of_mul_nonneg_left (show 0 ≤ (1 - (q : ℝ)) * (y - x) by linarith) hpos
      exact Rat.cast_le.mp (by simpa using (show (q : ℝ) ≤ 1 by linarith))
    exact ⟨q, hq0, hq1, rfl⟩

theorem dense_ratLine {x y : ℝ} (hxy : x ≠ y) : Dense (ratLine x y) := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulRight₀ (y - x) hd).trans (Homeomorph.addLeft x)
  rw [ratLine_eq_image_affine]
  exact (e.surjective.denseRange.comp Rat.denseRange_cast e.continuous)

theorem closure_ratSeg {x y : ℝ} (hxy : x ≤ y) : closure (ratSeg x y) = Set.Icc x y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have hsub : ratSeg x x = {x} := by
      ext t; simp only [mem_ratSeg, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, hq⟩ ↦ by linarith, fun ht ↦ ⟨1, zero_le_one, le_rfl, by linarith⟩⟩
    rw [hsub, Set.Icc_self, isClosed_singleton.closure_eq]
  · refine Subset.antisymm (closure_minimal (ratSeg_subset_Icc hlt.le) isClosed_Icc) ?_
    intro z hz; rw [Metric.mem_closure_iff]; intro ε hε
    rcases eq_or_lt_of_le hz.1 with hxz_eq | hxz
    · rw [← hxz_eq]; exact ⟨x, left_mem_ratSeg x y, by simpa using hε⟩
    · rcases eq_or_lt_of_le hz.2 with hzy_eq | hzy
      · rw [hzy_eq]; exact ⟨y, right_mem_ratSeg x y, by simpa using hε⟩
      · let a := max x (z - ε); let b := min y (z + ε)
        have hab : a < b := max_lt (lt_min hlt (by linarith)) (lt_min (by linarith) (by linarith))
        obtain ⟨t, htL, htab⟩ := (dense_ratLine hlt.ne).exists_mem_open
          (isOpen_Ioo (a := a) (b := b)) ⟨(a + b) / 2, by linarith, by linarith⟩
        refine ⟨t, ?_, ?_⟩
        · rw [ratSeg_eq_ratLine_inter_Icc hlt.le]
          exact ⟨htL, (le_max_left x (z - ε)).trans htab.1.le,
            htab.2.le.trans (min_le_left y (z + ε))⟩
        · rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [htab.1, le_max_right x (z - ε)],
            by linarith [htab.2, min_le_right y (z + ε)]⟩

end RationalLines

section DarbouxAndBaire

/-- A function `f : ℝ → ℝ` is *Darboux* if it satisfies the intermediate-value property on
`Set.univ`. -/
@[expose]
def IsDarboux (f : ℝ → ℝ) : Prop := Real.IsDarbouxOn f Set.univ

theorem isDarboux_def (f : ℝ → ℝ) : IsDarboux f = Real.IsDarbouxOn f Set.univ := rfl
@[simp, grind =] theorem isDarboux_iff {f : ℝ → ℝ} :
    IsDarboux f ↔ Real.IsDarbouxOn f Set.univ := Iff.rfl

theorem isDarboux_iff_Ioo {f : ℝ → ℝ} :
    IsDarboux f ↔ ∀ x y : ℝ, x < y → Set.uIoo (f x) (f y) ⊆ f '' Set.Ioo x y := by
  rw [isDarboux_iff, Real.isDarbouxOn_iff_Ioo]; simp

theorem isDarboux_iff_strict {f : ℝ → ℝ} :
    IsDarboux f ↔
      ∀ x y : ℝ, x < y → f x ≠ f y → ∀ ξ ∈ Set.uIoo (f x) (f y),
        ∃ η ∈ Set.Ioo x y, f η = ξ := by
  rw [isDarboux_iff_Ioo]
  refine ⟨fun h x y hxy _ ξ hξ ↦ h x y hxy hξ, fun h x y hxy ξ hξ ↦ ?_⟩
  by_cases hfx : f x = f y
  · rw [hfx, Set.uIoo_self] at hξ; exact False.elim hξ
  · exact h x y hxy hfx ξ hξ

theorem continuous_isDarboux {f : ℝ → ℝ} (hf : Continuous f) : IsDarboux f :=
  hf.continuousOn.isDarbouxOn convex_univ

/-- A function `f : ℝ → ℝ` is *strongly Darboux* if `f '' I = Set.univ` for every nondegenerate
interval `I : Set ℝ`. -/
@[expose]
def IsStronglyDarboux (f : ℝ → ℝ) : Prop :=
  ∀ I : Set ℝ, I.OrdConnected → (∃ a ∈ I, ∃ b ∈ I, a < b) → f '' I = Set.univ

theorem isStronglyDarboux_def (f : ℝ → ℝ) :
    IsStronglyDarboux f =
      (∀ I : Set ℝ, I.OrdConnected → (∃ a ∈ I, ∃ b ∈ I, a < b) → f '' I = Set.univ) := rfl

@[simp, grind =] theorem isStronglyDarboux_iff {f : ℝ → ℝ} :
    IsStronglyDarboux f ↔
      ∀ I : Set ℝ, I.OrdConnected → (∃ a ∈ I, ∃ b ∈ I, a < b) → f '' I = Set.univ := Iff.rfl

theorem isStronglyDarboux_iff_forall_Ioo {f : ℝ → ℝ} :
    IsStronglyDarboux f ↔ ∀ a b : ℝ, a < b → f '' Set.Ioo a b = Set.univ := by
  constructor
  · intro hf a b hab
    exact hf (Set.Ioo a b) Set.ordConnected_Ioo
      ⟨a + (b - a) / 3, ⟨by linarith, by linarith⟩,
       a + 2 * (b - a) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
  · intro hf I hI ⟨a, ha, b, hb, hab⟩
    refine Subset.antisymm (Set.subset_univ _) ?_
    rw [← hf a b hab]
    exact Set.image_mono (Set.Ioo_subset_Icc_self.trans (hI.out ha hb))

theorem isStronglyDarboux_iff_forall_isOpenInterval {f : ℝ → ℝ} :
    IsStronglyDarboux f ↔ ∀ I : Set ℝ, Real.IsOpenInterval I → f '' I = Set.univ := by
  rw [isStronglyDarboux_iff_forall_Ioo]
  constructor
  · intro hf I hI; obtain ⟨x, hx⟩ := hI.nonempty
    obtain ⟨a, b, hxab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.isOpen.mem_nhds hx)
    refine Subset.antisymm (Set.subset_univ _) ?_
    rw [← hf a b (hxab.1.trans hxab.2)]; exact Set.image_mono hsub
  · intro hf a b hab; exact hf (Set.Ioo a b) (Real.isOpenInterval_Ioo hab)

theorem IsStronglyDarboux.isDarboux {f : ℝ → ℝ} (hf : IsStronglyDarboux f) : IsDarboux f :=
  Real.isDarbouxOn_of_forall_openInterval_image_univ
    (isStronglyDarboux_iff_forall_isOpenInterval.mp hf)

/-- The class $\mathcal{U}$ of functions `ℝ → ℝ` that are uniform limits of sequences of Darboux
functions. -/
@[expose]
def IsUnifLimDarboux (f : ℝ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ → ℝ, (∀ n, IsDarboux (g n)) ∧ TendstoUniformly g f Filter.atTop

theorem isUnifLimDarboux_def (f : ℝ → ℝ) :
    IsUnifLimDarboux f =
      (∃ g : ℕ → ℝ → ℝ, (∀ n, IsDarboux (g n)) ∧ TendstoUniformly g f Filter.atTop) := rfl

@[simp, grind =] theorem isUnifLimDarboux_iff {f : ℝ → ℝ} :
    IsUnifLimDarboux f ↔
      ∃ g : ℕ → ℝ → ℝ, (∀ n, IsDarboux (g n)) ∧ TendstoUniformly g f Filter.atTop := Iff.rfl

theorem IsDarboux.isUnifLimDarboux {f : ℝ → ℝ} (hf : IsDarboux f) : IsUnifLimDarboux f :=
  ⟨fun _ ↦ f, fun _ ↦ hf, fun _ hu ↦ Filter.Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hu⟩

/-- **Baire's continuity theorem** on `ℝ`: for every Baire class one function `f : ℝ → ℝ`, the
continuity locus `{x : ℝ | ContinuousAt f x}` is a dense $G_\delta$ subset of `ℝ`. -/
theorem baire_continuity_real {f : ℝ → ℝ} (hf : IsBaireClassOne f) :
    IsGδ {x : ℝ | ContinuousAt f x} ∧ Dense {x : ℝ | ContinuousAt f x} := by
  refine ⟨?_, hf.dense_setOf_continuousAt⟩
  rw [← setOf_oscillation_eq_zero f]
  exact isGδ_setOf_oscillation_eq_zero f

theorem exists_continuousAt_mem_Ioo_of_isBaireClassOne {f : ℝ → ℝ} (hf : IsBaireClassOne f)
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Set.Ioo a b, ContinuousAt f x := by
  obtain ⟨x, hxC, hxI⟩ := (baire_continuity_real hf).2.exists_mem_open
    (isOpen_Ioo (a := a) (b := b)) ⟨(a + b) / 2, by linarith, by linarith⟩
  exact ⟨x, hxI, hxC⟩

end DarbouxAndBaire

section QSpaces

/-- A topological space `X` is a *$Q$-space* if every subset of `X` is an $F_\sigma$ set. -/
@[expose]
def IsQSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n

theorem isQSpace_def (X : Type*) [TopologicalSpace X] :
    IsQSpace X = (∀ A : Set X, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n) := rfl
@[simp, grind =] theorem isQSpace_iff (X : Type*) [TopologicalSpace X] :
    IsQSpace X ↔ ∀ A : Set X, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n := Iff.rfl

theorem isQSpace_iff_forall_exists_isClosed (X : Type*) [TopologicalSpace X] :
    IsQSpace X ↔ ∀ A : Set X, ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n :=
  Iff.rfl

theorem isQSpace_iff_forall_isGδ (X : Type*) [TopologicalSpace X] :
    IsQSpace X ↔ ∀ A : Set X, IsGδ A := by
  constructor
  · intro hQ A
    obtain ⟨F, hFc, hFA⟩ := hQ Aᶜ
    have hAc : A = ⋂ n, (F n)ᶜ := by
      rw [← compl_compl A, hFA, Set.compl_iUnion]
    rw [hAc]
    exact IsGδ.iInter fun n ↦ (hFc n).isOpen_compl.isGδ
  · intro hG A
    obtain ⟨T, hTo, hTc, hTA⟩ := hG Aᶜ
    by_cases hTne : T.Nonempty
    · have : Countable T := hTc.to_subtype
      have : Nonempty T := hTne.to_subtype
      obtain ⟨f, hf⟩ := exists_surjective_nat T
      refine ⟨fun n ↦ (f n).1ᶜ, fun n ↦ (hTo _ (f n).2).isClosed_compl, ?_⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_compl_iff]
      constructor
      · intro hx
        by_contra hnot
        push Not at hnot
        have hxAc : x ∈ Aᶜ := by
          rw [hTA]
          intro t ht
          obtain ⟨n, hn⟩ := hf ⟨t, ht⟩
          have := hnot n
          rwa [hn] at this
        exact hxAc hx
      · rintro ⟨n, hn⟩
        by_contra hxAc
        change x ∈ Aᶜ at hxAc
        rw [hTA] at hxAc
        exact hn (hxAc (f n).1 (f n).2)
    · rw [Set.not_nonempty_iff_eq_empty] at hTne
      subst hTne
      rw [Set.sInter_empty] at hTA
      have hA_empty : A = ∅ := by
        rw [← compl_compl A, hTA, Set.compl_univ]
      exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp [hA_empty]⟩

/-- A topological space `X` is a *$Q$-set space* if it is a $Q$-space that is not
$\sigma$-discrete (`¬ TopologicalSpace.IsSigmaDiscreteSubspace (Set.univ : Set X)`). -/
@[expose]
def IsQSetSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsQSpace X ∧ ¬ TopologicalSpace.IsSigmaDiscreteSubspace (Set.univ : Set X)

theorem isQSetSpace_def (X : Type*) [TopologicalSpace X] :
    IsQSetSpace X =
      (IsQSpace X ∧ ¬ TopologicalSpace.IsSigmaDiscreteSubspace (Set.univ : Set X)) := rfl
@[simp, grind =] theorem isQSetSpace_iff (X : Type*) [TopologicalSpace X] :
    IsQSetSpace X ↔
      IsQSpace X ∧ ¬ TopologicalSpace.IsSigmaDiscreteSubspace (Set.univ : Set X) := Iff.rfl

end QSpaces

/-! ### 2. Candidate Notions for Cauchy-Hamel Continuity (`s03_candidates.tex`) -/

section CandidateNotions

/-- A function `f : ℝ → ℝ` is *symmetric at `x`* if
`f (x + h) + f (x - h) - 2 * f x → 0` as `h → 0` along `𝓝[≠] 0`. -/
@[expose]
def IsSymmetricAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝[≠] 0) (𝓝 0)

theorem isSymmetricAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsSymmetricAt f x =
      Filter.Tendsto (fun h : ℝ ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝[≠] 0) (𝓝 0) := rfl
@[simp, grind =] theorem isSymmetricAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsSymmetricAt f x ↔
      Filter.Tendsto (fun h : ℝ ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝[≠] 0) (𝓝 0) := Iff.rfl

theorem isSymmetricAt_iff_tendsto_nhds {f : ℝ → ℝ} {x : ℝ} :
    IsSymmetricAt f x ↔
      Filter.Tendsto (fun h : ℝ ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝 0) (𝓝 0) := by
  have h0 : (𝓝 (0 : ℝ)) = pure 0 ⊔ 𝓝[≠] 0 := by
    have huniv : insert (0 : ℝ) {0}ᶜ = Set.univ := by ext y; by_cases h : y = 0 <;> simp [h]
    rw [← nhdsWithin_univ, ← huniv, nhdsWithin_insert]
  rw [isSymmetricAt_iff]
  refine ⟨fun h ↦ (tendsto_sup.mpr ⟨?_, h⟩).mono_left h0.le,
    fun h ↦ h.mono_left nhdsWithin_le_nhds⟩
  rw [tendsto_pure_left]
  intro s hs
  simpa [sub_self, two_mul] using mem_of_mem_nhds hs

theorem continuousAt_isSymmetricAt {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) :
    IsSymmetricAt f x := by
  rw [isSymmetricAt_iff_tendsto_nhds]
  have ht1 : Tendsto (fun h : ℝ ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have ht2 : Tendsto (fun h : ℝ ↦ x - h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have h1 : Tendsto (fun h : ℝ ↦ f (x + h)) (𝓝 0) (𝓝 (f x)) := hf.tendsto.comp ht1
  have h2 : Tendsto (fun h : ℝ ↦ f (x - h)) (𝓝 0) (𝓝 (f x)) := hf.tendsto.comp ht2
  have h3 : Tendsto (fun h : ℝ ↦ f (x + h) + f (x - h) - 2 * f x) (𝓝 0)
      (𝓝 (f x + f x - 2 * f x)) :=
    (h1.add h2).sub tendsto_const_nhds
  simpa [two_mul] using h3

theorem addMonoidHom_isSymmetricAt (H : ℝ →+ ℝ) (x : ℝ) : IsSymmetricAt H x := by
  rw [isSymmetricAt_iff_tendsto_nhds]
  have h0 : (fun h : ℝ ↦ H (x + h) + H (x - h) - 2 * H x) = fun _ ↦ 0 := by
    ext h; simp only [map_add, map_sub]; ring
  rw [h0]; exact tendsto_const_nhds

/-- A function `f : ℝ → ℝ` is *locally almost continuous* if for every `x : ℝ` and every
neighborhood `V ∈ 𝓝 (f x)`, `x ∈ interior (closure (f ⁻¹' V))`. -/
@[expose]
def IsLocallyAlmostContinuous (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ interior (closure (f ⁻¹' V))

theorem isLocallyAlmostContinuous_def (f : ℝ → ℝ) :
    IsLocallyAlmostContinuous f =
      (∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ interior (closure (f ⁻¹' V))) := rfl
@[simp, grind =] theorem isLocallyAlmostContinuous_iff {f : ℝ → ℝ} :
    IsLocallyAlmostContinuous f ↔
      ∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ interior (closure (f ⁻¹' V)) := Iff.rfl

theorem isLocallyAlmostContinuous_iff_isOpen {f : ℝ → ℝ} :
    IsLocallyAlmostContinuous f ↔
      ∀ x : ℝ, ∀ V : Set ℝ, IsOpen V → f x ∈ V → x ∈ interior (closure (f ⁻¹' V)) := by
  refine ⟨fun hf x V hVo hxV ↦ hf x V (hVo.mem_nhds hxV), fun hf x V hV ↦ ?_⟩
  obtain ⟨W, hWV, hWo, hxW⟩ := _root_.mem_nhds_iff.mp hV
  exact (interior_mono (closure_mono (preimage_mono hWV))) (hf x W hWo hxW)

theorem continuous_isLocallyAlmostContinuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsLocallyAlmostContinuous f := fun _ _ hV ↦
  (interior_mono subset_closure)
    (mem_interior_iff_mem_nhds.mpr (hf.continuousAt.preimage_mem_nhds hV))

/-- A function `f : ℝ → ℝ` is *locally almost quasicontinuous* if for every `x : ℝ` and every
neighborhood `V ∈ 𝓝 (f x)`, `x ∈ closure (interior (closure (f ⁻¹' V)))`. -/
@[expose]
def IsLocallyAlmostQuasicontinuous (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ closure (interior (closure (f ⁻¹' V)))

theorem isLocallyAlmostQuasicontinuous_def (f : ℝ → ℝ) :
    IsLocallyAlmostQuasicontinuous f =
      (∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ closure (interior (closure (f ⁻¹' V)))) := rfl
@[simp, grind =] theorem isLocallyAlmostQuasicontinuous_iff {f : ℝ → ℝ} :
    IsLocallyAlmostQuasicontinuous f ↔
      ∀ x : ℝ, ∀ V ∈ 𝓝 (f x), x ∈ closure (interior (closure (f ⁻¹' V))) := Iff.rfl

theorem isLocallyAlmostQuasicontinuous_iff_isOpen {f : ℝ → ℝ} :
    IsLocallyAlmostQuasicontinuous f ↔
      ∀ x : ℝ, ∀ V : Set ℝ, IsOpen V → f x ∈ V →
        x ∈ closure (interior (closure (f ⁻¹' V))) := by
  refine ⟨fun hf x V hVo hxV ↦ hf x V (hVo.mem_nhds hxV), fun hf x V hV ↦ ?_⟩
  obtain ⟨W, hWV, hWo, hxW⟩ := _root_.mem_nhds_iff.mp hV
  exact (closure_mono (interior_mono (closure_mono (preimage_mono hWV)))) (hf x W hWo hxW)

theorem IsLocallyAlmostContinuous.isLocallyAlmostQuasicontinuous {f : ℝ → ℝ}
    (hf : IsLocallyAlmostContinuous f) : IsLocallyAlmostQuasicontinuous f :=
  fun x V hV ↦ subset_closure (hf x V hV)

/-- A function `f : ℝ → ℝ` is *graph continuous* if the closure of its graph in `ℝ × ℝ` contains
the graph of some continuous function `g : ℝ → ℝ`. -/
@[expose]
def IsGraphContinuous (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ {p : ℝ × ℝ | p.2 = g p.1} ⊆ closure {p : ℝ × ℝ | p.2 = f p.1}

theorem isGraphContinuous_def (f : ℝ → ℝ) :
    IsGraphContinuous f =
      (∃ g : ℝ → ℝ, Continuous g ∧ {p : ℝ × ℝ | p.2 = g p.1} ⊆ closure {p : ℝ × ℝ | p.2 = f p.1}) :=
  rfl
@[simp, grind =] theorem isGraphContinuous_iff {f : ℝ → ℝ} :
    IsGraphContinuous f ↔
      ∃ g : ℝ → ℝ, Continuous g ∧ {p : ℝ × ℝ | p.2 = g p.1} ⊆ closure {p : ℝ × ℝ | p.2 = f p.1} :=
  Iff.rfl

theorem continuous_isGraphContinuous {f : ℝ → ℝ} (hf : Continuous f) : IsGraphContinuous f :=
  ⟨f, hf, subset_closure⟩

theorem addMonoidHom_isGraphContinuous (H : ℝ →+ ℝ) : IsGraphContinuous H := by
  rcases Real.eq_mul_one_or_dense_graph H with hlin | hdense
  · have hc : Continuous H := by
      rw [show (H : ℝ → ℝ) = fun x ↦ H 1 * x from funext hlin]
      exact continuous_const.mul continuous_id
    exact continuous_isGraphContinuous hc
  · exact ⟨fun _ ↦ 0, continuous_const, hdense.closure_eq ▸ Set.subset_univ _⟩

end CandidateNotions

section QContinuityDefs

private lemma continuousOn_Icc_iff_continuous {y z : ℝ} (hyz : y ≤ z) {f : ℝ → ℝ} :
    (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t) ↔
      (∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ ratSeg y z, g t = f t) := by
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ⟨Set.IccExtend hyz ((Set.Icc y z).domRestrict g),
    (continuousOn_iff_continuous_domRestrict.mp hg).Icc_extend', fun t ht ↦ ?_⟩,
    fun ⟨g, hg, hgf⟩ ↦ ⟨g, hg.continuousOn, hgf⟩⟩
  simpa [Set.IccExtend_of_mem hyz _ (ratSeg_subset_Icc hyz ht)] using hgf t ht

private lemma continuousOn_Icc_iff_subtype {y z : ℝ} (hyz : y ≤ z) {f : ℝ → ℝ} :
    (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t) ↔
      (∃ g : Set.Icc y z → ℝ, Continuous g ∧
        ∀ t (ht : t ∈ ratSeg y z), g ⟨t, ratSeg_subset_Icc hyz ht⟩ = f t) := by
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ⟨(Set.Icc y z).domRestrict g,
    continuousOn_iff_continuous_domRestrict.mp hg, fun t ht ↦ hgf t ht⟩,
    fun ⟨g, hg, hgf⟩ ↦ ⟨Set.IccExtend hyz g, hg.Icc_extend'.continuousOn, fun t ht ↦ ?_⟩⟩
  simpa [Set.IccExtend_of_mem hyz g (ratSeg_subset_Icc hyz ht)] using hgf t ht

/-- A function `f : ℝ → ℝ` is *$\mathbb{Q}$-continuous at `x` from the left* if there exists
`ε > 0` such that for every `x - ε < y < z ≤ x`, `f|_{S(y,z)}` extends continuously to
`[y, z]`. -/
@[expose]
def IsLeftQContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε < y → y < z → z ≤ x →
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t

theorem isLeftQContinuousAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsLeftQContinuousAt f x =
      (∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε < y → y < z → z ≤ x →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t) := rfl
@[simp, grind =] theorem isLeftQContinuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsLeftQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε < y → y < z → z ≤ x →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t := Iff.rfl

theorem isLeftQContinuousAt_iff_continuous {f : ℝ → ℝ} {x : ℝ} :
    IsLeftQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε < y → y < z → z ≤ x →
        ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ ratSeg y z, g t = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_continuous hyz.le

theorem isLeftQContinuousAt_iff_subtype {f : ℝ → ℝ} {x : ℝ} :
    IsLeftQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε < y → ∀ (hyz : y < z), z ≤ x →
        ∃ g : Set.Icc y z → ℝ, Continuous g ∧
          ∀ t (ht : t ∈ ratSeg y z), g ⟨t, ratSeg_subset_Icc hyz.le ht⟩ = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_subtype hyz.le

/-- A function `f : ℝ → ℝ` is *$\mathbb{Q}$-continuous at `x` from the right* if there exists
`ε > 0` such that for every `x ≤ y < z < x + ε`, `f|_{S(y,z)}` extends continuously to
`[y, z]`. -/
@[expose]
def IsRightQContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x ≤ y → y < z → z < x + ε →
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t

theorem isRightQContinuousAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsRightQContinuousAt f x =
      (∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x ≤ y → y < z → z < x + ε →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t) := rfl
@[simp, grind =] theorem isRightQContinuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsRightQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x ≤ y → y < z → z < x + ε →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t := Iff.rfl

theorem isRightQContinuousAt_iff_continuous {f : ℝ → ℝ} {x : ℝ} :
    IsRightQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x ≤ y → y < z → z < x + ε →
        ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ ratSeg y z, g t = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_continuous hyz.le

theorem isRightQContinuousAt_iff_subtype {f : ℝ → ℝ} {x : ℝ} :
    IsRightQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x ≤ y → ∀ (hyz : y < z), z < x + ε →
        ∃ g : Set.Icc y z → ℝ, Continuous g ∧
          ∀ t (ht : t ∈ ratSeg y z), g ⟨t, ratSeg_subset_Icc hyz.le ht⟩ = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_subtype hyz.le

/-- A function `f : ℝ → ℝ` is *$\mathbb{Q}$-continuous at `x`* if it is both left and right
$\mathbb{Q}$-continuous at `x`. -/
@[expose]
def IsQContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  IsLeftQContinuousAt f x ∧ IsRightQContinuousAt f x

theorem isQContinuousAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsQContinuousAt f x = (IsLeftQContinuousAt f x ∧ IsRightQContinuousAt f x) := rfl
@[simp, grind =] theorem isQContinuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsQContinuousAt f x ↔ IsLeftQContinuousAt f x ∧ IsRightQContinuousAt f x := Iff.rfl

/-- A function `f : ℝ → ℝ` is *$\mathbb{Q}$-continuous* if it is $\mathbb{Q}$-continuous at
every point `x : ℝ`. -/
@[expose]
def IsQContinuous (f : ℝ → ℝ) : Prop := ∀ x : ℝ, IsQContinuousAt f x

theorem isQContinuous_def (f : ℝ → ℝ) : IsQContinuous f = (∀ x : ℝ, IsQContinuousAt f x) := rfl
@[simp, grind =] theorem isQContinuous_iff {f : ℝ → ℝ} :
    IsQContinuous f ↔ ∀ x : ℝ, IsQContinuousAt f x := Iff.rfl

/-- A function `f : ℝ → ℝ` is *bilaterally $\mathbb{Q}$-continuous at `x`* if there exists
`ε > 0` such that for every `x - ε ≤ y < z ≤ x + ε`, `f|_{S(y,z)}` extends continuously to
`[y, z]`. -/
@[expose]
def IsBilaterallyQContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε ≤ y → y < z → z ≤ x + ε →
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t

theorem isBilaterallyQContinuousAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsBilaterallyQContinuousAt f x =
      (∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε ≤ y → y < z → z ≤ x + ε →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t) := rfl
@[simp, grind =] theorem isBilaterallyQContinuousAt_iff {f : ℝ → ℝ} {x : ℝ} :
    IsBilaterallyQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε ≤ y → y < z → z ≤ x + ε →
        ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc y z) ∧ ∀ t ∈ ratSeg y z, g t = f t := Iff.rfl

theorem isBilaterallyQContinuousAt_iff_continuous {f : ℝ → ℝ} {x : ℝ} :
    IsBilaterallyQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε ≤ y → y < z → z ≤ x + ε →
        ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ ratSeg y z, g t = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_continuous hyz.le

theorem isBilaterallyQContinuousAt_iff_subtype {f : ℝ → ℝ} {x : ℝ} :
    IsBilaterallyQContinuousAt f x ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ y z : ℝ, x - ε ≤ y → ∀ (hyz : y < z), z ≤ x + ε →
        ∃ g : Set.Icc y z → ℝ, Continuous g ∧
          ∀ t (ht : t ∈ ratSeg y z), g ⟨t, ratSeg_subset_Icc hyz.le ht⟩ = f t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ hyz _ ↦ continuousOn_Icc_iff_subtype hyz.le

/-- A function `f : ℝ → ℝ` is *bilaterally $\mathbb{Q}$-continuous* if it is bilaterally
$\mathbb{Q}$-continuous at every point `x : ℝ`. -/
@[expose]
def IsBilaterallyQContinuous (f : ℝ → ℝ) : Prop := ∀ x : ℝ, IsBilaterallyQContinuousAt f x

theorem isBilaterallyQContinuous_def (f : ℝ → ℝ) :
    IsBilaterallyQContinuous f = (∀ x : ℝ, IsBilaterallyQContinuousAt f x) := rfl
@[simp, grind =] theorem isBilaterallyQContinuous_iff {f : ℝ → ℝ} :
    IsBilaterallyQContinuous f ↔ ∀ x : ℝ, IsBilaterallyQContinuousAt f x := Iff.rfl

theorem IsBilaterallyQContinuousAt.isQContinuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : IsBilaterallyQContinuousAt f x) : IsQContinuousAt f x := by
  obtain ⟨ε, hε, h⟩ := hf
  exact ⟨⟨ε, hε, fun y z h1 h2 h3 ↦ h y z h1.le h2 (h3.trans (by linarith))⟩,
    ⟨ε, hε, fun y z h1 h2 h3 ↦ h y z (by linarith) h2 h3.le⟩⟩

theorem IsBilaterallyQContinuous.isQContinuous {f : ℝ → ℝ} (hf : IsBilaterallyQContinuous f) :
    IsQContinuous f := fun x ↦ (hf x).isQContinuousAt

theorem continuous_isBilaterallyQContinuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsBilaterallyQContinuous f :=
  fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ ⟨f, hf.continuousOn, fun _ _ ↦ rfl⟩⟩

theorem continuous_isQContinuous {f : ℝ → ℝ} (hf : Continuous f) : IsQContinuous f :=
  (continuous_isBilaterallyQContinuous hf).isQContinuous

end QContinuityDefs

section QContinuityAlgebra

theorem IsLeftQContinuousAt.add {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsLeftQContinuousAt f x) (hg : IsLeftQContinuousAt g x) :
    IsLeftQContinuousAt (f + g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z (by linarith [min_le_left ε₁ ε₂]) hyz hz
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z (by linarith [min_le_right ε₁ ε₂]) hyz hz
  exact ⟨φ + ψ, hφc.add hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsLeftQContinuousAt.smul {f : ℝ → ℝ} {x : ℝ} (α : ℝ)
    (hf : IsLeftQContinuousAt f x) : IsLeftQContinuousAt (fun t ↦ α * f t) x := by
  obtain ⟨ε, hε, hf₁⟩ := hf
  refine ⟨ε, hε, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z hy hyz hz
  exact ⟨fun t ↦ α * φ t, continuousOn_const.mul hφc, fun t ht ↦ by simp [hφeq t ht]⟩

theorem IsLeftQContinuousAt.mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsLeftQContinuousAt f x) (hg : IsLeftQContinuousAt g x) :
    IsLeftQContinuousAt (f * g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z (by linarith [min_le_left ε₁ ε₂]) hyz hz
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z (by linarith [min_le_right ε₁ ε₂]) hyz hz
  exact ⟨φ * ψ, hφc.mul hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsRightQContinuousAt.add {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsRightQContinuousAt f x) (hg : IsRightQContinuousAt g x) :
    IsRightQContinuousAt (f + g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z hy hyz (by linarith [min_le_left ε₁ ε₂])
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z hy hyz (by linarith [min_le_right ε₁ ε₂])
  exact ⟨φ + ψ, hφc.add hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsRightQContinuousAt.smul {f : ℝ → ℝ} {x : ℝ} (α : ℝ)
    (hf : IsRightQContinuousAt f x) : IsRightQContinuousAt (fun t ↦ α * f t) x := by
  obtain ⟨ε, hε, hf₁⟩ := hf
  refine ⟨ε, hε, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z hy hyz hz
  exact ⟨fun t ↦ α * φ t, continuousOn_const.mul hφc, fun t ht ↦ by simp [hφeq t ht]⟩

theorem IsRightQContinuousAt.mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsRightQContinuousAt f x) (hg : IsRightQContinuousAt g x) :
    IsRightQContinuousAt (f * g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z hy hyz (by linarith [min_le_left ε₁ ε₂])
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z hy hyz (by linarith [min_le_right ε₁ ε₂])
  exact ⟨φ * ψ, hφc.mul hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsQContinuousAt.add {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsQContinuousAt f x) (hg : IsQContinuousAt g x) : IsQContinuousAt (f + g) x :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
theorem IsQContinuousAt.smul {f : ℝ → ℝ} {x : ℝ} (α : ℝ) (hf : IsQContinuousAt f x) :
    IsQContinuousAt (fun t ↦ α * f t) x := ⟨hf.1.smul α, hf.2.smul α⟩
theorem IsQContinuousAt.mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsQContinuousAt f x) (hg : IsQContinuousAt g x) : IsQContinuousAt (f * g) x :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

theorem IsQContinuous.add {f g : ℝ → ℝ} (hf : IsQContinuous f) (hg : IsQContinuous g) :
    IsQContinuous (f + g) := fun x ↦ (hf x).add (hg x)
theorem IsQContinuous.smul {f : ℝ → ℝ} (α : ℝ) (hf : IsQContinuous f) :
    IsQContinuous (fun t ↦ α * f t) := fun x ↦ (hf x).smul α
theorem IsQContinuous.mul {f g : ℝ → ℝ} (hf : IsQContinuous f) (hg : IsQContinuous g) :
    IsQContinuous (f * g) := fun x ↦ (hf x).mul (hg x)

theorem IsBilaterallyQContinuousAt.add {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsBilaterallyQContinuousAt f x) (hg : IsBilaterallyQContinuousAt g x) :
    IsBilaterallyQContinuousAt (f + g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z (by linarith [min_le_left ε₁ ε₂]) hyz
    (by linarith [min_le_left ε₁ ε₂])
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z (by linarith [min_le_right ε₁ ε₂]) hyz
    (by linarith [min_le_right ε₁ ε₂])
  exact ⟨φ + ψ, hφc.add hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsBilaterallyQContinuousAt.smul {f : ℝ → ℝ} {x : ℝ} (α : ℝ)
    (hf : IsBilaterallyQContinuousAt f x) :
    IsBilaterallyQContinuousAt (fun t ↦ α * f t) x := by
  obtain ⟨ε, hε, hf₁⟩ := hf
  refine ⟨ε, hε, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z hy hyz hz
  exact ⟨fun t ↦ α * φ t, continuousOn_const.mul hφc, fun t ht ↦ by simp [hφeq t ht]⟩

theorem IsBilaterallyQContinuousAt.mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : IsBilaterallyQContinuousAt f x) (hg : IsBilaterallyQContinuousAt g x) :
    IsBilaterallyQContinuousAt (f * g) x := by
  obtain ⟨ε₁, hε₁, hf₁⟩ := hf; obtain ⟨ε₂, hε₂, hg₂⟩ := hg
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y z hy hyz hz ↦ ?_⟩
  obtain ⟨φ, hφc, hφeq⟩ := hf₁ y z (by linarith [min_le_left ε₁ ε₂]) hyz
    (by linarith [min_le_left ε₁ ε₂])
  obtain ⟨ψ, hψc, hψeq⟩ := hg₂ y z (by linarith [min_le_right ε₁ ε₂]) hyz
    (by linarith [min_le_right ε₁ ε₂])
  exact ⟨φ * ψ, hφc.mul hψc, fun t ht ↦ by simp [hφeq t ht, hψeq t ht]⟩

theorem IsBilaterallyQContinuous.add {f g : ℝ → ℝ}
    (hf : IsBilaterallyQContinuous f) (hg : IsBilaterallyQContinuous g) :
    IsBilaterallyQContinuous (f + g) := fun x ↦ (hf x).add (hg x)
theorem IsBilaterallyQContinuous.smul {f : ℝ → ℝ} (α : ℝ)
    (hf : IsBilaterallyQContinuous f) : IsBilaterallyQContinuous (fun t ↦ α * f t) :=
  fun x ↦ (hf x).smul α
theorem IsBilaterallyQContinuous.mul {f g : ℝ → ℝ}
    (hf : IsBilaterallyQContinuous f) (hg : IsBilaterallyQContinuous g) :
    IsBilaterallyQContinuous (f * g) := fun x ↦ (hf x).mul (hg x)

end QContinuityAlgebra

section Topologies

/-- The additive-generated topology $\tau_{\mathcal{H}}$ on `ℝ`: the coarsest topology making
every additive homomorphism `H : ℝ →+ ℝ` continuous into Euclidean `ℝ`. -/
@[expose, instance_reducible]
def tauH : TopologicalSpace ℝ :=
  ⨅ H : ℝ →+ ℝ, TopologicalSpace.induced H inferInstance

theorem tauH_def : tauH = ⨅ H : ℝ →+ ℝ, TopologicalSpace.induced H inferInstance := rfl

theorem continuous_tauH_of_addMonoidHom (H : ℝ →+ ℝ) :
    @Continuous ℝ ℝ tauH inferInstance H :=
  continuous_iInf_dom (i := H) continuous_induced_dom

theorem tauH_le_euclidean : tauH ≤ (inferInstance : TopologicalSpace ℝ) :=
  (iInf_le _ (AddMonoidHom.id ℝ)).trans_eq induced_id

theorem isOpen_tauH_of_isOpen {U : Set ℝ} (hU : IsOpen U) : IsOpen[tauH] U :=
  tauH_le_euclidean U hU

theorem tauH_eq_generateFrom :
    tauH = TopologicalSpace.generateFrom
      {U : Set ℝ | ∃ (H : ℝ →+ ℝ) (V : Set ℝ), IsOpen V ∧ H ⁻¹' V = U} := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom ?_
    rintro _ ⟨H, V, hVo, rfl⟩
    exact @Continuous.isOpen_preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) V hVo
  · refine le_iInf fun H ↦ continuous_iff_le_induced.mp ?_
    rw [continuous_def]
    intro V hVo
    exact TopologicalSpace.GenerateOpen.basic _ ⟨H, V, hVo, rfl⟩

private lemma continuous_comp_top {α : Type*} (t : TopologicalSpace α) {g : ℝ → ℝ} {f : α → ℝ}
    (hg : Continuous g) (hf : Continuous[t, inferInstance] f) :
    Continuous[t, inferInstance] (g ∘ f) :=
  (@continuous_def α ℝ t inferInstance _).mpr fun s hs ↦
    (@continuous_def α ℝ t inferInstance _).mp hf (g ⁻¹' s) (hg.isOpen_preimage s hs)

private lemma continuous_binop_top {α : Type*} (t : TopologicalSpace α) {op : ℝ × ℝ → ℝ}
    {f g : α → ℝ} (hop : Continuous op) (hf : Continuous[t, inferInstance] f)
    (hg : Continuous[t, inferInstance] g) :
    Continuous[t, inferInstance] (fun x ↦ op (f x, g x)) := by
  rw [@continuous_def α ℝ t inferInstance]
  intro s hs
  have ho : IsOpen (op ⁻¹' s) := hop.isOpen_preimage s hs
  rw [isOpen_prod_iff] at ho
  rw [@isOpen_iff_forall_mem_open α t]
  intro x hx
  obtain ⟨u, v, huo, hvo, hxu, hxv, huv⟩ := ho (f x) (g x) hx
  refine ⟨f ⁻¹' u ∩ g ⁻¹' v, fun y hy ↦ huv (Set.mk_mem_prod hy.1 hy.2),
    ((@continuous_def α ℝ t inferInstance _).mp hf u huo).inter
      ((@continuous_def α ℝ t inferInstance _).mp hg v hvo), hxu, hxv⟩

theorem continuous_tauH_add_left (a : ℝ) : @Continuous ℝ ℝ tauH tauH (fun x ↦ a + x) := by
  rw [tauH_def, continuous_iInf_rng]
  intro H; rw [continuous_induced_rng]
  have hfun : (fun x : ℝ ↦ H (a + x)) = fun x : ℝ ↦ H a + H x := by ext x; simp [map_add]
  change Continuous[tauH, inferInstance] (fun x ↦ H (a + x))
  rw [hfun]
  exact continuous_comp_top tauH (continuous_const.add continuous_id)
    (continuous_tauH_of_addMonoidHom H)

theorem isOpen_tauH_add_left {U : Set ℝ} (hU : IsOpen[tauH] U) (a : ℝ) :
    IsOpen[tauH] ((fun x ↦ a + x) ⁻¹' U) :=
  (@continuous_def ℝ ℝ tauH tauH _).mp (continuous_tauH_add_left a) U hU

theorem continuous_tauH_rat_mul (q : ℚ) :
    @Continuous ℝ ℝ tauH tauH (fun x ↦ (q : ℝ) * x) := by
  rw [tauH_def, continuous_iInf_rng]
  intro H; rw [continuous_induced_rng]
  have hfun : (fun x : ℝ ↦ H ((q : ℝ) * x)) = fun x : ℝ ↦ (q : ℝ) * H x := by
    ext x; exact Real.addMonoidHom_ratCast_mul H q x
  change Continuous[tauH, inferInstance] (fun x ↦ H ((q : ℝ) * x))
  rw [hfun]
  exact continuous_comp_top tauH (continuous_const.mul continuous_id)
    (continuous_tauH_of_addMonoidHom H)

/-- Symmetric finite-intersection neighborhood basis at `0` for `tauH`. -/
theorem mem_nhds_tauH_zero_iff {U : Set ℝ} :
    U ∈ @nhds ℝ tauH 0 ↔
      ∃ (n : ℕ) (H : Fin n → (ℝ →+ ℝ)) (δ : Fin n → ℝ), (∀ i, 0 < δ i) ∧
        (⋂ i, H i ⁻¹' Set.Ioo (-δ i) (δ i)) ⊆ U := by
  have hnhds : @nhds ℝ tauH 0 = ⨅ H : ℝ →+ ℝ, Filter.comap H (𝓝 0) := by
    rw [tauH_def, nhds_iInf]; refine iInf_congr fun H ↦ ?_; rw [nhds_induced, map_zero]
  have hbasis : ∀ H : ℝ →+ ℝ, (Filter.comap H (𝓝 0)).HasBasis
      (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ H ⁻¹' Set.Ioo (-δ) δ) := by
    intro H
    have heuc : (𝓝 (0 : ℝ)).HasBasis (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Set.Ioo (-δ) δ) := by
      convert Metric.nhds_basis_ball (x := (0 : ℝ)) using 1; ext δ; simp [Real.ball_eq_Ioo]
    exact heuc.comap H
  rw [hnhds]
  constructor
  · intro hU
    obtain ⟨⟨I, r⟩, ⟨hIfin, hrpos⟩, hsub⟩ := (Filter.HasBasis.iInf hbasis).mem_iff.mp hU
    have : Fintype I := hIfin.fintype
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I, fun i ↦ (e i).1, fun i ↦ r (e i), fun i ↦ hrpos (e i), ?_⟩
    refine Subset.trans ?_ hsub
    intro x hx; rw [Set.mem_iInter] at hx ⊢; intro i; simpa using hx (e.symm i)
  · rintro ⟨n, H, δ, hδ, hsub⟩
    exact mem_of_superset (iInter_mem.mpr fun i ↦
      mem_iInf_of_mem (H i) ((hbasis (H i)).mem_of_mem (hδ i))) hsub

/-- The topology $\tau_{\mathbb{Q}}$ on `ℝ`: a set `U` is $\tau_{\mathbb{Q}}$-open iff for every
`a ∈ U` and every nonzero direction `x ≠ 0`, there is `ε > 0` such that `a + q * x ∈ U` for all
rationals `0 < q < ε`. -/
@[expose, instance_reducible]
def tauQ : TopologicalSpace ℝ where
  IsOpen U := ∀ a ∈ U, ∀ x : ℝ, x ≠ 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε → a + (q : ℝ) * x ∈ U
  isOpen_univ := fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ Set.mem_univ _⟩
  isOpen_inter _ _ hs ht a ha x hx := by
    obtain ⟨ε₁, hε₁, hs₁⟩ := hs a ha.1 x hx
    obtain ⟨ε₂, hε₂, ht₂⟩ := ht a ha.2 x hx
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq0 hq ↦
      ⟨hs₁ q hq0 (hq.trans_le (min_le_left _ _)), ht₂ q hq0 (hq.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion _ hS a ha x hx := by
    obtain ⟨U, hUS, haU⟩ := Set.mem_sUnion.mp ha
    obtain ⟨ε, hε, hU⟩ := hS U hUS a haU x hx
    exact ⟨ε, hε, fun q hq0 hq ↦ Set.mem_sUnion.mpr ⟨U, hUS, hU q hq0 hq⟩⟩

@[simp, grind =] theorem isOpen_tauQ_iff {U : Set ℝ} :
    IsOpen[tauQ] U ↔ ∀ a ∈ U, ∀ x : ℝ, x ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε → a + (q : ℝ) * x ∈ U := Iff.rfl

theorem isOpen_tauQ_iff_abs {U : Set ℝ} :
    IsOpen[tauQ] U ↔ ∀ a ∈ U, ∀ x : ℝ, x ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, |(q : ℝ)| < ε → a + (q : ℝ) * x ∈ U := by
  rw [isOpen_tauQ_iff]
  constructor
  · intro hU a ha x hx
    obtain ⟨ε₁, hε₁, hpos⟩ := hU a ha x hx
    obtain ⟨ε₂, hε₂, hneg⟩ := hU a ha (-x) (neg_ne_zero.mpr hx)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq ↦ ?_⟩
    rcases lt_trichotomy (q : ℝ) 0 with hqneg | hq0 | hqpos
    · have hq' : 0 < ((-q : ℚ) : ℝ) := by push_cast; linarith
      have hq'' : ((-q : ℚ) : ℝ) < ε₂ := by
        rw [abs_of_neg hqneg] at hq; push_cast; exact hq.trans_le (min_le_right _ _)
      simpa using hneg (-q) hq' hq''
    · have hq0' : q = 0 := Rat.cast_eq_zero.mp hq0
      subst hq0'; simpa using ha
    · exact hpos q hqpos ((le_abs_self (q : ℝ)).trans_lt hq |>.trans_le (min_le_left _ _))
  · intro hU a ha x hx
    obtain ⟨ε, hε, h⟩ := hU a ha x hx
    exact ⟨ε, hε, fun q hq0 hq ↦ h q (by rw [abs_of_pos hq0]; exact hq)⟩

theorem continuous_tauQ_add_left (c : ℝ) : @Continuous ℝ ℝ tauQ tauQ (fun t ↦ c + t) := by
  rw [@continuous_def ℝ ℝ tauQ tauQ]; intro U hU; rw [isOpen_tauQ_iff] at hU ⊢
  intro a ha x hx; obtain ⟨ε, hε, h⟩ := hU (c + a) ha x hx
  refine ⟨ε, hε, fun q hq0 hq ↦ ?_⟩
  change c + (a + (q : ℝ) * x) ∈ U; rw [← add_assoc]; exact h q hq0 hq

/-- Left translation `t ↦ c + t` as a homeomorphism on `(ℝ, tauQ)`. -/
def homeomorphTauQAddLeft (c : ℝ) : @Homeomorph ℝ ℝ tauQ tauQ :=
  @Homeomorph.mk ℝ ℝ tauQ tauQ (Equiv.addLeft c)
    (continuous_tauQ_add_left c) (continuous_tauQ_add_left (-c))

theorem continuous_tauQ_mul_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    @Continuous ℝ ℝ tauQ tauQ (fun t ↦ r * t) := by
  rw [@continuous_def ℝ ℝ tauQ tauQ]; intro U hU; rw [isOpen_tauQ_iff] at hU ⊢
  intro a ha x hx; obtain ⟨ε, hε, h⟩ := hU (r * a) ha (r * x) (mul_ne_zero hr hx)
  refine ⟨ε, hε, fun q hq0 hq ↦ ?_⟩
  change r * (a + (q : ℝ) * x) ∈ U
  rw [show r * (a + (q : ℝ) * x) = r * a + (q : ℝ) * (r * x) by ring]
  exact h q hq0 hq

/-- Scalar multiplication `t ↦ r * t` (`r ≠ 0`) as a homeomorphism on `(ℝ, tauQ)`. -/
noncomputable def homeomorphTauQMul {r : ℝ} (hr : r ≠ 0) : @Homeomorph ℝ ℝ tauQ tauQ :=
  @Homeomorph.mk ℝ ℝ tauQ tauQ
    { toFun := fun t ↦ r * t, invFun := fun t ↦ r⁻¹ * t,
      left_inv := fun t ↦ by simp [hr], right_inv := fun t ↦ by simp [hr] }
    (continuous_tauQ_mul_of_ne_zero hr) (continuous_tauQ_mul_of_ne_zero (inv_ne_zero hr))

/-- A function `f : ℝ → ℝ` is *$\tau_{\mathbb{Q}}$-continuous* if it is continuous as a map
`(ℝ, tauQ) → (ℝ, τ_std)`. -/
@[expose]
def IsTauQContinuous (f : ℝ → ℝ) : Prop := @Continuous ℝ ℝ tauQ inferInstance f

theorem isTauQContinuous_def (f : ℝ → ℝ) :
    IsTauQContinuous f = @Continuous ℝ ℝ tauQ inferInstance f := rfl
@[simp, grind =] theorem isTauQContinuous_iff {f : ℝ → ℝ} :
    IsTauQContinuous f ↔ @Continuous ℝ ℝ tauQ inferInstance f := Iff.rfl

theorem isTauQContinuous_iff_isOpen {f : ℝ → ℝ} :
    IsTauQContinuous f ↔ ∀ V : Set ℝ, IsOpen V → IsOpen[tauQ] (f ⁻¹' V) :=
  @continuous_def ℝ ℝ tauQ inferInstance f

/-- A function `f : ℝ → ℝ` is *$\tau_{\mathcal{H}}$-continuous* if it is continuous as a map
`(ℝ, tauH) → (ℝ, τ_std)`. -/
@[expose]
def IsTauHContinuous (f : ℝ → ℝ) : Prop := @Continuous ℝ ℝ tauH inferInstance f

theorem isTauHContinuous_def (f : ℝ → ℝ) :
    IsTauHContinuous f = @Continuous ℝ ℝ tauH inferInstance f := rfl
@[simp, grind =] theorem isTauHContinuous_iff {f : ℝ → ℝ} :
    IsTauHContinuous f ↔ @Continuous ℝ ℝ tauH inferInstance f := Iff.rfl

theorem isTauHContinuous_iff_isOpen {f : ℝ → ℝ} :
    IsTauHContinuous f ↔ ∀ V : Set ℝ, IsOpen V → IsOpen[tauH] (f ⁻¹' V) :=
  @continuous_def ℝ ℝ tauH inferInstance f

theorem addMonoidHom_isTauHContinuous (H : ℝ →+ ℝ) : IsTauHContinuous H :=
  continuous_tauH_of_addMonoidHom H

theorem continuous_isTauHContinuous {f : ℝ → ℝ} (hf : Continuous f) : IsTauHContinuous f :=
  continuous_le_dom tauH_le_euclidean hf

theorem IsTauQContinuous.add {f g : ℝ → ℝ} (hf : IsTauQContinuous f) (hg : IsTauQContinuous g) :
    IsTauQContinuous (f + g) :=
  continuous_binop_top tauQ continuous_add hf hg

theorem IsTauQContinuous.smul {f : ℝ → ℝ} (α : ℝ) (hf : IsTauQContinuous f) :
    IsTauQContinuous (fun t ↦ α * f t) :=
  continuous_comp_top tauQ (continuous_const.mul continuous_id) hf

theorem IsTauQContinuous.mul {f g : ℝ → ℝ} (hf : IsTauQContinuous f) (hg : IsTauQContinuous g) :
    IsTauQContinuous (f * g) :=
  continuous_binop_top tauQ continuous_mul hf hg

theorem IsTauHContinuous.add {f g : ℝ → ℝ} (hf : IsTauHContinuous f) (hg : IsTauHContinuous g) :
    IsTauHContinuous (f + g) :=
  continuous_binop_top tauH continuous_add hf hg

theorem IsTauHContinuous.smul {f : ℝ → ℝ} (α : ℝ) (hf : IsTauHContinuous f) :
    IsTauHContinuous (fun t ↦ α * f t) :=
  continuous_comp_top tauH (continuous_const.mul continuous_id) hf

theorem IsTauHContinuous.mul {f g : ℝ → ℝ} (hf : IsTauHContinuous f) (hg : IsTauHContinuous g) :
    IsTauHContinuous (f * g) :=
  continuous_binop_top tauH continuous_mul hf hg

end Topologies

/-! ### 3. Basic Inclusions and First Regularity Theorems (`first_results.tex`) -/

section FirstResults

/-- Every additive homomorphism `H : ℝ →+ ℝ` is $\tau_{\mathbb{Q}}$-continuous. -/
theorem addMonoidHom_isTauQContinuous (H : ℝ →+ ℝ) : IsTauQContinuous H := by
  rw [isTauQContinuous_iff_isOpen]
  intro V hV a ha x _
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hV (H a) ha
  by_cases hHx : H x = 0
  · refine ⟨1, zero_lt_one, fun q _ _ ↦ ?_⟩
    have heq : H (a + (q : ℝ) * x) = H a := by
      rw [map_add, Real.addMonoidHom_ratCast_mul, hHx, mul_zero, add_zero]
    rw [Set.mem_preimage, heq]
    exact hrball (Metric.mem_ball_self hr)
  · have hHx_pos : 0 < |H x| := abs_pos.mpr hHx
    refine ⟨r / |H x|, div_pos hr hHx_pos, fun q hq0 hq ↦ ?_⟩
    rw [Set.mem_preimage, map_add, Real.addMonoidHom_ratCast_mul]
    apply hrball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hq0]
    exact (mul_lt_mul_of_pos_right hq hHx_pos).trans_eq (div_mul_cancel₀ _ hHx_pos.ne')

/-- The topology $\tau_{\mathbb{Q}}$ refines $\tau_{\mathcal{H}}$ (`tauQ ≤ tauH`). -/
theorem tauQ_le_tauH : tauQ ≤ tauH := by
  rw [tauH_def]
  exact le_iInf fun H ↦ continuous_iff_le_induced.mp (addMonoidHom_isTauQContinuous H)

theorem isOpen_tauQ_of_isOpen_tauH {U : Set ℝ} (hU : IsOpen[tauH] U) : IsOpen[tauQ] U :=
  tauQ_le_tauH U hU

theorem tauQ_le_euclidean : tauQ ≤ (inferInstance : TopologicalSpace ℝ) :=
  tauQ_le_tauH.trans tauH_le_euclidean

theorem isOpen_tauQ_of_isOpen {U : Set ℝ} (hU : IsOpen U) : IsOpen[tauQ] U :=
  tauQ_le_euclidean U hU

/-- Every $\tau_{\mathcal{H}}$-continuous function is $\tau_{\mathbb{Q}}$-continuous. -/
theorem IsTauHContinuous.isTauQContinuous {f : ℝ → ℝ} (hf : IsTauHContinuous f) :
    IsTauQContinuous f :=
  continuous_le_dom tauQ_le_tauH hf

private lemma tauQ_dir_of_continuous_seg {V : Set ℝ} {f φ : ℝ → ℝ} {a h r : ℝ} {q₀ : ℚ}
    (hq₀pos : 0 < q₀) (hh : h ≠ 0) (hrball : Metric.ball (f a) r ⊆ V) (hr : 0 < r)
    (hφc : Continuous φ) (hφeq : ∀ t ∈ ratSeg a (a + (q₀ : ℝ) * h), φ t = f t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε → a + (q : ℝ) * h ∈ f ⁻¹' V := by
  have hφa : φ a = f a := hφeq a (left_mem_ratSeg _ _)
  obtain ⟨η, hη, hηdist⟩ := Metric.continuousAt_iff.mp hφc.continuousAt r hr
  have hhabs : 0 < |h| := abs_pos.mpr hh
  refine ⟨min (q₀ : ℝ) (η / |h|), lt_min (Rat.cast_pos.mpr hq₀pos) (div_pos hη hhabs),
    fun q hq0 hq ↦ ?_⟩
  have hq_q₀ : (q : ℝ) ≤ q₀ := (hq.trans_le (min_le_left _ _)).le
  have hq_η : (q : ℝ) < η / |h| := hq.trans_le (min_le_right _ _)
  have hmem_seg : a + (q : ℝ) * h ∈ ratSeg a (a + (q₀ : ℝ) * h) := by
    rw [ratSeg_comm]
    refine ⟨q / q₀, div_nonneg (Rat.cast_nonneg.mp hq0.le) hq₀pos.le,
      div_le_one_of_le₀ (Rat.cast_le.mp hq_q₀) hq₀pos.le, ?_⟩
    have hq₀ne : (q₀ : ℝ) ≠ 0 := (Rat.cast_pos.mpr hq₀pos).ne'
    push_cast; field_simp [hq₀ne]; ring
  have hdist_dom : dist (a + (q : ℝ) * h) a < η := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hq0]
    exact (mul_lt_mul_of_pos_right hq_η hhabs).trans_eq (div_mul_cancel₀ _ hhabs.ne')
  rw [Set.mem_preimage, ← hφeq _ hmem_seg]
  exact hrball (by simpa [hφa] using hηdist hdist_dom)

/-- Every $\mathbb{Q}$-continuous function is $\tau_{\mathbb{Q}}$-continuous. -/
theorem IsQContinuous.isTauQContinuous {f : ℝ → ℝ} (hf : IsQContinuous f) :
    IsTauQContinuous f := by
  rw [isTauQContinuous_iff_isOpen]
  intro V hV a ha h hh
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hV (f a) ha
  rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
  · obtain ⟨δ, hδ, hleft⟩ := isLeftQContinuousAt_iff_continuous.mp (hf a).1
    obtain ⟨q₀, hq₀pos, hq₀lt⟩ := exists_rat_btwn (div_pos hδ (abs_pos.mpr hh))
    have hq₀_abs : (q₀ : ℝ) < δ / (-h) := by rwa [abs_of_neg hh_neg] at hq₀lt
    have h1 : a - δ < a + (q₀ : ℝ) * h := by
      have : (q₀ : ℝ) * (-h) < δ := (lt_div_iff₀ (neg_pos.mpr hh_neg)).mp hq₀_abs; linarith
    have h2 : a + (q₀ : ℝ) * h < a := by
      have : (q₀ : ℝ) * h < 0 := mul_neg_of_pos_of_neg hq₀pos hh_neg; linarith
    obtain ⟨φ, hφc, hφeq⟩ := hleft (a + (q₀ : ℝ) * h) a h1 h2 le_rfl
    exact tauQ_dir_of_continuous_seg (Rat.cast_pos.mp hq₀pos) hh hrball hr hφc
      (fun t ht ↦ hφeq t (ratSeg_comm _ _ ▸ ht))
  · obtain ⟨δ, hδ, hright⟩ := isRightQContinuousAt_iff_continuous.mp (hf a).2
    obtain ⟨q₀, hq₀pos, hq₀lt⟩ := exists_rat_btwn (div_pos hδ (abs_pos.mpr hh))
    have hq₀_abs : (q₀ : ℝ) < δ / h := by rwa [abs_of_pos hh_pos] at hq₀lt
    have h1 : a < a + (q₀ : ℝ) * h := by
      have : 0 < (q₀ : ℝ) * h := mul_pos hq₀pos hh_pos; linarith
    have h2 : a + (q₀ : ℝ) * h < a + δ := by
      have : (q₀ : ℝ) * h < δ := (lt_div_iff₀ hh_pos).mp hq₀_abs; linarith
    obtain ⟨φ, hφc, hφeq⟩ := hright a (a + (q₀ : ℝ) * h) le_rfl h1 h2
    exact tauQ_dir_of_continuous_seg (Rat.cast_pos.mp hq₀pos) hh hrball hr hφc hφeq

theorem IsBilaterallyQContinuous.isTauQContinuous {f : ℝ → ℝ} (hf : IsBilaterallyQContinuous f) :
    IsTauQContinuous f :=
  hf.isQContinuous.isTauQContinuous

theorem continuous_isTauQContinuous {f : ℝ → ℝ} (hf : Continuous f) : IsTauQContinuous f :=
  (continuous_isTauHContinuous hf).isTauQContinuous

/-- Every $\tau_{\mathbb{Q}}$-open subset of `ℝ` is preopen in the Euclidean topology. -/
theorem isPreopen_of_isOpen_tauQ {U : Set ℝ} (hU : IsOpen[tauQ] U) :
    TopologicalSpace.IsPreopen U := by
  rw [TopologicalSpace.isPreopen_iff]
  intro a ha
  obtain ⟨ε₁, hε₁, hpos⟩ := hU a ha 1 one_ne_zero
  obtain ⟨ε₂, hε₂, hneg⟩ := hU a ha (-1) (by norm_num)
  have hIoo_sub : Set.Ioo (a - ε₂) (a + ε₁) ⊆ closure U := by
    intro z hz; rw [_root_.mem_closure_iff]; intro W hW hzW
    obtain ⟨u, v, hzuv, huvsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hW.inter isOpen_Ioo).mem_nhds ⟨hzW, hz⟩)
    obtain ⟨q, _, _⟩ := exists_rat_btwn (sub_lt_sub_right (hzuv.1.trans hzuv.2) a)
    have hmem_W : a + (q : ℝ) ∈ W := (huvsub ⟨by linarith, by linarith⟩).1
    have hmem_Ioo : a + (q : ℝ) ∈ Set.Ioo (a - ε₂) (a + ε₁) := (huvsub ⟨by linarith, by linarith⟩).2
    refine ⟨a + (q : ℝ), hmem_W, ?_⟩
    rcases lt_trichotomy (q : ℝ) 0 with hqneg | hq0 | hqpos
    · have hq' : 0 < ((-q : ℚ) : ℝ) := by push_cast; linarith
      have hq'' : ((-q : ℚ) : ℝ) < ε₂ := by push_cast; linarith [hmem_Ioo.1]
      simpa using hneg (-q) hq' hq''
    · have hq0' : q = 0 := Rat.cast_eq_zero.mp hq0
      subst hq0'; simpa using ha
    · exact by simpa using hpos q hqpos (by linarith [hmem_Ioo.2])
  exact interior_maximal hIoo_sub isOpen_Ioo ⟨by linarith, by linarith⟩

/-- Every $\tau_{\mathbb{Q}}$-continuous function is locally almost continuous. -/
theorem IsTauQContinuous.isLocallyAlmostContinuous {f : ℝ → ℝ} (hf : IsTauQContinuous f) :
    IsLocallyAlmostContinuous f := by
  rw [isLocallyAlmostContinuous_iff_isOpen]
  intro x V hV hxV
  exact isPreopen_of_isOpen_tauQ ((isTauQContinuous_iff_isOpen.mp hf) V hV) hxV

/-- Every additive homomorphism `H : ℝ →+ ℝ` is bilaterally $\mathbb{Q}$-continuous. -/
theorem addMonoidHom_isBilaterallyQContinuous (H : ℝ →+ ℝ) :
    IsBilaterallyQContinuous H := by
  intro x
  refine ⟨1, zero_lt_one, fun y z _ hyz _ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ ((z - t) / (z - y)) * H y + ((t - y) / (z - y)) * H z
  refine ⟨g, ?_, fun t ht ↦ ?_⟩
  · have hc1 : Continuous fun t : ℝ ↦ (z - t) / (z - y) :=
      (continuous_const.sub continuous_id).div_const (z - y)
    have hc2 : Continuous fun t : ℝ ↦ (t - y) / (z - y) :=
      (continuous_id.sub continuous_const).div_const (z - y)
    exact ((hc1.mul continuous_const).add (hc2.mul continuous_const)).continuousOn
  · obtain ⟨q, _, _, rfl⟩ := ht
    have hzy : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
    have h1 : (z - ((q : ℝ) * y + (1 - (q : ℝ)) * z)) / (z - y) = (q : ℝ) := by
      field_simp [hzy]; ring
    have h2 : (((q : ℝ) * y + (1 - (q : ℝ)) * z) - y) / (z - y) = 1 - (q : ℝ) := by
      field_simp [hzy]; ring
    have hm1 : H ((q : ℝ) * y) = (q : ℝ) * H y := Real.addMonoidHom_ratCast_mul H q y
    have hm2 : H ((1 - (q : ℝ)) * z) = (1 - (q : ℝ)) * H z := by
      simpa using Real.addMonoidHom_ratCast_mul H (1 - q) z
    dsimp [g]
    rw [h1, h2, map_add, hm1, hm2]

theorem addMonoidHom_isQContinuous (H : ℝ →+ ℝ) : IsQContinuous H :=
  (addMonoidHom_isBilaterallyQContinuous H).isQContinuous

end FirstResults

end Papers.arxiv_2608_16942

end
