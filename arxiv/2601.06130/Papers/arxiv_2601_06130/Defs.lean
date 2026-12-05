module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Andres Granada Diaz, Simeon Casanova
   Trujillo, Fredy E. Hoyos, "Derivative for Functions $f : G \to H$, Where $G$ Is a Metric
   Divisible Group", arXiv:2601.06130 (v1), https://arxiv.org/abs/2601.06130, DOI:
   https://doi.org/10.3390/math10193559. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.MetricSpace.Algebra

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Group Metrics, Bounded Supremum Metric on Continuous Homomorphisms, and Carathéodory Derivatives

Foundational definitions and algebraic-metric structures of Sections 2 and 3 of Granada Díaz,
Casanova Trujillo, and Hoyos (`arXiv:2601.06130v1`), formalized under standard Lean axioms:

1. **Group metrics (`IsGroupMetric`, `IsAddGroupMetric`)**: compatible metrics on `(H, *, d)` with
   `d (x * y) 1 ≤ d x 1 * d y 1 + d x 1 + d y 1` and right-translation Lipschitz bounds;
   instantiated on right-invariant metric groups, normed additive groups, `ℝ`,
   `Matrix (Fin n) (Fin n) ℝ`, `ℂˣ`, and `Multiplicative ℝ`.
2. **Bounded supremum metric (`boundedSupDist`, `boundedSupAddDist`)**: equips `G →ₜ* H` and
   `G →ₜ+ H` with `d̃(φ, ψ) = ⨆ t : G, d_H(φ t, ψ t) / (1 + d_H(φ t, ψ t))`, characterizes
   `\tilde{\mathrm{Hom}}(G; H)` via continuity at `1`, and proves Propositions 2.4–2.6.
3. **Divisible metric groups (`IsDivisibleMetricGroup`, `IsAddDivisibleMetricGroup`)**: metric
   groups with unique `n`-th roots (`n ≠ 0`) and `Tendsto (fun n ↦ root x n) atTop (𝓝 1)`.
4. **Carathéodory differentiability (`HasGroupDerivAt`, `GroupDifferentiableAt`, `groupDeriv`)**:
   factorization `f x * (f a)⁻¹ = φ_f x (x * a⁻¹)` on a neighborhood of `a` with `φ_f` continuous at
   `a` into `(G →ₜ* H, d̃)` (and additive counterparts).

## Formalization Notes

Theorem 2.7 (`\label{thm1}`, `template.tex:232-238`) does not hold as stated for the global
supremum metric on non-compact locally compact metric groups such as `ℝ`; see
`Papers/arxiv-2601.06130/README.md` (`## Formalization Notes` and `## Refuted Key Results`) and
`Papers/arxiv-2601.06130/Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal Pointwise Uniformity Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_06130

/-! ### 1. Group Metrics (Section 2, Definition 2.1) -/

section GroupMetric

/-- A metric on a group `H` is a **group metric** if `d (x * y) 1 ≤ d x 1 * d y 1 + d x 1 + d y 1`
for all `x, y : H` and right translation by each `k : H` is Lipschitz with some `c_k > 0`. -/
class IsGroupMetric (H : Type*) [Group H] [PseudoMetricSpace H] : Prop where
  dist_mul_one_le : ∀ x y : H, dist (x * y) 1 ≤ dist x 1 * dist y 1 + dist x 1 + dist y 1
  exists_right_mul_lipschitz : ∀ k : H,
    ∃ c : ℝ, 0 < c ∧ ∀ x y : H, dist (x * k) (y * k) ≤ c * dist x y

/-- A metric on an additive group `H` is an **additive group metric** if
`d (x + y) 0 ≤ d x 0 * d y 0 + d x 0 + d y 0` for all `x, y : H` and right translation by each
`k : H` is Lipschitz with some `c_k > 0`. -/
class IsAddGroupMetric (H : Type*) [AddGroup H] [PseudoMetricSpace H] : Prop where
  dist_add_zero_le : ∀ x y : H, dist (x + y) 0 ≤ dist x 0 * dist y 0 + dist x 0 + dist y 0
  exists_right_add_lipschitz : ∀ k : H,
    ∃ c : ℝ, 0 < c ∧ ∀ x y : H, dist (x + k) (y + k) ≤ c * dist x y

attribute [to_additive] IsGroupMetric

/-- Definitional unfolding of `IsGroupMetric`. -/
@[to_additive /-- Definitional unfolding of `IsAddGroupMetric`. -/]
lemma isGroupMetric_def (H : Type*) [Group H] [PseudoMetricSpace H] :
    IsGroupMetric H ↔
      (∀ x y : H, dist (x * y) 1 ≤ dist x 1 * dist y 1 + dist x 1 + dist y 1) ∧
      (∀ k : H, ∃ c : ℝ, 0 < c ∧ ∀ x y : H, dist (x * k) (y * k) ≤ c * dist x y) :=
  ⟨fun h ↦ ⟨h.dist_mul_one_le, h.exists_right_mul_lipschitz⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[to_additive (attr := simp, grind =)]
theorem isGroupMetric_iff {H : Type*} [Group H] [PseudoMetricSpace H] :
    IsGroupMetric H ↔
      (∀ x y : H, dist (x * y) 1 ≤ dist x 1 * dist y 1 + dist x 1 + dist y 1) ∧
      (∀ k : H, ∃ c : ℝ, 0 < c ∧ ∀ x y : H, dist (x * k) (y * k) ≤ c * dist x y) :=
  isGroupMetric_def H

/-- Any right-invariant pseudometric on a group satisfies `IsGroupMetric` with `c_k = 1`. -/
@[to_additive /-- Any right-invariant pseudometric on an additive group satisfies
`IsAddGroupMetric` with `c_k = 1`. -/]
theorem isGroupMetric_of_isRightInvariantDist {H : Type*} [Group H] [PseudoMetricSpace H]
    (hd : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ)) : IsGroupMetric H where
  dist_mul_one_le x y := by
    have htri : dist (x * y) 1 ≤ dist (x * y) y + dist y 1 := dist_triangle (x * y) y 1
    have hinv : dist (x * y) y = dist x 1 := by simpa using hd x 1 y
    linarith [mul_nonneg (dist_nonneg (x := x) (y := 1)) (dist_nonneg (x := y) (y := 1))]
  exists_right_mul_lipschitz k :=
    ⟨1, zero_lt_one, fun x y ↦ by rw [one_mul]; exact (hd x y k).le⟩

/-- Every seminormed additive commutative group carries a canonical `IsAddGroupMetric`. -/
instance isAddGroupMetric_of_seminormedAddCommGroup {E : Type*} [SeminormedAddCommGroup E] :
    IsAddGroupMetric E :=
  isAddGroupMetric_of_isRightInvariantDist fun x y g ↦ by
    simp only [dist_eq_norm, add_sub_add_right_eq_sub]

/-- `ℝ` with the standard metric is an additive group metric space. -/
instance instIsAddGroupMetricReal : IsAddGroupMetric ℝ := isAddGroupMetric_of_seminormedAddCommGroup

/-- Square matrices `Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius norm carry a canonical
`IsAddGroupMetric`. -/
instance instIsAddGroupMetricMatrix (n : ℕ) : IsAddGroupMetric (Matrix (Fin n) (Fin n) ℝ) :=
  isAddGroupMetric_of_seminormedAddCommGroup

/-- The multiplicative group `ℂˣ` of nonzero complex numbers equipped with the induced Euclidean
metric `d(x, y) = ‖(x : ℂ) - (y : ℂ)‖` is a group metric space. -/
theorem isGroupMetric_unitsComplex :
    @IsGroupMetric ℂˣ _ (MetricSpace.induced (Units.val : ℂˣ → ℂ) Units.val_injective
      inferInstance).toPseudoMetricSpace := by
  refine @IsGroupMetric.mk ℂˣ _ (MetricSpace.induced (Units.val : ℂˣ → ℂ) Units.val_injective
    inferInstance).toPseudoMetricSpace (fun x y ↦ ?_) (fun k ↦ ?_)
  · change dist ((x * y : ℂˣ) : ℂ) ((1 : ℂˣ) : ℂ) ≤
      dist (x : ℂ) ((1 : ℂˣ) : ℂ) * dist (y : ℂ) ((1 : ℂˣ) : ℂ) +
      dist (x : ℂ) ((1 : ℂˣ) : ℂ) + dist (y : ℂ) ((1 : ℂˣ) : ℂ)
    simp only [dist_eq_norm, Units.val_mul, Units.val_one]
    have hid : (x : ℂ) * (y : ℂ) - 1 =
        ((x : ℂ) - 1) * ((y : ℂ) - 1) + ((x : ℂ) - 1) + ((y : ℂ) - 1) := by ring
    rw [hid]
    calc ‖((x : ℂ) - 1) * ((y : ℂ) - 1) + ((x : ℂ) - 1) + ((y : ℂ) - 1)‖
        ≤ ‖((x : ℂ) - 1) * ((y : ℂ) - 1) + ((x : ℂ) - 1)‖ + ‖(y : ℂ) - 1‖ := norm_add_le _ _
      _ ≤ ‖((x : ℂ) - 1) * ((y : ℂ) - 1)‖ + ‖(x : ℂ) - 1‖ + ‖(y : ℂ) - 1‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖(x : ℂ) - 1‖ * ‖(y : ℂ) - 1‖ + ‖(x : ℂ) - 1‖ + ‖(y : ℂ) - 1‖ := by rw [norm_mul]
  · refine ⟨‖(k : ℂ)‖, norm_pos_iff.mpr k.ne_zero, fun x y ↦ ?_⟩
    change dist ((x * k : ℂˣ) : ℂ) ((y * k : ℂˣ) : ℂ) ≤ ‖(k : ℂ)‖ * dist (x : ℂ) (y : ℂ)
    simp only [dist_eq_norm, Units.val_mul]
    rw [← sub_mul, norm_mul, mul_comm]

/-- `Multiplicative ℝ` (isomorphic to `(ℝ_{>0}, ·)` via `exp`/`log`) carries a canonical
right-invariant group metric induced from `ℝ`. -/
instance instIsGroupMetricMultiplicativeReal : IsGroupMetric (Multiplicative ℝ) :=
  isGroupMetric_of_isRightInvariantDist fun x y g ↦ by
    change dist (Multiplicative.toAdd (x * g)) (Multiplicative.toAdd (y * g)) =
      dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    simp only [toAdd_mul, Real.dist_eq, add_sub_add_right_eq_sub]

end GroupMetric

/-! ### 2. Continuous Homomorphisms at the Identity & Bounded Supremum Metric
(Section 2, Definitions 2.2–2.3, Propositions 2.4–2.6) -/

section HomSpace

/-- A group homomorphism between topological groups that is continuous at `1` is globally
continuous, hence defines an element of `G →ₜ* H`. -/
@[to_additive /-- An additive group homomorphism between topological additive groups that is
continuous at `0` is globally continuous, hence defines an element of `G →ₜ+ H`. -/]
def continuousMonoidHomOfContinuousAtOne {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (hφ : ContinuousAt φ 1) : G →ₜ* H where
  toMonoidHom := φ
  continuous_toFun := continuous_of_continuousAt_one φ hφ

@[to_additive (attr := simp)]
lemma coe_continuousMonoidHomOfContinuousAtOne {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (hφ : ContinuousAt φ 1) :
    ⇑(continuousMonoidHomOfContinuousAtOne φ hφ) = φ := rfl

/-- A group homomorphism between topological groups is continuous at `1` if and only if it is
globally continuous. -/
@[to_additive /-- An additive group homomorphism between topological additive groups is continuous
at `0` if and only if it is globally continuous. -/]
theorem continuousAt_one_iff_continuous {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) : ContinuousAt φ 1 ↔ Continuous φ :=
  ⟨continuous_of_continuousAt_one φ, fun h ↦ h.continuousAt⟩

/-- Canonical equivalence between `G →ₜ* H` and group homomorphisms `G →* H` continuous at `1`. -/
@[to_additive /-- Canonical equivalence between `G →ₜ+ H` and additive group homomorphisms `G →+ H`
continuous at `0`. -/]
def continuousMonoidHomEquivAtOne (G H : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    (G →ₜ* H) ≃ {φ : G →* H // ContinuousAt φ 1} where
  toFun φ := ⟨φ.toMonoidHom, φ.continuous.continuousAt⟩
  invFun p := continuousMonoidHomOfContinuousAtOne p.1 p.2
  left_inv φ := by ext; rfl
  right_inv p := by ext; rfl

/-- The space `G →ₜ* H` of continuous homomorphisms is nonempty, containing the trivial
homomorphism `1 : x ↦ 1`. -/
@[to_additive addHomSpace_nonempty /-- The space `G →ₜ+ H` of continuous additive homomorphisms is
nonempty, containing the trivial additive homomorphism `0 : x ↦ 0`. -/]
theorem homSpace_nonempty (G H : Type*) [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] : Nonempty (G →ₜ* H) :=
  ⟨1⟩

/-- Auxiliary scalar compression `u ↦ u / (1 + u)` used to define the bounded supremum metric on
spaces of continuous homomorphisms. -/
def boundedRatio (u : ℝ) : ℝ := u / (1 + u)

lemma boundedRatio_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ boundedRatio u := div_nonneg hu (by linarith)

lemma boundedRatio_lt_one {u : ℝ} (hu : 0 ≤ u) : boundedRatio u < 1 := by
  rw [boundedRatio, div_lt_one (by linarith)]; linarith

lemma boundedRatio_le_one {u : ℝ} (hu : 0 ≤ u) : boundedRatio u ≤ 1 := (boundedRatio_lt_one hu).le

lemma boundedRatio_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    boundedRatio u ≤ boundedRatio v := by
  rw [boundedRatio, boundedRatio, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma boundedRatio_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    boundedRatio (u + v) ≤ boundedRatio u + boundedRatio v := by
  rw [boundedRatio, boundedRatio, boundedRatio, div_add_div _ _ (by linarith) (by linarith),
    div_le_div_iff₀ (by linarith) (by positivity)]
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hu2v : 0 ≤ u * v * u := mul_nonneg huv hu
  have huv2 : 0 ≤ u * v * v := mul_nonneg huv hv
  linarith [show (u * (1 + v) + (1 + u) * v) * (1 + (u + v)) -
    (u + v) * ((1 + u) * (1 + v)) = 2 * (u * v) + u * v * u + u * v * v by ring]

lemma boundedRatio_lt_iff {u ε : ℝ} (hu : 0 ≤ u) (hε1 : ε < 1) :
    boundedRatio u < ε ↔ u < ε / (1 - ε) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [boundedRatio, div_lt_iff₀ (by linarith), lt_div_iff₀ h1ε]
  constructor <;> intro h <;> nlinarith

lemma boundedRatio_le_mul {u c : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) :
    boundedRatio (c * u) ≤ c * boundedRatio u := by
  have hc0 : 0 ≤ c := by linarith
  rw [boundedRatio, boundedRatio, mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by linarith)]
  have hc2 : 0 ≤ c * (c - 1) := mul_nonneg hc0 (sub_nonneg.mpr hc)
  have hdiff : c * u * (1 + c * u) - c * u * (1 + u) = c * (c - 1) * u ^ 2 := by ring
  nlinarith [mul_nonneg hc2 (sq_nonneg u)]

/-- The bounded supremum distance `d̃(φ, ψ) = ⨆ t : G, dist (φ t) (ψ t) / (1 + dist (φ t) (ψ t))`
on `G →ₜ* H`. -/
def boundedSupDist {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ* H) : ℝ :=
  ⨆ t : G, boundedRatio (dist (φ t) (ψ t))

/-- Additive version of `boundedSupDist` on `G →ₜ+ H`. -/
def boundedSupAddDist {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ+ H) : ℝ :=
  ⨆ t : G, boundedRatio (dist (φ t) (ψ t))

lemma boundedSupDist_bddAbove {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ* H) :
    BddAbove (range fun t : G ↦ boundedRatio (dist (φ t) (ψ t))) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩

lemma boundedSupAddDist_bddAbove {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ+ H) :
    BddAbove (range fun t : G ↦ boundedRatio (dist (φ t) (ψ t))) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩

lemma boundedSupDist_nonneg {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ* H) : 0 ≤ boundedSupDist φ ψ :=
  le_ciSup_of_le (boundedSupDist_bddAbove φ ψ) (1 : G) (boundedRatio_nonneg dist_nonneg)

lemma boundedSupAddDist_nonneg {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ+ H) : 0 ≤ boundedSupAddDist φ ψ :=
  le_ciSup_of_le (boundedSupAddDist_bddAbove φ ψ) (0 : G) (boundedRatio_nonneg dist_nonneg)

lemma boundedSupDist_le_one {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ* H) : boundedSupDist φ ψ ≤ 1 :=
  ciSup_le fun _ ↦ boundedRatio_le_one dist_nonneg

lemma boundedSupAddDist_le_one {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ+ H) : boundedSupAddDist φ ψ ≤ 1 :=
  ciSup_le fun _ ↦ boundedRatio_le_one dist_nonneg

lemma boundedRatio_dist_le_boundedSupDist {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ* H) (t : G) :
    boundedRatio (dist (φ t) (ψ t)) ≤ boundedSupDist φ ψ :=
  le_ciSup (boundedSupDist_bddAbove φ ψ) t

lemma boundedRatio_dist_le_boundedSupAddDist {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [PseudoMetricSpace H] (φ ψ : G →ₜ+ H) (t : G) :
    boundedRatio (dist (φ t) (ψ t)) ≤ boundedSupAddDist φ ψ :=
  le_ciSup (boundedSupAddDist_bddAbove φ ψ) t

/-- Pointwise distance bound from `boundedSupDist`: if `boundedSupDist φ ψ < ε / (1 + ε)` with
`0 < ε`, then `dist (φ t) (ψ t) < ε` for all `t : G`. -/
theorem dist_lt_of_boundedSupDist_lt {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [MetricSpace H] {φ ψ : G →ₜ* H} {ε : ℝ} (hε : 0 < ε)
    (h : boundedSupDist φ ψ < ε / (1 + ε)) (t : G) : dist (φ t) (ψ t) < ε := by
  have h1 : ε / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hbr := lt_of_le_of_lt (boundedRatio_dist_le_boundedSupDist φ ψ t) h
  rw [boundedRatio_lt_iff dist_nonneg h1] at hbr
  have hsimp : (ε / (1 + ε)) / (1 - ε / (1 + ε)) = ε := by
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
  linarith

/-- Additive pointwise distance bound from `boundedSupAddDist`: if
`boundedSupAddDist φ ψ < ε / (1 + ε)` with `0 < ε`, then `dist (φ t) (ψ t) < ε` for all `t : G`. -/
theorem dist_lt_of_boundedSupAddDist_lt {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [MetricSpace H] {φ ψ : G →ₜ+ H} {ε : ℝ} (hε : 0 < ε)
    (h : boundedSupAddDist φ ψ < ε / (1 + ε)) (t : G) : dist (φ t) (ψ t) < ε := by
  have h1 : ε / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hbr := lt_of_le_of_lt (boundedRatio_dist_le_boundedSupAddDist φ ψ t) h
  rw [boundedRatio_lt_iff dist_nonneg h1] at hbr
  have hsimp : (ε / (1 + ε)) / (1 - ε / (1 + ε)) = ε := by
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
  linarith

end HomSpace

/-! Scoped `MetricSpace` instances on `ContinuousMonoidHom G H` and `ContinuousAddMonoidHom G H`
induced by the bounded supremum metric `boundedSupDist` / `boundedSupAddDist`. -/
namespace GroupDerivMetric

/-- The bounded supremum metric `boundedSupDist` makes `G →ₜ* H` a `MetricSpace`. -/
scoped instance boundedSupMetricSpace {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [MetricSpace H] : MetricSpace (G →ₜ* H) where
  dist := boundedSupDist
  dist_self φ := by simp only [boundedSupDist, dist_self, boundedRatio, zero_div, ciSup_const]
  dist_comm φ ψ := by simp only [boundedSupDist, dist_comm]
  dist_triangle φ ψ χ := by
    refine ciSup_le fun t ↦ ?_
    calc boundedRatio (dist (φ t) (χ t))
        ≤ boundedRatio (dist (φ t) (ψ t) + dist (ψ t) (χ t)) :=
          boundedRatio_mono dist_nonneg (dist_triangle _ _ _)
      _ ≤ boundedRatio (dist (φ t) (ψ t)) + boundedRatio (dist (ψ t) (χ t)) :=
          boundedRatio_add_le dist_nonneg dist_nonneg
      _ ≤ boundedSupDist φ ψ + boundedSupDist ψ χ :=
          add_le_add (boundedRatio_dist_le_boundedSupDist φ ψ t)
            (boundedRatio_dist_le_boundedSupDist ψ χ t)
  edist_dist φ ψ := (ENNReal.ofReal_eq_coe_nnreal (boundedSupDist_nonneg φ ψ)).symm
  eq_of_dist_eq_zero {φ ψ} h := by
    ext t
    have h0 : boundedRatio (dist (φ t) (ψ t)) = 0 :=
      le_antisymm (h ▸ boundedRatio_dist_le_boundedSupDist φ ψ t) (boundedRatio_nonneg dist_nonneg)
    rw [boundedRatio, div_eq_zero_iff] at h0
    rcases h0 with hd | hd
    · exact dist_eq_zero.mp hd
    · linarith [show (0 : ℝ) ≤ dist (φ t) (ψ t) from dist_nonneg]

/-- The bounded supremum metric `boundedSupAddDist` makes `G →ₜ+ H` a `MetricSpace`. -/
scoped instance boundedSupAddMetricSpace {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [MetricSpace H] : MetricSpace (G →ₜ+ H) where
  dist := boundedSupAddDist
  dist_self φ := by simp only [boundedSupAddDist, dist_self, boundedRatio, zero_div, ciSup_const]
  dist_comm φ ψ := by simp only [boundedSupAddDist, dist_comm]
  dist_triangle φ ψ χ := by
    refine ciSup_le fun t ↦ ?_
    calc boundedRatio (dist (φ t) (χ t))
        ≤ boundedRatio (dist (φ t) (ψ t) + dist (ψ t) (χ t)) :=
          boundedRatio_mono dist_nonneg (dist_triangle _ _ _)
      _ ≤ boundedRatio (dist (φ t) (ψ t)) + boundedRatio (dist (ψ t) (χ t)) :=
          boundedRatio_add_le dist_nonneg dist_nonneg
      _ ≤ boundedSupAddDist φ ψ + boundedSupAddDist ψ χ :=
          add_le_add (boundedRatio_dist_le_boundedSupAddDist φ ψ t)
            (boundedRatio_dist_le_boundedSupAddDist ψ χ t)
  edist_dist φ ψ := (ENNReal.ofReal_eq_coe_nnreal (boundedSupAddDist_nonneg φ ψ)).symm
  eq_of_dist_eq_zero {φ ψ} h := by
    ext t
    have h0 : boundedRatio (dist (φ t) (ψ t)) = 0 :=
      le_antisymm (h ▸ boundedRatio_dist_le_boundedSupAddDist φ ψ t)
        (boundedRatio_nonneg dist_nonneg)
    rw [boundedRatio, div_eq_zero_iff] at h0
    rcases h0 with hd | hd
    · exact dist_eq_zero.mp hd
    · linarith [show (0 : ℝ) ≤ dist (φ t) (ψ t) from dist_nonneg]

end GroupDerivMetric

section HomSpaceContinuity

open scoped GroupDerivMetric

/-- Evaluation at any `t : G` is continuous with respect to `boundedSupDist` on `G →ₜ* H`. -/
theorem continuous_eval_boundedSupDist {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [MetricSpace H] (t : G) :
    Continuous (fun φ : G →ₜ* H ↦ φ t) := by
  rw [Metric.continuous_iff]
  intro φ ε hε
  exact ⟨ε / (1 + ε), by positivity, fun ψ hψ ↦ dist_lt_of_boundedSupDist_lt hε hψ t⟩

/-- Evaluation at any `t : G` is continuous with respect to `boundedSupAddDist` on `G →ₜ+ H`. -/
theorem continuous_eval_boundedSupAddDist {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [MetricSpace H] (t : G) :
    Continuous (fun φ : G →ₜ+ H ↦ φ t) := by
  rw [Metric.continuous_iff]
  intro φ ε hε
  exact ⟨ε / (1 + ε), by positivity, fun ψ hψ ↦ dist_lt_of_boundedSupAddDist_lt hε hψ t⟩

/-- If `φ : G →ₜ* H` and `h : G → G` is continuous at `a`, then
`Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a)))`. -/
theorem tendsto_comp_at {G H : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] (φ : G →ₜ* H) {h : G → G} {a : G} (hh : ContinuousAt h a) :
    Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a))) :=
  (φ.continuous.tendsto (h a)).comp hh

/-- If `φ : G →ₜ+ H` and `h : G → G` is continuous at `a`, then
`Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a)))`. -/
theorem tendsto_addComp_at {G H : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddMonoid H] [TopologicalSpace H] (φ : G →ₜ+ H) {h : G → G} {a : G} (hh : ContinuousAt h a) :
    Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a))) :=
  (φ.continuous.tendsto (h a)).comp hh

/-- If `φ : G →* H` is continuous at `1` and `h : G → G` is continuous at `a`, then
`Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a)))`. -/
@[to_additive /-- If `φ : G →+ H` is continuous at `0` and `h : G → G` is continuous at `a`, then
`Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a)))`. -/]
theorem tendsto_comp_at_of_continuousAt_one {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →* H) (hφ : ContinuousAt φ 1) {h : G → G} {a : G} (hh : ContinuousAt h a) :
    Tendsto (fun x ↦ φ (h x)) (𝓝 a) (𝓝 (φ (h a))) :=
  ((continuous_of_continuousAt_one φ hφ).tendsto (h a)).comp hh

/-- Pointwise product `x ↦ φ x * ψ x` of continuous homomorphisms into an Abelian group metric
space is continuous at `1`, proved directly from `IsGroupMetric.dist_mul_one_le`. -/
@[to_additive /-- Pointwise sum `x ↦ φ x + ψ x` of continuous additive homomorphisms into an
Abelian additive group metric space is continuous at `0`, proved directly from
`IsAddGroupMetric.dist_add_zero_le`. -/]
theorem continuousAt_mul_one_of_isGroupMetric {G H : Type*} [Group G] [TopologicalSpace G]
    [CommGroup H] [MetricSpace H] [IsGroupMetric H] (φ ψ : G →ₜ* H) :
    ContinuousAt (fun x ↦ φ x * ψ x) 1 := by
  rw [ContinuousAt, map_one, map_one, mul_one, Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hφ1 : ContinuousAt φ 1 := φ.continuous.continuousAt
  have hψ1 : ContinuousAt ψ 1 := ψ.continuous.continuousAt
  rw [ContinuousAt, map_one, Metric.tendsto_nhds] at hφ1 hψ1
  filter_upwards [hφ1 (ε' / 2) (by positivity), hψ1 (ε' / 3) (by positivity)] with x hx₁ hx₂
  have hgm := IsGroupMetric.dist_mul_one_le (φ x) (ψ x)
  have hmul_lt : dist (φ x) 1 * dist (ψ x) 1 ≤ (ε' / 2) * (ε' / 3) :=
    mul_le_mul hx₁.le hx₂.le dist_nonneg (by positivity)
  have hsq_le : ε' ^ 2 ≤ ε' := by nlinarith
  calc dist (φ x * ψ x) 1
      ≤ dist (φ x) 1 * dist (ψ x) 1 + dist (φ x) 1 + dist (ψ x) 1 := hgm
    _ < (ε' / 2) * (ε' / 3) + ε' / 2 + ε' / 3 := by linarith
    _ = ε' ^ 2 / 6 + 5 * ε' / 6 := by ring
    _ ≤ ε' / 6 + 5 * ε' / 6 := by linarith
    _ = ε' := by ring
    _ ≤ ε := hε'_le

/-- Pointwise product of continuous homomorphisms into an Abelian group metric space is continuous
at `1`, hence defines a continuous homomorphism `G →ₜ* H`. -/
def mulHomOfIsGroupMetric {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H] [IsGroupMetric H]
    (φ ψ : G →ₜ* H) : G →ₜ* H :=
  continuousMonoidHomOfContinuousAtOne (φ.toMonoidHom * ψ.toMonoidHom)
    (continuousAt_mul_one_of_isGroupMetric φ ψ)

/-- Pointwise sum of continuous additive homomorphisms into an Abelian additive group metric space
is continuous at `0`, hence defines a continuous additive homomorphism `G →ₜ+ H`. -/
def addHomOfIsAddGroupMetric {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ ψ : G →ₜ+ H) : G →ₜ+ H :=
  continuousAddMonoidHomOfContinuousAtZero (φ.toAddMonoidHom + ψ.toAddMonoidHom)
    (continuousAt_add_zero_of_isAddGroupMetric φ ψ)

@[simp]
lemma mulHomOfIsGroupMetric_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ ψ : G →ₜ* H) (x : G) : mulHomOfIsGroupMetric φ ψ x = φ x * ψ x := rfl

@[simp]
lemma addHomOfIsAddGroupMetric_apply {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ ψ : G →ₜ+ H) (x : G) : addHomOfIsAddGroupMetric φ ψ x = φ x + ψ x := rfl

lemma mulHomOfIsGroupMetric_eq_mul {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ ψ : G →ₜ* H) : mulHomOfIsGroupMetric φ ψ = φ * ψ := by ext x; rfl

lemma addHomOfIsAddGroupMetric_eq_add {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ ψ : G →ₜ+ H) : addHomOfIsAddGroupMetric φ ψ = φ + ψ := by ext x; rfl

/-- `(G →ₜ* H, *)` is an Abelian group whose identity is the trivial homomorphism `1` (`t ↦ 1`)
and whose inverse is `φ⁻¹` (`t ↦ (φ t)⁻¹ = φ t⁻¹`). -/
@[to_additive /-- `(G →ₜ+ H, +)` is an Abelian additive group whose identity is `0` (`t ↦ 0`) and
whose negation is `-φ` (`t ↦ -(φ t)`). -/]
theorem mulHom_inv_apply_eq_apply_inv {G H : Type*} [Group G] [TopologicalSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : G →ₜ* H) (x : G) :
    (φ⁻¹) x = φ x⁻¹ := (map_inv φ x).symm

/-- For `φ : G →ₜ* H`, the pointwise inverse `x ↦ (φ x)⁻¹ = φ x⁻¹` is continuous at `1` by
`tendsto_comp_at` applied to `Inv.inv`, hence lies in `G →ₜ* H`. -/
def invHomOfContinuous {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : G →ₜ* H) : G →ₜ* H :=
  continuousMonoidHomOfContinuousAtOne φ.toMonoidHom⁻¹ <| by
    have h1 : Tendsto (fun x ↦ φ x⁻¹) (𝓝 (1 : G)) (𝓝 (φ (1 : G)⁻¹)) :=
      tendsto_comp_at φ continuous_inv.continuousAt
    exact (map_inv φ 1 ▸ h1).congr fun x ↦ map_inv φ x

@[simp]
lemma invHomOfContinuous_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (x : G) : invHomOfContinuous φ x = (φ x)⁻¹ := rfl

lemma invHomOfContinuous_eq_inv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) : invHomOfContinuous φ = φ⁻¹ := by ext x; rfl

/-- For `φ : G →ₜ+ H`, the pointwise negation `x ↦ -φ x = φ (-x)` is continuous at `0` by
`tendsto_addComp_at` applied to `Neg.neg`, hence lies in `G →ₜ+ H`. -/
def negHomOfContinuous {G H : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] (φ : G →ₜ+ H) : G →ₜ+ H :=
  continuousAddMonoidHomOfContinuousAtZero (-φ.toAddMonoidHom) <| by
    have h0 : Tendsto (fun x ↦ φ (-x)) (𝓝 (0 : G)) (𝓝 (φ (-(0 : G)))) :=
      tendsto_addComp_at φ continuous_neg.continuousAt
    exact (map_neg φ 0 ▸ h0).congr fun x ↦ map_neg φ x

@[simp]
lemma negHomOfContinuous_apply {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (φ : G →ₜ+ H) (x : G) : negHomOfContinuous φ x = -φ x := rfl

lemma negHomOfContinuous_eq_neg {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (φ : G →ₜ+ H) : negHomOfContinuous φ = -φ := by ext x; rfl

/-- Associativity of `mulHomOfIsGroupMetric`. -/
theorem mulHomOfIsGroupMetric_assoc {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ ψ χ : G →ₜ* H) :
    mulHomOfIsGroupMetric (mulHomOfIsGroupMetric φ ψ) χ =
      mulHomOfIsGroupMetric φ (mulHomOfIsGroupMetric ψ χ) := by
        ext x; exact mul_assoc (φ x) (ψ x) (χ x)

/-- Associativity of `addHomOfIsAddGroupMetric`. -/
theorem addHomOfIsAddGroupMetric_assoc {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ ψ χ : G →ₜ+ H) :
    addHomOfIsAddGroupMetric (addHomOfIsAddGroupMetric φ ψ) χ =
      addHomOfIsAddGroupMetric φ (addHomOfIsAddGroupMetric ψ χ) := by
  ext x; exact add_assoc (φ x) (ψ x) (χ x)

/-- Commutativity of `mulHomOfIsGroupMetric`. -/
theorem mulHomOfIsGroupMetric_comm {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ ψ : G →ₜ* H) :
    mulHomOfIsGroupMetric φ ψ = mulHomOfIsGroupMetric ψ φ := by ext x; exact mul_comm (φ x) (ψ x)

/-- Commutativity of `addHomOfIsAddGroupMetric`. -/
theorem addHomOfIsAddGroupMetric_comm {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ ψ : G →ₜ+ H) :
    addHomOfIsAddGroupMetric φ ψ = addHomOfIsAddGroupMetric ψ φ := by
      ext x; exact add_comm (φ x) (ψ x)

/-- `1` is the left identity for `mulHomOfIsGroupMetric`. -/
theorem one_mulHomOfIsGroupMetric {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ : G →ₜ* H) : mulHomOfIsGroupMetric 1 φ = φ := by ext x; exact one_mul (φ x)

/-- `0` is the left identity for `addHomOfIsAddGroupMetric`. -/
theorem zero_addHomOfIsAddGroupMetric {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ : G →ₜ+ H) : addHomOfIsAddGroupMetric 0 φ = φ := by
  ext x; exact zero_add (φ x)

/-- `invHomOfContinuous φ` is the left inverse of `φ`. -/
theorem invHomOfContinuous_mulHomOfIsGroupMetric {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    [IsGroupMetric H] (φ : G →ₜ* H) : mulHomOfIsGroupMetric (invHomOfContinuous φ) φ = 1 := by
  ext x; exact inv_mul_cancel (φ x)

/-- `negHomOfContinuous φ` is the left inverse of `φ`. -/
theorem negHomOfContinuous_addHomOfIsAddGroupMetric {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [IsAddGroupMetric H] (φ : G →ₜ+ H) : addHomOfIsAddGroupMetric (negHomOfContinuous φ) φ = 0 := by
  ext x; exact neg_add_cancel (φ x)

end HomSpaceContinuity

/-! ### 3. Metric Divisible Groups (Section 3, Definition 3.2) -/

section DivisibleMetricGroup

/-- A metric group `G` is **divisible** if it is equipped with unique `n`-th roots for all
`n ≠ 0` and `Tendsto (fun n ↦ RootableBy.root x n) atTop (𝓝 1)` for every `x : G`. -/
class IsDivisibleMetricGroup (G : Type*) [Group G] [PseudoMetricSpace G]
    extends RootableBy G ℕ where
  root_unique : ∀ {n : ℕ} (g x : G), n ≠ 0 → x ^ n = g → x = root g n
  tendsto_root_one : ∀ x : G, Tendsto (fun n : ℕ ↦ root x n) atTop (𝓝 1)

/-- Additive counterpart of `IsDivisibleMetricGroup`: unique `n`-division for `n ≠ 0` with
`Tendsto (fun n ↦ DivisibleBy.div x n) atTop (𝓝 0)`. -/
class IsAddDivisibleMetricGroup (G : Type*) [AddGroup G] [PseudoMetricSpace G]
    extends DivisibleBy G ℕ where
  div_unique : ∀ {n : ℕ} (g x : G), n ≠ 0 → n • x = g → x = div g n
  tendsto_div_zero : ∀ x : G, Tendsto (fun n : ℕ ↦ div x n) atTop (𝓝 0)

/-- Every normed `ℚ`-vector space is an additive divisible metric group (`x ↦ (n : ℚ)⁻¹ • x`). -/
instance isAddDivisibleMetricGroup_of_normedSpaceRat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ E] : IsAddDivisibleMetricGroup E where
  div x n := if n = 0 then 0 else (n : ℚ)⁻¹ • x
  div_zero _ := ite_eq_left rfl
  div_cancel {n} x hn := by
    rw [ite_eq_right hn, ← Nat.cast_smul_eq_nsmul ℚ n, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  div_unique {n} g x hn hnx := by
    rw [ite_eq_right hn]
    have hq : ((n : ℚ)⁻¹) • (n • x) = ((n : ℚ)⁻¹) • g := congrArg (((n : ℚ)⁻¹) • ·) hnx
    rw [← Nat.cast_smul_eq_nsmul ℚ n, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul] at hq
    exact hq
  tendsto_div_zero x := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℚ)⁻¹) • x) atTop (𝓝 ((0 : ℚ) • x)) := by
      have hq : Tendsto (fun n : ℕ ↦ ((n : ℚ)⁻¹)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop] at hinv ⊢
        intro ε hε
        rcases hinv ε hε with ⟨N, hN⟩
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        simp only [Rat.dist_eq, Rat.cast_zero, sub_zero, Rat.cast_inv, Rat.cast_natCast,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
        exact hlt
      exact hq.smul_const x
    rw [zero_smul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [ite_eq_right hn]

/-- `ℝ` is an additive divisible metric group. -/
instance instIsAddDivisibleMetricGroupReal : IsAddDivisibleMetricGroup ℝ :=
  isAddDivisibleMetricGroup_of_normedSpaceRat

/-- `Matrix (Fin n) (Fin n) ℝ` under the Frobenius norm is an additive divisible metric group. -/
instance instIsAddDivisibleMetricGroupMatrix (n : ℕ) :
    IsAddDivisibleMetricGroup (Matrix (Fin n) (Fin n) ℝ) :=
  isAddDivisibleMetricGroup_of_normedSpaceRat

/-- `Multiplicative ℝ` (isomorphic to `(ℝ_{>0}, ·)`) is a multiplicative divisible metric group
with unique `n`-th root `Multiplicative.ofAdd (DivisibleBy.div (Multiplicative.toAdd x) n)`. -/
instance instIsDivisibleMetricGroupMultiplicativeReal :
    IsDivisibleMetricGroup (Multiplicative ℝ) where
  root x n := Multiplicative.ofAdd (DivisibleBy.div (Multiplicative.toAdd x) n)
  root_zero x := by simp [DivisibleBy.div_zero]
  root_cancel {n} x hn := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, DivisibleBy.div_cancel _ hn]
  root_unique {n} g x hn hxn := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    apply IsAddDivisibleMetricGroup.div_unique _ _ hn
    simpa only [toAdd_pow] using congrArg Multiplicative.toAdd hxn
  tendsto_root_one x :=
    (continuous_ofAdd.tendsto 0).comp
      (IsAddDivisibleMetricGroup.tendsto_div_zero (Multiplicative.toAdd x))

end DivisibleMetricGroup

/-! ### 4. Carathéodory Differentiability on Metric Groups (Section 3, Definition 3.1) -/

section CaratheodoryDeriv

open scoped GroupDerivMetric

/-- Carathéodory derivative at `a : G`: `HasGroupDerivAt f φ' a` holds if there exist a
neighborhood `V ∈ 𝓝 a` and a slope map `φ : G → G →ₜ* H` continuous at `a` (with respect to
`boundedSupDist`) such that `φ a = φ'` and `f x * (f a)⁻¹ = φ x (x * a⁻¹)` for all `x ∈ V`. -/
def HasGroupDerivAt {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (f : G → H) (φ' : G →ₜ* H) (a : G) : Prop :=
  ∃ (V : Set G) (φ : G → G →ₜ* H),
    V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x * (f a)⁻¹ = φ x (x * a⁻¹)

/-- Additive Carathéodory derivative at `a : G`: `HasAddGroupDerivAt f φ' a` holds if there exist
`V ∈ 𝓝 a` and `φ : G → G →ₜ+ H` continuous at `a` (with respect to `boundedSupAddDist`) such
that `φ a = φ'` and `f x - f a = φ x (x - a)` for all `x ∈ V`. -/
def HasAddGroupDerivAt {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H] [MetricSpace H]
    (f : G → H) (φ' : G →ₜ+ H) (a : G) : Prop :=
  ∃ (V : Set G) (φ : G → G →ₜ+ H),
    V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x - f a = φ x (x - a)

/-- Carathéodory differentiability at `a : G`: existence of a Carathéodory derivative `φ'`. -/
def GroupDifferentiableAt {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (f : G → H) (a : G) : Prop :=
  ∃ φ' : G →ₜ* H, HasGroupDerivAt f φ' a

/-- Additive Carathéodory differentiability at `a : G`. -/
def AddGroupDifferentiableAt {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H] [MetricSpace H]
    (f : G → H) (a : G) : Prop :=
  ∃ φ' : G →ₜ+ H, HasAddGroupDerivAt f φ' a

/-- Chosen Carathéodory derivative `groupDeriv f a : G →ₜ* H` (equal to `1` if `f` is not
differentiable at `a`). -/
def groupDeriv {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (f : G → H) (a : G) : G →ₜ* H := by
  classical exact if h : GroupDifferentiableAt f a then h.choose else 1

/-- Chosen additive Carathéodory derivative `addGroupDeriv f a : G →ₜ+ H` (equal to `0` if `f` is
not differentiable at `a`). -/
def addGroupDeriv {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H] [MetricSpace H]
    (f : G → H) (a : G) : G →ₜ+ H := by
  classical exact if h : AddGroupDifferentiableAt f a then h.choose else 0

/-- Definitional unfolding of `HasGroupDerivAt`. -/
lemma hasGroupDerivAt_def {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (f : G → H) (φ' : G →ₜ* H) (a : G) :
    HasGroupDerivAt f φ' a ↔
      ∃ (V : Set G) (φ : G → G →ₜ* H),
        V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x * (f a)⁻¹ = φ x (x * a⁻¹) := Iff.rfl

/-- Definitional unfolding of `HasAddGroupDerivAt`. -/
lemma hasAddGroupDerivAt_def {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H]
    [MetricSpace H] (f : G → H) (φ' : G →ₜ+ H) (a : G) :
    HasAddGroupDerivAt f φ' a ↔
      ∃ (V : Set G) (φ : G → G →ₜ+ H),
        V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x - f a = φ x (x - a) := Iff.rfl

@[simp, grind =]
theorem hasGroupDerivAt_iff {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {f : G → H} {φ' : G →ₜ* H} {a : G} :
    HasGroupDerivAt f φ' a ↔
      ∃ (V : Set G) (φ : G → G →ₜ* H),
        V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x * (f a)⁻¹ = φ x (x * a⁻¹) := Iff.rfl

@[simp, grind =]
theorem hasAddGroupDerivAt_iff {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H]
    [MetricSpace H] {f : G → H} {φ' : G →ₜ+ H} {a : G} :
    HasAddGroupDerivAt f φ' a ↔
      ∃ (V : Set G) (φ : G → G →ₜ+ H),
        V ∈ 𝓝 a ∧ ContinuousAt φ a ∧ φ a = φ' ∧ ∀ x ∈ V, f x - f a = φ x (x - a) := Iff.rfl

theorem HasGroupDerivAt.differentiableAt {G H : Type*} [Group G] [MetricSpace G] [Group H]
    [MetricSpace H] {f : G → H} {φ' : G →ₜ* H} {a : G} (hf : HasGroupDerivAt f φ' a) :
    GroupDifferentiableAt f a := ⟨φ', hf⟩

theorem HasAddGroupDerivAt.differentiableAt {G H : Type*} [AddGroup G] [MetricSpace G] [AddGroup H]
    [MetricSpace H] {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) :
    AddGroupDifferentiableAt f a := ⟨φ', hf⟩

theorem GroupDifferentiableAt.hasGroupDerivAt {G H : Type*} [Group G] [MetricSpace G] [Group H]
    [MetricSpace H] {f : G → H} {a : G} (hf : GroupDifferentiableAt f a) :
    HasGroupDerivAt f (groupDeriv f a) a := by
  classical rw [groupDeriv, dite_eq_left hf]; exact hf.choose_spec

theorem AddGroupDifferentiableAt.hasAddGroupDerivAt {G H : Type*} [AddGroup G] [MetricSpace G]
    [AddGroup H] [MetricSpace H] {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) :
    HasAddGroupDerivAt f (addGroupDeriv f a) a := by
  classical rw [addGroupDeriv, dite_eq_left hf]; exact hf.choose_spec

end CaratheodoryDeriv

end Papers.arxiv_2601_06130
