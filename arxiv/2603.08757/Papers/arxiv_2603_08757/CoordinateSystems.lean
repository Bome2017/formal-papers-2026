module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.Barycentric.Basic
public import PaperLib.Algebra.Universal.Barycentric.Free
public import PaperLib.Algebra.Universal.Barycentric.Models
public import Mathlib.Algebra.Group.Idempotent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel Functions, Function-Space Idempotents, and Polytope Coordinate Systems

Formalization of barycentric kernel functions, partitions of unity, barycentric interpolation,
indicator idempotents in function algebras, the bra-ket evaluation calculus, and the convexity of
the space of polytope coordinate systems from Sections 2.3.3--2.3.5 and Section 3 of Romanowska,
Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`).

## Main declarations

* `Papers.arxiv_2603_08757.KernelFun`, `Papers.arxiv_2603_08757.coordFun`,
  `Papers.arxiv_2603_08757.IsPartitionOfUnity`,
  `Papers.arxiv_2603_08757.IsIntrinsicCoordKernel`,
  `Papers.arxiv_2603_08757.isPartitionOfUnity_of_isIntrinsicCoordKernel`,
  `Papers.arxiv_2603_08757.isPartitionOfUnity_of_hyperplane_linear_precision`,
  `Papers.arxiv_2603_08757.interpolate`,
  `Papers.arxiv_2603_08757.interpolate_freeToSimplex_eq_lift`.
* `Papers.arxiv_2603_08757.charUnit`, `Papers.arxiv_2603_08757.isIdempotentElem_fun_iff`,
  `Papers.arxiv_2603_08757.charUnit_mul`, `Papers.arxiv_2603_08757.charUnit_dualMul`.
* `Papers.arxiv_2603_08757.braket`, `Papers.arxiv_2603_08757.curryCoordEquiv`,
  `Papers.arxiv_2603_08757.IsCoordSystem`, `Papers.arxiv_2603_08757.isCoordSystem_convex_iff`,
  `Papers.arxiv_2603_08757.isCoordSystem_convexHull_iff`.
* `Papers.arxiv_2603_08757.coordSystemSubalgebra`,
  `Papers.arxiv_2603_08757.coordKernelSubalgebra`, `Papers.arxiv_2603_08757.coordKernelSet`,
  `Papers.arxiv_2603_08757.convex_coordKernelSet`,
  `Papers.arxiv_2603_08757.baryComb_mem_coordSystemSubalgebra`,
  `Papers.arxiv_2603_08757.uniformComb_mem_coordSystemSubalgebra`,
  `Papers.arxiv_2603_08757.nonempty_coordSystemSubalgebra`,
  `Papers.arxiv_2603_08757.nonempty_coordKernelSubalgebra`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Sections 2.3.3--2.3.5 & 3):
  - `\label{SSS:KernlFun}`, `\label{E:kernelfn}`: `KernelFun`,
    `IsIntrinsicCoordKernel`.
  - `\label{SSS:P1LinPre}`, `\label{E:PartoOne}`: `coordFun`,
    `IsPartitionOfUnity`.
  - `\label{L:BPimpPO1}`: `isPartitionOfUnity_of_isIntrinsicCoordKernel`,
    `isPartitionOfUnity_of_hyperplane_linear_precision`, plus §2.3.5 interpolation (`interpolate`,
    `interpolate_vertex`, `interpolate_freeToSimplex_eq_lift`).
  - `\label{S:CoSyPoly}`, `\label{T:aXYoneXY}`:
    `charUnit`, `coe_charUnit`, `eq_indicator_support_of_isIdempotentElem`,
    `isIdempotentElem_fun_iff`, `charUnit_mul`, `charUnit_table_notMem_union`,
    `charUnit_table_mem_diff_left`, `charUnit_table_mem_diff_right`, `charUnit_table_mem_inter`,
    `charUnit_dualMul`.
  - `\label{SS:BaCoFuSp}`,
    `\label{E:BraktPid}`: `braket`, `ketReal`, `sum_ketReal_eq_indicator_univ_iff`.
  - `\label{D:PolCoSys}`, `\label{E:CoSyKapa}`: `IsCoordSystem`, `isCoordSystem_convex_iff`,
    `isCoordSystem_convexHull_iff`.
  - `\label{R:PolCoSys}`: `curryCoordEquiv`, `IsCoordSystem.sum_eq_one`,
    `IsCoordSystem.fun_sum_eq_indicator_univ`, `IsCoordSystem.sum_ketReal_eq_charUnit_univ`.
  - `\label{T:PolCoSys}`, `\label{R:2ndaryPT}`: `isCoordSystem_op`, `coordSystemSubalgebra`,
    `coordKernelSubalgebra`, `map_curryCoordEquiv_coordSystemSubalgebra`, `coordSystemEquivKernel`,
    `coordKernelSet`, `coordKernelSet_subset_unitHypercube`, `convex_coordKernelSet`,
    `baryComb_mem_coordSystemSubalgebra`, `uniformComb_mem_coordSystemSubalgebra`,
    `nonempty_coordSystemSubalgebra`, `nonempty_coordKernelSubalgebra`,
    `nonempty_convexHull_and_coordKernelSubalgebra`.

## Formalization Notes

* Statement discrepancy on `\label{L:BPimpPO1}` (and `\label{R:PolCoSys}`(a)) under ambient
  vector-space coordinates: the proof of `\label{L:BPimpPO1}` applies the constant barycentric
  homomorphism $k : A \to \{1\}$, establishing `\label{E:PartoOne}` unconditionally whenever
  `\label{E:brycmbkn}` is an intrinsic barycentric combination in $(A, I^\circ)$
  (`isPartitionOfUnity_of_isIntrinsicCoordKernel`). When $A \subseteq W$ lies in a real vector
  space with origin $0 \in W$ and `\label{E:brycmbkn}` is read as the vector sum
  $\sum_{v \in V} p(a, v) v = a$ with $p(a, v) \in [0, 1]$, the constant map $x \mapsto 1$ is
  affine rather than linear, so `\label{E:PartoOne}` can fail when $0 \in A$; it holds whenever $A$
  lies in an affine hyperplane $\ell^{-1}(\{1\})$
  (`isPartitionOfUnity_of_hyperplane_linear_precision`), e.g. under homogeneous lifting
  $(1, x) \in \mathbb{R} \times W$. Accordingly, `IsCoordSystem` records the intrinsic simplex
  barycentric combination, equivalent on convex subsets of $W$ to partition of unity together with
  vector linear precision (`isCoordSystem_convex_iff`).
-/

public section

namespace Papers.arxiv_2603_08757

open Set

/-! ### Kernel Functions, Partitions of Unity, Linear Precision, and Interpolation -/

/-- A barycentric kernel function $p : A \times V \to I$ assigning weights in `unitInterval`. -/
abbrev KernelFun (A V : Type*) : Type _ := A × V → unitInterval

/-- Coordinate function $a \mapsto p(a, v)$ associated with a kernel `p` and generator `v`. -/
def coordFun {A V : Type*} (p : KernelFun A V) (v : V) : A → unitInterval := fun a ↦ p (a, v)

/-- Definitional unfolding of `coordFun`. -/
theorem coordFun_def {A V : Type*} (p : KernelFun A V) (v : V) :
    coordFun p v = fun a ↦ p (a, v) := by rfl

@[simp, grind =] theorem coordFun_apply {A V : Type*} (p : KernelFun A V) (v : V) (a : A) :
    coordFun p v a = p (a, v) := by rfl

/-- Partition-of-unity predicate $\sum_{v \in V} p(a, v) = 1$ for all $a \in A$. -/
def IsPartitionOfUnity {A V : Type*} [Fintype V] (p : KernelFun A V) : Prop :=
  ∀ a : A, ∑ v : V, (p (a, v) : ℝ) = 1

/-- Definitional unfolding of `IsPartitionOfUnity`. -/
theorem isPartitionOfUnity_def {A V : Type*} [Fintype V] (p : KernelFun A V) :
    IsPartitionOfUnity p = ∀ a : A, ∑ v : V, (p (a, v) : ℝ) = 1 := by rfl

@[simp, grind =] theorem isPartitionOfUnity_iff {A V : Type*} [Fintype V] {p : KernelFun A V} :
    IsPartitionOfUnity p ↔ ∀ a : A, ∑ v : V, (p (a, v) : ℝ) = 1 := Iff.rfl

/-- Intrinsic barycentric property for `p : KernelFun A V` wrt `ι : V → A`: there exists a
standard-simplex family `w : A → Convexity.StdSimplex ℝ V` with weights `p(a, v)` satisfying
`Barycentric.baryComb (w a) ι = a`. -/
def IsIntrinsicCoordKernel {A V : Type*} [Barycentric.Algebra A]
    (ι : V → A) (p : KernelFun A V) : Prop :=
  ∃ w : A → Convexity.StdSimplex ℝ V,
    (∀ a v, (w a).weights v = (p (a, v) : ℝ)) ∧ ∀ a, Barycentric.baryComb (w a) ι = a

/-- Definitional unfolding of `IsIntrinsicCoordKernel`. -/
theorem isIntrinsicCoordKernel_def {A V : Type*} [Barycentric.Algebra A]
    (ι : V → A) (p : KernelFun A V) :
    IsIntrinsicCoordKernel ι p = ∃ w : A → Convexity.StdSimplex ℝ V,
      (∀ a v, (w a).weights v = (p (a, v) : ℝ)) ∧ ∀ a, Barycentric.baryComb (w a) ι = a := by rfl

/-- Every intrinsic coordinate kernel satisfies `IsPartitionOfUnity`, proved by applying
`Barycentric.Hom.const A (1 : ℝ)` to the intrinsic barycentric representation. -/
theorem isPartitionOfUnity_of_isIntrinsicCoordKernel {A V : Type*} [Fintype V]
    [Barycentric.Algebra A] {ι : V → A} {p : KernelFun A V}
    (hp : IsIntrinsicCoordKernel ι p) : IsPartitionOfUnity p := by
  obtain ⟨w, hw, hb⟩ := hp
  intro a
  have hmap := Barycentric.Hom.map_baryComb (Barycentric.Hom.const A (1 : ℝ)) (w a) ι
  rw [hb a, Barycentric.Hom.const_apply, Barycentric.baryComb_real_eq] at hmap
  simpa [hw a] using hmap.symm

/-- In a real module `W`, vector linear precision $\sum_{v \in V} p(a, v) \iota(v) = a$ implies
`IsPartitionOfUnity p` whenever `s` and `ι` lie in an affine hyperplane $\ell^{-1}(\{1\})$. -/
theorem isPartitionOfUnity_of_hyperplane_linear_precision {W V : Type*}
    [AddCommGroup W] [Module ℝ W] [Fintype V] {s : Set W} {ι : V → s} {p : KernelFun s V}
    (hlin : ∀ a : s, ∑ v : V, (p (a, v) : ℝ) • (ι v).1 = a.1)
    (ℓ : W →ₗ[ℝ] ℝ) (hℓ_vert : ∀ v : V, ℓ (ι v).1 = 1) (hℓ_set : ∀ a : s, ℓ a.1 = 1) :
    IsPartitionOfUnity p := fun a ↦ by
  have h := congrArg ℓ (hlin a)
  rw [map_sum, hℓ_set a] at h
  simpa [map_smul, smul_eq_mul, hℓ_vert] using h

/-- Barycentric interpolation $\widehat{f} : A \to C$ of `f : V → C` into a barycentric algebra `C`
along a simplex-valued coordinate assignment `w : A → Convexity.StdSimplex ℝ V`. -/
noncomputable def interpolate {A V C : Type*} [Barycentric.Algebra C]
    (w : A → Convexity.StdSimplex ℝ V) (f : V → C) (a : A) : C := Barycentric.baryComb (w a) f

/-- Definitional unfolding of `interpolate`. -/
theorem interpolate_def {A V C : Type*} [Barycentric.Algebra C]
    (w : A → Convexity.StdSimplex ℝ V) (f : V → C) (a : A) :
    interpolate w f a = Barycentric.baryComb (w a) f := by rfl

/-- At any generator `ι v` assigned `StdSimplex.single v`, `interpolate w f` recovers `f v`. -/
theorem interpolate_vertex {A V C : Type*} [Barycentric.Algebra C]
    (w : A → Convexity.StdSimplex ℝ V) (ι : V → A) (f : V → C) {v : V}
    (hw : w (ι v) = Convexity.StdSimplex.single v) : interpolate w f (ι v) = f v := by
  rw [interpolate_def, hw, Barycentric.baryComb_single]

/-- On `Barycentric.Free V` with `Barycentric.freeToSimplex`, `interpolate` coincides with the
homomorphic extension `Barycentric.Free.lift f`. -/
@[simp] theorem interpolate_freeToSimplex_eq_lift {V C : Type*} [Barycentric.Algebra C]
    (f : V → C) :
    interpolate (Barycentric.freeToSimplex (X := V)) f = ⇑(Barycentric.Free.lift f) := by
  funext u; rw [interpolate_def, Barycentric.baryComb_def, Barycentric.simplexToFree_freeToSimplex]

/-! ### Function Spaces, Indicator Idempotents, and Pointwise Interval Operations -/

section IndicatorFunctions

variable {B : Type*}

/-- Unit-interval indicator function $\mathds{1}_X : B \to I$ equal to `1` on `X` and `0` on
`Xᶜ`. -/
noncomputable def charUnit (X : Set B) : B → unitInterval := Set.indicator X 1

/-- Definitional unfolding of `charUnit`. -/
theorem charUnit_def (X : Set B) : charUnit X = Set.indicator X 1 := by rfl

@[simp] theorem charUnit_of_mem {X : Set B} {a : B} (ha : a ∈ X) : charUnit X a = 1 :=
  Set.indicator_of_mem ha 1

@[simp] theorem charUnit_of_notMem {X : Set B} {a : B} (ha : a ∉ X) : charUnit X a = 0 :=
  Set.indicator_of_notMem ha 1

@[simp] theorem charUnit_univ : charUnit (Set.univ : Set B) = 1 := Set.indicator_univ 1

@[simp, grind =] theorem coe_charUnit_apply (X : Set B) (a : B) :
    (charUnit X a : ℝ) = Set.indicator X 1 a := by by_cases ha : a ∈ X <;> simp [ha]

/-- Coercing `charUnit X` pointwise to `B → ℝ` yields `Set.indicator X 1`. -/
theorem coe_charUnit (X : Set B) : (fun a ↦ (charUnit X a : ℝ)) = Set.indicator X 1 :=
  funext (coe_charUnit_apply X)

private lemma isIdempotentElem_indicator_one (X : Set B) :
    IsIdempotentElem (Set.indicator X (1 : B → ℝ)) := by
  rw [isIdempotentElem_iff]; funext a; by_cases ha : a ∈ X <;> simp [ha]

/-- Every idempotent function `e : B → ℝ` equals the indicator function of its nonzero support
`e ⁻¹' ({0}ᶜ)`. -/
theorem eq_indicator_support_of_isIdempotentElem {e : B → ℝ} (he : IsIdempotentElem e) :
    e = Set.indicator (e ⁻¹' ({0}ᶜ)) 1 := by
  rw [isIdempotentElem_iff] at he
  funext a
  have ha_mul : e a * (e a - 1) = 0 := by have h : e a * e a = e a := congrFun he a; linarith
  rcases mul_eq_zero.mp ha_mul with hz | h1
  · rw [Set.indicator_of_notMem (by simp [hz]), hz]
  · have he1 : e a = 1 := sub_eq_zero.mp h1
    rw [Set.indicator_of_mem (by simp [he1]), Pi.one_apply, he1]

/-- An element `e` of the commutative ring `B → ℝ` is idempotent if and only if it is the indicator
function `Set.indicator X 1` of some subset `X : Set B`. -/
theorem isIdempotentElem_fun_iff (e : B → ℝ) :
    IsIdempotentElem e ↔ ∃ X : Set B, e = Set.indicator X 1 :=
  ⟨fun he ↦ ⟨e ⁻¹' ({0}ᶜ), eq_indicator_support_of_isIdempotentElem he⟩,
    fun ⟨X, hX⟩ ↦ hX ▸ isIdempotentElem_indicator_one X⟩

/-- Pointwise multiplication of indicator functions in `B → unitInterval` represents set
intersection: $\mathds{1}_X \cdot \mathds{1}_Y = \mathds{1}_{X \cap Y}$. -/
theorem charUnit_mul (X Y : Set B) :
    (fun a ↦ charUnit X a * charUnit Y a) = charUnit (X ∩ Y) := by
  funext a; by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;> simp [hx, hy]

/-- Values of `charUnit X`, `charUnit Y`, `charUnit (X ∩ Y)`, and their `unitInterval.dualMul` when
`a ∉ X ∪ Y`. -/
theorem charUnit_table_notMem_union {X Y : Set B} {a : B} (ha : a ∉ X ∪ Y) :
    charUnit X a = 0 ∧ charUnit Y a = 0 ∧ charUnit (X ∩ Y) a = 0 ∧
      unitInterval.dualMul (charUnit X a) (charUnit Y a) = 0 := by
  rw [Set.mem_union, not_or] at ha
  exact ⟨charUnit_of_notMem ha.1, charUnit_of_notMem ha.2,
    charUnit_of_notMem (fun h ↦ ha.1 h.1), Subtype.ext (by simp [ha.1, ha.2])⟩

/-- Values of `charUnit X`, `charUnit Y`, `charUnit (X ∩ Y)`, and their `unitInterval.dualMul` when
`a ∈ X \ Y`. -/
theorem charUnit_table_mem_diff_left {X Y : Set B} {a : B} (ha : a ∈ X \ Y) :
    charUnit X a = 1 ∧ charUnit Y a = 0 ∧ charUnit (X ∩ Y) a = 0 ∧
      unitInterval.dualMul (charUnit X a) (charUnit Y a) = 1 :=
  ⟨charUnit_of_mem ha.1, charUnit_of_notMem ha.2,
    charUnit_of_notMem (fun h ↦ ha.2 h.2), Subtype.ext (by simp [ha.1, ha.2])⟩

/-- Values of `charUnit X`, `charUnit Y`, `charUnit (X ∩ Y)`, and their `unitInterval.dualMul` when
`a ∈ Y \ X`. -/
theorem charUnit_table_mem_diff_right {X Y : Set B} {a : B} (ha : a ∈ Y \ X) :
    charUnit X a = 0 ∧ charUnit Y a = 1 ∧ charUnit (X ∩ Y) a = 0 ∧
      unitInterval.dualMul (charUnit X a) (charUnit Y a) = 1 :=
  ⟨charUnit_of_notMem ha.2, charUnit_of_mem ha.1,
    charUnit_of_notMem (fun h ↦ ha.2 h.1), Subtype.ext (by simp [ha.1, ha.2])⟩

/-- Values of `charUnit X`, `charUnit Y`, `charUnit (X ∩ Y)`, and their `unitInterval.dualMul` when
`a ∈ X ∩ Y`. -/
theorem charUnit_table_mem_inter {X Y : Set B} {a : B} (ha : a ∈ X ∩ Y) :
    charUnit X a = 1 ∧ charUnit Y a = 1 ∧ charUnit (X ∩ Y) a = 1 ∧
      unitInterval.dualMul (charUnit X a) (charUnit Y a) = 1 :=
  ⟨charUnit_of_mem ha.1, charUnit_of_mem ha.2, charUnit_of_mem ha,
    Subtype.ext (by simp [ha.1, ha.2])⟩

/-- Pointwise `unitInterval.dualMul` of indicator functions in `B → unitInterval` represents set
union: $\mathds{1}_X \circ \mathds{1}_Y = \mathds{1}_{X \cup Y}$. -/
theorem charUnit_dualMul (X Y : Set B) :
    (fun a ↦ unitInterval.dualMul (charUnit X a) (charUnit Y a)) = charUnit (X ∪ Y) := by
  funext a
  by_cases hu : a ∈ X ∪ Y
  · rw [charUnit_of_mem hu]
    by_cases hx : a ∈ X
    · by_cases hy : a ∈ Y
      · exact (charUnit_table_mem_inter ⟨hx, hy⟩).2.2.2
      · exact (charUnit_table_mem_diff_left ⟨hx, hy⟩).2.2.2
    · have hy : a ∈ Y := (Set.mem_union _ _ _).mp hu |>.resolve_left hx
      exact (charUnit_table_mem_diff_right ⟨hy, hx⟩).2.2.2
  · rw [charUnit_of_notMem hu]; exact (charUnit_table_notMem_union hu).2.2.2

end IndicatorFunctions

/-! ### Bra-Ket Evaluation Calculus, Currying, and Polytope Coordinate Systems -/

/-- Dirac bra-ket pairing $\langle a | f \rangle = f(a)$ evaluating `f : P → ℝ` at `a : P`. -/
def braket {P : Type*} (a : P) (f : P → ℝ) : ℝ := f a

/-- Definitional unfolding of `braket`. -/
theorem braket_def {P : Type*} (a : P) (f : P → ℝ) : braket a f = f a := by rfl

@[simp, grind =] theorem braket_apply {P : Type*} (a : P) (f : P → ℝ) : braket a f = f a := by rfl

/-- Real-valued ket coordinate function $|v\rangle_\mu : P \to \mathbb{R}$ associated with
`μ : V → P → unitInterval` and generator `v : V`. -/
def ketReal {P V : Type*} (μ : V → P → unitInterval) (v : V) : P → ℝ := fun a ↦ (μ v a : ℝ)

@[simp, grind =] theorem ketReal_apply {P V : Type*} (μ : V → P → unitInterval) (v : V) (a : P) :
    ketReal μ v a = (μ v a : ℝ) := by rfl

/-- Functional partition-of-unity identity $\sum_{v \in V} |v\rangle_\mu = \mathds{1}_P$ in
`P → ℝ` is equivalent to $\sum_{v \in V} \langle a | v \rangle_\mu = 1$ for every `a : P`. -/
theorem sum_ketReal_eq_indicator_univ_iff {P V : Type*} [Fintype V] (μ : V → P → unitInterval) :
    (∑ v : V, ketReal μ v) = Set.indicator Set.univ 1 ↔
      ∀ a : P, ∑ v : V, braket a (ketReal μ v) = 1 :=
  ⟨fun h a ↦ by simpa [Finset.sum_apply] using congrFun h a,
    fun h ↦ funext fun a ↦ by simpa [Finset.sum_apply] using h a⟩

/-- Currying isomorphism `(V → P → unitInterval) ≃ (P × V → unitInterval)` of pointwise barycentric
algebras sending `μ` to `(a, v) ↦ μ v a` with inverse `coordFun`. -/
def curryCoordEquiv (P V : Type*) :
    Barycentric.Equiv (V → P → unitInterval) (P × V → unitInterval) where
  toEquiv := ⟨fun μ x ↦ μ x.2 x.1, coordFun, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_op' _ _ _ := rfl

@[simp, grind =] theorem curryCoordEquiv_apply (P V : Type*)
    (μ : V → P → unitInterval) (x : P × V) : curryCoordEquiv P V μ x = μ x.2 x.1 := by rfl

@[simp, grind =] theorem curryCoordEquiv_symm_apply (P V : Type*) (p : P × V → unitInterval) :
    (curryCoordEquiv P V).symm p = coordFun p := by
  funext v a
  exact congrFun ((curryCoordEquiv P V).apply_symm_apply p) (a, v)

section CoordSystems

variable {P V : Type*} [Fintype V] [Barycentric.Algebra P]

/-- A **coordinate system** on a barycentric algebra `P` with finite generator family `ι : V → P`
is a map `μ : V → P → unitInterval` whose weights at each `a : P` sum to `1` and reproduce `a` via
the intrinsic barycentric combination `Barycentric.baryComb`. -/
def IsCoordSystem (ι : V → P) (μ : V → P → unitInterval) : Prop :=
  ∀ a : P, ∃ hsum : ∑ v : V, (μ v a : ℝ) = 1,
    Barycentric.baryComb
      (Barycentric.finSimplex (fun v ↦ (μ v a : ℝ)) (fun v ↦ (μ v a).2.1) hsum) ι = a

/-- Definitional unfolding of `IsCoordSystem`. -/
theorem isCoordSystem_def (ι : V → P) (μ : V → P → unitInterval) :
    IsCoordSystem ι μ = ∀ a : P, ∃ hsum : ∑ v : V, (μ v a : ℝ) = 1,
      Barycentric.baryComb
        (Barycentric.finSimplex (fun v ↦ (μ v a : ℝ)) (fun v ↦ (μ v a).2.1) hsum) ι = a := by rfl

/-- Equivalence between `IsCoordSystem ι μ` and `IsIntrinsicCoordKernel ι` on the curried kernel
`curryCoordEquiv P V μ`. -/
theorem isCoordSystem_iff_isIntrinsicCoordKernel (ι : V → P) (μ : V → P → unitInterval) :
    IsCoordSystem ι μ ↔ IsIntrinsicCoordKernel ι (curryCoordEquiv P V μ) := by
  refine ⟨fun h ↦ ⟨fun a ↦ Barycentric.finSimplex (fun v ↦ (μ v a : ℝ))
    (fun v ↦ (μ v a).2.1) (h a).choose, fun a v ↦ by simp, fun a ↦ (h a).choose_spec⟩, ?_⟩
  rintro ⟨w, hw, hb⟩ a
  have hsum : ∑ v : V, (μ v a : ℝ) = 1 := by
    have htot : (w a).weights.sum (fun _ r ↦ r) = 1 := (w a).total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot; simpa [hw a] using htot
  refine ⟨hsum, ?_⟩
  have hweq : Barycentric.finSimplex (fun v ↦ (μ v a : ℝ)) (fun v ↦ (μ v a).2.1) hsum = w a := by
    ext v; simp [hw a]
  rw [hweq]; exact hb a

/-- Equivalence between `IsCoordSystem ι (coordFun p)` and `IsIntrinsicCoordKernel ι p`. -/
theorem isCoordSystem_coordFun_iff (ι : V → P) (p : KernelFun P V) :
    IsCoordSystem ι (coordFun p) ↔ IsIntrinsicCoordKernel ι p :=
  isCoordSystem_iff_isIntrinsicCoordKernel ι (coordFun p)

/-- Every coordinate system satisfies the pointwise partition-of-unity identity
$\sum_{v \in V} \mu_v(a) = 1$, deduced from `isPartitionOfUnity_of_isIntrinsicCoordKernel`. -/
theorem IsCoordSystem.sum_eq_one {ι : V → P} {μ : V → P → unitInterval}
    (hμ : IsCoordSystem ι μ) (a : P) : ∑ v : V, (μ v a : ℝ) = 1 :=
  isPartitionOfUnity_of_isIntrinsicCoordKernel
    ((isCoordSystem_iff_isIntrinsicCoordKernel ι μ).mp hμ) a

/-- Functional partition-of-unity identity `(fun a ↦ ∑ v, (μ v a : ℝ)) = Set.indicator Set.univ 1`
for any coordinate system `μ`. -/
theorem IsCoordSystem.fun_sum_eq_indicator_univ {ι : V → P} {μ : V → P → unitInterval}
    (hμ : IsCoordSystem ι μ) :
    (fun a : P ↦ ∑ v : V, (μ v a : ℝ)) = Set.indicator Set.univ 1 := by
  funext a; simp [hμ.sum_eq_one a]

/-- Bra-ket partition-of-unity identity $\sum_{v \in V} |v\rangle_\mu = \mathds{1}_P$ for any
coordinate system `μ`. -/
theorem IsCoordSystem.sum_ketReal_eq_charUnit_univ {ι : V → P} {μ : V → P → unitInterval}
    (hμ : IsCoordSystem ι μ) :
    (∑ v : V, ketReal μ v) = fun a ↦ (charUnit (Set.univ : Set P) a : ℝ) := by
  rw [coe_charUnit, sum_ketReal_eq_indicator_univ_iff]; exact fun a ↦ hμ.sum_eq_one a

/-- Closure of `IsCoordSystem ι` under every binary barycentric operation `p ∈ (0, 1)`, proved via
distributivity `Barycentric.op_baryComb` and idempotence `Barycentric.Algebra.idem`. -/
theorem isCoordSystem_op {ι : V → P} (p : Set.Ioo (0 : ℝ) 1) {μ μ' : V → P → unitInterval}
    (hμ : IsCoordSystem ι μ) (hμ' : IsCoordSystem ι μ') :
    IsCoordSystem ι (Barycentric.Algebra.op p μ μ') := fun a ↦ by
  obtain ⟨hsum, hb⟩ := hμ a
  obtain ⟨hsum', hb'⟩ := hμ' a
  let s := Barycentric.finSimplex (fun v ↦ (μ v a : ℝ)) (fun v ↦ (μ v a).2.1) hsum
  let s' := Barycentric.finSimplex (fun v ↦ (μ' v a : ℝ)) (fun v ↦ (μ' v a).2.1) hsum'
  let μp := Barycentric.Algebra.op p μ μ'
  have hsum_p : ∑ v : V, (μp v a : ℝ) = 1 := by
    simp only [μp, Pi.barycentricAlgebra_op_apply, unitInterval.barycentricAlgebra_op_coe,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum']; ring
  have hsimplex : Barycentric.finSimplex (fun v ↦ (μp v a : ℝ)) (fun v ↦ (μp v a).2.1) hsum_p =
      Barycentric.simplexOp p s s' := by ext v; simp [μp, s, s']
  refine ⟨hsum_p, ?_⟩
  calc Barycentric.baryComb
        (Barycentric.finSimplex (fun v ↦ (μp v a : ℝ)) (fun v ↦ (μp v a).2.1) hsum_p) ι
      = Barycentric.baryComb (Barycentric.simplexOp p s s') ι := by rw [hsimplex]
    _ = Barycentric.Algebra.op p (Barycentric.baryComb s ι) (Barycentric.baryComb s' ι) :=
        (Barycentric.op_baryComb p s s' ι).symm
    _ = Barycentric.Algebra.op p a a := by rw [hb, hb']
    _ = a := Barycentric.Algebra.idem p a

/-- Barycentric subalgebra of `(V → P → unitInterval)` consisting of all coordinate systems on
`(P, ι)`. -/
def coordSystemSubalgebra (ι : V → P) : Barycentric.Subalgebra (V → P → unitInterval) :=
  ⟨{ μ | IsCoordSystem ι μ }, fun p {_ _} h₁ h₂ ↦ isCoordSystem_op p h₁ h₂⟩

@[simp, grind =] theorem mem_coordSystemSubalgebra_iff {ι : V → P} {μ : V → P → unitInterval} :
    μ ∈ coordSystemSubalgebra ι ↔ IsCoordSystem ι μ := by rfl

/-- Curried barycentric subalgebra $K_P \subseteq I^{P \times V}$ of coordinate kernels on
`(P, ι)` under pointwise barycentric operations. -/
def coordKernelSubalgebra (ι : V → P) : Barycentric.Subalgebra (P × V → unitInterval) :=
  ⟨{ k | IsCoordSystem ι (coordFun k) }, fun p {_ _} h₁ h₂ ↦ isCoordSystem_op p h₁ h₂⟩

@[simp, grind =] theorem mem_coordKernelSubalgebra_iff {ι : V → P} {k : P × V → unitInterval} :
    k ∈ coordKernelSubalgebra ι ↔ IsCoordSystem ι (coordFun k) := by rfl

/-- Membership in `coordKernelSubalgebra ι` is equivalent to `IsIntrinsicCoordKernel ι`. -/
theorem mem_coordKernelSubalgebra_iff_isIntrinsicCoordKernel {ι : V → P}
    {k : P × V → unitInterval} : k ∈ coordKernelSubalgebra ι ↔ IsIntrinsicCoordKernel ι k :=
  isCoordSystem_coordFun_iff ι k

/-- `curryCoordEquiv P V` maps `coordSystemSubalgebra ι` onto `coordKernelSubalgebra ι`. -/
theorem map_curryCoordEquiv_coordSystemSubalgebra (ι : V → P) :
    (coordSystemSubalgebra ι).map (curryCoordEquiv P V).toHom = coordKernelSubalgebra ι := by
  ext k
  rw [Barycentric.Subalgebra.mem_map, mem_coordKernelSubalgebra_iff]
  refine ⟨fun ⟨μ, hμ, hk⟩ ↦ ?_, fun hk ↦ ⟨coordFun k, hk, ?_⟩⟩
  · rw [Barycentric.Equiv.coe_toHom] at hk
    exact hk ▸ hμ
  · rw [Barycentric.Equiv.coe_toHom]; rfl

/-- Barycentric algebra isomorphism between `coordSystemSubalgebra ι` and
`coordKernelSubalgebra ι`. -/
def coordSystemEquivKernel (ι : V → P) :
    Barycentric.Equiv (coordSystemSubalgebra ι) (coordKernelSubalgebra ι) where
  toEquiv := ⟨fun μ ↦ ⟨curryCoordEquiv P V μ.1, μ.2⟩, fun k ↦ ⟨coordFun k.1, k.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  map_op' _ _ _ := Subtype.ext rfl

/-- Real-valued coordinate-kernel subset of `P × V → ℝ` obtained by coercing elements of
`coordKernelSubalgebra ι` into `ℝ`. -/
def coordKernelSet (ι : V → P) : Set (P × V → ℝ) :=
  { k : P × V → ℝ | ∃ u : P × V → unitInterval,
    u ∈ coordKernelSubalgebra ι ∧ ∀ x, k x = (u x : ℝ) }

/-- Every element of `coordKernelSet ι` lies in the unit hypercube `[0, 1]^{P \times V}`. -/
theorem coordKernelSet_subset_unitHypercube (ι : V → P) :
    coordKernelSet ι ⊆ { k : P × V → ℝ | ∀ x, k x ∈ unitInterval } := by
  rintro k ⟨u, -, hku⟩ x; rw [hku x]; exact (u x).2

/-- The set `coordKernelSet ι` of real-valued coordinate kernels is `Convex ℝ` in `P × V → ℝ`. -/
theorem convex_coordKernelSet (ι : V → P) : Convex ℝ (coordKernelSet ι) := by
  rintro k₁ ⟨u₁, hu₁, hk₁⟩ k₂ ⟨u₂, hu₂, hk₂⟩ a b ha hb hab
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; exact ⟨u₁, hu₁, fun x ↦ by simp [hk₁ x]⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; exact ⟨u₂, hu₂, fun x ↦ by simp [hk₂ x]⟩
    · let p : Set.Ioo (0 : ℝ) 1 := ⟨b, hb_pos, by linarith⟩
      refine ⟨Barycentric.Algebra.op p u₁ u₂, (coordKernelSubalgebra ι).op_mem p hu₁ hu₂,
        fun x ↦ ?_⟩
      have h1b : 1 - b = a := by linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk₁ x, hk₂ x,
        Pi.barycentricAlgebra_op_apply, unitInterval.barycentricAlgebra_op_coe]
      change a * (u₁ x : ℝ) + b * (u₂ x : ℝ) = (1 - b) * (u₁ x : ℝ) + b * (u₂ x : ℝ); rw [h1b]

/-- Any intrinsic barycentric combination `Barycentric.baryComb` of coordinate systems in
`coordSystemSubalgebra ι` belongs to `coordSystemSubalgebra ι`. -/
theorem baryComb_mem_coordSystemSubalgebra {X : Type*} {ι : V → P}
    (p : Convexity.StdSimplex ℝ X) {f : X → V → P → unitInterval}
    (hf : ∀ x, f x ∈ coordSystemSubalgebra ι) :
    Barycentric.baryComb p f ∈ coordSystemSubalgebra ι :=
  (coordSystemSubalgebra ι).baryComb_mem p hf

/-- Any finite uniform average `Barycentric.uniformComb` of coordinate systems in
`coordSystemSubalgebra ι` belongs to `coordSystemSubalgebra ι`. -/
theorem uniformComb_mem_coordSystemSubalgebra {J : Type*} [Fintype J] [Nonempty J] {ι : V → P}
    {f : J → V → P → unitInterval} (hf : ∀ j, f j ∈ coordSystemSubalgebra ι) :
    Barycentric.uniformComb J f ∈ coordSystemSubalgebra ι :=
  (coordSystemSubalgebra ι).uniformComb_mem hf

end CoordSystems

/-- On any convex subset `s : Set W` of a real vector space `W` equipped with
`Convex.toBarycentricAlgebra hs`, `IsCoordSystem ι μ` holds if and only if `μ` satisfies both
partition of unity and vector linear precision $\sum_{i \in V} \mu_i(a) \iota(i) = a$. -/
theorem isCoordSystem_convex_iff {W V : Type*} [AddCommGroup W] [Module ℝ W] [Fintype V]
    {s : Set W} (hs : Convex ℝ s) (ι : V → s) (μ : V → s → unitInterval) :
    @IsCoordSystem s V _ (Convex.toBarycentricAlgebra hs) ι μ ↔
      ∀ a : s, (∑ i : V, (μ i a : ℝ) = 1) ∧ (∑ i : V, (μ i a : ℝ) • (ι i).1 = a.1) := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨hsum, hb⟩ := h a
    have hcoe := Barycentric.baryComb_convex_coe hs
      (Barycentric.finSimplex (fun i ↦ (μ i a : ℝ)) (fun i ↦ (μ i a).2.1) hsum) ι
    rw [hb] at hcoe; exact ⟨hsum, by simpa using hcoe.symm⟩
  · obtain ⟨hsum, hlin⟩ := h a
    refine ⟨hsum, Subtype.ext ?_⟩
    rw [Barycentric.baryComb_convex_coe hs]; simpa using hlin

/-- Bridge characterization of `IsCoordSystem` on a convex polytope
`P = convexHull ℝ (Set.range v)` in a real vector space `W`: `μ` is a coordinate system if and only
if $\sum_{i \in V} \mu_i(a) = 1$ and $\sum_{i \in V} \mu_i(a) v_i = a$ for all `a : P`. -/
theorem isCoordSystem_convexHull_iff {W V : Type*} [AddCommGroup W] [Module ℝ W] [Fintype V]
    (v : V → W) (μ : V → convexHull ℝ (Set.range v) → unitInterval) :
    @IsCoordSystem (convexHull ℝ (Set.range v)) V _
      (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v)))
      (fun i ↦ ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩) μ ↔
      ∀ a : convexHull ℝ (Set.range v),
        (∑ i : V, (μ i a : ℝ) = 1) ∧ (∑ i : V, (μ i a : ℝ) • v i = a.1) :=
  isCoordSystem_convex_iff (convex_convexHull ℝ (Set.range v))
    (fun i ↦ ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩) μ

/-- The homomorphic image of `Barycentric.Free X` under `Barycentric.Free.lift ι` equals the
barycentric subalgebra generated by `Set.range ι`. -/
theorem range_freeLift_eq_span_range {X P : Type*} [Barycentric.Algebra P] (ι : X → P) :
    Barycentric.Hom.range (Barycentric.Free.lift ι) =
      Barycentric.Subalgebra.span (Set.range ι) := by
  refine le_antisymm (fun _ hy ↦ ?_) (Barycentric.Subalgebra.span_le.mpr ?_)
  · obtain ⟨u, rfl⟩ := Barycentric.Hom.mem_range.mp hy
    rw [← Barycentric.simplexToFree_freeToSimplex u, ← Barycentric.baryComb_def]
    exact (Barycentric.Subalgebra.span (Set.range ι)).baryComb_mem (Barycentric.freeToSimplex u)
      fun x ↦ Barycentric.Subalgebra.mem_span_of_mem ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact Barycentric.Hom.mem_range.mpr ⟨Barycentric.Free.of x, Barycentric.Free.lift_of ι x⟩

/-- Whenever `ι : V → P` generates `P` as a barycentric algebra, `coordSystemSubalgebra ι` is
nonempty. -/
theorem nonempty_coordSystemSubalgebra {P V : Type*} [Fintype V] [Barycentric.Algebra P]
    {ι : V → P} (hspan : Barycentric.Subalgebra.span (Set.range ι) = ⊤) :
    (coordSystemSubalgebra ι : Set (V → P → unitInterval)).Nonempty := by
  have hsurj : ∀ a : P, ∃ u : Barycentric.Free V, Barycentric.Free.lift ι u = a := fun a ↦ by
    have ha : a ∈ Barycentric.Hom.range (Barycentric.Free.lift ι) := by
      rw [range_freeLift_eq_span_range, hspan]; trivial
    exact Barycentric.Hom.mem_range.mp ha
  let w : P → Convexity.StdSimplex ℝ V := fun a ↦ Barycentric.freeToSimplex (hsurj a).choose
  have hw_le : ∀ (a : P) (v : V), (w a).weights v ≤ 1 := fun a v ↦ by
    have ht := (w a).total; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
    exact ht ▸ Finset.single_le_sum (fun x _ ↦ (w a).weights_nonneg x) (Finset.mem_univ v)
  let μ : V → P → unitInterval := fun v a ↦ ⟨(w a).weights v, (w a).weights_nonneg v, hw_le a v⟩
  refine ⟨μ, (isCoordSystem_iff_isIntrinsicCoordKernel ι μ).mpr ⟨w, fun _ _ ↦ rfl, fun a ↦ ?_⟩⟩
  rw [Barycentric.baryComb_def]
  change Barycentric.Free.lift ι
    (Barycentric.simplexToFree (Barycentric.freeToSimplex (hsurj a).choose)) = a
  rw [Barycentric.simplexToFree_freeToSimplex]; exact (hsurj a).choose_spec

/-- Whenever `ι : V → P` generates `P` as a barycentric algebra, `coordKernelSubalgebra ι` ($K_P$)
is nonempty. -/
theorem nonempty_coordKernelSubalgebra {P V : Type*} [Fintype V] [Barycentric.Algebra P]
    {ι : V → P} (hspan : Barycentric.Subalgebra.span (Set.range ι) = ⊤) :
    (coordKernelSubalgebra ι : Set (P × V → unitInterval)).Nonempty := by
  obtain ⟨μ, hμ⟩ := nonempty_coordSystemSubalgebra hspan; exact ⟨curryCoordEquiv P V μ, hμ⟩

private theorem span_vertex_convexHull_eq_top {W V : Type*} [AddCommGroup W] [Module ℝ W]
    (v : V → W) :
    @Barycentric.Subalgebra.span (convexHull ℝ (Set.range v))
      (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v)))
      (Set.range fun i : V ↦ (⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩ :
        convexHull ℝ (Set.range v))) = ⊤ := by
  let s : Set W := convexHull ℝ (Set.range v)
  let instS : Barycentric.Algebra s :=
    Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v))
  let instW : Barycentric.Algebra W := Module.toBarycentricAlgebra W
  let subHom : @Barycentric.Hom s W instS instW :=
    @Barycentric.Hom.mk s W instS instW Subtype.val fun p x y ↦ by
      rw [Convex.toBarycentricAlgebra_op_coe, Module.toBarycentricAlgebra_op]
  let ι : V → s := fun i ↦ ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩
  have himg : Subtype.val '' Set.range ι = Set.range v := by ext x; simp [ι]
  have hmap := @Barycentric.Subalgebra.map_span s W instS instW subHom (Set.range ι)
  refine @Barycentric.Subalgebra.ext s instS _ ⊤ fun a ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have haW : a.1 ∈ (@Barycentric.Subalgebra.span W instW (Set.range v) : Set W) := by
    rw [Barycentric.Subalgebra.coe_span_eq_convexHull]; exact a.2
  have ha_map : a.1 ∈ (@Barycentric.Subalgebra.map s W instS instW subHom
      (@Barycentric.Subalgebra.span s instS (Set.range ι)) : Set W) := by
    rw [hmap]; simpa [subHom, himg] using haW
  obtain ⟨b, hb, hba⟩ := (@Barycentric.Subalgebra.mem_map s W instS instW subHom
    (@Barycentric.Subalgebra.span s instS (Set.range ι)) a.1).mp ha_map
  exact Subtype.ext hba ▸ hb

/-- Intended-domain non-vacuity for nonempty convex polytopes in a real vector space: when
`[Fintype V]` and `[Nonempty V]`, `P = convexHull ℝ (Set.range v)` and both `coordSystemSubalgebra`
and `coordKernelSubalgebra` ($K_P$) are nonempty. -/
theorem nonempty_convexHull_and_coordKernelSubalgebra {W V : Type*}
    [AddCommGroup W] [Module ℝ W] [Fintype V] [Nonempty V] (v : V → W) :
    Nonempty (convexHull ℝ (Set.range v)) ∧
      ((@coordSystemSubalgebra (convexHull ℝ (Set.range v)) V _
        (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v)))
        (fun i ↦ ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩) :
          Set (V → convexHull ℝ (Set.range v) → unitInterval)).Nonempty) ∧
      ((@coordKernelSubalgebra (convexHull ℝ (Set.range v)) V _
        (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v)))
        (fun i ↦ ⟨v i, subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩⟩) :
          Set (convexHull ℝ (Set.range v) × V → unitInterval)).Nonempty) := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hspan := span_vertex_convexHull_eq_top v
  exact ⟨⟨⟨v i₀, subset_convexHull ℝ (Set.range v) ⟨i₀, rfl⟩⟩⟩,
    @nonempty_coordSystemSubalgebra _ V _
      (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v))) _ hspan,
    @nonempty_coordKernelSubalgebra _ V _
      (Convex.toBarycentricAlgebra (convex_convexHull ℝ (Set.range v))) _ hspan⟩

end Papers.arxiv_2603_08757

end
