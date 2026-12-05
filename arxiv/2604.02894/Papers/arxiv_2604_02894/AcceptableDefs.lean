module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.PlanarSumFree
public import Papers.arxiv_2604_02894.FishySetup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Acceptable Functions on $\mathbb{F}_5^3$, Standard Projections, and Vertical Lines

This module formalizes vertical lines $L_P \subseteq \mathbb{F}_5^3$, the standard projection
$g(P) = f(L_P)$ of a function $f \colon \mathbb{F}_5^3 \to \mathbb{R}$, acceptable functions on
$\mathbb{F}_5^3$, their invariance under fiber-preserving linear automorphisms, and a genuine
counterexample showing that the literal line-sum conclusion of `prop:klein` requires the hypothesis
that the support of the standard projection is not covered by three parallel lines, under standard
Lean axioms, following Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector
spaces II"* (`arXiv:2604.02894`).

## Main declarations

- `projXY`: The coordinate projection $\mathbb{F}_5^3 \to \mathbb{F}_5^2$ onto the first two
  coordinates.
- `verticalLine`, `verticalAffineLine`: The vertical fiber $L_P = \{(P_0, P_1, z) : z \in
  \mathbb{F}_5\}$ as a subset and as a $1$-dimensional affine subspace of $\mathbb{F}_5^3$.
- `stdProj`: The standard projection $g(P) = \sum_{z \in \mathbb{F}_5} f(P_0, P_1, z)$ of
  $f \colon \mathbb{F}_5^3 \to \mathbb{R}$.
- `IsAcceptableWith`, `IsAcceptable`: Acceptable functions $f \colon \mathbb{F}_5^3 \to
  \mathbb{R}_{\ge 0}$ with special point $P_\star \in \mathbb{F}_5^2$ satisfying `(A1)`–`(A6)`.
- `acceptableCounterexample`, `acceptableCounterexample_isAcceptable`,
  `acceptableCounterexample_covered`, `acceptableCounterexample_line_sum_le_three`,
  `exists_acceptable_forall_line_sum_le_three`: Explicit counterexample to the literal statement
  of `prop:klein` when $\mathrm{supp}(g)$ is covered by parallel lines.
- `tiltEquiv3`, `tiltLambdaFinset`, `tiltLambdaSet`, `tiltIndicator`,
  `tiltIndicator_isAcceptable`, `not_coveredByThreeParallelLines_stdProj_tiltIndicator`,
  `exists_isAcceptable_not_covered`: Tilted Lev–Versteegen indicator witness satisfying
  `IsAcceptable` whose standard projection support is not covered by three parallel lines.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:overview}`):
  - Lines 701–729 (`\label{it:owl1}`–`\label{it:owl6}`): `projXY`, `verticalLine`,
    `verticalAffineLine`, `stdProj`, `IsAcceptableWith`, `IsAcceptable`.
  - Proposition 2.9: `exists_acceptable_forall_line_sum_le_three`
    (counterexample motivating the sharp non-covering hypothesis; see `README.md`
    `## Formalization Notes`) and `exists_isAcceptable_not_covered` (non-degenerate
    joint-hypothesis witness).

## Formalization notes

In `arXiv:2604.02894v1` (`VL-configurations.tex`, lines 733–736),
Proposition 2.9 omits the hypothesis that the support $J$ of the standard projection $g$ of $f$
cannot be covered by three parallel lines in $\mathbb{F}_5^2$ (used in Section 4 at lines 1886,
2044, and 2384 when invoking `\label{lem:314}` and `\label{lem:P4P5}`). The function
`acceptableCounterexample` satisfies `IsAcceptable` (with $\mathrm{supp}(g) = \{-1, 1\} \times
\mathbb{F}_5$ covered by two parallel lines) while every affine line $L \subseteq \mathbb{F}_5^3$
has $\sum_{P \in L} f(P) \le 3$.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

/-! ### 1. Projection, Vertical Lines, and Standard Projection -/

section VerticalAndProjection

private lemma vec3_001_ne_zero : vec3 (0 : ZMod 5) 0 1 ≠ 0 := by decide

/-- Linear projection $\pi \colon \mathbb{F}_5^3 \to \mathbb{F}_5^2$ onto the first two
coordinates $(x, y, z) \mapsto (x, y)$. -/
def projXY : (Fin 3 → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun v := vec2 (v 0) (v 1)
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp

/-- Coordinate formula for `projXY`. -/
@[simp]
theorem projXY_apply (v : Fin 3 → ZMod 5) : projXY v = vec2 (v 0) (v 1) := by rfl

/-- Action of `projXY` on `vec3 x y z`. -/
theorem projXY_vec3 (x y z : ZMod 5) : projXY (vec3 x y z) = vec2 x y := by
  ext i; fin_cases i <;> simp

/-- Surjectivity of `projXY`. -/
theorem projXY_surjective : Function.Surjective projXY :=
  fun P ↦ ⟨vec3 (P 0) (P 1) 0, by ext i; fin_cases i <;> simp⟩

/-- The vertical line $L_P = \{(P_0, P_1, z) : z \in \mathbb{F}_5\} = \pi^{-1}(\{P\})$ in
$\mathbb{F}_5^3$ over $P \in \mathbb{F}_5^2$. -/
def verticalLine (P : Fin 2 → ZMod 5) : Set (Fin 3 → ZMod 5) :=
  projXY ⁻¹' {P}

/-- Definitional unfolding of `verticalLine`. -/
theorem verticalLine_def (P : Fin 2 → ZMod 5) :
    verticalLine P = projXY ⁻¹' {P} := by rfl

/-- Membership in `verticalLine P` in terms of the first two coordinates. -/
@[simp]
theorem mem_verticalLine_iff {P : Fin 2 → ZMod 5} {v : Fin 3 → ZMod 5} :
    v ∈ verticalLine P ↔ v 0 = P 0 ∧ v 1 = P 1 := by
  rw [verticalLine, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
    fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i <;> simp [h0, h1]

/-- Membership of `vec3 x y z` in `verticalLine P`. -/
theorem vec3_mem_verticalLine_iff {P : Fin 2 → ZMod 5} {x y z : ZMod 5} :
    vec3 x y z ∈ verticalLine P ↔ x = P 0 ∧ y = P 1 := by
  simp

/-- The vertical line $L_P$ as an affine subspace of $\mathbb{F}_5^3$. -/
def verticalAffineLine (P : Fin 2 → ZMod 5) : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5) :=
  AffineSubspace.mk' (vec3 (P 0) (P 1) 0) (Submodule.span (ZMod 5) {vec3 0 0 1})

/-- Point membership in `verticalAffineLine P`. -/
@[simp]
theorem mem_verticalAffineLine_iff {P : Fin 2 → ZMod 5} {v : Fin 3 → ZMod 5} :
    v ∈ verticalAffineLine P ↔ v 0 = P 0 ∧ v 1 = P 1 := by
  rw [verticalAffineLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, vec3_zero, vec3_one,
      smul_eq_mul, mul_zero] at h0 h1
    exact ⟨sub_eq_zero.mp h0.symm, sub_eq_zero.mp h1.symm⟩
  · rintro ⟨h0, h1⟩
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i <;> simp [vsub_eq_sub, h0, h1]

/-- Underlying set of `verticalAffineLine P` equals `verticalLine P`. -/
@[simp]
theorem coe_verticalAffineLine (P : Fin 2 → ZMod 5) :
    (verticalAffineLine P : Set (Fin 3 → ZMod 5)) = verticalLine P := by
  ext v; simp

/-- Every `verticalAffineLine P` is an affine line in $\mathbb{F}_5^3$. -/
theorem isAffineLine_verticalAffineLine (P : Fin 2 → ZMod 5) :
    IsAffineLine (verticalAffineLine P) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨⟨vec3 (P 0) (P 1) 0, by simp⟩, ?_⟩
  rw [verticalAffineLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton vec3_001_ne_zero

/-- The standard projection $g \colon \mathbb{F}_5^2 \to \mathbb{R}$ of a function
$f \colon \mathbb{F}_5^3 \to \mathbb{R}$, given by
$g(P) = \sum_{z \in \mathbb{F}_5} f(P_0, P_1, z)$. -/
def stdProj (f : (Fin 3 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5) : ℝ :=
  ∑ z : ZMod 5, f (vec3 (P 0) (P 1) z)

/-- Unapplied definitional unfolding of `stdProj`. -/
theorem stdProj_def (f : (Fin 3 → ZMod 5) → ℝ) :
    stdProj f = fun P ↦ ∑ z : ZMod 5, f (vec3 (P 0) (P 1) z) := by rfl

/-- Pointwise evaluation of `stdProj`. -/
@[simp]
theorem stdProj_apply (f : (Fin 3 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5) :
    stdProj f P = ∑ z : ZMod 5, f (vec3 (P 0) (P 1) z) := by rfl

/-- Evaluation of `stdProj` on `vec2 x y`. -/
theorem stdProj_vec2 (f : (Fin 3 → ZMod 5) → ℝ) (x y : ZMod 5) :
    stdProj f (vec2 x y) = ∑ z : ZMod 5, f (vec3 x y z) := by
  rw [stdProj_apply, vec2_zero, vec2_one]

/-- Summing $f$ over the affine vertical line $L_P$ equals `stdProj f P`. -/
theorem sum_verticalLine_eq_stdProj (f : (Fin 3 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5) :
    ∑ v ∈ (verticalLine P).toFinite.toFinset, f v = stdProj f P := by
  have heq : (verticalLine P).toFinite.toFinset =
      Finset.univ.image (fun z : ZMod 5 ↦ vec3 (P 0) (P 1) z) := by
    ext v
    simp only [Set.Finite.mem_toFinset, mem_verticalLine_iff, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨v 2, by ext i; fin_cases i <;> simp [h0, h1]⟩,
      fun ⟨z, hz⟩ ↦ ⟨by simpa using (congr_fun hz 0).symm, by simpa using (congr_fun hz 1).symm⟩⟩
  rw [heq, Finset.sum_image (fun z₁ _ z₂ _ h ↦ by simpa using congr_fun h 2), stdProj_apply]

/-- Total sum of `stdProj f` over $\mathbb{F}_5^2$ equals the total sum of $f$ over
$\mathbb{F}_5^3$. -/
theorem sum_stdProj_eq_sum (f : (Fin 3 → ZMod 5) → ℝ) :
    ∑ P : Fin 2 → ZMod 5, stdProj f P = ∑ v : Fin 3 → ZMod 5, f v := by
  let e : ((Fin 2 → ZMod 5) × ZMod 5) ≃ (Fin 3 → ZMod 5) :=
    { toFun := fun p ↦ vec3 (p.1 0) (p.1 1) p.2
      invFun := fun v ↦ (vec2 (v 0) (v 1), v 2)
      left_inv := fun ⟨P, z⟩ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

/-- Cardinality of $L_Q \cap \mathrm{supp}(f)$ as a `Finset.filter` over $z \in \mathbb{F}_5$. -/
theorem ncard_verticalLine_inter_support_eq (f : (Fin 3 → ZMod 5) → ℝ) (Q : Fin 2 → ZMod 5) :
    (verticalLine Q ∩ Function.support f).ncard =
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (Q 0) (Q 1) z) ≠ 0).card := by
  let emb : ZMod 5 → (Fin 3 → ZMod 5) := fun z ↦ vec3 (Q 0) (Q 1) z
  have hinj : Function.Injective emb := fun z₁ z₂ h ↦ by
    simpa [emb] using congr_fun h 2
  have himg : emb '' (Finset.univ.filter fun z : ZMod 5 ↦ f (emb z) ≠ 0 : Set (ZMod 5)) =
      verticalLine Q ∩ Function.support f := by
    ext v
    simp only [Set.mem_image, mem_coe, mem_filter, mem_univ, true_and, Set.mem_inter_iff,
      mem_verticalLine_iff, Function.mem_support, emb]
    refine ⟨fun ⟨z, hz, hv⟩ ↦ ⟨⟨by simpa using (congr_fun hv 0).symm,
      by simpa using (congr_fun hv 1).symm⟩, hv ▸ hz⟩, fun ⟨⟨h0, h1⟩, hv⟩ ↦ ?_⟩
    have hv_eq : vec3 (Q 0) (Q 1) (v 2) = v := by ext i; fin_cases i <;> simp [h0, h1]
    exact ⟨v 2, hv_eq.symm ▸ hv, hv_eq⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

end VerticalAndProjection

/-! ### 2. Acceptable Functions -/

section AcceptableDefinition

/-- A function $f \colon \mathbb{F}_5^3 \to \mathbb{R}$ is *acceptable with special point*
$P_\star \in \mathbb{F}_5^2$ if $f \ge 0$ and conditions `(A1)`–`(A6)` hold. -/
def IsAcceptableWith (f : (Fin 3 → ZMod 5) → ℝ) (Pstar : Fin 2 → ZMod 5) : Prop :=
  (∀ v, 0 ≤ f v) ∧
  (∀ v, f v ≤ 1) ∧
  IsFishy (stdProj f) ∧
  (∀ u v : Fin 3 → ZMod 5, ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    u + ε • v ∈ Function.support f → f u + f v ≤ 1) ∧
  2.8 < stdProj f Pstar ∧
  2.5 < stdProj f (-Pstar) ∧
  (verticalLine Pstar ∩ Function.support f).ncard = 3 ∧
  (∀ Q : Fin 2 → ZMod 5, 0 < stdProj f Q → 0 < stdProj f (Pstar + Q) →
    2.2 < stdProj f Q + stdProj f (Pstar + Q) →
    (verticalLine Q ∩ Function.support f).ncard +
      (verticalLine (Pstar + Q) ∩ Function.support f).ncard = 3)

/-- Unfolding equivalence for `IsAcceptableWith`. -/
@[simp]
theorem isAcceptableWith_iff (f : (Fin 3 → ZMod 5) → ℝ) (Pstar : Fin 2 → ZMod 5) :
    IsAcceptableWith f Pstar ↔
      (∀ v, 0 ≤ f v) ∧
      (∀ v, f v ≤ 1) ∧
      IsFishy (stdProj f) ∧
      (∀ u v : Fin 3 → ZMod 5, ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        u + ε • v ∈ Function.support f → f u + f v ≤ 1) ∧
      2.8 < stdProj f Pstar ∧
      2.5 < stdProj f (-Pstar) ∧
      (verticalLine Pstar ∩ Function.support f).ncard = 3 ∧
      (∀ Q : Fin 2 → ZMod 5, 0 < stdProj f Q → 0 < stdProj f (Pstar + Q) →
        2.2 < stdProj f Q + stdProj f (Pstar + Q) →
        (verticalLine Q ∩ Function.support f).ncard +
          (verticalLine (Pstar + Q) ∩ Function.support f).ncard = 3) := by
  rfl

/-- A function $f \colon \mathbb{F}_5^3 \to \mathbb{R}$ is *acceptable* if there exists a special
point $P_\star \in \mathbb{F}_5^2$ such that `IsAcceptableWith f Pstar` holds. -/
def IsAcceptable (f : (Fin 3 → ZMod 5) → ℝ) : Prop :=
  ∃ Pstar : Fin 2 → ZMod 5, IsAcceptableWith f Pstar

/-- Unfolding equivalence for `IsAcceptable`. -/
@[simp]
theorem isAcceptable_iff (f : (Fin 3 → ZMod 5) → ℝ) :
    IsAcceptable f ↔ ∃ Pstar : Fin 2 → ZMod 5, IsAcceptableWith f Pstar := by
  rfl

/-- Nonnegativity of an acceptable function. -/
theorem IsAcceptableWith.nonneg {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) (v : Fin 3 → ZMod 5) : 0 ≤ f v := hf.1 v

/-- Pointwise upper bound $f(v) \le 1$ (`(A1)`). -/
theorem IsAcceptableWith.le_one {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) (v : Fin 3 → ZMod 5) : f v ≤ 1 := hf.2.1 v

/-- Fishiness of the standard projection `stdProj f` (`(A2)`). -/
theorem IsAcceptableWith.isFishy_stdProj {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) : IsFishy (stdProj f) := hf.2.2.1

/-- Additive pairwise bound $f(u) + f(v) \le 1$ when $u + v \in \mathrm{supp}(f)$ (`(A3)`). -/
theorem IsAcceptableWith.add_le_one {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) {u v : Fin 3 → ZMod 5}
    (huv : u + v ∈ Function.support f) : f u + f v ≤ 1 :=
  hf.2.2.2.1 u v 1 (Or.inl rfl) (by simpa using huv)

/-- Subtractive pairwise bound $f(u) + f(v) \le 1$ when $u - v \in \mathrm{supp}(f)$ (`(A3)`). -/
theorem IsAcceptableWith.sub_le_one {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) {u v : Fin 3 → ZMod 5}
    (huv : u - v ∈ Function.support f) : f u + f v ≤ 1 :=
  hf.2.2.2.1 u v (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])

/-- Lower bound $g(P_\star) > 2.8$ (`(A4)`). -/
theorem IsAcceptableWith.stdProj_pstar_gt {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) : 2.8 < stdProj f Pstar := hf.2.2.2.2.1

/-- Lower bound $g(-P_\star) > 2.5$ (`(A4)`). -/
theorem IsAcceptableWith.stdProj_neg_pstar_gt {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) : 2.5 < stdProj f (-Pstar) := hf.2.2.2.2.2.1

/-- Vertical support size $|L_{P_\star} \cap \mathrm{supp}(f)| = 3$ (`(A5)`). -/
theorem IsAcceptableWith.ncard_pstar {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) :
    (verticalLine Pstar ∩ Function.support f).ncard = 3 := hf.2.2.2.2.2.2.1

/-- Pairwise vertical support size identity
$|L_Q \cap I| + |L_{P_\star + Q} \cap I| = 3$ (`(A6)`). -/
theorem IsAcceptableWith.ncard_add_eq_three {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hf : IsAcceptableWith f Pstar) {Q : Fin 2 → ZMod 5}
    (hQ : 0 < stdProj f Q) (hPQ : 0 < stdProj f (Pstar + Q))
    (hsum : 2.2 < stdProj f Q + stdProj f (Pstar + Q)) :
    (verticalLine Q ∩ Function.support f).ncard +
      (verticalLine (Pstar + Q) ∩ Function.support f).ncard = 3 :=
  hf.2.2.2.2.2.2.2 Q hQ hPQ hsum

/-- Transport of `IsAcceptableWith` along a linear equivalence $\Phi$ of $\mathbb{F}_5^3$ that
covers a linear equivalence $\varphi$ of $\mathbb{F}_5^2$ (`projXY ∘ Φ = φ ∘ projXY`). -/
theorem IsAcceptableWith.comp_fiberLinearEquiv {f : (Fin 3 → ZMod 5) → ℝ}
    {Pstar : Fin 2 → ZMod 5} (hf : IsAcceptableWith f Pstar)
    (Φ : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5))
    (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (hcomm : ∀ v : Fin 3 → ZMod 5, projXY (Φ v) = φ (projXY v)) :
    IsAcceptableWith (f ∘ Φ) (φ.symm Pstar) ∧ stdProj (f ∘ Φ) = stdProj f ∘ φ := by
  have hcomm_symm : ∀ w : Fin 3 → ZMod 5, projXY (Φ.symm w) = φ.symm (projXY w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, ← hcomm (Φ.symm w), Φ.apply_symm_apply])
  have hvert : ∀ Q : Fin 2 → ZMod 5, Φ '' verticalLine Q = verticalLine (φ Q) := fun Q ↦ by
    ext w
    simp only [Set.mem_image, verticalLine, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨?_, fun hw ↦ ⟨Φ.symm w, ?_, Φ.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [hcomm, hv]
    · rw [hcomm_symm, hw, φ.symm_apply_apply]
  have hproj : stdProj (f ∘ Φ) = stdProj f ∘ φ := by
    ext Q
    rw [Function.comp_apply, ← sum_verticalLine_eq_stdProj, ← sum_verticalLine_eq_stdProj]
    have hfin : (verticalLine (φ Q)).toFinite.toFinset =
        (verticalLine Q).toFinite.toFinset.image Φ := by
      ext w
      simp only [Set.Finite.mem_toFinset, ← hvert Q, mem_image, Set.mem_image]
    rw [hfin, Finset.sum_image (fun u _ v _ h ↦ Φ.injective h)]
    rfl
  have hncard : ∀ Q : Fin 2 → ZMod 5,
      (verticalLine Q ∩ Function.support (f ∘ Φ)).ncard =
        (verticalLine (φ Q) ∩ Function.support f).ncard := fun Q ↦ by
    have himg : Φ '' (verticalLine Q ∩ Function.support (f ∘ Φ)) =
        verticalLine (φ Q) ∩ Function.support f := by
      ext w
      simp only [Set.mem_image, Set.mem_inter_iff, Function.mem_support, Function.comp_apply]
      refine ⟨?_, fun ⟨hw, hfw⟩ ↦ ⟨Φ.symm w, ⟨?_, by simpa using hfw⟩, Φ.apply_symm_apply w⟩⟩
      · rintro ⟨v, ⟨hv, hfv⟩, rfl⟩
        exact ⟨(hvert Q) ▸ ⟨v, hv, rfl⟩, hfv⟩
      · rw [verticalLine, Set.mem_preimage, Set.mem_singleton_iff, hcomm_symm]
        rw [verticalLine, Set.mem_preimage, Set.mem_singleton_iff] at hw
        rw [hw, φ.symm_apply_apply]
    rw [← himg, Set.ncard_image_of_injective _ Φ.injective]
  refine ⟨?_, hproj⟩
  refine ⟨fun v ↦ hf.nonneg (Φ v), fun v ↦ hf.le_one (Φ v),
    hproj ▸ hf.isFishy_stdProj.comp_linearEquiv φ,
    fun u v ε hε huv ↦ ?_, ?_, ?_, ?_, fun Q hQ hPQ hsum ↦ ?_⟩
  · rw [Function.mem_support, Function.comp_apply, map_add, map_zsmul] at huv
    exact hf.2.2.2.1 (Φ u) (Φ v) ε hε huv
  · rw [hproj, Function.comp_apply, φ.apply_symm_apply]
    exact hf.stdProj_pstar_gt
  · rw [hproj, Function.comp_apply, map_neg, φ.apply_symm_apply]
    exact hf.stdProj_neg_pstar_gt
  · rw [hncard, φ.apply_symm_apply]
    exact hf.ncard_pstar
  · rw [hproj] at hQ hPQ hsum
    have hPQ_eq : φ (φ.symm Pstar + Q) = Pstar + φ Q := by simp [map_add]
    rw [hncard Q, hncard (φ.symm Pstar + Q), hPQ_eq]
    exact hf.ncard_add_eq_three hQ (by simpa [Function.comp_apply, hPQ_eq] using hPQ)
      (by simpa [Function.comp_apply, hPQ_eq] using hsum)

end AcceptableDefinition

/-! ### 3. Counterexample When $\mathrm{supp}(g)$ Is Covered by Parallel Lines -/

section Counterexample

private lemma neg_one_ne_one_zmod5 : (-1 : ZMod 5) ≠ 1 := by decide
private lemma sum_g0_le_675 :
    ∑ x : ZMod 5, (if x = 1 then 211 else if x = -1 then 135 else 0) ≤ 675 := by decide
private lemma sum_g1_le_675 :
    ∑ y : ZMod 5, (if y = 0 then 211 else 116) ≤ 675 := by decide
private lemma sum_g2_le_675 :
    ∑ z : ZMod 5, (if z = -1 ∨ z = 0 ∨ z = 1 then 211 else 0) ≤ 675 := by decide

/-- Explicit acceptable function on $\mathbb{F}_5^3$ whose standard projection has support
$\{-1, 1\} \times \mathbb{F}_5$ (covered by two parallel lines) and whose sum along every affine
line in $\mathbb{F}_5^3$ is at most $3$. -/
noncomputable def acceptableCounterexample (v : Fin 3 → ZMod 5) : ℝ :=
  if v 0 = 1 then
    if v 1 = 0 then
      if v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 then (211 : ℝ) / 225 else 0
    else (116 : ℝ) / 225
  else if v 0 = -1 then (3 : ℝ) / 5
  else 0

private def ceNumer (P : Fin 2 → ZMod 5) : ℕ :=
  if P 0 = 1 then
    if P 1 = 0 then 633 else 580
  else if P 0 = -1 then 675
  else 0

private lemma sum_zmod5_const_five (c : ℝ) : ∑ _z : ZMod 5, c = 5 * c := by
  simp [Finset.sum_const]

private lemma stdProj_acceptableCounterexample (P : Fin 2 → ZMod 5) :
    stdProj acceptableCounterexample P = (ceNumer P : ℝ) / 225 := by
  have hz_sum : ∑ z : ZMod 5,
      (if z = (-1 : ZMod 5) ∨ z = 0 ∨ z = 1 then (211 : ℝ) / 225 else 0) =
      (633 : ℝ) / 225 := by
    have huniv : (Finset.univ : Finset (ZMod 5)) =
        insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
    rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    have h2 : ¬ ((2 : ZMod 5) = -1 ∨ (2 : ZMod 5) = 0 ∨ (2 : ZMod 5) = 1) := by decide
    have h3 : ¬ ((3 : ZMod 5) = -1 ∨ (3 : ZMod 5) = 0 ∨ (3 : ZMod 5) = 1) := by decide
    have h4 : (4 : ZMod 5) = -1 := by decide
    simp [h2, h3, h4]
    norm_num
  rw [stdProj_apply]
  by_cases h1 : P 0 = 1
  · by_cases hy : P 1 = 0
    · simp only [acceptableCounterexample, ceNumer, vec3_zero, vec3_one, vec3_two, h1, hy,
        ↓reduceIte]
      rw [hz_sum]; norm_num
    · simp only [acceptableCounterexample, ceNumer, vec3_zero, vec3_one, h1, hy, ↓reduceIte]
      rw [sum_zmod5_const_five]; norm_num
  · by_cases hm1 : P 0 = -1
    · simp only [acceptableCounterexample, ceNumer, vec3_zero, hm1, neg_one_ne_one_zmod5,
        ↓reduceIte]
      rw [sum_zmod5_const_five]; norm_num
    · simp [acceptableCounterexample, ceNumer, h1, hm1]

private lemma zmod5_pm1_add_not_pm1 :
    ∀ a b : ZMod 5, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (a + b ≠ 1 ∧ a + b ≠ -1) ∧ (a - b ≠ 1 ∧ a - b ≠ -1) := by decide

private lemma ce_support_first_coord {v : Fin 3 → ZMod 5}
    (hv : v ∈ Function.support acceptableCounterexample) : v 0 = 1 ∨ v 0 = -1 := by
  rw [Function.mem_support] at hv
  by_contra h
  push Not at h
  exact hv (by simp [acceptableCounterexample, h.1, h.2])

private lemma ce_stdProj_pos_iff (P : Fin 2 → ZMod 5) :
    0 < stdProj acceptableCounterexample P ↔ P 0 = 1 ∨ P 0 = -1 := by
  rw [stdProj_acceptableCounterexample]
  by_cases h1 : P 0 = 1
  · by_cases hy : P 1 = 0 <;> simp [ceNumer, h1, hy]
  · by_cases hm1 : P 0 = -1
    · simp [ceNumer, hm1, neg_one_ne_one_zmod5]
    · simp [ceNumer, h1, hm1]

/-- `acceptableCounterexample` is an acceptable function on $\mathbb{F}_5^3$. -/
theorem acceptableCounterexample_isAcceptable : IsAcceptable acceptableCounterexample := by
  refine ⟨vec2 1 0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [acceptableCounterexample]
    split_ifs <;> norm_num
  · intro v
    simp only [acceptableCounterexample]
    split_ifs <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro P; rw [stdProj_acceptableCounterexample]; positivity
    · have hsum_numer : ∑ P : Fin 2 → ZMod 5, ceNumer P = 6328 := by decide
      have hcast : ∑ P : Fin 2 → ZMod 5, stdProj acceptableCounterexample P =
          (∑ P : Fin 2 → ZMod 5, (ceNumer P : ℝ)) / 225 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ ↦ stdProj_acceptableCounterexample P
      rw [hcast, ← Nat.cast_sum, hsum_numer]; norm_num
    · intro P
      rw [stdProj_acceptableCounterexample]
      by_cases h1 : P 0 = 1
      · by_cases hy : P 1 = 0 <;> simp [ceNumer, h1, hy] <;> norm_num
      · by_cases hm1 : P 0 = -1
        · simp [ceNumer, hm1, neg_one_ne_one_zmod5]; norm_num
        · simp [ceNumer, h1, hm1]
    · rintro ⟨X, k, ⟨m, rfl⟩, hsum⟩
      let N : ℕ := ∑ P ∈ X, ceNumer P
      have hX : ∑ P ∈ X, stdProj acceptableCounterexample P = (N : ℝ) / 225 := by
        dsimp only [N]
        rw [Nat.cast_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ ↦ stdProj_acceptableCounterexample P
      rw [hX] at hsum
      have hmul : 2 * (N : ℝ) = 225 * (2 * (m : ℝ) + 1) := by push_cast at hsum; linarith
      have hint : 2 * (N : ℤ) = 225 * (2 * m + 1) := by exact_mod_cast hmul
      omega
    · intro P Q ε hε hP hQ hPQ
      have hP0 := (ce_stdProj_pos_iff P).mp hP
      have hQ0 := (ce_stdProj_pos_iff Q).mp hQ
      have hPQ0 := (ce_stdProj_pos_iff (P + ε • Q)).mp hPQ
      rcases hε with rfl | rfl
      · simp only [one_smul, Pi.add_apply] at hPQ0
        exact absurd hPQ0 (by
          have := (zmod5_pm1_add_not_pm1 (P 0) (Q 0) hP0 hQ0).1; tauto)
      · rw [neg_one_smul, ← sub_eq_add_neg] at hPQ0
        simp only [Pi.sub_apply] at hPQ0
        exact absurd hPQ0 (by
          have := (zmod5_pm1_add_not_pm1 (P 0) (Q 0) hP0 hQ0).2; tauto)
  · intro u v ε hε huv
    by_cases hu : u ∈ Function.support acceptableCounterexample
    · by_cases hv : v ∈ Function.support acceptableCounterexample
      · have hu0 := ce_support_first_coord hu
        have hv0 := ce_support_first_coord hv
        have huv0 := ce_support_first_coord huv
        rcases hε with rfl | rfl
        · simp only [one_smul, Pi.add_apply] at huv0
          exact absurd huv0 (by
            have := (zmod5_pm1_add_not_pm1 (u 0) (v 0) hu0 hv0).1; tauto)
        · rw [neg_one_smul, ← sub_eq_add_neg] at huv0
          simp only [Pi.sub_apply] at huv0
          exact absurd huv0 (by
            have := (zmod5_pm1_add_not_pm1 (u 0) (v 0) hu0 hv0).2; tauto)
      · rw [Function.mem_support, not_not] at hv
        rw [hv, add_zero]
        simp only [acceptableCounterexample]; split_ifs <;> norm_num
    · rw [Function.mem_support, not_not] at hu
      rw [hu, zero_add]
      simp only [acceptableCounterexample]; split_ifs <;> norm_num
  · rw [stdProj_acceptableCounterexample]; simp [ceNumer]; norm_num
  · have hneg : (-vec2 (1 : ZMod 5) 0) 0 = -1 := by simp
    rw [stdProj_acceptableCounterexample]
    simp [ceNumer, hneg, neg_one_ne_one_zmod5]; norm_num
  · rw [ncard_verticalLine_inter_support_eq]
    have hfilt : (Finset.univ.filter fun z : ZMod 5 ↦
        acceptableCounterexample (vec3 ((vec2 1 0) 0) ((vec2 1 0) 1) z) ≠ 0) = {-1, 0, 1} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, acceptableCounterexample, vec2_zero, vec2_one,
        vec3_zero, vec3_one, vec3_two, ↓reduceIte, mem_insert, mem_singleton]
      by_cases hz : z = -1 ∨ z = 0 ∨ z = 1
      · simp [hz]
      · simp [hz]
    rw [hfilt]; decide
  · intro Q hQ hPQ _
    have hQ0 := (ce_stdProj_pos_iff Q).mp hQ
    have hPQ0 := (ce_stdProj_pos_iff (vec2 1 0 + Q)).mp hPQ
    simp only [Pi.add_apply, vec2_zero] at hPQ0
    have hno := (zmod5_pm1_add_not_pm1 1 (Q 0) (Or.inl rfl) hQ0).1
    exact absurd hPQ0 (by tauto)

/-- The support of `stdProj acceptableCounterexample` is covered by three parallel lines. -/
theorem acceptableCounterexample_covered :
    CoveredByThreeParallelLines (Function.support (stdProj acceptableCounterexample)) := by
  rw [coveredByThreeParallelLines_iff_exists_linearMap]
  refine ⟨LinearMap.proj 0, fun c ↦ ⟨vec2 c 0, rfl⟩, 1, -1, 0, fun P hP ↦ ?_⟩
  rw [Function.mem_support] at hP
  have hpos : 0 < stdProj acceptableCounterexample P :=
    lt_of_le_of_ne (by rw [stdProj_acceptableCounterexample]; positivity) (Ne.symm hP)
  rcases (ce_stdProj_pos_iff P).mp hpos with h1 | hm1
  · exact Or.inl h1
  · exact Or.inr (Or.inl hm1)

private def ceValNumer (v : Fin 3 → ZMod 5) : ℕ :=
  if v 0 = 1 then
    if v 1 = 0 then
      if v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 then 211 else 0
    else 116
  else if v 0 = -1 then 135
  else 0

private lemma acceptableCounterexample_eq_div (v : Fin 3 → ZMod 5) :
    acceptableCounterexample v = (ceValNumer v : ℝ) / 225 := by
  simp only [acceptableCounterexample, ceValNumer]
  split_ifs <;> norm_num

private lemma ce_line_numer_le (p w : Fin 3 → ZMod 5) (hw : w ≠ 0) :
    ∑ t : ZMod 5, ceValNumer (p + t • w) ≤ 675 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hbij : ∀ a b : ZMod 5, b ≠ 0 → Function.Bijective (fun t : ZMod 5 ↦ a + t * b) :=
    fun a b hb ↦ (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun t₁ t₂ h ↦ mul_right_cancel₀ hb (add_left_cancel h), rfl⟩
  by_cases hw0 : w 0 ≠ 0
  · let g : ZMod 5 → ℕ := fun x ↦ if x = 1 then 211 else if x = -1 then 135 else 0
    have hle : ∀ t : ZMod 5, ceValNumer (p + t • w) ≤ g (p 0 + t * w 0) := fun t ↦ by
      simp only [ceValNumer, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> omega
    refine (Finset.sum_le_sum fun t _ ↦ hle t).trans ?_
    rw [Fintype.sum_bijective _ (hbij (p 0) (w 0) hw0) _ g (fun _ ↦ rfl)]
    exact sum_g0_le_675
  · push Not at hw0
    by_cases hp1 : p 0 = 1
    · by_cases hw1 : w 1 ≠ 0
      · let g : ZMod 5 → ℕ := fun y ↦ if y = 0 then 211 else 116
        have hle : ∀ t : ZMod 5, ceValNumer (p + t • w) ≤ g (p 1 + t * w 1) := fun t ↦ by
          simp only [ceValNumer, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw0, mul_zero,
            add_zero, hp1, ↓reduceIte]
          split_ifs <;> omega
        refine (Finset.sum_le_sum fun t _ ↦ hle t).trans ?_
        rw [Fintype.sum_bijective _ (hbij (p 1) (w 1) hw1) _ g (fun _ ↦ rfl)]
        exact sum_g1_le_675
      · push Not at hw1
        have hw2 : w 2 ≠ 0 := fun hw2 ↦ hw (by ext i; fin_cases i <;> assumption)
        by_cases hp10 : p 1 = 0
        · let g : ZMod 5 → ℕ := fun z ↦ if z = -1 ∨ z = 0 ∨ z = 1 then 211 else 0
          have heq : ∀ t : ZMod 5, ceValNumer (p + t • w) = g (p 2 + t * w 2) := fun t ↦ by
            simp [ceValNumer, g, hw0, hw1, hp1, hp10]
          simp_rw [heq]
          rw [Fintype.sum_bijective _ (hbij (p 2) (w 2) hw2) _ g (fun _ ↦ rfl)]
          exact sum_g2_le_675
        · have heq : ∀ t : ZMod 5, ceValNumer (p + t • w) = 116 := fun t ↦ by
            simp [ceValNumer, hw0, hw1, hp1, hp10]
          simp [heq]
    · by_cases hpm1 : p 0 = -1
      · have heq : ∀ t : ZMod 5, ceValNumer (p + t • w) = 135 := fun t ↦ by
          simp [ceValNumer, hw0, hpm1, neg_one_ne_one_zmod5]
        simp [heq]
      · have heq : ∀ t : ZMod 5, ceValNumer (p + t • w) = 0 := fun t ↦ by
          simp [ceValNumer, hw0, hp1, hpm1]
        simp [heq]

/-- Every affine line $L \subseteq \mathbb{F}_5^3$ satisfies $\sum_{v \in L} f(v) \le 3$ for
`f = acceptableCounterexample`. -/
theorem acceptableCounterexample_line_sum_le_three
    {L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5)} (hL : IsAffineLine L) :
    ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, acceptableCounterexample v ≤ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨⟨p, hp⟩, hdim⟩ := hL
  have hne_bot : L.direction ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hle_dir : Submodule.span (ZMod 5) {w} ≤ L.direction := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hw_mem
  have hspan : Submodule.span (ZMod 5) {w} = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hle_dir ((finrank_span_singleton hw0).trans hdim.symm)
  have hL_eq : (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset =
      Finset.univ.image (fun t : ZMod 5 ↦ p + t • w) := by
    ext v
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_image, mem_univ, true_and]
    constructor
    · intro hv
      have hsub : v -ᵥ p ∈ Submodule.span (ZMod 5) {w} :=
        hspan.symm ▸ AffineSubspace.vsub_mem_direction hv hp
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
      refine ⟨t, ?_⟩
      rw [vsub_eq_sub] at ht
      ext i
      have hi : t * w i = v i - p i := by simpa using congr_fun ht i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hi
    · rintro ⟨t, rfl⟩
      have htw : t • w ∈ L.direction := hspan ▸ Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction htw hp
  have hinj : Function.Injective (fun t : ZMod 5 ↦ p + t • w) := fun t₁ t₂ h ↦ by
    have hsub : (t₁ - t₂) • w = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0)
  rw [hL_eq, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hinj h)]
  have hdiv : ∑ t : ZMod 5, acceptableCounterexample (p + t • w) =
      ((∑ t : ZMod 5, ceValNumer (p + t • w) : ℕ) : ℝ) / 225 := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ acceptableCounterexample_eq_div (p + t • w)
  rw [hdiv]
  have hle : ((∑ t : ZMod 5, ceValNumer (p + t • w) : ℕ) : ℝ) ≤ 675 := by
    exact_mod_cast ce_line_numer_le p w hw0
  linarith

/-- There exists an acceptable function $f \colon \mathbb{F}_5^3 \to \mathbb{R}$ (whose standard
projection has support covered by three parallel lines) such that every affine line
$L \subseteq \mathbb{F}_5^3$ satisfies $\sum_{v \in L} f(v) \le 3$. -/
theorem exists_acceptable_forall_line_sum_le_three :
    ∃ f : (Fin 3 → ZMod 5) → ℝ,
      IsAcceptable f ∧
      CoveredByThreeParallelLines (Function.support (stdProj f)) ∧
      ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
        IsAffineLine L →
        ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3 :=
  ⟨acceptableCounterexample, acceptableCounterexample_isAcceptable,
    acceptableCounterexample_covered, fun _ hL ↦ acceptableCounterexample_line_sum_le_three hL⟩

end Counterexample

/-! ### 4. Tilted Lev–Versteegen Indicator Witness -/

section TiltedWitness

/-- Linear automorphism of $\mathbb{F}_5^3$ mapping $(x, y, z) \mapsto (x + y, 2x + y - z, z)$,
whose image of `lambdaSet` has vertical fiber sizes at most $3$ with special fiber $(1, -1)$. -/
def tiltEquiv3 : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) where
  toFun v := vec3 (v 0 + v 1) (2 * v 0 + v 1 - v 2) (v 2)
  invFun w := vec3 (w 1 - w 0 + w 2) (2 * w 0 - w 1 - w 2) (w 2)
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp <;> ring
  right_inv w := by
    ext i; fin_cases i <;> simp <;> ring

/-- Coordinate evaluation of `tiltEquiv3`. -/
@[simp]
theorem tiltEquiv3_apply (v : Fin 3 → ZMod 5) :
    tiltEquiv3 v = vec3 (v 0 + v 1) (2 * v 0 + v 1 - v 2) (v 2) := by rfl

/-- Coordinate evaluation of `tiltEquiv3.symm`. -/
@[simp]
theorem tiltEquiv3_symm_apply (w : Fin 3 → ZMod 5) :
    tiltEquiv3.symm w = vec3 (w 1 - w 0 + w 2) (2 * w 0 - w 1 - w 2) (w 2) := by rfl

/-- Computable `Finset` carrier for the tilted Lev–Versteegen set `tiltLambdaSet`. -/
def tiltLambdaFinset : Finset (Fin 3 → ZMod 5) :=
  lambdaFinset.image tiltEquiv3

/-- Unapplied definitional unfolding of `tiltLambdaFinset`. -/
theorem tiltLambdaFinset_def : tiltLambdaFinset = lambdaFinset.image tiltEquiv3 := by rfl

/-- Tilted Lev–Versteegen configuration $\Lambda' = \Phi(\Lambda) \subseteq \mathbb{F}_5^3$. -/
def tiltLambdaSet : Set (Fin 3 → ZMod 5) :=
  tiltEquiv3 '' lambdaSet

/-- Unapplied definitional unfolding of `tiltLambdaSet`. -/
theorem tiltLambdaSet_def : tiltLambdaSet = tiltEquiv3 '' lambdaSet := by rfl

/-- Coercing `tiltLambdaFinset` to `Set (Fin 3 → ZMod 5)` equals `tiltLambdaSet`. -/
@[simp]
theorem coe_tiltLambdaFinset : (tiltLambdaFinset : Set (Fin 3 → ZMod 5)) = tiltLambdaSet := by
  rw [tiltLambdaFinset_def, tiltLambdaSet_def, Finset.coe_image, coe_lambdaFinset]

/-- The tilted Lev–Versteegen set `tiltLambdaSet` has cardinality `28`. -/
theorem tiltLambdaSet_ncard : tiltLambdaSet.ncard = 28 := by
  rw [tiltLambdaSet_def, Set.ncard_image_of_injective _ tiltEquiv3.injective, lambdaSet_ncard]

/-- The tilted Lev–Versteegen set `tiltLambdaSet` is sum-free. -/
theorem tiltLambdaSet_isSumFree : tiltLambdaSet.IsSumFree :=
  (AreLinearlyIso.isSumFree_iff ⟨tiltEquiv3, rfl⟩).mp lambdaSet_isSumFree

/-- The tilted Lev–Versteegen set `tiltLambdaSet` is not normal. -/
theorem not_isNormalSumFree_tiltLambdaSet : ¬ IsNormalSumFree tiltLambdaSet :=
  fun h ↦ not_isNormalSumFree_lambdaSet
    ((AreLinearlyIso.isNormalSumFree_iff ⟨tiltEquiv3, rfl⟩).mpr h)

/-- Indicator function $\mathbf{1}_{\Lambda'} \colon \mathbb{F}_5^3 \to \mathbb{R}$ of the tilted
Lev–Versteegen configuration `tiltLambdaSet`. -/
def tiltIndicator (v : Fin 3 → ZMod 5) : ℝ :=
  if v ∈ tiltLambdaFinset then 1 else 0

/-- Unapplied definitional unfolding of `tiltIndicator`. -/
theorem tiltIndicator_def :
    tiltIndicator = fun v ↦ if v ∈ tiltLambdaFinset then 1 else 0 := by rfl

/-- Pointwise evaluation of `tiltIndicator`. -/
@[simp]
theorem tiltIndicator_apply (v : Fin 3 → ZMod 5) :
    tiltIndicator v = if v ∈ tiltLambdaFinset then 1 else 0 := by rfl

private def tiltWeightNat (Q : Fin 2 → ZMod 5) : ℕ :=
  (tiltLambdaFinset.filter fun v ↦ projXY v = Q).card

private lemma support_tiltIndicator : Function.support tiltIndicator = tiltLambdaSet := by
  ext v
  rw [Function.mem_support, tiltIndicator_apply, ← coe_tiltLambdaFinset, Finset.mem_coe]
  split_ifs with hv <;> simp [hv]

private lemma tiltWeightNat_eq_filter_z (Q : Fin 2 → ZMod 5) :
    tiltWeightNat Q =
      (Finset.univ.filter fun z : ZMod 5 ↦ vec3 (Q 0) (Q 1) z ∈ tiltLambdaFinset).card := by
  rw [tiltWeightNat]
  have himg : (Finset.univ.filter fun z : ZMod 5 ↦ vec3 (Q 0) (Q 1) z ∈ tiltLambdaFinset).image
      (fun z : ZMod 5 ↦ vec3 (Q 0) (Q 1) z) =
      tiltLambdaFinset.filter (fun v ↦ projXY v = Q) := by
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun ⟨hv, hp⟩ ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, by ext i; fin_cases i <;> rfl⟩
    · have hv_eq : vec3 (Q 0) (Q 1) (v 2) = v := by
        ext i
        fin_cases i
        · exact (congr_fun hp 0).symm
        · exact (congr_fun hp 1).symm
        · rfl
      exact ⟨v 2, hv_eq.symm ▸ hv, hv_eq⟩
  rw [← himg, Finset.card_image_of_injective _ (fun z₁ z₂ h ↦ by simpa using congr_fun h 2)]

private lemma stdProj_tiltIndicator_eq_nat (Q : Fin 2 → ZMod 5) :
    stdProj tiltIndicator Q = (tiltWeightNat Q : ℝ) := by
  rw [stdProj_apply, tiltWeightNat_eq_filter_z, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [tiltIndicator_apply]
  split_ifs <;> simp

private lemma ncard_verticalLine_inter_support_tiltIndicator (Q : Fin 2 → ZMod 5) :
    (verticalLine Q ∩ Function.support tiltIndicator).ncard = tiltWeightNat Q := by
  rw [ncard_verticalLine_inter_support_eq, tiltWeightNat_eq_filter_z]
  congr 1
  ext z
  simp [tiltIndicator_apply]

private lemma tiltWeightNat_le_three :
    ∀ Q : Fin 2 → ZMod 5, tiltWeightNat Q ≤ 3 := by decide

private lemma tiltWeightNat_sum_ge :
    28 ≤ ∑ Q : Fin 2 → ZMod 5, tiltWeightNat Q := by decide

private lemma tiltWeightNat_le_five :
    ∀ Q : Fin 2 → ZMod 5, tiltWeightNat Q ≤ 5 := by decide

private lemma tiltWeightNat_add :
    ∀ P Q : Fin 2 → ZMod 5,
      0 < tiltWeightNat P → 0 < tiltWeightNat Q → 0 < tiltWeightNat (P + Q) →
      tiltWeightNat P + tiltWeightNat Q + tiltWeightNat (P + Q) ≤ 6 := by decide

private lemma tiltWeightNat_one_neg_one : tiltWeightNat (vec2 1 (-1)) = 3 := by decide

private lemma tiltWeightNat_neg_one_one : tiltWeightNat (-vec2 1 (-1)) = 3 := by decide

private lemma tiltWeightNat_a6 :
    ∀ Q : Fin 2 → ZMod 5,
      0 < tiltWeightNat Q → 0 < tiltWeightNat (vec2 1 (-1) + Q) →
      22 < 10 * (tiltWeightNat Q + tiltWeightNat (vec2 1 (-1) + Q)) →
      tiltWeightNat Q + tiltWeightNat (vec2 1 (-1) + Q) = 3 := by decide

private lemma tiltWeightNat_not_three_lines :
    ∀ ab : ZMod 5 × ZMod 5, ab.1 ≠ 0 ∨ ab.2 ≠ 0 →
      4 ≤ ((Finset.univ.filter fun Q : Fin 2 → ZMod 5 ↦ 0 < tiltWeightNat Q).image
        fun Q ↦ ab.1 * Q 0 + ab.2 * Q 1).card := by decide

/-- Every vertical fiber of `tiltIndicator` has weight at most $3$. -/
theorem stdProj_tiltIndicator_le_three (Q : Fin 2 → ZMod 5) :
    stdProj tiltIndicator Q ≤ 3 := by
  rw [stdProj_tiltIndicator_eq_nat]
  exact_mod_cast tiltWeightNat_le_three Q

/-- At the special point $(1, -1)$, `stdProj tiltIndicator` equals $3$. -/
theorem stdProj_tiltIndicator_one_neg_one :
    stdProj tiltIndicator (vec2 1 (-1)) = 3 := by
  rw [stdProj_tiltIndicator_eq_nat, tiltWeightNat_one_neg_one]
  norm_num

/-- At $-(1, -1)$, `stdProj tiltIndicator` equals $3$. -/
theorem stdProj_tiltIndicator_neg_one_one :
    stdProj tiltIndicator (-vec2 1 (-1)) = 3 := by
  rw [stdProj_tiltIndicator_eq_nat, tiltWeightNat_neg_one_one]
  norm_num

private lemma tiltIndicator_isFishy : IsFishy (stdProj tiltIndicator) := by
  refine ⟨fun P ↦ ?_, ?_, fun P ↦ ?_, ?_, ?_⟩
  · rw [stdProj_tiltIndicator_eq_nat]
    exact Nat.cast_nonneg _
  · have hcast : ∑ P : Fin 2 → ZMod 5, stdProj tiltIndicator P =
        ((∑ P : Fin 2 → ZMod 5, tiltWeightNat P : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun P _ ↦ stdProj_tiltIndicator_eq_nat P
    rw [hcast]
    exact_mod_cast tiltWeightNat_sum_ge
  · rw [stdProj_tiltIndicator_eq_nat]
    exact_mod_cast tiltWeightNat_le_five P
  · rintro ⟨X, k, ⟨m, rfl⟩, hsum⟩
    have hcast : ∑ P ∈ X, stdProj tiltIndicator P =
        ((∑ P ∈ X, tiltWeightNat P : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun P _ ↦ stdProj_tiltIndicator_eq_nat P
    rw [hcast] at hsum
    have hmul : 2 * ((∑ P ∈ X, tiltWeightNat P : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hsum
      linarith
    have hint : 2 * (∑ P ∈ X, tiltWeightNat P : ℤ) = 2 * m + 1 := by exact_mod_cast hmul
    omega
  · intro P Q ε hε hP hQ hPQ
    rw [stdProj_tiltIndicator_eq_nat P] at hP ⊢
    rw [stdProj_tiltIndicator_eq_nat Q] at hQ ⊢
    rw [stdProj_tiltIndicator_eq_nat (P + ε • Q)] at hPQ ⊢
    have hP' : 0 < tiltWeightNat P := Nat.cast_pos.mp hP
    have hQ' : 0 < tiltWeightNat Q := Nat.cast_pos.mp hQ
    have hPQ' : 0 < tiltWeightNat (P + ε • Q) := Nat.cast_pos.mp hPQ
    rw [Int.ceil_natCast]
    rcases hε with rfl | rfl
    · simp only [one_smul] at hPQ' ⊢
      exact_mod_cast tiltWeightNat_add P Q hP' hQ' hPQ'
    · have hsub : P + (-1 : ℤ) • Q = P - Q := by
        rw [neg_one_smul, ← sub_eq_add_neg]
      rw [hsub] at hPQ' ⊢
      have hPQadd : (P - Q) + Q = P := sub_add_cancel P Q
      have hle' := tiltWeightNat_add (P - Q) Q hPQ' hQ' (by simpa [hPQadd] using hP')
      rw [hPQadd] at hle'
      exact_mod_cast
        (show tiltWeightNat P + tiltWeightNat Q + tiltWeightNat (P - Q) ≤ 6 by omega)

/-- The tilted Lev–Versteegen indicator function `tiltIndicator` is acceptable (with special point
$(1, -1)$). -/
theorem tiltIndicator_isAcceptable : IsAcceptable tiltIndicator := by
  refine ⟨vec2 1 (-1), ?_⟩
  refine ⟨?_, ?_, tiltIndicator_isFishy, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [tiltIndicator_apply]
    split_ifs <;> norm_num
  · intro v
    simp only [tiltIndicator_apply]
    split_ifs <;> norm_num
  · intro u v ε hε huv
    rw [support_tiltIndicator] at huv
    by_cases hu : u ∈ tiltLambdaSet
    · by_cases hv : v ∈ tiltLambdaSet
      · exfalso
        rcases hε with rfl | rfl
        · simp only [one_smul] at huv
          exact tiltLambdaSet_isSumFree hu hv huv
        · rw [neg_one_smul, ← sub_eq_add_neg] at huv
          have hsub_add : (u - v) + v = u := sub_add_cancel u v
          exact tiltLambdaSet_isSumFree huv hv (hsub_add.symm ▸ hu)
      · have hv0 : tiltIndicator v = 0 := by
          simp only [tiltIndicator_apply, ← coe_tiltLambdaFinset, Finset.mem_coe] at hv ⊢
          simp [hv]
        rw [hv0, add_zero]
        simp only [tiltIndicator_apply]
        split_ifs <;> norm_num
    · have hu0 : tiltIndicator u = 0 := by
        simp only [tiltIndicator_apply, ← coe_tiltLambdaFinset, Finset.mem_coe] at hu ⊢
        simp [hu]
      rw [hu0, zero_add]
      simp only [tiltIndicator_apply]
      split_ifs <;> norm_num
  · rw [stdProj_tiltIndicator_one_neg_one]
    norm_num
  · rw [stdProj_tiltIndicator_neg_one_one]
    norm_num
  · rw [ncard_verticalLine_inter_support_tiltIndicator, tiltWeightNat_one_neg_one]
  · intro Q hQ hPQ hsum
    rw [stdProj_tiltIndicator_eq_nat Q] at hQ hsum
    rw [stdProj_tiltIndicator_eq_nat (vec2 1 (-1) + Q)] at hPQ hsum
    rw [ncard_verticalLine_inter_support_tiltIndicator,
      ncard_verticalLine_inter_support_tiltIndicator]
    have hQ' : 0 < tiltWeightNat Q := Nat.cast_pos.mp hQ
    have hPQ' : 0 < tiltWeightNat (vec2 1 (-1) + Q) := Nat.cast_pos.mp hPQ
    have h22 : (22 : ℝ) < 10 * ((tiltWeightNat Q : ℝ) + (tiltWeightNat (vec2 1 (-1) + Q) : ℝ)) := by
      linarith
    have h22' : 22 < 10 * (tiltWeightNat Q + tiltWeightNat (vec2 1 (-1) + Q)) := by
      exact_mod_cast h22
    exact tiltWeightNat_a6 Q hQ' hPQ' h22'

/-- The support of `stdProj tiltIndicator` cannot be covered by three parallel lines in
$\mathbb{F}_5^2$. -/
theorem not_coveredByThreeParallelLines_stdProj_tiltIndicator :
    ¬ CoveredByThreeParallelLines (Function.support (stdProj tiltIndicator)) := by
  intro hcov
  rw [coveredByThreeParallelLines_iff_exists_linearMap] at hcov
  rcases hcov with ⟨φ, hsurj, c₁, c₂, c₃, hc⟩
  let a : ZMod 5 := φ (vec2 1 0)
  let b : ZMod 5 := φ (vec2 0 1)
  have hφ_eq : ∀ Q : Fin 2 → ZMod 5, φ Q = a * Q 0 + b * Q 1 := by
    intro Q
    have hdecomp : Q = Q 0 • vec2 1 0 + Q 1 • vec2 0 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul, mul_comm]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hzero
    push Not at hzero
    obtain ⟨P, hP1⟩ := hsurj 1
    rw [hφ_eq P, hzero.1, hzero.2] at hP1
    simp only [zero_mul, add_zero] at hP1
    exact absurd hP1 (by decide)
  let S := ((Finset.univ.filter fun Q : Fin 2 → ZMod 5 ↦ 0 < tiltWeightNat Q).image
    fun Q ↦ a * Q 0 + b * Q 1)
  have hSsub : S ⊆ {c₁, c₂, c₃} := by
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨Q, hQ, rfl⟩
    rw [mem_filter] at hQ
    have hmem : Q ∈ Function.support (stdProj tiltIndicator) := by
      rw [Function.mem_support, stdProj_tiltIndicator_eq_nat, Nat.cast_ne_zero]
      omega
    rw [← hφ_eq Q]
    rcases hc Q hmem with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have hScard : S.card ≤ 3 :=
    le_trans (card_le_card hSsub)
      (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
  have hge4 : 4 ≤ S.card := tiltWeightNat_not_three_lines (a, b) hab
  omega

/-- Non-degenerate joint-hypothesis witness for repaired Proposition 2.9 (`prop:klein`): there
exists an acceptable function $f \colon \mathbb{F}_5^3 \to \mathbb{R}$ whose standard projection
support is not covered by three parallel lines in $\mathbb{F}_5^2$. -/
theorem exists_isAcceptable_not_covered :
    ∃ f : (Fin 3 → ZMod 5) → ℝ,
      IsAcceptable f ∧
      ¬ CoveredByThreeParallelLines (Function.support (stdProj f)) :=
  ⟨tiltIndicator, tiltIndicator_isAcceptable,
    not_coveredByThreeParallelLines_stdProj_tiltIndicator⟩

end TiltedWitness

end Papers.arxiv_2604_02894
