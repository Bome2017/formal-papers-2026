module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Arbitrary and Weighted Inner Product Structures on `ℝⁿ` and the Evaluation Operator

This module constructs arbitrary inner product space structures on `ℝⁿ` (`Fin n → ℝ`) from an
`InnerProductSpace.Core ℝ (Fin n → ℝ)` via a one-field type synonym `InnerEuclideanSpace`,
specializes to positive coordinate weights (`weightedInnerCore`, `WeightedEuclideanSpace`, and
`stdInnerCore`) with explicit linear isometric equivalences to `EuclideanSpace ℝ (Fin n)`, and
defines the continuous linear evaluation operator `phiOp` induced by `n` continuous linear
functionals on a real normed linear space.

## Main declarations

- `Papers.arxiv_2609_11960.InnerEuclideanSpace`: one-field wrapper around `Fin n → ℝ` carrying the
  norm and inner product induced by `c : InnerProductSpace.Core ℝ (Fin n → ℝ)`, with canonical
  `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ`,
  and `CompleteSpace` instances, linear equivalence `linearEquivFinFun`, continuous linear
  equivalence `continuousLinearEquivFinFun`, and dimension formula `finrank_innerEuclideanSpace`.
- `Papers.arxiv_2609_11960.weightedInnerCore`, `Papers.arxiv_2609_11960.WeightedEuclideanSpace`:
  inner product core `∑ i, w i * u i * v i` for positive weights `w : Fin n → ℝ`, weighted inner
  and norm formulas (`weightedInner_apply`, `weightedNorm_sq_eq`, `weightedNorm_eq_sqrt`), and
  linear isometric equivalence `weightedEuclideanEquiv` to `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2609_11960.stdInnerCore`, `Papers.arxiv_2609_11960.stdEuclideanEquiv`: unit-weight
  specialization and its isometric identification with `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2609_11960.phiOp`: continuous linear operator `X →L[ℝ] InnerEuclideanSpace c`
  sending `f` to `⟨fun i ↦ φ i f⟩`, with `phiOp_def`, `ofCore_phiOp_apply`,
  `ker_phiOp_eq_iInf_ker`, `phiOp_surjective_iff`, and `isCompl_range_phiOp_orthogonal`.

## Source correspondence

Corresponds to `FDR.tex` (`\label{op}`, lines
257–258, 285–288, 291–298, 326–328):
- Arbitrary inner product structure on `ℝⁿ` (lines 291–293, 326–328):
  `Papers.arxiv_2609_11960.InnerEuclideanSpace`,
  `Papers.arxiv_2609_11960.InnerEuclideanSpace.linearEquivFinFun`,
  `Papers.arxiv_2609_11960.InnerEuclideanSpace.continuousLinearEquivFinFun`,
  `Papers.arxiv_2609_11960.InnerEuclideanSpace.finrank_innerEuclideanSpace`,
  `Papers.arxiv_2609_11960.isCompl_range_phiOp_orthogonal`.
- Weighted and standard inner products on `ℝⁿ` (`\label{ip-n}`, lines 294–298):
  `Papers.arxiv_2609_11960.weightedInnerCore`, `Papers.arxiv_2609_11960.WeightedEuclideanSpace`,
  `Papers.arxiv_2609_11960.weightedInner_apply`, `Papers.arxiv_2609_11960.weightedNorm_sq_eq`,
  `Papers.arxiv_2609_11960.weightedNorm_eq_sqrt`,
  `Papers.arxiv_2609_11960.weightedEuclideanEquiv`,
  `Papers.arxiv_2609_11960.stdInnerCore`, `Papers.arxiv_2609_11960.stdEuclideanEquiv`.
- Evaluation operator and surjectivity/kernel (`\label{op}`, lines 257–258, 285–288, 326–327):
  `Papers.arxiv_2609_11960.phiOp`, `Papers.arxiv_2609_11960.phiOp_def`,
  `Papers.arxiv_2609_11960.ofCore_phiOp_apply`, `Papers.arxiv_2609_11960.ker_phiOp_eq_iInf_ker`,
  `Papers.arxiv_2609_11960.phiOp_surjective_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_11960

section InnerEuclideanSpace

/-- One-field wrapper around `Fin n → ℝ` endowed with the normed and inner product structure
induced by an arbitrary `InnerProductSpace.Core ℝ (Fin n → ℝ)`. -/
@[ext]
structure InnerEuclideanSpace {n : ℕ} (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) where
  /-- Underlying coordinate vector in `Fin n → ℝ`. -/
  ofCore : Fin n → ℝ

namespace InnerEuclideanSpace

variable {n : ℕ} {c : InnerProductSpace.Core ℝ (Fin n → ℝ)}

/-- Constructor sending a tuple `x : Fin n → ℝ` into `InnerEuclideanSpace c`. -/
def toCore (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    InnerEuclideanSpace c :=
  ⟨x⟩

/-- Underlying equivalence between `InnerEuclideanSpace c` and `Fin n → ℝ`. -/
@[simps]
def equivFinFun (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerEuclideanSpace c ≃ (Fin n → ℝ) where
  toFun := ofCore
  invFun := toCore c
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma toCore_ofCore (u : InnerEuclideanSpace c) : toCore c u.ofCore = u := rfl

@[simp, grind =]
lemma ofCore_toCore (x : Fin n → ℝ) : (toCore c x).ofCore = x := rfl

/-- Additive commutative group structure on `InnerEuclideanSpace c`, inherited coordinatewise from
`Fin n → ℝ`. -/
instance instAddCommGroup : AddCommGroup (InnerEuclideanSpace c) :=
  fast_instance% (equivFinFun c).addCommGroup

/-- Inhabited instance on `InnerEuclideanSpace c`. -/
instance instInhabited : Inhabited (InnerEuclideanSpace c) := ⟨0⟩

@[simp, grind =]
lemma ofCore_zero : (0 : InnerEuclideanSpace c).ofCore = 0 := rfl

@[simp, grind =]
lemma ofCore_add (u v : InnerEuclideanSpace c) : (u + v).ofCore = u.ofCore + v.ofCore := rfl

@[simp, grind =]
lemma ofCore_sub (u v : InnerEuclideanSpace c) : (u - v).ofCore = u.ofCore - v.ofCore := rfl

@[simp, grind =]
lemma ofCore_neg (u : InnerEuclideanSpace c) : (-u).ofCore = -u.ofCore := rfl

@[simp]
lemma toCore_zero : toCore c (0 : Fin n → ℝ) = 0 := rfl

@[simp]
lemma toCore_add (x y : Fin n → ℝ) : toCore c (x + y) = toCore c x + toCore c y := rfl

@[simp]
lemma toCore_sub (x y : Fin n → ℝ) : toCore c (x - y) = toCore c x - toCore c y := rfl

@[simp]
lemma toCore_neg (x : Fin n → ℝ) : toCore c (-x) = -toCore c x := rfl

@[simp]
lemma ofCore_eq_zero {u : InnerEuclideanSpace c} : u.ofCore = 0 ↔ u = 0 :=
  (equivFinFun c).injective.eq_iff' rfl

@[simp]
lemma toCore_eq_zero {x : Fin n → ℝ} : toCore c x = 0 ↔ x = 0 :=
  (equivFinFun c).symm.injective.eq_iff' rfl

/-- Additive group equivalence between `InnerEuclideanSpace c` and `Fin n → ℝ`. -/
def addEquivFinFun (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerEuclideanSpace c ≃+ (Fin n → ℝ) where
  toFun := ofCore
  invFun := toCore c
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma ofCore_sum {ι : Type*} (s : Finset ι) (f : ι → InnerEuclideanSpace c) :
    (∑ i ∈ s, f i).ofCore = ∑ i ∈ s, (f i).ofCore :=
  map_sum (addEquivFinFun c) f s

@[simp]
lemma toCore_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    toCore c (∑ i ∈ s, f i) = ∑ i ∈ s, toCore c (f i) :=
  map_sum (addEquivFinFun c).symm f s

/-- Real vector space structure on `InnerEuclideanSpace c`, inherited coordinatewise from
`Fin n → ℝ`. -/
instance instModule : Module ℝ (InnerEuclideanSpace c) :=
  fast_instance% (addEquivFinFun c).module ℝ

@[simp, grind =]
lemma ofCore_smul (r : ℝ) (u : InnerEuclideanSpace c) : (r • u).ofCore = r • u.ofCore := rfl

@[simp]
lemma toCore_smul (r : ℝ) (x : Fin n → ℝ) : toCore c (r • x) = r • toCore c x := rfl

/-- Canonical `ℝ`-linear equivalence between `InnerEuclideanSpace c` and `Fin n → ℝ`. -/
def linearEquivFinFun (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerEuclideanSpace c ≃ₗ[ℝ] (Fin n → ℝ) where
  __ := addEquivFinFun c
  map_smul' _ _ := rfl

@[simp]
lemma linearEquivFinFun_apply (u : InnerEuclideanSpace c) : linearEquivFinFun c u = u.ofCore := rfl

@[simp]
lemma linearEquivFinFun_symm_apply (x : Fin n → ℝ) :
    (linearEquivFinFun c).symm x = toCore c x := rfl

/-- Transported `InnerProductSpace.Core` on `InnerEuclideanSpace c` from `c`. -/
@[instance_reducible]
def core (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerProductSpace.Core ℝ (InnerEuclideanSpace c) where
  inner u v := c.inner u.ofCore v.ofCore
  conj_inner_symm u v := c.conj_inner_symm u.ofCore v.ofCore
  re_inner_nonneg u := c.re_inner_nonneg u.ofCore
  add_left u v w := c.add_left u.ofCore v.ofCore w.ofCore
  smul_left u v r := c.smul_left u.ofCore v.ofCore r
  definite u hu := InnerEuclideanSpace.ext (c.definite u.ofCore hu)

/-- Normed additive commutative group structure on `InnerEuclideanSpace c` induced by `c`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (InnerEuclideanSpace c) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (InnerEuclideanSpace c) _ _ _ (core c)

/-- Real inner product space structure on `InnerEuclideanSpace c` induced by `c`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (InnerEuclideanSpace c) :=
  @InnerProductSpace.ofCore ℝ (InnerEuclideanSpace c) _ _ _ (core c).toCore

/-- Real inner product on `InnerEuclideanSpace c` evaluates `c.inner` on underlying coordinates. -/
@[grind =]
lemma inner_eq (u v : InnerEuclideanSpace c) : ⟪u, v⟫_ℝ = c.inner u.ofCore v.ofCore := rfl

/-- Squared norm on `InnerEuclideanSpace c` equals `c.inner u.ofCore u.ofCore`. -/
@[grind =]
lemma norm_sq_eq (u : InnerEuclideanSpace c) : ‖u‖ ^ 2 = c.inner u.ofCore u.ofCore :=
  InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) u

/-- Finite-dimensionality of `InnerEuclideanSpace c` over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (InnerEuclideanSpace c) :=
  Module.Finite.equiv (linearEquivFinFun c).symm

/-- Dimension formula `Module.finrank ℝ (InnerEuclideanSpace c) = n`. -/
@[simp]
theorem finrank_innerEuclideanSpace : Module.finrank ℝ (InnerEuclideanSpace c) = n := by
  rw [(linearEquivFinFun c).finrank_eq, Module.finrank_fin_fun]

/-- Canonical continuous `ℝ`-linear equivalence between `InnerEuclideanSpace c` and `Fin n → ℝ`. -/
def continuousLinearEquivFinFun (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerEuclideanSpace c ≃L[ℝ] (Fin n → ℝ) :=
  (linearEquivFinFun c).toContinuousLinearEquiv

@[simp]
lemma continuousLinearEquivFinFun_apply (u : InnerEuclideanSpace c) :
    continuousLinearEquivFinFun c u = u.ofCore := rfl

@[simp]
lemma continuousLinearEquivFinFun_symm_apply (x : Fin n → ℝ) :
    (continuousLinearEquivFinFun c).symm x = toCore c x := rfl

/-- Completeness of `InnerEuclideanSpace c` as a finite-dimensional real normed space. -/
instance instCompleteSpace : CompleteSpace (InnerEuclideanSpace c) := inferInstance

end InnerEuclideanSpace

end InnerEuclideanSpace

section Weighted

/-- The weighted inner product core on `Fin n → ℝ` induced by strictly positive coordinate weights
`w : Fin n → ℝ`, with `inner u v = ∑ i : Fin n, w i * u i * v i`. -/
@[instance_reducible]
def weightedInnerCore {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    InnerProductSpace.Core ℝ (Fin n → ℝ) where
  inner u v := ∑ i : Fin n, w i * u i * v i
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (hw i).le (mul_self_nonneg (u i))
  add_left u v z := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  definite u hu := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * u i * u i := fun i _ ↦ by
      rw [mul_assoc]
      exact mul_nonneg (hw i).le (mul_self_nonneg (u i))
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hu
    ext i
    have hi : w i * (u i * u i) = 0 := by
      have h := hu i (Finset.mem_univ i)
      linarith
    rcases mul_eq_zero.mp hi with hwi | huu
    · exact False.elim ((hw i).ne' hwi)
    · exact mul_self_eq_zero.mp huu

/-- The inner product space `ℝⁿ` equipped with the weighted inner product induced by positive
weights `w : Fin n → ℝ`. -/
abbrev WeightedEuclideanSpace {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) : Type :=
  InnerEuclideanSpace (weightedInnerCore hw)

/-- Coordinate sum formula for the inner field of `weightedInnerCore hw`. -/
lemma weightedInnerCore_inner {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (u v : Fin n → ℝ) :
    (weightedInnerCore hw).inner u v = ∑ i : Fin n, w i * u i * v i := rfl

/-- Coordinate sum formula for the weighted inner product on `WeightedEuclideanSpace hw`. -/
@[simp, grind =]
lemma weightedInner_apply {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u v : WeightedEuclideanSpace hw) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, w i * u.ofCore i * v.ofCore i := rfl

/-- Coordinate sum formula for the squared norm on `WeightedEuclideanSpace hw`. -/
@[simp, grind =]
lemma weightedNorm_sq_eq {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u : WeightedEuclideanSpace hw) :
    ‖u‖ ^ 2 = ∑ i : Fin n, w i * (u.ofCore i) ^ 2 := by
  rw [InnerEuclideanSpace.norm_sq_eq, weightedInnerCore_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Square-root formula for the norm on `WeightedEuclideanSpace hw`. -/
@[grind =]
lemma weightedNorm_eq_sqrt {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u : WeightedEuclideanSpace hw) :
    ‖u‖ = Real.sqrt (∑ i : Fin n, w i * |u.ofCore i| ^ 2) := by
  have hsq : ‖u‖ ^ 2 = ∑ i : Fin n, w i * |u.ofCore i| ^ 2 := by
    rw [weightedNorm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg u)]

/-- Linear isometric equivalence identifying `WeightedEuclideanSpace hw` with
`EuclideanSpace ℝ (Fin n)` via coordinatewise scaling by `√(w i)`. -/
def weightedEuclideanEquiv {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    WeightedEuclideanSpace hw ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) * u.ofCore i)
  invFun v := InnerEuclideanSpace.toCore (weightedInnerCore hw)
    (fun i ↦ (Real.sqrt (w i))⁻¹ * v i)
  left_inv u := by
    ext i
    have hsqrt : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    simp [inv_mul_cancel_left₀ hsqrt]
  right_inv v := by
    ext i
    have hsqrt : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
    simp [mul_inv_cancel_left₀ hsqrt]
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' r u := by
    ext i
    simp only [RingHom.id_apply, InnerEuclideanSpace.ofCore_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.smul_apply]
    ring
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      weightedNorm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Real.sqrt (w i) * u.ofCore i) ^ 2 = w i * (u.ofCore i) ^ 2
    rw [mul_pow, Real.sq_sqrt (hw i).le]

@[simp]
lemma weightedEuclideanEquiv_apply {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u : WeightedEuclideanSpace hw) (i : Fin n) :
    weightedEuclideanEquiv hw u i = Real.sqrt (w i) * u.ofCore i := rfl

@[simp]
lemma weightedEuclideanEquiv_symm_apply {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (v : EuclideanSpace ℝ (Fin n)) :
    (weightedEuclideanEquiv hw).symm v =
      InnerEuclideanSpace.toCore (weightedInnerCore hw) (fun i ↦ (Real.sqrt (w i))⁻¹ * v i) := rfl

/-- The standard Euclidean inner product core on `Fin n → ℝ`, obtained from unit weights. -/
@[instance_reducible]
def stdInnerCore (n : ℕ) : InnerProductSpace.Core ℝ (Fin n → ℝ) :=
  weightedInnerCore (w := fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)

/-- Definitional unfolding lemma for `stdInnerCore`. -/
lemma stdInnerCore_def (n : ℕ) :
    stdInnerCore n =
      weightedInnerCore (w := fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) := rfl

/-- Coordinate sum formula for the standard inner product on
`InnerEuclideanSpace (stdInnerCore n)`. -/
@[simp, grind =]
lemma stdInner_apply {n : ℕ} (u v : InnerEuclideanSpace (stdInnerCore n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u.ofCore i * v.ofCore i := by
  calc
    ⟪u, v⟫_ℝ = (stdInnerCore n).inner u.ofCore v.ofCore := InnerEuclideanSpace.inner_eq u v
    _ = ∑ i : Fin n, (1 : ℝ) * u.ofCore i * v.ofCore i := rfl
    _ = ∑ i : Fin n, u.ofCore i * v.ofCore i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Coordinate sum formula for the squared standard norm on
`InnerEuclideanSpace (stdInnerCore n)`. -/
@[simp, grind =]
lemma stdNorm_sq_eq {n : ℕ} (u : InnerEuclideanSpace (stdInnerCore n)) :
    ‖u‖ ^ 2 = ∑ i : Fin n, (u.ofCore i) ^ 2 := by
  calc
    ‖u‖ ^ 2 = (stdInnerCore n).inner u.ofCore u.ofCore := InnerEuclideanSpace.norm_sq_eq u
    _ = ∑ i : Fin n, (1 : ℝ) * u.ofCore i * u.ofCore i := rfl
    _ = ∑ i : Fin n, (u.ofCore i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Linear isometric equivalence between `InnerEuclideanSpace (stdInnerCore n)` and
`EuclideanSpace ℝ (Fin n)`. -/
def stdEuclideanEquiv (n : ℕ) :
    InnerEuclideanSpace (stdInnerCore n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 u.ofCore
  invFun v := InnerEuclideanSpace.toCore (stdInnerCore n) v.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, stdNorm_sq_eq]
    rfl

@[simp]
lemma stdEuclideanEquiv_apply {n : ℕ} (v : InnerEuclideanSpace (stdInnerCore n)) (i : Fin n) :
    stdEuclideanEquiv n v i = v.ofCore i := rfl

@[simp]
lemma stdEuclideanEquiv_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (stdEuclideanEquiv n).symm v = InnerEuclideanSpace.toCore (stdInnerCore n) v.ofLp := rfl

end Weighted

section PhiOp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- The continuous linear evaluation operator `Φ : X →L[ℝ] InnerEuclideanSpace c` associated to
continuous linear functionals `φ₁, …, φₙ ∈ X*`, sending `f` to `(φ₁ f, …, φₙ f)`. -/
def phiOp (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    X →L[ℝ] InnerEuclideanSpace c :=
  (InnerEuclideanSpace.continuousLinearEquivFinFun c).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi φ)

/-- Definitional formula for `phiOp` as the composition of `ContinuousLinearMap.pi φ` with the
inverse coordinate equivalence `(continuousLinearEquivFinFun c).symm`. -/
lemma phiOp_def (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    phiOp φ c =
      (InnerEuclideanSpace.continuousLinearEquivFinFun c).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi φ) := rfl

/-- Pointwise action of `phiOp φ c` on `f : X`. -/
lemma phiOp_apply (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (f : X) :
    phiOp φ c f = InnerEuclideanSpace.toCore c (fun i ↦ φ i f) := rfl

/-- Coordinate evaluation of `phiOp φ c f`. -/
@[simp, grind =]
lemma ofCore_phiOp_apply (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (i : Fin n) :
    (phiOp φ c f).ofCore i = φ i f := rfl

/-- The kernel of `phiOp φ c` equals the intersection of the kernels of the functionals `φ i`. -/
theorem ker_phiOp_eq_iInf_ker (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) =
      ⨅ i : Fin n, LinearMap.ker (φ i : X →ₗ[ℝ] ℝ) := by
  ext f
  simp [LinearMap.mem_ker, Submodule.mem_iInf, InnerEuclideanSpace.ext_iff, funext_iff, phiOp_apply]

/-- The evaluation operator `phiOp φ c` is surjective if and only if the functionals
`φ₁, …, φₙ ∈ X*` are linearly independent over `ℝ`. -/
theorem phiOp_surjective_iff (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    Function.Surjective (phiOp φ c) ↔ LinearIndependent ℝ φ := by
  let L : X →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i ↦ (φ i : X →ₗ[ℝ] ℝ)
  have hsurj : Function.Surjective (phiOp φ c) ↔ Function.Surjective L := by
    constructor
    · intro h y
      obtain ⟨f, hf⟩ := h (InnerEuclideanSpace.toCore c y)
      refine ⟨f, ?_⟩
      ext i
      simpa [L] using congrFun (congrArg InnerEuclideanSpace.ofCore hf) i
    · intro h u
      obtain ⟨f, hf⟩ := h u.ofCore
      refine ⟨f, ?_⟩
      ext i
      exact congrFun hf i
  have hspan :
      Function.Surjective L ↔ Submodule.span ℝ (Set.range (flip fun i f ↦ φ i f)) = ⊤ := by
    rw [← LinearMap.range_eq_top]
    have hrange :
        (Set.range (flip fun i (f : X) ↦ φ i f)) = (LinearMap.range L : Set (Fin n → ℝ)) := rfl
    rw [hrange, Submodule.span_eq]
  have hlin : LinearIndependent ℝ φ ↔ LinearIndependent ℝ (fun i (f : X) ↦ φ i f) := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h g hg
      apply h g
      ext f
      simpa using congrFun hg f
    · intro h g hg
      apply h g
      ext f
      simpa [FunLike.coe_sum, FunLike.coe_smul] using DFunLike.congr_fun hg f
  rw [hsurj, hspan, span_flip_eq_top_iff_linearIndependent, hlin]

/-- Orthogonal complement decomposition `InnerEuclideanSpace c = R(Φ) ⊕ R(Φ)⊥` for the range
of `phiOp φ c`. -/
theorem isCompl_range_phiOp_orthogonal (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    IsCompl (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))
      (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ :=
  Submodule.isCompl_orthogonal _

end PhiOp

end Papers.arxiv_2609_11960
