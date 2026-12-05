module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Cochains, Harmonic Projections, CIRCOL Algorithm, and Diffusion Comparison

Formalizes the discrete, matroid, and Hodge-Laplacian components of *Selecting Interpretable
Circular Coordinates from Data* (Grande and Meila) under standard Lean axioms: (1) short angular
difference unwrapping on `AddCircle (1 : ℝ)` and triangle defect integrality; (2) weighted cochain
inner product `M = diag(w)`, discrete harmonic representatives, Gram matrix `Q = Aᵀ M A`,
orthogonal projection `P = Q⁻¹ Aᵀ M G`, Pythagorean energy decomposition, and scale invariance;
(3) finite matroids, Edmonds' greedy theorem, the projection vector matroid, and CIRCOL optimality
with a concrete non-vacuity example; (4) `L₀ → L₁` exact eigenvector transfer and path telescoping.
-/

public section

namespace Papers.arxiv_2607_08230

open Matrix BigOperators

/-! ## Part 1: Short Angular Difference Unwrapping -/

private noncomputable def shortAngularLiftFun (r : ℝ) : ℝ := r - (⌈r - (1 / 2 : ℝ)⌉ : ℝ)

private lemma shortAngularLiftFun_periodic (x y : ℝ)
    (h : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) x y) :
    shortAngularLiftFun x = shortAngularLiftFun y := by
  rw [QuotientAddGroup.leftRel_apply] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hxy : y = x + (k : ℝ) := by
    have : -x + y = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
    linarith
  subst hxy; dsimp [shortAngularLiftFun]
  rw [show x + (k : ℝ) - (1 / 2 : ℝ) = (x - (1 / 2 : ℝ)) + (k : ℝ) by ring,
    Int.ceil_add_intCast, Int.cast_add]; ring

/-- The unique representative in `(-1/2, 1/2]` of an element of `AddCircle (1 : ℝ)`. -/
noncomputable def shortAngularLift (u : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' u shortAngularLiftFun shortAngularLiftFun_periodic
/-- Explicit evaluation of `shortAngularLift` on a coerced real number. -/
@[simp] theorem shortAngularLift_coe (r : ℝ) :
    shortAngularLift (r : AddCircle (1 : ℝ)) = r - (⌈r - (1 / 2 : ℝ)⌉ : ℝ) := by rfl
/-- `shortAngularLift u` lies in the half-open interval `(-1/2, 1/2]`. -/
theorem shortAngularLift_mem_Ioc (u : AddCircle (1 : ℝ)) :
    shortAngularLift u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
  Quotient.inductionOn' u fun r ↦ by
    change r - (⌈r - (1 / 2 : ℝ)⌉ : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    exact ⟨by linarith [Int.ceil_lt_add_one (r - (1 / 2 : ℝ))],
      by linarith [Int.le_ceil (r - (1 / 2 : ℝ))]⟩
/-- Coercing `shortAngularLift u` back into `AddCircle (1 : ℝ)` recovers `u`. -/
@[simp] theorem coe_shortAngularLift (u : AddCircle (1 : ℝ)) :
    (shortAngularLift u : AddCircle (1 : ℝ)) = u := by
  refine Quotient.inductionOn' u fun r ↦ ?_
  change (((r - (⌈r - (1 / 2 : ℝ)⌉ : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.mpr
    ⟨⌈r - (1 / 2 : ℝ)⌉, by simp only [zsmul_eq_mul, mul_one]; ring⟩
/-- `shortAngularLift` is the identity on `(-1/2, 1/2]`. -/
theorem shortAngularLift_coe_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    shortAngularLift (r : AddCircle (1 : ℝ)) = r := by
  have hceil : ⌈r - (1 / 2 : ℝ)⌉ = 0 := by
    rw [Int.ceil_eq_iff]; simp only [Int.cast_zero]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [shortAngularLift_coe, hceil]; simp
/-- The short angular lift of `0 : AddCircle (1 : ℝ)` is `0`. -/
@[simp] theorem shortAngularLift_zero : shortAngularLift (0 : AddCircle (1 : ℝ)) = 0 := by
  simpa using shortAngularLift_coe_of_mem_Ioc (r := 0) ⟨by norm_num, by norm_num⟩
/-- Existence and uniqueness of the lift in `(-1/2, 1/2]` for any element of `AddCircle (1 : ℝ)`. -/
theorem existsUnique_shortAngularLift (u : AddCircle (1 : ℝ)) :
    ∃! r : ℝ, r ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ (r : AddCircle (1 : ℝ)) = u :=
  ⟨shortAngularLift u, ⟨shortAngularLift_mem_Ioc u, coe_shortAngularLift u⟩,
    fun _ ⟨hr, hcoe⟩ ↦ by rw [← hcoe, shortAngularLift_coe_of_mem_Ioc hr]⟩

section Unwrapping
variable {V : Type*} (g : V → AddCircle (1 : ℝ))

/-- Edgewise short angular difference `ω(g)(x, y) ∈ (-1/2, 1/2]` with `ω(g)(x, y) ≡ g y - g x`. -/
noncomputable def shortAngularDiff (e : V × V) : ℝ := shortAngularLift (g e.2 - g e.1)
/-- Pointwise evaluation of `shortAngularDiff`. -/
@[simp] theorem shortAngularDiff_apply (e : V × V) :
    shortAngularDiff g e = shortAngularLift (g e.2 - g e.1) := by rfl
/-- Every short angular difference lies in `(-1/2, 1/2]`. -/
theorem shortAngularDiff_mem_Ioc (e : V × V) :
    shortAngularDiff g e ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := shortAngularLift_mem_Ioc _
/-- Coercing `shortAngularDiff g (x, y)` to `AddCircle (1 : ℝ)` gives `g y - g x`. -/
theorem coe_shortAngularDiff (x y : V) :
    (shortAngularDiff g (x, y) : AddCircle (1 : ℝ)) = g y - g x := coe_shortAngularLift _

/-- Real triangle defect of `shortAngularDiff g` on an oriented triangle `(x, y, z)`. -/
noncomputable def triangleDefect (x y z : V) : ℝ :=
  shortAngularDiff g (x, y) + shortAngularDiff g (y, z) - shortAngularDiff g (x, z)
/-- Pointwise evaluation of `triangleDefect`. -/
@[simp] theorem triangleDefect_apply (x y z : V) : triangleDefect g x y z =
    shortAngularDiff g (x, y) + shortAngularDiff g (y, z) - shortAngularDiff g (x, z) := by rfl
/-- The triangle defect of `shortAngularDiff g` vanishes modulo `ℤ`. -/
theorem coe_triangleDefect_eq_zero (x y z : V) :
    (triangleDefect g x y z : AddCircle (1 : ℝ)) = 0 := by
  rw [triangleDefect_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
    coe_shortAngularDiff, coe_shortAngularDiff, coe_shortAngularDiff]; abel
/-- Every triangle defect of `shortAngularDiff g` is an integer. -/
theorem exists_int_triangleDefect (x y z : V) : ∃ k : ℤ, triangleDefect g x y z = (k : ℝ) := by
  have h := coe_triangleDefect_eq_zero g x y z; rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
/-- Any triangle defect of magnitude strictly less than `1` vanishes identically. -/
theorem triangleDefect_eq_zero_of_abs_lt_one {x y z : V} (hlt : |triangleDefect g x y z| < 1) :
    triangleDefect g x y z = 0 := by
  obtain ⟨k, hk⟩ := exists_int_triangleDefect g x y z; rw [hk] at hlt ⊢
  have h1 : k < 1 := by exact_mod_cast (abs_lt.mp hlt).2
  have h2 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hlt).1
  simp [show k = 0 by omega]

/-- When `B₂ᵀ` acts on `1`-cochains as the signed triangle boundary, `B₂ᵀ *ᵥ ω(g)` is
integer-valued and vanishes iff every triangle defect vanishes. -/
theorem coboundary_shortAngularDiff_eq_zero_iff {E₁ E₂ : Type*} [Fintype E₁]
    (edgeVerts : E₁ → V × V) (triVerts : E₂ → V × V × V) (e₁ e₂ e₃ : E₂ → E₁) (B₂ : Matrix E₁ E₂ ℝ)
    (he₁ : ∀ t, edgeVerts (e₁ t) = ((triVerts t).1, (triVerts t).2.1))
    (he₂ : ∀ t, edgeVerts (e₂ t) = ((triVerts t).2.1, (triVerts t).2.2))
    (he₃ : ∀ t, edgeVerts (e₃ t) = ((triVerts t).1, (triVerts t).2.2))
    (hB₂ : ∀ (c : E₁ → ℝ) (t : E₂), (B₂ᵀ.mulVec c) t = c (e₁ t) + c (e₂ t) - c (e₃ t)) :
    (∀ t : E₂, ∃ k : ℤ, (B₂ᵀ.mulVec (fun e ↦ shortAngularDiff g (edgeVerts e))) t = (k : ℝ)) ∧
    (B₂ᵀ.mulVec (fun e ↦ shortAngularDiff g (edgeVerts e)) = 0 ↔
      ∀ t : E₂, triangleDefect g (triVerts t).1 (triVerts t).2.1 (triVerts t).2.2 = 0) := by
  have hval : ∀ t, (B₂ᵀ.mulVec (fun e ↦ shortAngularDiff g (edgeVerts e))) t =
      triangleDefect g (triVerts t).1 (triVerts t).2.1 (triVerts t).2.2 := fun t ↦ by
    rw [hB₂, he₁, he₂, he₃, triangleDefect_apply]
  exact ⟨fun t ↦ hval t ▸ exists_int_triangleDefect g _ _ _,
    ⟨fun h t ↦ by rw [← hval t, h]; rfl, fun h ↦ by ext t; rw [hval t, h t]; rfl⟩⟩

end Unwrapping

/-! ## Part 2: Weighted Cochain Inner Product, Discrete Harmonic Representatives, and Projections -/

section CochainInner
variable {V E₁ : Type*}

/-- The diagonal cochain weight matrix `M = diag(w)`. -/
def cochainWeightMatrix [DecidableEq E₁] (w : E₁ → ℝ) : Matrix E₁ E₁ ℝ := Matrix.diagonal w
/-- Definitional expansion of `cochainWeightMatrix`. -/
theorem cochainWeightMatrix_def [DecidableEq E₁] (w : E₁ → ℝ) :
    cochainWeightMatrix w = Matrix.diagonal w := by rfl
/-- Entrywise evaluation of `cochainWeightMatrix`. -/
@[simp] theorem cochainWeightMatrix_apply [DecidableEq E₁] (w : E₁ → ℝ) (e₁ e₂ : E₁) :
    cochainWeightMatrix w e₁ e₂ = if e₁ = e₂ then w e₁ else 0 := Matrix.diagonal_apply w e₁ e₂

/-- The weighted `1`-cochain inner product `⟨c, c'⟩_M = ∑ e, w e * c e * c' e`. -/
def cochainInner [Fintype E₁] (w : E₁ → ℝ) (c c' : E₁ → ℝ) : ℝ := ∑ e : E₁, w e * c e * c' e
/-- Pointwise evaluation of `cochainInner`. -/
@[simp] theorem cochainInner_apply [Fintype E₁] (w : E₁ → ℝ) (c c' : E₁ → ℝ) :
    cochainInner w c c' = ∑ e : E₁, w e * c e * c' e := by rfl

/-- The squared weighted cochain norm `‖c‖_M² = ⟨c, c⟩_M`. -/
def cochainNormSq [Fintype E₁] (w : E₁ → ℝ) (c : E₁ → ℝ) : ℝ := cochainInner w c c
/-- Pointwise evaluation of `cochainNormSq`. -/
@[simp] theorem cochainNormSq_apply [Fintype E₁] (w : E₁ → ℝ) (c : E₁ → ℝ) :
    cochainNormSq w c = ∑ e : E₁, w e * c e * c e := by rfl

/-- Symmetry of `cochainInner`. -/
theorem cochainInner_symm [Fintype E₁] (w c c' : E₁ → ℝ) :
    cochainInner w c c' = cochainInner w c' c := Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quadratic expansion of `cochainNormSq w (c + d)`. -/
theorem cochainNormSq_add [Fintype E₁] (w c d : E₁ → ℝ) :
    cochainNormSq w (c + d) = cochainNormSq w c + 2 * cochainInner w c d + cochainNormSq w d := by
  simp only [cochainNormSq_apply, cochainInner_apply, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Matrix-vector form of the weighted cochain inner product: `⟨c, c'⟩_M = cᵀ M c'`. -/
theorem cochainInner_eq_dotProduct_mulVec [Fintype E₁] [DecidableEq E₁] (w c c' : E₁ → ℝ) :
    cochainInner w c c' = dotProduct c ((cochainWeightMatrix w).mulVec c') := by
  simp only [cochainInner_apply, cochainWeightMatrix_def, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Positive edge weights make `cochainWeightMatrix w` positive definite. -/
theorem cochainWeightMatrix_posDef [DecidableEq E₁] {w : E₁ → ℝ} (hw : ∀ e, 0 < w e) :
    (cochainWeightMatrix w).PosDef := Matrix.posDef_diagonal_iff.mpr hw
/-- Nonnegative edge weights make `cochainNormSq w` nonnegative. -/
theorem cochainNormSq_nonneg [Fintype E₁] {w : E₁ → ℝ} (hw : ∀ e, 0 ≤ w e) (c : E₁ → ℝ) :
    0 ≤ cochainNormSq w c := Finset.sum_nonneg fun e _ ↦ by
  rw [show w e * c e * c e = w e * (c e * c e) by ring]; exact mul_nonneg (hw e) (mul_self_nonneg _)
/-- Positive edge weights make `cochainNormSq w c = 0` iff `c = 0`. -/
theorem cochainNormSq_eq_zero_iff [Fintype E₁] {w : E₁ → ℝ} (hw : ∀ e, 0 < w e) (c : E₁ → ℝ) :
    cochainNormSq w c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
    rw [show w e * c e * c e = w e * (c e * c e) by ring]
    exact mul_nonneg (hw e).le (mul_self_nonneg _)).mp h
  ext e; have hm : w e * (c e * c e) = 0 := by linarith [ht e (Finset.mem_univ e)]
  exact (mul_eq_zero.mp hm).elim (fun h0 ↦ absurd h0 (ne_of_gt (hw e))) mul_self_eq_zero.mp

private lemma cochainWeightMatrix_scale [DecidableEq E₁] (lam : ℝ) (w : E₁ → ℝ) :
    cochainWeightMatrix (fun e ↦ lam * w e) = lam • cochainWeightMatrix w := by
  ext e₁ e₂; by_cases h : e₁ = e₂ <;> simp [h]
/-- Scaling edge weights by `lam` scales `cochainNormSq` by `lam`. -/
theorem cochainNormSq_scale [Fintype E₁] (lam : ℝ) (w c : E₁ → ℝ) :
    cochainNormSq (fun e ↦ lam * w e) c = lam * cochainNormSq w c := by
  simp only [cochainNormSq_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Adjointness of `B₁ᵀ` and `B₁` with respect to the `M`-weighted inner product. -/
theorem cochainInner_transpose_mulVec [Fintype V] [Fintype E₁] [DecidableEq E₁]
    (w : E₁ → ℝ) (B₁ : Matrix V E₁ ℝ) (c : E₁ → ℝ) (g : V → ℝ) :
    cochainInner w c (B₁ᵀ.mulVec g) =
      dotProduct g (B₁.mulVec ((cochainWeightMatrix w).mulVec c)) := by
  rw [cochainInner_symm, cochainInner_eq_dotProduct_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Variational characterization of discrete harmonic representatives: within `β + im B₁ᵀ`,
`α = β + B₁ᵀ *ᵥ f` satisfies `B₁ *ᵥ (M *ᵥ α) = 0` iff it minimizes `cochainNormSq w`. -/
theorem isDiscreteHarmonic_iff_isMinOn [Fintype V] [Fintype E₁] [DecidableEq E₁]
    {w : E₁ → ℝ} (hw : ∀ e, 0 < w e) (B₁ : Matrix V E₁ ℝ) (β : E₁ → ℝ) (f : V → ℝ)
    {α : E₁ → ℝ} (hα : α = β + B₁ᵀ.mulVec f) :
    B₁.mulVec ((cochainWeightMatrix w).mulVec α) = 0 ↔
      ∀ f' : V → ℝ, cochainNormSq w α ≤ cochainNormSq w (β + B₁ᵀ.mulVec f') := by
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦ (hw e).le
  refine ⟨fun hharm f' ↦ ?_, fun hmin ↦ ?_⟩
  · rw [show β + B₁ᵀ.mulVec f' = α + B₁ᵀ.mulVec (f' - f) by rw [hα, Matrix.mulVec_sub]; abel,
      cochainNormSq_add, cochainInner_transpose_mulVec, hharm, dotProduct_zero]
    linarith [cochainNormSq_nonneg hw0 (B₁ᵀ.mulVec (f' - f))]
  · set v := B₁.mulVec ((cochainWeightMatrix w).mulVec α); by_contra hv
    obtain ⟨x₀, hx₀⟩ : ∃ x : V, v x ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    have ha : 0 < dotProduct v v := lt_of_lt_of_le (mul_self_pos.mpr hx₀)
      (Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (v x)) (Finset.mem_univ x₀))
    set a := dotProduct v v; set b := cochainNormSq w (B₁ᵀ.mulVec v); set t := -a / (b + 1)
    have hb : 0 ≤ b := cochainNormSq_nonneg hw0 _; have hb1 : (0 : ℝ) < b + 1 := by linarith
    have hstep := hmin (f + t • v)
    have hlin : cochainInner w α (t • B₁ᵀ.mulVec v) = t * a := by
      rw [show a = cochainInner w α (B₁ᵀ.mulVec v) from
        (cochainInner_transpose_mulVec w B₁ α v).symm]
      simp only [cochainInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsq : cochainNormSq w (t • B₁ᵀ.mulVec v) = t ^ 2 * b := by
      simp only [cochainNormSq_apply, Pi.smul_apply, smul_eq_mul, b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show β + B₁ᵀ.mulVec (f + t • v) = α + t • B₁ᵀ.mulVec v by
      rw [hα, Matrix.mulVec_add, Matrix.mulVec_smul]; abel, cochainNormSq_add, hlin, hsq] at hstep
    have hcalc : 2 * (t * a) + t ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      dsimp [t]; field_simp [ne_of_gt hb1]; ring
    linarith [hcalc ▸ div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos ha) (by linarith))) (sq_pos_of_pos hb1)]

private noncomputable def sqrtWeightMap (w : E₁ → ℝ) : (E₁ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E₁ where
  toFun c := WithLp.toLp 2 (fun e ↦ Real.sqrt (w e) * c e)
  map_add' _ _ := by ext e; simp [mul_add]
  map_smul' _ _ := by ext e; simp [mul_left_comm]

private lemma inner_sqrtWeightMap [Fintype E₁] {w : E₁ → ℝ} (hw : ∀ e, 0 ≤ w e) (c c' : E₁ → ℝ) :
    @inner ℝ (EuclideanSpace ℝ E₁) _ (sqrtWeightMap w c) (sqrtWeightMap w c') =
      cochainInner w c c' := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, cochainInner_apply]
  simp only [dotProduct, sqrtWeightMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [show Real.sqrt (w e) * c' e * (Real.sqrt (w e) * c e) =
      (Real.sqrt (w e) * Real.sqrt (w e)) * c e * c' e by ring, Real.mul_self_sqrt (hw e)]

/-- Existence and uniqueness of the discrete harmonic representative in `β + im B₁ᵀ`. -/
theorem existsUnique_discreteHarmonic [Fintype V] [Fintype E₁] [DecidableEq E₁]
    {w : E₁ → ℝ} (hw : ∀ e, 0 < w e) (B₁ : Matrix V E₁ ℝ) (β : E₁ → ℝ) :
    ∃! α : E₁ → ℝ, (∃ f : V → ℝ, α = β + B₁ᵀ.mulVec f) ∧
      B₁.mulVec ((cochainWeightMatrix w).mulVec α) = 0 := by
  classical
  let T := sqrtWeightMap w
  let U : Submodule ℝ (EuclideanSpace ℝ E₁) := LinearMap.range (T.comp B₁ᵀ.mulVecLin)
  obtain ⟨y, ⟨g, hg⟩, z, hz, hdec⟩ := U.exists_add_mem_mem_orthogonal (T β)
  have hz_eq : T (β + B₁ᵀ.mulVec (-g)) = z := by
    rw [map_add, Matrix.mulVec_neg, map_neg]; change T β + -(T.comp B₁ᵀ.mulVecLin g) = z
    rw [hg, hdec]; abel
  have hharm0 : B₁.mulVec ((cochainWeightMatrix w).mulVec (β + B₁ᵀ.mulVec (-g))) = 0 := by
    ext x
    have hinner : cochainInner w (β + B₁ᵀ.mulVec (-g)) (B₁ᵀ.mulVec (Pi.single x (1 : ℝ))) = 0 := by
      rw [← inner_sqrtWeightMap (fun e ↦ (hw e).le), hz_eq, real_inner_comm]
      exact (Submodule.mem_orthogonal U z).mp hz _ ⟨Pi.single x (1 : ℝ), rfl⟩
    rw [cochainInner_transpose_mulVec] at hinner; simpa [dotProduct, Pi.single_apply] using hinner
  refine ⟨β + B₁ᵀ.mulVec (-g), ⟨⟨-g, rfl⟩, hharm0⟩, fun α' ⟨⟨f', hf'⟩, hharm'⟩ ↦ ?_⟩
  subst hf'; set δ := (β + B₁ᵀ.mulVec f') - (β + B₁ᵀ.mulVec (-g))
  have hnorm0 : cochainNormSq w δ = 0 := by
    rw [show cochainNormSq w δ = cochainInner w δ (B₁ᵀ.mulVec (f' - (-g))) by
      rw [Matrix.mulVec_sub]; change cochainInner w δ δ = _; congr 1; dsimp [δ]; abel,
      cochainInner_transpose_mulVec]
    dsimp [δ]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hharm', hharm0, sub_self, dotProduct_zero]
  exact sub_eq_zero.mp ((cochainNormSq_eq_zero_iff hw δ).mp hnorm0)
/-- Existence and uniqueness of the minimum-energy representative in `β + im B₁ᵀ`. -/
theorem existsUnique_discreteHarmonic_min [Fintype V] [Fintype E₁]
    {w : E₁ → ℝ} (hw : ∀ e, 0 < w e) (B₁ : Matrix V E₁ ℝ) (β : E₁ → ℝ) :
    ∃! α : E₁ → ℝ, (∃ f : V → ℝ, α = β + B₁ᵀ.mulVec f) ∧
      ∀ f' : V → ℝ, cochainNormSq w α ≤ cochainNormSq w (β + B₁ᵀ.mulVec f') := by
  classical
  obtain ⟨α, ⟨⟨f, hf⟩, hharm⟩, huniq⟩ := existsUnique_discreteHarmonic hw B₁ β
  exact ⟨α, ⟨⟨f, hf⟩, (isDiscreteHarmonic_iff_isMinOn hw B₁ β f hf).mp hharm⟩,
    fun α' ⟨⟨f', hf'⟩, hmin'⟩ ↦
      huniq α' ⟨⟨f', hf'⟩, (isDiscreteHarmonic_iff_isMinOn hw B₁ β f' hf').mpr hmin'⟩⟩
end CochainInner

section GramAndProj
variable {E₁ : Type*} [Fintype E₁] [DecidableEq E₁] {k J : ℕ}
/-- The Gram matrix `Q = Aᵀ M A` of discrete harmonic representatives. -/
def discreteGram (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Aᵀ * cochainWeightMatrix w * A
/-- Definitional expansion of `discreteGram`. -/
theorem discreteGram_def (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) :
    discreteGram w A = Aᵀ * cochainWeightMatrix w * A := by rfl
/-- Entrywise Gram identity: `Q_{ij} = ⟨α_i, α_j⟩_M`. -/
theorem discreteGram_apply (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) (i j : Fin k) :
    discreteGram w A i j = cochainInner w (A.col i) (A.col j) := by
  rw [discreteGram_def, Matrix.mul_assoc, Matrix.mul_apply, cochainInner_eq_dotProduct_mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [Matrix.transpose_apply, Matrix.col_apply, cochainWeightMatrix_def, Matrix.diagonal_mul,
      Matrix.mulVec_diagonal, Matrix.col_apply]
/-- Quadratic form of `discreteGram w A`: `pᵀ Q p = ‖A *ᵥ p‖_M²`. -/
theorem dotProduct_discreteGram_mulVec (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) (p : Fin k → ℝ) :
    dotProduct p ((discreteGram w A).mulVec p) = cochainNormSq w (A.mulVec p) := by
  rw [discreteGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← cochainInner_eq_dotProduct_mulVec]; rfl
/-- The discrete harmonic projection matrix `P = Q⁻¹ Aᵀ M G ∈ ℝ^{k × J}`. -/
noncomputable def discreteProjMatrix (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ)
    (G : Matrix E₁ (Fin J) ℝ) : Matrix (Fin k) (Fin J) ℝ :=
  (discreteGram w A)⁻¹ * Aᵀ * cochainWeightMatrix w * G
/-- Definitional expansion of `discreteProjMatrix`. -/
theorem discreteProjMatrix_def (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) (G : Matrix E₁ (Fin J) ℝ) :
    discreteProjMatrix w A G = (discreteGram w A)⁻¹ * Aᵀ * cochainWeightMatrix w * G := by rfl
private lemma col_mul_eq_mulVec {m n p : Type*} [Fintype n] (X : Matrix m n ℝ)
    (Y : Matrix n p ℝ) (j : p) : (X * Y).col j = X.mulVec (Y.col j) := by
  ext i; simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Column formula `p_j = Q⁻¹ Aᵀ M ω(g_j)` for the projection matrix `P`. -/
theorem discreteProjMatrix_col (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) (G : Matrix E₁ (Fin J) ℝ)
    (j : Fin J) :
    (discreteProjMatrix w A G).col j =
      (discreteGram w A)⁻¹.mulVec (Aᵀ.mulVec ((cochainWeightMatrix w).mulVec (G.col j))) := by
  rw [discreteProjMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc, col_mul_eq_mulVec,
    col_mul_eq_mulVec, col_mul_eq_mulVec]
/-- Scaling edge weights by `lam` scales `discreteGram` by `lam`. -/
theorem discreteGram_scale (lam : ℝ) (w : E₁ → ℝ) (A : Matrix E₁ (Fin k) ℝ) :
    discreteGram (fun e ↦ lam * w e) A = lam • discreteGram w A := by
  rw [discreteGram_def, cochainWeightMatrix_scale, Matrix.mul_smul, Matrix.smul_mul,
    ← discreteGram_def]

section PosDefGram
variable {w : E₁ → ℝ} {A : Matrix E₁ (Fin k) ℝ} (G : Matrix E₁ (Fin J) ℝ)
variable (hw : ∀ e, 0 < w e) (hA : LinearIndependent ℝ (fun i ↦ A.col i))
include hw hA

/-- Positive weights and linearly independent columns of `A` make `Q = Aᵀ M A` positive definite. -/
theorem discreteGram_posDef : (discreteGram w A).PosDef := by
  have hinj : Function.Injective A.mulVec := fun u v huv ↦ by
    have h0 : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hsum : ∑ i : Fin k, (u - v) i • A.col i = 0 := by
      ext e; simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using congr_fun h0 e
    ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA (u - v) hsum i)
  simpa [discreteGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (cochainWeightMatrix_posDef hw).conjTranspose_mul_mul_same hinj
/-- Invertibility of `(discreteGram w A).det`. -/
theorem isUnit_det_discreteGram : IsUnit (discreteGram w A).det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt (discreteGram_posDef hw hA).det_pos)
/-- Left inverse identity `Q⁻¹ * Q = 1`. -/
theorem discreteGram_inv_mul : (discreteGram w A)⁻¹ * discreteGram w A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_discreteGram hw hA)
/-- Right inverse identity `Q * Q⁻¹ = 1`. -/
theorem discreteGram_mul_inv : discreteGram w A * (discreteGram w A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_discreteGram hw hA)

/-- Normal equation: `G.col j - A *ᵥ p_j` is `M`-orthogonal to every `A *ᵥ q`. -/
theorem discreteProj_orthogonal_all (j : Fin J) (q : Fin k → ℝ) :
    cochainInner w (A.mulVec q) (G.col j - A.mulVec ((discreteProjMatrix w A G).col j)) = 0 := by
  set p := (discreteProjMatrix w A G).col j
  have hnormal : Aᵀ.mulVec ((cochainWeightMatrix w).mulVec (A.mulVec p)) =
      Aᵀ.mulVec ((cochainWeightMatrix w).mulVec (G.col j)) := by
    rw [show Aᵀ.mulVec ((cochainWeightMatrix w).mulVec (A.mulVec p)) = (discreteGram w A).mulVec p
      by rw [discreteGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]]
    dsimp [p]
    rw [discreteProjMatrix_col, Matrix.mulVec_mulVec, discreteGram_mul_inv hw hA, Matrix.one_mulVec]
  rw [cochainInner_symm, show A.mulVec q = (Aᵀ)ᵀ.mulVec q by rw [Matrix.transpose_transpose],
    cochainInner_transpose_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, hnormal, sub_self,
    dotProduct_zero]
/-- Orthogonality of `A *ᵥ p_j` and the residual `G.col j - A *ᵥ p_j`. -/
theorem discreteProj_orthogonal (j : Fin J) :
    cochainInner w (A.mulVec ((discreteProjMatrix w A G).col j))
      (G.col j - A.mulVec ((discreteProjMatrix w A G).col j)) = 0 :=
  discreteProj_orthogonal_all G hw hA j _
/-- Pythagorean decomposition `‖G.col j‖_M² = ‖A *ᵥ p_j‖_M² + ‖G.col j - A *ᵥ p_j‖_M²`. -/
theorem cochainNormSq_eq_proj_add_residual (j : Fin J) :
    cochainNormSq w (G.col j) =
      cochainNormSq w (A.mulVec ((discreteProjMatrix w A G).col j)) +
        cochainNormSq w (G.col j - A.mulVec ((discreteProjMatrix w A G).col j)) := by
  set p := (discreteProjMatrix w A G).col j
  conv_lhs => rw [(add_sub_cancel (A.mulVec p) (G.col j)).symm]
  rw [cochainNormSq_add, discreteProj_orthogonal G hw hA j]; ring
/-- The projected energy never exceeds the total energy: `‖A *ᵥ p_j‖_M² ≤ ‖G.col j‖_M²`. -/
theorem cochainNormSq_proj_le (j : Fin J) :
    cochainNormSq w (A.mulVec ((discreteProjMatrix w A G).col j)) ≤ cochainNormSq w (G.col j) := by
  rw [cochainNormSq_eq_proj_add_residual G hw hA j]
  linarith [cochainNormSq_nonneg (fun e ↦ (hw e).le)
    (G.col j - A.mulVec ((discreteProjMatrix w A G).col j))]
/-- Least-squares optimality of `p_j = (discreteProjMatrix w A G).col j`. -/
theorem discreteProj_minimizes_residual (j : Fin J) (q : Fin k → ℝ) :
    cochainNormSq w (G.col j - A.mulVec ((discreteProjMatrix w A G).col j)) ≤
      cochainNormSq w (G.col j - A.mulVec q) := by
  set p := (discreteProjMatrix w A G).col j
  rw [show G.col j - A.mulVec q = (G.col j - A.mulVec p) + A.mulVec (p - q) by
    rw [Matrix.mulVec_sub]; abel, cochainNormSq_add, cochainInner_symm,
    discreteProj_orthogonal_all G hw hA j (p - q)]
  linarith [cochainNormSq_nonneg (fun e ↦ (hw e).le) (A.mulVec (p - q))]
/-- Positive global rescaling of edge weights leaves `discreteProjMatrix` identical. -/
theorem discreteProjMatrix_scale {lam : ℝ} (hlam : 0 < lam) :
    discreteProjMatrix (fun e ↦ lam * w e) A G = discreteProjMatrix w A G := by
  have hQinv : (lam • discreteGram w A)⁻¹ = lam⁻¹ • (discreteGram w A)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam),
        one_smul, discreteGram_mul_inv hw hA]
  rw [discreteProjMatrix_def, discreteGram_scale, cochainWeightMatrix_scale, hQinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam),
    one_smul, ← discreteProjMatrix_def]
/-- Positive global rescaling `w ↦ lam • w` (`0 < lam`) leaves `discreteProjMatrix` identical and
preserves all total-cost comparisons for `c_j = cochainNormSq w (G.col j)`. -/
theorem discreteProj_and_cost_scale_invariant {lam : ℝ} (hlam : 0 < lam) (S₁ S₂ : Finset (Fin J)) :
    discreteProjMatrix (fun e ↦ lam * w e) A G = discreteProjMatrix w A G ∧
      ((∑ j ∈ S₁, cochainNormSq (fun e ↦ lam * w e) (G.col j) ≤
          ∑ j ∈ S₂, cochainNormSq (fun e ↦ lam * w e) (G.col j)) ↔
        (∑ j ∈ S₁, cochainNormSq w (G.col j) ≤ ∑ j ∈ S₂, cochainNormSq w (G.col j))) :=
  ⟨discreteProjMatrix_scale G hw hA hlam, by
    simp only [cochainNormSq_scale, ← Finset.mul_sum, mul_le_mul_iff_right₀ hlam]⟩
end PosDefGram
end GramAndProj

/-! ## Part 3: Matroids, Edmonds' Greedy Theorem, and the CIRCOL Algorithm -/

section Matroids

/-- Finite matroid independence family `(E, ℐ)`: nonempty, hereditary, and augmenting. -/
def IsFiniteMatroidFamily {E : Type*} [DecidableEq E] (ℐ : Set (Finset E)) : Prop :=
  ℐ.Nonempty ∧ (∀ ⦃I I' : Finset E⦄, I ∈ ℐ → I' ⊆ I → I' ∈ ℐ) ∧
    (∀ ⦃I₁ I₂ : Finset E⦄, I₁ ∈ ℐ → I₂ ∈ ℐ → I₁.card < I₂.card →
      ∃ e ∈ I₂ \ I₁, insert e I₁ ∈ ℐ)
/-- Definitional expansion of `IsFiniteMatroidFamily`. -/
theorem isFiniteMatroidFamily_def {E : Type*} [DecidableEq E] (ℐ : Set (Finset E)) :
    IsFiniteMatroidFamily ℐ ↔ ℐ.Nonempty ∧ (∀ ⦃I I' : Finset E⦄, I ∈ ℐ → I' ⊆ I → I' ∈ ℐ) ∧
      (∀ ⦃I₁ I₂ : Finset E⦄, I₁ ∈ ℐ → I₂ ∈ ℐ → I₁.card < I₂.card →
        ∃ e ∈ I₂ \ I₁, insert e I₁ ∈ ℐ) := by rfl
/-- Any finite matroid family contains the empty set. -/
theorem IsFiniteMatroidFamily.empty_mem {E : Type*} [DecidableEq E] {ℐ : Set (Finset E)}
    (hℐ : IsFiniteMatroidFamily ℐ) : ∅ ∈ ℐ :=
  let ⟨I, hI⟩ := hℐ.1; hℐ.2.1 hI (Finset.empty_subset I)

/-- `IsFiniteMatroidFamily ℐ` iff `ℐ` is the finite independent sets of a `Matroid E` on `univ`. -/
theorem isFiniteMatroidFamily_iff_exists_matroid {E : Type*} [DecidableEq E] (ℐ : Set (Finset E)) :
    IsFiniteMatroidFamily ℐ ↔
      ∃ M : Matroid E, M.E = Set.univ ∧ ∀ S : Finset E, M.Indep (S : Set E) ↔ S ∈ ℐ := by
  refine ⟨fun hℐ ↦ ?_, fun ⟨M, _, hM⟩ ↦ ?_⟩
  · let M₀ := IndepMatroid.ofFinset (Set.univ : Set E) (· ∈ ℐ) hℐ.empty_mem
      (fun _ _ hJ hIJ ↦ hℐ.2.1 hJ hIJ)
      (fun _ _ hI hJ hlt ↦ let ⟨e, he, hins⟩ := hℐ.2.2 hI hJ hlt
        ⟨e, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2, hins⟩)
      (fun _ _ ↦ Set.subset_univ _)
    exact ⟨M₀.matroid, rfl, fun _ ↦
      IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep _ _ _ _ _ _)⟩
  · have h0 : ∅ ∈ ℐ := (hM ∅).mp (by simp)
    have hhered : ∀ ⦃A B : Finset E⦄, A ⊆ B → B ∈ ℐ → A ∈ ℐ := fun A B hAB hB ↦
      (hM A).mp (((hM B).mpr hB).subset (Finset.coe_subset.mpr hAB))
    exact ⟨⟨∅, h0⟩, fun _ _ hI hI' ↦ hhered hI' hI,
      (exists_matroid_indep_iff_augment h0 hhered).mp ⟨M, hM⟩⟩

/-- **Edmonds (1971) Matroid Optimisation**: sorting `E` by nondecreasing cost `c` yields a
minimum-cost base of `M`. -/
theorem edmonds_matroid_optimisation {E : Type*} {n : ℕ} (M : Matroid E)
    (c : E → ℝ) (τ : Fin n ≃ E) (hcτ : Monotone (c ∘ τ)) :
    M.IsBase ((greedyFinset {S : Finset E | M.Indep (S : Set E)} τ : Finset E) : Set E) ∧
      ∀ B : Finset E, M.IsBase (B : Set E) →
        ∑ e ∈ greedyFinset {S : Finset E | M.Indep (S : Set E)} τ, c e ≤ ∑ e ∈ B, c e :=
  ⟨M.isBase_greedyFinset τ, fun _ hB ↦ M.sum_greedyFinset_le_sum_of_isBase hcτ hB⟩

/-- **Edmonds (1971) Matroid Optimisation** stated directly on `IsFiniteMatroidFamily ℐ`. -/
theorem edmonds_finiteMatroidFamily_optimisation {E : Type*} [DecidableEq E] {n : ℕ}
    {ℐ : Set (Finset E)} (hℐ : IsFiniteMatroidFamily ℐ)
    (c : E → ℝ) (τ : Fin n ≃ E) (hcτ : Monotone (c ∘ τ)) :
    Maximal (· ∈ ℐ) (greedyFinset ℐ τ) ∧
      ∀ B : Finset E, Maximal (· ∈ ℐ) B →
        ∑ e ∈ greedyFinset ℐ τ, c e ≤ ∑ e ∈ B, c e := by
  classical
  have : Fintype E := Fintype.ofEquiv (Fin n) τ
  obtain ⟨M, _, hM⟩ := (isFiniteMatroidFamily_iff_exists_matroid ℐ).mp hℐ
  have hset : {S : Finset E | M.Indep (S : Set E)} = ℐ := Set.ext hM
  refine ⟨maximal_greedyFinset hℐ.empty_mem (fun _ _ hAB hB ↦ hℐ.2.1 hB hAB) τ, fun B hB ↦ ?_⟩
  have hBaseB : M.IsBase (B : Set E) := M.isBase_iff_maximal_indep.mpr
    ⟨(hM B).mpr hB.prop, fun J hJ hsub ↦ by
      have hsub' : B ⊆ J.toFinset := fun _ he ↦ Set.mem_toFinset.mpr (hsub he)
      simp [le_antisymm hsub' (hB.le_of_ge ((hM J.toFinset).mp (by simpa using hJ)) hsub')]⟩
  rw [← hset]; exact M.sum_greedyFinset_le_sum_of_isBase hcτ hBaseB

end Matroids

section CIRCOL
variable {J k : ℕ}

/-- The vector matroid on `Fin J` associated to the projected vectors `p : Fin J → ℝ^k`. -/
noncomputable def projectionMatroid (p : Fin J → Fin k → ℝ) : Matroid (Fin J) :=
  Matroid.vectorMatroid ℝ p Set.univ
/-- Definitional expansion of `projectionMatroid`. -/
theorem projectionMatroid_def (p : Fin J → Fin k → ℝ) :
    projectionMatroid p = Matroid.vectorMatroid ℝ p Set.univ := by rfl
/-- The ground set of `projectionMatroid p` is `Set.univ`. -/
@[simp] theorem projectionMatroid_ground (p : Fin J → Fin k → ℝ) :
    (projectionMatroid p).E = Set.univ := Matroid.vectorMatroid_ground ℝ p Set.univ
/-- Independence in `projectionMatroid p` is linear independence of the projection vectors. -/
theorem projectionMatroid_indep_iff (p : Fin J → Fin k → ℝ) (S : Set (Fin J)) :
    (projectionMatroid p).Indep S ↔ LinearIndepOn ℝ p S := by
  rw [projectionMatroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn]; simp

/-- When `{p j}` spans `ℝ^k`, `S` is a base of `projectionMatroid p` iff `{p j}_{j ∈ S}` is a
basis of `ℝ^k`. -/
theorem isBase_projectionMatroid_iff {p : Fin J → Fin k → ℝ}
    (hspan : Submodule.span ℝ (Set.range p) = ⊤) (S : Finset (Fin J)) :
    (projectionMatroid p).IsBase (S : Set (Fin J)) ↔
      LinearIndepOn ℝ p (S : Set (Fin J)) ∧ Submodule.span ℝ (p '' (S : Set (Fin J))) = ⊤ := by
  rw [Matroid.isBase_iff_indep_closure_eq, projectionMatroid_indep_iff,
    projectionMatroid_ground, projectionMatroid_def, Matroid.vectorMatroid_closure_eq]
  simp only [Set.inter_univ, Set.mem_univ, true_and]
  refine ⟨fun ⟨hind, hcl⟩ ↦ ⟨hind, eq_top_iff.mpr ?_⟩, fun ⟨hind, hS⟩ ↦ ⟨hind, by ext j; simp [hS]⟩⟩
  rw [← hspan, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact (by rw [hcl]; trivial :
    j ∈ {e : Fin J | p e ∈ Submodule.span ℝ (p '' (S : Set (Fin J)))})

/-- Inserting `j ∉ S` into a linearly independent set `S` preserves linear independence iff
`p j ∉ span {p ℓ | ℓ ∈ S}`. -/
theorem linearIndepOn_insert_iff_notMem_span (p : Fin J → Fin k → ℝ)
    {S : Finset (Fin J)} (hS : LinearIndepOn ℝ p (S : Set (Fin J))) {j : Fin J} (hj : j ∉ S) :
    LinearIndepOn ℝ p ((insert j S : Finset (Fin J)) : Set (Fin J)) ↔
      p j ∉ Submodule.span ℝ (p '' (S : Set (Fin J))) := by
  rw [Finset.coe_insert]
  exact (linearIndepOn_insert (by simpa using hj)).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hS, h⟩⟩

/-- Prefix state of the explicit CIRCOL greedy loop along ordering `τ`, stopping early once
`|S| = k`. -/
noncomputable def circolChain (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J) :
    Fin (J + 1) → Finset (Fin J) := by
  classical
  exact Fin.induction ∅ fun i S ↦
    if S.card = k then S
    else if LinearIndepOn ℝ p ((insert (τ i) S : Finset (Fin J)) : Set (Fin J))
      then insert (τ i) S else S

/-- Initial state of `circolChain`. -/
@[simp] theorem circolChain_zero (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J) :
    circolChain p τ 0 = ∅ := by classical exact Fin.induction_zero _ _

/-- The final index set selected by the CIRCOL greedy algorithm. -/
noncomputable def circolGreedy (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J) : Finset (Fin J) :=
  circolChain p τ (Fin.last J)
/-- Definitional expansion of `circolGreedy`. -/
theorem circolGreedy_def (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J) :
    circolGreedy p τ = circolChain p τ (Fin.last J) := by rfl

/-- Early stopping at `|S| = k` in `circolChain` yields the exact same chain as `greedyChain`
for `projectionMatroid p`. -/
theorem circolChain_eq_greedyChain (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J)
    (m : Fin (J + 1)) :
    circolChain p τ m =
      greedyChain {S : Finset (Fin J) | (projectionMatroid p).Indep (S : Set (Fin J))} τ m := by
  classical
  induction m using Fin.induction with
  | zero => simp [greedyChain_zero]
  | succ i ih =>
    set ℐ := {S : Finset (Fin J) | (projectionMatroid p).Indep (S : Set (Fin J))}
    set S := greedyChain ℐ τ i.castSucc
    have hnotMem : τ i ∉ S := fun h ↦
      notMem_chainPrefix_castSucc τ i (greedyChain_subset_chainPrefix ℐ τ i.castSucc h)
    change (if (circolChain p τ i.castSucc).card = k then circolChain p τ i.castSucc
      else if LinearIndepOn ℝ p
          ((insert (τ i) (circolChain p τ i.castSucc) : Finset (Fin J)) : Set (Fin J))
        then insert (τ i) (circolChain p τ i.castSucc) else circolChain p τ i.castSucc) = _
    rw [ih]
    by_cases hcard : S.card = k
    · have hnotInd : insert (τ i) S ∉ ℐ := fun hind ↦ by
        have hle : (insert (τ i) S).card ≤ Module.finrank ℝ (Fin k → ℝ) := by
          simpa using ((projectionMatroid_indep_iff p _).mp hind).fintype_card_le_finrank
        rw [Finset.card_insert_of_notMem hnotMem, hcard, Module.finrank_pi, Fintype.card_fin] at hle
        omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard h, greedyChain_succ_of_notMem hnotInd]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard]
      by_cases hli : LinearIndepOn ℝ p ((insert (τ i) S : Finset (Fin J)) : Set (Fin J))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hli h,
          greedyChain_succ_of_mem ((projectionMatroid_indep_iff p _).mpr hli)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hli,
          greedyChain_succ_of_notMem fun h ↦ hli ((projectionMatroid_indep_iff p _).mp h)]
/-- `circolGreedy p τ` coincides identically with `greedyFinset` on `projectionMatroid p`. -/
theorem circolGreedy_eq_greedyFinset (p : Fin J → Fin k → ℝ) (τ : Fin J ≃ Fin J) :
    circolGreedy p τ =
      greedyFinset {S : Finset (Fin J) | (projectionMatroid p).Indep (S : Set (Fin J))} τ :=
  circolChain_eq_greedyChain p τ (Fin.last J)
/-- **CIRCOL Optimality Theorem**: when `{p j}` spans `ℝ^k` and `τ` sorts indices by nondecreasing
cost `c`, `circolGreedy p τ` selects `k` elements forming a basis of `ℝ^k` of minimum total cost
among all dictionary subsets whose projections form a basis of `ℝ^k`. -/
theorem circolGreedy_isBasis_and_min_cost (p : Fin J → Fin k → ℝ) (c : Fin J → ℝ)
    (τ : Fin J ≃ Fin J) (hcτ : Monotone (c ∘ τ)) (hspan : Submodule.span ℝ (Set.range p) = ⊤) :
    (circolGreedy p τ).card = k ∧ LinearIndepOn ℝ p (circolGreedy p τ : Set (Fin J)) ∧
      Submodule.span ℝ (p '' (circolGreedy p τ : Set (Fin J))) = ⊤ ∧
      ∀ S : Finset (Fin J), LinearIndepOn ℝ p (S : Set (Fin J)) →
        Submodule.span ℝ (p '' (S : Set (Fin J))) = ⊤ →
        ∑ j ∈ circolGreedy p τ, c j ≤ ∑ j ∈ S, c j := by
  classical
  rw [circolGreedy_eq_greedyFinset]
  set M := projectionMatroid p
  set G := greedyFinset {S : Finset (Fin J) | M.Indep (S : Set (Fin J))} τ
  obtain ⟨hind, htop⟩ := (isBase_projectionMatroid_iff hspan G).mp (M.isBase_greedyFinset τ)
  have hcard : G.card = k := by
    have hle : G.card ≤ Module.finrank ℝ (Fin k → ℝ) := by simpa using hind.fintype_card_le_finrank
    have h1 : Module.finrank ℝ (Fin k → ℝ) =
        Module.finrank ℝ (Submodule.span ℝ (p '' (G : Set (Fin J)))) := by rw [htop, finrank_top]
    have h2 := finrank_span_le_card (R := ℝ) (p '' (G : Set (Fin J)))
    have h3 : (p '' (G : Set (Fin J))).toFinset.card ≤ G.card := by
      rw [show (p '' (G : Set (Fin J))).toFinset = G.image p by ext v; simp]
      exact Finset.card_image_le
    rw [Module.finrank_pi, Fintype.card_fin] at hle h1; omega
  exact ⟨hcard, hind, htop, fun S hS_ind hS_span ↦ M.sum_greedyFinset_le_sum_of_isBase hcτ
    ((isBase_projectionMatroid_iff hspan S).mpr ⟨hS_ind, hS_span⟩)⟩
/-- Non-vacuity check for CIRCOL on `Fin 3 → Fin 2 → ℝ`: for `p = [(1,0), (2,0), (0,1)]` and
costs `c = [1, 2, 3]`, `circolGreedy` selects `{0, 2}` of minimum total cost `4`. -/
theorem circol_nonvacuity_example :
    let p : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![2, 0], ![0, 1]]
    let c : Fin 3 → ℝ := ![1, 2, 3]
    Monotone (c ∘ Equiv.refl (Fin 3)) ∧ Submodule.span ℝ (Set.range p) = ⊤ ∧
      circolGreedy p (Equiv.refl (Fin 3)) = {0, 2} ∧
      ∑ j ∈ circolGreedy p (Equiv.refl (Fin 3)), c j = 4 := by
  intro p c
  have hmono : Monotone (c ∘ Equiv.refl (Fin 3)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [c]; norm_num
  have hspan : Submodule.span ℝ (Set.range p) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = v 0 • p 0 + v 1 • p 2 by ext i; fin_cases i <;> simp [p]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  set ℐ := {S : Finset (Fin 3) | (projectionMatroid p).Indep (S : Set (Fin 3))}
  have hli0 : LinearIndepOn ℝ p (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h; have := congr_fun h 0; norm_num [p] at this
  have h1 : greedyChain ℐ (Equiv.refl (Fin 3)) 1 = {0} := by
    have hm : insert (0 : Fin 3) (greedyChain ℐ (Equiv.refl (Fin 3)) 0) ∈ ℐ := by
      rw [greedyChain_zero]; simpa [ℐ, projectionMatroid_indep_iff] using hli0
    simpa [greedyChain_zero] using greedyChain_succ_of_mem (i := 0) hm
  have h2 : greedyChain ℐ (Equiv.refl (Fin 3)) 2 = {0} := by
    have hnot01 : ¬ LinearIndepOn ℝ p ((insert (1 : Fin 3) ({0} : Finset (Fin 3)) : Finset _) :
        Set (Fin 3)) := by
      rw [linearIndepOn_insert_iff_notMem_span p hli0 (by decide)]; push Not
      rw [show p 1 = (2 : ℝ) • p 0 by ext i; fin_cases i <;> norm_num [p]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
    have hnm : insert (1 : Fin 3) (greedyChain ℐ (Equiv.refl (Fin 3)) 1) ∉ ℐ := by
      rw [h1]; simpa [ℐ, projectionMatroid_indep_iff] using hnot01
    simpa [h1] using greedyChain_succ_of_notMem (i := 1) hnm
  have h3 : circolGreedy p (Equiv.refl (Fin 3)) = {0, 2} := by
    have hli02 : LinearIndepOn ℝ p ((insert (2 : Fin 3) ({0} : Finset (Fin 3)) : Finset _) :
        Set (Fin 3)) := by
      rw [linearIndepOn_insert_iff_notMem_span p hli0 (by decide)]
      intro hm; rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm; have := congr_fun ha 1; norm_num [p] at this
    have hm : insert (2 : Fin 3) (greedyChain ℐ (Equiv.refl (Fin 3)) 2) ∈ ℐ := by
      rw [h2]; simpa [ℐ, projectionMatroid_indep_iff] using hli02
    rw [circolGreedy_eq_greedyFinset, greedyFinset_def,
      show greedyChain ℐ (Equiv.refl (Fin 3)) (Fin.last 3) = insert (2 : Fin 3) {0} by
        simpa [h2] using greedyChain_succ_of_mem (i := 2) hm]; decide
  exact ⟨hmono, hspan, h3, by rw [h3]; norm_num [c]⟩
end CIRCOL

/-! ## Part 4: Diffusion vs. Circular Coordinates -/

section DiffusionComparison
variable {V E₁ E₂ : Type*}

/-- The `0`-th coboundary operator `d₀ = B₁ᵀ : C⁰ → C¹`. -/
def coboundary0 (B₁ : Matrix V E₁ ℝ) : Matrix E₁ V ℝ := B₁ᵀ
/-- Definitional expansion of `coboundary0`. -/
theorem coboundary0_def (B₁ : Matrix V E₁ ℝ) : coboundary0 B₁ = B₁ᵀ := by rfl
/-- The `1`-st coboundary operator `d₁ = B₂ᵀ : C¹ → C²`. -/
def coboundary1 (B₂ : Matrix E₁ E₂ ℝ) : Matrix E₂ E₁ ℝ := B₂ᵀ
/-- Definitional expansion of `coboundary1`. -/
theorem coboundary1_def (B₂ : Matrix E₁ E₂ ℝ) : coboundary1 B₂ = B₂ᵀ := by rfl
/-- The unnormalized graph Laplacian `L₀ = B₁ B₁ᵀ` on `0`-cochains. -/
def graphLaplacian [Fintype E₁] (B₁ : Matrix V E₁ ℝ) : Matrix V V ℝ := B₁ * B₁ᵀ
/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def [Fintype E₁] (B₁ : Matrix V E₁ ℝ) :
    graphLaplacian B₁ = B₁ * B₁ᵀ := by rfl
/-- The `1`-Hodge Laplacian `L₁ = B₁ᵀ B₁ + B₂ B₂ᵀ` on `1`-cochains. -/
def hodgeLaplacian1 [Fintype V] [Fintype E₂] (B₁ : Matrix V E₁ ℝ) (B₂ : Matrix E₁ E₂ ℝ) :
    Matrix E₁ E₁ ℝ := B₁ᵀ * B₁ + B₂ * B₂ᵀ
/-- Definitional expansion of `hodgeLaplacian1`. -/
theorem hodgeLaplacian1_def [Fintype V] [Fintype E₂] (B₁ : Matrix V E₁ ℝ) (B₂ : Matrix E₁ E₂ ℝ) :
    hodgeLaplacian1 B₁ B₂ = B₁ᵀ * B₁ + B₂ * B₂ᵀ := by rfl

section ChainComplex
variable {B₁ : Matrix V E₁ ℝ} {B₂ : Matrix E₁ E₂ ℝ}

/-- Cochain complex identity `d₁ d₀ = B₂ᵀ B₁ᵀ = 0` from `B₁ B₂ = 0`. -/
theorem coboundary_comp_eq_zero [Fintype E₁] (hB : B₁ * B₂ = 0) :
    coboundary1 B₂ * coboundary0 B₁ = 0 := by
  rw [coboundary1_def, coboundary0_def, ← Matrix.transpose_mul, hB, Matrix.transpose_zero]
/-- Every exact `1`-cochain `d₀ ψ` lies in `ker d₁`. -/
theorem exact_mem_ker_coboundary [Fintype V] [Fintype E₁] (hB : B₁ * B₂ = 0) (ψ : V → ℝ) :
    (coboundary1 B₂).mulVec ((coboundary0 B₁).mulVec ψ) = 0 := by
  rw [Matrix.mulVec_mulVec, coboundary_comp_eq_zero hB, Matrix.zero_mulVec]
/-- Intertwining identity `L₁ d₀ = d₀ L₀` on a simplicial chain complex. -/
theorem hodgeLaplacian1_comp_coboundary0 [Fintype V] [Fintype E₁] [Fintype E₂] (hB : B₁ * B₂ = 0) :
    hodgeLaplacian1 B₁ B₂ * coboundary0 B₁ = coboundary0 B₁ * graphLaplacian B₁ := by
  rw [hodgeLaplacian1_def, coboundary0_def, graphLaplacian_def, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, show B₂ᵀ * B₁ᵀ = 0 from coboundary_comp_eq_zero hB, Matrix.mul_zero, add_zero]
/-- Graph Laplacian eigenvectors `L₀ ψ = lam • ψ` lift via `d₀ = B₁ᵀ` to exact `1`-Hodge
Laplacian eigenvectors `L₁ (d₀ ψ) = lam • (d₀ ψ)`. -/
theorem hodgeLaplacian1_exact_eigenvector [Fintype V] [Fintype E₁] [Fintype E₂] (hB : B₁ * B₂ = 0)
    {ψ : V → ℝ} {lam : ℝ} (hψ : (graphLaplacian B₁).mulVec ψ = lam • ψ) :
    (hodgeLaplacian1 B₁ B₂).mulVec ((coboundary0 B₁).mulVec ψ) =
      lam • ((coboundary0 B₁).mulVec ψ) := by
  rw [Matrix.mulVec_mulVec, hodgeLaplacian1_comp_coboundary0 hB, ← Matrix.mulVec_mulVec,
    hψ, Matrix.mulVec_smul]

private lemma eq_zero_of_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : dotProduct x x = 0) : x = 0 := by
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hx
  ext i; exact mul_self_eq_zero.mp (ht i (Finset.mem_univ i))

/-- Every harmonic `1`-cochain (`L₁ α = 0`) is co-closed (`B₁ α = 0`) and closed (`d₁ α = 0`). -/
theorem hodgeLaplacian1_harmonic_mem_ker [Fintype V] [Fintype E₁] [Fintype E₂] {α : E₁ → ℝ}
    (hα : (hodgeLaplacian1 B₁ B₂).mulVec α = 0) :
    B₁.mulVec α = 0 ∧ (coboundary1 B₂).mulVec α = 0 := by
  have hdot : dotProduct α ((hodgeLaplacian1 B₁ B₂).mulVec α) = 0 := by rw [hα, dotProduct_zero]
  rw [hodgeLaplacian1_def, Matrix.add_mulVec, dotProduct_add,
    show dotProduct α ((B₁ᵀ * B₁).mulVec α) = dotProduct (B₁.mulVec α) (B₁.mulVec α) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose],
    show dotProduct α ((B₂ * B₂ᵀ).mulVec α) = dotProduct (B₂ᵀ.mulVec α) (B₂ᵀ.mulVec α) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]] at hdot
  have h1_nn : 0 ≤ dotProduct (B₁.mulVec α) (B₁.mulVec α) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2_nn : 0 ≤ dotProduct (B₂ᵀ.mulVec α) (B₂ᵀ.mulVec α) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [coboundary1_def]
  exact ⟨eq_zero_of_dotProduct_self_eq_zero (by linarith),
    eq_zero_of_dotProduct_self_eq_zero (by linarith)⟩
end ChainComplex

/-- Exact edge-difference `1`-cochain `(u, w) ↦ ψ w - ψ u` for a vertex function `ψ`. -/
def edgeDiff (ψ : V → ℝ) (e : V × V) : ℝ := ψ e.2 - ψ e.1
/-- Pointwise evaluation of `edgeDiff`. -/
@[simp] theorem edgeDiff_apply (ψ : V → ℝ) (e : V × V) : edgeDiff ψ e = ψ e.2 - ψ e.1 := by rfl
/-- An oriented walk `p : List (V × V)` of directed edges chaining from `v₀` to `v`. -/
inductive IsOrientedWalk : V → V → List (V × V) → Prop
  | nil (v : V) : IsOrientedWalk v v []
  | cons {u w v : V} {rest : List (V × V)} (h : IsOrientedWalk w v rest) :
      IsOrientedWalk u v ((u, w) :: rest)
/-- Characterization of empty oriented walks. -/
@[simp] theorem isOrientedWalk_nil_iff (v₀ v : V) : IsOrientedWalk v₀ v [] ↔ v₀ = v :=
  ⟨by rintro ⟨⟩; rfl, by rintro rfl; exact .nil _⟩
/-- Characterization of nonempty oriented walks. -/
@[simp] theorem isOrientedWalk_cons_iff (v₀ v : V) (e : V × V) (rest : List (V × V)) :
    IsOrientedWalk v₀ v (e :: rest) ↔ e.1 = v₀ ∧ IsOrientedWalk e.2 v rest :=
  ⟨fun h ↦ by cases h with | cons h' => exact ⟨rfl, h'⟩,
    by rcases e with ⟨u, w⟩; rintro ⟨rfl, h⟩; exact .cons h⟩
/-- Path-integral telescoping: summing exact edge differences along a walk gives `ψ v - ψ v₀`. -/
theorem pathIntegral_edgeDiff_eq_sub (ψ : V → ℝ) {v₀ v : V} {p : List (V × V)}
    (hp : IsOrientedWalk v₀ v p) : (p.map fun e ↦ ψ e.2 - ψ e.1).sum = ψ v - ψ v₀ := by
  induction hp with
  | nil _ => simp
  | cons _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
/-- Path integral of an exact edge-difference cochain around any closed oriented cycle is `0`. -/
theorem cycleIntegral_edgeDiff_eq_zero (ψ : V → ℝ) {v₀ : V} {p : List (V × V)}
    (hp : IsOrientedWalk v₀ v₀ p) : (p.map fun e ↦ ψ e.2 - ψ e.1).sum = 0 := by
  rw [pathIntegral_edgeDiff_eq_sub ψ hp, sub_self]

end DiffusionComparison

end Papers.arxiv_2607_08230
