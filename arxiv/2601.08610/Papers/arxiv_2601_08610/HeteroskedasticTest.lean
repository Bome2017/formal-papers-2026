module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.DyadicTest
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Invariance-Based Testing under Error Heteroskedasticity

Formalization of Section 3.3, Assumption 2,
Appendix B.1, and Algorithm 3 of Guo, Toulis, and Wang
(2026), *Finite-sample Valid Permutation Inference under Multi-way Clustering*
(`arXiv:2601.08610v2`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open MeasureTheory Matrix ProbabilityTheory
open scoped Finset Matrix ProbabilityTheory

private lemma intUnits_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.isUnit_eq_one_or u.isUnit with h | h <;> simp [h]
private lemma intUnits_smul_real (u : ℤˣ) (x : ℝ) : u • x = ((u : ℤ) : ℝ) * x := by
  rw [Units.smul_def, zsmul_eq_mul]

/-! ### 1. Sign-Flip Actions on Dyadic Arrays and Vectors -/
section SignFlipOps
variable {n : ℕ}
/-- Stacked sign vector in `Fin (n ^ 2) → ℤˣ` assigning `s i * t j` to cell `(i, j)`. -/
def dyadicSignUnit (s t : Fin n → ℤˣ) : Fin (n ^ 2) → ℤˣ :=
  fun r ↦ s ((dyadicIdxEquiv n).symm r).1 * t ((dyadicIdxEquiv n).symm r).2
theorem dyadicSignUnit_def (s t : Fin n → ℤˣ) : dyadicSignUnit s t =
    fun r ↦ s ((dyadicIdxEquiv n).symm r).1 * t ((dyadicIdxEquiv n).symm r).2 := by rfl
@[simp, grind =] theorem dyadicSignUnit_apply (s t : Fin n → ℤˣ) (r : Fin (n ^ 2)) :
    dyadicSignUnit s t r = s ((dyadicIdxEquiv n).symm r).1 * t ((dyadicIdxEquiv n).symm r).2 := by
  rfl
/-- Evaluating `dyadicSignUnit s t` at `dyadicIdxEquiv n (i, j)` yields `s i * t j`. -/
theorem dyadicSignUnit_dyadicIdxEquiv (s t : Fin n → ℤˣ) (i j : Fin n) :
    dyadicSignUnit s t (dyadicIdxEquiv n (i, j)) = s i * t j := by simp [dyadicSignUnit_apply]
@[simp, grind =] theorem dyadicSignUnit_one_one :
    dyadicSignUnit (1 : Fin n → ℤˣ) (1 : Fin n → ℤˣ) = 1 := by ext r; simp [dyadicSignUnit_apply]
/-- Componentwise multiplication of sign vectors commutes with `dyadicSignUnit`. -/
theorem dyadicSignUnit_mul (s₁ s₂ t₁ t₂ : Fin n → ℤˣ) :
    dyadicSignUnit (s₁ * s₂) (t₁ * t₂) = dyadicSignUnit s₁ t₁ * dyadicSignUnit s₂ t₂ := by
  ext r; simp only [dyadicSignUnit_apply, Pi.mul_apply]; exact mul_mul_mul_comm _ _ _ _
/-- Two-way sign-flipped vector $\mathbf{v}_{s,t}$ with $(i,j)$-th entry $s_i t_j v_{ij}$. -/
def dyadicSignFlipVec (s t : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ) : Fin (n ^ 2) → ℝ :=
  fun r ↦ ((dyadicSignUnit s t r : ℤ) : ℝ) * v r
theorem dyadicSignFlipVec_def (s t : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ) :
    dyadicSignFlipVec s t v = fun r ↦ ((dyadicSignUnit s t r : ℤ) : ℝ) * v r := by rfl
@[simp, grind =] theorem dyadicSignFlipVec_apply (s t : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ)
    (r : Fin (n ^ 2)) : dyadicSignFlipVec s t v r = ((dyadicSignUnit s t r : ℤ) : ℝ) * v r := by
  rfl
/-- `dyadicSignFlipVec s t v` agrees with the canonical scalar action `dyadicSignUnit s t • v`. -/
theorem dyadicSignFlipVec_eq_smul (s t : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ) :
    dyadicSignFlipVec s t v = dyadicSignUnit s t • v := by
  ext r; rw [dyadicSignFlipVec_apply]; exact (intUnits_smul_real _ _).symm
@[simp, grind =] theorem dyadicSignFlipVec_dyadicStackVec (s t : Fin n → ℤˣ)
    (y : Fin n → Fin n → ℝ) : dyadicSignFlipVec s t (dyadicStackVec y) =
      dyadicStackVec (fun i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * y i j) := by
  ext r; simp [dyadicSignFlipVec_apply, dyadicStackVec_apply, dyadicSignUnit_apply]
@[simp, grind =] theorem dyadicSignFlipVec_one_one (v : Fin (n ^ 2) → ℝ) :
    dyadicSignFlipVec (1 : Fin n → ℤˣ) (1 : Fin n → ℤˣ) v = v := by
  ext r; simp [dyadicSignFlipVec_apply]
/-- Composing two-way sign flips multiplies row and column sign vectors componentwise. -/
theorem dyadicSignFlipVec_mul (s₁ s₂ t₁ t₂ : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ) :
    dyadicSignFlipVec (s₁ * s₂) (t₁ * t₂) v =
      dyadicSignFlipVec s₁ t₁ (dyadicSignFlipVec s₂ t₂ v) := by
  ext r; simp only [dyadicSignFlipVec_apply, dyadicSignUnit_mul, Pi.mul_apply, Units.val_mul,
    Int.cast_mul, mul_assoc]
/-- Measurability of `dyadicSignFlipVec s t`. -/
theorem measurable_dyadicSignFlipVec (s t : Fin n → ℤˣ) : Measurable (dyadicSignFlipVec s t) :=
  Measurable.of_eval fun r ↦ measurable_const.mul (measurable_pi_apply r)
/-- Two-way sign-flipped design matrix $\mathbf{X}_{s,t}$ scaling row `(i, j)` by $s_i t_j$. -/
def dyadicSignFlipMatrix {p : ℕ} (s t : Fin n → ℤˣ) (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) :
    Matrix (Fin (n ^ 2)) (Fin p) ℝ := Matrix.of fun r l ↦ ((dyadicSignUnit s t r : ℤ) : ℝ) * X r l
theorem dyadicSignFlipMatrix_def {p : ℕ} (s t : Fin n → ℤˣ) (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) :
    dyadicSignFlipMatrix s t X = Matrix.of fun r l ↦ ((dyadicSignUnit s t r : ℤ) : ℝ) * X r l := by
  rfl
@[simp, grind =] theorem dyadicSignFlipMatrix_apply {p : ℕ} (s t : Fin n → ℤˣ)
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (r : Fin (n ^ 2)) (l : Fin p) :
    dyadicSignFlipMatrix s t X r l = ((dyadicSignUnit s t r : ℤ) : ℝ) * X r l := by rfl
/-- Diagonal $\pm 1$ matrix of size $n^2 \times n^2$ representing the two-way sign flip `(s, t)`. -/
def dyadicSignFlipMat (s t : Fin n → ℤˣ) : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
  Matrix.diagonal fun r ↦ ((dyadicSignUnit s t r : ℤ) : ℝ)
theorem dyadicSignFlipMat_def (s t : Fin n → ℤˣ) :
    dyadicSignFlipMat s t = Matrix.diagonal fun r ↦ ((dyadicSignUnit s t r : ℤ) : ℝ) := by rfl
@[simp, grind =] theorem dyadicSignFlipMat_apply (s t : Fin n → ℤˣ) (r c : Fin (n ^ 2)) :
    dyadicSignFlipMat s t r c = if r = c then ((dyadicSignUnit s t r : ℤ) : ℝ) else 0 := by
  simp [dyadicSignFlipMat_def, Matrix.diagonal_apply]
@[simp, grind =] theorem dyadicSignFlipMat_mulVec (s t : Fin n → ℤˣ) (v : Fin (n ^ 2) → ℝ) :
    (dyadicSignFlipMat s t).mulVec v = dyadicSignFlipVec s t v := by
  ext r; simp [Matrix.mulVec, dotProduct, dyadicSignFlipMat_apply, dyadicSignFlipVec_apply]
@[simp, grind =] theorem dyadicSignFlipMat_mul {p : ℕ} (s t : Fin n → ℤˣ)
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) : dyadicSignFlipMat s t * X = dyadicSignFlipMatrix s t X :=
  by ext r l; simp [Matrix.mul_apply, dyadicSignFlipMat_apply, dyadicSignFlipMatrix_apply]
/-- Symmetry of the diagonal sign-flip matrix `dyadicSignFlipMat s t`. -/
theorem dyadicSignFlipMat_transpose (s t : Fin n → ℤˣ) :
    (dyadicSignFlipMat s t)ᵀ = dyadicSignFlipMat s t := by
  ext r c; simp only [Matrix.transpose_apply, dyadicSignFlipMat_apply]
  by_cases h : r = c <;> simp [h, eq_comm]
/-- The diagonal sign-flip matrix squares to the identity matrix. -/
theorem dyadicSignFlipMat_mul_self (s t : Fin n → ℤˣ) :
    dyadicSignFlipMat s t * dyadicSignFlipMat s t = 1 := by
  ext r c; simp only [Matrix.mul_apply, dyadicSignFlipMat_apply, Matrix.one_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hrc : r = c
  · subst hrc; simpa using intUnits_cast_mul_self (dyadicSignUnit s t r)
  · simp [hrc]
end SignFlipOps

/-! ### 2. Assumption 2: Double Sign Symmetry and Heteroskedastic Product Model -/
section DoubleSignSymmetry
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Double sign symmetry of an $n \times n$ error array under $\mu$. -/
def IsDoubleSignSymmetric (μ : Measure Ω) {n : ℕ} (ε : Ω → Fin n → Fin n → ℝ) : Prop :=
  ∀ s t : Fin n → ℤˣ,
    Measure.map (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) μ = Measure.map ε μ
theorem isDoubleSignSymmetric_def (μ : Measure Ω) {n : ℕ} (ε : Ω → Fin n → Fin n → ℝ) :
    IsDoubleSignSymmetric μ ε = ∀ s t : Fin n → ℤˣ,
      Measure.map (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) μ = Measure.map ε μ := by
  rfl
@[simp, grind =] theorem isDoubleSignSymmetric_iff (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → Fin n → ℝ) : IsDoubleSignSymmetric μ ε ↔ ∀ s t : Fin n → ℤˣ,
      Measure.map (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) μ = Measure.map ε μ :=
  Iff.rfl
/-- Double sign symmetry in stacked-vector form. -/
def IsDoubleSignSymmetricStacked (μ : Measure Ω) {n : ℕ} (ε : Ω → Fin (n ^ 2) → ℝ) : Prop :=
  ∀ s t : Fin n → ℤˣ, Measure.map (fun ω ↦ dyadicSignFlipVec s t (ε ω)) μ = Measure.map ε μ
theorem isDoubleSignSymmetricStacked_def (μ : Measure Ω) {n : ℕ} (ε : Ω → Fin (n ^ 2) → ℝ) :
    IsDoubleSignSymmetricStacked μ ε = ∀ s t : Fin n → ℤˣ,
      Measure.map (fun ω ↦ dyadicSignFlipVec s t (ε ω)) μ = Measure.map ε μ := by rfl
@[simp, grind =] theorem isDoubleSignSymmetricStacked_iff (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin (n ^ 2) → ℝ) : IsDoubleSignSymmetricStacked μ ε ↔ ∀ s t : Fin n → ℤˣ,
      Measure.map (fun ω ↦ dyadicSignFlipVec s t (ε ω)) μ = Measure.map ε μ := Iff.rfl
/-- Stacking preserves and reflects double sign symmetry. -/
theorem isDoubleSignSymmetricStacked_dyadicStackVec_iff (μ : Measure Ω) {n : ℕ}
    {ε : Ω → Fin n → Fin n → ℝ} (hε : Measurable ε) :
    IsDoubleSignSymmetricStacked μ (fun ω ↦ dyadicStackVec (ε ω)) ↔ IsDoubleSignSymmetric μ ε := by
  constructor <;> intro h s t
  · have hinner : Measurable (fun ω ↦ dyadicSignFlipVec s t (dyadicStackVec (ε ω))) :=
      (measurable_dyadicSignFlipVec s t).comp ((measurable_dyadicStackVec n).comp hε)
    have hstack : Measurable (fun ω ↦ dyadicStackVec (ε ω)) := (measurable_dyadicStackVec n).comp hε
    have hmap := congrArg (Measure.map (dyadicUnstackVec (n := n))) (h s t)
    rw [Measure.map_map (measurable_dyadicUnstackVec n) hinner,
      Measure.map_map (measurable_dyadicUnstackVec n) hstack] at hmap
    simpa [Function.comp_def] using hmap
  · have hflip : Measurable (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hε))
    have h1 : (fun ω ↦ dyadicSignFlipVec s t (dyadicStackVec (ε ω))) =
        dyadicStackVec ∘ (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) := by
      ext ω r; simp [dyadicSignFlipVec_apply, dyadicStackVec_apply, dyadicSignUnit_apply]
    rw [h1, ← Measure.map_map (measurable_dyadicStackVec n) hflip, h s t,
      Measure.map_map (measurable_dyadicStackVec n) hε]; rfl
/-- Deterministic coordinatewise scaling `c i j * ε ω i j` preserves double sign symmetry. -/
theorem IsDoubleSignSymmetric.mul_det {μ : Measure Ω} {n : ℕ} {ε : Ω → Fin n → Fin n → ℝ}
    (h : IsDoubleSignSymmetric μ ε) (hε : Measurable ε) (c : Fin n → Fin n → ℝ) :
    IsDoubleSignSymmetric μ (fun ω i j ↦ c i j * ε ω i j) := by
  intro s t
  let scale : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun y i j ↦ c i j * y i j
  have hscale : Measurable scale := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hflip : Measurable (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hε))
  have hcomp : (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * (c i j * ε ω i j)) =
      scale ∘ (fun ω i j ↦ (((s i * t j : ℤˣ) : ℤ) : ℝ) * ε ω i j) := by
    ext ω i j; simp only [Function.comp_apply, scale]; ring
  rw [hcomp, ← Measure.map_map hscale hflip, h s t, Measure.map_map hscale hε]; rfl
end DoubleSignSymmetry
section HeteroskedasticModel
variable {n : ℕ}
/-- Parametric heteroskedastic product error array $\varepsilon_{ij} = h_{ij} u_i v_j$. -/
def heteroskedasticProdError (h : Fin n → Fin n → ℝ) (ω : (Fin n → ℝ) × (Fin n → ℝ))
    (i j : Fin n) : ℝ := h i j * ω.1 i * ω.2 j
theorem heteroskedasticProdError_def (h : Fin n → Fin n → ℝ) (ω : (Fin n → ℝ) × (Fin n → ℝ))
    (i j : Fin n) : heteroskedasticProdError h ω i j = h i j * ω.1 i * ω.2 j := by rfl
@[simp, grind =] theorem heteroskedasticProdError_apply (h : Fin n → Fin n → ℝ)
    (ω : (Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n) :
    heteroskedasticProdError h ω i j = h i j * ω.1 i * ω.2 j := by rfl
/-- Measurability of `heteroskedasticProdError h`. -/
theorem measurable_heteroskedasticProdError (h : Fin n → Fin n → ℝ) :
    Measurable (heteroskedasticProdError h) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_snd)
/-- Covariate-modulated heteroskedastic error array $\varepsilon_{ij} = h(X_{ij}) u_i v_j$. -/
def heteroskedasticCovError {𝒳 : Type*} (h : 𝒳 → ℝ) (x : Fin n → Fin n → 𝒳)
    (ω : (Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n) : ℝ :=
  heteroskedasticProdError (fun i j ↦ h (x i j)) ω i j
theorem heteroskedasticCovError_def {𝒳 : Type*} (h : 𝒳 → ℝ) (x : Fin n → Fin n → 𝒳)
    (ω : (Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n) :
    heteroskedasticCovError h x ω i j = h (x i j) * ω.1 i * ω.2 j := by rfl
@[simp, grind =] theorem heteroskedasticCovError_apply {𝒳 : Type*} (h : 𝒳 → ℝ)
    (x : Fin n → Fin n → 𝒳) (ω : (Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n) :
    heteroskedasticCovError h x ω i j = h (x i j) * ω.1 i * ω.2 j := by rfl
/-- Measurability of `heteroskedasticCovError h x`. -/
theorem measurable_heteroskedasticCovError {𝒳 : Type*} (h : 𝒳 → ℝ) (x : Fin n → Fin n → 𝒳) :
    Measurable (heteroskedasticCovError h x) :=
  measurable_heteroskedasticProdError (fun i j ↦ h (x i j))
/-- The heteroskedastic product model $\varepsilon_{ij} = h_{ij} u_i v_j$ with i.i.d. symmetric
factors satisfies double sign symmetry. -/
theorem isDoubleSignSymmetric_heteroskedasticProdError (h : Fin n → Fin n → ℝ)
    (μ_u μ_v : Measure ℝ) [SigmaFinite μ_u] [SigmaFinite μ_v] [μ_u.IsNegInvariant]
    [μ_v.IsNegInvariant] :
    IsDoubleSignSymmetric ((Measure.pi fun _ : Fin n ↦ μ_u).prod (Measure.pi fun _ : Fin n ↦ μ_v))
      (heteroskedasticProdError h) := by
  intro s t
  have hprod : MeasurePreserving (Prod.map (fun u : Fin n → ℝ ↦ s • u) (fun v : Fin n → ℝ ↦ t • v))
      ((Measure.pi fun _ : Fin n ↦ μ_u).prod (Measure.pi fun _ : Fin n ↦ μ_v))
      ((Measure.pi fun _ : Fin n ↦ μ_u).prod (Measure.pi fun _ : Fin n ↦ μ_v)) :=
    MeasurePreserving.prod
      ⟨measurable_const_smul s, isGroupInvariantLaw_signFlip_pi (fun _ : Fin n ↦ μ_u) s⟩
      ⟨measurable_const_smul t, isGroupInvariantLaw_signFlip_pi (fun _ : Fin n ↦ μ_v) t⟩
  have hcomp : (fun ω : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i j ↦
        (((s i * t j : ℤˣ) : ℤ) : ℝ) * heteroskedasticProdError h ω i j) =
      heteroskedasticProdError h ∘ Prod.map (fun u ↦ s • u) (fun v ↦ t • v) := by
    ext ⟨u, v⟩ i j
    change (((s i * t j : ℤˣ) : ℤ) : ℝ) * (h i j * u i * v j) = h i j * (s i • u i) * (t j • v j)
    simp only [intUnits_smul_real, Units.val_mul, Int.cast_mul]; ring
  rw [hcomp, ← Measure.map_map (measurable_heteroskedasticProdError h) hprod.measurable,
    hprod.map_eq]
/-- Covariate-modulated heteroskedastic errors satisfy double sign symmetry given covariates. -/
theorem isDoubleSignSymmetric_heteroskedasticCovError {𝒳 : Type*} (h : 𝒳 → ℝ)
    (x : Fin n → Fin n → 𝒳) (μ_u μ_v : Measure ℝ) [SigmaFinite μ_u] [SigmaFinite μ_v]
    [μ_u.IsNegInvariant] [μ_v.IsNegInvariant] :
    IsDoubleSignSymmetric ((Measure.pi fun _ : Fin n ↦ μ_u).prod (Measure.pi fun _ : Fin n ↦ μ_v))
      (heteroskedasticCovError h x) :=
  isDoubleSignSymmetric_heteroskedasticProdError (fun i j ↦ h (x i j)) μ_u μ_v
end HeteroskedasticModel

/-! ### 3. Finite-Sample Validity and Coverage of Sign-Flip IPT -/

/-- Deterministic orbit-rank bound for an indexed sign-flip family `g` with equivalences `τ`. -/
theorem card_signOrbit_rank_le {N K : ℕ} {g : Fin (K + 1) → Fin N → ℤˣ}
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))} (h_mul : ∀ r s, g (τ r s) = g r * g s)
    (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun r : Fin (K + 1) ↦ ((Finset.univ.filter fun s : Fin (K + 1) ↦
      f (g r • v) ≤ f (g s • (g r • v))).card : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α).card : ℝ) ≤
      α * ((K + 1 : ℕ) : ℝ) := by
  let R : (Fin N → ℝ) → ℕ := fun w ↦ (Finset.univ.filter fun s ↦ f w ≤ f (g s • w)).card
  have hR : ∀ r, R (g r • v) = (Finset.univ.filter fun k ↦ f (g r • v) ≤ f (g k • v)).card :=
    fun r ↦ by
      simp only [R, Finset.card_filter]
      rw [← Equiv.sum_comp (τ r) (fun k ↦ if f (g r • v) ≤ f (g k • v) then 1 else 0)]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [h_mul r s, mul_comm, mul_smul]
  let S := Finset.univ.filter fun r ↦ (R (g r • v) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α
  change (S.card : ℝ) ≤ α * ((K + 1 : ℕ) : ℝ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := S.exists_min_image (fun r ↦ f (g r • v)) hS
    have hsub : S ⊆ Finset.univ.filter fun k ↦ f (g r₀ • v) ≤ f (g k • v) := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr₀_min k hk
    exact (Nat.cast_le.mpr (hR r₀ ▸ Finset.card_le_card hsub)).trans ((div_le_iff₀
      (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).mp (Finset.mem_filter.mp hr₀_mem).2)

/-- Super-uniformity of the sign-flip $p$-value for an indexed family `g` with equivalences `τ`. -/
theorem measureReal_indexSignGroupPValue_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N K : ℕ} {g : Fin (K + 1) → Fin N → ℤˣ}
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))} (h_mul : ∀ r s, g (τ r s) = g r * g s)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ k, Measure.map (fun ω ↦ g k • ε ω) μ = Measure.map ε μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
      f (ε ω) ≤ f (g k • ε ω)).card : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ α} ≤ α := by
  let pvalFn : (Fin N → ℝ) → ℝ := fun v ↦
    ((Finset.univ.filter fun k ↦ f v ≤ f (g k • v)).card : ℝ) / ((K + 1 : ℕ) : ℝ)
  have hact : ∀ k, Measurable (fun v : Fin N → ℝ ↦ g k • v) := fun k ↦ measurable_const_smul (g k)
  have hpval_meas : Measurable pvalFn := by
    rw [show pvalFn = fun v ↦ (∑ k, if f v ≤ f (g k • v) then (1 : ℝ) else 0) / ((K + 1 : ℕ) : ℝ)
      by ext v; simp only [pvalFn, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurableSet_le hf (hf.comp (hact k))) measurable_const measurable_const).div_const _
  have hE : MeasurableSet {v : Fin N → ℝ | pvalFn v ≤ α} := hpval_meas measurableSet_Iic
  have h_each : ∀ r, μ.real {ω | pvalFn (g r • ε ω) ≤ α} = μ.real {ω | pvalFn (ε ω) ≤ α} :=
    fun r ↦ by
      have hεr : Measurable (fun ω ↦ g r • ε ω) := (hact r).comp hε
      have hmap := congrArg (fun ν : Measure (Fin N → ℝ) ↦ (ν {v | pvalFn v ≤ α}).toReal) (h_inv r)
      rwa [Measure.map_apply hεr hE, Measure.map_apply hε hE] at hmap
  have hmr : ∀ r, MeasurableSet {ω | pvalFn (g r • ε ω) ≤ α} :=
    fun r ↦ (hpval_meas.comp ((hact r).comp hε)) measurableSet_Iic
  have hint : ∀ r : Fin (K + 1),
      Integrable (Set.indicator {ω | pvalFn (g r • ε ω) ≤ α} (1 : Ω → ℝ)) μ :=
    fun r ↦ (integrable_const (1 : ℝ)).indicator (hmr r)
  have h_sum_int : ((K + 1 : ℕ) : ℝ) * μ.real {ω | pvalFn (ε ω) ≤ α} = ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (g r • ε ω) ≤ α} (1 : Ω → ℝ) ω) ∂μ := by
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint r]
    simp [fun r ↦ (integral_indicator_one (hmr r)).trans (h_each r)]
  have h_int_le : ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (g r • ε ω) ≤ α} (1 : Ω → ℝ) ω) ∂μ ≤
      ∫ _ : Ω, (α * ((K + 1 : ℕ) : ℝ)) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (integrable_const _) (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, pvalFn, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      card_signOrbit_rank_le h_mul f (ε ω) hα
  rw [integral_const, probReal_univ, one_smul, ← h_sum_int] at h_int_le
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))

/-- Subgroup-invariance under $H \le (\mathrm{Fin}\,N \to \mathbb{Z}^\times)$ yields
`ProbabilityTheory.IsGroupInvariantLaw ↥H (Measure.map ε μ)`. -/
theorem isGroupInvariantLaw_signSubgroup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (H : Subgroup (Fin N → ℤˣ)) {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ h : ↥H, Measure.map (fun ω ↦ h.1 • ε ω) μ = Measure.map ε μ) :
    IsGroupInvariantLaw ↥H (Measure.map ε μ) := by
  rw [isGroupInvariantLaw_iff]; intro h
  change Measure.map (fun x ↦ h.1 • x) (Measure.map ε μ) = Measure.map ε μ
  rw [Measure.map_map (measurable_const_smul h.1) hε]; exact h_inv h
/-- Identification of `ProbabilityTheory.randomizationPValue ↥H f v` over a sign-flip subgroup. -/
theorem randomizationPValue_signSubgroup {N : ℕ} (H : Subgroup (Fin N → ℤˣ)) [Fintype ↥H]
    (f : (Fin N → ℝ) → ℝ) (v : Fin N → ℝ) : randomizationPValue ↥H f v =
      ((by classical exact (Finset.univ.filter fun h : ↥H ↦ f v ≤ f (h.1 • v)).card : ℕ) : ℝ) /
        (Fintype.card ↥H : ℝ) := by classical rw [randomizationPValue_def, orbitGeCount_def]; rfl
/-- Super-uniformity bridge from `ProbabilityTheory.measureReal_randomizationPValue_le` to `↥H`. -/
theorem measureReal_randomizationPValue_signSubgroup_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (H : Subgroup (Fin N → ℤˣ)) [Fintype ↥H]
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {ε : Ω → Fin N → ℝ} (hε : Measurable ε)
    (h_inv : ∀ h : ↥H, Measure.map (fun ω ↦ h.1 • ε ω) μ = Measure.map ε μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | randomizationPValue ↥H f (ε ω) ≤ α} ≤ α := by
  have : MeasurableConstSMul ↥H (Fin N → ℝ) := ⟨fun h ↦ measurable_const_smul h.1⟩
  have : IsProbabilityMeasure (Measure.map ε μ) :=
    ⟨by rw [Measure.map_apply hε MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas : MeasurableSet {v : Fin N → ℝ | randomizationPValue ↥H f v ≤ α} :=
    measurableSet_le (measurable_randomizationPValue ↥H hf) measurable_const
  have hmap : μ.real {ω | randomizationPValue ↥H f (ε ω) ≤ α} =
      (Measure.map ε μ).real {v | randomizationPValue ↥H f v ≤ α} := by
    rw [Measure.real, Measure.real, Measure.map_apply hε hmeas]; rfl
  rw [hmap]; exact measureReal_randomizationPValue_le ↥H
    (isGroupInvariantLaw_signSubgroup H hε h_inv) hf hα
/-- Rewriting `infeasibleMinorizedPValue` over `Fin K` as the rank fraction over `Fin (K + 1)`. -/
theorem infeasibleMinorizedPValue_signFlip_eq_fullGroupRank {n d r K : ℕ} [NeZero K]
    (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ) (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    {s t : Fin (K + 1) → Fin n → ℤˣ} (hs0 : s 0 = 1) (ht0 : t 0 = 1) (ε : Fin (n ^ 2) → ℝ) :
    infeasibleMinorizedPValue D V (fun k : Fin K ↦ dyadicSignFlipMat (s k.succ) (t k.succ)) ε =
      ((Finset.univ.filter fun k : Fin (K + 1) ↦ minorizedStat D V ε ≤
        minorizedStat D V (dyadicSignUnit (s k) (t k) • ε)).card : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  rw [infeasibleMinorizedPValue_def]
  congr 1; simp only [Finset.card_filter, Nat.cast_sum]; rw [Fin.sum_univ_succ]; congr 1
  · have h0 : dyadicSignUnit (s 0) (t 0) • ε = ε := by
      rw [hs0, ht0, dyadicSignUnit_one_one, one_smul]
    simp [h0]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [dyadicSignFlipMat_mulVec, dyadicSignFlipVec_eq_smul]
section SignFlipIPT
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {n p d r K : ℕ} [NeZero K] (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ)
  (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ) (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ}
  {s t : Fin (K + 1) → Fin n → ℤˣ} {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ} {α : ℝ}
/-- Finite-sample validity of the sign-flip IPT for an indexed family `(s, t)` with `τ`. -/
theorem iptPValue_signFlip_valid_of_indexGroup (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r u, s (τ r u) = s r * s u ∧ t (τ r u) = t r * t u)
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (s k.succ) (t k.succ) X) (V k))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α := by
  let g : Fin (K + 1) → Fin (n ^ 2) → ℤˣ := fun k ↦ dyadicSignUnit (s k) (t k)
  have hg_mul : ∀ r u, g (τ r u) = g r * g u := fun r u ↦ by
    obtain ⟨hs, ht⟩ := h_mul r u; simp only [g, hs, ht, dyadicSignUnit_mul]
  have hV' : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMat (s k.succ) (t k.succ) * X) (V k) :=
    fun k ↦ by simpa [dyadicSignFlipMat_mul] using hV k
  have hsub : {ω | iptPValue D V (fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ⊆ {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
        minorizedStat D V (ε ω) ≤ minorizedStat D V (g k • ε ω)).card : ℝ) /
        ((K + 1 : ℕ) : ℝ) ≤ α} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, dyadicOutcomeVec_zero_beta] at hω ⊢
    rw [← infeasibleMinorizedPValue_signFlip_eq_fullGroupRank D V hs0 ht0 (ε ω)]
    exact (infeasibleMinorizedPValue_le_iptPValue hV' D γ (ε ω)).trans hω
  have h_inv : ∀ k, Measure.map (fun ω ↦ g k • ε ω) μ = Measure.map ε μ := fun k ↦ by
    simpa only [g, ← dyadicSignFlipVec_eq_smul] using
      (isDoubleSignSymmetricStacked_iff μ ε).mp hε_sym (s k) (t k)
  exact (measureReal_mono hsub).trans
    (measureReal_indexSignGroupPValue_le μ hg_mul (measurable_minorizedStat D V) hε_meas h_inv hα.1)
/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` for an indexed family. -/
theorem iptConfidenceRegion_signFlip_coverage_of_indexGroup (β : Fin d → ℝ) (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r u, s (τ r u) = s r * s u ∧ t (τ r u) = t r * t u)
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (s k.succ) (t k.succ) X) (V k))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} := by
  let P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
    fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ)
  have hy0 : Measurable (fun ω : Ω ↦ dyadicOutcomeVec X D γ 0 (ε ω)) := by
    simp only [dyadicOutcomeVec_zero_beta]; exact measurable_const.add hε_meas
  have hpval_meas : Measurable (fun ω : Ω ↦ iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω))) := by
    rw [show (fun ω : Ω ↦ iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω))) = fun ω ↦
        (1 + ∑ k : Fin K, if minorizedStat D V (dyadicOutcomeVec X D γ 0 (ε ω)) ≤
          partiallingStat D (V k) ((P k).mulVec (dyadicOutcomeVec X D γ 0 (ε ω)))
          then (1 : ℝ) else 0) / ((K + 1 : ℕ) : ℝ) by
      ext ω; simp only [iptPValue_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]]
    refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).div_const _
    have hPk : Measurable (fun v : Fin (n ^ 2) → ℝ ↦ (P k).mulVec v) := by
      simp only [P, dyadicSignFlipMat_mulVec]; exact measurable_dyadicSignFlipVec _ _
    exact Measurable.ite (measurableSet_le ((measurable_minorizedStat D V).comp hy0)
      (((measurable_partiallingStat D (V k)).comp hPk).comp hy0)) measurable_const measurable_const
  let A : Set Ω := {ω | iptPValue D V P (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α}
  have hA : MeasurableSet A := hpval_meas measurableSet_Iic
  have hcompl : {ω | β ∈ iptConfidenceRegion D V P (dyadicOutcomeVec X D γ β (ε ω)) α} = Aᶜ := by
    ext ω; simp [A, mem_iptConfidenceRegion_iff, iptPValueAt_def, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hA]
  linarith [iptPValue_signFlip_valid_of_indexGroup μ X D γ hε_meas hε_sym hs0 ht0 h_mul hV hα]
private noncomputable def signPairIndexMulEquiv
    (h_closed : ∀ r u, ∃ k, s k = s r * s u ∧ t k = t r * t u)
    (h_inj : Function.Injective (fun k ↦ (s k, t k))) (r : Fin (K + 1)) :
    Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (fun u ↦ (h_closed r u).choose) (Finite.injective_iff_bijective.mp
    fun u₁ u₂ hu ↦ by
      obtain ⟨hs₁, ht₁⟩ := (h_closed r u₁).choose_spec
      obtain ⟨hs₂, ht₂⟩ := (h_closed r u₂).choose_spec
      exact h_inj (Prod.ext (mul_left_cancel (hs₁.symm.trans ((congrArg s hu).trans hs₂)))
        (mul_left_cancel (ht₁.symm.trans ((congrArg t hu).trans ht₂)))))
/-- Finite-sample validity of the sign-flip IPT for an injective multiplication-closed family. -/
theorem iptPValue_signFlip_valid (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    (h_closed : ∀ r u, ∃ k, s k = s r * s u ∧ t k = t r * t u)
    (h_inj : Function.Injective (fun k ↦ (s k, t k)))
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (s k.succ) (t k.succ) X) (V k))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α :=
  iptPValue_signFlip_valid_of_indexGroup μ X D γ hε_meas hε_sym hs0 ht0
    (τ := signPairIndexMulEquiv h_closed h_inj) (fun r u ↦ (h_closed r u).choose_spec) hV hα
/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` for a sign-flip group. -/
theorem iptConfidenceRegion_signFlip_coverage (β : Fin d → ℝ) (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    (h_closed : ∀ r u, ∃ k, s k = s r * s u ∧ t k = t r * t u)
    (h_inj : Function.Injective (fun k ↦ (s k, t k)))
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (s k.succ) (t k.succ) X) (V k))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V
      (fun k ↦ dyadicSignFlipMat (s k.succ) (t k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  iptConfidenceRegion_signFlip_coverage_of_indexGroup μ X D γ β hε_meas hε_sym hs0 ht0
    (τ := signPairIndexMulEquiv h_closed h_inj) (fun r u ↦ (h_closed r u).choose_spec) hV hα
end SignFlipIPT

/-! ### 4. Algorithm 3: Partition-Based Sign-Flipping Group -/
/-- Bitwise-XOR involution `s ↦ r ^^^ s` on `Fin (2 ^ c)`. -/
def xorIndexPerm (c : ℕ) (r : Fin (2 ^ c)) : Equiv.Perm (Fin (2 ^ c)) where
  toFun s := ⟨r.val ^^^ s.val, Nat.xor_lt_two_pow r.isLt s.isLt⟩
  invFun s := ⟨r.val ^^^ s.val, Nat.xor_lt_two_pow r.isLt s.isLt⟩
  left_inv s := by ext; dsimp only; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  right_inv s := by ext; dsimp only; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
@[simp, grind =] theorem coe_xorIndexPerm (c : ℕ) (r s : Fin (2 ^ c)) :
    (xorIndexPerm c r s : ℕ) = r.val ^^^ s.val := by rfl
/-- Canonical binary enumeration of all $2^c$ sign vectors in $\{-1, 1\}^c$. -/
def algSignFlipBits (c : ℕ) (k : Fin (2 ^ c)) (b : Fin c) : ℤˣ :=
  if Nat.testBit k.val b.val then -1 else 1
theorem algSignFlipBits_def (c : ℕ) (k : Fin (2 ^ c)) :
    algSignFlipBits c k = fun b ↦ if Nat.testBit k.val b.val then -1 else 1 := by rfl
@[simp, grind =] theorem algSignFlipBits_apply (c : ℕ) (k : Fin (2 ^ c)) (b : Fin c) :
    algSignFlipBits c k b = if Nat.testBit k.val b.val then -1 else 1 := by rfl
@[simp, grind =] theorem algSignFlipBits_zero (c : ℕ) : algSignFlipBits c 0 = 1 := by
  ext b; simp [algSignFlipBits_apply]
/-- Bitwise XOR on indices corresponds to componentwise multiplication in `Fin c → ℤˣ`. -/
theorem algSignFlipBits_xorIndexPerm (c : ℕ) (r s : Fin (2 ^ c)) :
    algSignFlipBits c (xorIndexPerm c r s) = algSignFlipBits c r * algSignFlipBits c s := by
  ext b; simp only [algSignFlipBits_apply, coe_xorIndexPerm, Pi.mul_apply, Nat.testBit_xor]
  cases Nat.testBit r.val b.val <;> cases Nat.testBit s.val b.val <;> decide
/-- Injectivity of `algSignFlipBits c : Fin (2 ^ c) → (Fin c → ℤˣ)`. -/
theorem algSignFlipBits_injective (c : ℕ) : Function.Injective (algSignFlipBits c) := by
  intro k₁ k₂ hk; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < c
  · have hval := congrFun hk ⟨b, hb⟩; simp only [algSignFlipBits_apply] at hval
    cases h1 : Nat.testBit k₁.val b <;> cases h2 : Nat.testBit k₂.val b <;>
      simp only [h1, h2] at hval <;> first | rfl | exact absurd hval (by decide)
  · have hpow : 2 ^ c ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k₁.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le k₂.isLt hpow)]
/-- Surjectivity of `algSignFlipBits c : Fin (2 ^ c) → (Fin c → ℤˣ)` onto $\{-1, 1\}^c$. -/
theorem algSignFlipBits_surjective (c : ℕ) : Function.Surjective (algSignFlipBits c) := by
  have heq : ℤˣ ≃ Bool :=
    { toFun := fun u ↦ decide (u = -1), invFun := fun b ↦ if b then -1 else 1
      left_inv := fun u ↦ by
        rcases Int.isUnit_eq_one_or u.isUnit with h | h <;> [have hu : u = 1 := Units.ext h;
          have hu : u = -1 := Units.ext h] <;> subst hu <;> decide
      right_inv := fun b ↦ by cases b <;> decide }
  have hcard : Fintype.card (Fin (2 ^ c)) = Fintype.card (Fin c → ℤˣ) := by
    simp [Fintype.card_congr heq]
  exact ((Fintype.bijective_iff_injective_and_card (algSignFlipBits c)).mpr
    ⟨algSignFlipBits_injective c, hcard⟩).2
/-- Partition-based sign-flipping operation $\psi_{k,i} = s_{k, g(i)}$. -/
def algSignFlip {n c : ℕ} (g : Fin n → Fin c) (k : Fin (2 ^ c)) : Fin n → ℤˣ :=
  fun i ↦ algSignFlipBits c k (g i)
theorem algSignFlip_def {n c : ℕ} (g : Fin n → Fin c) (k : Fin (2 ^ c)) :
    algSignFlip g k = fun i ↦ algSignFlipBits c k (g i) := by rfl
@[simp, grind =] theorem algSignFlip_apply {n c : ℕ} (g : Fin n → Fin c) (k : Fin (2 ^ c))
    (i : Fin n) : algSignFlip g k i = algSignFlipBits c k (g i) := by rfl
@[simp, grind =] theorem algSignFlip_zero {n c : ℕ} (g : Fin n → Fin c) : algSignFlip g 0 = 1 := by
  ext i; simp [algSignFlip_apply]
/-- Compatibility of `algSignFlip g` with `xorIndexPerm c`. -/
theorem algSignFlip_xorIndexPerm {n c : ℕ} (g : Fin n → Fin c) (r s : Fin (2 ^ c)) :
    algSignFlip g (xorIndexPerm c r s) = algSignFlip g r * algSignFlip g s := by
  funext i; exact congrFun (algSignFlipBits_xorIndexPerm c r s) (g i)
/-- Existential group-closure property of `algSignFlip g` over `Fin (2 ^ c)`. -/
theorem algSignFlip_comp {n c : ℕ} (g : Fin n → Fin c) (r s : Fin (2 ^ c)) :
    ∃ k : Fin (2 ^ c), algSignFlip g k = algSignFlip g r * algSignFlip g s :=
  ⟨xorIndexPerm c r s, algSignFlip_xorIndexPerm g r s⟩
/-- Algorithm 3 sign-flipping operation transported to `Fin (K + 1)` along `hKc : K + 1 = 2 ^ c`. -/
def algSignFlipAt {n c K : ℕ} (hKc : K + 1 = 2 ^ c) (g : Fin n → Fin c) (k : Fin (K + 1)) :
    Fin n → ℤˣ := algSignFlip g (finCongr hKc k)
theorem algSignFlipAt_def {n c K : ℕ} (hKc : K + 1 = 2 ^ c) (g : Fin n → Fin c) (k : Fin (K + 1)) :
    algSignFlipAt hKc g k = algSignFlip g (finCongr hKc k) := by rfl
@[simp, grind =] theorem algSignFlipAt_apply {n c K : ℕ} (hKc : K + 1 = 2 ^ c) (g : Fin n → Fin c)
    (k : Fin (K + 1)) (i : Fin n) : algSignFlipAt hKc g k i = algSignFlip g (finCongr hKc k) i := by
  rfl
@[simp, grind =] theorem algSignFlipAt_zero {n c K : ℕ} (hKc : K + 1 = 2 ^ c)
    (g : Fin n → Fin c) : algSignFlipAt hKc g 0 = 1 := by
  have h0 : finCongr hKc (0 : Fin (K + 1)) = 0 := by ext; simp
  rw [algSignFlipAt_def, h0, algSignFlip_zero]
private def xorIndexPermAt {c K : ℕ} (hKc : K + 1 = 2 ^ c) (r : Fin (K + 1)) :
    Equiv.Perm (Fin (K + 1)) :=
  (finCongr hKc).trans ((xorIndexPerm c (finCongr hKc r)).trans (finCongr hKc).symm)
private lemma algSignFlipAt_xorIndexPermAt {n c K : ℕ} (hKc : K + 1 = 2 ^ c) (g : Fin n → Fin c)
    (r u : Fin (K + 1)) : algSignFlipAt hKc g (xorIndexPermAt hKc r u) =
      algSignFlipAt hKc g r * algSignFlipAt hKc g u := by
  simp only [algSignFlipAt_def, xorIndexPermAt, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact algSignFlip_xorIndexPerm g (finCongr hKc r) (finCongr hKc u)
section Alg3Validity
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {n p d r K c : ℕ} [NeZero K] (hKc : K + 1 = 2 ^ c) (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ)
  (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ) (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ}
  {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ} {α : ℝ}
/-- Unconditional finite-sample validity of Algorithm 3 sign-flip IPT whenever $K + 1 = 2^c$. -/
theorem iptPValue_algSignFlip_valid (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (g_row g_col : Fin n → Fin c)
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (algSignFlipAt hKc g_row k.succ)
      (algSignFlipAt hKc g_col k.succ) X) (V k)) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ dyadicSignFlipMat (algSignFlipAt hKc g_row k.succ)
      (algSignFlipAt hKc g_col k.succ)) (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α :=
  iptPValue_signFlip_valid_of_indexGroup μ X D γ hε_meas hε_sym (algSignFlipAt_zero hKc g_row)
    (algSignFlipAt_zero hKc g_col) (τ := xorIndexPermAt hKc)
    (fun r u ↦ ⟨algSignFlipAt_xorIndexPermAt hKc g_row r u,
      algSignFlipAt_xorIndexPermAt hKc g_col r u⟩) hV hα
/-- Unconditional $(1 - \alpha)$ coverage of `iptConfidenceRegion` under Algorithm 3. -/
theorem iptConfidenceRegion_algSignFlip_coverage (β : Fin d → ℝ) (hε_meas : Measurable ε)
    (hε_sym : IsDoubleSignSymmetricStacked μ ε) (g_row g_col : Fin n → Fin c)
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicSignFlipMatrix (algSignFlipAt hKc g_row k.succ)
      (algSignFlipAt hKc g_col k.succ) X) (V k)) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V (fun k ↦ dyadicSignFlipMat
      (algSignFlipAt hKc g_row k.succ) (algSignFlipAt hKc g_col k.succ))
      (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  iptConfidenceRegion_signFlip_coverage_of_indexGroup μ X D γ β hε_meas hε_sym
    (algSignFlipAt_zero hKc g_row) (algSignFlipAt_zero hKc g_col) (τ := xorIndexPermAt hKc)
    (fun r u ↦ ⟨algSignFlipAt_xorIndexPermAt hKc g_row r u,
      algSignFlipAt_xorIndexPermAt hKc g_col r u⟩) hV hα
end Alg3Validity

/-! ### 5. Non-Degenerate Heteroskedastic Rademacher Non-Vacuity Witness -/
/-- Non-vacuity witness for the heteroskedastic sign-flip IPT ($n = 2, c = 2, K = 3, p = 1, d = 1,
r = 2$) with strictly heteroskedastic $h_{ij} = (i + 1)(j + 2)$ and i.i.d. Rademacher shocks. -/
theorem nonvacuity_heteroskedastic_ipt
    (X : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ) (D : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ) (γ : Fin 1 → ℝ) :
    let h : Fin 2 → Fin 2 → ℝ := fun i j ↦ ((i.val : ℝ) + 1) * ((j.val : ℝ) + 2)
    let μ : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
    let g_row : Fin 2 → Fin 2 := id; let g_col : Fin 2 → Fin 2 := fun _ ↦ 0
    let hKc : 3 + 1 = 2 ^ 2 := rfl
    h 0 0 ≠ h 1 1 ∧ IsDoubleSignSymmetric μ (heteroskedasticProdError h) ∧
      ∃ V : Fin 3 → Matrix (Fin (2 ^ 2)) (Fin 2) ℝ,
        (∀ k : Fin 3, IsPartiallingOutMatrix X (dyadicSignFlipMatrix
          (algSignFlipAt hKc g_row k.succ) (algSignFlipAt hKc g_col k.succ) X) (V k)) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | iptPValue D V
          (fun k ↦ dyadicSignFlipMat (algSignFlipAt hKc g_row k.succ)
            (algSignFlipAt hKc g_col k.succ))
          (dyadicOutcomeVec X D γ 0 (dyadicStackVec (heteroskedasticProdError h ω))) ≤ α} ≤ α) := by
  intro h μ g_row g_col hKc
  have hsym := isDoubleSignSymmetric_heteroskedasticProdError h
    TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure
  let V : Fin 3 → Matrix (Fin (2 ^ 2)) (Fin 2) ℝ := fun k ↦ choosePartiallingOutMatrix X
    (dyadicSignFlipMatrix (algSignFlipAt hKc g_row k.succ) (algSignFlipAt hKc g_col k.succ) X)
    (by decide)
  have hV : ∀ k : Fin 3, IsPartiallingOutMatrix X (dyadicSignFlipMatrix
      (algSignFlipAt hKc g_row k.succ) (algSignFlipAt hKc g_col k.succ) X) (V k) :=
    fun k ↦ isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ (by decide)
  refine ⟨by simp [h]; norm_num, hsym, V, hV, fun α hα ↦ ?_⟩
  exact iptPValue_algSignFlip_valid μ hKc X D γ
    ((measurable_dyadicStackVec 2).comp (measurable_heteroskedasticProdError h))
    ((isDoubleSignSymmetricStacked_dyadicStackVec_iff μ
      (measurable_heteroskedasticProdError h)).mpr hsym) g_row g_col hV hα
end Papers.arxiv_2601_08610
