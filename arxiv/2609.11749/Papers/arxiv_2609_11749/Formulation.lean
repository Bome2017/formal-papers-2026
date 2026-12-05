module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Problem Definition, Matrix Norms, and Ellipsoidal Robust Counterparts

This module formalizes Section 2 of *Sparsity Regularized and Robust Mean
Variance Portfolio Selection Under Ellipsoidal Uncertainty* (`arXiv:2609.11749`).

## Main declarations

* `Papers.arxiv_2609_11749.subvec`, `Papers.arxiv_2609_11749.submat`,
  `Papers.arxiv_2609_11749.zeroPad`: ordered principal subvectors, submatrices, and zero-padding
  operators for support subsets `ω : Finset (Fin N)`.
* `Papers.arxiv_2609_11749.support`, `Papers.arxiv_2609_11749.indicator`,
  `Papers.arxiv_2609_11749.l0Norm`, `Papers.arxiv_2609_11749.l1Norm`,
  `Papers.arxiv_2609_11749.matNorm`: coordinate support, indicator function, `ℓ₀`/`ℓ₁` norms,
  and positive-definite matrix-induced norm `‖x‖_D = √(xᵀ D x)`.
* `Papers.arxiv_2609_11749.uncertaintySet`, `Papers.arxiv_2609_11749.feasibleSetP1`,
  `Papers.arxiv_2609_11749.feasibleSetP2`, `Papers.arxiv_2609_11749.objP1`,
  `Papers.arxiv_2609_11749.objP2`: ellipsoidal mean uncertainty set, deterministic feasible
  sets `𝒳` and `𝒴`, and sparsity-regularized objective functions `ℱ_β` and `𝒢_β`.
* `Papers.arxiv_2609_11749.robust_constraint_iff_deterministic`,
  `Papers.arxiv_2609_11749.semiInfinite_riskMin_iff_P1_unreg`,
  `Papers.arxiv_2609_11749.semiInfinite_returnMax_iff_P2_unreg`: deterministic robust counterpart
  equivalences for ellipsoidal mean uncertainty.
* `Papers.arxiv_2609_11749.dotProduct_submat_eq_of_support_subset`: quadratic-form restriction
  identity onto supersets of the support.

## Source correspondence

* Section 2, lines 128–229 of `main.tex`.
* Remark 1, lines 254–258 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11749

open Matrix Finset

section Subvectors

variable {N : ℕ}

/-- The canonical order embedding of a subset `ω : Finset (Fin N)` into `Fin N`. -/
def supportEmb (ω : Finset (Fin N)) : Fin ω.card ↪ Fin N :=
  (ω.orderEmbOfFin rfl).toEmbedding

lemma supportEmb_injective (ω : Finset (Fin N)) : Function.Injective (supportEmb ω) :=
  (supportEmb ω).injective

lemma mem_range_supportEmb {ω : Finset (Fin N)} {i : Fin N} :
    i ∈ Set.range (supportEmb ω) ↔ i ∈ ω := by
  simp [supportEmb]

/-- Ordered subvector `r_ω ∈ ℝ^{|ω|}` extracted along `ω : Finset (Fin N)`. -/
def subvec (ω : Finset (Fin N)) (r : Fin N → ℝ) : Fin ω.card → ℝ :=
  fun k ↦ r (supportEmb ω k)

@[simp]
lemma subvec_apply (ω : Finset (Fin N)) (r : Fin N → ℝ) (k : Fin ω.card) :
    subvec ω r k = r (supportEmb ω k) := rfl

/-- Ordered principal submatrix `D_ω ∈ ℝ^{|ω| × |ω|}` extracted along `ω : Finset (Fin N)`. -/
def submat (ω : Finset (Fin N)) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin ω.card) (Fin ω.card) ℝ :=
  D.submatrix (supportEmb ω) (supportEmb ω)

@[simp]
lemma submat_apply (ω : Finset (Fin N)) (D : Matrix (Fin N) (Fin N) ℝ) (j k : Fin ω.card) :
    submat ω D j k = D (supportEmb ω j) (supportEmb ω k) := rfl

lemma posDef_submat {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (ω : Finset (Fin N)) :
    (submat ω D).PosDef :=
  hD.submatrix (supportEmb_injective ω)

/-- Zero-padding operator `Z_ω : ℝ^{|ω|} → ℝ^N` extending a reduced vector by zero off `ω`. -/
noncomputable def zeroPad (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) : Fin N → ℝ :=
  Function.extend (supportEmb ω) u (0 : Fin N → ℝ)

@[simp]
lemma zeroPad_apply_emb (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) (k : Fin ω.card) :
    zeroPad ω u (supportEmb ω k) = u k :=
  (supportEmb_injective ω).extend_apply u (0 : Fin N → ℝ) k

@[simp]
lemma zeroPad_apply_of_notMem {ω : Finset (Fin N)} (u : Fin ω.card → ℝ) {i : Fin N}
    (hi : i ∉ ω) : zeroPad ω u i = 0 :=
  Function.extend_apply' u (0 : Fin N → ℝ) i
    (fun ⟨k, hk⟩ ↦ hi (hk ▸ mem_range_supportEmb.mp ⟨k, rfl⟩))

@[simp]
lemma subvec_zeroPad (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    subvec ω (zeroPad ω u) = u := by
  ext k
  simp

lemma zeroPad_injective (ω : Finset (Fin N)) : Function.Injective (zeroPad ω) := by
  intro u v h
  have := congrArg (subvec ω) h
  simpa using this

@[simp]
lemma zeroPad_zero (ω : Finset (Fin N)) : zeroPad ω 0 = 0 := by
  ext i
  by_cases hi : i ∈ ω
  · obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
    simp
  · simp [hi]

@[simp]
lemma zeroPad_add (ω : Finset (Fin N)) (u v : Fin ω.card → ℝ) :
    zeroPad ω (u + v) = zeroPad ω u + zeroPad ω v := by
  ext i
  by_cases hi : i ∈ ω
  · obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
    simp
  · simp [hi]

@[simp]
lemma zeroPad_smul (ω : Finset (Fin N)) (c : ℝ) (u : Fin ω.card → ℝ) :
    zeroPad ω (c • u) = c • zeroPad ω u := by
  ext i
  by_cases hi : i ∈ ω
  · obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
    simp
  · simp [hi]

/-- Coordinate subspace `K_ω = {x ∈ ℝ^N : ∀ i ∉ ω, x_i = 0}` supported on `ω`. -/
def supportSubspace (ω : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | ∀ i, i ∉ ω → x i = 0}

@[simp]
lemma mem_supportSubspace_iff {ω : Finset (Fin N)} {x : Fin N → ℝ} :
    x ∈ supportSubspace ω ↔ ∀ i, i ∉ ω → x i = 0 := Iff.rfl

lemma zeroPad_mem_supportSubspace (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    zeroPad ω u ∈ supportSubspace ω := by
  intro i hi
  exact zeroPad_apply_of_notMem u hi

lemma zeroPad_subvec_eq_of_mem_supportSubspace {ω : Finset (Fin N)} {x : Fin N → ℝ}
    (hx : x ∈ supportSubspace ω) : zeroPad ω (subvec ω x) = x := by
  ext i
  by_cases hi : i ∈ ω
  · obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
    simp
  · rw [zeroPad_apply_of_notMem _ hi, hx i hi]

lemma dotProduct_subvec_zeroPad (ω : Finset (Fin N)) (r : Fin N → ℝ) (u : Fin ω.card → ℝ) :
    dotProduct (subvec ω r) u = dotProduct r (zeroPad ω u) := by
  classical
  simp only [dotProduct]
  have hsum : ∑ i : Fin N, r i * zeroPad ω u i = ∑ i ∈ ω, r i * zeroPad ω u i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ ω)
    intro i _ hi
    simp [zeroPad_apply_of_notMem u hi]
  rw [hsum]
  refine Finset.sum_bij (s := Finset.univ) (t := ω) (fun k _ ↦ supportEmb ω k) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_range_supportEmb.mp ⟨k, rfl⟩
  · intro k₁ _ k₂ _ h
    exact supportEmb_injective ω h
  · intro i hi
    obtain ⟨k, rfl⟩ := mem_range_supportEmb.mpr hi
    exact ⟨k, Finset.mem_univ k, rfl⟩
  · intro k _
    simp

lemma mulVec_zeroPad_emb (ω : Finset (Fin N)) (D : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin ω.card → ℝ) (j : Fin ω.card) :
    (D *ᵥ zeroPad ω u) (supportEmb ω j) = (submat ω D *ᵥ u) j := by
  change dotProduct (fun i ↦ D (supportEmb ω j) i) (zeroPad ω u) =
    dotProduct (subvec ω (fun i ↦ D (supportEmb ω j) i)) u
  exact (dotProduct_subvec_zeroPad ω (fun i ↦ D (supportEmb ω j) i) u).symm

lemma dotProduct_submat_zeroPad (ω : Finset (Fin N)) (D : Matrix (Fin N) (Fin N) ℝ)
    (u v : Fin ω.card → ℝ) :
    dotProduct u (submat ω D *ᵥ v) = dotProduct (zeroPad ω u) (D *ᵥ zeroPad ω v) := by
  have h1 : submat ω D *ᵥ v = subvec ω (D *ᵥ zeroPad ω v) := by
    ext k
    exact (mulVec_zeroPad_emb ω D v k).symm
  rw [h1, dotProduct_comm u, dotProduct_subvec_zeroPad, dotProduct_comm]

end Subvectors

section SupportAndNorms

variable {N : ℕ}

/-- Coordinate support `σ(x) = {i ∈ 𝕀_N : x[i] ≠ 0}` of a vector `x : Fin N → ℝ`. -/
noncomputable def support (x : Fin N → ℝ) : Finset (Fin N) :=
  by classical exact Finset.univ.filter (fun i ↦ x i ≠ 0)

@[simp]
lemma mem_support_iff {x : Fin N → ℝ} {i : Fin N} : i ∈ support x ↔ x i ≠ 0 := by
  classical
  simp [support]

lemma support_zero : support (0 : Fin N → ℝ) = ∅ := by
  ext i
  simp

@[simp]
lemma support_eq_empty_iff {x : Fin N → ℝ} : support x = ∅ ↔ x = 0 := by
  simp [Finset.ext_iff, funext_iff]

lemma support_nonempty_iff {x : Fin N → ℝ} : (support x).Nonempty ↔ x ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty_iff]

lemma mem_supportSubspace_iff_support_subset {ω : Finset (Fin N)} {x : Fin N → ℝ} :
    x ∈ supportSubspace ω ↔ support x ⊆ ω := by
  constructor
  · intro hx i hi
    by_contra hnot
    exact (mem_support_iff.mp hi) (hx i hnot)
  · intro hsub i hi
    by_contra hne
    exact hi (hsub (mem_support_iff.mpr hne))

lemma support_zeroPad_subset (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    support (zeroPad ω u) ⊆ ω :=
  mem_supportSubspace_iff_support_subset.mp (zeroPad_mem_supportSubspace ω u)

lemma card_support_zeroPad_le (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    (support (zeroPad ω u)).card ≤ ω.card :=
  Finset.card_le_card (support_zeroPad_subset ω u)

/-- Coordinate-wise dot product over the support equals the quadratic form restricted to `submat`
whenever `support x ⊆ ω`. -/
theorem dotProduct_submat_eq_of_support_subset {ω : Finset (Fin N)} {x : Fin N → ℝ}
    (hω : support x ⊆ ω) (D : Matrix (Fin N) (Fin N) ℝ) :
    dotProduct x (D *ᵥ x) = dotProduct (subvec ω x) (submat ω D *ᵥ subvec ω x) := by
  have hx : x ∈ supportSubspace ω := mem_supportSubspace_iff_support_subset.mpr hω
  rw [dotProduct_submat_zeroPad, zeroPad_subvec_eq_of_mem_supportSubspace hx]

/-- Scalar zero/nonzero indicator `φ : ℝ → ℝ` taking `0` at `0` and `1` elsewhere. -/
noncomputable def indicator (t : ℝ) : ℝ :=
  if t = 0 then 0 else 1

@[simp]
lemma indicator_zero : indicator 0 = 0 := by simp [indicator]

lemma indicator_of_ne_zero {t : ℝ} (ht : t ≠ 0) : indicator t = 1 := by simp [indicator, ht]

lemma indicator_nonneg (t : ℝ) : 0 ≤ indicator t := by
  unfold indicator
  split_ifs <;> norm_num

/-- The `ℓ₀` pseudonorm `‖x‖₀ = |σ(x)|` cast to `ℝ`. -/
noncomputable def l0Norm (x : Fin N → ℝ) : ℝ :=
  ((support x).card : ℝ)

lemma l0Norm_def (x : Fin N → ℝ) : l0Norm x = ((support x).card : ℝ) := rfl

@[simp]
lemma l0Norm_zero : l0Norm (0 : Fin N → ℝ) = 0 := by
  simp [l0Norm, support_zero]

lemma l0Norm_nonneg (x : Fin N → ℝ) : 0 ≤ l0Norm x := Nat.cast_nonneg _

lemma l0Norm_eq_sum_indicator (x : Fin N → ℝ) :
    l0Norm x = ∑ i : Fin N, indicator (x i) := by
  classical
  simp only [l0Norm, support, indicator, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul, mul_one]

lemma one_le_l0Norm_of_ne_zero {x : Fin N → ℝ} (hx : x ≠ 0) : 1 ≤ l0Norm x := by
  have hne : (support x).Nonempty := support_nonempty_iff.mpr hx
  have hpos : 1 ≤ (support x).card := Finset.one_le_card.mpr hne
  rw [l0Norm]
  exact_mod_cast hpos

/-- The `ℓ₁` norm `‖x‖₁ = ∑_{i} |x[i]|` on `Fin N → ℝ`. -/
def l1Norm (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |x i|

lemma l1Norm_nonneg (x : Fin N → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_dotProduct_le_norm_mul_l1Norm (y x : Fin N → ℝ) :
    |dotProduct y x| ≤ ‖y‖ * l1Norm x := by
  calc
    |dotProduct y x| = |∑ i : Fin N, y i * x i| := rfl
    _ ≤ ∑ i : Fin N, |y i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |y i| * |x i| := by simp [abs_mul]
    _ ≤ ∑ i : Fin N, ‖y‖ * |x i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (abs_nonneg _)
    _ = ‖y‖ * l1Norm x := by rw [← Finset.mul_sum, l1Norm]

/-- Matrix-induced Euclidean norm `‖x‖_D = √(xᵀ D x)`. -/
noncomputable def matNorm (D : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (D *ᵥ x))

lemma matNorm_def (D : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    matNorm D x = Real.sqrt (dotProduct x (D *ᵥ x)) := rfl

lemma matNorm_nonneg (D : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    0 ≤ matNorm D x := Real.sqrt_nonneg _

@[simp]
lemma matNorm_zero (D : Matrix (Fin N) (Fin N) ℝ) : matNorm D 0 = 0 := by
  simp [matNorm]

lemma matNorm_sq {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (x : Fin N → ℝ) :
    matNorm D x ^ 2 = dotProduct x (D *ᵥ x) :=
  Real.sq_sqrt (hD.posSemidef.dotProduct_mulVec_nonneg x)

lemma matNorm_pos {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < matNorm D x :=
  Real.sqrt_pos.mpr (hD.dotProduct_mulVec_pos hx)

lemma matNorm_eq_zero_iff {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (x : Fin N → ℝ) :
    matNorm D x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (matNorm_pos hD hx).ne' h
  · rintro rfl
    exact matNorm_zero D

lemma dotProduct_mulVec_comm_of_posDef {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x y : Fin N → ℝ) :
    dotProduct x (D *ᵥ y) = dotProduct y (D *ᵥ x) := by
  have hsymm : Dᵀ = D := hD.isHermitian
  calc
    dotProduct x (D *ᵥ y) = dotProduct (x ᵥ* D) y := by rw [dotProduct_mulVec]
    _ = dotProduct (Dᵀ *ᵥ x) y := by rw [mulVec_transpose]
    _ = dotProduct (D *ᵥ x) y := by rw [hsymm]
    _ = dotProduct y (D *ᵥ x) := dotProduct_comm _ _

lemma dotProduct_mulVec_expand {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x y : Fin N → ℝ) :
    dotProduct (x + y) (D *ᵥ (x + y)) =
      dotProduct x (D *ᵥ x) + 2 * dotProduct x (D *ᵥ y) + dotProduct y (D *ᵥ y) := by
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_mulVec_comm_of_posDef hD y x]
  ring

/-- Cauchy-Schwarz inequality `|xᵀ D y| ≤ ‖x‖_D ‖y‖_D` for a positive definite matrix `D`. -/
lemma abs_dotProduct_mulVec_le_matNorm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x y : Fin N → ℝ) :
    |dotProduct x (D *ᵥ y)| ≤ matNorm D x * matNorm D y := by
  by_cases hx : x = 0
  · subst hx; simp
  have hxa : 0 < dotProduct x (D *ᵥ x) := hD.dotProduct_mulVec_pos hx
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * dotProduct x (D *ᵥ x) +
      2 * t * dotProduct x (D *ᵥ y) + dotProduct y (D *ᵥ y) := by
    intro t
    have hnn : 0 ≤ dotProduct (t • x + y) (D *ᵥ (t • x + y)) :=
      hD.posSemidef.dotProduct_mulVec_nonneg (t • x + y)
    have hexp : dotProduct (t • x + y) (D *ᵥ (t • x + y)) =
        t ^ 2 * dotProduct x (D *ᵥ x) + 2 * t * dotProduct x (D *ᵥ y) + dotProduct y (D *ᵥ y) := by
      rw [dotProduct_mulVec_expand hD, smul_dotProduct, dotProduct_comm x (D *ᵥ (t • x)),
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_comm (D *ᵥ x) x, smul_dotProduct]
      ring
    linarith
  have hspec := hquad (-(dotProduct x (D *ᵥ y) / dotProduct x (D *ᵥ x)))
  have hdisc : dotProduct x (D *ᵥ y) ^ 2 ≤ dotProduct x (D *ᵥ x) * dotProduct y (D *ᵥ y) := by
    have hmul : 0 ≤ dotProduct x (D *ᵥ x) *
        ((-(dotProduct x (D *ᵥ y) / dotProduct x (D *ᵥ x))) ^ 2 * dotProduct x (D *ᵥ x) +
          2 * (-(dotProduct x (D *ᵥ y) / dotProduct x (D *ᵥ x))) * dotProduct x (D *ᵥ y) +
          dotProduct y (D *ᵥ y)) := mul_nonneg hxa.le hspec
    have hne : dotProduct x (D *ᵥ x) ≠ 0 := hxa.ne'
    field_simp [hne] at hmul
    linarith
  have hsq : |dotProduct x (D *ᵥ y)| ^ 2 ≤ (matNorm D x * matNorm D y) ^ 2 := by
    rw [sq_abs, mul_pow, matNorm_sq hD, matNorm_sq hD]
    exact hdisc
  have h1 : 0 ≤ |dotProduct x (D *ᵥ y)| := abs_nonneg _
  have h2 : 0 ≤ matNorm D x * matNorm D y :=
    mul_nonneg (matNorm_nonneg D x) (matNorm_nonneg D y)
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Triangle inequality `‖x + y‖_D ≤ ‖x‖_D + ‖y‖_D` for `matNorm D`. -/
lemma matNorm_add_le {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (x y : Fin N → ℝ) :
    matNorm D (x + y) ≤ matNorm D x + matNorm D y := by
  have hcs := abs_dotProduct_mulVec_le_matNorm hD x y
  have hle : dotProduct x (D *ᵥ y) ≤ matNorm D x * matNorm D y := (abs_le.mp hcs).2
  have hsq : matNorm D (x + y) ^ 2 ≤ (matNorm D x + matNorm D y) ^ 2 := by
    rw [matNorm_sq hD, dotProduct_mulVec_expand hD, add_sq, matNorm_sq hD, matNorm_sq hD]
    linarith
  nlinarith [matNorm_nonneg D (x + y), matNorm_nonneg D x, matNorm_nonneg D y]

lemma matNorm_smul (D : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (x : Fin N → ℝ) :
    matNorm D (c • x) = |c| * matNorm D x := by
  rw [matNorm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show c * (c * dotProduct x (D *ᵥ x)) = c ^ 2 * dotProduct x (D *ᵥ x) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← matNorm]

lemma matNorm_neg (D : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    matNorm D (-x) = matNorm D x := by
  simpa using matNorm_smul D (-1) x

lemma matNorm_sub_le {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (x y : Fin N → ℝ) :
    matNorm D (x - y) ≤ matNorm D x + matNorm D y := by
  rw [sub_eq_add_neg, ← matNorm_neg D y]
  exact matNorm_add_le hD x (-y)

lemma abs_matNorm_sub_matNorm_le {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (x y : Fin N → ℝ) :
    |matNorm D x - matNorm D y| ≤ matNorm D (x - y) := by
  rw [abs_le]
  constructor
  · have h1 := matNorm_add_le hD x (y - x)
    rw [add_sub_cancel, ← neg_sub x y, matNorm_neg D] at h1
    linarith
  · have h1 := matNorm_add_le hD y (x - y)
    rw [add_sub_cancel] at h1
    linarith

lemma matNorm_single (D : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    matNorm D (Pi.single i 1) = Real.sqrt (D i i) := by
  classical
  simp [matNorm, dotProduct, mulVec, Pi.single_apply]

lemma matNorm_submat_subvec {ω : Finset (Fin N)} {x : Fin N → ℝ}
    (hω : support x ⊆ ω) (D : Matrix (Fin N) (Fin N) ℝ) :
    matNorm (submat ω D) (subvec ω x) = matNorm D x := by
  rw [matNorm, matNorm, dotProduct_submat_eq_of_support_subset hω D]

lemma matNorm_zeroPad (ω : Finset (Fin N)) (D : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin ω.card → ℝ) :
    matNorm D (zeroPad ω u) = matNorm (submat ω D) u := by
  rw [matNorm, matNorm, dotProduct_submat_zeroPad]

lemma posDef_inv {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) : D⁻¹.PosDef := by
  have : Invertible D := hD.isUnit.invertible
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hD.posSemidef.inv.isHermitian fun x hx ↦ ?_
  have hmul : D⁻¹ *ᵥ x ≠ 0 := by
    intro hzero
    have := congrArg (D *ᵥ ·) hzero
    rw [Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec, mulVec_zero] at this
    exact hx this
  have hpos := hD.dotProduct_mulVec_pos hmul
  have hid : dotProduct (D⁻¹ *ᵥ x) (D *ᵥ (D⁻¹ *ᵥ x)) = dotProduct x (D⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec, dotProduct_comm]
  rw [star_trivial] at hpos
  rwa [hid] at hpos

/-- Dual norm inequality `|uᵀ v| ≤ ‖u‖_{D⁻¹} ‖v‖_D` relating `D` and `D⁻¹`. -/
lemma abs_dotProduct_le_matNorm_inv_mul_matNorm {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (u v : Fin N → ℝ) :
    |dotProduct u v| ≤ matNorm D⁻¹ u * matNorm D v := by
  have : Invertible D := hD.isUnit.invertible
  have hDinv : D⁻¹.PosDef := posDef_inv hD
  have hrel : dotProduct u v = dotProduct u (D⁻¹ *ᵥ (D *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  have hnorm : matNorm D⁻¹ (D *ᵥ v) = matNorm D v := by
    rw [matNorm, matNorm, Matrix.mulVec_mulVec, inv_mul_of_invertible, one_mulVec,
      dotProduct_comm (D *ᵥ v) v]
  rw [hrel, ← hnorm]
  exact abs_dotProduct_mulVec_le_matNorm hDinv u (D *ᵥ v)

end SupportAndNorms

section Formulations

variable {N : ℕ}

/-- Ellipsoidal uncertainty set `U_{r̂} = {r ∈ ℝ^N : ‖r - r̂‖_{D⁻¹} ≤ γ}` of radius `γ` around `r̂`.
-/
noncomputable def uncertaintySet (D : Matrix (Fin N) (Fin N) ℝ) (rHat : Fin N → ℝ) (γ : ℝ) :
    Set (Fin N → ℝ) :=
  {r | matNorm D⁻¹ (r - rHat) ≤ γ}

@[simp]
lemma mem_uncertaintySet_iff {D : Matrix (Fin N) (Fin N) ℝ} {rHat r : Fin N → ℝ} {γ : ℝ} :
    r ∈ uncertaintySet D rHat γ ↔ matNorm D⁻¹ (r - rHat) ≤ γ := Iff.rfl

/-- Nominal excess return vector `𝔯 := r̂ - r_c 𝟏` relative to the risk-free return `r_c`. -/
def excessReturn (rHat : Fin N → ℝ) (rC : ℝ) : Fin N → ℝ :=
  fun i ↦ rHat i - rC

/-- Excess target return `𝔯̄ := r̄ - r_c` relative to the risk-free return `r_c`. -/
def excessTarget (rBar rC : ℝ) : ℝ :=
  rBar - rC

/-- Deterministic feasible set `𝒳 = {x ∈ ℝ^N : 𝔯ᵀ x - γ ‖x‖_D ≥ 𝔯̄}` for robust risk
minimization. -/
noncomputable def feasibleSetP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) : Set (Fin N → ℝ) :=
  {x | excessTarget rBar rC ≤ dotProduct (excessReturn rHat rC) x - γ * matNorm D x}

@[simp]
lemma mem_feasibleSetP1_iff {D : Matrix (Fin N) (Fin N) ℝ} {rBar rC : ℝ}
    {rHat x : Fin N → ℝ} {γ : ℝ} :
    x ∈ feasibleSetP1 D rBar rC rHat γ ↔
      excessTarget rBar rC ≤ dotProduct (excessReturn rHat rC) x - γ * matNorm D x := Iff.rfl

/-- Reduced feasible set `𝒳_ω = {u ∈ ℝ^{|ω|} : 𝔯_ωᵀ u - γ ‖u‖_{D_ω} ≥ 𝔯̄}` on support `ω`. -/
noncomputable def reducedFeasibleSetP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (ω : Finset (Fin N)) : Set (Fin ω.card → ℝ) :=
  {u | excessTarget rBar rC ≤
    dotProduct (subvec ω (excessReturn rHat rC)) u - γ * matNorm (submat ω D) u}

@[simp]
lemma mem_reducedFeasibleSetP1_iff {D : Matrix (Fin N) (Fin N) ℝ} {rBar rC : ℝ}
    {rHat : Fin N → ℝ} {γ : ℝ} {ω : Finset (Fin N)} {u : Fin ω.card → ℝ} :
    u ∈ reducedFeasibleSetP1 D rBar rC rHat γ ω ↔
      excessTarget rBar rC ≤
        dotProduct (subvec ω (excessReturn rHat rC)) u - γ * matNorm (submat ω D) u := Iff.rfl

/-- Sparse robust variance-minimization objective `ℱ_β(x) := xᵀ D x + β ‖x‖₀`. -/
noncomputable def objP1 (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  dotProduct x (D *ᵥ x) + β * l0Norm x

/-- Variance-budget feasible set `𝒴 := {x ∈ ℝ^N : ‖x‖_D ≤ T}` for robust return maximization. -/
noncomputable def feasibleSetP2 (D : Matrix (Fin N) (Fin N) ℝ) (T : ℝ) : Set (Fin N → ℝ) :=
  {x | matNorm D x ≤ T}

@[simp]
lemma mem_feasibleSetP2_iff {D : Matrix (Fin N) (Fin N) ℝ} {T : ℝ} {x : Fin N → ℝ} :
    x ∈ feasibleSetP2 D T ↔ matNorm D x ≤ T := Iff.rfl

/-- Reduced variance-budget feasible set `𝒴_ω = {u ∈ ℝ^{|ω|} : ‖u‖_{D_ω} ≤ T}` on support `ω`.
-/
noncomputable def reducedFeasibleSetP2 (D : Matrix (Fin N) (Fin N) ℝ) (T : ℝ)
    (ω : Finset (Fin N)) : Set (Fin ω.card → ℝ) :=
  {u | matNorm (submat ω D) u ≤ T}

@[simp]
lemma mem_reducedFeasibleSetP2_iff {D : Matrix (Fin N) (Fin N) ℝ} {T : ℝ}
    {ω : Finset (Fin N)} {u : Fin ω.card → ℝ} :
    u ∈ reducedFeasibleSetP2 D T ω ↔ matNorm (submat ω D) u ≤ T := Iff.rfl

/-- Sparse robust return-maximization objective `𝒢_β(x) := γ ‖x‖_D - 𝔯ᵀ x + β ‖x‖₀`. -/
noncomputable def objP2 (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (x : Fin N → ℝ) : ℝ :=
  γ * matNorm D x - dotProduct (excessReturn rHat rC) x + β * l0Norm x

lemma portfolio_excess_identity (rHat x : Fin N → ℝ) (rC : ℝ) :
    dotProduct rHat x + rC * (1 - ∑ i : Fin N, x i) =
      dotProduct (excessReturn rHat rC) x + rC := by
  simp only [dotProduct, excessReturn, sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
    Finset.mul_sum]
  ring

/-- Deterministic robust counterpart equivalence over the ellipsoidal uncertainty set `U_{r̂}`:
`∀ r ∈ U_{r̂}, rᵀ x + r_c (1 - 𝟏ᵀ x) ≥ r̄ ↔ 𝔯ᵀ x - γ ‖x‖_D ≥ 𝔯̄` whenever `D` is positive
definite and `γ ≥ 0`. -/
theorem robust_constraint_iff_deterministic {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat x : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ r ∈ uncertaintySet D rHat γ, rBar ≤ dotProduct r x + rC * (1 - ∑ i : Fin N, x i)) ↔
      x ∈ feasibleSetP1 D rBar rC rHat γ := by
  have : Invertible D := hD.isUnit.invertible
  have hdecomp : ∀ r : Fin N → ℝ,
      dotProduct r x + rC * (1 - ∑ i : Fin N, x i) =
        dotProduct (excessReturn rHat rC) x + rC + dotProduct (r - rHat) x := by
    intro r
    have hsplit : dotProduct r x = dotProduct rHat x + dotProduct (r - rHat) x := by
      simp [dotProduct, sub_mul, add_sub_cancel]
    rw [hsplit, add_right_comm, portfolio_excess_identity]
  constructor
  · intro hrob
    by_cases hx : x = 0
    · subst hx
      have h0 : rHat ∈ uncertaintySet D rHat γ := by simp [uncertaintySet, hγ]
      have hval := hrob rHat h0
      simp only [dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero, sub_zero, mul_one,
        zero_add] at hval
      simp only [mem_feasibleSetP1_iff, dotProduct_zero, matNorm_zero, mul_zero, sub_zero,
        excessTarget]
      linarith
    · have hnx : 0 < matNorm D x := matNorm_pos hD hx
      let δ : Fin N → ℝ := -(γ / matNorm D x) • (D *ᵥ x)
      let rStar : Fin N → ℝ := rHat + δ
      have hrStar : rStar ∈ uncertaintySet D rHat γ := by
        rw [mem_uncertaintySet_iff, add_sub_cancel_left, matNorm_smul, abs_neg,
          abs_of_nonneg (div_nonneg hγ hnx.le), matNorm, matNorm, Matrix.mulVec_mulVec,
          inv_mul_of_invertible, one_mulVec, dotProduct_comm (D *ᵥ x) x, ← matNorm,
          div_mul_cancel₀ _ hnx.ne']
      have hdot : dotProduct δ x = -γ * matNorm D x := by
        simp only [δ, smul_dotProduct, smul_eq_mul]
        rw [dotProduct_comm, ← matNorm_sq hD x]
        field_simp [hnx.ne']
      have hmin := hrob rStar hrStar
      rw [hdecomp rStar, add_sub_cancel_left, hdot] at hmin
      rw [mem_feasibleSetP1_iff]
      dsimp only [excessTarget]
      linarith
  · intro hdet r hr
    rw [hdecomp r]
    rw [mem_feasibleSetP1_iff] at hdet
    dsimp only [excessTarget] at hdet
    have hcs := abs_dotProduct_le_matNorm_inv_mul_matNorm hD (r - rHat) x
    have hlow : -(matNorm D⁻¹ (r - rHat) * matNorm D x) ≤ dotProduct (r - rHat) x :=
      (abs_le.mp hcs).1
    have hbound : -(γ * matNorm D x) ≤ -(matNorm D⁻¹ (r - rHat) * matNorm D x) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hr (matNorm_nonneg D x))
    linarith

/-- Equivalence between the semi-infinite robust target-return constraint (with an explicit
risk-free allocation scalar `x_c` summing to `1`) and membership in the deterministic convex set
`𝒳` whenever `D` is positive definite and `γ ≥ 0`. -/
theorem semiInfinite_riskMin_iff_P1_unreg {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) (rHat : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin N → ℝ) :
    (∃ xc : ℝ, (∑ i : Fin N, x i) + xc = 1 ∧
      ∀ r ∈ uncertaintySet D rHat γ, rBar ≤ dotProduct r x + rC * xc) ↔
      x ∈ feasibleSetP1 D rBar rC rHat γ := by
  rw [← robust_constraint_iff_deterministic hD rBar rC rHat x hγ]
  constructor
  · rintro ⟨xc, hsum, hrob⟩
    have hxc : xc = 1 - ∑ i : Fin N, x i := by linarith
    simpa [hxc] using hrob
  · intro hrob
    exact ⟨1 - ∑ i : Fin N, x i, by ring, hrob⟩

/-- Equivalence between the semi-infinite worst-case portfolio return lower bound over `U_{r̂}` and
the deterministic closed-form bound `v ≤ 𝔯ᵀ x + r_c - γ ‖x‖_D` for `D` positive definite and
`γ ≥ 0`. -/
theorem semiInfinite_returnMax_iff_P2_unreg {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat x : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (v : ℝ) :
    (∀ r ∈ uncertaintySet D rHat γ, v ≤ dotProduct r x + (1 - ∑ i : Fin N, x i) * rC) ↔
      v ≤ dotProduct (excessReturn rHat rC) x + rC - γ * matNorm D x := by
  have hmul : ∀ r : Fin N → ℝ,
      dotProduct r x + (1 - ∑ i : Fin N, x i) * rC =
        dotProduct r x + rC * (1 - ∑ i : Fin N, x i) := fun _ ↦ by ring
  simp_rw [hmul]
  rw [robust_constraint_iff_deterministic hD v rC rHat x hγ, mem_feasibleSetP1_iff]
  dsimp only [excessTarget]
  constructor <;> intro h <;> linarith

end Formulations

end Papers.arxiv_2609_11749
