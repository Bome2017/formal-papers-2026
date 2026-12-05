module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2607_11239.Defs
public import Papers.arxiv_2607_11239.Framework

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Outer Convergence Setup, Normal Cone, Lemmas 4–5, and Tangent-Cone Criticality

Section 3.2 prerequisites, Lemmas 4–5, and the tangent-cone criticality comparison for
Pierre Borie, Fabian Bastin, and Stéphane Dellacherie, "An augmented Lagrangian algorithm for
constrained nonlinear least-squares" (`arXiv:2607.11239`).

## Main declarations

- `Papers.arxiv_2607_11239.mem_normalCone_linearPolyhedron_iff`: explicit multiplier
  representation of the normal cone `N_Ω(x)` for `Ω = {x | A x = b, l ≤ x ≤ u}` (Eq. 44).
- `Papers.arxiv_2607_11239.inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace`:
  orthogonality between `N_Ω(x)` and the active-bound tangent subspace `T(x)`.
- `Papers.arxiv_2607_11239.isCriticalPoint_iff_neg_gradient_mem_normalCone`: equivalence of
  first-order criticality with `-∇_x L(x_*, λ_*) ∈ N_Ω(x_*)`.
- `Papers.arxiv_2607_11239.lemma_bound_proj_algrad_sol_nullspace`: **Lemma 4**, bounding
  `‖P_{T(x_*)} g_K‖ ≤ ω_K` for sufficiently large `K ∈ KSet`.
- `Papers.arxiv_2607_11239.lemma_behavior_multipliers`: **Lemma 5** (CGT Lemma 14.4.1),
  proving `‖λ_K‖ / μ_K → 0` whenever `μ_K → ∞` under standard Lean axioms.
- `norm_metricProj_sub_le_norm_projectedGradient_linearPolyhedron`,
  `projectedGradient_eq_neg_starProjection_tangentSubspace_of_sign`,
  `norm_projectedGradient_eq_norm_starProjection_tangentSubspace_of_sign`,
  `norm_projectedGradient_ne_norm_starProjection_without_sign_counterexample`
  (in `Papers.arxiv_2607_11239`): tangent-cone criticality comparison and sharpness witness.

## Source correspondence

- `main.tex`: `\label{eq:normal_cone}`,
  and the Section 3.2 tangent-cone criticality discussion.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2607_11239

/-! ### 1. Normal Cone Representation (Eq. 44) and Tangent-Subspace Orthogonality -/

section NormalCone

private lemma row_inner_eq_mulVec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪WithLp.toLp 2 (A i), x⟫_ℝ = (A *ᵥ x.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma inner_toLp_transpose_mulVec_eq_dot {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ξ : Fin m → ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (Aᵀ *ᵥ ξ), d⟫_ℝ = ξ ⬝ᵥ (A *ᵥ d.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change d.ofLp ⬝ᵥ (Aᵀ *ᵥ ξ) = ξ ⬝ᵥ (A *ᵥ d.ofLp)
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]

/-- Explicit multiplier cone predicate for `N_Ω(x)`. -/
private def normalConeExplicit {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (ξ : Fin m → ℝ) (σPlus σMinus : Fin n → ℝ),
    (∀ i ∈ activeUpperBounds u x, 0 ≤ σPlus i) ∧
    (∀ i ∈ activeLowerBounds l x, 0 ≤ σMinus i) ∧
    v = WithLp.toLp 2 (Aᵀ *ᵥ ξ) +
      ∑ i ∈ activeUpperBounds u x, σPlus i • EuclideanSpace.single i 1 -
      ∑ i ∈ activeLowerBounds l x, σMinus i • EuclideanSpace.single i 1

private lemma normalConeExplicit_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    normalConeExplicit A l u x 0 :=
  ⟨0, 0, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, by simp⟩

private lemma normalConeExplicit_add {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {l u : Fin n → EReal} {x v₁ v₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : normalConeExplicit A l u x v₁) (h₂ : normalConeExplicit A l u x v₂) :
    normalConeExplicit A l u x (v₁ + v₂) := by
  obtain ⟨ξ₁, σp₁, σm₁, hp₁, hm₁, rfl⟩ := h₁
  obtain ⟨ξ₂, σp₂, σm₂, hp₂, hm₂, rfl⟩ := h₂
  refine ⟨ξ₁ + ξ₂, σp₁ + σp₂, σm₁ + σm₂,
    fun i hi ↦ add_nonneg (hp₁ i hi) (hp₂ i hi),
    fun i hi ↦ add_nonneg (hm₁ i hi) (hm₂ i hi), ?_⟩
  have hA : WithLp.toLp 2 (Aᵀ *ᵥ (ξ₁ + ξ₂)) =
      WithLp.toLp 2 (Aᵀ *ᵥ ξ₁) + WithLp.toLp 2 (Aᵀ *ᵥ ξ₂) := by
    rw [mulVec_add, WithLp.toLp_add]
  have hp : ∑ i ∈ activeUpperBounds u x, (σp₁ + σp₂) i • EuclideanSpace.single i (1 : ℝ) =
      (∑ i ∈ activeUpperBounds u x, σp₁ i • EuclideanSpace.single i 1) +
        ∑ i ∈ activeUpperBounds u x, σp₂ i • EuclideanSpace.single i 1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [add_smul]
  have hm : ∑ i ∈ activeLowerBounds l x, (σm₁ + σm₂) i • EuclideanSpace.single i (1 : ℝ) =
      (∑ i ∈ activeLowerBounds l x, σm₁ i • EuclideanSpace.single i 1) +
        ∑ i ∈ activeLowerBounds l x, σm₂ i • EuclideanSpace.single i 1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [add_smul]
  rw [hA, hp, hm]; abel

private lemma normalConeExplicit_smul {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {l u : Fin n → EReal} {x v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hv : normalConeExplicit A l u x v) :
    normalConeExplicit A l u x (t • v) := by
  obtain ⟨ξ, σp, σm, hp, hm, rfl⟩ := hv
  refine ⟨t • ξ, t • σp, t • σm,
    fun i hi ↦ mul_nonneg ht (hp i hi),
    fun i hi ↦ mul_nonneg ht (hm i hi), ?_⟩
  have hA : WithLp.toLp 2 (Aᵀ *ᵥ (t • ξ)) = t • WithLp.toLp 2 (Aᵀ *ᵥ ξ) := by
    rw [mulVec_smul, WithLp.toLp_smul]
  have hsp : ∑ i ∈ activeUpperBounds u x, (t • σp) i • EuclideanSpace.single i (1 : ℝ) =
      t • ∑ i ∈ activeUpperBounds u x, σp i • EuclideanSpace.single i 1 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
  have hsm : ∑ i ∈ activeLowerBounds l x, (t • σm) i • EuclideanSpace.single i (1 : ℝ) =
      t • ∑ i ∈ activeLowerBounds l x, σm i • EuclideanSpace.single i 1 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
  rw [hA, hsp, hsm, smul_sub, smul_add]

private lemma normalConeExplicit_row {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (s : ℝ) :
    normalConeExplicit A l u x (s • WithLp.toLp 2 (A i)) := by
  classical
  refine ⟨Pi.single i s, 0, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_⟩
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_zero]
  apply WithLp.ofLp_injective 2; ext j
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hki; simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma normalConeExplicit_upper {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj : j ∈ activeUpperBounds u x) :
    normalConeExplicit A l u x (EuclideanSpace.single j 1) := by
  classical
  refine ⟨0, Pi.single j 1, 0,
    fun i _ ↦ by by_cases h : i = j <;> simp [h], fun _ _ ↦ le_rfl, ?_⟩
  simp only [mulVec_zero, WithLp.toLp_zero, zero_add, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd hj h

private lemma normalConeExplicit_lower {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (x : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj : j ∈ activeLowerBounds l x) :
    normalConeExplicit A l u x (-EuclideanSpace.single j 1) := by
  classical
  refine ⟨0, 0, Pi.single j 1, fun _ _ ↦ le_rfl,
    fun i _ ↦ by by_cases h : i = j <;> simp [h], ?_⟩
  simp only [mulVec_zero, WithLp.toLp_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, zero_sub]
  congr 1; rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd hj h

/-- **Eq. (44)**: explicit multiplier representation of the normal cone
`N_Ω(x)` at a feasible point `x ∈ Ω = linearPolyhedron A b l u`. -/
theorem mem_normalCone_linearPolyhedron_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u) :
    v ∈ Optimization.normalCone (linearPolyhedron A b l u) x ↔
      ∃ (ξ : Fin m → ℝ) (σPlus σMinus : Fin n → ℝ),
        (∀ i ∈ activeUpperBounds u x, 0 ≤ σPlus i) ∧
        (∀ i ∈ activeLowerBounds l x, 0 ≤ σMinus i) ∧
        v = WithLp.toLp 2 (Aᵀ *ᵥ ξ) +
          ∑ i ∈ activeUpperBounds u x, σPlus i • EuclideanSpace.single i 1 -
          ∑ i ∈ activeLowerBounds l x, σMinus i • EuclideanSpace.single i 1 := by
  classical
  constructor
  · intro hv
    have hl_ne_top : ∀ j : Fin n, l j ≠ ⊤ := fun j htop ↦ by
      have hle := (hx.2 j).1
      rw [htop] at hle
      exact not_le_of_gt (EReal.coe_lt_top (x j)) hle
    have hu_ne_bot : ∀ j : Fin n, u j ≠ ⊥ := fun j hbot ↦ by
      have hle := (hx.2 j).2
      rw [hbot] at hle
      exact not_le_of_gt (EReal.bot_lt_coe (x j)) hle
    let eqPos : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Finset.univ.image fun i : Fin m ↦ (WithLp.toLp 2 (A i), b i)
    let eqNeg : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Finset.univ.image fun i : Fin m ↦ (-WithLp.toLp 2 (A i), -(b i))
    let lbSet : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (Finset.univ.filter fun j : Fin n ↦ l j ≠ ⊥).image
        fun j : Fin n ↦ (-EuclideanSpace.single j (1 : ℝ), -(l j).toReal)
    let ubSet : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (Finset.univ.filter fun j : Fin n ↦ u j ≠ ⊤).image
        fun j : Fin n ↦ (EuclideanSpace.single j (1 : ℝ), (u j).toReal)
    let R : Optimization.PolyhedralRep (EuclideanSpace ℝ (Fin n)) :=
      ⟨eqPos ∪ eqNeg ∪ lbSet ∪ ubSet⟩
    have hcar : R.carrier = linearPolyhedron A b l u := by
      ext y
      simp only [Optimization.PolyhedralRep.mem_carrier_iff, R, eqPos, eqNeg, lbSet, ubSet,
        Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        mem_linearPolyhedron_iff]
      constructor
      · intro h
        refine ⟨funext fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
        · have h1 := h (WithLp.toLp 2 (A i), b i) (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
          have h2 := h (-WithLp.toLp 2 (A i), -(b i)) (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
          rw [row_inner_eq_mulVec] at h1
          rw [inner_neg_left, row_inner_eq_mulVec, neg_le_neg_iff] at h2
          exact le_antisymm h1 h2
        · by_cases hlb : l j = ⊥
          · simp [hlb]
          · have hle := h (-EuclideanSpace.single j (1 : ℝ), -(l j).toReal)
              (Or.inl (Or.inr ⟨j, hlb, rfl⟩))
            rw [inner_neg_left, EuclideanSpace.inner_single_left] at hle
            simp only [conj_trivial, one_mul, neg_le_neg_iff] at hle
            rw [← EReal.coe_toReal (hl_ne_top j) hlb]
            exact EReal.coe_le_coe_iff.mpr hle
        · by_cases hub : u j = ⊤
          · simp [hub]
          · have hle := h (EuclideanSpace.single j (1 : ℝ), (u j).toReal)
              (Or.inr ⟨j, hub, rfl⟩)
            rw [EuclideanSpace.inner_single_left] at hle
            simp only [conj_trivial, one_mul] at hle
            rw [← EReal.coe_toReal hub (hu_ne_bot j)]
            exact EReal.coe_le_coe_iff.mpr hle
      · rintro ⟨hAy, hlu⟩ c (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, hlb, rfl⟩) | ⟨j, hub, rfl⟩)
        · rw [row_inner_eq_mulVec, hAy]
        · rw [inner_neg_left, row_inner_eq_mulVec, hAy, neg_le_neg_iff]
        · rw [inner_neg_left, EuclideanSpace.inner_single_left]
          simp only [conj_trivial, one_mul, neg_le_neg_iff]
          have hle := (hlu j).1
          rw [← EReal.coe_toReal (hl_ne_top j) hlb] at hle
          exact EReal.coe_le_coe_iff.mp hle
        · rw [EuclideanSpace.inner_single_left]
          simp only [conj_trivial, one_mul]
          have hle := (hlu j).2
          rw [← EReal.coe_toReal hub (hu_ne_bot j)] at hle
          exact EReal.coe_le_coe_iff.mp hle
    have hxR : x ∈ R.carrier := hcar.symm ▸ hx
    have hvR : v ∈ Optimization.normalCone R.carrier x := hcar.symm ▸ hv
    obtain ⟨μ, hμ_nn, hμ_sum⟩ := (R.mem_normalCone_iff_exists_nonneg_sum hxR).mp hvR
    rw [← hμ_sum]
    change normalConeExplicit A l u x (∑ c ∈ R.activeConstraints x, μ c • c.1)
    refine Finset.sum_induction _ (fun w ↦ normalConeExplicit A l u x w)
      (fun _ _ ha hb ↦ normalConeExplicit_add ha hb) (normalConeExplicit_zero A l u x) ?_
    intro c hc
    have hcmem : c ∈ R.constraints := by
      rw [Optimization.PolyhedralRep.mem_activeConstraints_iff] at hc
      exact hc.1
    have hceq : ⟪c.1, x⟫_ℝ = c.2 := by
      rw [Optimization.PolyhedralRep.mem_activeConstraints_iff] at hc
      exact hc.2
    refine normalConeExplicit_smul (hμ_nn c hc) ?_
    simp only [R, eqPos, eqNeg, lbSet, ubSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter] at hcmem
    rcases hcmem with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, hlb, rfl⟩) | ⟨j, hub, rfl⟩)
    · simpa using normalConeExplicit_row A l u x i 1
    · simpa using normalConeExplicit_row A l u x i (-1)
    · have hj : j ∈ activeLowerBounds l x := by
        rw [mem_activeLowerBounds_iff]
        rw [inner_neg_left, EuclideanSpace.inner_single_left] at hceq
        simp only [conj_trivial, one_mul, neg_inj] at hceq
        rw [hceq, EReal.coe_toReal (hl_ne_top j) hlb]
      exact normalConeExplicit_lower A l u x hj
    · have hj : j ∈ activeUpperBounds u x := by
        rw [mem_activeUpperBounds_iff]
        rw [EuclideanSpace.inner_single_left] at hceq
        simp only [conj_trivial, one_mul] at hceq
        rw [hceq, EReal.coe_toReal hub (hu_ne_bot j)]
      exact normalConeExplicit_upper A l u x hj
  · rintro ⟨ξ, σPlus, σMinus, hσp, hσm, rfl⟩
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [inner_sub_left, inner_add_left, inner_toLp_transpose_mulVec_eq_dot,
      WithLp.ofLp_sub, mulVec_sub, hy.1, hx.1, sub_self, dotProduct_zero, zero_add,
      sum_inner, sum_inner]
    have hp_le : ∑ i ∈ activeUpperBounds u x,
        ⟪σPlus i • EuclideanSpace.single i (1 : ℝ), y - x⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul, PiLp.sub_apply]
      have hyx : y i ≤ x i := by
        have h1 : (y i : EReal) ≤ u i := (hy.2 i).2
        have h2 : (x i : EReal) = u i := (mem_activeUpperBounds_iff).mp hi
        rw [← h2] at h1
        exact EReal.coe_le_coe_iff.mp h1
      exact mul_nonpos_of_nonneg_of_nonpos (hσp i hi) (sub_nonpos.mpr hyx)
    have hm_ge : 0 ≤ ∑ i ∈ activeLowerBounds l x,
        ⟪σMinus i • EuclideanSpace.single i (1 : ℝ), y - x⟫_ℝ := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul, PiLp.sub_apply]
      have hxy : x i ≤ y i := by
        have h1 : l i ≤ (y i : EReal) := (hy.2 i).1
        have h2 : (x i : EReal) = l i := (mem_activeLowerBounds_iff).mp hi
        rw [← h2] at h1
        exact EReal.coe_le_coe_iff.mp h1
      exact mul_nonneg (hσm i hi) (sub_nonneg.mpr hxy)
    linarith

/-- Every vector in `N_Ω(x)` is orthogonal to the active-bound tangent subspace `T(x)`. -/
theorem inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x v d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u)
    (hv : v ∈ Optimization.normalCone (linearPolyhedron A b l u) x)
    (hd : d ∈ tangentSubspace A l u x) :
    ⟪v, d⟫_ℝ = 0 := by
  obtain ⟨ξ, σPlus, σMinus, _, _, rfl⟩ := (mem_normalCone_linearPolyhedron_iff hx).mp hv
  rw [inner_sub_left, inner_add_left, inner_toLp_transpose_mulVec_eq_dot, hd.1, dotProduct_zero,
    zero_add, sum_inner, sum_inner]
  have hp : ∑ i ∈ activeUpperBounds u x, ⟪σPlus i • EuclideanSpace.single i (1 : ℝ), d⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    have hdi : d i = 0 := hd.2 i (Finset.mem_union_left _ hi)
    simp [hdi]
  have hm : ∑ i ∈ activeLowerBounds l x, ⟪σMinus i • EuclideanSpace.single i (1 : ℝ), d⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    have hdi : d i = 0 := hd.2 i (Finset.mem_union_right _ hi)
    simp [hdi]
  rw [hp, hm, sub_zero]

/-- The active-bound tangent subspace `T(x)` is contained in the Bouligand tangent cone `T_Ω(x)`. -/
theorem tangentSubspace_subset_bouligandTangentCone {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u) :
    (tangentSubspace A l u x : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Optimization.bouligandTangentCone (linearPolyhedron A b l u) x := by
  intro d hd
  rw [← Optimization.polarCone_normalCone_eq_bouligandTangentCone
    (convex_linearPolyhedron A b l u) hx, Optimization.mem_polarCone_iff]
  intro v hv
  rw [real_inner_comm, inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace hx hv hd]

end NormalCone

/-! ### 2. First-Order Criticality Normal-Cone Equivalence -/

section CriticalityEquivalence

/-- Section 3.2 normal-cone characterization of first-order criticality: `IsCriticalPoint` holds
iff `xStar ∈ Ω`, `c(xStar) = 0`, and `-∇_x L(xStar, lamStar) ∈ N_Ω(xStar)`. -/
theorem isCriticalPoint_iff_neg_gradient_mem_normalCone {n nR nC m : ℕ}
    (P : CNLSProblem n nR nC m) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin nC)) :
    IsCriticalPoint P xStar lamStar ↔
      xStar ∈ linearPolyhedron P.A P.b P.l P.u ∧ P.c xStar = 0 ∧
        -gradient (fun x ↦ lagrangian P.r P.c x lamStar) xStar ∈
          Optimization.normalCone (linearPolyhedron P.A P.b P.l P.u) xStar := by
  rw [isCriticalPoint_iff]
  constructor
  · rintro ⟨hx, hc, hproj⟩
    exact ⟨hx, hc, ((isCriticalPoint_tfae P hx lamStar).out 1 3).mp hproj⟩
  · rintro ⟨hx, hc, hnc⟩
    exact ⟨hx, hc, ((isCriticalPoint_tfae P hx lamStar).out 1 3).mpr hnc⟩

end CriticalityEquivalence

/-! ### 3. Lemma 4: Reduced Gradient Norm Bound in `T(x_*)` -/

section Lemma4

private lemma norm_starProjection_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hUV : U ≤ V) (g : E) :
    ‖U.starProjection g‖ ≤ ‖V.starProjection g‖ := by
  have hcomp : U.starProjection (V.starProjection g) = U.starProjection g := by
    have hdiff : g - V.starProjection g ∈ Uᗮ :=
      Submodule.orthogonal_le hUV (Submodule.sub_starProjection_mem_orthogonal g)
    have hzero : U.starProjection (g - V.starProjection g) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff U).mpr hdiff
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm
  rw [← hcomp]
  exact Submodule.norm_starProjection_apply_le U (V.starProjection g)

private lemma eventually_ereal_ne_of_tendsto {α : Type*} {l : Filter α}
    {f : α → ℝ} {a : ℝ} (hf : Tendsto f l (𝓝 a)) {b : EReal} (hab : (a : EReal) ≠ b) :
    ∀ᶠ k in l, (f k : EReal) ≠ b := by
  cases b using EReal.rec with
  | bot => exact Eventually.of_forall fun k ↦ EReal.coe_ne_bot (f k)
  | top => exact Eventually.of_forall fun k ↦ EReal.coe_ne_top (f k)
  | coe r =>
    have har : a ≠ r := fun h ↦ hab (by rw [h])
    have hne : ∀ᶠ k in l, f k ≠ r := hf.eventually (isOpen_ne.mem_nhds har)
    exact hne.mono fun k hk hEq ↦ hk (EReal.coe_eq_coe_iff.mp hEq)

/-- **Lemma 4**: if `(x_K)_{K ∈ KSet} ⊆ Ω`
converges to `x_*` and satisfies `‖P_Ω[x_K - g_K] - x_K‖ ≤ ω_K` with `ω_K → 0` along `KSet`,
then `‖P_{T(x_*)} g_K‖ ≤ ω_K` for all sufficiently large `K ∈ KSet`. -/
theorem lemma_bound_proj_algrad_sol_nullspace {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {KSet : Set ℕ} {xSeq gSeq : ℕ → EuclideanSpace ℝ (Fin n)} {omegaSeq : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxMem : ∀ K ∈ KSet, xSeq K ∈ linearPolyhedron A b l u)
    (hxLim : Tendsto xSeq (atTop ⊓ 𝓟 KSet) (𝓝 xStar))
    (hcrit : ∀ K ∈ KSet,
      ‖Optimization.metricProj (linearPolyhedron A b l u) (xSeq K - gSeq K) - xSeq K‖ ≤
        omegaSeq K)
    (hωLim : Tendsto omegaSeq (atTop ⊓ 𝓟 KSet) (𝓝 0)) :
    ∃ K₀ : ℕ, ∀ K ∈ KSet, K₀ ≤ K →
      ‖(tangentSubspace A l u xStar).starProjection (gSeq K)‖ ≤ omegaSeq K := by
  let Ω := linearPolyhedron A b l u
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun K ↦ Optimization.metricProj Ω (xSeq K - gSeq K)
  let F : Filter ℕ := atTop ⊓ 𝓟 KSet
  have hvLim : Tendsto v F (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsumLim : Tendsto (fun K ↦ omegaSeq K + ‖xSeq K - xStar‖) F (𝓝 0) := by
      simpa using hωLim.add (tendsto_iff_norm_sub_tendsto_zero.mp hxLim)
    refine squeeze_zero_norm' ?_ hsumLim
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self KSet)] with K hK
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖v K - xStar‖ = ‖(v K - xSeq K) + (xSeq K - xStar)‖ := by abel_nf
      _ ≤ ‖v K - xSeq K‖ + ‖xSeq K - xStar‖ := norm_add_le _ _
      _ ≤ omegaSeq K + ‖xSeq K - xStar‖ := add_le_add_left (hcrit K hK) _
  have hactEv : ∀ᶠ K in F, activeBounds l u (v K) ⊆ activeBounds l u xStar := by
    have hcoord : ∀ i : Fin n, ∀ᶠ K in F,
        i ∈ activeBounds l u (v K) → i ∈ activeBounds l u xStar := by
      intro i
      by_cases hi : i ∈ activeBounds l u xStar
      · exact Eventually.of_forall fun _ _ ↦ hi
      · rw [mem_activeBounds_iff, not_or] at hi
        have hvi : Tendsto (fun K ↦ v K i) F (𝓝 (xStar i)) :=
          ((EuclideanSpace.proj i).continuous.tendsto xStar).comp hvLim
        have hu := eventually_ereal_ne_of_tendsto hvi hi.1
        have hl := eventually_ereal_ne_of_tendsto hvi hi.2
        filter_upwards [hu, hl] with K hKu hKl hmem
        rw [mem_activeBounds_iff] at hmem
        exact False.elim (hmem.elim hKu hKl)
    exact (Filter.eventually_all.mpr hcoord).mono fun K hK i hi ↦ hK i hi
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hactEv
  obtain ⟨K₀, hK₀⟩ := hactEv
  refine ⟨K₀, fun K hK hKge ↦ ?_⟩
  have hsub : activeBounds l u (v K) ⊆ activeBounds l u xStar := hK₀ K hKge hK
  have hTle : tangentSubspace A l u xStar ≤ tangentSubspace A l u (v K) :=
    tangentSubspaceOfAct_antitone A hsub
  have hvMem : v K ∈ Ω :=
    Optimization.metricProj_mem ⟨xSeq K, hxMem K hK⟩
      (isClosed_linearPolyhedron A b l u) (convex_linearPolyhedron A b l u) (xSeq K - gSeq K)
  let dK : EuclideanSpace ℝ (Fin n) := v K - xSeq K
  have hnc : -(gSeq K + dK) ∈ Optimization.normalCone Ω (v K) := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hvMem, fun y hy ↦ ?_⟩
    have hvar := Optimization.inner_sub_metricProj_le_zero ⟨xSeq K, hxMem K hK⟩
      (isClosed_linearPolyhedron A b l u) (convex_linearPolyhedron A b l u) (xSeq K - gSeq K) hy
    have heq : xSeq K - gSeq K - v K = -(gSeq K + dK) := by
      dsimp only [dK]
      abel
    rwa [← heq]
  have horth : gSeq K + dK ∈ (tangentSubspace A l u (v K))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have h0 := inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace hvMem hnc hw
    rw [inner_neg_left, neg_eq_zero, real_inner_comm] at h0
    exact h0
  have hproj0 : (tangentSubspace A l u (v K)).starProjection (gSeq K + dK) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr horth
  have hprojEq : (tangentSubspace A l u (v K)).starProjection (gSeq K) =
      -((tangentSubspace A l u (v K)).starProjection dK) := by
    rw [map_add] at hproj0
    exact eq_neg_of_add_eq_zero_left hproj0
  calc ‖(tangentSubspace A l u xStar).starProjection (gSeq K)‖
      ≤ ‖(tangentSubspace A l u (v K)).starProjection (gSeq K)‖ :=
        norm_starProjection_mono hTle (gSeq K)
    _ = ‖(tangentSubspace A l u (v K)).starProjection dK‖ := by rw [hprojEq, norm_neg]
    _ ≤ ‖dK‖ := Submodule.norm_starProjection_apply_le _ dK
    _ ≤ omegaSeq K := hcrit K hK

end Lemma4

/-! ### 4. Lemma 5: Asymptotic Ratio `‖λ_K‖ / μ_K → 0` -/

section Lemma5

/-- Auxiliary geometric-sum limit: for `τ > 1` and `κ > 0`,
`(∑ i ∈ range J, (τ ^ (1 - κ)) ^ (i + 1)) / τ ^ J → 0` as `J → ∞`. -/
private lemma tendsto_geom_sum_rpow_div_pow_zero {τ κ : ℝ} (hτ : 1 < τ) (hκ : 0 < κ) :
    Tendsto (fun J : ℕ ↦ (∑ i ∈ Finset.range J, (τ ^ (1 - κ)) ^ (i + 1)) / τ ^ J)
      atTop (𝓝 0) := by
  have hτ_pos : 0 < τ := lt_trans zero_lt_one hτ
  let q : ℝ := τ ^ (1 - κ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hτ_pos (1 - κ)
  have hnonneg : ∀ J : ℕ, 0 ≤ (∑ i ∈ Finset.range J, q ^ (i + 1)) / τ ^ J := fun J ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_pos.le _) (pow_nonneg hτ_pos.le J)
  rcases lt_trichotomy κ 1 with hκ_lt | rfl | hκ_gt
  · have hq_gt_one : 1 < q := by
      simpa [q] using Real.rpow_lt_rpow_of_exponent_lt hτ (show (0 : ℝ) < 1 - κ by linarith)
    have hq_lt_τ : q < τ := by
      simpa [q] using Real.rpow_lt_rpow_of_exponent_lt hτ (show 1 - κ < 1 by linarith)
    have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
    have hlim : Tendsto (fun J : ℕ ↦ (q / (q - 1)) * (q / τ) ^ J) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hq_pos.le hτ_pos.le) ((div_lt_one hτ_pos).mpr hq_lt_τ)).const_mul
          (q / (q - 1))
    refine squeeze_zero hnonneg (fun J ↦ ?_) hlim
    have hsum : ∑ i ∈ Finset.range J, q ^ (i + 1) = q * ((q ^ J - 1) / (q - 1)) := by
      have hfactor : ∑ i ∈ Finset.range J, q ^ (i + 1) = q * ∑ i ∈ Finset.range J, q ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hfactor, geom_sum_eq (ne_of_gt hq_gt_one)]
    have hle : ∑ i ∈ Finset.range J, q ^ (i + 1) ≤ (q / (q - 1)) * q ^ J := by
      rw [hsum]
      have h1 : (q ^ J - 1) / (q - 1) ≤ q ^ J / (q - 1) :=
        div_le_div_of_nonneg_right (by linarith) hq_sub_pos.le
      calc q * ((q ^ J - 1) / (q - 1)) ≤ q * (q ^ J / (q - 1)) :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
        _ = (q / (q - 1)) * q ^ J := by ring
    calc (∑ i ∈ Finset.range J, q ^ (i + 1)) / τ ^ J
        ≤ ((q / (q - 1)) * q ^ J) / τ ^ J :=
          div_le_div_of_nonneg_right hle (pow_nonneg hτ_pos.le J)
      _ = (q / (q - 1)) * (q / τ) ^ J := by rw [div_pow]; ring
  · have hq_eq : q = 1 := by simp [q]
    have hsimp : (fun J : ℕ ↦ (∑ i ∈ Finset.range J, q ^ (i + 1)) / τ ^ J) =
        fun J : ℕ ↦ (J : ℝ) ^ 1 / τ ^ J := by
      ext J
      simp [hq_eq]
    rw [hsimp]
    exact tendsto_pow_const_div_const_pow_of_one_lt 1 hτ
  · have hq_lt_one : q < 1 := by
      simpa [q] using Real.rpow_lt_rpow_of_exponent_lt hτ (show 1 - κ < 0 by linarith)
    have hone_sub_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
    have hlim : Tendsto (fun J : ℕ ↦ (q / (1 - q)) * (τ⁻¹) ^ J) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hτ_pos.le) (inv_lt_one_of_one_lt₀ hτ)).const_mul (q / (1 - q))
    refine squeeze_zero hnonneg (fun J ↦ ?_) hlim
    have hsum : ∑ i ∈ Finset.range J, q ^ (i + 1) = q * ((1 - q ^ J) / (1 - q)) := by
      have hfactor : ∑ i ∈ Finset.range J, q ^ (i + 1) = q * ∑ i ∈ Finset.range J, q ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hfactor, geom_sum_eq (ne_of_lt hq_lt_one)]
      have hne : 1 - q ≠ 0 := ne_of_gt hone_sub_pos
      have hne' : q - 1 ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    have hle : ∑ i ∈ Finset.range J, q ^ (i + 1) ≤ q / (1 - q) := by
      rw [hsum]
      have h1 : (1 - q ^ J) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le J]) hone_sub_pos.le
      calc q * ((1 - q ^ J) / (1 - q)) ≤ q * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
        _ = q / (1 - q) := by ring
    calc (∑ i ∈ Finset.range J, q ^ (i + 1)) / τ ^ J
        ≤ (q / (1 - q)) / τ ^ J := div_le_div_of_nonneg_right hle (pow_nonneg hτ_pos.le J)
      _ = (q / (1 - q)) * (τ⁻¹) ^ J := by rw [inv_pow, div_eq_mul_inv]

/-- **Lemma 5** (`\label{lemma:behavior_multipliers}`, Lemma 14.4.1 of Conn–Gould–Toint):
if `μ_K → ∞` along an Algorithm 1 trace, then `‖λ_K‖ / μ_K → 0`. -/
theorem lemma_behavior_multipliers {n nR nC m : ℕ} {P : CNLSProblem n nR nC m}
    {params : OuterALParams} (tr : OuterALTrace P params)
    (hmu : Tendsto tr.muSeq atTop atTop) :
    Tendsto (fun K ↦ ‖tr.lamSeq K‖ / tr.muSeq K) atTop (𝓝 0) := by
  have hτ : 1 < params.tau := params.one_lt_tau
  have hτ_pos : 0 < params.tau := lt_trans zero_lt_one hτ
  have h2_ev : ∀ᶠ K in atTop, (2 : ℝ) ≤ tr.muSeq K := hmu.eventually_ge_atTop 2
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp h2_ev
  let μ₁ : ℝ := tr.muSeq K₁
  have hμ₁_ge : (2 : ℝ) ≤ μ₁ := hK₁ K₁ le_rfl
  have hμ₁_pos : 0 < μ₁ := by linarith
  let r : ℝ := (2 : ℝ) ^ (-params.betaEta)
  have hr_lt : r < 1 := by
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -params.betaEta < 0 by linarith [params.betaEta_pos])
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  let C : ℝ := params.eta / (1 - r)
  have hC_pos : 0 < C := div_pos params.eta_pos h1r_pos
  -- Count penalty-increase steps in `[K₁, k + K₁)`.
  let jCount : ℕ → ℕ := Nat.rec 0 fun k acc ↦
    if ‖P.c (tr.xSeq (k + K₁))‖ ≤ tr.etaSeq (k + K₁) then acc else acc + 1
  have hjCount_zero : jCount 0 = 0 := rfl
  have hjCount_succ : ∀ k : ℕ, jCount (k + 1) =
      if ‖P.c (tr.xSeq (k + K₁))‖ ≤ tr.etaSeq (k + K₁) then jCount k else jCount k + 1 :=
    fun _ ↦ rfl
  -- Invariant 1: `μ_{k + K₁} = τ^{jCount k} * μ₁`.
  have hmu_eq : ∀ k : ℕ, tr.muSeq (k + K₁) = params.tau ^ (jCount k) * μ₁ := by
    intro k
    induction k with
    | zero => simp [μ₁, hjCount_zero]
    | succ k ih =>
      rw [Nat.succ_add, tr.muSeq_succ (k + K₁), hjCount_succ k]
      split_ifs
      · exact ih
      · rw [ih, pow_succ']; ring
  -- Cumulative jump budget `jumpSum J = ∑_{i < J} (τ^{i + 1} * μ₁)^{1 - κ_η}`.
  let jumpSum : ℕ → ℝ := fun J ↦
    ∑ i ∈ Finset.range J, (params.tau ^ (i + 1) * μ₁) ^ (1 - params.kappaEta)
  let M₀ : ℝ := ‖tr.lamSeq K₁‖ + tr.muSeq K₁ * tr.etaSeq K₁ / (1 - r)
  -- Invariant 2: potential bound at `k + K₁`.
  have hpot : ∀ k : ℕ,
      ‖tr.lamSeq (k + K₁)‖ + tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) / (1 - r) ≤
        M₀ + C * jumpSum (jCount k) := by
    intro k
    induction k with
    | zero => simp [M₀, jumpSum, hjCount_zero]
    | succ k ih =>
      rw [Nat.succ_add]
      have hμK_ge : (2 : ℝ) ≤ tr.muSeq (k + K₁) := hK₁ (k + K₁) (Nat.le_add_left K₁ k)
      have hμK_pos : 0 < tr.muSeq (k + K₁) := tr.muSeq_pos (k + K₁)
      have hηK_pos : 0 < tr.etaSeq (k + K₁) := tr.etaSeq_pos (k + K₁)
      by_cases hsucc : ‖P.c (tr.xSeq (k + K₁))‖ ≤ tr.etaSeq (k + K₁)
      · have hlam : ‖tr.lamSeq (k + K₁ + 1)‖ ≤
            ‖tr.lamSeq (k + K₁)‖ + tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) := by
          rw [tr.lamSeq_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), firstOrderMult_apply]
          calc ‖tr.lamSeq (k + K₁) + tr.muSeq (k + K₁) • P.c (tr.xSeq (k + K₁))‖
              ≤ ‖tr.lamSeq (k + K₁)‖ + ‖tr.muSeq (k + K₁) • P.c (tr.xSeq (k + K₁))‖ :=
                norm_add_le _ _
            _ = ‖tr.lamSeq (k + K₁)‖ + tr.muSeq (k + K₁) * ‖P.c (tr.xSeq (k + K₁))‖ := by
                rw [norm_smul, Real.norm_of_nonneg hμK_pos.le]
            _ ≤ ‖tr.lamSeq (k + K₁)‖ + tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsucc hμK_pos.le)
        have hmu1 : tr.muSeq (k + K₁ + 1) = tr.muSeq (k + K₁) := by
          rw [tr.muSeq_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]
        have hpow_le : (tr.muSeq (k + K₁)) ^ (-params.betaEta) ≤ r :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hμK_ge
            (by linarith [params.betaEta_pos])
        have heta1 : tr.etaSeq (k + K₁ + 1) ≤ tr.etaSeq (k + K₁) * r := by
          rw [tr.etaSeq_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), hmu1]
          exact mul_le_mul_of_nonneg_left hpow_le hηK_pos.le
        have hterm : tr.muSeq (k + K₁ + 1) * tr.etaSeq (k + K₁ + 1) / (1 - r) ≤
            tr.muSeq (k + K₁) * (tr.etaSeq (k + K₁) * r) / (1 - r) := by
          rw [hmu1]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left heta1 hμK_pos.le) h1r_pos.le
        have hjEq : jCount (k + 1) = jCount k := by
          rw [hjCount_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]
        have hident : tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) +
            tr.muSeq (k + K₁) * (tr.etaSeq (k + K₁) * r) / (1 - r) =
            tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) / (1 - r) := by
          have hne : 1 - r ≠ 0 := ne_of_gt h1r_pos
          field_simp [hne]; ring
        rw [hjEq]; linarith
      · have hlam : tr.lamSeq (k + K₁ + 1) = tr.lamSeq (k + K₁) := by
          rw [tr.lamSeq_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc)]
        have hjEq : jCount (k + 1) = jCount k + 1 := by
          rw [hjCount_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc)]
        have hmu1 : tr.muSeq (k + K₁ + 1) = params.tau ^ (jCount k + 1) * μ₁ := by
          have h := hmu_eq (k + 1)
          rw [Nat.succ_add, hjEq] at h
          exact h
        have hμ1_pos : 0 < tr.muSeq (k + K₁ + 1) := tr.muSeq_pos (k + K₁ + 1)
        have heta1 : tr.etaSeq (k + K₁ + 1) =
            params.eta * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta) := by
          rw [tr.etaSeq_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc)]
        have hjump_term : tr.muSeq (k + K₁ + 1) * tr.etaSeq (k + K₁ + 1) / (1 - r) =
            C * (params.tau ^ (jCount k + 1) * μ₁) ^ (1 - params.kappaEta) := by
          rw [heta1]
          have hrpow : tr.muSeq (k + K₁ + 1) * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta) =
              (tr.muSeq (k + K₁ + 1)) ^ (1 - params.kappaEta) := by
            rw [show tr.muSeq (k + K₁ + 1) * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta) =
                (tr.muSeq (k + K₁ + 1)) ^ (1 : ℝ) * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta)
              by rw [Real.rpow_one], ← Real.rpow_add hμ1_pos, sub_eq_add_neg]
          calc tr.muSeq (k + K₁ + 1) *
                  (params.eta * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta)) / (1 - r)
              = (params.eta / (1 - r)) *
                  (tr.muSeq (k + K₁ + 1) * (tr.muSeq (k + K₁ + 1)) ^ (-params.kappaEta)) := by ring
            _ = C * (params.tau ^ (jCount k + 1) * μ₁) ^ (1 - params.kappaEta) := by
                rw [hrpow, hmu1]
        have hprev_nonneg : 0 ≤ tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) / (1 - r) :=
          div_nonneg (mul_nonneg hμK_pos.le hηK_pos.le) h1r_pos.le
        have hsum_succ : jumpSum (jCount (k + 1)) =
            jumpSum (jCount k) + (params.tau ^ (jCount k + 1) * μ₁) ^ (1 - params.kappaEta) := by
          rw [hjEq]; exact Finset.sum_range_succ _ (jCount k)
        rw [hlam, hjump_term, hsum_succ, mul_add]; linarith
  -- Step 3: `jCount k → ∞` as `k → ∞`.
  have hjLim : Tendsto jCount atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hshift : Tendsto (fun k ↦ tr.muSeq (k + K₁)) atTop atTop :=
      hmu.comp (tendsto_add_atTop_nat K₁)
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
      (hshift.eventually_gt_atTop (params.tau ^ N * μ₁))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hlt := hk₀ k hk
    rw [hmu_eq k] at hlt
    have hpow : params.tau ^ N < params.tau ^ (jCount k) :=
      lt_of_mul_lt_mul_right hlt hμ₁_pos.le
    exact le_of_lt ((pow_lt_pow_iff_right₀ hτ).mp hpow)
  -- Step 4: `jumpSum J / (τ ^ J * μ₁) → 0`.
  have hjumpLim : Tendsto (fun J : ℕ ↦ jumpSum J / (params.tau ^ J * μ₁)) atTop (𝓝 0) := by
    have hrew : (fun J : ℕ ↦ jumpSum J / (params.tau ^ J * μ₁)) =
        fun J : ℕ ↦ μ₁ ^ (-params.kappaEta) *
          ((∑ i ∈ Finset.range J, (params.tau ^ (1 - params.kappaEta)) ^ (i + 1)) /
            params.tau ^ J) := by
      ext J
      dsimp only [jumpSum]
      have hfactor : ∑ i ∈ Finset.range J, (params.tau ^ (i + 1) * μ₁) ^ (1 - params.kappaEta) =
          μ₁ ^ (1 - params.kappaEta) *
            ∑ i ∈ Finset.range J, (params.tau ^ (1 - params.kappaEta)) ^ (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow (pow_nonneg hτ_pos.le _) hμ₁_pos.le, ← Real.rpow_natCast params.tau,
          ← Real.rpow_mul hτ_pos.le, mul_comm ((i + 1 : ℕ) : ℝ), Real.rpow_mul hτ_pos.le,
          Real.rpow_natCast, mul_comm]
      have hμ_rpow : μ₁ ^ (1 - params.kappaEta) / μ₁ = μ₁ ^ (-params.kappaEta) := by
        rw [show μ₁ ^ (1 - params.kappaEta) / μ₁ = μ₁ ^ (1 - params.kappaEta) / μ₁ ^ (1 : ℝ)
          by rw [Real.rpow_one], ← Real.rpow_sub hμ₁_pos]
        ring_nf
      rw [hfactor]
      calc (μ₁ ^ (1 - params.kappaEta) *
              ∑ i ∈ Finset.range J, (params.tau ^ (1 - params.kappaEta)) ^ (i + 1)) /
              (params.tau ^ J * μ₁)
          = (μ₁ ^ (1 - params.kappaEta) / μ₁) *
              ((∑ i ∈ Finset.range J, (params.tau ^ (1 - params.kappaEta)) ^ (i + 1)) /
                params.tau ^ J) := by ring
        _ = μ₁ ^ (-params.kappaEta) *
              ((∑ i ∈ Finset.range J, (params.tau ^ (1 - params.kappaEta)) ^ (i + 1)) /
                params.tau ^ J) := by rw [hμ_rpow]
    rw [hrew]
    simpa using (tendsto_geom_sum_rpow_div_pow_zero hτ params.kappaEta_pos).const_mul
      (μ₁ ^ (-params.kappaEta))
  -- Step 5: squeeze `‖λ_{k + K₁}‖ / μ_{k + K₁} → 0` and shift back to `K`.
  rw [← tendsto_add_atTop_iff_nat K₁]
  have hshift_mu : Tendsto (fun k ↦ tr.muSeq (k + K₁)) atTop atTop :=
    hmu.comp (tendsto_add_atTop_nat K₁)
  have hM0_lim : Tendsto (fun k ↦ M₀ / tr.muSeq (k + K₁)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hshift_mu
  have hrhs_lim : Tendsto
      (fun k ↦ M₀ / tr.muSeq (k + K₁) + C * (jumpSum (jCount k) / (params.tau ^ (jCount k) * μ₁)))
      atTop (𝓝 0) := by
    simpa using hM0_lim.add ((hjumpLim.comp hjLim).const_mul C)
  refine squeeze_zero (fun k ↦ div_nonneg (norm_nonneg _) (tr.muSeq_pos (k + K₁)).le)
    (fun k ↦ ?_) hrhs_lim
  have hμk_pos : 0 < tr.muSeq (k + K₁) := tr.muSeq_pos (k + K₁)
  have hdrop : ‖tr.lamSeq (k + K₁)‖ ≤ M₀ + C * jumpSum (jCount k) := by
    have hnn : 0 ≤ tr.muSeq (k + K₁) * tr.etaSeq (k + K₁) / (1 - r) :=
      div_nonneg (mul_nonneg hμk_pos.le (tr.etaSeq_pos (k + K₁)).le) h1r_pos.le
    linarith [hpot k]
  calc ‖tr.lamSeq (k + K₁)‖ / tr.muSeq (k + K₁)
      ≤ (M₀ + C * jumpSum (jCount k)) / tr.muSeq (k + K₁) :=
        div_le_div_of_nonneg_right hdrop hμk_pos.le
    _ = M₀ / tr.muSeq (k + K₁) + C * (jumpSum (jCount k) / (params.tau ^ (jCount k) * μ₁)) := by
        rw [add_div, mul_div_assoc, ← hmu_eq k]

end Lemma5

/-! ### 5. Tangent-Cone Criticality Comparison and Sharpness Counterexample -/

section TangentConeComparison

/-- Section 3.2 tangent-cone comparison (always holds):
`‖P_Ω[x - g] - x‖ ≤ ‖P_{T_Ω(x)}[-g]‖`. -/
theorem norm_metricProj_sub_le_norm_projectedGradient_linearPolyhedron {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.metricProj (linearPolyhedron A b l u) (x - g) - x‖ ≤
      ‖Optimization.projectedGradient (linearPolyhedron A b l u) g x‖ := by
  simpa using Optimization.norm_metricProj_sub_le_norm_projectedGradient
    (isClosed_linearPolyhedron A b l u) (convex_linearPolyhedron A b l u) hx g zero_le_one

/-- Section 3.2 tangent-cone reduction under the active-bound multiplier sign condition:
if `-(g - P_{T(x)} g) ∈ N_Ω(x)`, then `P_{T_Ω(x)}[-g] = -P_{T(x)} g`. -/
theorem projectedGradient_eq_neg_starProjection_tangentSubspace_of_sign {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u)
    (g : EuclideanSpace ℝ (Fin n))
    (hsign : -(g - (tangentSubspace A l u x).starProjection g) ∈
      Optimization.normalCone (linearPolyhedron A b l u) x) :
    Optimization.projectedGradient (linearPolyhedron A b l u) g x =
      -((tangentSubspace A l u x).starProjection g) := by
  let Ω := linearPolyhedron A b l u
  let K := Optimization.bouligandTangentCone Ω x
  have hconv : Convex ℝ Ω := convex_linearPolyhedron A b l u
  have hKne : K.Nonempty := ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
  have hKclosed : IsClosed K := Optimization.isClosed_bouligandTangentCone Ω x
  have hKconv : Convex ℝ K := Optimization.convex_bouligandTangentCone hconv hx
  have hKcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K :=
    fun c hc u hu ↦ Optimization.smul_mem_bouligandTangentCone hconv hx hc hu
  let p : EuclideanSpace ℝ (Fin n) := -((tangentSubspace A l u x).starProjection g)
  let q : EuclideanSpace ℝ (Fin n) := -(g - (tangentSubspace A l u x).starProjection g)
  have hpT : p ∈ tangentSubspace A l u x :=
    Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ g)
  have hpK : p ∈ K := tangentSubspace_subset_bouligandTangentCone hx hpT
  have hqPol : q ∈ Optimization.polarCone K := by
    rw [Optimization.polarCone_bouligandTangentCone_eq_normalCone hconv hx]
    exact hsign
  have hpq : p + q = -g := by dsimp only [p, q]; abel
  have horth : ⟪p, q⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_normalCone_of_mem_tangentSubspace hx hsign hpT
  have hmoreau := (Optimization.moreau_decomp_metricProj_iff hKne hKclosed hKconv hKcone).mpr
    ⟨hpK, hqPol, horth, hpq.symm⟩
  rw [Optimization.projectedGradient_def]
  exact hmoreau.1.symm

/-- Section 3.2 norm equality under the active-bound multiplier sign condition:
`‖P_{T_Ω(x)}[-g]‖ = ‖P_{T(x)}[g]‖`. -/
theorem norm_projectedGradient_eq_norm_starProjection_tangentSubspace_of_sign {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u)
    (g : EuclideanSpace ℝ (Fin n))
    (hsign : -(g - (tangentSubspace A l u x).starProjection g) ∈
      Optimization.normalCone (linearPolyhedron A b l u) x) :
    ‖Optimization.projectedGradient (linearPolyhedron A b l u) g x‖ =
      ‖(tangentSubspace A l u x).starProjection g‖ := by
  rw [projectedGradient_eq_neg_starProjection_tangentSubspace_of_sign hx g hsign, norm_neg]

/-- Under the active-bound multiplier sign condition, the reduced-gradient norm bounds the
projected-gradient criticality measure `‖P_Ω[x - g] - x‖ ≤ ‖P_{T(x)}[g]‖`. -/
theorem norm_metricProj_sub_le_norm_starProjection_tangentSubspace_of_sign {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ linearPolyhedron A b l u)
    (g : EuclideanSpace ℝ (Fin n))
    (hsign : -(g - (tangentSubspace A l u x).starProjection g) ∈
      Optimization.normalCone (linearPolyhedron A b l u) x) :
    ‖Optimization.metricProj (linearPolyhedron A b l u) (x - g) - x‖ ≤
      ‖(tangentSubspace A l u x).starProjection g‖ := by
  calc ‖Optimization.metricProj (linearPolyhedron A b l u) (x - g) - x‖
      ≤ ‖Optimization.projectedGradient (linearPolyhedron A b l u) g x‖ :=
        norm_metricProj_sub_le_norm_projectedGradient_linearPolyhedron hx g
    _ = ‖(tangentSubspace A l u x).starProjection g‖ :=
        norm_projectedGradient_eq_norm_starProjection_tangentSubspace_of_sign hx g hsign

/-- Sharpness counterexample (Section 3.2): without the active-bound multiplier sign condition,
`Ω = [0, 1] ⊂ ℝ¹`, `x = 0`, `g = -1` satisfies `‖P_{T(0)}[g]‖ = 0` whereas
`‖P_Ω[0 - g] - 0‖ = ‖P_{T_Ω(0)}[-g]‖ = 1`. -/
theorem norm_projectedGradient_ne_norm_starProjection_without_sign_counterexample :
    let A : Matrix (Fin 0) (Fin 1) ℝ := 0
    let b : EuclideanSpace ℝ (Fin 0) := 0
    let l : Fin 1 → EReal := fun _ ↦ (0 : EReal)
    let u : Fin 1 → EReal := fun _ ↦ (1 : EReal)
    let Ω := linearPolyhedron A b l u
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) := -EuclideanSpace.single 0 1
    x ∈ Ω ∧
      ‖(tangentSubspace A l u x).starProjection g‖ = 0 ∧
      ‖Optimization.metricProj Ω (x - g) - x‖ = 1 ∧
      ‖Optimization.projectedGradient Ω g x‖ = 1 ∧
      ‖Optimization.projectedGradient Ω g x‖ ≠ ‖(tangentSubspace A l u x).starProjection g‖ := by
  intro A b l u Ω x g
  have hx : x ∈ Ω := by
    refine ⟨funext fun i ↦ i.elim0, fun i ↦ ?_⟩
    simp [x, l, u]
  have hTbot : tangentSubspace A l u x = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    have h0 : (0 : Fin 1) ∈ activeBounds l u x := by
      rw [mem_activeBounds_iff]
      right
      simp [x, l]
    exact hd.2 0 h0
  have hstar : ‖(tangentSubspace A l u x).starProjection g‖ = 0 := by
    rw [hTbot]
    simp
  have hxg_eq : x - g = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp [x, g]
  have hxg_mem : x - g ∈ Ω := by
    rw [hxg_eq]
    refine ⟨funext fun i ↦ i.elim0, fun i ↦ ?_⟩
    fin_cases i
    simp [l, u]
  have hproj_norm : ‖Optimization.metricProj Ω (x - g) - x‖ = 1 := by
    rw [Optimization.metricProj_eq_self hxg_mem, hxg_eq]
    simp [x]
  have hpg_ge : 1 ≤ ‖Optimization.projectedGradient Ω g x‖ := by
    rw [← hproj_norm]
    exact norm_metricProj_sub_le_norm_projectedGradient_linearPolyhedron hx g
  have hpg_le : ‖Optimization.projectedGradient Ω g x‖ ≤ 1 := by
    calc ‖Optimization.projectedGradient Ω g x‖ ≤ ‖g‖ :=
          Optimization.norm_projectedGradient_le_norm (convex_linearPolyhedron A b l u) hx g
      _ = 1 := by simp [g]
  have hpg_eq : ‖Optimization.projectedGradient Ω g x‖ = 1 := le_antisymm hpg_le hpg_ge
  refine ⟨hx, hstar, hproj_norm, hpg_eq, ?_⟩
  rw [hpg_eq, hstar]
  norm_num

end TangentConeComparison

end Papers.arxiv_2607_11239
