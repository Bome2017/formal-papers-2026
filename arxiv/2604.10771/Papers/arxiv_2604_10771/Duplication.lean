module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.Preliminaries

/-!
# Coordinate Duplication in Finite $\ell_1$ Spaces and Duplication-Stable Subspaces

This module defines the coordinate duplication linear isometry
$D_m : \ell_1^N(\mathbb{K}) \to \ell_1^{Nm}(\mathbb{K})$, the block-summing contractive left
inverse $R_m : \ell_1^{Nm}(\mathbb{K}) \to \ell_1^N(\mathbb{K})$, the block-averaging contractive
projection $B_m = D_m \circ R_m$, duplicated subspaces $D_m(V) \subseteq \ell_1^{Nm}(\mathbb{K})$,
and the duplication-stability predicate `Papers.arxiv_2604_10771.isDuplicationStable`.

## Main declarations

- `Papers.arxiv_2604_10771.duplicationIsometry`: linear isometric embedding
  `D_m : PiLp 1 (fun _ : Fin N ↦ 𝕜) →ₗᵢ[𝕜] PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)` dividing each
  coordinate equally across a block of `m` coordinates.
- `Papers.arxiv_2604_10771.duplicationRetraction`: contractive block-summing continuous linear
  left inverse `R_m : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin N ↦ 𝕜)`
  satisfying `R_m (D_m x) = x` and `‖R_m‖ ≤ 1`.
- `Papers.arxiv_2604_10771.duplicationBlockAverage`: contractive idempotent block-averaging
  operator `B_m = D_m ∘ R_m` on `PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)`.
- `Papers.arxiv_2604_10771.duplicationOneEquiv`: linear isometric equivalence for `m = 1`
  between `PiLp 1 (fun _ : Fin N ↦ 𝕜)` and `PiLp 1 (fun _ : Fin (N * 1) ↦ 𝕜)`.
- `Papers.arxiv_2604_10771.duplicatedSubspace`,
  `Papers.arxiv_2604_10771.duplicatedSubspaceEquiv`,
  `Papers.arxiv_2604_10771.finrank_duplicatedSubspace`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_duplicatedSubspace`: duplicated subspace
  `D_m(V)`, isometric equivalence `V ≃ₗᵢ[𝕜] D_m(V)`, dimension preservation, and relative
  projection constant invariance `λ(D_m(V), ℓ_1^{Nm}) = λ(V, ℓ_1^N)`.
- `Papers.arxiv_2604_10771.duplicatedProjection`,
  `Papers.arxiv_2604_10771.isMinimalProjection_duplicatedProjection`: canonical duplicated
  projection `D_m ∘ P_V ∘ R_m : ℓ_1^{Nm} →L[𝕜] D_m(V)` preserving operator norm and minimality.
- `Papers.arxiv_2604_10771.isDuplicationStable`,
  `Papers.arxiv_2604_10771.isDuplicationStable_existsUnique_isMinimalProjection`,
  `Papers.arxiv_2604_10771.isDuplicationStable_eq_duplicatedProjection`: duplication-stability
  predicate and uniqueness consequences at `m = 1` and general `m > 0`.

## Source correspondence

Corresponds to `main.tex`:
- Duplication operator and duplication-stable subspaces (Definition 4.2, `lines 559–570`):
  `duplicationIsometry`, `duplicatedSubspace`, `isDuplicationStable`,
  `isDuplicationStable_existsUnique_isMinimalProjection`.
- Block-averaging projection and duplicated minimal projections (`lines 661–670`):
  `duplicationRetraction`, `duplicationBlockAverage`,
  `relativeProjectionConstant_duplicatedSubspace`, `duplicatedProjection`,
  `isMinimalProjection_duplicatedProjection`, `isDuplicationStable_eq_duplicatedProjection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module
open scoped BigOperators ENNReal NNReal

/-! ### Duplication isometry, block-summing retraction, and block-averaging operator -/

section DuplicationOperators

private lemma blockIndex_lt {N m : ℕ} (j : Fin N) (r : Fin m) : j.1 * m + r.1 < N * m :=
  (Nat.add_lt_add_left r.2 (j.1 * m)).trans_le <| by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m j.2

/-- **Coordinate duplication linear isometry**
`D_m : ℓ_1^N(𝕜) →ₗᵢ[𝕜] ℓ_1^{Nm}(𝕜)`, sending `x` to the vector whose `k`-th coordinate is
`(m : 𝕜)⁻¹ * x_{⌊k / m⌋}`. -/
noncomputable def duplicationIsometry (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    PiLp 1 (fun _ : Fin N ↦ 𝕜) →ₗᵢ[𝕜] PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) where
  toFun x := WithLp.toLp 1 fun k : Fin (N * m) ↦
    (m : 𝕜)⁻¹ * x.ofLp ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
  map_add' x y := by
    ext k
    simp [mul_add]
  map_smul' c x := by
    ext k
    simp [mul_left_comm]
  norm_map' x := by
    change ‖(WithLp.toLp 1 fun k : Fin (N * m) ↦
      (m : 𝕜)⁻¹ * x.ofLp ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ :
        PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜))‖ = ‖x‖
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : (∑ r : Fin m,
        ‖(WithLp.toLp 1 (fun k : Fin (N * m) ↦
          (m : 𝕜)⁻¹ * x.ofLp ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩)).ofLp
            (finProdFinEquiv (j, r))‖) =
        ∑ _ : Fin m, ((m : ℝ)⁻¹ * ‖x.ofLp j‖) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdiv : (⟨(finProdFinEquiv (j, r)).1 / m,
          (Nat.div_lt_iff_lt_mul hm).mpr (finProdFinEquiv (j, r)).2⟩ : Fin N) = j := by
        apply Fin.ext
        change (r.1 + m * j.1) / m = j.1
        rw [Nat.add_mul_div_left r.1 j.1 hm, Nat.div_eq_of_lt r.2, zero_add]
      change ‖(m : 𝕜)⁻¹ * x.ofLp ⟨(finProdFinEquiv (j, r)).1 / m, _⟩‖ = _
      rw [hdiv, norm_mul, norm_inv, RCLike.norm_natCast]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- Defining formula for `duplicationIsometry`. -/
theorem duplicationIsometry_def (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m)
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    duplicationIsometry 𝕜 N m hm x =
      WithLp.toLp 1 fun k : Fin (N * m) ↦
        (m : 𝕜)⁻¹ * x.ofLp ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ :=
  (rfl)

/-- Coordinate evaluation of `duplicationIsometry`. -/
@[simp, grind =]
theorem duplicationIsometry_apply_ofLp {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {hm : 0 < m}
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) (k : Fin (N * m)) :
    (duplicationIsometry 𝕜 N m hm x).ofLp k =
      (m : 𝕜)⁻¹ * x.ofLp ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ :=
  (rfl)

/-- **Block-summing contractive retraction**
`R_m : ℓ_1^{Nm}(𝕜) →L[𝕜] ℓ_1^N(𝕜)`, sending `z` at coordinate `j : Fin N` to the sum
`∑ r : Fin m, z_{j * m + r}` over the `j`-th block of length `m`. -/
noncomputable def duplicationRetraction (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin N ↦ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 1 fun j : Fin N ↦
        ∑ r : Fin m, z.ofLp ⟨j.1 * m + r.1, blockIndex_lt j r⟩
      map_add' := fun z w ↦ by
        ext j
        simp [Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext j
        simp [Finset.mul_sum] }
    1
    (fun z ↦ by
      rw [one_mul, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
      have hpart : ∑ k : Fin (N * m), ‖z.ofLp k‖ =
          ∑ j : Fin N, ∑ r : Fin m, ‖z.ofLp ⟨j.1 * m + r.1, blockIndex_lt j r⟩‖ := by
        let e : Fin N × Fin m ≃ Fin (N * m) :=
          { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, blockIndex_lt p.1 p.2⟩
            invFun := fun k ↦
              (⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩, ⟨k.1 % m, Nat.mod_lt k.1 hm⟩)
            left_inv := fun ⟨j, r⟩ ↦ Prod.ext
              (Fin.ext <| by
                change (j.1 * m + r.1) / m = j.1
                rw [mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero])
              (Fin.ext <| by
                change (j.1 * m + r.1) % m = r.1
                rw [mul_comm j.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
            right_inv := fun k ↦ Fin.ext <| by
              change (k.1 / m) * m + k.1 % m = k.1
              rw [mul_comm, Nat.div_add_mod] }
        rw [← e.sum_comp, Fintype.sum_prod_type]
        rfl
      rw [hpart]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact norm_sum_le Finset.univ fun r ↦ z.ofLp ⟨j.1 * m + r.1, blockIndex_lt j r⟩)

/-- Coordinate evaluation of `duplicationRetraction`. -/
@[simp, grind =]
theorem duplicationRetraction_apply_ofLp {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {hm : 0 < m}
    (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) (j : Fin N) :
    (duplicationRetraction 𝕜 N m hm z).ofLp j =
      ∑ r : Fin m, z.ofLp ⟨j.1 * m + r.1,
        (Nat.add_lt_add_left r.2 (j.1 * m)).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m j.2)⟩ :=
  (rfl)

/-- Defining formula for `duplicationRetraction`. -/
theorem duplicationRetraction_def (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m)
    (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    duplicationRetraction 𝕜 N m hm z =
      WithLp.toLp 1 fun j : Fin N ↦
        ∑ r : Fin m, z.ofLp ⟨j.1 * m + r.1,
          (Nat.add_lt_add_left r.2 (j.1 * m)).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m j.2)⟩ :=
  (rfl)

/-- `duplicationRetraction` is norm-contractive: `‖R_m‖ ≤ 1`. -/
theorem norm_duplicationRetraction_le (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    ‖duplicationRetraction 𝕜 N m hm‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `duplicationRetraction` is a left inverse to `duplicationIsometry`. -/
@[simp, grind =]
theorem duplicationRetraction_duplicationIsometry {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {hm : 0 < m}
    (x : PiLp 1 (fun _ : Fin N ↦ 𝕜)) :
    duplicationRetraction 𝕜 N m hm (duplicationIsometry 𝕜 N m hm x) = x := by
  ext j
  rw [duplicationRetraction_apply_ofLp]
  have hsum : (∑ r : Fin m,
      (duplicationIsometry 𝕜 N m hm x).ofLp ⟨j.1 * m + r.1, blockIndex_lt j r⟩) =
      ∑ _ : Fin m, ((m : 𝕜)⁻¹ * x.ofLp j) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hidx : (⟨(⟨j.1 * m + r.1, blockIndex_lt j r⟩ : Fin (N * m)).1 / m,
        (Nat.div_lt_iff_lt_mul hm).mpr (blockIndex_lt j r)⟩ : Fin N) = j := by
      apply Fin.ext
      change (j.1 * m + r.1) / m = j.1
      rw [mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
    rw [duplicationIsometry_apply_ofLp, hidx]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-- Operator-level left-inverse identity `R_m ∘L D_m = id`. -/
@[simp]
theorem duplicationRetraction_comp_duplicationIsometry (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ)
    (hm : 0 < m) :
    (duplicationRetraction 𝕜 N m hm).comp
      (duplicationIsometry 𝕜 N m hm).toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)) := by
  ext x j
  exact congrArg (fun u : PiLp 1 (fun _ : Fin N ↦ 𝕜) ↦ u.ofLp j)
    (duplicationRetraction_duplicationIsometry (hm := hm) x)

/-- **Block-averaging contractive projection**
`B_m = D_m ∘ R_m : ℓ_1^{Nm}(𝕜) →L[𝕜] ℓ_1^{Nm}(𝕜)`, replacing every entry in the `j`-th block of
length `m` by the arithmetic mean `(m : 𝕜)⁻¹ * ∑_{r=0}^{m-1} z_{j * m + r}`. -/
noncomputable def duplicationBlockAverage (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) :=
  (duplicationIsometry 𝕜 N m hm).toContinuousLinearMap.comp (duplicationRetraction 𝕜 N m hm)

/-- Defining formula for `duplicationBlockAverage`. -/
theorem duplicationBlockAverage_def (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    duplicationBlockAverage 𝕜 N m hm =
      (duplicationIsometry 𝕜 N m hm).toContinuousLinearMap.comp
        (duplicationRetraction 𝕜 N m hm) :=
  (rfl)

/-- Pointwise evaluation of `duplicationBlockAverage` as `D_m (R_m z)`. -/
@[simp, grind =]
theorem duplicationBlockAverage_apply {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {hm : 0 < m}
    (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    duplicationBlockAverage 𝕜 N m hm z =
      duplicationIsometry 𝕜 N m hm (duplicationRetraction 𝕜 N m hm z) :=
  (rfl)

/-- `duplicationBlockAverage` has operator norm at most `1`. -/
theorem norm_duplicationBlockAverage_le (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    ‖duplicationBlockAverage 𝕜 N m hm‖ ≤ 1 := by
  rw [duplicationBlockAverage_def, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact norm_duplicationRetraction_le 𝕜 N m hm

/-- `duplicationBlockAverage` is idempotent (`B_m ∘ B_m = B_m`). -/
@[simp]
theorem duplicationBlockAverage_comp_self (𝕜 : Type*) [RCLike 𝕜] (N m : ℕ) (hm : 0 < m) :
    (duplicationBlockAverage 𝕜 N m hm).comp (duplicationBlockAverage 𝕜 N m hm) =
      duplicationBlockAverage 𝕜 N m hm := by
  ext z k
  simp [duplicationBlockAverage_apply]

/-- At `m = 1`, `duplicationIsometry 𝕜 N 1 Nat.one_pos` and
`duplicationRetraction 𝕜 N 1 Nat.one_pos` form a linear isometric equivalence
`ℓ_1^N(𝕜) ≃ₗᵢ[𝕜] ℓ_1^{N * 1}(𝕜)`. -/
noncomputable def duplicationOneEquiv (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    PiLp 1 (fun _ : Fin N ↦ 𝕜) ≃ₗᵢ[𝕜] PiLp 1 (fun _ : Fin (N * 1) ↦ 𝕜) :=
  LinearIsometryEquiv.ofSurjective (duplicationIsometry 𝕜 N 1 Nat.one_pos) fun z ↦ by
    refine ⟨duplicationRetraction 𝕜 N 1 Nat.one_pos z, ?_⟩
    ext k
    rw [duplicationIsometry_apply_ofLp, duplicationRetraction_apply_ofLp, Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_mul]
    have hk : (⟨(k.1 / 1) * 1 + (0 : Fin 1).1,
        blockIndex_lt ⟨k.1 / 1, (Nat.div_lt_iff_lt_mul Nat.one_pos).mpr k.2⟩ 0⟩ :
        Fin (N * 1)) = k := by
      apply Fin.ext
      simp
    exact congrArg z.ofLp hk

/-- Underlying linear map of `duplicationOneEquiv`. -/
@[simp]
theorem duplicationOneEquiv_toLinearMap (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    (duplicationOneEquiv 𝕜 N).toLinearEquiv.toLinearMap =
      (duplicationIsometry 𝕜 N 1 Nat.one_pos).toLinearMap :=
  (rfl)

end DuplicationOperators

/-! ### Duplicated subspaces, projection-constant invariance, and duplication stability -/

section DuplicatedSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- The **duplicated subspace** `D_m(V) ⊆ ℓ_1^{Nm}(𝕜)` of a subspace
`V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))` under `duplicationIsometry 𝕜 N m hm`. -/
noncomputable def duplicatedSubspace (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) : Submodule 𝕜 (PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :=
  V.map (duplicationIsometry 𝕜 N m hm).toLinearMap

/-- Definitional unfolding of `duplicatedSubspace`. -/
theorem duplicatedSubspace_def (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) :
    duplicatedSubspace V m hm = V.map (duplicationIsometry 𝕜 N m hm).toLinearMap :=
  (rfl)

/-- Membership in `duplicatedSubspace V m hm`. -/
@[simp, grind =]
theorem mem_duplicatedSubspace_iff {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))}
    {m : ℕ} {hm : 0 < m} {z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)} :
    z ∈ duplicatedSubspace V m hm ↔
      ∃ x ∈ V, duplicationIsometry 𝕜 N m hm x = z :=
  Submodule.mem_map

/-- Canonical linear isometric equivalence `V ≃ₗᵢ[𝕜] duplicatedSubspace V m hm` induced by
`duplicationIsometry 𝕜 N m hm`. -/
noncomputable def duplicatedSubspaceEquiv (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) : V ≃ₗᵢ[𝕜] duplicatedSubspace V m hm :=
  LinearIsometryEquiv.ofSurjective
    ((duplicationIsometry 𝕜 N m hm).submoduleMap V)
    (by
      rintro ⟨_, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩)

/-- Ambient evaluation of `duplicatedSubspaceEquiv`. -/
@[simp, grind =]
theorem coe_duplicatedSubspaceEquiv_apply (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (v : V) :
    ((duplicatedSubspaceEquiv V m hm v : duplicatedSubspace V m hm) :
      PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) =
      duplicationIsometry 𝕜 N m hm v :=
  (rfl)

/-- Inverse evaluation of `duplicatedSubspaceEquiv` via `duplicationRetraction`. -/
@[simp, grind =]
theorem coe_duplicatedSubspaceEquiv_symm_apply (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (w : duplicatedSubspace V m hm) :
    (((duplicatedSubspaceEquiv V m hm).symm w : V) : PiLp 1 (fun _ : Fin N ↦ 𝕜)) =
      duplicationRetraction 𝕜 N m hm w := by
  obtain ⟨v, rfl⟩ := (duplicatedSubspaceEquiv V m hm).surjective w
  rw [LinearIsometryEquiv.symm_apply_apply, coe_duplicatedSubspaceEquiv_apply,
    duplicationRetraction_duplicationIsometry]

/-- Coordinate duplication preserves vector-space dimension (`Module.finrank`). -/
@[simp]
theorem finrank_duplicatedSubspace (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) :
    Module.finrank 𝕜 (duplicatedSubspace V m hm) = Module.finrank 𝕜 V :=
  (duplicatedSubspaceEquiv V m hm).symm.toLinearEquiv.finrank_eq

/-- The canonical **duplicated operator** `D_m ∘ P ∘ R_m : ℓ_1^{Nm}(𝕜) →L[𝕜] D_m(V)` induced by an
operator `P : ℓ_1^N(𝕜) →L[𝕜] V` via `duplicationRetraction` and `duplicatedSubspaceEquiv`. -/
noncomputable def duplicatedProjection (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm :=
  (duplicatedSubspaceEquiv V m hm).toLinearIsometry.toContinuousLinearMap.comp
    (P.comp (duplicationRetraction 𝕜 N m hm))

/-- Defining formula for `duplicatedProjection`. -/
theorem duplicatedProjection_def (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    duplicatedProjection V m hm P =
      (duplicatedSubspaceEquiv V m hm).toLinearIsometry.toContinuousLinearMap.comp
        (P.comp (duplicationRetraction 𝕜 N m hm)) :=
  (rfl)

/-- Ambient evaluation of `duplicatedProjection`:
`(duplicatedProjection V m hm P z : ℓ_1^{Nm}) = D_m (P (R_m z))`. -/
@[simp, grind =]
theorem coe_duplicatedProjection_apply (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V)
    (z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) :
    (duplicatedProjection V m hm P z : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜)) =
      duplicationIsometry 𝕜 N m hm (P (duplicationRetraction 𝕜 N m hm z)) :=
  (rfl)

/-- `duplicatedProjection` preserves operator norm exactly (`‖D_m ∘ P ∘ R_m‖ = ‖P‖`). -/
@[simp]
theorem norm_duplicatedProjection (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    (m : ℕ) (hm : 0 < m) (P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V) :
    ‖duplicatedProjection V m hm P‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · rw [duplicatedProjection_def, LinearIsometry.norm_toContinuousLinearMap_comp]
    calc ‖P.comp (duplicationRetraction 𝕜 N m hm)‖
        ≤ ‖P‖ * ‖duplicationRetraction 𝕜 N m hm‖ := P.opNorm_comp_le _
      _ ≤ ‖P‖ * 1 := by
          gcongr
          exact norm_duplicationRetraction_le 𝕜 N m hm
      _ = ‖P‖ := mul_one ‖P‖
  · refine P.opNorm_le_bound (norm_nonneg (duplicatedProjection V m hm P)) fun x ↦ ?_
    have hx : ‖P x‖ = ‖duplicatedProjection V m hm P (duplicationIsometry 𝕜 N m hm x)‖ := by
      rw [← Submodule.norm_coe,
        ← Submodule.norm_coe (duplicatedProjection V m hm P (duplicationIsometry 𝕜 N m hm x)),
        coe_duplicatedProjection_apply, duplicationRetraction_duplicationIsometry,
        LinearIsometry.norm_map]
    calc ‖P x‖ = ‖duplicatedProjection V m hm P (duplicationIsometry 𝕜 N m hm x)‖ := hx
      _ ≤ ‖duplicatedProjection V m hm P‖ * ‖duplicationIsometry 𝕜 N m hm x‖ :=
          (duplicatedProjection V m hm P).le_opNorm _
      _ = ‖duplicatedProjection V m hm P‖ * ‖x‖ := by rw [LinearIsometry.norm_map]

/-- If `P` is a retraction onto `V`, then `duplicatedProjection V m hm P` is a retraction onto
`duplicatedSubspace V m hm`. -/
theorem duplicatedProjection_apply_self {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))}
    {m : ℕ} {hm : 0 < m} {P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V}
    (hP : ∀ y : V, P y = y) (w : duplicatedSubspace V m hm) :
    duplicatedProjection V m hm P w = w := by
  obtain ⟨y, rfl⟩ := (duplicatedSubspaceEquiv V m hm).surjective w
  apply Subtype.ext
  rw [coe_duplicatedProjection_apply, coe_duplicatedSubspaceEquiv_apply,
    duplicationRetraction_duplicationIsometry, hP y]

/-- **Invariance of the relative projection constant under coordinate duplication.** Every subspace
`V` of `PiLp 1 (fun _ : Fin N ↦ 𝕜)` satisfies
`(duplicatedSubspace V m hm).relativeProjectionConstant = V.relativeProjectionConstant` for all
`m > 0`. -/
@[simp]
theorem relativeProjectionConstant_duplicatedSubspace
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (m : ℕ) (hm : 0 < m) :
    (duplicatedSubspace V m hm).relativeProjectionConstant = V.relativeProjectionConstant := by
  refine le_antisymm ?_ ?_
  · rw [V.le_relativeProjectionConstant_iff]
    intro P hP
    refine ((duplicatedSubspace V m hm).relativeProjectionConstant_le_of_retraction
      (duplicatedProjection V m hm P) (duplicatedProjection_apply_self hP)).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_duplicatedProjection]
  · rw [(duplicatedSubspace V m hm).le_relativeProjectionConstant_iff]
    intro Q hQ
    let P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V :=
      (duplicatedSubspaceEquiv V m hm).symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp (duplicationIsometry 𝕜 N m hm).toContinuousLinearMap)
    have hP_retract : ∀ y : V, P y = y := by
      intro y
      have hQy : Q (duplicationIsometry 𝕜 N m hm y) = duplicatedSubspaceEquiv V m hm y :=
        hQ (duplicatedSubspaceEquiv V m hm y)
      change (duplicatedSubspaceEquiv V m hm).symm (Q (duplicationIsometry 𝕜 N m hm y)) = y
      rw [hQy, LinearIsometryEquiv.symm_apply_apply]
    refine (V.relativeProjectionConstant_le_of_retraction P hP_retract).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine P.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_
    calc ‖P x‖
        = ‖(duplicatedSubspaceEquiv V m hm).symm (Q (duplicationIsometry 𝕜 N m hm x))‖ := rfl
      _ = ‖Q (duplicationIsometry 𝕜 N m hm x)‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖Q‖ * ‖duplicationIsometry 𝕜 N m hm x‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by rw [LinearIsometry.norm_map]

/-- If `P_V` is a minimal projection onto `V`, then its duplicated projection
`duplicatedProjection V m hm P_V` is a minimal projection onto `duplicatedSubspace V m hm`. -/
theorem isMinimalProjection_duplicatedProjection {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))}
    {P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V} (hP : isMinimalProjection V P)
    (m : ℕ) (hm : 0 < m) :
    isMinimalProjection (duplicatedSubspace V m hm) (duplicatedProjection V m hm P) := by
  rw [isMinimalProjection_iff]
  refine ⟨duplicatedProjection_apply_self (isMinimalProjection_apply_eq hP), ?_⟩
  rw [relativeProjectionConstant_duplicatedSubspace, ← isMinimalProjection_enorm_eq hP,
    ← ofReal_norm, ← ofReal_norm, norm_duplicatedProjection]

/-- A subspace `V ⊆ ℓ_1^N(𝕜)` is **duplication-stable** if for every `m > 0`, the duplicated
subspace `D_m(V) ⊆ ℓ_1^{Nm}(𝕜)` has the same relative projection constant as `V` and admits a
unique minimal projection. -/
def isDuplicationStable (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m),
    (duplicatedSubspace V m hm).relativeProjectionConstant = V.relativeProjectionConstant ∧
      ∃! P : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm,
        isMinimalProjection (duplicatedSubspace V m hm) P

/-- Definitional unfolding of `isDuplicationStable`. -/
theorem isDuplicationStable_def (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    isDuplicationStable V =
      ∀ (m : ℕ) (hm : 0 < m),
        (duplicatedSubspace V m hm).relativeProjectionConstant = V.relativeProjectionConstant ∧
          ∃! P : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm,
            isMinimalProjection (duplicatedSubspace V m hm) P :=
  (rfl)

/-- Defining equivalence for `isDuplicationStable`. -/
@[grind =]
theorem isDuplicationStable_iff {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))} :
    isDuplicationStable V ↔
      ∀ (m : ℕ) (hm : 0 < m),
        (duplicatedSubspace V m hm).relativeProjectionConstant = V.relativeProjectionConstant ∧
          ∃! P : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm,
            isMinimalProjection (duplicatedSubspace V m hm) P :=
  Iff.rfl

/-- Since `relativeProjectionConstant_duplicatedSubspace` holds unconditionally in `ℓ_1`,
`isDuplicationStable V` is equivalent to unique existence of a minimal projection onto
`duplicatedSubspace V m hm` for every `m > 0`. -/
theorem isDuplicationStable_iff_forall_existsUnique
    {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))} :
    isDuplicationStable V ↔
      ∀ (m : ℕ) (hm : 0 < m),
        ∃! P : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm,
          isMinimalProjection (duplicatedSubspace V m hm) P :=
  ⟨fun h m hm ↦ (h m hm).2,
    fun h m hm ↦ ⟨relativeProjectionConstant_duplicatedSubspace V m hm, h m hm⟩⟩

/-- Every duplication-stable subspace `V ⊆ ℓ_1^N(𝕜)` admits a unique minimal projection onto `V`
itself (obtained from `m = 1` via `duplicationOneEquiv`). -/
theorem isDuplicationStable_existsUnique_isMinimalProjection
    {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))} (hV : isDuplicationStable V) :
    ∃! P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V, isMinimalProjection V P :=
  (existsUnique_isMinimalProjection_iff (duplicationOneEquiv 𝕜 N) V).mp (hV 1 Nat.one_pos).2

/-- On a duplication-stable subspace `V`, every minimal projection onto `duplicatedSubspace V m hm`
coincides with `duplicatedProjection V m hm P_V` for any minimal projection `P_V` onto `V`. -/
theorem isDuplicationStable_eq_duplicatedProjection
    {V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))} (hV : isDuplicationStable V)
    {P : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V} (hP : isMinimalProjection V P)
    {m : ℕ} (hm : 0 < m)
    {Q : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm}
    (hQ : isMinimalProjection (duplicatedSubspace V m hm) Q) :
    Q = duplicatedProjection V m hm P :=
  (hV m hm).2.unique hQ (isMinimalProjection_duplicatedProjection hP m hm)

end DuplicatedSubspace

end Papers.arxiv_2604_10771
