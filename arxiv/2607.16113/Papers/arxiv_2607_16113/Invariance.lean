module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16113.Defs
public import Papers.arxiv_2607_16113.PlancherelChangeOfVars
public import Papers.arxiv_2607_16113.Whitney

import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Equivalence and Transformation Invariance for Quadratic Restriction in `ℝ^5`

Operator bridges and invariance properties under matrix-pair equivalence (`AreEquivQuadPairs`)
and affine transformations of `ℝ³` for the codimension-two quadratic Fourier extension operator
`quadExtensionOp` from Jennifer Duncan and Ana Vargas,
*Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$*
(`arXiv:2607.16113v1`).

## Main declarations

* `Papers.«arxiv-2607.16113».quadExtensionOp_eq_oscExtOp`,
  `Papers.«arxiv-2607.16113».quadExtensionOp_eq_phaseExtOp`: identification of `quadExtensionOp`
  with `oscExtOp` and `phaseExtOp`.
* `Papers.«arxiv-2607.16113».areEquivQuadPairs_equivalence`,
  `Papers.«arxiv-2607.16113».areEquivQuadPairs_isSymm`,
  `Papers.«arxiv-2607.16113».areEquivQuadPairs_isIrreducibleQuadPair`: equivalence relation
  properties and preservation of matrix symmetry and irreducibility under `AreEquivQuadPairs`.
* `Papers.«arxiv-2607.16113».areEquivQuadPairs_satisfiesCM`,
  `Papers.«arxiv-2607.16113».areEquivQuadPairs_satisfiesD`,
  `Papers.«arxiv-2607.16113».areEquivQuadPairs_satisfiesR`: invariance of `(CM)`, `(D)`, and
  `(R_{d'})` under `AreEquivQuadPairs`.
* `Papers.«arxiv-2607.16113».holdsQuadRestriction_congr_gl`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_forall_compact_of_areEquivQuadPairs`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_forall_compact_iff_of_areEquivQuadPairs`:
  invariance of `HoldsQuadRestriction` under simultaneous `GL₃(ℝ) × GL₂(ℝ)` transformations.
* `Papers.«arxiv-2607.16113».holdsQuadRestriction_mono`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_translate`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_smul`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_of_unitCube`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_unitCube_of_nonempty_interior`: subset
  monotonicity, translation and dilation invariance, and reduction of compact-domain restriction
  estimates to the unit cube `[0, 1]³`.

## Source correspondence

From `L4-estimates_archiv_submission.tex`:
* `\eqref{surface}`, `\eqref{operator}`, `\eqref{estimate}`: `quadExtensionOp_eq_oscExtOp`,
  `quadExtensionOp_eq_phaseExtOp`.
* `\eqref{equiv}` and Section 1 (`L247–251`): `areEquivQuadPairs_equivalence`,
  `areEquivQuadPairs_isSymm`, `areEquivQuadPairs_isIrreducibleQuadPair`,
  `holdsQuadRestriction_congr_gl`, `holdsQuadRestriction_forall_compact_of_areEquivQuadPairs`.
* `\eqref{CM}`, `\eqref{D}`, `\eqref{Rd}`: `areEquivQuadPairs_satisfiesCM`,
  `areEquivQuadPairs_satisfiesD`, `areEquivQuadPairs_satisfiesR`.
* Proof of `\ref{linearCM}` (rescaling to `[0, 1]³`): `holdsQuadRestriction_mono`,
  `holdsQuadRestriction_translate`, `holdsQuadRestriction_smul`,
  `holdsQuadRestriction_of_unitCube`, `holdsQuadRestriction_unitCube_of_nonempty_interior`.

-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2607_16113

open MeasureTheory

noncomputable section

section OperatorBridges

/-- The quadratic extension operator `quadExtensionOp A B K f` agrees pointwise with the
oscillatory extension operator `oscExtOp (quadForm A) (quadForm B) K f`. -/
theorem quadExtensionOp_eq_oscExtOp (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K f x = oscExtOp (quadForm A) (quadForm B) K f x := by
  rw [quadExtensionOp_def, oscExtOp_def]
  simp_rw [inner_quadSurfaceMap]

/-- The quadratic extension operator `quadExtensionOp A B K f` agrees pointwise with
`phaseExtOp (fun ξ ↦ (quadForm A ξ, quadForm B ξ)) K f`. -/
theorem quadExtensionOp_eq_phaseExtOp (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K f x =
      phaseExtOp (fun ξ ↦ (quadForm A ξ, quadForm B ξ)) K f x := by
  rw [quadExtensionOp_def, phaseExtOp_def]
  simp_rw [inner_quadSurfaceMap]

end OperatorBridges

section EquivAndCurvatureInvariance

private theorem gl_inv_mul_val {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (M⁻¹).1 * M.1 = 1 :=
  congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ X.1) (inv_mul_cancel M)

private theorem gl_mul_inv_val {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    M.1 * (M⁻¹).1 = 1 :=
  congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ X.1) (mul_inv_cancel M)

private theorem gl_det_ne_zero {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) : M.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M.1).mp (Units.isUnit M)).ne_zero

private theorem isSymm_congr_gl {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : (M.1ᵀ * A * M.1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- `AreEquivQuadPairs` defines an equivalence relation on pairs of `3 × 3` real matrices. -/
theorem areEquivQuadPairs_equivalence :
    Equivalence (fun p q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      AreEquivQuadPairs p.1 p.2 q.1 q.2) :=
  ⟨fun p ↦ areEquivQuadPairs_refl p.1 p.2,
   fun h ↦ areEquivQuadPairs_symm h,
   fun h₁ h₂ ↦ areEquivQuadPairs_trans h₁ h₂⟩

/-- Equivalence of matrix pairs preserves symmetry of both matrices. -/
theorem areEquivQuadPairs_isSymm {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') (hA : A.IsSymm) (hB : B.IsSymm) :
    A'.IsSymm ∧ B'.IsSymm := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  exact ⟨hA' ▸ ((isSymm_congr_gl hA M₁).smul _).add ((isSymm_congr_gl hB M₁).smul _),
    hB' ▸ ((isSymm_congr_gl hA M₁).smul _).add ((isSymm_congr_gl hB M₁).smul _)⟩

private theorem isIrreducibleQuadPair_of_areEquivQuadPairs {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') (hirr : IsIrreducibleQuadPair A B) :
    IsIrreducibleQuadPair A' B' := by
  obtain ⟨hli, hker⟩ := (isIrreducibleQuadPair_def A B).mp hirr
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  refine (isIrreducibleQuadPair_def A' B').mpr ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    have hg0 : g 0 • A' + g 1 • B' = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hcomb : M₁.1ᵀ * ((g 0 * M₂.1 0 0 + g 1 * M₂.1 1 0) • A +
        (g 0 * M₂.1 0 1 + g 1 * M₂.1 1 1) • B) * M₁.1 = 0 := by
      calc _ = g 0 • (M₂.1 0 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 0 1 • (M₁.1ᵀ * B * M₁.1)) +
              g 1 • (M₂.1 1 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 1 1 • (M₁.1ᵀ * B * M₁.1)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_add, smul_smul]; module
        _ = g 0 • A' + g 1 • B' := by rw [← hA', ← hB']
        _ = 0 := hg0
    have hmul : (g 0 * M₂.1 0 0 + g 1 * M₂.1 1 0) • A +
        (g 0 * M₂.1 0 1 + g 1 * M₂.1 1 1) • B = 0 := by
      calc _ = ((M₁⁻¹).1ᵀ * M₁.1ᵀ) * ((g 0 * M₂.1 0 0 + g 1 * M₂.1 1 0) • A +
              (g 0 * M₂.1 0 1 + g 1 * M₂.1 1 1) • B) * (M₁.1 * (M₁⁻¹).1) := by
            rw [← Matrix.transpose_mul, gl_mul_inv_val, Matrix.transpose_one, Matrix.one_mul,
              Matrix.mul_one]
        _ = (M₁⁻¹).1ᵀ * (M₁.1ᵀ * ((g 0 * M₂.1 0 0 + g 1 * M₂.1 1 0) • A +
              (g 0 * M₂.1 0 1 + g 1 * M₂.1 1 1) • B) * M₁.1) * (M₁⁻¹).1 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcomb, Matrix.mul_zero, Matrix.zero_mul]
    have hcoeff := hli ![g 0 * M₂.1 0 0 + g 1 * M₂.1 1 0, g 0 * M₂.1 0 1 + g 1 * M₂.1 1 1]
      (by simpa [Fin.sum_univ_two] using hmul)
    have hM2 : M₂.1ᵀ *ᵥ g = 0 := by
      ext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hcoeff 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hcoeff 1
    have hgvec := congrArg ((M₂⁻¹).1ᵀ *ᵥ ·) hM2
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_mul_inv_val, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hgvec
    exact fun i ↦ congrFun hgvec i
  · intro x hAx hBx
    let y : Fin 3 → ℝ := M₁.1 *ᵥ x
    have cancel_M1T (u : Fin 3 → ℝ) (hu : M₁.1ᵀ *ᵥ u = 0) : u = 0 := by
      have h1 := congrArg ((M₁⁻¹).1ᵀ *ᵥ ·) hu
      rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_mul_inv_val, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h0 := cancel_M1T (M₂.1 0 0 • (A *ᵥ y) + M₂.1 0 1 • (B *ᵥ y)) (by
      rw [← hAx, hA']; simp only [y, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul])
    have h1 := cancel_M1T (M₂.1 1 0 • (A *ᵥ y) + M₂.1 1 1 • (B *ᵥ y)) (by
      rw [← hBx, hB']; simp only [y, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul])
    have hM2y (k : Fin 3) : M₂.1 *ᵥ ![(A *ᵥ y) k, (B *ᵥ y) k] = 0 := by
      ext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 k
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 k
    have hAy : A *ᵥ y = 0 := funext fun k ↦ by
      have hk := congrArg ((M₂⁻¹).1 *ᵥ ·) (hM2y k)
      rw [Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hk
      exact congrFun hk 0
    have hBy : B *ᵥ y = 0 := funext fun k ↦ by
      have hk := congrArg ((M₂⁻¹).1 *ᵥ ·) (hM2y k)
      rw [Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hk
      exact congrFun hk 1
    have hx0 := congrArg ((M₁⁻¹).1 *ᵥ ·) (hker y hAy hBy)
    rwa [Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hx0

/-- Equivalence of matrix pairs preserves irreducibility. -/
theorem areEquivQuadPairs_isIrreducibleQuadPair {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') :
    IsIrreducibleQuadPair A B ↔ IsIrreducibleQuadPair A' B' :=
  ⟨isIrreducibleQuadPair_of_areEquivQuadPairs h,
   isIrreducibleQuadPair_of_areEquivQuadPairs (areEquivQuadPairs_symm h)⟩

private def glTransposeCLE {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 (M.1ᵀ *ᵥ y.ofLp)
      invFun := fun y ↦ WithLp.toLp 2 ((M⁻¹).1ᵀ *ᵥ y.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun y ↦ by ext i; simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      right_inv := fun y ↦ by ext i; simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul] }

private lemma measurable_cmIntegrand (A B : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (ENNReal.ofReal |(z 0 • A + z 1 • B).det|) ^ (-γ)) :=
  (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.comp
    (Continuous.matrix_det (continuous_matrix fun _ _ ↦ by fun_prop))).measurable).pow_const (-γ)

private theorem satisfiesCM_annulus_bounds_lt_top {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hCM : SatisfiesCM A B) {γ r₀ R₀ : ℝ} (hγ0 : 0 < γ) (hγ23 : γ < 2 / 3) (hr₀ : 0 < r₀) :
    ∫⁻ z in {z : EuclideanSpace ℝ (Fin 2) | r₀ < ‖z‖ ∧ ‖z‖ < R₀},
      (ENNReal.ofReal |(z 0 • A + z 1 • B).det|) ^ (-γ) < ⊤ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | r₀ < ‖z‖ ∧ ‖z‖ < R₀}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
    (ENNReal.ofReal |(z 0 • A + z 1 • B).det|) ^ (-γ)
  have hFm : Measurable F := measurable_cmIntegrand A B γ
  rw [← lintegral_indicator hS,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hFm.indicator hS)]
  simp_rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 by simp, pow_one]
  let c : ℝ≥0∞ := volume (Set.Ioo r₀ R₀) *
    (ENNReal.ofReal R₀ * (ENNReal.ofReal (r₀ ^ 3)) ^ (-γ))
  have hc_top : c < ⊤ := ENNReal.mul_lt_top
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
          exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos hr₀ 3)) ENNReal.ofReal_ne_top))
  have hinner (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * S.indicator F (r • (u : EuclideanSpace ℝ (Fin 2)))) ≤
        c * F (u : EuclideanSpace ℝ (Fin 2)) := by
    have hle : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * S.indicator F (r • (u : EuclideanSpace ℝ (Fin 2))) ≤
          (Set.Ioo r₀ R₀).indicator (fun _ ↦
            (ENNReal.ofReal R₀ * (ENNReal.ofReal (r₀ ^ 3)) ^ (-γ)) *
              F (u : EuclideanSpace ℝ (Fin 2))) r := fun r hr ↦ by
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin 2))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hmem : r • (u : EuclideanSpace ℝ (Fin 2)) ∈ S ↔ r ∈ Set.Ioo r₀ R₀ := by simp [S, hnorm]
      by_cases hru : r ∈ Set.Ioo r₀ R₀
      · rw [Set.indicator_of_mem (hmem.mpr hru), Set.indicator_of_mem hru, mul_assoc]
        have hm : (r • (u : EuclideanSpace ℝ (Fin 2))) 0 • A +
            (r • (u : EuclideanSpace ℝ (Fin 2))) 1 • B = r • (u.1 0 • A + u.1 1 • B) := by
          simp [PiLp.smul_apply, smul_add, smul_smul]
        have hF : F (r • (u : EuclideanSpace ℝ (Fin 2))) =
            (ENNReal.ofReal (r ^ 3)) ^ (-γ) * F (u : EuclideanSpace ℝ (Fin 2)) := by
          dsimp only [F]
          rw [hm, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hr 3),
            ENNReal.ofReal_mul (pow_pos hr 3).le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
        rw [hF, ← mul_assoc, ← mul_assoc]
        refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hru.2.le) ?_) le_rfl
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr₀.le hru.1.le 3)) hγ0.le
      · rw [Set.indicator_of_notMem (mt hmem.mp hru), Set.indicator_of_notMem hru, mul_zero]
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_eq ?_
    rw [setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.mpr fun r hr ↦ hr₀.trans (Set.mem_Ioo.mp hr).1, setLIntegral_const]
    dsimp only [c]; ring
  calc ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal r * S.indicator F (r • (u : EuclideanSpace ℝ (Fin 2))))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere)
      ≤ ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c * F u.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) := lintegral_mono hinner
    _ = c * ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F u.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :=
        lintegral_const_mul _ (hFm.comp continuous_subtype_val.measurable)
    _ < ⊤ := ENNReal.mul_lt_top hc_top ((satisfiesCM_def A B).mp hCM γ hγ0 hγ23)

private theorem satisfiesCM_of_areEquivQuadPairs {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') (hCM : SatisfiesCM A B) : SatisfiesCM A' B' := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  rw [satisfiesCM_iff_annulus]
  intro γ hγ0 hγ23
  let e := glTransposeCLE M₂
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hImgS : MeasurableSet (e '' S) := hemb.measurableSet_image' hS
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
    (ENNReal.ofReal |(z 0 • A + z 1 • B).det|) ^ (-γ)
  have hFm : Measurable F := measurable_cmIntegrand A B γ
  have hmat (y : EuclideanSpace ℝ (Fin 2)) :
      y 0 • A' + y 1 • B' = M₁.1ᵀ * ((e y) 0 • A + (e y) 1 • B) * M₁.1 := by
    have he0 : (e y) 0 = M₂.1 0 0 * y 0 + M₂.1 1 0 * y 1 := by
      simp [e, glTransposeCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he1 : (e y) 1 = M₂.1 0 1 * y 0 + M₂.1 1 1 * y 1 := by
      simp [e, glTransposeCLE, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hA', hB', he0, he1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul]
    module
  have hdet_pos : 0 < M₁.1.det ^ 2 := sq_pos_of_ne_zero (gl_det_ne_zero M₁)
  let c₁ : ℝ≥0∞ := (ENNReal.ofReal (M₁.1.det ^ 2)) ^ (-γ)
  have hc₁_top : c₁ < ⊤ := by
    dsimp only [c₁]; rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdet_pos) ENNReal.ofReal_ne_top
  have hF' (y : EuclideanSpace ℝ (Fin 2)) :
      (ENNReal.ofReal |(y 0 • A' + y 1 • B').det|) ^ (-γ) = c₁ * F (e y) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show M₁.1.det * ((e y) 0 • A + (e y) 1 • B).det * M₁.1.det =
        M₁.1.det ^ 2 * ((e y) 0 • A + (e y) 1 • B).det by ring,
      abs_mul, abs_of_pos hdet_pos, ENNReal.ofReal_mul hdet_pos.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp_rw [hF']
  rw [show (fun y ↦ c₁ * F (e y)) = fun y ↦ c₁ * (F ∘ e) y from rfl,
    lintegral_const_mul c₁ (hFm.comp e.continuous.measurable)]
  have hcov : ∫⁻ y in S, (F ∘ e) y =
      ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)))⁻¹| * ∫⁻ z in e '' S, F z := by
    have hind (y : EuclideanSpace ℝ (Fin 2)) :
        S.indicator (F ∘ e) y = ((e '' S).indicator F) (e y) := by
      by_cases hy : y ∈ S
      · simp [hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
        rintro ⟨y', hy', hyy'⟩; exact hy (e.injective hyy' ▸ hy')
    have hmap_e : Measure.map e volume = ENNReal.ofReal |(LinearMap.det
        (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))⁻¹| • volume := by
      have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
        e.toLinearEquiv.isUnit_det'.ne_zero
      simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hm; exact hm
    rw [← lintegral_indicator hS]
    simp_rw [hind]
    rw [← lintegral_map (hFm.indicator hImgS) e.continuous.measurable, hmap_e,
      lintegral_smul_measure, lintegral_indicator hImgS, smul_eq_mul]
  rw [show ∫⁻ y in {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1}, (F ∘ e) y =
      ∫⁻ y in S, (F ∘ e) y from rfl, hcov]
  let C₁ : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1
  let r₀ : ℝ := (2 * C₁)⁻¹
  let R₀ : ℝ := ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1
  have himg_sub : e '' S ⊆ {z : EuclideanSpace ℝ (Fin 2) | r₀ < ‖z‖ ∧ ‖z‖ < R₀} := by
    rintro z ⟨y, hy, rfl⟩; refine ⟨?_, ?_⟩
    · have hle : ‖y‖ ≤ C₁ * ‖e y‖ := by
        simpa [e.symm_apply_apply] using
          ((e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm (e y)).trans
            (mul_le_mul_of_nonneg_right (by simp [C₁]) (norm_nonneg _))
      have hC₁_pos : 0 < C₁ := by positivity
      have hhalf : 1 / 2 < C₁ * ‖e y‖ := hy.1.trans_le hle
      dsimp only [r₀]; calc (2 * C₁)⁻¹ = (1 / 2) * C₁⁻¹ := by rw [mul_inv, one_div]
        _ < (C₁ * ‖e y‖) * C₁⁻¹ := by gcongr
        _ = ‖e y‖ := by field_simp
    · have hle : ‖e y‖ ≤ ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * ‖y‖ :=
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm y
      have h1 := mul_le_of_le_one_right (a := ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))‖) (norm_nonneg _) hy.2.le
      linarith [hle.trans h1]
  exact ENNReal.mul_lt_top hc₁_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_mono_set himg_sub).trans_lt
      (satisfiesCM_annulus_bounds_lt_top hCM hγ0 hγ23 (by positivity))))

/-- Equivalence of matrix pairs preserves the Christ–Mockenhaupt condition `(CM)`. -/
theorem areEquivQuadPairs_satisfiesCM {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') : SatisfiesCM A B ↔ SatisfiesCM A' B' :=
  ⟨satisfiesCM_of_areEquivQuadPairs h,
   satisfiesCM_of_areEquivQuadPairs (areEquivQuadPairs_symm h)⟩

private theorem satisfiesD_of_areEquivQuadPairs {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') (hD : SatisfiesD A B) : SatisfiesD A' B' := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  rw [satisfiesD_def] at hD ⊢
  intro w hw
  let w₀ : Fin 3 → ℝ := (M₁⁻¹).1ᵀ *ᵥ w
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ hw <| by
    have h1 := congrArg (M₁.1ᵀ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_inv_mul_val, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  obtain ⟨η, hη⟩ := hD w₀ hw₀
  let ξ : Fin 3 → ℝ := (M₁⁻¹).1 *ᵥ η
  refine ⟨ξ, ?_⟩
  let L₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![M₂.1 0 0, M₂.1 0 1, 0], ![M₂.1 1 0, M₂.1 1 1, 0], ![0, 0, 1]]
  have hL₃ : L₃.det ≠ 0 := by
    rw [show L₃.det = M₂.1.det by simp [L₃, Matrix.det_fin_three, Matrix.det_fin_two]]
    exact gl_det_ne_zero M₂
  have hmat : Matrix.of ![A' *ᵥ ξ, B' *ᵥ ξ, w] =
      L₃ * Matrix.of ![A *ᵥ η, B *ᵥ η, w₀] * M₁.1 := by
    have hMξ : M₁.1 *ᵥ ξ = η := by simp [ξ, Matrix.mulVec_mulVec]
    have hMw : M₁.1ᵀ *ᵥ w₀ = w := by simp [w₀, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    have hrow0 : A' *ᵥ ξ = M₁.1ᵀ *ᵥ (M₂.1 0 0 • (A *ᵥ η) + M₂.1 0 1 • (B *ᵥ η)) := by
      rw [hA']; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hMξ,
        Matrix.mulVec_add, Matrix.mulVec_smul]
    have hrow1 : B' *ᵥ ξ = M₁.1ᵀ *ᵥ (M₂.1 1 0 • (A *ᵥ η) + M₂.1 1 1 • (B *ᵥ η)) := by
      rw [hB']; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hMξ,
        Matrix.mulVec_add, Matrix.mulVec_smul]
    ext i j; fin_cases i
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, L₃, Matrix.mulVec, dotProduct, mul_comm,
        mul_left_comm, mul_assoc, add_assoc] using congrFun hrow0 j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, L₃, Matrix.mulVec, dotProduct, mul_comm,
        mul_left_comm, mul_assoc, add_assoc] using congrFun hrow1 j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three, L₃, Matrix.mulVec, dotProduct, mul_comm] using
        (congrFun hMw j).symm
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hL₃ hη) (gl_det_ne_zero M₁)

/-- Equivalence of matrix pairs preserves condition `(D)`. -/
theorem areEquivQuadPairs_satisfiesD {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') : SatisfiesD A B ↔ SatisfiesD A' B' :=
  ⟨satisfiesD_of_areEquivQuadPairs h,
   satisfiesD_of_areEquivQuadPairs (areEquivQuadPairs_symm h)⟩

private theorem satisfiesR_of_areEquivQuadPairs {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') {d' : ℕ} (hR : SatisfiesR d' A B) :
    SatisfiesR d' A' B' := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  rw [satisfiesR_iff_matrix] at hR ⊢
  obtain ⟨⟨E, hEli, ⟨μ₁, μ₂, hμeq⟩, hEmax⟩, hmin⟩ := hR
  let mulM₁ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v ↦ M₁.1 *ᵥ v, invFun := fun v ↦ (M₁⁻¹).1 *ᵥ v,
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _,
      map_smul' := fun _ _ ↦ Matrix.mulVec_smul _ _ _,
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec],
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec] }
  have hcol_li (F : Matrix (Fin 3) (Fin 2) ℝ) :
      LinearIndependent ℝ (M₁.1 * F).col ↔ LinearIndependent ℝ F.col := by
    have hcol : (M₁.1 * F).col = fun j ↦ mulM₁ (F.col j) := by
      ext j i; simp [mulM₁, Matrix.col, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [hcol]; exact (mulM₁ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).linearIndependent_iff mulM₁.ker
  have hrank_eq (F : Matrix (Fin 3) (Fin 2) ℝ) (lam₁ lam₂ : ℝ) :
      (Fᵀ * (lam₁ • A' + lam₂ • B') * F).rank =
        ((M₁.1 * F)ᵀ * ((M₂.1ᵀ *ᵥ ![lam₁, lam₂]) 0 • A +
          (M₂.1ᵀ *ᵥ ![lam₁, lam₂]) 1 • B) * (M₁.1 * F)).rank := by
    congr 1; rw [hA', hB']
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
    module
  have hM₂_inv (ν₁ ν₂ : ℝ) : ∃ lam₁ lam₂ : ℝ, M₂.1ᵀ *ᵥ ![lam₁, lam₂] = ![ν₁, ν₂] := by
    let lam := (M₂⁻¹).1ᵀ *ᵥ ![ν₁, ν₂]
    refine ⟨lam 0, lam 1, ?_⟩
    rw [show ![lam 0, lam 1] = lam from funext fun i ↦ by fin_cases i <;> rfl,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_inv_mul_val, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hE_inv : M₁.1 * ((M₁⁻¹).1 * E) = E := by
    rw [← Matrix.mul_assoc, gl_mul_inv_val, Matrix.one_mul]
  refine ⟨⟨(M₁⁻¹).1 * E, ?_, ?_, ?_⟩, fun F hFli ↦ ?_⟩
  · rw [← hcol_li, hE_inv]; exact hEli
  · obtain ⟨lam₁, lam₂, hlam⟩ := hM₂_inv μ₁ μ₂
    exact ⟨lam₁, lam₂, by rw [hrank_eq, hE_inv, hlam]; simpa using hμeq⟩
  · intro lam₁ lam₂; rw [hrank_eq, hE_inv]; exact hEmax _ _
  · obtain ⟨ν₁, ν₂, hν⟩ := hmin (M₁.1 * F) ((hcol_li F).mpr hFli)
    obtain ⟨lam₁, lam₂, hlam⟩ := hM₂_inv ν₁ ν₂
    exact ⟨lam₁, lam₂, by rw [hrank_eq, hlam]; simpa using hν⟩

/-- Equivalence of matrix pairs preserves condition `(R_{d'})` for every `d' : ℕ`. -/
theorem areEquivQuadPairs_satisfiesR {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') (d' : ℕ) :
    SatisfiesR d' A B ↔ SatisfiesR d' A' B' :=
  ⟨satisfiesR_of_areEquivQuadPairs h,
   satisfiesR_of_areEquivQuadPairs (areEquivQuadPairs_symm h)⟩

end EquivAndCurvatureInvariance

section RestrictionInvariance

private lemma continuous_quadExtensionOp_any (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    Continuous (quadExtensionOp A B K f) := by
  by_cases hf : IntegrableOn f K
  · exact continuous_quadExtensionOp A B K hf
  · have h0 : quadExtensionOp A B K f = 0 := by
      ext x
      rw [quadExtensionOp_def]
      exact integral_undef (mt (integrableOn_quadExtensionOp_integrand_iff A B K f x).mp hf)
    rw [h0]; exact continuous_zero

private lemma eLpNorm_const_mul_real (c : ℝ) (F : EuclideanSpace ℝ (Fin 5) → ℂ) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ (c : ℂ) * F x) q volume =
      ENNReal.ofReal |c| * eLpNorm F q volume := by
  have h1 : (fun x ↦ (c : ℂ) * F x) = c • F := funext fun x ↦ by
    simp [Complex.real_smul]
  rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

private lemma map_affine_volume (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    let d₃ : ℝ := |(LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)))⁻¹|
    Measure.map (fun η ↦ e₃ η + v) volume = ENNReal.ofReal d₃ • volume := by
  have hdet₃ : LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    e₃.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map e₃ volume = ENNReal.ofReal |(LinearMap.det
      (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))⁻¹| • volume := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet₃
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hm
    exact hm
  rw [show (fun η ↦ e₃ η + v) = (· + v) ∘ e₃ from rfl,
    ← Measure.map_map (measurable_add_const v) e₃.continuous.measurable, hmap,
    Measure.map_smul, (measurePreserving_add_right volume v).map_eq]
  exact (measurable_add_const v).aemeasurable

private lemma measurableEmbedding_affine
    (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    MeasurableEmbedding (fun η ↦ e₃ η + v) := by
  let hφ := e₃.toHomeomorph.trans (Homeomorph.addRight v)
  have hcoe : (hφ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = fun η ↦ e₃ η + v := rfl
  exact hcoe ▸ hφ.measurableEmbedding

private lemma map_affine_restrict
    (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) {K K' : Set (EuclideanSpace ℝ (Fin 3))}
    (hK' : K' = (fun ξ ↦ e₃.symm (ξ - v)) '' K) :
    (volume.restrict K').map (fun η ↦ e₃ η + v) =
      ENNReal.ofReal |(LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)))⁻¹| • volume.restrict K := by
  have hK'_pre : K' = (fun η ↦ e₃ η + v) ⁻¹' K := by
    rw [hK']; ext η; exact ⟨fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simp [hξ],
      fun hη ↦ ⟨e₃ η + v, hη, by simp⟩⟩
  rw [hK'_pre, ← (measurableEmbedding_affine e₃ v).restrict_map, map_affine_volume e₃ v,
    Measure.restrict_smul]

private lemma hop_affine_eq
    {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ} {K K' : Set (EuclideanSpace ℝ (Fin 3))}
    (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (hK' : K' = (fun ξ ↦ e₃.symm (ξ - v)) '' K)
    (e₅ : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    (c : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hphase : ∀ x η,
      inner ℝ x (quadSurfaceMap A' B' η) = c x + inner ℝ (e₅ x) (quadSurfaceMap A B (e₃ η + v)))
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A' B' K' g x = Complex.exp (Complex.I * (c x : ℂ)) *
      (((|(LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)))⁻¹| : ℝ) : ℂ) *
        quadExtensionOp A B K (fun ξ ↦ g (e₃.symm (ξ - v))) (e₅ x)) := by
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun η ↦ e₃ η + v
  let φInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun ξ ↦ e₃.symm (ξ - v)
  let d₃ : ℝ := |(LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)))⁻¹|
  have hd₃_pos : 0 < d₃ := abs_pos.mpr (inv_ne_zero e₃.toLinearEquiv.isUnit_det'.ne_zero)
  let f₀ : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
    Complex.exp (Complex.I * ((c x : ℂ) + (inner ℝ (e₅ x) (quadSurfaceMap A B ξ) : ℂ))) *
      (g ∘ φInv) ξ
  have hcomp : (fun η ↦ Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A' B' η) : ℂ)) *
        g η) = fun η ↦ f₀ (φ η) := by
    ext η; simp only [f₀, Function.comp_apply, hphase x η, Complex.ofReal_add, φ, φInv]; simp
  rw [quadExtensionOp_def, quadExtensionOp_def, hcomp,
    ((measurableEmbedding_affine e₃ v).integral_map f₀).symm,
    map_affine_restrict e₃ v hK', integral_smul_measure, ENNReal.toReal_ofReal hd₃_pos.le,
    Complex.real_smul]
  have hf₀_eq : ∫ ξ in K, f₀ ξ = Complex.exp (Complex.I * (c x : ℂ)) *
      ∫ ξ in K, Complex.exp (Complex.I * (inner ℝ (e₅ x) (quadSurfaceMap A B ξ) : ℂ)) *
        (g ∘ φInv) ξ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      simp only [f₀, mul_add, Complex.exp_add, mul_assoc])
  rw [hf₀_eq]; dsimp only [d₃, φInv, Function.comp_apply]; change _ = _; ring

private lemma holdsQuadRestriction_iff_of_affine_phase
    {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    {K K' : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞}
    (e₃ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (hK' : K' = (fun ξ ↦ e₃.symm (ξ - v)) '' K)
    (e₅ : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    (c : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hphase : ∀ x η,
      inner ℝ x (quadSurfaceMap A' B' η) =
        c x + inner ℝ (e₅ x) (quadSurfaceMap A B (e₃ η + v))) :
    HoldsQuadRestriction A B K p q ↔ HoldsQuadRestriction A' B' K' p q := by
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun η ↦ e₃ η + v
  let φInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun ξ ↦ e₃.symm (ξ - v)
  let d₃ : ℝ := |(LinearMap.det (e₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)))⁻¹|
  have hd₃_pos : 0 < d₃ := abs_pos.mpr (inv_ne_zero e₃.toLinearEquiv.isUnit_det'.ne_zero)
  have hmap_restrict : (volume.restrict K').map φ = ENNReal.ofReal d₃ • volume.restrict K :=
    map_affine_restrict e₃ v hK'
  have heLp_domain (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
      eLpNorm g p (volume.restrict K') =
        ENNReal.ofReal d₃ ^ (1 / p).toReal * eLpNorm (g ∘ φInv) p (volume.restrict K) := by
    have hcomp : (g ∘ φInv) ∘ φ = g := funext fun η ↦ by simp [φ, φInv]
    calc eLpNorm g p (volume.restrict K')
        = eLpNorm ((g ∘ φInv) ∘ φ) p (volume.restrict K') := by rw [hcomp]
      _ = eLpNorm (g ∘ φInv) p ((volume.restrict K').map φ) :=
          (measurableEmbedding_affine e₃ v).eLpNorm_map_measure.symm
      _ = ENNReal.ofReal d₃ ^ (1 / p).toReal * eLpNorm (g ∘ φInv) p (volume.restrict K) := by
          rw [hmap_restrict,
            eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hd₃_pos).ne', smul_eq_mul]
  have hmem_domain (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
      MemLp g p (volume.restrict K') ↔ MemLp (g ∘ φInv) p (volume.restrict K) := by
    have hdp_pos : 0 < ENNReal.ofReal d₃ ^ (1 / p).toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd₃_pos) ENNReal.ofReal_ne_top
    have hdp_top : ENNReal.ofReal d₃ ^ (1 / p).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    rw [memLp_iff, memLp_iff, heLp_domain, ENNReal.mul_lt_top_iff]
    exact ⟨by rintro (⟨_, h2r⟩ | h0 | h0); exacts [h2r, absurd h0 hdp_pos.ne', by simp [h0]],
      fun h2 ↦ Or.inl ⟨hdp_top.lt_top, h2⟩⟩
  let d₅q : ℝ := |(LinearMap.det (e₅ : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 5)))⁻¹| ^ (1 / q).toReal
  have hd₅q_pos : 0 < d₅q := Real.rpow_pos_of_pos
    (abs_pos.mpr (inv_ne_zero e₅.toLinearEquiv.isUnit_det'.ne_zero)) _
  have hd₃p_pos : 0 < d₃ ^ (1 / p).toReal := Real.rpow_pos_of_pos hd₃_pos _
  have heLp_op (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
      eLpNorm (quadExtensionOp A' B' K' g) q volume =
        ENNReal.ofReal (d₃ * d₅q) * eLpNorm (quadExtensionOp A B K (g ∘ φInv)) q volume := by
    have hF_cont : Continuous (fun x ↦ (d₃ : ℂ) * quadExtensionOp A B K (g ∘ φInv) (e₅ x)) :=
      continuous_const.mul ((continuous_quadExtensionOp_any A B K (g ∘ φInv)).comp e₅.continuous)
    have hnorm (x) : ‖quadExtensionOp A' B' K' g x‖ =
        ‖(d₃ : ℂ) * quadExtensionOp A B K (g ∘ φInv) (e₅ x)‖ := by
      rw [hop_affine_eq e₃ v hK' e₅ c hphase g x, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
    rw [eLpNorm_congr_norm_ae (continuous_quadExtensionOp_any A' B' K' g).aestronglyMeasurable
        hF_cont.aestronglyMeasurable (ae_of_all _ hnorm),
      eLpNorm_const_mul_real, abs_of_pos hd₃_pos,
      show (fun x ↦ quadExtensionOp A B K (g ∘ φInv) (e₅ x)) =
        quadExtensionOp A B K (g ∘ φInv) ∘ e₅ from rfl,
      Measure.eLpNorm_comp_continuousLinearEquiv volume _ e₅ q, ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hd₃_pos.le]
  have hc_dom : ENNReal.ofReal d₃ ^ (1 / p).toReal = ENNReal.ofReal (d₃ ^ (1 / p).toReal) :=
    ENNReal.ofReal_rpow_of_nonneg hd₃_pos.le ENNReal.toReal_nonneg
  constructor
  · intro hhold
    obtain ⟨C, hC, hbd⟩ := (holdsQuadRestriction_def A B K p q).mp hhold
    refine (holdsQuadRestriction_def A' B' K' p q).mpr
      ⟨C * (d₃ * d₅q) / d₃ ^ (1 / p).toReal, by positivity, fun g hg ↦ ?_⟩
    have h1 := hbd (g ∘ φInv) ((hmem_domain g).mp hg)
    rw [heLp_op g, heLp_domain g, hc_dom]
    calc ENNReal.ofReal (d₃ * d₅q) * eLpNorm (quadExtensionOp A B K (g ∘ φInv)) q volume
        ≤ ENNReal.ofReal (d₃ * d₅q) *
            (ENNReal.ofReal C * eLpNorm (g ∘ φInv) p (volume.restrict K)) := by gcongr
      _ = ENNReal.ofReal (C * (d₃ * d₅q) / d₃ ^ (1 / p).toReal) *
            (ENNReal.ofReal (d₃ ^ (1 / p).toReal) * eLpNorm (g ∘ φInv) p (volume.restrict K)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_comm (d₃ * d₅q) C,
            div_mul_cancel₀ _ hd₃p_pos.ne']
  · intro hhold
    obtain ⟨C, hC, hbd⟩ := (holdsQuadRestriction_def A' B' K' p q).mp hhold
    refine (holdsQuadRestriction_def A B K p q).mpr
      ⟨C * d₃ ^ (1 / p).toReal / (d₃ * d₅q), by positivity, fun f hf ↦ ?_⟩
    let g := f ∘ φ
    have hgf : g ∘ φInv = f := funext fun ξ ↦ by simp [g, φ, φInv]
    have h1 := hbd g ((hmem_domain g).mpr (hgf ▸ hf))
    rw [heLp_op g, heLp_domain g, hc_dom, hgf] at h1
    have hdiv : ENNReal.ofReal (d₃ * d₅q) ≠ 0 ∧ ENNReal.ofReal (d₃ * d₅q) ≠ ⊤ :=
      ⟨(ENNReal.ofReal_pos.mpr (mul_pos hd₃_pos hd₅q_pos)).ne', ENNReal.ofReal_ne_top⟩
    calc eLpNorm (quadExtensionOp A B K f) q volume
        = (ENNReal.ofReal (d₃ * d₅q))⁻¹ *
            (ENNReal.ofReal (d₃ * d₅q) * eLpNorm (quadExtensionOp A B K f) q volume) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hdiv.1 hdiv.2, one_mul]
      _ ≤ (ENNReal.ofReal (d₃ * d₅q))⁻¹ * (ENNReal.ofReal C *
            (ENNReal.ofReal (d₃ ^ (1 / p).toReal) * eLpNorm f p (volume.restrict K))) := by gcongr
      _ = ENNReal.ofReal (C * d₃ ^ (1 / p).toReal / (d₃ * d₅q)) *
            eLpNorm f p (volume.restrict K) := by
          rw [← ENNReal.ofReal_inv_of_pos (mul_pos hd₃_pos hd₅q_pos), ← mul_assoc,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring

private def gl3CLE (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦ WithLp.toLp 2 (M₁.1 *ᵥ η.ofLp),
      invFun := fun ξ ↦ WithLp.toLp 2 ((M₁⁻¹).1 *ᵥ ξ.ofLp),
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add],
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul],
      left_inv := fun η ↦ by ext i; simp [Matrix.mulVec_mulVec],
      right_inv := fun ξ ↦ by ext i; simp [Matrix.mulVec_mulVec] }

private def gl5CongrCLE (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (M₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (splitFiveCLE.trans ((glTransposeCLE (M₁⁻¹)).prodCongr (glTransposeCLE M₂))).trans
    splitFiveCLE.symm

/-- Invariance of `HoldsQuadRestriction` under simultaneous `GL₃(ℝ) × GL₂(ℝ)` transformations of
the matrix pair `(A, B)` and domain `K`. -/
theorem holdsQuadRestriction_congr_gl {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ) (M₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ)
    (hA' : A' = M₂.1 0 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 0 1 • (M₁.1ᵀ * B * M₁.1))
    (hB' : B' = M₂.1 1 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 1 1 • (M₁.1ᵀ * B * M₁.1))
    {K : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞} :
    HoldsQuadRestriction A B K p q ↔
      HoldsQuadRestriction A' B'
        ((fun ξ ↦ WithLp.toLp 2 ((M₁⁻¹).1 *ᵥ ξ.ofLp)) '' K) p q := by
  refine holdsQuadRestriction_iff_of_affine_phase (gl3CLE M₁) 0
    (by simp [gl3CLE]) (gl5CongrCLE M₁ M₂) (fun _ ↦ 0) fun x η ↦ ?_
  rw [zero_add, add_zero, inner_quadSurfaceMap, inner_quadSurfaceMap]
  have hQA : quadForm A' η =
      M₂.1 0 0 * quadForm A (gl3CLE M₁ η) + M₂.1 0 1 * quadForm B (gl3CLE M₁ η) := by
    rw [hA', quadForm_add_mat, quadForm_smul_mat, quadForm_smul_mat]; simp [gl3CLE, quadForm_mulVec]
  have hQB : quadForm B' η =
      M₂.1 1 0 * quadForm A (gl3CLE M₁ η) + M₂.1 1 1 * quadForm B (gl3CLE M₁ η) := by
    rw [hB', quadForm_add_mat, quadForm_smul_mat, quadForm_smul_mat]; simp [gl3CLE, quadForm_mulVec]
  have hlin : x 0 * η 0 + x 1 * η 1 + x 2 * η 2 =
      (gl5CongrCLE M₁ M₂ x) 0 * (gl3CLE M₁ η) 0 +
      (gl5CongrCLE M₁ M₂ x) 1 * (gl3CLE M₁ η) 1 +
      (gl5CongrCLE M₁ M₂ x) 2 * (gl3CLE M₁ η) 2 := by
    have hdot : dotProduct ![x 0, x 1, x 2] η.ofLp =
        dotProduct ((M₁⁻¹).1ᵀ *ᵥ ![x 0, x 1, x 2]) (M₁.1 *ᵥ η.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M₁.1, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_inv_mul_val, Matrix.transpose_one,
        Matrix.one_mulVec]
    simpa [dotProduct, Fin.sum_univ_three, show (gl5CongrCLE M₁ M₂ x) 0 =
        ((M₁⁻¹).1ᵀ *ᵥ ![x 0, x 1, x 2]) 0 from rfl, show (gl5CongrCLE M₁ M₂ x) 1 =
        ((M₁⁻¹).1ᵀ *ᵥ ![x 0, x 1, x 2]) 1 from rfl, show (gl5CongrCLE M₁ M₂ x) 2 =
        ((M₁⁻¹).1ᵀ *ᵥ ![x 0, x 1, x 2]) 2 from rfl, gl3CLE] using hdot
  have hquad : x 3 * quadForm A' η + x 4 * quadForm B' η =
      (gl5CongrCLE M₁ M₂ x) 3 * quadForm A (gl3CLE M₁ η) +
      (gl5CongrCLE M₁ M₂ x) 4 * quadForm B (gl3CLE M₁ η) := by
    rw [hQA, hQB, show (gl5CongrCLE M₁ M₂ x) 3 = (M₂.1ᵀ *ᵥ ![x 3, x 4]) 0 from rfl,
      show (gl5CongrCLE M₁ M₂ x) 4 = (M₂.1ᵀ *ᵥ ![x 3, x 4]) 1 from rfl]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  linarith

/-- If `AreEquivQuadPairs A B A' B'` and `HoldsQuadRestriction A B K p q` holds for every compact
set `K`, then `HoldsQuadRestriction A' B' K p q` holds for every compact set `K`. -/
theorem holdsQuadRestriction_forall_compact_of_areEquivQuadPairs
    {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ} (h : AreEquivQuadPairs A B A' B') {p q : ℝ≥0∞}
    (hhold : ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K → HoldsQuadRestriction A B K p q) :
    ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K → HoldsQuadRestriction A' B' K p q := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := (areEquivQuadPairs_def A B A' B').mp h
  intro K' hK'
  let K : Set (EuclideanSpace ℝ (Fin 3)) := gl3CLE M₁ '' K'
  have hK : IsCompact K := hK'.image (gl3CLE M₁).continuous
  have hK'_eq : K' = (fun ξ ↦ WithLp.toLp 2 ((M₁⁻¹).1 *ᵥ ξ.ofLp)) '' K := by
    ext η; exact ⟨fun hη ↦ ⟨gl3CLE M₁ η, ⟨η, hη, rfl⟩, (gl3CLE M₁).symm_apply_apply η⟩,
      fun ⟨_, ⟨η, hη, rfl⟩, h⟩ ↦ by simpa [gl3CLE, ← h] using hη⟩
  rw [hK'_eq]
  exact (holdsQuadRestriction_congr_gl M₁ M₂ hA' hB').mp (hhold K hK)

/-- `AreEquivQuadPairs A B A' B'` gives an equivalence between `HoldsQuadRestriction` holding on
all compact subsets for `(A, B)` and for `(A', B')`. -/
theorem holdsQuadRestriction_forall_compact_iff_of_areEquivQuadPairs
    {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ} (h : AreEquivQuadPairs A B A' B') (p q : ℝ≥0∞) :
    (∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → HoldsQuadRestriction A B K p q) ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → HoldsQuadRestriction A' B' K p q) :=
  ⟨holdsQuadRestriction_forall_compact_of_areEquivQuadPairs h,
   holdsQuadRestriction_forall_compact_of_areEquivQuadPairs (areEquivQuadPairs_symm h)⟩

/-- Monotonicity of `HoldsQuadRestriction` with respect to subset inclusion on measurable
subdomains `K₁ ⊆ K₂`. -/
theorem holdsQuadRestriction_mono {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞}
    (hsub : K₁ ⊆ K₂) (hK₁ : MeasurableSet K₁) (hhold : HoldsQuadRestriction A B K₂ p q) :
    HoldsQuadRestriction A B K₁ p q := by
  obtain ⟨C, hC, hbd⟩ := (holdsQuadRestriction_def A B K₂ p q).mp hhold
  refine (holdsQuadRestriction_def A B K₁ p q).mpr ⟨C, hC, fun f hf ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := K₁.indicator f
  have hres : (volume.restrict K₂).restrict K₁ = volume.restrict K₁ := by
    rw [Measure.restrict_restrict hK₁, Set.inter_eq_left.mpr hsub]
  have hop_eq : quadExtensionOp A B K₂ g = quadExtensionOp A B K₁ f := by
    ext x; rw [quadExtensionOp_def, quadExtensionOp_def]
    have hind : (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) *
        g ξ) = K₁.indicator (fun ξ ↦
        Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) * f ξ) := by
      ext ξ; by_cases hξ : ξ ∈ K₁ <;> simp [g, hξ]
    rw [hind, setIntegral_indicator hK₁, Set.inter_eq_right.mpr hsub]
  rw [← hop_eq, ← (by rw [eLpNorm_indicator_eq_eLpNorm_restrict hK₁.nullMeasurableSet, hres] :
    eLpNorm g p (volume.restrict K₂) = eLpNorm f p (volume.restrict K₁))]
  exact hbd g ((memLp_indicator_iff_restrict hK₁.nullMeasurableSet).mpr (hres ▸ hf))

private def translate5CLE (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  let uA := (A + Aᵀ) *ᵥ v.ofLp; let uB := (B + Bᵀ) *ᵥ v.ofLp
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 3 * uA 0 + x 4 * uB 0,
        x 1 + x 3 * uA 1 + x 4 * uB 1, x 2 + x 3 * uA 2 + x 4 * uB 2, x 3, x 4],
      invFun := fun y ↦ WithLp.toLp 2 ![y 0 - y 3 * uA 0 - y 4 * uB 0,
        y 1 - y 3 * uA 1 - y 4 * uB 1, y 2 - y 3 * uA 2 - y 4 * uB 2, y 3, y 4],
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring,
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> ring,
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma quadForm_add_right (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ v : EuclideanSpace ℝ (Fin 3)) :
    quadForm A (ξ + v) =
      quadForm A ξ + dotProduct ((A + Aᵀ) *ᵥ v.ofLp) ξ.ofLp + quadForm A v := by
  simp only [quadForm_def, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct, Matrix.add_mulVec]
  have h1 : dotProduct ξ.ofLp (A *ᵥ v.ofLp) = dotProduct (A *ᵥ v.ofLp) ξ.ofLp := dotProduct_comm _ _
  have h2 : dotProduct v.ofLp (A *ᵥ ξ.ofLp) = dotProduct (Aᵀ *ᵥ v.ofLp) ξ.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [h1, h2]; ring

/-- Translation invariance of `HoldsQuadRestriction` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem holdsQuadRestriction_translate {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞}
    (v : EuclideanSpace ℝ (Fin 3)) (hhold : HoldsQuadRestriction A B K p q) :
    HoldsQuadRestriction A B ((fun ξ ↦ ξ + v) '' K) p q := by
  refine (holdsQuadRestriction_iff_of_affine_phase
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) (-v)
    (by ext η; simp [sub_eq_add_neg]) (translate5CLE A B v)
    (fun x ↦ inner ℝ x (quadSurfaceMap A B v)) fun x η ↦ ?_).mp hhold
  conv_lhs => rw [show η = (η + -v) + v by simp]
  rw [inner_quadSurfaceMap, inner_quadSurfaceMap, inner_quadSurfaceMap,
    quadForm_add_right A (η + -v) v, quadForm_add_right B (η + -v) v]
  rw [show translate5CLE A B v x 0 =
      x 0 + x 3 * ((A + Aᵀ) *ᵥ v.ofLp) 0 + x 4 * ((B + Bᵀ) *ᵥ v.ofLp) 0 from rfl,
    show translate5CLE A B v x 1 =
      x 1 + x 3 * ((A + Aᵀ) *ᵥ v.ofLp) 1 + x 4 * ((B + Bᵀ) *ᵥ v.ofLp) 1 from rfl,
    show translate5CLE A B v x 2 =
      x 2 + x 3 * ((A + Aᵀ) *ᵥ v.ofLp) 2 + x 4 * ((B + Bᵀ) *ᵥ v.ofLp) 2 from rfl,
    show translate5CLE A B v x 3 = x 3 from rfl, show translate5CLE A B v x 4 = x 4 from rfl]
  simp only [ContinuousLinearEquiv.refl_apply, PiLp.add_apply, PiLp.neg_apply, dotProduct,
    Fin.sum_univ_three]
  ring

private def smulCLE (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦ r • η, invFun := fun ξ ↦ r⁻¹ • ξ,
      map_add' := fun _ _ ↦ smul_add r _ _, map_smul' := fun _ _ ↦ smul_comm _ _ _,
      left_inv := fun η ↦ inv_smul_smul₀ hr η, right_inv := fun ξ ↦ smul_inv_smul₀ hr ξ }

private def smul5CLE {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (splitFiveCLE.trans ((smulCLE 3 hr).prodCongr (smulCLE 2 (pow_ne_zero 2 hr)))).trans
    splitFiveCLE.symm

/-- Dilation invariance of `HoldsQuadRestriction` for nonzero real scaling factors `r ≠ 0`. -/
theorem holdsQuadRestriction_smul {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞}
    {r : ℝ} (hr : r ≠ 0) (hhold : HoldsQuadRestriction A B K p q) :
    HoldsQuadRestriction A B ((fun ξ ↦ r • ξ) '' K) p q := by
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr
  refine (holdsQuadRestriction_iff_of_affine_phase (smulCLE 3 hr') 0
    (by ext η; simp [smulCLE]) (smul5CLE hr) (fun _ ↦ 0) fun x η ↦ ?_).mp hhold
  rw [zero_add, add_zero, inner_quadSurfaceMap, inner_quadSurfaceMap]
  rw [show (smul5CLE hr x) 0 = r * x 0 from rfl, show (smul5CLE hr x) 1 = r * x 1 from rfl,
    show (smul5CLE hr x) 2 = r * x 2 from rfl, show (smul5CLE hr x) 3 = r ^ 2 * x 3 from rfl,
    show (smul5CLE hr x) 4 = r ^ 2 * x 4 from rfl, show smulCLE 3 hr' η 0 = r⁻¹ * η 0 from rfl,
    show smulCLE 3 hr' η 1 = r⁻¹ * η 1 from rfl, show smulCLE 3 hr' η 2 = r⁻¹ * η 2 from rfl,
    show quadForm A (smulCLE 3 hr' η) = r⁻¹ ^ 2 * quadForm A η from quadForm_smul A r⁻¹ η,
    show quadForm B (smulCLE 3 hr' η) = r⁻¹ ^ 2 * quadForm B η from quadForm_smul B r⁻¹ η]
  field_simp

/-- A quadratic restriction estimate `R_S^*(p → q)` on the unit cube `[0, 1]³` implies the
same estimate on every compact subset `K ⊆ ℝ³`. -/
theorem holdsQuadRestriction_of_unitCube {A B : Matrix (Fin 3) (Fin 3) ℝ} {p q : ℝ≥0∞}
    (hhold : HoldsQuadRestriction A B unitCube p q) :
    ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → HoldsQuadRestriction A B K p q := by
  intro K hK
  obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ ξ ∈ K, ‖ξ‖ ≤ R := by
    rcases hK.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩
    exact ⟨max R₀ 1, by positivity, fun ξ hξ ↦
      (dist_zero_right ξ ▸ Metric.mem_closedBall.mp (hR₀ hξ)).trans (le_max_left _ _)⟩
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ -R)
  let box : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun η ↦ η + v) '' ((fun ξ ↦ (2 * R) • ξ) '' unitCube)
  have hK_sub : K ⊆ box := fun ξ hξ ↦ by
    have hcoord (i : Fin 3) : ξ i ∈ Set.Icc (-R) R := abs_le.mp
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i : |ξ i| ≤ ‖ξ‖).trans (hR ξ hξ))
    let η₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ (ξ i + R) / (2 * R)
    have hη₀ : η₀ ∈ unitCube := by
      rw [mem_unitCube]; intro i; have hi := hcoord i; simp only [η₀, Set.mem_Icc]
      exact ⟨div_nonneg (by linarith [hi.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hi.2])⟩
    refine ⟨(2 * R) • η₀, ⟨η₀, hη₀, rfl⟩, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, η₀]; field_simp; ring
  exact holdsQuadRestriction_mono hK_sub hK.measurableSet
    (holdsQuadRestriction_translate v (holdsQuadRestriction_smul (by positivity) hhold))

/-- A quadratic restriction estimate `R_S^*(p → q)` on any set `K ⊆ ℝ³` with nonempty interior
implies the corresponding estimate on the unit cube `[0, 1]³`. -/
theorem holdsQuadRestriction_unitCube_of_nonempty_interior
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞}
    (hK : (interior K).Nonempty) (hhold : HoldsQuadRestriction A B K p q) :
    HoldsQuadRestriction A B unitCube p q := by
  obtain ⟨ξ₀, hξ₀⟩ := hK
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ₀ hξ₀
  let r : ℝ := ε / 4; have hrpos : 0 < r := by positivity
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := (fun η ↦ η + ξ₀) '' ((fun ξ ↦ r • ξ) '' unitCube)
  have hQ_comp : IsCompact Q :=
    (isCompact_unitCube.image (continuous_const_smul r)).image (continuous_add_const ξ₀)
  have hQ_sub : Q ⊆ K := by
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hrpos.le]
    have hξ_norm_sq : ‖ξ‖ ^ 2 < 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 3, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hm := (mem_unitCube.mp hξ) i; rw [Real.norm_eq_abs, sq_abs]; nlinarith [hm.1, hm.2]
        _ < 2 ^ 2 := by norm_num
    have hξ_lt : ‖ξ‖ < 2 := by nlinarith [norm_nonneg ξ]
    calc r * ‖ξ‖ < (ε / 4) * 2 := by gcongr
      _ < ε := by linarith
  have htrans : (fun ζ ↦ ζ + -ξ₀) '' Q = (fun ξ ↦ r • ξ) '' unitCube := by
    ext η; constructor
    · rintro ⟨_, ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, rfl⟩; exact ⟨ξ, hξ, by simp⟩
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨r • ξ + ξ₀, ⟨r • ξ, ⟨ξ, hξ, rfl⟩, rfl⟩, by simp⟩
  have hsmul : (fun η ↦ r⁻¹ • η) '' ((fun ξ ↦ r • ξ) '' unitCube) = unitCube := by
    ext ξ; constructor
    · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩; dsimp only; rwa [inv_smul_smul₀ hrpos.ne']
    · intro hξ; exact ⟨r • ξ, ⟨ξ, hξ, rfl⟩, inv_smul_smul₀ hrpos.ne' ξ⟩
  have h1 := holdsQuadRestriction_translate (-ξ₀)
    (holdsQuadRestriction_mono hQ_sub hQ_comp.measurableSet hhold)
  rw [htrans] at h1
  have h2 := holdsQuadRestriction_smul (inv_ne_zero hrpos.ne') h1
  rwa [hsmul] at h2

end RestrictionInvariance

end

end Papers.arxiv_2607_16113
