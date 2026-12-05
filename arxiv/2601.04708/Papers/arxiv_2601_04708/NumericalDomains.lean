module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congpei An, Alvise Sommariva, Marco
   Vianello, "On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
   orthogonal bases", arXiv:2601.04708, https://arxiv.org/abs/2601.04708. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04708.Basic
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.AffineInvariance
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Convergence

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Affine Invariance, Halton QMC Stability, and Polynomial Reproduction on Reference Domains

Formalizes the mathematical results of Section 3 of Congpei An, Alvise Sommariva, and Marco
Vianello, *On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
orthogonal bases* (`arXiv:2601.04708v1`), under standard Lean axioms.

## Main declarations

* `hasWeakMZProperty_affineMeasEquiv_iff`, `affine_invariance_weak_mz_and_conditioning`,
  `interval_affine_invariance_weak_mz_and_conditioning`: invariance of `optimalMZLower`,
  `optimalMZUpper`, `optimalMZRelConst`, Gram positive definiteness, `l2CondNumber`, and
  `HasWeakMZProperty` under invertible Euclidean affine maps on $\mathbb{P}_n(\mathbb{R}^d)$ and
  1D affine interval transfers $[-1, 1] \to [a, b]$.
* `euclUnitCube`, `symmetricUnitCube`, `unitToSymmetricCubeLinearEquiv`,
  `unitToSymmetricCubeEquiv`, `halton_qmc_unit_cube_stability`,
  `halton_qmc_symmetric_cube_stability`, `halton_qmc_closed_symmetric_cube_stability`,
  `least_squares_stability_of_mzRelConst_gt_one`: asymptotic weak MZ vanishing $\eta_M(n) \to 0$,
  conditioning convergence $\mathrm{cond}_2(G_M) \to 1$, and eventual $\eta_M(n) < \eta$ with
  positive-definite Gramian for Halton QMC rules on $[0, 1]^d$ and $[-1, 1]^d$, together with
  well-conditioned discrete least-squares stability in the $\eta > 1$, $A > 0$ regime.
* `discreteRelL2Error`, `weighted_discrete_l2_relative_error`: auxiliary-quadrature weighted
  discrete $\ell^2_u$ relative error, exact $L^2(\Omega, \mu)$ coincidence under quadrature
  exactness, and asymptotic convergence along moment-convergent rules.
* `f2_1D`, `f2_2D`, `f2_3D`, `exact_poly_reproduction_vs_hyperinterp`: membership of the degree-15
  test polynomials in $\mathbb{P}_{15}(\mathbb{R}^d)$ ($d = 1, 2, 3$), exact reproduction by
  `weightedLeastSquaresPoly` with zero discrete relative error, and non-projection of
  `unfetteredHyperinterp` whenever $\eta(n) > 0$.

## Source correspondence

`MZ-new.tex` (`arXiv:2601.04708v1`):
* Section 3 opening & Section 3.1 (`MZ-new.tex:375–380`):
  `hasWeakMZProperty_affineMeasEquiv_iff`, `affine_invariance_weak_mz_and_conditioning`,
  `interval_affine_invariance_weak_mz_and_conditioning`.
* Section 2 Remark & Section 3.4–3.5 (`MZ-new.tex:311–313, 569–600, 607`):
  `halton_qmc_unit_cube_stability`, `halton_qmc_symmetric_cube_stability`,
  `halton_qmc_closed_symmetric_cube_stability`, `least_squares_stability_of_mzRelConst_gt_one`,
  `mzRelConst_gt_one_posDef_witness`.
* Section 3.5 (, `MZ-new.tex:613–620`): `discreteRelL2Error`,
  `discreteRelL2Error_eq_sqrt_sum_div`, `weighted_discrete_l2_relative_error`.
* Section 3.5 (`MZ-new.tex:621–676`): `f2_1D`, `f2_2D`, `f2_3D`,
  `f2_1D_mem_euclideanPolySubspace`, `f2_2D_mem_euclideanPolySubspace`,
  `f2_3D_mem_euclideanPolySubspace`, `exact_poly_reproduction_vs_hyperinterp`,
  `exact_reproduction_f2_test_polynomials`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace Papers.arxiv_2601_04708

/-! ### 1. Affine Invariance of Weak MZ Constants and Conditioning -/

section AffineInvariance

/-- Positive definiteness of `cubatureGram w x Φ` forces $\mathbb{R}$-linear independence of `Φ`.
-/
theorem linearIndependent_of_posDef_cubatureGram {α κ ι : Type*} [Fintype κ] [Finite ι]
    {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ} (hG : (cubatureGram w x Φ).PosDef) :
    LinearIndependent ℝ Φ := by
  have := Fintype.ofFinite ι
  rw [cubatureGram_eq_massMatrix] at hG
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices c = 0 by intro j; exact congrFun this j
  by_contra hc_ne
  have hpos : 0 < star c ⬝ᵥ (Quadrature.massMatrix w x Φ *ᵥ c) :=
    hG.dotProduct_mulVec_pos hc_ne
  rw [star_trivial, ← Quadrature.quadInner_sum_smul_self] at hpos
  have hzero : (fun a ↦ ∑ j : ι, c j * Φ j a) = 0 := by
    ext a; simpa [Finset.sum_apply, smul_eq_mul] using congrFun hc a
  rw [hzero, Quadrature.quadInner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Equivalence of `HasWeakMZProperty` on `RadialBasis.euclideanPolySubspace d n` under an
invertible Euclidean affine transformation `T = Quadrature.affineMeasEquiv A b` with Jacobian
weight scaling `|det A|`. -/
theorem hasWeakMZProperty_affineMeasEquiv_iff {d n : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (x : κ → EuclideanSpace ℝ (Fin d)) (C D : ℝ) :
    HasWeakMZProperty
        (fun l ↦
          |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| * w l)
        (fun l ↦ Quadrature.affineMeasEquiv A b (x l))
        volume ((Quadrature.affineMeasEquiv A b) '' Ω)
        (RadialBasis.euclideanPolySubspace d n) C D ↔
      HasWeakMZProperty w x volume Ω (RadialBasis.euclideanPolySubspace d n) C D := by
  set T := Quadrature.affineMeasEquiv A b
  set J := |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hJ : 0 < J := Quadrature.abs_det_pos_of_continuousLinearEquiv A
  have hmeas : ENNReal.ofReal J • Measure.map T (volume.restrict Ω) = volume.restrict (T '' Ω) :=
    Quadrature.smul_map_affineMeasEquiv_restrict_volume A b Ω
  have hint_iff (q : EuclideanSpace ℝ (Fin d) → ℝ) :
      IntegrableOn (fun z ↦ q (T.symm z) ^ 2) (T '' Ω) volume ↔
        IntegrableOn (fun y ↦ q y ^ 2) Ω volume := by
    rw [IntegrableOn, ← hmeas,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr hJ).ne' ENNReal.ofReal_ne_top,
      integrable_map_equiv T]
    simp [Function.comp_def, T.symm_apply_apply, IntegrableOn]
  have hnorm_eq (q : EuclideanSpace ℝ (Fin d) → ℝ) :
      domainL2NormSq volume (T '' Ω) (fun z ↦ q (T.symm z)) = J * domainL2NormSq volume Ω q := by
    rw [domainL2NormSq_def, domainL2NormSq_def, ← hmeas, integral_smul_measure,
      ENNReal.toReal_ofReal hJ.le, integral_map_equiv T, smul_eq_mul]
    simp_rw [T.symm_apply_apply]
  have hcub_eq (q : EuclideanSpace ℝ (Fin d) → ℝ) :
      cubatureEval (fun l ↦ J * w l) (fun l ↦ T (x l)) (fun z ↦ q (T.symm z) ^ 2) =
        J * cubatureEval w x (fun y ↦ q y ^ 2) := by
    rw [cubatureEval_apply, cubatureEval_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [T.symm_apply_apply, mul_assoc]
  rw [hasWeakMZProperty_iff, hasWeakMZProperty_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp : (fun z ↦ q (T.symm z)) ∈ RadialBasis.euclideanPolySubspace d n :=
      Quadrature.comp_affineMeasEquiv_symm_mem_euclideanPolySubspace A b hq
    obtain ⟨hint, hlo, hhi⟩ := h _ hp
    rw [hint_iff] at hint; rw [hnorm_eq, hcub_eq] at hlo hhi
    exact ⟨hint, le_of_mul_le_mul_left (by linarith) hJ, le_of_mul_le_mul_left (by linarith) hJ⟩
  · let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ p (T y)
    have hpq : p = fun z ↦ q (T.symm z) := by ext z; simp [q, T.apply_symm_apply]
    have hq : q ∈ RadialBasis.euclideanPolySubspace d n :=
      (Quadrature.comp_affineMeasEquiv_symm_mem_euclideanPolySubspace_iff A b).mp (hpq ▸ hp)
    obtain ⟨hint, hlo, hhi⟩ := h q hq
    rw [hpq, hint_iff, hnorm_eq, hcub_eq]
    exact ⟨hint, by nlinarith, by nlinarith⟩

/-- **Euclidean domain affine and basis invariance of weak MZ constants and Gram conditioning**:
under any invertible affine map $T(y) = A y + b$ on $\mathbb{R}^d$ with Jacobian $J = |\det A|$,
scaled weights $w'_l = J w_l$, mapped nodes $x'_l = T(x_l)$, and any $L^2$-orthonormal bases
$\Phi$ of $\mathbb{P}_n(\mathbb{R}^d)$ on $\Omega$ and $\Psi$ of $\mathbb{P}_n(\mathbb{R}^d)$ on
$T(\Omega)$, all optimal weak MZ constants, Gram positive definiteness, $\ell^2$ condition
numbers, and `HasWeakMZProperty` predicates coincide. -/
theorem affine_invariance_weak_mz_and_conditioning {d n : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {κ ι ι' : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    {Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {Ψ : ι' → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict Ω) Φ)
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d n)
    (hΨ : Quadrature.IsL2Orthonormal
      (volume.restrict ((Quadrature.affineMeasEquiv A b) '' Ω)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n)
    (C D : ℝ) :
    let T := Quadrature.affineMeasEquiv A b
    let J := |LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
    let w' : κ → ℝ := fun l ↦ J * w l
    let x' : κ → EuclideanSpace ℝ (Fin d) := fun l ↦ T (x l)
    optimalMZLower w' x' Ψ = optimalMZLower w x Φ ∧
      optimalMZUpper w' x' Ψ = optimalMZUpper w x Φ ∧
      optimalMZRelConst w' x' Ψ = optimalMZRelConst w x Φ ∧
      ((cubatureGram w' x' Ψ).PosDef ↔ (cubatureGram w x Φ).PosDef) ∧
      (cubatureGram w' x' Ψ).l2CondNumber = (cubatureGram w x Φ).l2CondNumber ∧
      (HasWeakMZProperty w' x' volume (T '' Ω) (RadialBasis.euclideanPolySubspace d n) C D ↔
        HasWeakMZProperty w x volume Ω (RadialBasis.euclideanPolySubspace d n) C D) := by
  dsimp only
  rw [optimalMZLower_def, optimalMZLower_def, optimalMZUpper_def, optimalMZUpper_def,
    optimalMZRelConst_def, optimalMZRelConst_def, cubatureGram_eq_massMatrix,
    cubatureGram_eq_massMatrix]
  exact ⟨Quadrature.mzLowerConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ hΦ_span hΨ hΨ_span,
    Quadrature.mzUpperConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ hΦ_span hΨ hΨ_span,
    Quadrature.mzRelConst_eq_of_affineMeasEquiv_poly A b Ω w x hΦ hΦ_span hΨ hΨ_span,
    Quadrature.posDef_massMatrix_iff_of_affineMeasEquiv_poly A b Ω w x hΦ hΦ_span hΨ hΨ_span,
    Quadrature.l2CondNumber_massMatrix_eq_of_affineMeasEquiv_poly A b Ω w x hΦ hΦ_span hΨ hΨ_span,
    hasWeakMZProperty_affineMeasEquiv_iff A b Ω w x C D⟩

/-- **1D affine interval transfer (`[-1, 1] → [a, b]`, `a < b`)**: transporting a rule `(w, x)`
and $L^2([-1, 1])$-orthonormal family `Φ` via `Quadrature.intervalAffineMeasEquiv hab` maps
`[-1, 1]` onto `[a, b]`, preserves $L^2$-orthonormality, and leaves `optimalMZLower`,
`optimalMZUpper`, `optimalMZRelConst`, positive definiteness, and `(cubatureGram ...).l2CondNumber`
invariant. -/
theorem interval_affine_invariance_weak_mz_and_conditioning {a b : ℝ} (hab : a < b)
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (w : κ → ℝ) (x : κ → ℝ) {Φ : ι → ℝ → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) Φ) :
    let T := Quadrature.intervalAffineMeasEquiv hab
    let w' : κ → ℝ := fun l ↦ ((b - a) / 2) * w l
    let x' : κ → ℝ := fun l ↦ T (x l)
    let Φ' : ι → ℝ → ℝ := fun j z ↦ Real.sqrt ((b - a) / 2)⁻¹ * Φ j (T.symm z)
    T '' Set.Icc (-1 : ℝ) 1 = Set.Icc a b ∧
      Quadrature.IsL2Orthonormal (volume.restrict (Set.Icc a b)) Φ' ∧
      optimalMZLower w' x' Φ' = optimalMZLower w x Φ ∧
      optimalMZUpper w' x' Φ' = optimalMZUpper w x Φ ∧
      optimalMZRelConst w' x' Φ' = optimalMZRelConst w x Φ ∧
      ((cubatureGram w' x' Φ').PosDef ↔ (cubatureGram w x Φ).PosDef) ∧
      (cubatureGram w' x' Φ').l2CondNumber = (cubatureGram w x Φ).l2CondNumber := by
  dsimp only
  rw [optimalMZLower_def, optimalMZLower_def, optimalMZUpper_def, optimalMZUpper_def,
    optimalMZRelConst_def, optimalMZRelConst_def, cubatureGram_eq_massMatrix,
    cubatureGram_eq_massMatrix]
  exact ⟨Quadrature.intervalAffineMeasEquiv_image_Icc hab,
    Quadrature.isL2Orthonormal_comp_intervalAffineMeasEquiv hab hΦ,
    Quadrature.mzLowerConst_comp_intervalAffineMeasEquiv hab w x Φ,
    Quadrature.mzUpperConst_comp_intervalAffineMeasEquiv hab w x Φ,
    Quadrature.mzRelConst_comp_intervalAffineMeasEquiv hab w x Φ,
    Quadrature.posDef_massMatrix_iff_comp_intervalAffineMeasEquiv hab w x Φ,
    Quadrature.l2CondNumber_massMatrix_comp_intervalAffineMeasEquiv hab w x Φ⟩

end AffineInvariance

/-! ### 2. Halton QMC Stability on `[0, 1]^d` and `[-1, 1]^d` -/

section HaltonQMCStability

/-- Euclidean half-open unit cube $[0, 1)^d$ inside `EuclideanSpace ℝ (Fin d)`, defined as the
image of `MeasureTheory.unitCube d` under `WithLp.toLp 2`. -/
def euclUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (WithLp.toLp 2) '' PaperLib.MeasureTheory.unitCube d

theorem euclUnitCube_def (d : ℕ) :
    euclUnitCube d = (WithLp.toLp 2) '' PaperLib.MeasureTheory.unitCube d := by rfl

@[simp, grind =]
theorem mem_euclUnitCube_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ euclUnitCube d ↔ y.ofLp ∈ PaperLib.MeasureTheory.unitCube d := by
  rw [euclUnitCube_def]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hy ↦ ⟨y.ofLp, hy, rfl⟩⟩

/-- Closed symmetric unit cube $[-1, 1]^d \subseteq \mathbb{R}^d$ (covering $[-1, 1]^2$ for
$d = 2$ and $[-1, 1]^3$ for $d = 3$). -/
def symmetricUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1}

theorem symmetricUnitCube_def (d : ℕ) :
    symmetricUnitCube d = {z | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_symmetricUnitCube_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ symmetricUnitCube d ↔ ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Continuous linear dilation $y \mapsto 2 y$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitToSymmetricCubeLinearEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Units.mk0 (2 : ℝ) two_ne_zero) • ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))

theorem unitToSymmetricCubeLinearEquiv_def (d : ℕ) :
    unitToSymmetricCubeLinearEquiv d =
      (Units.mk0 (2 : ℝ) two_ne_zero) •
        ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by rfl

@[simp, grind =]
theorem unitToSymmetricCubeLinearEquiv_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    unitToSymmetricCubeLinearEquiv d y = (2 : ℝ) • y := by rfl

/-- The Jacobian determinant $|\det(2 I_d)|$ on `EuclideanSpace ℝ (Fin d)` equals $2^d$. -/
theorem abs_det_unitToSymmetricCubeLinearEquiv (d : ℕ) :
    |LinearMap.det
        (unitToSymmetricCubeLinearEquiv d :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| =
      (2 : ℝ) ^ d := by
  have hlin : (unitToSymmetricCubeLinearEquiv d :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (2 : ℝ) • LinearMap.id := by
    ext y i; simp
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one,
    abs_of_pos (by positivity)]

/-- Canonical affine equivalence $y \mapsto 2 y - \mathbf{1}$ mapping $[0, 1)^d$ into
$[-1, 1)^d \subseteq [-1, 1]^d$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitToSymmetricCubeEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  Quadrature.affineMeasEquiv (unitToSymmetricCubeLinearEquiv d)
    (WithLp.toLp 2 fun _ ↦ (-1 : ℝ))

theorem unitToSymmetricCubeEquiv_def (d : ℕ) :
    unitToSymmetricCubeEquiv d =
      Quadrature.affineMeasEquiv (unitToSymmetricCubeLinearEquiv d)
        (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) := by rfl

@[simp, grind =]
theorem unitToSymmetricCubeEquiv_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    unitToSymmetricCubeEquiv d y = (2 : ℝ) • y + WithLp.toLp 2 fun _ ↦ (-1 : ℝ) := by rfl

/-- **Halton QMC weak MZ stability on `[0, 1)^d`**: for the $M$-point equal-weight Halton QMC rule
(`w_M l = M⁻¹`, `x_M l = haltonSeq d (l + 1)`) on `MeasureTheory.unitCube d` and any continuous
$L^2([0, 1)^d)$-orthonormal basis `Φ`, `optimalMZLower → 1`, `optimalMZUpper → 1`,
`optimalMZRelConst → 0`, `(cubatureGram ...).l2CondNumber → 1`, and for every `η ∈ (0, 1)` there
exists `M₀` such that for all `M ≥ M₀`, `optimalMZRelConst < η`, `(cubatureGram ...).PosDef`, and
`HasWeakMZProperty` holds with `(1 - η, 1 + η)`. -/
theorem halton_qmc_unit_cube_stability {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (PaperLib.MeasureTheory.unitCube d)) Φ) :
    let w_M := fun (M : ℕ) (_ : Fin M) ↦ (M : ℝ)⁻¹
    let x_M := fun (M : ℕ) (l : Fin M) ↦ NumberTheory.Discrepancy.haltonSeq d (l.val + 1)
    Filter.Tendsto (fun M ↦ optimalMZLower (w_M M) (x_M M) Φ) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun M ↦ optimalMZUpper (w_M M) (x_M M) Φ) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun M ↦ optimalMZRelConst (w_M M) (x_M M) Φ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun M ↦ (cubatureGram (w_M M) (x_M M) Φ).l2CondNumber) Filter.atTop
        (nhds 1) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ M₀ : ℕ, ∀ M ≥ M₀,
        optimalMZRelConst (w_M M) (x_M M) Φ < η ∧
          (cubatureGram (w_M M) (x_M M) Φ).PosDef ∧
          HasWeakMZProperty (w_M M) (x_M M) volume (PaperLib.MeasureTheory.unitCube d)
            (Submodule.span ℝ (Set.range Φ)) (1 - η) (1 + η) := by
  dsimp only
  have htend := (NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq d).tendsto_quadInner
    (fun j _ ↦ NumberTheory.Discrepancy.haltonSeq_mem_unitCube d j) hΦ_cont hΦ
  simp_rw [optimalMZLower_def, optimalMZUpper_def, optimalMZRelConst_def,
    cubatureGram_eq_massMatrix]
  refine ⟨Quadrature.tendsto_mzLowerConst_one_of_tendsto_quadInner _ _ Φ htend,
    Quadrature.tendsto_mzUpperConst_one_of_tendsto_quadInner _ _ Φ htend,
    NumberTheory.Discrepancy.tendsto_mzRelConst_haltonSeq_zero hΦ_cont hΦ,
    NumberTheory.Discrepancy.tendsto_l2CondNumber_massMatrix_haltonSeq_one hΦ_cont hΦ,
    fun η hη0 hη1 ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (Quadrature.eventually_posDef_massMatrix_of_tendsto_quadInner _ _ Φ htend hη0)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hrel_lt, hpd⟩ := hM₀ M hM
  have hrel_err : Quadrature.HasWeakMZRelError (fun _ : Fin M ↦ (M : ℝ)⁻¹)
      (fun l : Fin M ↦ NumberTheory.Discrepancy.haltonSeq d (l.val + 1))
      (volume.restrict (PaperLib.MeasureTheory.unitCube d)) (Submodule.span ℝ (Set.range Φ)) η :=
    (Quadrature.hasWeakMZRelError_span_iff hΦ).mpr hrel_lt.le
  exact ⟨hrel_lt, hpd,
    (hasAccessoryMZBound_of_hasWeakMZRelError hrel_err).hasWeakMZProperty hη0.le hη1⟩

private lemma volume_restrict_euclUnitCube_eq_map (d : ℕ) :
    volume.restrict (euclUnitCube d) =
      Measure.map (MeasurableEquiv.toLp 2 (Fin d → ℝ))
        (volume.restrict (PaperLib.MeasureTheory.unitCube d)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' euclUnitCube d =
      PaperLib.MeasureTheory.unitCube d := by
    ext u; simp
  rw [← hpre, ← (MeasurableEquiv.toLp 2 (Fin d → ℝ)).restrict_map volume (euclUnitCube d),
    hmp.map_eq]

private lemma volume_restrict_image_euclUnitCube_eq_symmetricUnitCube (d : ℕ) :
    volume.restrict ((unitToSymmetricCubeEquiv d) '' euclUnitCube d) =
      volume.restrict (symmetricUnitCube d) := by
  have hsub_unit : PaperLib.MeasureTheory.unitCube d ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun u hu ↦
    ⟨fun i ↦ ((PaperLib.MeasureTheory.mem_unitCube.mp hu) i).1,
     fun i ↦ ((PaperLib.MeasureTheory.mem_unitCube.mp hu) i).2.le⟩
  have hpi_eq : Set.Icc (0 : Fin d → ℝ) 1 = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext u; simp [Pi.le_def]
  have hvol_Icc : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    rw [hpi_eq]
    change (Measure.pi fun _ : Fin d ↦ volume) (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  have hmeas_unit : MeasurableSet (PaperLib.MeasureTheory.unitCube d) := by
    have hpi_u : PaperLib.MeasureTheory.unitCube d =
        Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1 := by
      ext u; simp [PaperLib.MeasureTheory.mem_unitCube]
    rw [hpi_u]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hdiff_zero :
      volume (Set.Icc (0 : Fin d → ℝ) 1 \ PaperLib.MeasureTheory.unitCube d) = 0 := by
    rw [measure_sdiff hsub_unit hmeas_unit.nullMeasurableSet
      (by rw [PaperLib.MeasureTheory.volume_unitCube]; exact ENNReal.one_ne_top),
      hvol_Icc, PaperLib.MeasureTheory.volume_unitCube, tsub_self]
  have hae_pi : (PaperLib.MeasureTheory.unitCube d : Set (Fin d → ℝ)) =ᵐ[volume]
      Set.Icc (0 : Fin d → ℝ) 1 :=
    ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub_unit], hdiff_zero⟩
  have hrest_pi : volume.restrict (PaperLib.MeasureTheory.unitCube d) =
      volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) :=
    Measure.restrict_congr_set hae_pi
  let E := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans (unitToSymmetricCubeEquiv d)
  have himg_unit : E '' PaperLib.MeasureTheory.unitCube d =
      (unitToSymmetricCubeEquiv d) '' euclUnitCube d := by
    ext z; simp [E, euclUnitCube_def, Set.mem_image]
  have himg_Icc : E '' Set.Icc (0 : Fin d → ℝ) 1 = symmetricUnitCube d := by
    ext z
    simp only [E, MeasurableEquiv.trans_apply, unitToSymmetricCubeEquiv_apply, Set.mem_image,
      mem_symmetricUnitCube_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩ i
      change -1 ≤ 2 * u i + -1 ∧ 2 * u i + -1 ≤ 1
      exact ⟨by linarith [hu0 i], by linarith [hu1 i]⟩
    · intro hz
      refine ⟨fun i ↦ (z i + 1) / 2, ⟨fun i ↦ by linarith [(hz i).1],
        fun i ↦ by linarith [(hz i).2]⟩, ?_⟩
      ext i
      change 2 * ((z i + 1) / 2) + -1 = z i
      ring
  have hmap_eq (S : Set (Fin d → ℝ)) :
      ENNReal.ofReal ((2 : ℝ) ^ d) • Measure.map E (volume.restrict S) =
        volume.restrict (E '' S) := by
    have h1 : Measure.map E (volume.restrict S) =
        Measure.map (unitToSymmetricCubeEquiv d)
          (Measure.map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (volume.restrict S)) :=
      (Measure.map_map (unitToSymmetricCubeEquiv d).measurable
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable).symm
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have h2 : Measure.map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (volume.restrict S) =
        volume.restrict ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' S) := by
      conv_lhs => rw [← (MeasurableEquiv.toLp 2 (Fin d → ℝ)).injective.preimage_image S]
      rw [← (MeasurableEquiv.toLp 2 (Fin d → ℝ)).restrict_map volume
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' S), hmp.map_eq]
    have h3 := Quadrature.smul_map_affineMeasEquiv_restrict_volume
      (unitToSymmetricCubeLinearEquiv d) (WithLp.toLp 2 fun _ ↦ (-1 : ℝ))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' S)
    rw [abs_det_unitToSymmetricCubeLinearEquiv] at h3
    rw [h1, h2, unitToSymmetricCubeEquiv_def d, h3]
    rw [show E '' S =
        (Quadrature.affineMeasEquiv (unitToSymmetricCubeLinearEquiv d)
          (WithLp.toLp 2 fun _ ↦ (-1 : ℝ))) ''
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' S) by
      ext z; simp [E, unitToSymmetricCubeEquiv_def d, Set.mem_image]]
  rw [← himg_unit, ← hmap_eq, hrest_pi, hmap_eq, himg_Icc]

/-- **Halton QMC weak MZ stability on the affine image `T '' euclUnitCube d` (`[-1, 1)^d`)**:
transporting the $M$-point Halton QMC rule via `T = unitToSymmetricCubeEquiv d` with
Jacobian-scaled weights `w'_M l = |det A| * M⁻¹ = 2^d * M⁻¹` yields `optimalMZRelConst → 0`,
`(cubatureGram ...).l2CondNumber → 1`, and eventual `optimalMZRelConst < η` with
`(cubatureGram ...).PosDef` and `HasWeakMZProperty` on `RadialBasis.euclideanPolySubspace d n`
for every $L^2$-orthonormal polynomial basis `Ψ`. -/
theorem halton_qmc_symmetric_cube_stability {d n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Ψ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : Quadrature.IsL2Orthonormal
      (volume.restrict ((unitToSymmetricCubeEquiv d) '' euclUnitCube d)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    let T := unitToSymmetricCubeEquiv d
    let J := |LinearMap.det
      (unitToSymmetricCubeLinearEquiv d :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
    let w'_M := fun (M : ℕ) (_ : Fin M) ↦ J * (M : ℝ)⁻¹
    let x'_M := fun (M : ℕ) (l : Fin M) ↦
      T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))
    Filter.Tendsto (fun M ↦ optimalMZRelConst (w'_M M) (x'_M M) Ψ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun M ↦ (cubatureGram (w'_M M) (x'_M M) Ψ).l2CondNumber) Filter.atTop
        (nhds 1) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ M₀ : ℕ, ∀ M ≥ M₀,
        optimalMZRelConst (w'_M M) (x'_M M) Ψ < η ∧
          (cubatureGram (w'_M M) (x'_M M) Ψ).PosDef ∧
          HasWeakMZProperty (w'_M M) (x'_M M) volume (T '' euclUnitCube d)
            (RadialBasis.euclideanPolySubspace d n) (1 - η) (1 + η) := by
  dsimp only
  set T := unitToSymmetricCubeEquiv d
  set J := |LinearMap.det
    (unitToSymmetricCubeLinearEquiv d :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hJ : 0 < J := Quadrature.abs_det_pos_of_continuousLinearEquiv
    (unitToSymmetricCubeLinearEquiv d)
  let E : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans T
  let Φ_pi : ι → (Fin d → ℝ) → ℝ := fun j u ↦ Real.sqrt J * Ψ j (E u)
  have hΦ_pi_cont (i : ι) : ContinuousOn (Φ_pi i) (Set.Icc (0 : Fin d → ℝ) 1) := by
    have hΨ_cont : Continuous (Ψ i) :=
      RadialBasis.continuous_of_mem_euclideanPolySubspace
        (hΨ_span ▸ Submodule.subset_span (Set.mem_range_self i))
    have hE_cont : Continuous E := by
      change Continuous (fun u : Fin d → ℝ ↦
        (2 : ℝ) • ((EuclideanSpace.equiv (Fin d) ℝ).symm u) + WithLp.toLp 2 fun _ ↦ (-1 : ℝ))
      fun_prop
    exact (continuous_const.mul (hΨ_cont.comp hE_cont)).continuousOn
  have hmap_vol : ENNReal.ofReal J⁻¹ •
      Measure.map E.symm (volume.restrict (T '' euclUnitCube d)) =
        volume.restrict (PaperLib.MeasureTheory.unitCube d) := by
    have hpush : ENNReal.ofReal J •
        Measure.map E (volume.restrict (PaperLib.MeasureTheory.unitCube d)) =
        volume.restrict (T '' euclUnitCube d) := by
      rw [show Measure.map E (volume.restrict (PaperLib.MeasureTheory.unitCube d)) =
          Measure.map T (Measure.map (MeasurableEquiv.toLp 2 (Fin d → ℝ))
            (volume.restrict (PaperLib.MeasureTheory.unitCube d))) from
        (Measure.map_map T.measurable (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable).symm,
        ← volume_restrict_euclUnitCube_eq_map]
      exact Quadrature.smul_map_affineMeasEquiv_restrict_volume
        (unitToSymmetricCubeLinearEquiv d) (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) (euclUnitCube d)
    rw [← hpush, Measure.map_smul _ E.symm.measurable.aemeasurable, Measure.map_map
      E.symm.measurable E.measurable, show E.symm ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le),
      inv_mul_cancel₀ hJ.ne', ENNReal.ofReal_one, one_smul]
  have hΦ_pi_orth :
      Quadrature.IsL2Orthonormal (volume.restrict (PaperLib.MeasureTheory.unitCube d))
        Φ_pi := by
    rw [← hmap_vol]
    simpa [Φ_pi, inv_inv] using Quadrature.isL2Orthonormal_comp_measEquiv E.symm
      (inv_pos.mpr hJ) hΨ
  have hw_eq (M : ℕ) : (fun _ : Fin M ↦ J⁻¹ * (J * (M : ℝ)⁻¹)) = fun _ : Fin M ↦ (M : ℝ)⁻¹ := by
    ext _; rw [← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]
  have hx_eq (M : ℕ) : E.symm ∘
      (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))) =
      fun l : Fin M ↦ NumberTheory.Discrepancy.haltonSeq d (l.val + 1) := by
    ext l i
    change (E.symm (E (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))) i = _
    rw [E.symm_apply_apply]
  have hgram_eq (M : ℕ) :
      cubatureGram (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
        (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))) Ψ =
      cubatureGram (fun _ : Fin M ↦ (M : ℝ)⁻¹)
        (fun l : Fin M ↦ NumberTheory.Discrepancy.haltonSeq d (l.val + 1)) Φ_pi := by
    rw [cubatureGram_eq_massMatrix, cubatureGram_eq_massMatrix]
    simpa [Φ_pi, inv_inv, hw_eq M, hx_eq M] using
      (Quadrature.massMatrix_comp_measEquiv E.symm (inv_pos.mpr hJ)
        (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
        (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1))))
        Ψ).symm
  have hrel_eq (M : ℕ) :
      optimalMZRelConst (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
        (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))) Ψ =
      optimalMZRelConst (fun _ : Fin M ↦ (M : ℝ)⁻¹)
        (fun l : Fin M ↦ NumberTheory.Discrepancy.haltonSeq d (l.val + 1)) Φ_pi := by
    rw [optimalMZRelConst_def, optimalMZRelConst_def]
    simpa [Φ_pi, inv_inv, hw_eq M, hx_eq M] using
      (Quadrature.mzRelConst_comp_measEquiv E.symm (inv_pos.mpr hJ)
        (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
        (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1))))
        Ψ).symm
  obtain ⟨_, _, htend_rel, htend_cond, hev⟩ := halton_qmc_unit_cube_stability hΦ_pi_cont hΦ_pi_orth
  simp_rw [hrel_eq, hgram_eq]
  refine ⟨htend_rel, htend_cond, fun η hη0 hη1 ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hev η hη0 hη1
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hrel_lt, hpd, _⟩ := hM₀ M hM
  have hrel_lt' : optimalMZRelConst (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
      (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))) Ψ <
      η := by rwa [hrel_eq M]
  have hrel_err : Quadrature.HasWeakMZRelError (fun _ : Fin M ↦ J * (M : ℝ)⁻¹)
      (fun l : Fin M ↦ T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1))))
      (volume.restrict (T '' euclUnitCube d)) (RadialBasis.euclideanPolySubspace d n) η := by
    rw [← hΨ_span]
    exact (Quadrature.hasWeakMZRelError_span_iff hΨ).mpr
      (by rw [← optimalMZRelConst_def]; exact hrel_lt'.le)
  exact ⟨hrel_lt, hpd,
    (hasAccessoryMZBound_of_hasWeakMZRelError hrel_err).hasWeakMZProperty hη0.le hη1⟩

/-- **Halton QMC weak MZ stability on the closed cube `[-1, 1]^d`** (covering the unit square
`[-1, 1]^2` for `d = 2` and the unit cube `[-1, 1]^3` for `d = 3`). -/
theorem halton_qmc_closed_symmetric_cube_stability {d n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {Ψ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : Quadrature.IsL2Orthonormal (volume.restrict (symmetricUnitCube d)) Ψ)
    (hΨ_span : Submodule.span ℝ (Set.range Ψ) = RadialBasis.euclideanPolySubspace d n) :
    let T := unitToSymmetricCubeEquiv d
    let w'_M := fun (M : ℕ) (_ : Fin M) ↦ (2 : ℝ) ^ d * (M : ℝ)⁻¹
    let x'_M := fun (M : ℕ) (l : Fin M) ↦
      T (WithLp.toLp 2 (NumberTheory.Discrepancy.haltonSeq d (l.val + 1)))
    Filter.Tendsto (fun M ↦ optimalMZRelConst (w'_M M) (x'_M M) Ψ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun M ↦ (cubatureGram (w'_M M) (x'_M M) Ψ).l2CondNumber) Filter.atTop
        (nhds 1) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ M₀ : ℕ, ∀ M ≥ M₀,
        optimalMZRelConst (w'_M M) (x'_M M) Ψ < η ∧
          (cubatureGram (w'_M M) (x'_M M) Ψ).PosDef ∧
          HasWeakMZProperty (w'_M M) (x'_M M) volume (symmetricUnitCube d)
            (RadialBasis.euclideanPolySubspace d n) (1 - η) (1 + η) := by
  dsimp only
  have hΨ' : Quadrature.IsL2Orthonormal
      (volume.restrict ((unitToSymmetricCubeEquiv d) '' euclUnitCube d)) Ψ := by
    rwa [volume_restrict_image_euclUnitCube_eq_symmetricUnitCube]
  have hmain := halton_qmc_symmetric_cube_stability hΨ' hΨ_span
  dsimp only at hmain
  rw [abs_det_unitToSymmetricCubeLinearEquiv] at hmain
  obtain ⟨h1, h2, h3⟩ := hmain
  refine ⟨h1, h2, fun η hη0 hη1 ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := h3 η hη0 hη1
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨hr, hp, hMZ⟩ := hM₀ M hM
  refine ⟨hr, hp, ?_⟩
  rw [hasWeakMZProperty_iff] at hMZ ⊢
  obtain ⟨hA, hB, hall⟩ := hMZ
  refine ⟨hA, hB, fun p hp_mem ↦ ?_⟩
  obtain ⟨hint, hlo, hhi⟩ := hall p hp_mem
  rw [IntegrableOn, volume_restrict_image_euclUnitCube_eq_symmetricUnitCube] at hint
  rw [domainL2NormSq_def, volume_restrict_image_euclUnitCube_eq_symmetricUnitCube,
    ← domainL2NormSq_def] at hlo hhi
  exact ⟨hint, hlo, hhi⟩

/-- **Well-conditioned least-squares stability in the `η > 1`, `A > 0` regime**: on any compact
domain `Ω ⊆ α` (`[CompactSpace Ω]`, without requiring ambient `α` to be compact), when
`1 < optimalMZRelConst w x Φ` yet `0 < optimalMZLower w x Φ`, no relative MZ constant `η < 1`
exists, yet `(cubatureGram w x Φ).PosDef` still holds and `weightedLeastSquaresPoly w x Φ` still
satisfies the condition-number $L^2(\Omega, \mu)$ error bound
`(1 + √(cond_2(G))) * √(μ(Ω)) * E_n(f)`. -/
theorem least_squares_stability_of_mzRelConst_gt_one {α κ ι : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] [Fintype κ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) {x : κ → α} {Ω : Set α}
    [CompactSpace Ω] (hx : ∀ l, x l ∈ Ω) {μ : Measure α} [IsFiniteMeasure (μ.restrict Ω)]
    {Φ : ι → α → ℝ} (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) Ω)
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ))
    (hη_gt : 1 < optimalMZRelConst w x Φ) (hA_pos : 0 < optimalMZLower w x Φ) :
    let V_Ω : Submodule ℝ C(Ω, ℝ) :=
      Quadrature.spanContinuous (fun i (z : Ω) ↦ Φ i z.1)
        (fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hΦ_cont i))
    (¬ ∃ η < 1, HasAccessoryMZBound w x μ Ω (Submodule.span ℝ (Set.range Φ)) η) ∧
      (cubatureGram w x Φ).PosDef ∧
      ∀ (f : α → ℝ) (hf : ContinuousOn f Ω),
        Real.sqrt (∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ) ≤
          (1 + Real.sqrt (cubatureGram w x Φ).l2CondNumber) *
            Real.sqrt ((μ.restrict Ω).real Set.univ) *
            Quadrature.bestSubspaceError V_Ω
              ⟨Ω.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ := by
  dsimp only
  set V_Ω : Submodule ℝ C(Ω, ℝ) :=
    Quadrature.spanContinuous (fun i (z : Ω) ↦ Φ i z.1)
      (fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hΦ_cont i))
  refine ⟨?_, ?_, fun f hf ↦ ?_⟩
  · rintro ⟨η, hη_lt, hacc⟩
    have hle : optimalMZRelConst w x Φ ≤ η := by
      rw [optimalMZRelConst_def]
      exact (Quadrature.hasWeakMZRelError_span_iff hΦ).mp hacc.toHasWeakMZRelError
    linarith
  · rw [cubatureGram_eq_massMatrix, Quadrature.posDef_massMatrix_iff_mzLowerConst_pos,
      ← optimalMZLower_def]
    exact hA_pos
  · classical
    have hΩ_meas : MeasurableSet Ω := (isCompact_iff_compactSpace.mpr inferInstance).measurableSet
    have : FiniteDimensional ℝ V_Ω := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    let f_Ω : C(Ω, ℝ) := ⟨Ω.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨p_Ω, hp_Ω, hp_err⟩ := Quadrature.exists_bestSubspaceApproximant V_Ω f_Ω
    have hp_span : (p_Ω : Ω → ℝ) ∈
        Submodule.span ℝ (Set.range fun i (z : Ω) ↦ Φ i z.1) :=
      (Quadrature.mem_spanContinuous_iff _ _ p_Ω).mp hp_Ω
    rw [Submodule.mem_span_range_iff_exists_fun] at hp_span
    obtain ⟨c, hc⟩ := hp_span
    let P : α → ℝ := ∑ i : ι, c i • Φ i
    have hP_mem : P ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hP_on (a : α) (ha : a ∈ Ω) : P a = p_Ω ⟨a, ha⟩ := by
      simpa [P, Finset.sum_apply, smul_eq_mul] using congrFun hc ⟨a, ha⟩
    let f_ext : α → ℝ := fun a ↦ if a ∈ Ω then f a else P a
    have hbound (a : α) : |f_ext a - P a| ≤ Quadrature.bestSubspaceError V_Ω f_Ω := by
      dsimp only [f_ext]; split_ifs with ha
      · rw [hP_on a ha, ← hp_err]
        simpa [f_Ω, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f_Ω - p_Ω) ⟨a, ha⟩
      · rw [sub_self, abs_zero]; exact Quadrature.bestSubspaceError_nonneg V_Ω f_Ω
    have hf_ext_ls : weightedLeastSquaresPoly w x Φ f_ext = weightedLeastSquaresPoly w x Φ f := by
      ext a; rw [weightedLeastSquaresPoly_apply, weightedLeastSquaresPoly_apply]
      have hvec : (fun k ↦ cubatureEval w x (fun z ↦ f_ext z * Φ k z)) =
          fun k ↦ cubatureEval w x (fun z ↦ f z * Φ k z) := by
        ext k; rw [cubatureEval_apply, cubatureEval_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [f_ext, hx l]
      rw [hvec]
    have hf_ext_meas : AEStronglyMeasurable f_ext (μ.restrict Ω) := by
      refine (hf.aestronglyMeasurable hΩ_meas).congr ?_
      filter_upwards [ae_restrict_mem hΩ_meas] with a ha; simp [f_ext, ha]
    have hint_eq : ∫ a in Ω, (f a - weightedLeastSquaresPoly w x Φ f a) ^ 2 ∂μ =
        ∫ a in Ω, (f_ext a - weightedLeastSquaresPoly w x Φ f_ext a) ^ 2 ∂μ := by
      refine setIntegral_congr_fun hΩ_meas fun a ha ↦ ?_
      rw [hf_ext_ls]; simp [f_ext, ha]
    rw [hint_eq, weightedLeastSquaresPoly_eq_lsApprox, cubatureGram_eq_massMatrix]
    exact Quadrature.l2_error_sub_lsApprox_le_l2CondNumber hw hΦ
      (by rwa [← optimalMZLower_def]) hone hf_ext_meas hP_mem
      (Quadrature.bestSubspaceError_nonneg V_Ω f_Ω) hbound

/-- Concrete non-vacuity witness for the `η > 1`, `A > 0` regime of
`least_squares_stability_of_mzRelConst_gt_one` on `[-1, 1]`: the 2-point trapezoidal rule on the
degree-1 orthonormal Legendre basis attains `optimalMZLower = 1 > 0`, `optimalMZRelConst = 2 > 1`,
`(cubatureGram w x Φ).PosDef`, and `(cubatureGram w x Φ).l2CondNumber = 3`. -/
theorem mzRelConst_gt_one_posDef_witness :
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let x : Fin 2 → ℝ := fun l ↦ if l = 0 then -1 else 1
    let Φ : Fin 2 → ℝ → ℝ :=
      fun k y ↦ if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y
    (∀ l, x l ∈ Set.Icc (-1 : ℝ) 1) ∧
      Quadrature.IsL2Orthonormal (volume.restrict (Set.Icc (-1 : ℝ) 1)) Φ ∧
      (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range Φ) ∧
      1 < optimalMZRelConst w x Φ ∧
      0 < optimalMZLower w x Φ ∧
      (cubatureGram w x Φ).PosDef ∧
      (cubatureGram w x Φ).l2CondNumber = 3 := by
  dsimp only
  obtain ⟨_, _, hΦ_orth, _, _, _, hlow1, _, _, _, hrel2, _, hpd, _, hcond3⟩ :=
    Quadrature.weakMZ_intervalAffine_negOne_one_to_zero_one_witness
  have hx_mem : ∀ l : Fin 2, (if l = 0 then (-1 : ℝ) else 1) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro l; fin_cases l <;> norm_num
  have hone_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range fun (k : Fin 2) (y : ℝ) ↦
      if k = 0 then 1 / Real.sqrt 2 else Real.sqrt (3 / 2) * y) := by
    have hsm : (Real.sqrt 2) • (fun y : ℝ ↦ (1 / Real.sqrt 2 : ℝ)) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext y; simp
    exact hsm ▸ Submodule.smul_mem _ (Real.sqrt 2) (Submodule.subset_span ⟨0, by ext y; simp⟩)
  rw [optimalMZRelConst_def, optimalMZLower_def, cubatureGram_eq_massMatrix]
  exact ⟨hx_mem, hΦ_orth, hone_mem, by linarith, by linarith, hpd, hcond3⟩

end HaltonQMCStability

/-! ### 3. Weighted Discrete $\ell^2_u$ Relative Error -/

section DiscreteRelativeError

/-- Weighted discrete $\ell^2_u$ relative error
$\|p - f\|_{\ell^2_u(X)} / \|f\|_{\ell^2_u(X)} =
(\sum_k u_k (p(z_k) - f(z_k))^2)^{1/2} / (\sum_k u_k f(z_k)^2)^{1/2}$. -/
noncomputable def discreteRelL2Error {α ν : Type*} [Fintype ν] (u : ν → ℝ) (z : ν → α)
    (f p : α → ℝ) : ℝ :=
  Quadrature.weightedRelL2Error u z f p

theorem discreteRelL2Error_def {α ν : Type*} [Fintype ν] (u : ν → ℝ) (z : ν → α)
    (f p : α → ℝ) :
    discreteRelL2Error u z f p = Quadrature.weightedRelL2Error u z f p := by rfl

/-- Explicit quadrature-sum ratio formula for `discreteRelL2Error`. -/
theorem discreteRelL2Error_eq_sqrt_sum_div {α ν : Type*} [Fintype ν] (u : ν → ℝ) (z : ν → α)
    (f p : α → ℝ) :
    discreteRelL2Error u z f p =
      Real.sqrt (∑ k : ν, u k * (p (z k) - f (z k)) ^ 2) /
        Real.sqrt (∑ k : ν, u k * f (z k) ^ 2) := by
  rw [discreteRelL2Error_def, Quadrature.weightedRelL2Error_def, Quadrature.weightedL2Norm_def,
    Quadrature.weightedL2Norm_def, ← cubatureEval_sq_eq_quadInner,
    ← cubatureEval_sq_eq_quadInner, cubatureEval_apply, cubatureEval_apply]

/-- Self-error vanishing of `discreteRelL2Error`. -/
@[simp, grind =]
theorem discreteRelL2Error_self {α ν : Type*} [Fintype ν] (u : ν → ℝ) (z : ν → α) (f : α → ℝ) :
    discreteRelL2Error u z f f = 0 := by
  rw [discreteRelL2Error_def, Quadrature.weightedRelL2Error_self]

/-- **Exact evaluation and asymptotic convergence of `discreteRelL2Error`**:
1. When an auxiliary rule `(u, z)` integrates `(p - f)^2` and `f^2` exactly over `(Ω, μ)`,
   `discreteRelL2Error u z f p` equals `‖p - f‖_{L^2(Ω, μ)} / ‖f‖_{L^2(Ω, μ)}` identically.
2. Along any sequence `(u r, z r)` whose quadrature evaluations on `(p - f)^2` and `f^2` converge
   to their `(Ω, μ)` integrals (with `∫ a in Ω, f a ^ 2 ∂μ > 0`), `discreteRelL2Error` converges
   to `Real.sqrt (∫ a in Ω, (p a - f a) ^ 2 ∂μ) / Real.sqrt (∫ a in Ω, f a ^ 2 ∂μ)`. -/
theorem weighted_discrete_l2_relative_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (Ω : Set α) (f p : α → ℝ) :
    (∀ {ν : Type*} [Fintype ν] (u : ν → ℝ) (z : ν → α),
      cubatureEval u z (fun a ↦ (p a - f a) ^ 2) = ∫ a in Ω, (p a - f a) ^ 2 ∂μ →
      cubatureEval u z (fun a ↦ f a ^ 2) = ∫ a in Ω, f a ^ 2 ∂μ →
      discreteRelL2Error u z f p =
        Real.sqrt (∫ a in Ω, (p a - f a) ^ 2 ∂μ) / Real.sqrt (∫ a in Ω, f a ^ 2 ∂μ)) ∧
    (∀ {ν : ℕ → Type*} [∀ r, Fintype (ν r)] (u : (r : ℕ) → ν r → ℝ) (z : (r : ℕ) → ν r → α),
      Filter.Tendsto (fun r ↦ cubatureEval (u r) (z r) (fun a ↦ (p a - f a) ^ 2))
        Filter.atTop (nhds (∫ a in Ω, (p a - f a) ^ 2 ∂μ)) →
      Filter.Tendsto (fun r ↦ cubatureEval (u r) (z r) (fun a ↦ f a ^ 2))
        Filter.atTop (nhds (∫ a in Ω, f a ^ 2 ∂μ)) →
      0 < ∫ a in Ω, f a ^ 2 ∂μ →
      Filter.Tendsto (fun r ↦ discreteRelL2Error (u r) (z r) f p) Filter.atTop
        (nhds (Real.sqrt (∫ a in Ω, (p a - f a) ^ 2 ∂μ) / Real.sqrt (∫ a in Ω, f a ^ 2 ∂μ)))) := by
  refine ⟨fun u z herr href ↦ ?_, fun u z herr href hf_pos ↦ ?_⟩
  · rw [discreteRelL2Error_def]; rw [cubatureEval_sq_eq_quadInner] at herr href
    exact Quadrature.weightedRelL2Error_eq_div u z (μ.restrict Ω) herr href
  · simp_rw [discreteRelL2Error_def]; simp_rw [cubatureEval_sq_eq_quadInner] at herr href
    exact Quadrature.tendsto_weightedRelL2Error_div u z (μ.restrict Ω) f p herr href hf_pos

end DiscreteRelativeError

/-! ### 4. Exact Polynomial Reproduction vs Non-Projection of Unfettered Hyperinterpolation -/

section PolynomialReproduction

/-- Univariate degree-15 test polynomial $f_2(x) = (0.5 + x)^{15}$. -/
noncomputable def f2_1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (0.5 + x 0) ^ 15

theorem f2_1D_def : f2_1D = fun x : EuclideanSpace ℝ (Fin 1) ↦ (0.5 + x 0) ^ 15 := by rfl

@[simp, grind =]
theorem f2_1D_apply (x : EuclideanSpace ℝ (Fin 1)) : f2_1D x = (0.5 + x 0) ^ 15 := by rfl

/-- Bivariate degree-15 test polynomial $f_2(x, y) = (0.5 + x + 0.1 y)^{15}$. -/
noncomputable def f2_2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (0.5 + x 0 + 0.1 * x 1) ^ 15

theorem f2_2D_def :
    f2_2D = fun x : EuclideanSpace ℝ (Fin 2) ↦ (0.5 + x 0 + 0.1 * x 1) ^ 15 := by rfl

@[simp, grind =]
theorem f2_2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    f2_2D x = (0.5 + x 0 + 0.1 * x 1) ^ 15 := by rfl

/-- Trivariate degree-15 test polynomial $f_2(x, y, z) = (0.5 + x + 0.1 y + 0.4 z)^{15}$. -/
noncomputable def f2_3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (0.5 + x 0 + 0.1 * x 1 + 0.4 * x 2) ^ 15

theorem f2_3D_def :
    f2_3D = fun x : EuclideanSpace ℝ (Fin 3) ↦ (0.5 + x 0 + 0.1 * x 1 + 0.4 * x 2) ^ 15 := by rfl

@[simp, grind =]
theorem f2_3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    f2_3D x = (0.5 + x 0 + 0.1 * x 1 + 0.4 * x 2) ^ 15 := by rfl

private lemma coord_mem_euclideanPolySubspace (d : ℕ) (j : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ∈ RadialBasis.euclideanPolySubspace d 1 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) =
      RadialBasis.euclideanMonomial d (Pi.single j 1) := by
    ext x; simp [RadialBasis.euclideanMonomial_single_one]
  rw [heq]; exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)

private lemma pow_mem_euclideanPolySubspace_of_deg_one {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ RadialBasis.euclideanPolySubspace d 1) (k : ℕ) :
    (fun x ↦ g x ^ k) ∈ RadialBasis.euclideanPolySubspace d k := by
  induction k with
  | zero => simpa using RadialBasis.const_mem_euclideanPolySubspace d 0 1
  | succ k ih =>
    simpa [pow_succ, Pi.mul_def] using RadialBasis.mul_mem_euclideanPolySubspace ih hg

/-- `f2_1D` belongs to `RadialBasis.euclideanPolySubspace 1 15`. -/
theorem f2_1D_mem_euclideanPolySubspace : f2_1D ∈ RadialBasis.euclideanPolySubspace 1 15 := by
  rw [f2_1D_def]
  exact pow_mem_euclideanPolySubspace_of_deg_one
    ((RadialBasis.euclideanPolySubspace 1 1).add_mem
      (RadialBasis.const_mem_euclideanPolySubspace 1 1 0.5)
      (coord_mem_euclideanPolySubspace 1 0)) 15

/-- `f2_2D` belongs to `RadialBasis.euclideanPolySubspace 2 15`. -/
theorem f2_2D_mem_euclideanPolySubspace : f2_2D ∈ RadialBasis.euclideanPolySubspace 2 15 := by
  rw [f2_2D_def]
  refine pow_mem_euclideanPolySubspace_of_deg_one ?_ 15
  refine (RadialBasis.euclideanPolySubspace 2 1).add_mem
    ((RadialBasis.euclideanPolySubspace 2 1).add_mem
      (RadialBasis.const_mem_euclideanPolySubspace 2 1 0.5)
      (coord_mem_euclideanPolySubspace 2 0)) ?_
  simpa [Pi.smul_def, smul_eq_mul] using
    (RadialBasis.euclideanPolySubspace 2 1).smul_mem 0.1 (coord_mem_euclideanPolySubspace 2 1)

/-- `f2_3D` belongs to `RadialBasis.euclideanPolySubspace 3 15`. -/
theorem f2_3D_mem_euclideanPolySubspace : f2_3D ∈ RadialBasis.euclideanPolySubspace 3 15 := by
  rw [f2_3D_def]
  refine pow_mem_euclideanPolySubspace_of_deg_one ?_ 15
  refine (RadialBasis.euclideanPolySubspace 3 1).add_mem ?_ ?_
  · refine (RadialBasis.euclideanPolySubspace 3 1).add_mem
      ((RadialBasis.euclideanPolySubspace 3 1).add_mem
        (RadialBasis.const_mem_euclideanPolySubspace 3 1 0.5)
        (coord_mem_euclideanPolySubspace 3 0)) ?_
    simpa [Pi.smul_def, smul_eq_mul] using
      (RadialBasis.euclideanPolySubspace 3 1).smul_mem 0.1 (coord_mem_euclideanPolySubspace 3 1)
  · simpa [Pi.smul_def, smul_eq_mul] using
      (RadialBasis.euclideanPolySubspace 3 1).smul_mem 0.4 (coord_mem_euclideanPolySubspace 3 2)

/-- **Exact degree-15 polynomial reproduction by discrete least squares vs non-reproduction by
unfettered hyperinterpolation**:
1. `f2_1D`, `f2_2D`, and `f2_3D` belong to `RadialBasis.euclideanPolySubspace d 15` for
   `d = 1, 2, 3`.
2. Whenever `Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d 15` and
   `(cubatureGram w x Φ).PosDef`, `weightedLeastSquaresPoly w x Φ` reproduces every `f2` in
   `RadialBasis.euclideanPolySubspace d 15` identically with zero `discreteRelL2Error`, whereas
   whenever `0 < optimalMZRelConst w x Φ`, `unfetteredHyperinterp w x Φ` fails to reproduce all
   of `RadialBasis.euclideanPolySubspace d 15` (so `weightedLeastSquaresPoly ≠
   unfetteredHyperinterp`). -/
theorem exact_poly_reproduction_vs_hyperinterp :
    (f2_1D ∈ RadialBasis.euclideanPolySubspace 1 15 ∧
      f2_2D ∈ RadialBasis.euclideanPolySubspace 2 15 ∧
      f2_3D ∈ RadialBasis.euclideanPolySubspace 3 15) ∧
    ∀ {d : ℕ} {κ ι ν : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ν]
      (w : κ → ℝ) (x : κ → EuclideanSpace ℝ (Fin d)) (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
      (u : ν → ℝ) (z : ν → EuclideanSpace ℝ (Fin d)),
      Submodule.span ℝ (Set.range Φ) = RadialBasis.euclideanPolySubspace d 15 →
      (cubatureGram w x Φ).PosDef →
      (∀ f2 ∈ RadialBasis.euclideanPolySubspace d 15,
        weightedLeastSquaresPoly w x Φ f2 = f2 ∧
          discreteRelL2Error u z f2 (weightedLeastSquaresPoly w x Φ f2) = 0) ∧
      (0 < optimalMZRelConst w x Φ →
        (∃ p ∈ RadialBasis.euclideanPolySubspace d 15, unfetteredHyperinterp w x Φ p ≠ p) ∧
          weightedLeastSquaresPoly w x Φ ≠ unfetteredHyperinterp w x Φ) := by
  refine ⟨⟨f2_1D_mem_euclideanPolySubspace, f2_2D_mem_euclideanPolySubspace,
    f2_3D_mem_euclideanPolySubspace⟩,
    fun w x Φ u z hspan hG ↦ ⟨fun f2 hf2 ↦ ?_, fun hpos ↦ ?_⟩⟩
  · have hls : weightedLeastSquaresPoly w x Φ f2 = f2 := by
      rw [weightedLeastSquaresPoly_eq_lsApprox]; rw [cubatureGram_eq_massMatrix] at hG
      exact Quadrature.lsApprox_eq_self_of_mem_span hG (hspan.symm ▸ hf2)
    exact ⟨hls, by rw [hls, discreteRelL2Error_self]⟩
  · have hlin : LinearIndependent ℝ Φ := linearIndependent_of_posDef_cubatureGram hG
    rw [optimalMZRelConst_def] at hpos
    obtain ⟨p, hp, hne⟩ :=
      Quadrature.exists_hyperinterp_ne_of_linearIndependent_of_mzRelConst_pos hlin hpos
    rw [← unfetteredHyperinterp_eq_hyperinterp] at hne; rw [hspan] at hp
    refine ⟨⟨p, hp, hne⟩, ?_⟩
    rw [weightedLeastSquaresPoly_eq_lsApprox, unfetteredHyperinterp_eq_hyperinterp]
    rw [cubatureGram_eq_massMatrix] at hG
    exact Quadrature.lsApprox_ne_hyperinterp_of_posDef_of_linearIndependent_of_mzRelConst_pos
      hG hlin hpos

/-- Direct specialization of `exact_poly_reproduction_vs_hyperinterp` to `f2_1D`, `f2_2D`, and
`f2_3D`. -/
theorem exact_reproduction_f2_test_polynomials
    {κ₁ ι₁ ν₁ κ₂ ι₂ ν₂ κ₃ ι₃ ν₃ : Type*}
    [Fintype κ₁] [Fintype ι₁] [DecidableEq ι₁] [Fintype ν₁]
    [Fintype κ₂] [Fintype ι₂] [DecidableEq ι₂] [Fintype ν₂]
    [Fintype κ₃] [Fintype ι₃] [DecidableEq ι₃] [Fintype ν₃]
    (w₁ : κ₁ → ℝ) (x₁ : κ₁ → EuclideanSpace ℝ (Fin 1)) (Φ₁ : ι₁ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (u₁ : ν₁ → ℝ) (z₁ : ν₁ → EuclideanSpace ℝ (Fin 1))
    (hspan₁ : Submodule.span ℝ (Set.range Φ₁) = RadialBasis.euclideanPolySubspace 1 15)
    (hG₁ : (cubatureGram w₁ x₁ Φ₁).PosDef)
    (w₂ : κ₂ → ℝ) (x₂ : κ₂ → EuclideanSpace ℝ (Fin 2)) (Φ₂ : ι₂ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₂ : ν₂ → ℝ) (z₂ : ν₂ → EuclideanSpace ℝ (Fin 2))
    (hspan₂ : Submodule.span ℝ (Set.range Φ₂) = RadialBasis.euclideanPolySubspace 2 15)
    (hG₂ : (cubatureGram w₂ x₂ Φ₂).PosDef)
    (w₃ : κ₃ → ℝ) (x₃ : κ₃ → EuclideanSpace ℝ (Fin 3)) (Φ₃ : ι₃ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₃ : ν₃ → ℝ) (z₃ : ν₃ → EuclideanSpace ℝ (Fin 3))
    (hspan₃ : Submodule.span ℝ (Set.range Φ₃) = RadialBasis.euclideanPolySubspace 3 15)
    (hG₃ : (cubatureGram w₃ x₃ Φ₃).PosDef) :
    weightedLeastSquaresPoly w₁ x₁ Φ₁ f2_1D = f2_1D ∧
      discreteRelL2Error u₁ z₁ f2_1D (weightedLeastSquaresPoly w₁ x₁ Φ₁ f2_1D) = 0 ∧
      weightedLeastSquaresPoly w₂ x₂ Φ₂ f2_2D = f2_2D ∧
      discreteRelL2Error u₂ z₂ f2_2D (weightedLeastSquaresPoly w₂ x₂ Φ₂ f2_2D) = 0 ∧
      weightedLeastSquaresPoly w₃ x₃ Φ₃ f2_3D = f2_3D ∧
      discreteRelL2Error u₃ z₃ f2_3D (weightedLeastSquaresPoly w₃ x₃ Φ₃ f2_3D) = 0 := by
  have h1 : weightedLeastSquaresPoly w₁ x₁ Φ₁ f2_1D = f2_1D := by
    rw [weightedLeastSquaresPoly_eq_lsApprox]; rw [cubatureGram_eq_massMatrix] at hG₁
    exact Quadrature.lsApprox_eq_self_of_mem_span hG₁
      (hspan₁.symm ▸ f2_1D_mem_euclideanPolySubspace)
  have h2 : weightedLeastSquaresPoly w₂ x₂ Φ₂ f2_2D = f2_2D := by
    rw [weightedLeastSquaresPoly_eq_lsApprox]; rw [cubatureGram_eq_massMatrix] at hG₂
    exact Quadrature.lsApprox_eq_self_of_mem_span hG₂
      (hspan₂.symm ▸ f2_2D_mem_euclideanPolySubspace)
  have h3 : weightedLeastSquaresPoly w₃ x₃ Φ₃ f2_3D = f2_3D := by
    rw [weightedLeastSquaresPoly_eq_lsApprox]; rw [cubatureGram_eq_massMatrix] at hG₃
    exact Quadrature.lsApprox_eq_self_of_mem_span hG₃
      (hspan₃.symm ▸ f2_3D_mem_euclideanPolySubspace)
  exact ⟨h1, by rw [h1, discreteRelL2Error_self], h2, by rw [h2, discreteRelL2Error_self],
    h3, by rw [h3, discreteRelL2Error_self]⟩

end PolynomialReproduction

end Papers.arxiv_2601_04708

end
