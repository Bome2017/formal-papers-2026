module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_11273.MetricsAndWitnesses
public import Papers.arxiv_2606_11273.ResistancePeanut

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Two-Disk MFS Discretization, Invertibility, and Force/Torque Bounds

This module builds the non-degenerate two-disk MFS geometry extending `twoDiskMfsCenters`,
`twoDiskMfsSources`, and `twoDiskMfsNodes` (`MetricsAndWitnesses`) with a 4-point fine grid
(`twoDiskFineNodes`, `twoDiskFineSources` at radius $r_f = 1 - e^{-500}$) and peanut separation
nodes (`twoDiskPeanutNodes`), and proves all matrix invertibility and sign bounds needed by the
concrete witnesses and source-errata counterexamples in `ResistanceWitnesses`:

1. Coarse self-block injectivity `mfsBlockMatrix_coarse_mulVec_injective` and exact TSVD inversion
   `truncSvdPinv_coarse_mulVec_cancel` for $N_c = 2, M_c = 3$.
2. Scaled strict diagonal dominance `resFMatrix_scaled_diag_and_off` and
   `strictDiagDom_mulVec_bound`, proving invertibility `isUnit_resFMatrix_witness` of the
   $16 \times 16$ fine resistance matrix `resFMatrix` and `isUnit_mobFMatrix_witness` of the
   $16 \times 16$ fine mobility matrix `mobFMatrix`.
3. Cross-body evaluation bounds `cross_rhs_bounds` and `resEftMatrix_testCoarse_pos_one` for the
   unit $y$-force test vector `testCoarseForceStrengths`.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `twoDiskFineRadius`, `twoDiskFineNodes`, `twoDiskFineSources`, `twoDiskPeanutNodes`,
  `testCoarseForceStrengths`.
* `twoDiskMfsSources_geom`, `twoDiskMfsNodes_geom`, `twoDiskMfsNodes_disjoint`,
  `twoDiskFineNodes_castSucc`, `twoDiskFineNodes_geom`, `twoDiskFineNodes_notMem_coarse`,
  `twoDiskFineSources_geom`.
* `mfsBlockMatrix_coarse_mulVec_injective`, `truncSvdPinv_coarse_mulVec_cancel`,
  `isUnit_resFMatrix_witness`, `isUnit_mobFMatrix_witness`, `resEftMatrix_testCoarse_pos_one`.

## Source correspondence

* Section 3.2--3.4 and Section 4.3--4.4:
  discretization geometry and invertibility / force-sign bounds for `ResistanceWitnesses`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE

/-! ### Fine two-disk geometry, coordinate APIs, and peanut nodes -/

section WitnessGeometry

/-- Interior fine source radius $r_f = 1 - e^{-500} \in (0, 1)$. -/
def twoDiskFineRadius : ℝ :=
  1 - Real.exp (-500)

/-- Definitional unfolding of `twoDiskFineRadius`. -/
theorem twoDiskFineRadius_def : twoDiskFineRadius = 1 - Real.exp (-500) := rfl

/-- Four fine boundary collocation nodes per unit disk:
$c_i + (1, 0)$, $c_i + (0, 1)$, $c_i + (-1, 0)$, and $c_i + (0, -1)$, extending
`twoDiskMfsNodes` via `Fin.castSucc`. -/
def twoDiskFineNodes (i : Fin 2) (m : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  twoDiskMfsCenters i +
    WithLp.toLp 2 fun a ↦
      match m.1, a.1 with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 0 => -1
      | 3, 1 => -1
      | _, _ => 0

/-- Four strictly interior fine Stokeslet sources on each unit disk at radius
`twoDiskFineRadius = 1 - e^{-500}`. -/
def twoDiskFineSources (i : Fin 2) (m : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  twoDiskMfsCenters i +
    twoDiskFineRadius • (twoDiskFineNodes i m - twoDiskMfsCenters i)

/-- Four representative collocation points on the peanut separation boundary enclosing the pair
centered at `(0, 0)` and `(3, 0)`. -/
def twoDiskPeanutNodes (p : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  let h := peanutNeckHeight 1 (twoDiskMfsCenters 0) (twoDiskMfsCenters 1) - 1
  WithLp.toLp 2 fun a ↦
    match p.1, a.1 with
    | 0, 0 => -1
    | 1, 0 => 4
    | 2, 0 => 3 / 2
    | 2, 1 => h
    | 3, 0 => 3 / 2
    | 3, 1 => -h
    | _, _ => 0

/-- Coordinate evaluation of `twoDiskMfsCenters`. -/
theorem twoDiskMfsCenters_apply (i a : Fin 2) :
    twoDiskMfsCenters i a = if i = 1 ∧ a = 0 then 3 else 0 := by
  fin_cases i <;> fin_cases a <;> rfl

/-- Coordinate evaluation of `twoDiskMfsNodes`. -/
theorem twoDiskMfsNodes_apply (i : Fin 2) (m : Fin 3) (a : Fin 2) :
    twoDiskMfsNodes i m a =
      twoDiskMfsCenters i a +
        match m.1, a.1 with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 0 => -1
        | _, _ => 0 := rfl

/-- Coordinate evaluation of `twoDiskMfsSources`. -/
theorem twoDiskMfsSources_apply (i j a : Fin 2) :
    twoDiskMfsSources i j a =
      twoDiskMfsCenters i a +
        match j.1, a.1 with
        | 0, 0 => 1 / 2
        | 1, 0 => -(1 / 2)
        | _, _ => 0 := by
  have hrad : twoDiskMfsSources i j a =
      twoDiskMfsCenters i a +
        match j.1, a.1 with
        | 0, 0 => twoDiskMfsSourceRadius
        | 1, 0 => -twoDiskMfsSourceRadius
        | _, _ => 0 := rfl
  rw [hrad, twoDiskMfsSourceRadius_eq_and_mem_Ioo.1]

/-- Coordinate evaluation of `twoDiskFineNodes`. -/
theorem twoDiskFineNodes_apply (i : Fin 2) (m : Fin 4) (a : Fin 2) :
    twoDiskFineNodes i m a =
      twoDiskMfsCenters i a +
        match m.1, a.1 with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 0 => -1
        | 3, 1 => -1
        | _, _ => 0 := rfl

/-- Definitional unfolding of `twoDiskFineSources`. -/
theorem twoDiskFineSources_def (i : Fin 2) (m : Fin 4) :
    twoDiskFineSources i m =
      twoDiskMfsCenters i + twoDiskFineRadius • (twoDiskFineNodes i m - twoDiskMfsCenters i) := rfl

/-- Coordinate evaluation of `twoDiskFineSources`. -/
theorem twoDiskFineSources_apply (i : Fin 2) (m : Fin 4) (a : Fin 2) :
    twoDiskFineSources i m a =
      twoDiskMfsCenters i a +
        twoDiskFineRadius * (twoDiskFineNodes i m a - twoDiskMfsCenters i a) := rfl

/-- Elementary bounds on `e^{-500}` and `twoDiskFineRadius = 1 - e^{-500}`. -/
theorem exp_neg_500_bounds :
    0 < Real.exp (-500) ∧ Real.exp (-500) ≤ (501 : ℝ)⁻¹ ∧
      (500 / 501 : ℝ) ≤ twoDiskFineRadius ∧ twoDiskFineRadius < 1 := by
  have hpos : 0 < Real.exp (-500) := Real.exp_pos _
  have hle : (501 : ℝ) ≤ Real.exp 500 := by linarith [Real.add_one_le_exp (500 : ℝ)]
  have hinv : Real.exp (-500) ≤ (501 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) hle
  have hge : (500 / 501 : ℝ) ≤ twoDiskFineRadius := by
    rw [twoDiskFineRadius_def]; linarith
  have hlt : twoDiskFineRadius < 1 := by
    rw [twoDiskFineRadius_def]; linarith
  exact ⟨hpos, hinv, hge, hlt⟩

/-- Geometric separation properties of the coarse interior sources `twoDiskMfsSources`. -/
theorem twoDiskMfsSources_geom (i : Fin 2) :
    twoDiskMfsSources i 0 ≠ twoDiskMfsSources i 1 ∧
      (∀ j : Fin 2, ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ < 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ j : Fin 2,
        1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖) := by
  have hne : twoDiskMfsSources i 0 ≠ twoDiskMfsSources i 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    fin_cases i <;>
      simp only [twoDiskMfsSources_apply, twoDiskMfsCenters_apply] at h0 <;>
      norm_num at h0
  have hin : ∀ j : Fin 2, ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ < 1 := fun j ↦ by
    have hsq : ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [PiLp.sub_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    have hn : ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ = 1 / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    linarith
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ j : Fin 2,
      1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖ := fun {k} hki j ↦ by
    have hsq : 1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · fin_cases j <;>
          norm_num [PiLp.sub_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
      · fin_cases j <;>
          norm_num [PiLp.sub_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hki
    nlinarith [norm_nonneg (twoDiskMfsSources i j - twoDiskMfsCenters k)]
  exact ⟨hne, hin, hout⟩

/-- Geometric separation properties of the coarse boundary nodes `twoDiskMfsNodes`. -/
theorem twoDiskMfsNodes_geom (i : Fin 2) :
    Function.Injective (twoDiskMfsNodes i) ∧
      (∀ m : Fin 3, ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ = 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 3,
        1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖) := by
  have hinj : Function.Injective (twoDiskMfsNodes i) := by
    intro m₁ m₂ hm
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v - twoDiskMfsCenters i) 0) hm
    fin_cases m₁ <;> fin_cases m₂ <;> first
      | rfl
      | (exfalso; norm_num [PiLp.sub_apply, twoDiskMfsNodes_apply] at h0)
  have hon : ∀ m : Fin 3, ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ = 1 := fun m ↦ by
    have hsq : ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases m <;>
        norm_num [PiLp.sub_apply, twoDiskMfsNodes_apply, twoDiskMfsCenters_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 3,
      1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖ := fun {k} hki m ↦ by
    have hsq : 1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · fin_cases m <;>
          norm_num [PiLp.sub_apply, twoDiskMfsNodes_apply, twoDiskMfsCenters_apply]
      · fin_cases m <;>
          norm_num [PiLp.sub_apply, twoDiskMfsNodes_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hki
    nlinarith [norm_nonneg (twoDiskMfsNodes i m - twoDiskMfsCenters k)]
  exact ⟨hinj, hon, hout⟩

/-- Coarse boundary nodes on disk `k` avoid the coarse nodes on disk `i ≠ k`. -/
theorem twoDiskMfsNodes_disjoint {k i : Fin 2} (hki : k ≠ i) (m : Fin 3) :
    twoDiskMfsNodes k m ∉ Set.range (twoDiskMfsNodes i) := by
  rintro ⟨m', hm'⟩
  have h1 := (twoDiskMfsNodes_geom i).2.1 m'
  have h2 := (twoDiskMfsNodes_geom k).2.2 hki.symm m
  rw [← hm'] at h2
  linarith

/-- Each coarse node `twoDiskMfsNodes i m` embeds into `twoDiskFineNodes i` via `Fin.castSucc`. -/
theorem twoDiskFineNodes_castSucc (i : Fin 2) (m : Fin 3) :
    twoDiskMfsNodes i m = twoDiskFineNodes i (Fin.castSucc m) := by
  ext a
  fin_cases m <;> fin_cases a <;> simp [twoDiskMfsNodes_apply, twoDiskFineNodes_apply]

private lemma twoDiskFineNodes_sub_center_eq (i : Fin 2) (m : Fin 4) :
    twoDiskFineNodes i m - twoDiskMfsCenters i = twoDiskFineNodes 0 m := by
  ext a
  have hc0 : twoDiskMfsCenters 0 a = 0 := by rw [twoDiskMfsCenters_apply]; simp
  rw [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskFineNodes_apply, hc0]
  ring

/-- Unit-circle and exterior separation properties of `twoDiskFineNodes`. -/
theorem twoDiskFineNodes_geom (i : Fin 2) :
    (∀ m : Fin 4, ‖twoDiskFineNodes i m - twoDiskMfsCenters i‖ = 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 4,
        1 < ‖twoDiskFineNodes i m - twoDiskMfsCenters k‖) := by
  have hon : ∀ m : Fin 4, ‖twoDiskFineNodes i m - twoDiskMfsCenters i‖ = 1 := fun m ↦ by
    have hsq : ‖twoDiskFineNodes i m - twoDiskMfsCenters i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases m <;>
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 4,
      1 < ‖twoDiskFineNodes i m - twoDiskMfsCenters k‖ := fun {k} hki m ↦ by
    have hsq : 1 < ‖twoDiskFineNodes i m - twoDiskMfsCenters k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · fin_cases m <;>
          norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · fin_cases m <;>
          norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hki
    nlinarith [norm_nonneg (twoDiskFineNodes i m - twoDiskMfsCenters k)]
  exact ⟨hon, hout⟩

/-- Fine boundary nodes on disk `k` avoid the coarse nodes on disk `i ≠ k`. -/
theorem twoDiskFineNodes_notMem_coarse {k i : Fin 2} (hki : k ≠ i) (m : Fin 4) :
    twoDiskFineNodes k m ∉ Set.range (twoDiskMfsNodes i) := by
  rintro ⟨m', hm'⟩
  have h1 := (twoDiskMfsNodes_geom i).2.1 m'
  have h2 := (twoDiskFineNodes_geom k).2 hki.symm m
  rw [← hm'] at h2
  linarith

private lemma twoDiskMfsCenters_dist01 :
    ‖twoDiskMfsCenters 0 - twoDiskMfsCenters 1‖ = 3 := by
  have hsq : ‖twoDiskMfsCenters 0 - twoDiskMfsCenters 1‖ ^ 2 = (3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [PiLp.sub_apply, twoDiskMfsCenters_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Interior disk containment and exterior separation properties of `twoDiskFineSources`. -/
theorem twoDiskFineSources_geom (i : Fin 2) :
    (∀ m : Fin 4, ‖twoDiskFineSources i m - twoDiskMfsCenters i‖ = twoDiskFineRadius) ∧
      (∀ m : Fin 4, ‖twoDiskFineSources i m - twoDiskMfsCenters i‖ < 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 4,
        1 < ‖twoDiskFineSources i m - twoDiskMfsCenters k‖) := by
  obtain ⟨_, _, hrf0, hrf1⟩ := exp_neg_500_bounds
  have hrf_pos : 0 < twoDiskFineRadius := by linarith
  have hin_eq : ∀ m : Fin 4, ‖twoDiskFineSources i m - twoDiskMfsCenters i‖ = twoDiskFineRadius :=
    fun m ↦ by
      rw [twoDiskFineSources_def, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hrf_pos.le, (twoDiskFineNodes_geom i).1 m, mul_one]
  have hin : ∀ m : Fin 4, ‖twoDiskFineSources i m - twoDiskMfsCenters i‖ < 1 := fun m ↦ by
    rw [hin_eq m]; exact hrf1
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 4,
      1 < ‖twoDiskFineSources i m - twoDiskMfsCenters k‖ := fun {k} hki m ↦ by
    have hdc : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ = 3 := by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · exact twoDiskMfsCenters_dist01
      · rw [norm_sub_rev]; exact twoDiskMfsCenters_dist01
      · exact absurd rfl hki
    have htri := norm_sub_le_norm_sub_add_norm_sub (twoDiskMfsCenters i)
      (twoDiskFineSources i m) (twoDiskMfsCenters k)
    rw [norm_sub_rev (twoDiskMfsCenters i) (twoDiskFineSources i m)] at htri
    linarith [hin m]
  exact ⟨hin_eq, hin, hout⟩

end WitnessGeometry

/-! ### Coarse MFS block injectivity and fine pair strict diagonal dominance -/

section MatrixInvertibility

private lemma stokesletMatrix_one_entry (x y : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    4 * Real.pi * stokesletMatrix 1 x y a b =
      (-Real.log ‖x - y‖) * (if a = b then 1 else 0) +
        ‖x - y‖ ^ (-2 : ℝ) * ((x a - y a) * (x b - y b)) := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [stokesletMatrix_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, PiLp.sub_apply, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

private lemma mfsBlockMatrix_one_translate_eq (i : Fin 2) :
    mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i) =
      mfsBlockMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0) := by
  have hX : twoDiskMfsNodes i = fun m ↦ twoDiskMfsCenters i + twoDiskMfsNodes 0 m := by
    ext m a
    have hc0 : twoDiskMfsCenters 0 a = 0 := by rw [twoDiskMfsCenters_apply]; simp
    change twoDiskMfsNodes i m a = (twoDiskMfsCenters i + twoDiskMfsNodes 0 m) a
    rw [PiLp.add_apply, twoDiskMfsNodes_apply, twoDiskMfsNodes_apply, hc0, zero_add]
  have hY : twoDiskMfsSources i = fun j ↦ twoDiskMfsCenters i + twoDiskMfsSources 0 j := by
    ext j a
    have hc0 : twoDiskMfsCenters 0 a = 0 := by rw [twoDiskMfsCenters_apply]; simp
    change twoDiskMfsSources i j a = (twoDiskMfsCenters i + twoDiskMfsSources 0 j) a
    rw [PiLp.add_apply, twoDiskMfsSources_apply, twoDiskMfsSources_apply, hc0, zero_add]
  rw [hX, hY]
  exact mfsBlockMatrix_translate_self_eq 1 (twoDiskMfsCenters i) (twoDiskMfsNodes 0)
    (twoDiskMfsSources 0)

/-- Each $6 \times 4$ coarse MFS self-block
`mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)` has injective matrix-vector
multiplication. -/
theorem mfsBlockMatrix_coarse_mulVec_injective (i : Fin 2) :
    Function.Injective (mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)).mulVec := by
  rw [mfsBlockMatrix_one_translate_eq i]
  set P₀ := mfsBlockMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0)
  change Function.Injective (Matrix.mulVecLin P₀)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hrow : ∀ (m : Fin 3) (a : Fin 2), 4 * Real.pi * (P₀ *ᵥ v) (m, a) = 0 := fun m a ↦ by
    have hv' : (P₀ *ᵥ v) (m, a) = 0 := congrFun hv (m, a)
    rw [hv', mul_zero]
  have hnorm_half : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (1 / 2 : ℝ) ^ 2) → ‖x - y‖ = 1 / 2 := fun x y hsq ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact hsq
  have hnorm_three_half : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (3 / 2 : ℝ) ^ 2) → ‖x - y‖ = 3 / 2 := fun x y hsq ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    exact hsq
  have h00_norm : ‖twoDiskMfsNodes 0 0 - twoDiskMfsSources 0 0‖ = 1 / 2 :=
    hnorm_half _ _ (by norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply,
      twoDiskMfsCenters_apply])
  have h01_norm : ‖twoDiskMfsNodes 0 0 - twoDiskMfsSources 0 1‖ = 3 / 2 :=
    hnorm_three_half _ _ (by norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply,
      twoDiskMfsCenters_apply])
  have h20_norm : ‖twoDiskMfsNodes 0 2 - twoDiskMfsSources 0 0‖ = 3 / 2 :=
    hnorm_three_half _ _ (by norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply,
      twoDiskMfsCenters_apply])
  have h21_norm : ‖twoDiskMfsNodes 0 2 - twoDiskMfsSources 0 1‖ = 1 / 2 :=
    hnorm_half _ _ (by norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply,
      twoDiskMfsCenters_apply])
  have h4inv : ∀ m a n b, 4 * Real.pi * stokesletMatrix 1 (twoDiskMfsNodes 0 m)
      (twoDiskMfsSources 0 n) a b =
      (-Real.log ‖twoDiskMfsNodes 0 m - twoDiskMfsSources 0 n‖) * (if a = b then 1 else 0) +
        ‖twoDiskMfsNodes 0 m - twoDiskMfsSources 0 n‖ ^ (-2 : ℝ) *
          ((twoDiskMfsNodes 0 m a - twoDiskMfsSources 0 n a) *
            (twoDiskMfsNodes 0 m b - twoDiskMfsSources 0 n b)) :=
    fun m a n b ↦ stokesletMatrix_one_entry _ _ a b
  have hexpand : ∀ (m : Fin 3) (a : Fin 2),
      4 * Real.pi * (P₀ *ᵥ v) (m, a) =
        ∑ n : Fin 2, ∑ b : Fin 2,
          (4 * Real.pi * stokesletMatrix 1 (twoDiskMfsNodes 0 m) (twoDiskMfsSources 0 n) a b) *
            v (n, b) := fun m a ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [P₀, mfsBlockMatrix_apply]; ring
  have hlog_half : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hpow_half : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by norm_num
  have hpow_three_half : (3 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 9 := by norm_num
  have heq00 := hrow 0 0
  have heq20 := hrow 2 0
  have heq01 := hrow 0 1
  have heq21 := hrow 2 1
  rw [hexpand, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at heq00 heq20 heq01 heq21
  simp only [h4inv, h00_norm, h01_norm, h20_norm, h21_norm, hlog_half, hpow_half,
    hpow_three_half] at heq00 heq20 heq01 heq21
  norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply] at heq00
  norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply] at heq20
  norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply] at heq01
  norm_num [twoDiskMfsNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply] at heq21
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hu_add : (2 + (Real.log 2 - Real.log (3 / 2))) * (v (0, 0) + v (1, 0)) = 0 := by linarith
  have hu_sub : (Real.log 2 + Real.log (3 / 2)) * (v (0, 0) - v (1, 0)) = 0 := by linarith
  have hw_add : (Real.log 2 - Real.log (3 / 2)) * (v (0, 1) + v (1, 1)) = 0 := by linarith
  have hw_sub : (Real.log 2 + Real.log (3 / 2)) * (v (0, 1) - v (1, 1)) = 0 := by linarith
  have hu01_add : v (0, 0) + v (1, 0) = 0 := (mul_eq_zero.mp hu_add).resolve_left (by linarith)
  have hu01_sub : v (0, 0) - v (1, 0) = 0 := (mul_eq_zero.mp hu_sub).resolve_left (by linarith)
  have hw01_add : v (0, 1) + v (1, 1) = 0 := (mul_eq_zero.mp hw_add).resolve_left (by linarith)
  have hw01_sub : v (0, 1) - v (1, 1) = 0 := (mul_eq_zero.mp hw_sub).resolve_left (by linarith)
  ext ⟨n, a⟩
  fin_cases n <;> fin_cases a <;> simp <;> linarith

/-- Exact recovery of arbitrary coarse strengths `lam` under `(mfsBlockMatrix ...).truncSvdPinv tol`
for `tol ≤ 0`. -/
theorem truncSvdPinv_coarse_mulVec_cancel (i : Fin 2) {tol : ℝ} (htol : tol ≤ 0)
    (lam : Fin 2 × Fin 2 → ℝ) :
    (mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)).truncSvdPinv tol *ᵥ
        (mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i) *ᵥ lam) =
      lam := by
  set P := mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
  have hinj := mfsBlockMatrix_coarse_mulVec_injective i
  have hunit : IsUnit (Pᴴ * P) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective P).mpr hinj
  have hdet : IsUnit (Pᴴ * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol, Matrix.pinv_eq_of_mulVec_injective hinj,
    Matrix.mulVec_mulVec, Matrix.mul_assoc ((Pᴴ * P)⁻¹) Pᴴ P,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma fine_diag_block_bound (i : Fin 2) (m : Fin 4) (a b : Fin 2) :
    (a = b → 500 ≤ 4 * Real.pi *
        stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b ∧
      4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b ≤ 501) ∧
    (a ≠ b → 4 * Real.pi *
        stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources i m) a b = 0) := by
  set u := twoDiskFineNodes i m - twoDiskMfsCenters i
  have hu_norm : ‖u‖ = 1 := (twoDiskFineNodes_geom i).1 m
  have hexp_pos : 0 < Real.exp (-500) := Real.exp_pos _
  have hdiff : twoDiskFineNodes i m - twoDiskFineSources i m = Real.exp (-500) • u := by
    rw [twoDiskFineSources_def, twoDiskFineRadius_def]
    ext c
    simp only [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hnorm_diff : ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ = Real.exp (-500) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hexp_pos.le, hu_norm, mul_one]
  have hlog_diff : -Real.log ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ = 500 := by
    rw [hnorm_diff, Real.log_exp]; norm_num
  have hpow_diff : ‖twoDiskFineNodes i m - twoDiskFineSources i m‖ ^ (-2 : ℝ) =
      (Real.exp (-500) ^ 2)⁻¹ := by
    rw [hnorm_diff, Real.rpow_neg hexp_pos.le, Real.rpow_two]
  have hcoord : ∀ c : Fin 2, twoDiskFineNodes i m c - twoDiskFineSources i m c =
      Real.exp (-500) * u c := fun c ↦ by
    have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hdiff
    simpa [PiLp.sub_apply, PiLp.smul_apply] using hpt
  have hu_bd : ∀ c : Fin 2, |u c| ≤ 1 := fun c ↦ by
    have hc := PiLp.norm_apply_le u c
    rw [hu_norm] at hc
    simpa using hc
  have hu_cross : u 0 * u 1 = 0 := by
    fin_cases i <;> fin_cases m <;>
      norm_num [u, PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
  rw [stokesletMatrix_one_entry, hlog_diff, hpow_diff, hcoord a, hcoord b]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hprod : (Real.exp (-500) ^ 2)⁻¹ *
        ((Real.exp (-500) * u a) * (Real.exp (-500) * u a)) = (u a) ^ 2 := by
      field_simp [hexp_pos.ne']
    rw [hprod]
    have hsq0 : 0 ≤ (u a) ^ 2 := sq_nonneg _
    have hsq1 : (u a) ^ 2 ≤ 1 := by
      have h1 := sq_le_sq' (abs_le.mp (hu_bd a)).1 (abs_le.mp (hu_bd a)).2
      linarith
    exact ⟨by linarith, by linarith⟩
  · simp only [hab, ↓reduceIte, mul_zero, zero_add]
    have h0 : u a * u b = 0 := by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hu_cross
      · rw [mul_comm]; exact hu_cross
      · exact absurd rfl hab
    have h1 : (Real.exp (-500) * u a) * (Real.exp (-500) * u b) = 0 := by
      linear_combination (Real.exp (-500) ^ 2) * h0
    rw [h1, mul_zero]

private lemma fine_offDiag_dist_bounds {i k : Fin 2} {m n : Fin 4}
    (hne : (i, m) ≠ (k, n)) :
    1 ≤ ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ∧
      ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ≤ 5 := by
  obtain ⟨_, _, hrf0, _⟩ := exp_neg_500_bounds
  have hrf_pos : 0 < twoDiskFineRadius := by linarith
  have hupper : ‖twoDiskFineNodes i m - twoDiskFineSources k n‖ ≤ 5 := by
    have hdc : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ ≤ 3 := by
      fin_cases i <;> fin_cases k
      · simp
      · dsimp; linarith [twoDiskMfsCenters_dist01]
      · dsimp; rw [norm_sub_rev]; linarith [twoDiskMfsCenters_dist01]
      · simp
    have htri : twoDiskFineNodes i m - twoDiskFineSources k n =
        (twoDiskFineNodes i m - twoDiskMfsCenters i) +
          (twoDiskMfsCenters i - twoDiskMfsCenters k) +
          (twoDiskMfsCenters k - twoDiskFineSources k n) := by abel
    rw [htri]
    have h1 := norm_add_le ((twoDiskFineNodes i m - twoDiskMfsCenters i) +
      (twoDiskMfsCenters i - twoDiskMfsCenters k)) (twoDiskMfsCenters k - twoDiskFineSources k n)
    have h2 := norm_add_le (twoDiskFineNodes i m - twoDiskMfsCenters i)
      (twoDiskMfsCenters i - twoDiskMfsCenters k)
    rw [norm_sub_rev (twoDiskMfsCenters k)] at h1
    linarith [(twoDiskFineNodes_geom i).1 m, (twoDiskFineSources_geom k).2.1 n]
  refine ⟨?_, hupper⟩
  by_cases hik : i = k
  · subst hik
    have hmn : m ≠ n := fun h ↦ hne (by rw [h])
    set u := twoDiskFineNodes i m - twoDiskMfsCenters i
    set v := twoDiskFineNodes i n - twoDiskMfsCenters i
    have hdiff : twoDiskFineNodes i m - twoDiskFineSources i n = u - twoDiskFineRadius • v := by
      dsimp [u, v]
      rw [twoDiskFineSources_def]
      abel
    have hinner : inner ℝ u v ≤ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u, v, twoDiskFineNodes_sub_center_eq, RCLike.inner_apply, conj_trivial]
      fin_cases m <;> fin_cases n
      · exact absurd rfl hmn
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hmn
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hmn
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · norm_num [twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
      · exact absurd rfl hmn
    have hsq : 1 ≤ ‖twoDiskFineNodes i m - twoDiskFineSources i n‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hrf_pos.le,
        (twoDiskFineNodes_geom i).1 m, (twoDiskFineNodes_geom i).1 n]
      nlinarith [sq_nonneg twoDiskFineRadius]
    nlinarith [norm_nonneg (twoDiskFineNodes i m - twoDiskFineSources i n)]
  · have hdc : ‖twoDiskMfsCenters i - twoDiskMfsCenters k‖ = 3 := by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · exact twoDiskMfsCenters_dist01
      · rw [norm_sub_rev]; exact twoDiskMfsCenters_dist01
      · exact absurd rfl hik
    have hdiff : twoDiskMfsCenters i - twoDiskMfsCenters k =
        (twoDiskMfsCenters i - twoDiskFineNodes i m) +
          (twoDiskFineNodes i m - twoDiskFineSources k n) +
          (twoDiskFineSources k n - twoDiskMfsCenters k) := by abel
    have htri1 := norm_add_le
      ((twoDiskMfsCenters i - twoDiskFineNodes i m) +
        (twoDiskFineNodes i m - twoDiskFineSources k n))
      (twoDiskFineSources k n - twoDiskMfsCenters k)
    have htri2 := norm_add_le (twoDiskMfsCenters i - twoDiskFineNodes i m)
      (twoDiskFineNodes i m - twoDiskFineSources k n)
    rw [← hdiff, hdc] at htri1
    rw [norm_sub_rev (twoDiskMfsCenters i) (twoDiskFineNodes i m)] at htri2
    linarith [(twoDiskFineNodes_geom i).1 m, (twoDiskFineSources_geom k).2.1 n]

private lemma fine_offDiag_entry_bound {i k : Fin 2} {m n : Fin 4}
    (hne : (i, m) ≠ (k, n)) (a b : Fin 2) :
    |4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes i m) (twoDiskFineSources k n) a b| < 3 := by
  obtain ⟨hlow, hup⟩ := fine_offDiag_dist_bounds hne
  set d := twoDiskFineNodes i m - twoDiskFineSources k n
  have hd_pos : 0 < ‖d‖ := lt_of_lt_of_le zero_lt_one hlow
  have hlog_ge : 0 ≤ Real.log ‖d‖ := Real.log_nonneg hlow
  have hlog_lt2 : Real.log ‖d‖ < 2 := by
    have h5lt : (5 : ℝ) < Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have hsq : (5 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
    exact (Real.log_le_log hd_pos hup).trans_lt
      ((Real.log_lt_log (by norm_num) h5lt).trans_eq (Real.log_exp 2))
  have hlog_abs : |(-Real.log ‖d‖) * (if a = b then 1 else 0)| < 2 := by
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, mul_one, abs_neg, abs_of_nonneg hlog_ge]; exact hlog_lt2
    · simp [hab]
  have hdip_le : |‖d‖ ^ (-2 : ℝ) * (d a * d b)| ≤ 1 := by
    have hca : |d a| ≤ ‖d‖ := by simpa using PiLp.norm_apply_le d a
    have hcb : |d b| ≤ ‖d‖ := by simpa using PiLp.norm_apply_le d b
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hd_pos (-2 : ℝ)), Real.rpow_neg hd_pos.le,
      Real.rpow_two, abs_mul]
    calc (‖d‖ ^ 2)⁻¹ * (|d a| * |d b|)
        ≤ (‖d‖ ^ 2)⁻¹ * (‖d‖ * ‖d‖) := by gcongr
      _ = 1 := by field_simp [hd_pos.ne']
  rw [stokesletMatrix_one_entry]
  have htri : |(-Real.log ‖d‖) * (if a = b then 1 else 0) + ‖d‖ ^ (-2 : ℝ) * (d a * d b)| ≤
      |(-Real.log ‖d‖) * (if a = b then 1 else 0)| + |‖d‖ ^ (-2 : ℝ) * (d a * d b)| :=
    abs_add_le _ _
  change |(-Real.log ‖d‖) * (if a = b then 1 else 0) + ‖d‖ ^ (-2 : ℝ) * (d a * d b)| < 3
  linarith

private lemma strictDiagDom_mulVec_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {C_diag C_off : ℝ} (hgap : C_off < C_diag)
    (hdiag : ∀ r : ι, C_diag ≤ |A r r|)
    (hoff : ∀ r : ι, (∑ c ∈ Finset.univ.erase r, |A r c|) ≤ C_off)
    {v b : ι → ℝ} (hAv : A *ᵥ v = b) :
    ∀ c : ι, (C_diag - C_off) * |v c| ≤ sSup (Set.range fun r : ι ↦ |b r|) := by
  obtain ⟨r₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun r ↦ |v r|) Finset.univ_nonempty
  have hr₀_eq : A r₀ r₀ * v r₀ = b r₀ - ∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c := by
    have hpt := congrFun hAv r₀
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      at hpt
    linarith
  have hsum_le : ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c| ≤ C_off * |v r₀| := by
    calc ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c|
        ≤ ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v r₀| := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ c)) (abs_nonneg _)
      _ = (∑ c ∈ Finset.univ.erase r₀, |A r₀ c|) * |v r₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ C_off * |v r₀| := mul_le_mul_of_nonneg_right (hoff r₀) (abs_nonneg _)
  have htri : |A r₀ r₀| * |v r₀| ≤ |b r₀| + C_off * |v r₀| := by
    rw [← abs_mul, hr₀_eq]
    calc |b r₀ - ∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c|
        ≤ |b r₀| + |∑ c ∈ Finset.univ.erase r₀, A r₀ c * v c| := abs_sub _ _
      _ ≤ |b r₀| + ∑ c ∈ Finset.univ.erase r₀, |A r₀ c * v c| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ = |b r₀| + ∑ c ∈ Finset.univ.erase r₀, |A r₀ c| * |v c| := by simp_rw [abs_mul]
      _ ≤ |b r₀| + C_off * |v r₀| := add_le_add le_rfl hsum_le
  have hdiag_mul : C_diag * |v r₀| ≤ |A r₀ r₀| * |v r₀| :=
    mul_le_mul_of_nonneg_right (hdiag r₀) (abs_nonneg _)
  have hb_le : |b r₀| ≤ sSup (Set.range fun r : ι ↦ |b r|) :=
    le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨r₀, rfl⟩
  intro c
  have hc_le : |v c| ≤ |v r₀| := hmax c (Finset.mem_univ c)
  have hc_mul : (C_diag - C_off) * |v c| ≤ (C_diag - C_off) * |v r₀| :=
    mul_le_mul_of_nonneg_left hc_le (sub_pos.mpr hgap).le
  linarith

private abbrev FinePairIdx := (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2)

private lemma resFMatrix_scaled_diag_and_off :
    let F := resFMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
      (twoDiskFineSources 0) (twoDiskFineSources 1)
    let M : Matrix FinePairIdx FinePairIdx ℝ := (4 * Real.pi) • F
    (∀ r : FinePairIdx, 500 ≤ M r r ∧ M r r ≤ 501 ∧ 500 ≤ |M r r|) ∧
      (∀ r c : FinePairIdx, r ≠ c → |M r c| ≤ 3) ∧
      (∀ r : FinePairIdx, (∑ c ∈ Finset.univ.erase r, |M r c|) ≤ 45) := by
  intro F M
  have hcoord_pt : ∀ r c : FinePairIdx,
      let src_r := match r with
        | Sum.inl ⟨m, _⟩ => twoDiskFineNodes 0 m
        | Sum.inr ⟨m, _⟩ => twoDiskFineNodes 1 m
      let src_a := match r with
        | Sum.inl ⟨_, a⟩ => a
        | Sum.inr ⟨_, a⟩ => a
      let dst_c := match c with
        | Sum.inl ⟨n, _⟩ => twoDiskFineSources 0 n
        | Sum.inr ⟨n, _⟩ => twoDiskFineSources 1 n
      let dst_b := match c with
        | Sum.inl ⟨_, b⟩ => b
        | Sum.inr ⟨_, b⟩ => b
      M r c = 4 * Real.pi * stokesletMatrix 1 src_r dst_c src_a dst_b := fun r c ↦ by
    rcases r with ⟨m, a⟩ | ⟨m, a⟩ <;> rcases c with ⟨n, b⟩ | ⟨n, b⟩ <;>
      simp [M, F, resFMatrix_def, mfsPairBlockMatrix_def, Matrix.smul_apply]
  have hdiag : ∀ r : FinePairIdx, 500 ≤ M r r ∧ M r r ≤ 501 ∧ 500 ≤ |M r r| := fun r ↦ by
    rcases r with ⟨m, a⟩ | ⟨m, a⟩
    · have hpt := (fine_diag_block_bound 0 m a a).1 rfl
      rw [hcoord_pt (Sum.inl (m, a)) (Sum.inl (m, a))]
      exact ⟨hpt.1, hpt.2, hpt.1.trans (le_abs_self _)⟩
    · have hpt := (fine_diag_block_bound 1 m a a).1 rfl
      rw [hcoord_pt (Sum.inr (m, a)) (Sum.inr (m, a))]
      exact ⟨hpt.1, hpt.2, hpt.1.trans (le_abs_self _)⟩
  have hoff_each : ∀ r c : FinePairIdx, r ≠ c → |M r c| ≤ 3 := fun r c hrc ↦ by
    rcases r with ⟨m, a⟩ | ⟨m, a⟩ <;> rcases c with ⟨n, b⟩ | ⟨n, b⟩
    · by_cases hmn : m = n
      · subst hmn
        have hab : a ≠ b := fun h ↦ hrc (by rw [h])
        have h0 := (fine_diag_block_bound 0 m a b).2 hab
        rw [hcoord_pt (Sum.inl (m, a)) (Sum.inl (m, b)), h0, abs_zero]
        norm_num
      · have hlt := fine_offDiag_entry_bound (i := 0) (k := 0) (m := m) (n := n)
          (fun h ↦ hmn (congrArg Prod.snd h)) a b
        rw [hcoord_pt (Sum.inl (m, a)) (Sum.inl (n, b))]
        exact hlt.le
    · have hlt := fine_offDiag_entry_bound (i := 0) (k := 1) (m := m) (n := n)
        (fun h ↦ by cases congrArg Prod.fst h) a b
      rw [hcoord_pt (Sum.inl (m, a)) (Sum.inr (n, b))]
      exact hlt.le
    · have hlt := fine_offDiag_entry_bound (i := 1) (k := 0) (m := m) (n := n)
        (fun h ↦ by cases congrArg Prod.fst h) a b
      rw [hcoord_pt (Sum.inr (m, a)) (Sum.inl (n, b))]
      exact hlt.le
    · by_cases hmn : m = n
      · subst hmn
        have hab : a ≠ b := fun h ↦ hrc (by rw [h])
        have h0 := (fine_diag_block_bound 1 m a b).2 hab
        rw [hcoord_pt (Sum.inr (m, a)) (Sum.inr (m, b)), h0, abs_zero]
        norm_num
      · have hlt := fine_offDiag_entry_bound (i := 1) (k := 1) (m := m) (n := n)
          (fun h ↦ hmn (congrArg Prod.snd h)) a b
        rw [hcoord_pt (Sum.inr (m, a)) (Sum.inr (n, b))]
        exact hlt.le
  have hoff_sum : ∀ r : FinePairIdx, (∑ c ∈ Finset.univ.erase r, |M r c|) ≤ 45 := fun r ↦ by
    have hcard : (Finset.univ.erase r : Finset FinePairIdx).card = 15 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      decide
    calc ∑ c ∈ Finset.univ.erase r, |M r c|
        ≤ ∑ _c ∈ Finset.univ.erase r, (3 : ℝ) := by
          refine Finset.sum_le_sum fun c hc ↦ hoff_each r c (Finset.ne_of_mem_erase hc).symm
      _ = (Finset.univ.erase r : Finset FinePairIdx).card * (3 : ℝ) := by simp
      _ = 45 := by rw [hcard]; norm_num
  exact ⟨hdiag, hoff_each, hoff_sum⟩

/-- Invertibility of the $16 \times 16$ fine resistance pair matrix `resFMatrix` on
`twoDiskFineNodes` and `twoDiskFineSources`. -/
theorem isUnit_resFMatrix_witness :
    IsUnit (resFMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
      (twoDiskFineSources 0) (twoDiskFineSources 1)) := by
  set F := resFMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
    (twoDiskFineSources 0) (twoDiskFineSources 1)
  set M : Matrix FinePairIdx FinePairIdx ℝ := (4 * Real.pi) • F
  obtain ⟨hdiag, _, hoff⟩ := resFMatrix_scaled_diag_and_off
  have hM_inj : Function.Injective M.mulVec := by
    change Function.Injective (Matrix.mulVecLin M)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    ext c
    have hbd := strictDiagDom_mulVec_bound (C_diag := 500) (C_off := 45) (by norm_num)
      (fun r ↦ (hdiag r).2.2) hoff hv c
    simp only [Pi.zero_apply, abs_zero, Set.range_const, csSup_singleton] at hbd
    have hvc : |v c| ≤ 0 := by linarith
    exact abs_nonpos_iff.mp hvc
  have hF_inj : Function.Injective F.mulVec := by
    intro v₁ v₂ hv
    apply hM_inj
    change ((4 * Real.pi) • F) *ᵥ v₁ = ((4 * Real.pi) • F) *ᵥ v₂
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hv]
  exact Matrix.mulVec_injective_iff_isUnit.mp hF_inj

private lemma fine_B_gram_and_K (i : Fin 2) :
    let B := rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)
    let K := rigidBodyMatrix (twoDiskFineSources i) (twoDiskMfsCenters i)
    Bᵀ * B = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      K = B * Matrix.diagonal ![1, 1, twoDiskFineRadius] ∧
      rigidBodyProj (twoDiskFineSources i) (twoDiskMfsCenters i) =
        (1 / 4 : ℝ) • (B * Bᵀ) := by
  intro B K
  have hB_eq : B = rigidBodyMatrix (twoDiskFineNodes 0) 0 := by
    ext ⟨m, a⟩ j
    have hsub : twoDiskFineNodes i m - twoDiskMfsCenters i = twoDiskFineNodes 0 m - 0 := by
      rw [twoDiskFineNodes_sub_center_eq i m, sub_zero]
    fin_cases j <;> simp [B, hsub]
  have hBB : Bᵀ * B = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hB_eq]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_two, twoDiskFineNodes_apply,
        twoDiskMfsCenters_apply]; norm_num
  have hK : K = B * Matrix.diagonal ![1, 1, twoDiskFineRadius] := by
    ext ⟨m, a⟩ j
    rw [Matrix.mul_diagonal]
    have hsrc : twoDiskFineSources i m - twoDiskMfsCenters i =
        twoDiskFineRadius • (twoDiskFineNodes i m - twoDiskMfsCenters i) := by
      rw [twoDiskFineSources_def, add_sub_cancel_left]
    fin_cases j
    · simp [K, B]
    · simp [K, B]
    · simp [K, B, hsrc, planarPerp_smul, mul_comm]
  have hne : ∃ j₁ j₂ : Fin 4, twoDiskFineSources i j₁ ≠ twoDiskFineSources i j₂ := by
    refine ⟨0, 2, fun h ↦ ?_⟩
    have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v - twoDiskMfsCenters i) 0) h
    have h0 : (twoDiskFineSources i 0 - twoDiskMfsCenters i) 0 = twoDiskFineRadius := by
      simp [PiLp.sub_apply, twoDiskFineSources_apply, twoDiskFineNodes_apply]
    have h2 : (twoDiskFineSources i 2 - twoDiskMfsCenters i) 0 = -twoDiskFineRadius := by
      simp [PiLp.sub_apply, twoDiskFineSources_apply, twoDiskFineNodes_apply]
    rw [h0, h2] at hpt
    linarith [exp_neg_500_bounds.2.2.1]
  have hKgram : (Kᵀ * K)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 4, (4 * twoDiskFineRadius ^ 2)⁻¹] := by
    have hmul : (Kᵀ * K) * Matrix.diagonal ![1 / 4, 1 / 4, (4 * twoDiskFineRadius ^ 2)⁻¹] = 1 := by
      rw [hK, Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bᵀ B, hBB]
      have hrf0 : twoDiskFineRadius ≠ 0 := by linarith [exp_neg_500_bounds.2.2.1]
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp; field_simp [hrf0]
    exact Matrix.inv_eq_right_inv hmul
  have hL : rigidBodyProj (twoDiskFineSources i) (twoDiskMfsCenters i) =
      (1 / 4 : ℝ) • (B * Bᵀ) := by
    rw [rigidBodyProj_eq_mul_inv (twoDiskMfsCenters i) hne]
    change K * (Kᵀ * K)⁻¹ * Kᵀ = (1 / 4 : ℝ) • (B * Bᵀ)
    rw [hKgram, hK]
    have hrf0 : twoDiskFineRadius ≠ 0 := by linarith [exp_neg_500_bounds.2.2.1]
    have hmid : Matrix.diagonal ![1, 1, twoDiskFineRadius] *
        (Matrix.diagonal ![1 / 4, 1 / 4, (4 * twoDiskFineRadius ^ 2)⁻¹] *
          (B * Matrix.diagonal ![1, 1, twoDiskFineRadius])ᵀ) =
        (1 / 4 : ℝ) • Bᵀ := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
        ← Matrix.mul_assoc (Matrix.diagonal ![1, 1, twoDiskFineRadius])
          (Matrix.diagonal ![1 / 4, 1 / 4, (4 * twoDiskFineRadius ^ 2)⁻¹]),
        Matrix.diagonal_mul_diagonal]
      have hdiag_eq :
          (Matrix.diagonal fun a : Fin 3 ↦ ![1, 1, twoDiskFineRadius] a *
            ![1 / 4, 1 / 4, (4 * twoDiskFineRadius ^ 2)⁻¹] a) *
          Matrix.diagonal ![1, 1, twoDiskFineRadius] =
            (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply]; field_simp [hrf0]
      rw [← Matrix.mul_assoc _ _ Bᵀ, hdiag_eq, Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.mul_smul]
  exact ⟨hBB, hK, hL⟩

private lemma fine_B_transpose_mulVec_bound (i : Fin 2) (y : Fin 4 × Fin 2 → ℝ) {C : ℝ}
    (hy : ∀ ma, |y ma| ≤ C) (j : Fin 3) :
    |((rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i))ᵀ *ᵥ y) j| ≤ 4 * C := by
  have htri : |((rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i))ᵀ *ᵥ y) j| ≤
      ∑ ma : Fin 4 × Fin 2,
        |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)) ma j| * |y ma| := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ma _ ↦ ?_)
    rw [abs_mul, Matrix.transpose_apply]
  have hcol : ∀ j : Fin 3,
      ∑ ma : Fin 4 × Fin 2,
        |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)) ma j| = 4 := fun j ↦ by
    have hsub : ∀ m, twoDiskFineNodes i m - twoDiskMfsCenters i = twoDiskFineNodes 0 m - 0 :=
      fun m ↦ by rw [twoDiskFineNodes_sub_center_eq i m, sub_zero]
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases j <;>
      simp [Fin.sum_univ_two, hsub, twoDiskFineNodes_apply, twoDiskMfsCenters_apply] <;> norm_num
  calc |((rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i))ᵀ *ᵥ y) j|
      ≤ ∑ ma : Fin 4 × Fin 2,
          |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)) ma j| * |y ma| := htri
    _ ≤ ∑ ma : Fin 4 × Fin 2,
          |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)) ma j| * C := by
        refine Finset.sum_le_sum fun ma _ ↦
          mul_le_mul_of_nonneg_left (hy ma) (abs_nonneg _)
    _ = (∑ ma : Fin 4 × Fin 2,
          |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i)) ma j|) * C :=
        (Finset.sum_mul _ _ _).symm
    _ = 4 * C := by rw [hcol j]

private lemma fine_B_mulVec_bound (i : Fin 2) (w : Fin 3 → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ j : Fin 3, |w j| ≤ D) (ma : Fin 4 × Fin 2) :
    |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) *ᵥ w) ma| ≤ 2 * D := by
  have htri : |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) *ᵥ w) ma| ≤
      ∑ j : Fin 3,
        |rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) ma j| * |w j| := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
  have hrow :
      ∑ j : Fin 3, |rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) ma j| ≤ 2 := by
    rcases ma with ⟨m, a⟩
    rw [Fin.sum_univ_three]
    fin_cases m <;> fin_cases a <;>
      simp [twoDiskFineNodes_apply, twoDiskMfsCenters_apply] <;> norm_num
  calc |(rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) *ᵥ w) ma|
      ≤ ∑ j : Fin 3,
          |rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) ma j| * |w j| := htri
    _ ≤ ∑ j : Fin 3,
          |rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) ma j| * D := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    _ = (∑ j : Fin 3,
          |rigidBodyMatrix (twoDiskFineNodes i) (twoDiskMfsCenters i) ma j|) * D :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * D := mul_le_mul_of_nonneg_right hrow hD

/-- Invertibility of the $16 \times 16$ fine mobility pair matrix `mobFMatrix` on
`twoDiskFineNodes`, `twoDiskFineSources`, and `twoDiskMfsCenters`. -/
theorem isUnit_mobFMatrix_witness :
    IsUnit (mobFMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
      (twoDiskFineSources 0) (twoDiskMfsCenters 0)
      (twoDiskFineSources 1) (twoDiskMfsCenters 1)) := by
  set Xf₀ := twoDiskFineNodes 0
  set Xf₁ := twoDiskFineNodes 1
  set Yf₀ := twoDiskFineSources 0
  set Yf₁ := twoDiskFineSources 1
  set c₀ := twoDiskMfsCenters 0
  set c₁ := twoDiskMfsCenters 1
  set Fm := mobFMatrix 1 Xf₀ Xf₁ Yf₀ c₀ Yf₁ c₁
  set Fr := resFMatrix 1 Xf₀ Xf₁ Yf₀ Yf₁
  set B₀ := rigidBodyMatrix Xf₀ c₀
  set B₁ := rigidBodyMatrix Xf₁ c₁
  set K₀ := rigidBodyMatrix Yf₀ c₀
  set K₁ := rigidBodyMatrix Yf₁ c₁
  obtain ⟨hBB₀, hK₀, hL₀⟩ := fine_B_gram_and_K 0
  obtain ⟨hBB₁, hK₁, hL₁⟩ := fine_B_gram_and_K 1
  obtain ⟨hdiag, _, hoff⟩ := resFMatrix_scaled_diag_and_off
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  obtain ⟨_, _, hrf_ge, hrf_lt⟩ := exp_neg_500_bounds
  have hrf_pos : 0 < twoDiskFineRadius := by linarith
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  change Function.Injective (Matrix.mulVecLin Fm)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  set v₀ : Fin 4 × Fin 2 → ℝ := v ∘ Sum.inl
  set v₁ : Fin 4 × Fin 2 → ℝ := v ∘ Sum.inr
  set a₀ : Fin 3 → ℝ := (1 / 4 : ℝ) • (B₀ᵀ *ᵥ v₀)
  set a₁ : Fin 3 → ℝ := (1 / 4 : ℝ) • (B₁ᵀ *ᵥ v₁)
  set vp₀ : Fin 4 × Fin 2 → ℝ := v₀ - B₀ *ᵥ a₀
  set vp₁ : Fin 4 × Fin 2 → ℝ := v₁ - B₁ *ᵥ a₁
  set vp : FinePairIdx → ℝ := Sum.elim vp₀ vp₁
  set w₀ : Fin 3 → ℝ := K₀ᵀ *ᵥ v₀
  set w₁ : Fin 3 → ℝ := K₁ᵀ *ᵥ v₁
  have h1L₀ : (1 - rigidBodyProj Yf₀ c₀) *ᵥ v₀ = vp₀ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hL₀, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    change v₀ - (1 / 4 : ℝ) • (B₀ *ᵥ (B₀ᵀ *ᵥ v₀)) = v₀ - B₀ *ᵥ ((1 / 4 : ℝ) • (B₀ᵀ *ᵥ v₀))
    rw [Matrix.mulVec_smul]
  have h1L₁ : (1 - rigidBodyProj Yf₁ c₁) *ᵥ v₁ = vp₁ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hL₁, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    change v₁ - (1 / 4 : ℝ) • (B₁ *ᵥ (B₁ᵀ *ᵥ v₁)) = v₁ - B₁ *ᵥ ((1 / 4 : ℝ) • (B₁ᵀ *ᵥ v₁))
    rw [Matrix.mulVec_smul]
  have hBp₀ : B₀ᵀ *ᵥ vp₀ = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBB₀, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]; norm_num
  have hBp₁ : B₁ᵀ *ᵥ vp₁ = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBB₁, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]; norm_num
  have hw₀_eq : w₀ = ![4 * a₀ 0, 4 * a₀ 1, 4 * twoDiskFineRadius * a₀ 2] := by
    have hBv : B₀ᵀ *ᵥ v₀ = (4 : ℝ) • a₀ := by dsimp [a₀]; rw [smul_smul]; norm_num
    change (rigidBodyMatrix Yf₀ c₀)ᵀ *ᵥ v₀ = _
    rw [hK₀, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      show rigidBodyMatrix Xf₀ c₀ = B₀ from rfl, hBv, Matrix.mulVec_smul]
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hw₁_eq : w₁ = ![4 * a₁ 0, 4 * a₁ 1, 4 * twoDiskFineRadius * a₁ 2] := by
    have hBv : B₁ᵀ *ᵥ v₁ = (4 : ℝ) • a₁ := by dsimp [a₁]; rw [smul_smul]; norm_num
    change (rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ v₁ = _
    rw [hK₁, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      show rigidBodyMatrix Xf₁ c₁ = B₁ from rfl, hBv, Matrix.mulVec_smul]
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hsplit_v : v = Sum.elim v₀ v₁ := by ext (q | q) <;> rfl
  have hFm_eq : (4 * Real.pi) • (Fr *ᵥ vp) =
      -((4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁)) := by
    have hpart : Fm *ᵥ v = Fr *ᵥ vp + Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁) := by
      dsimp [Fm, Fr]
      rw [mobFMatrix_def, Matrix.add_mulVec]
      have hp₁ : (mfsPairBlockMatrix 1 Xf₀ Xf₁ Yf₀ Yf₁ *
            (1 - pairFineRigidBodyProj Yf₀ c₀ Yf₁ c₁)) *ᵥ v = Fr *ᵥ vp := by
        rw [← Matrix.mulVec_mulVec]
        conv_lhs => rw [hsplit_v, one_sub_pairFineRigidBodyProj_mulVec_elim, h1L₀, h1L₁]
        rfl
      have hp₂ : Matrix.fromBlocks (B₀ * K₀ᵀ) 0 0 (B₁ * K₁ᵀ) *ᵥ v =
          Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁) := by
        conv_lhs => rw [hsplit_v, Matrix.fromBlocks_mulVec]
        simp [Matrix.mulVec_mulVec, w₀, w₁]
      rw [hp₁, hp₂]
    have hv_mv : Fm *ᵥ v = 0 := hv
    have hzero : (4 * Real.pi) • (Fm *ᵥ v) = 0 := by rw [hv_mv, smul_zero]
    rw [hpart, smul_add] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  set M_res : Matrix FinePairIdx FinePairIdx ℝ := (4 * Real.pi) • Fr
  have hM_eq : M_res *ᵥ vp = -((4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁)) := by
    rwa [Matrix.smul_mulVec]
  set M_perp : ℝ := sSup (Set.range fun r : FinePairIdx ↦ |vp r|)
  have hM_perp_nn : 0 ≤ M_perp :=
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  have hvp_le : ∀ r : FinePairIdx, |vp r| ≤ M_perp := fun r ↦
    le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨r, rfl⟩
  set E_err : Matrix FinePairIdx FinePairIdx ℝ := M_res - (500.5 : ℝ) • 1
  have hE_bound : ∀ r : FinePairIdx, |(E_err *ᵥ vp) r| ≤ 45.5 * M_perp := fun r ↦ by
    have hrow_sum : ∑ c : FinePairIdx, |E_err r c| ≤ 45.5 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hdiag_e : |E_err r r| ≤ 0.5 := by
        simp only [E_err, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        rw [abs_le]
        exact ⟨by linarith [(hdiag r).1], by linarith [(hdiag r).2.1]⟩
      have hoff_e : ∑ c ∈ Finset.univ.erase r, |E_err r c| ≤ 45 := by
        have hcongr : ∑ c ∈ Finset.univ.erase r, |E_err r c| =
            ∑ c ∈ Finset.univ.erase r, |M_res r c| := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hrc : r ≠ c := (Finset.ne_of_mem_erase hc).symm
          simp [E_err, hrc]
        rw [hcongr]
        exact hoff r
      linarith
    calc |(E_err *ᵥ vp) r|
        = |∑ c : FinePairIdx, E_err r c * vp c| := by rw [Matrix.mulVec, dotProduct]
      _ ≤ ∑ c : FinePairIdx, |E_err r c * vp c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : FinePairIdx, |E_err r c| * |vp c| := by simp_rw [abs_mul]
      _ ≤ ∑ c : FinePairIdx, |E_err r c| * M_perp := by
          refine Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (hvp_le c) (abs_nonneg _)
      _ = (∑ c : FinePairIdx, |E_err r c|) * M_perp := (Finset.sum_mul _ _ _).symm
      _ ≤ 45.5 * M_perp := mul_le_mul_of_nonneg_right hrow_sum hM_perp_nn
  have hM_decomp : M_res *ᵥ vp = (500.5 : ℝ) • vp + E_err *ᵥ vp := by
    rw [show M_res = (500.5 : ℝ) • 1 + E_err by dsimp [E_err]; abel, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hblock₀ : (4 * Real.pi) • ((4 : ℝ) • w₀) = -(B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) := by
    have h0 : (M_res *ᵥ vp + (4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁)) ∘ Sum.inl = 0 := by
      rw [hM_eq, neg_add_cancel]; rfl
    rw [hM_decomp] at h0
    have hcomp : B₀ᵀ *ᵥ ((500.5 : ℝ) • vp₀ + (E_err *ᵥ vp) ∘ Sum.inl +
        (4 * Real.pi) • (B₀ *ᵥ w₀)) = 0 := by
      have h0' : (500.5 : ℝ) • vp₀ + (E_err *ᵥ vp) ∘ Sum.inl +
          (4 * Real.pi) • (B₀ *ᵥ w₀) = 0 := by
        ext ma
        have hpt := congrFun h0 ma
        simpa [vp] using hpt
      rw [h0', Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hBp₀, smul_zero, zero_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB₀, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hcomp
    exact eq_neg_of_add_eq_zero_right hcomp
  have hblock₁ : (4 * Real.pi) • ((4 : ℝ) • w₁) = -(B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) := by
    have h1 : (M_res *ᵥ vp + (4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁)) ∘ Sum.inr = 0 := by
      rw [hM_eq, neg_add_cancel]; rfl
    rw [hM_decomp] at h1
    have hcomp : B₁ᵀ *ᵥ ((500.5 : ℝ) • vp₁ + (E_err *ᵥ vp) ∘ Sum.inr +
        (4 * Real.pi) • (B₁ *ᵥ w₁)) = 0 := by
      have h1' : (500.5 : ℝ) • vp₁ + (E_err *ᵥ vp) ∘ Sum.inr +
          (4 * Real.pi) • (B₁ *ᵥ w₁) = 0 := by
        ext ma
        have hpt := congrFun h1 ma
        simpa [vp] using hpt
      rw [h1', Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hBp₁, smul_zero, zero_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB₁, Matrix.smul_mulVec, Matrix.one_mulVec]
      at hcomp
    exact eq_neg_of_add_eq_zero_right hcomp
  have ha₀_bd : ∀ j : Fin 3, |a₀ j| ≤ M_perp := fun j ↦ by
    have hj := congrArg abs (congrFun hblock₀ j)
    rw [Pi.neg_apply, abs_neg] at hj
    have hrhs_le : |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) j)| ≤ 4 * (45.5 * M_perp) :=
      fine_B_transpose_mulVec_bound 0 _ (fun ma ↦ hE_bound (Sum.inl ma)) j
    have hpi_mul : (191 : ℝ) ≤ 4 * Real.pi * 16 * twoDiskFineRadius := by nlinarith
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw₀_eq] at hj
    fin_cases j
    · change |4 * Real.pi * (4 * (4 * a₀ 0))| =
          |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 0)| at hj
      rw [show 4 * Real.pi * (4 * (4 * a₀ 0)) = (64 * Real.pi) * a₀ 0 by ring] at hj
      change |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 0)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₀ 0| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64 * Real.pi)] at hrhs_le
      nlinarith [abs_nonneg (a₀ 0)]
    · change |4 * Real.pi * (4 * (4 * a₀ 1))| =
          |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 1)| at hj
      rw [show 4 * Real.pi * (4 * (4 * a₀ 1)) = (64 * Real.pi) * a₀ 1 by ring] at hj
      change |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 1)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₀ 1| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64 * Real.pi)] at hrhs_le
      nlinarith [abs_nonneg (a₀ 1)]
    · change |4 * Real.pi * (4 * (4 * twoDiskFineRadius * a₀ 2))| =
          |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 2)| at hj
      rw [show 4 * Real.pi * (4 * (4 * twoDiskFineRadius * a₀ 2)) =
        (4 * Real.pi * 16 * twoDiskFineRadius) * a₀ 2 by ring] at hj
      change |((B₀ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inl)) 2)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₀ 2| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < 4 * Real.pi * 16 * twoDiskFineRadius)] at hrhs_le
      nlinarith [abs_nonneg (a₀ 2)]
  have ha₁_bd : ∀ j : Fin 3, |a₁ j| ≤ M_perp := fun j ↦ by
    have hj := congrArg abs (congrFun hblock₁ j)
    rw [Pi.neg_apply, abs_neg] at hj
    have hrhs_le : |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) j)| ≤ 4 * (45.5 * M_perp) :=
      fine_B_transpose_mulVec_bound 1 _ (fun ma ↦ hE_bound (Sum.inr ma)) j
    have hpi_mul : (191 : ℝ) ≤ 4 * Real.pi * 16 * twoDiskFineRadius := by nlinarith
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw₁_eq] at hj
    fin_cases j
    · change |4 * Real.pi * (4 * (4 * a₁ 0))| =
          |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 0)| at hj
      rw [show 4 * Real.pi * (4 * (4 * a₁ 0)) = (64 * Real.pi) * a₁ 0 by ring] at hj
      change |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 0)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₁ 0| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64 * Real.pi)] at hrhs_le
      nlinarith [abs_nonneg (a₁ 0)]
    · change |4 * Real.pi * (4 * (4 * a₁ 1))| =
          |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 1)| at hj
      rw [show 4 * Real.pi * (4 * (4 * a₁ 1)) = (64 * Real.pi) * a₁ 1 by ring] at hj
      change |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 1)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₁ 1| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64 * Real.pi)] at hrhs_le
      nlinarith [abs_nonneg (a₁ 1)]
    · change |4 * Real.pi * (4 * (4 * twoDiskFineRadius * a₁ 2))| =
          |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 2)| at hj
      rw [show 4 * Real.pi * (4 * (4 * twoDiskFineRadius * a₁ 2)) =
        (4 * Real.pi * 16 * twoDiskFineRadius) * a₁ 2 by ring] at hj
      change |((B₁ᵀ *ᵥ ((E_err *ᵥ vp) ∘ Sum.inr)) 2)| ≤ 4 * (45.5 * M_perp) at hrhs_le
      change |a₁ 2| ≤ M_perp
      rw [← hj, abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < 4 * Real.pi * 16 * twoDiskFineRadius)] at hrhs_le
      nlinarith [abs_nonneg (a₁ 2)]
  have hw₀_bd : ∀ j : Fin 3, |w₀ j| ≤ 4 * M_perp := fun j ↦ by
    rw [hw₀_eq]
    fin_cases j
    · change |4 * a₀ 0| ≤ 4 * M_perp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [ha₀_bd 0]
    · change |4 * a₀ 1| ≤ 4 * M_perp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [ha₀_bd 1]
    · change |4 * twoDiskFineRadius * a₀ 2| ≤ 4 * M_perp
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hrf_pos]
      nlinarith [ha₀_bd 2, abs_nonneg (a₀ 2)]
  have hw₁_bd : ∀ j : Fin 3, |w₁ j| ≤ 4 * M_perp := fun j ↦ by
    rw [hw₁_eq]
    fin_cases j
    · change |4 * a₁ 0| ≤ 4 * M_perp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [ha₁_bd 0]
    · change |4 * a₁ 1| ≤ 4 * M_perp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [ha₁_bd 1]
    · change |4 * twoDiskFineRadius * a₁ 2| ≤ 4 * M_perp
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hrf_pos]
      nlinarith [ha₁_bd 2, abs_nonneg (a₁ 2)]
  have hrhs_bd : sSup (Set.range fun r : FinePairIdx ↦
      |(-((4 * Real.pi) • Sum.elim (B₀ *ᵥ w₀) (B₁ *ᵥ w₁))) r|) ≤ 128 * M_perp := by
    refine Real.sSup_le ?_ (by positivity)
    rintro y ⟨r, rfl⟩
    dsimp only
    rw [Pi.neg_apply, abs_neg, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    rcases r with ma | ma
    · have hB := fine_B_mulVec_bound 0 w₀ (by positivity) hw₀_bd ma
      rw [Sum.elim_inl]
      change 4 * Real.pi * |(rigidBodyMatrix (twoDiskFineNodes 0) (twoDiskMfsCenters 0) *ᵥ w₀) ma| ≤
        128 * M_perp
      nlinarith
    · have hB := fine_B_mulVec_bound 1 w₁ (by positivity) hw₁_bd ma
      rw [Sum.elim_inr]
      change 4 * Real.pi * |(rigidBodyMatrix (twoDiskFineNodes 1) (twoDiskMfsCenters 1) *ᵥ w₁) ma| ≤
        128 * M_perp
      nlinarith
  have hvp_zero : ∀ r : FinePairIdx, vp r = 0 := fun r ↦ by
    have hbd := strictDiagDom_mulVec_bound (C_diag := 500) (C_off := 45) (by norm_num)
      (fun r ↦ (hdiag r).2.2) hoff hM_eq r
    have hsup_le : 455 * M_perp ≤ 128 * M_perp := by
      have hsub : M_perp ≤ 128 / 455 * M_perp := by
        refine Real.sSup_le ?_ (by positivity)
        rintro y ⟨c, rfl⟩
        have hbc := strictDiagDom_mulVec_bound (C_diag := 500) (C_off := 45) (by norm_num)
          (fun r ↦ (hdiag r).2.2) hoff hM_eq c
        linarith
      linarith
    have hMp0 : M_perp = 0 := by linarith
    have hvr : |vp r| ≤ 0 := by linarith [hbd, hMp0]
    exact abs_nonpos_iff.mp hvr
  have hMp0 : M_perp = 0 := by
    refine le_antisymm (Real.sSup_le ?_ le_rfl) hM_perp_nn
    rintro y ⟨r, rfl⟩
    simp [hvp_zero r]
  have ha₀_0 : a₀ = 0 := by
    ext j; have h := ha₀_bd j; rw [hMp0] at h; exact abs_nonpos_iff.mp h
  have ha₁_0 : a₁ = 0 := by
    ext j; have h := ha₁_bd j; rw [hMp0] at h; exact abs_nonpos_iff.mp h
  ext (ma | ma)
  · have hv0 : vp₀ ma = 0 := hvp_zero (Sum.inl ma)
    dsimp [vp₀] at hv0
    rw [ha₀_0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at hv0
    change v (Sum.inl ma) = 0
    exact hv0
  · have hv1 : vp₁ ma = 0 := hvp_zero (Sum.inr ma)
    dsimp [vp₁] at hv1
    rw [ha₁_0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at hv1
    change v (Sum.inr ma) = 0
    exact hv1

end MatrixInvertibility

/-! ### Cross-body RHS bounds and fine-strength sign analysis -/

section CrossBodyBounds

/-- Test coarse source strength vector assigning unit $y$-force `(0, 1)` to both coarse interior
sources on a disk. -/
def testCoarseForceStrengths : Fin 2 × Fin 2 → ℝ :=
  fun nb ↦ if nb.2 = 1 then 1 else 0

/-- Entrywise evaluation of `testCoarseForceStrengths`. -/
theorem testCoarseForceStrengths_apply (nb : Fin 2 × Fin 2) :
    testCoarseForceStrengths nb = if nb.2 = 1 then 1 else 0 := rfl

private lemma resQMatrix_testCoarse_entry (m : Fin 4) (a : Fin 2) :
    (4 * Real.pi) *
        (resQMatrix 1 (twoDiskFineNodes 0) (twoDiskMfsSources 1) *ᵥ testCoarseForceStrengths)
          (m, a) =
      ∑ n : Fin 2, 4 * Real.pi * stokesletMatrix 1 (twoDiskFineNodes 0 m)
        (twoDiskMfsSources 1 n) a 1 := by
  rw [resQMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp [testCoarseForceStrengths_apply, mfsBlockMatrix_apply]

/-- Sharp bounds on the cross-body fine evaluation
`resQMatrix 1 Xf₁ Y₂ *ᵥ testCoarseForceStrengths`. -/
theorem cross_rhs_bounds :
    let q := resQMatrix 1 (twoDiskFineNodes 0) (twoDiskMfsSources 1) *ᵥ testCoarseForceStrengths
    (∀ m : Fin 4, ∀ a : Fin 2, |(4 * Real.pi) * q (m, a)| ≤ 3) ∧
      (∀ m : Fin 4, (4 * Real.pi) * q (m, 1) < -1) := by
  intro q
  have hc0 : ∀ a : Fin 2, twoDiskMfsCenters 0 a = 0 := fun a ↦ by
    rw [twoDiskMfsCenters_apply]; simp
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hq01 : (4 * Real.pi) * q (0, 1) = -(Real.log (5 / 2) + Real.log (3 / 2)) := by
    rw [resQMatrix_testCoarse_entry 0 1, Fin.sum_univ_two, stokesletMatrix_one_entry,
      stokesletMatrix_one_entry]
    have hn0 : ‖twoDiskFineNodes 0 0 - twoDiskMfsSources 1 0‖ = 5 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖twoDiskFineNodes 0 0 - twoDiskMfsSources 1 1‖ = 3 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    rw [hn0, hn1]
    norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    ring
  have hq21 : (4 * Real.pi) * q (2, 1) = -(Real.log (9 / 2) + Real.log (7 / 2)) := by
    rw [resQMatrix_testCoarse_entry 2 1, Fin.sum_univ_two, stokesletMatrix_one_entry,
      stokesletMatrix_one_entry]
    have hn0 : ‖twoDiskFineNodes 0 2 - twoDiskMfsSources 1 0‖ = 9 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖twoDiskFineNodes 0 2 - twoDiskMfsSources 1 1‖ = 7 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    rw [hn0, hn1]
    norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    ring
  have hq11_eq : (4 * Real.pi) * q (1, 1) =
      -(Real.log (Real.sqrt (53 / 4)) + Real.log (Real.sqrt (29 / 4))) +
        (4 / 53 + 4 / 29) := by
    rw [resQMatrix_testCoarse_entry 1 1, Fin.sum_univ_two, stokesletMatrix_one_entry,
      stokesletMatrix_one_entry]
    have hn0 : ‖twoDiskFineNodes 0 1 - twoDiskMfsSources 1 0‖ = Real.sqrt (53 / 4) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖twoDiskFineNodes 0 1 - twoDiskMfsSources 1 1‖ = Real.sqrt (29 / 4) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hp0 : (Real.sqrt (53 / 4)) ^ (-2 : ℝ) = 4 / 53 := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      norm_num
    have hp1 : (Real.sqrt (29 / 4)) ^ (-2 : ℝ) = 4 / 29 := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hn0, hn1, hp0, hp1]
    norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    ring
  have hq31_eq : (4 * Real.pi) * q (3, 1) =
      -(Real.log (Real.sqrt (53 / 4)) + Real.log (Real.sqrt (29 / 4))) +
        (4 / 53 + 4 / 29) := by
    rw [resQMatrix_testCoarse_entry 3 1, Fin.sum_univ_two, stokesletMatrix_one_entry,
      stokesletMatrix_one_entry]
    have hn0 : ‖twoDiskFineNodes 0 3 - twoDiskMfsSources 1 0‖ = Real.sqrt (53 / 4) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hn1 : ‖twoDiskFineNodes 0 3 - twoDiskMfsSources 1 1‖ = Real.sqrt (29 / 4) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have hp0 : (Real.sqrt (53 / 4)) ^ (-2 : ℝ) = 4 / 53 := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      norm_num
    have hp1 : (Real.sqrt (29 / 4)) ^ (-2 : ℝ) = 4 / 29 := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hn0, hn1, hp0, hp1]
    norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    ring
  have hlog15 : 1 < Real.log (5 / 2) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have hlt : Real.exp 1 < (5 / 2 : ℝ) * (3 / 2) := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  have hlog63_gt : 2 < Real.log (9 / 2) + Real.log (7 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have hexp2 : Real.exp 2 < (9 / 2 : ℝ) * (7 / 2) := by
      have hsq : (Real.exp 1) ^ 2 < (9 / 2 : ℝ) * (7 / 2) := by nlinarith
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  have hlog63_lt : Real.log (9 / 2) + Real.log (7 / 2) < 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have hexp3 : (9 / 2 : ℝ) * (7 / 2) < Real.exp 3 := by
      have hsq : (Real.exp 1) ^ 2 > (2.7 : ℝ) ^ 2 := by nlinarith
      have hcb : (9 / 2 : ℝ) * (7 / 2) < (Real.exp 1) ^ 3 := by nlinarith
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hcb
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp3
  have hlog15_lt : Real.log (5 / 2) + Real.log (3 / 2) < 3 := by
    have h1 : Real.log (5 / 2) ≤ Real.log (9 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (3 / 2) ≤ Real.log (7 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hlog_sqrt_gt : 2 < Real.log (Real.sqrt (53 / 4)) + Real.log (Real.sqrt (29 / 4)) := by
    rw [← Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne'
      (Real.sqrt_pos.mpr (by norm_num)).ne', ← Real.sqrt_mul (by norm_num)]
    have hexp4 : Real.exp 4 < (53 / 4 : ℝ) * (29 / 4) := by
      have h2 : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith
      have h4 : (Real.exp 1) ^ 4 < (53 / 4 : ℝ) * (29 / 4) := by nlinarith
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
    have h2lt : Real.exp 2 < Real.sqrt ((53 / 4 : ℝ) * (29 / 4)) := by
      rw [Real.lt_sqrt (Real.exp_pos 2).le]
      have hsq2 : (Real.exp 2) ^ 2 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) h2lt
  have hlog_sqrt_lt : Real.log (Real.sqrt (53 / 4)) + Real.log (Real.sqrt (29 / 4)) < 3 := by
    have h53 : Real.sqrt (53 / 4) ≤ 9 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    have h29 : Real.sqrt (29 / 4) ≤ 7 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) h53
    have h2 := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) h29
    linarith
  have hneg_lt_m : ∀ m : Fin 4, (4 * Real.pi) * q (m, 1) < -1 := fun m ↦ by
    fin_cases m <;> dsimp
    · rw [hq01]; linarith
    · rw [hq11_eq]; linarith
    · rw [hq21]; linarith
    · rw [hq31_eq]; linarith
  have habs_m1 : ∀ m : Fin 4, |(4 * Real.pi) * q (m, 1)| ≤ 3 := fun m ↦ by
    fin_cases m <;> dsimp
    · rw [hq01, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [hq11_eq, abs_of_neg (by linarith)]; linarith
    · rw [hq21, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [hq31_eq, abs_of_neg (by linarith)]; linarith
  have habs_m0 : ∀ m : Fin 4, |(4 * Real.pi) * q (m, 0)| ≤ 3 := fun m ↦ by
    rw [resQMatrix_testCoarse_entry m 0, Fin.sum_univ_two, stokesletMatrix_one_entry,
      stokesletMatrix_one_entry]
    fin_cases m <;> dsimp
    · norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    · have hn0 : ‖twoDiskFineNodes 0 1 - twoDiskMfsSources 1 0‖ = Real.sqrt (53 / 4) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hn1 : ‖twoDiskFineNodes 0 1 - twoDiskMfsSources 1 1‖ = Real.sqrt (29 / 4) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hp0 : (Real.sqrt (53 / 4)) ^ (-2 : ℝ) = 4 / 53 := by
        rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
        norm_num
      have hp1 : (Real.sqrt (29 / 4)) ^ (-2 : ℝ) = 4 / 29 := by
        rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hn0, hn1, hp0, hp1]
      norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    · norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
    · have hn0 : ‖twoDiskFineNodes 0 3 - twoDiskMfsSources 1 0‖ = Real.sqrt (53 / 4) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hn1 : ‖twoDiskFineNodes 0 3 - twoDiskMfsSources 1 1‖ = Real.sqrt (29 / 4) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [PiLp.sub_apply, twoDiskFineNodes_apply, twoDiskMfsSources_apply,
          twoDiskMfsCenters_apply]
      have hp0 : (Real.sqrt (53 / 4)) ^ (-2 : ℝ) = 4 / 53 := by
        rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
        norm_num
      have hp1 : (Real.sqrt (29 / 4)) ^ (-2 : ℝ) = 4 / 29 := by
        rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hn0, hn1, hp0, hp1]
      norm_num [twoDiskFineNodes_apply, twoDiskMfsSources_apply, twoDiskMfsCenters_apply]
  refine ⟨fun m a ↦ ?_, hneg_lt_m⟩
  fin_cases a
  · exact habs_m0 m
  · exact habs_m1 m

/-- Strict positivity of the `Sum.inl 1` ($y$-force on disk `0`) component of `resEftMatrix`
applied to `0 ⊕ᵥ testCoarseForceStrengths`, separating `resEftMatrix` from `resEftMatrixNoSign`. -/
theorem resEftMatrix_testCoarse_pos_one {tol_f : ℝ} (htol_f : tol_f ≤ 0) :
    0 < (resEftMatrix 1 (twoDiskFineNodes 0) (twoDiskFineNodes 1)
      (twoDiskFineSources 0) (twoDiskMfsCenters 0)
      (twoDiskFineSources 1) (twoDiskMfsCenters 1)
      (twoDiskMfsSources 0) (twoDiskMfsSources 1) tol_f *ᵥ
        Sum.elim (0 : Fin 2 × Fin 2 → ℝ) testCoarseForceStrengths) (Sum.inl 1) := by
  set Xf₁ := twoDiskFineNodes 0
  set Xf₂ := twoDiskFineNodes 1
  set Yf₁ := twoDiskFineSources 0
  set Yf₂ := twoDiskFineSources 1
  set Y₁ := twoDiskMfsSources 0
  set Y₂ := twoDiskMfsSources 1
  set F := resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂
  set M : Matrix FinePairIdx FinePairIdx ℝ := (4 * Real.pi) • F
  set q : Fin 4 × Fin 2 → ℝ := resQMatrix 1 Xf₁ Y₂ *ᵥ testCoarseForceStrengths
  set rhs_base : FinePairIdx → ℝ := -((4 * Real.pi) • Sum.elim q (0 : Fin 4 × Fin 2 → ℝ))
  set beta : FinePairIdx → ℝ :=
    -(F.truncSvdPinv tol_f *ᵥ Sum.elim q (resQMatrix 1 Xf₂ Y₁ *ᵥ (0 : Fin 2 × Fin 2 → ℝ)))
  have hunitF := isUnit_resFMatrix_witness
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hpinvF : F.truncSvdPinv tol_f = F⁻¹ := by
    rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hunitF.pinv_eq_inv]
  have hF_beta : F *ᵥ beta = -(Sum.elim q (0 : Fin 4 × Fin 2 → ℝ)) := by
    dsimp [beta]
    rw [Matrix.mulVec_zero, hpinvF, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hM_beta : M *ᵥ beta = rhs_base := by
    dsimp [rhs_base]
    rw [Matrix.smul_mulVec, hF_beta, smul_neg]
  obtain ⟨hdiag, _, hoff⟩ := resFMatrix_scaled_diag_and_off
  obtain ⟨hq_abs, hq_neg⟩ := cross_rhs_bounds
  have hrhs_sup : sSup (Set.range fun r : FinePairIdx ↦ |rhs_base r|) ≤ 3 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro y ⟨r, rfl⟩
    dsimp [rhs_base]
    rcases r with ⟨m, a⟩ | ⟨m, a⟩
    · simp only [abs_neg, Sum.elim_inl]
      exact hq_abs m a
    · simp
  have hbeta_bound : ∀ c : FinePairIdx, |beta c| ≤ 1 / 140 := fun c ↦ by
    have hbd := strictDiagDom_mulVec_bound (C_diag := 500) (C_off := 45) (by norm_num)
      (fun r ↦ (hdiag r).2.2) hoff hM_beta c
    have h1 : (455 : ℝ) * |beta c| ≤ 3 := by linarith
    linarith
  have hbeta_pos : ∀ m : Fin 4, 0 < beta (Sum.inl (m, 1)) := fun m ↦ by
    set r : FinePairIdx := Sum.inl (m, 1)
    have hrow := congrFun hM_beta r
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      at hrow
    have hoff_abs : |∑ c ∈ Finset.univ.erase r, M r c * beta c| ≤ 45 / 140 := by
      calc |∑ c ∈ Finset.univ.erase r, M r c * beta c|
          ≤ ∑ c ∈ Finset.univ.erase r, |M r c * beta c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c ∈ Finset.univ.erase r, |M r c| * |beta c| := by simp_rw [abs_mul]
        _ ≤ ∑ c ∈ Finset.univ.erase r, |M r c| * (1 / 140) := by
            refine Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hbeta_bound c) (abs_nonneg _)
        _ = (∑ c ∈ Finset.univ.erase r, |M r c|) * (1 / 140) := (Finset.sum_mul _ _ _).symm
        _ ≤ 45 * (1 / 140) := mul_le_mul_of_nonneg_right (hoff r) (by norm_num)
        _ = 45 / 140 := by ring
    have hoff_le : ∑ c ∈ Finset.univ.erase r, M r c * beta c ≤ 45 / 140 :=
      (le_abs_self _).trans hoff_abs
    have hneg_rhs : rhs_base r > 1 := by
      dsimp [rhs_base, r]
      linarith [hq_neg m]
    have hmul_pos : 0 < M r r * beta r := by linarith
    have hdiag_pos : 0 < M r r := by linarith [(hdiag r).1]
    exact (mul_pos_iff_of_pos_left hdiag_pos).mp hmul_pos
  have heq_res : resEftMatrix 1 Xf₁ Xf₂ Yf₁ (twoDiskMfsCenters 0) Yf₂ (twoDiskMfsCenters 1)
      Y₁ Y₂ tol_f *ᵥ Sum.elim (0 : Fin 2 × Fin 2 → ℝ) testCoarseForceStrengths =
      Sum.elim ((rigidBodyMatrix Yf₁ (twoDiskMfsCenters 0))ᵀ *ᵥ (beta ∘ Sum.inl))
        ((rigidBodyMatrix Yf₂ (twoDiskMfsCenters 1))ᵀ *ᵥ (beta ∘ Sum.inr)) :=
    resEftMatrix_mulVec_eq 1 Xf₁ Xf₂ Yf₁ (twoDiskMfsCenters 0) Yf₂ (twoDiskMfsCenters 1)
      Y₁ Y₂ tol_f 0 testCoarseForceStrengths
  rw [heq_res, Sum.elim_inl, rigidBodyMatrix_transpose_mulVec]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  exact Finset.sum_pos (fun m _ ↦ hbeta_pos m) Finset.univ_nonempty

end CrossBodyBounds

end Papers.arxiv_2606_11273

end
