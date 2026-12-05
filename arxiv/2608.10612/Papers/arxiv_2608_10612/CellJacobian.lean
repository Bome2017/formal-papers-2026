module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_10612.Defs
public import Papers.arxiv_2608_10612.PolarBetaBase
public import Papers.arxiv_2608_10612.PolarBetaIntegrals

import Mathlib.LinearAlgebra.Determinant

/-!
# Cell Variables, Jacobian, and Telescoping Velocity Identity

Formalization of Section 5.2 (cell variables, energy budget, and `4 × 4` Jacobian) and the
telescoping velocity identity of Section 5.3 from *Morrey's Derivation of Hydrodynamics from
Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`). Polar-Beta integration
identities are imported and re-exported from `PolarBetaBase` and `PolarBetaIntegrals`.

## Main declarations

* `Papers.«arxiv-2608.10612».centeredVelocity`, `Papers.«arxiv-2608.10612».velPartialSum`,
  `Papers.«arxiv-2608.10612».cellBudget`,
  `Papers.«arxiv-2608.10612».sum_sq_centeredVelocity_eq_budget`: cell-centered velocity variables
  and remaining energy budget `(5.12)`.
* `Papers.«arxiv-2608.10612».cellJacobianMatrix`,
  `Papers.«arxiv-2608.10612».cellJacobianMatrix_det`,
  `Papers.«arxiv-2608.10612».cellConstraintLastFour`,
  `Papers.«arxiv-2608.10612».fderiv_cellConstraintLastFour`,
  `Papers.«arxiv-2608.10612».abs_det_fderiv_cellConstraintLastFour_eq`: exact `4 × 4` constraint
  Jacobian `(5.11)`.
* `Papers.«arxiv-2608.10612».sum_sq_step_identity_vec`,
  `Papers.«arxiv-2608.10612».sum_sq_step_identity`,
  `Papers.«arxiv-2608.10612».sum_sq_telescoping_identity`: telescoping sum-of-squares `(5.15)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - Section 5.2 `(5.8)`–`(5.12)` (lines 1126–1224): `centeredVelocity` through
    `abs_det_fderiv_cellConstraintLastFour_eq`.
  - Section 5.3 `(5.15)` (lines 1246–1301): `sum_sq_telescoping_identity`.

## Formalization notes

* Section 5.2 `(5.10)` (line 1181) places `W_p(x)` inside `∑_{j=1}^{c_p}`, whereas `(5.12)` and
  `(3.0)` place `W_p(x)` once outside the sum (`W` in `cellBudget` and `cellConstraintLastFour`).

See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace Papers.arxiv_2608_10612

/-! ### 1. Cell Variables, Energy Budget, and `4 × 4` Jacobian -/

/-- Centered particle velocity `v_j = u_j - ubar` relative to a cell mean velocity. -/
def centeredVelocity {c : ℕ} (u : Fin c → Space3) (ubar : Space3) (j : Fin c) : Space3 :=
  u j - ubar

@[simp]
theorem centeredVelocity_apply {c : ℕ} (u : Fin c → Space3) (ubar : Space3) (j : Fin c) :
    centeredVelocity u ubar j = u j - ubar := rfl

/-- Partial sum `A_q = ∑_{j < q} v_j` of the first `q` centered velocities in a cell. -/
def velPartialSum {c : ℕ} (v : Fin c → Space3) (q : ℕ) : Space3 :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < q), v j

theorem velPartialSum_def {c : ℕ} (v : Fin c → Space3) (q : ℕ) :
    velPartialSum v q = ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < q), v j := rfl

@[simp]
theorem velPartialSum_zero {c : ℕ} (v : Fin c → Space3) : velPartialSum v 0 = 0 := by
  rw [velPartialSum_def]; simp

theorem velPartialSum_succ {c : ℕ} (v : Fin c → Space3) {q : ℕ} (hq : q < c) :
    velPartialSum v (q + 1) = velPartialSum v q + v ⟨q, hq⟩ := by
  rw [velPartialSum_def, velPartialSum_def]
  have hfilt : (Finset.univ.filter fun j : Fin c ↦ j.1 < q + 1) =
      insert ⟨q, hq⟩ (Finset.univ.filter fun j : Fin c ↦ j.1 < q) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Remaining kinetic energy budget `K_p` in a cell of `c ≥ 2` particles after eliminating the
three momentum components `v_{c-1}` and the first component `v_{c-2}^0`. -/
def cellBudget (c : ℕ) (εp W : ℝ) (v : Fin c → Space3) : ℝ :=
  if hc : 2 ≤ c then 2 * (c : ℝ) * εp - W -
      (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), ‖v j‖ ^ 2) -
      (1 / 2 : ℝ) * ‖velPartialSum v (c - 2)‖ ^ 2 -
      2 * ((v ⟨c - 2, by omega⟩ 1 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 1) ^ 2 +
           (v ⟨c - 2, by omega⟩ 2 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 2) ^ 2)
  else 0

theorem cellBudget_def {c : ℕ} (hc : 2 ≤ c) (εp W : ℝ) (v : Fin c → Space3) :
    cellBudget c εp W v = 2 * (c : ℝ) * εp - W -
      (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), ‖v j‖ ^ 2) -
      (1 / 2 : ℝ) * ‖velPartialSum v (c - 2)‖ ^ 2 -
      2 * ((v ⟨c - 2, by omega⟩ 1 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 1) ^ 2 +
           (v ⟨c - 2, by omega⟩ 2 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 2) ^ 2) := by
  simp only [cellBudget, hc, ↓reduceDIte]

private lemma sum_fin_split_last_two {β : Type*} [AddCommMonoid β] {c : ℕ} (hc : 2 ≤ c)
    (f : Fin c → β) :
    (∑ j : Fin c, f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), f j) +
        f ⟨c - 2, by omega⟩ + f ⟨c - 1, by omega⟩ := by
  have h1 : (Finset.univ : Finset (Fin c)) =
      insert ⟨c - 1, by omega⟩ (insert ⟨c - 2, by omega⟩
        (Finset.univ.filter fun j : Fin c ↦ j.1 < c - 2)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]; omega
  have hnot1 : (⟨c - 1, by omega⟩ : Fin c) ∉
      insert ⟨c - 2, by omega⟩ (Finset.univ.filter fun j : Fin c ↦ j.1 < c - 2) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
  nth_rw 1 [h1]; rw [Finset.sum_insert hnot1, Finset.sum_insert (by simp)]; abel_nf

private lemma norm_sq_space3 (x : Space3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma space3_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Space3) (α : Fin 3) :
    (∑ j ∈ s, f j) α = ∑ j ∈ s, f j α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Eliminating `v_{c-1} = -(A_{c-3} + v_{c-2})` under zero total centered momentum expresses
the residual energy `2 c ε_p - W - ∑ ‖v_j‖²` as `K_p - 2 (v_{c-2}^0 + ½ A_{c-3}^0)²`. -/
theorem sum_sq_centeredVelocity_eq_budget {c : ℕ} (hc : 2 ≤ c) (εp W : ℝ)
    {v : Fin c → Space3} (hsum : ∑ j : Fin c, v j = 0) :
    2 * (c : ℝ) * εp - W - ∑ j : Fin c, ‖v j‖ ^ 2 =
      cellBudget c εp W v -
        2 * (v ⟨c - 2, by omega⟩ 0 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 0) ^ 2 := by
  have hsplit := sum_fin_split_last_two hc (fun j ↦ ‖v j‖ ^ 2)
  have hsum_split := sum_fin_split_last_two hc v
  rw [← velPartialSum_def] at hsum_split
  have hv_last : v ⟨c - 1, by omega⟩ = -(velPartialSum v (c - 2) + v ⟨c - 2, by omega⟩) := by
    rw [hsum_split] at hsum; exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hsum)
  rw [hsplit, hv_last, norm_neg, cellBudget_def hc, norm_sq_space3, norm_sq_space3,
    norm_sq_space3 (velPartialSum v (c - 2))]
  simp only [PiLp.add_apply]; ring

/-- `4 × 4` Jacobian matrix of the cell momentum-energy constraints with respect to the
eliminated coordinates `(v_{c-1}^0, v_{c-1}^1, v_{c-1}^2, v_{c-2}^0)`. -/
def cellJacobianMatrix (w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 ∨ j = 3 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else if i = 2 then (if j = 2 then 1 else 0) else 2 * w j

/-- The determinant of the `4 × 4` cell Jacobian matrix equals `2 (w_3 - w_0)`. -/
theorem cellJacobianMatrix_det (w : Fin 4 → ℝ) : (cellJacobianMatrix w).det = 2 * (w 3 - w 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [cellJacobianMatrix, Matrix.of_apply, Matrix.det_fin_three]
  norm_num [Fin.succAbove]; ring

/-- Cell momentum-and-energy constraint map viewed as a function of the four eliminated velocity
coordinates `w = (v_{c-1}^0, v_{c-1}^1, v_{c-1}^2, v_{c-2}^0)`. -/
def cellConstraintLastFour (c : ℕ) (W : ℝ) (v : Fin c → Space3) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if hc : 2 ≤ c then
    let v' : Fin c → Space3 := fun j ↦
      if j = ⟨c - 1, by omega⟩ then WithLp.toLp 2 (fun | 0 => w 0 | 1 => w 1 | 2 => w 2)
      else if j = ⟨c - 2, by omega⟩ then
        WithLp.toLp 2 (fun | 0 => w 3 | 1 => v ⟨c - 2, by omega⟩ 1 | 2 => v ⟨c - 2, by omega⟩ 2)
      else v j
    fun
      | 0 => ∑ j : Fin c, v' j 0 | 1 => ∑ j : Fin c, v' j 1
      | 2 => ∑ j : Fin c, v' j 2 | 3 => (∑ j : Fin c, ‖v' j‖ ^ 2) + W
  else 0

theorem fderiv_cellConstraintLastFour {c : ℕ} (hc : 2 ≤ c) (W : ℝ)
    (v : Fin c → Space3) (w : Fin 4 → ℝ) :
    fderiv ℝ (cellConstraintLastFour c W v) w =
      (Matrix.toLin' (cellJacobianMatrix w)).toContinuousLinearMap := by
  let A := velPartialSum v (c - 2)
  let c₀ : ℝ := (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), ‖v j‖ ^ 2) +
    v ⟨c - 2, by omega⟩ 1 ^ 2 + v ⟨c - 2, by omega⟩ 2 ^ 2 + W
  have heq : cellConstraintLastFour c W v = fun z : Fin 4 → ℝ ↦
      fun
        | 0 => A 0 + z 3 + z 0 | 1 => A 1 + v ⟨c - 2, by omega⟩ 1 + z 1
        | 2 => A 2 + v ⟨c - 2, by omega⟩ 2 + z 2
        | 3 => c₀ + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    ext z k; dsimp only [cellConstraintLastFour]; simp only [hc, ↓reduceDIte]
    let v' : Fin c → Space3 := fun j ↦
      if j = ⟨c - 1, by omega⟩ then WithLp.toLp 2 (fun | 0 => z 0 | 1 => z 1 | 2 => z 2)
      else if j = ⟨c - 2, by omega⟩ then
        WithLp.toLp 2 (fun | 0 => z 3 | 1 => v ⟨c - 2, by omega⟩ 1 | 2 => v ⟨c - 2, by omega⟩ 2)
      else v j
    have hv'_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), v' j = v j := by
      intro j hj; have := (Finset.mem_filter.mp hj).2
      have h1 : j ≠ ⟨c - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : j ≠ ⟨c - 2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      dsimp only [v']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    have h12 : (⟨c - 2, by omega⟩ : Fin c) ≠ ⟨c - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hsum_v' (α : Fin 3) :
        (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), v' j α) = A α := by
      have hA : A α = ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), v j α := by
        change velPartialSum v (c - 2) α = _; rw [velPartialSum_def, space3_sum_apply]
      exact hA ▸ Finset.sum_congr rfl fun j hj ↦ by rw [hv'_eq j hj]
    fin_cases k <;> dsimp only
    · rw [sum_fin_split_last_two hc (fun j ↦ v' j 0), hsum_v' 0]; simp [v', h12]
    · rw [sum_fin_split_last_two hc (fun j ↦ v' j 1), hsum_v' 1]; simp [v', h12]
    · rw [sum_fin_split_last_two hc (fun j ↦ v' j 2), hsum_v' 2]; simp [v', h12]
    · rw [sum_fin_split_last_two hc (fun j ↦ ‖v' j‖ ^ 2),
        Finset.sum_congr rfl (fun j hj ↦ by rw [hv'_eq j hj]), norm_sq_space3, norm_sq_space3]
      simp only [v', h12, ↓reduceIte, PiLp.toLp_apply, c₀]; ring
  rw [heq]
  have hp : ∀ k : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦
      (fun | 0 => A 0 + z 3 + z 0 | 1 => A 1 + v ⟨c - 2, by omega⟩ 1 + z 1
           | 2 => A 2 + v ⟨c - 2, by omega⟩ 2 + z 2
           | 3 => c₀ + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) k)
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (Matrix.toLin' (cellJacobianMatrix w)).toContinuousLinearMap) w := fun k ↦ by
    let hpr : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ z i)
        (ContinuousLinearMap.proj (R := ℝ) i) w := fun i ↦ hasFDerivAt_apply i w
    fin_cases k
    · convert (((hasFDerivAt_const _ w).add (hpr 3)).add (hpr 0)) using 1
      ext h; simp [cellJacobianMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]; ring
    · convert ((hasFDerivAt_const _ w).add (hpr 1)) using 1
      ext h; simp [cellJacobianMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · convert ((hasFDerivAt_const _ w).add (hpr 2)) using 1
      ext h; simp [cellJacobianMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · convert ((((hasFDerivAt_const _ w).add ((hpr 0).pow 2)).add ((hpr 1).pow 2)).add
          ((hpr 2).pow 2)).add ((hpr 3).pow 2) using 1
      ext h; simp [cellJacobianMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
  have hpi := hasFDerivAt_pi.mpr hp
  have hclm : ContinuousLinearMap.pi (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) k).comp
      (Matrix.toLin' (cellJacobianMatrix w)).toContinuousLinearMap) =
      (Matrix.toLin' (cellJacobianMatrix w)).toContinuousLinearMap := by ext h k; simp
  rw [hclm] at hpi; exact hpi.fderiv

/-- On the momentum-and-energy constraint surface, the absolute Jacobian determinant of the
four eliminated coordinates equals `2^(3/2) * K_p^(1/2)`. -/
theorem abs_det_fderiv_cellConstraintLastFour_eq {c : ℕ} (hc : 2 ≤ c) (εp W : ℝ)
    {v : Fin c → Space3} (hmom : ∑ j : Fin c, v j = 0)
    (hen : (∑ j : Fin c, ‖v j‖ ^ 2) + W = 2 * (c : ℝ) * εp) :
    let w : Fin 4 → ℝ :=
      ![v ⟨c - 1, by omega⟩ 0, v ⟨c - 1, by omega⟩ 1, v ⟨c - 1, by omega⟩ 2,
        v ⟨c - 2, by omega⟩ 0]
    |LinearMap.det (fderiv ℝ (cellConstraintLastFour c W v) w : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))| =
      (2 : ℝ) ^ (3 / 2 : ℝ) * (cellBudget c εp W v) ^ (1 / 2 : ℝ) := by
  intro w; rw [fderiv_cellConstraintLastFour hc W v w]
  change |LinearMap.det (Matrix.toLin' (cellJacobianMatrix w))| = _
  rw [LinearMap.det_toLin', cellJacobianMatrix_det]
  have hsum_split := sum_fin_split_last_two hc v; rw [← velPartialSum_def] at hsum_split
  have hm0 : velPartialSum v (c - 2) 0 + v ⟨c - 2, by omega⟩ 0 + v ⟨c - 1, by omega⟩ 0 = 0 := by
    have := congrArg (fun x : Space3 ↦ x 0) hsum_split
    rw [hmom] at this; simpa [PiLp.add_apply] using this.symm
  have hw0 : w 0 = -(velPartialSum v (c - 2) 0 + w 3) := by dsimp [w]; linarith
  have hbudget : cellBudget c εp W v =
      2 * (w 3 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 0) ^ 2 := by
    have hsb := sum_sq_centeredVelocity_eq_budget hc εp W hmom
    rw [show 2 * (c : ℝ) * εp - W - ∑ j : Fin c, ‖v j‖ ^ 2 = 0 by linarith] at hsb
    dsimp [w]; linarith
  have hbud_nn : 0 ≤ cellBudget c εp W v := by rw [hbudget]; positivity
  have h23 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hhalf : ((cellBudget c εp W v) ^ (1 / 2 : ℝ)) ^ 2 = cellBudget c εp W v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbud_nn]; norm_num
  have hdet_sq : (2 * (w 3 - w 0)) ^ 2 =
      ((2 : ℝ) ^ (3 / 2 : ℝ) * (cellBudget c εp W v) ^ (1 / 2 : ℝ)) ^ 2 := by
    calc (2 * (w 3 - w 0)) ^ 2
        = 8 * (2 * (w 3 + (1 / 2 : ℝ) * velPartialSum v (c - 2) 0) ^ 2) := by rw [hw0]; ring
      _ = _ := by rw [mul_pow, h23, hhalf, hbudget]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hdet_sq |>.trans (abs_of_nonneg (by positivity))

/-! ### 2. Telescoping Velocity Identity -/

/-- Single-step completion-of-squares vector identity on `ℝ³`. -/
theorem sum_sq_step_identity_vec {m : ℝ} (hm0 : m ≠ 0) (hm1 : m - 1 ≠ 0) (A v : Space3) :
    ‖v‖ ^ 2 + (1 / (m - 1)) * ‖A + v‖ ^ 2 =
      (1 / m) * ‖A‖ ^ 2 + (m / (m - 1)) * ‖v + (1 / m) • A‖ ^ 2 := by
  rw [norm_sq_space3, norm_sq_space3, norm_sq_space3, norm_sq_space3]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hm0, hm1]; ring

/-- Single-step telescoping sum-of-squares identity at index `q` (`q + 2 < c`). -/
theorem sum_sq_step_identity {c q : ℕ} (hq : q + 2 < c) (v : Fin c → Space3) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < q + 1), ‖v j‖ ^ 2) +
      (1 / ((c - (q + 1) : ℕ) : ℝ)) * ‖velPartialSum v (q + 1)‖ ^ 2 =
    (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < q), ‖v j‖ ^ 2) +
      (1 / ((c - q : ℕ) : ℝ)) * ‖velPartialSum v q‖ ^ 2 +
      (((c - q : ℕ) : ℝ) / ((c - (q + 1) : ℕ) : ℝ)) *
        ‖v ⟨q, by omega⟩ + (1 / ((c - q : ℕ) : ℝ)) • velPartialSum v q‖ ^ 2 := by
  have hfilt : (Finset.univ.filter fun j : Fin c ↦ j.1 < q + 1) =
      insert ⟨q, by omega⟩ (Finset.univ.filter fun j : Fin c ↦ j.1 < q) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), velPartialSum_succ v (by omega)]
  have hm_sub : ((c - (q + 1) : ℕ) : ℝ) = ((c - q : ℕ) : ℝ) - 1 := by
    rw [show c - (q + 1) = (c - q) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ c - q),
      Nat.cast_one]
  have hm0 : ((c - q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((c - q : ℕ) : ℝ) - 1 ≠ 0 := hm_sub ▸ Nat.cast_ne_zero.mpr (by omega)
  rw [hm_sub]
  linear_combination sum_sq_step_identity_vec hm0 hm1 (velPartialSum v q) (v ⟨q, by omega⟩)

private lemma sum_sq_telescoping_aux (k : ℕ) :
    ∀ {c l : ℕ}, l + 2 + k = c → ∀ v : Fin c → Space3,
      (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), ‖v j‖ ^ 2) +
        (1 / 2 : ℝ) * ‖velPartialSum v (c - 2)‖ ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < l), ‖v j‖ ^ 2) +
        (1 / ((c - l : ℕ) : ℝ)) * ‖velPartialSum v l‖ ^ 2 +
        ∑ q ∈ Finset.univ.filter (fun q : Fin c ↦ l ≤ q.1 ∧ q.1 < c - 2),
          (((c - q.1 : ℕ) : ℝ) / ((c - (q.1 + 1) : ℕ) : ℝ)) *
            ‖v q + (1 / ((c - q.1 : ℕ) : ℝ)) • velPartialSum v q.1‖ ^ 2 := by
  induction k with
  | zero =>
    intro c l h v; have hl_eq : l = c - 2 := by omega
    have hemp : (Finset.univ.filter fun q : Fin c ↦ c - 2 ≤ q.1 ∧ q.1 < c - 2) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hl_eq, hemp, Finset.sum_empty, show c - (c - 2) = 2 by omega]; norm_num
  | succ k ih =>
    intro c l h v
    have hfilt : (Finset.univ.filter fun q : Fin c ↦ l ≤ q.1 ∧ q.1 < c - 2) =
        insert ⟨l, by omega⟩
          (Finset.univ.filter fun q : Fin c ↦ l + 1 ≤ q.1 ∧ q.1 < c - 2) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [ih (c := c) (l := l + 1) (by omega) v, sum_sq_step_identity (c := c) (q := l) (by omega) v,
      hfilt, Finset.sum_insert (by simp)]; dsimp only; ring

/-- Full telescoping sum-of-squares identity from `l` up to `c - 2` (`l + 2 ≤ c`). -/
theorem sum_sq_telescoping_identity {c l : ℕ} (hl : l + 2 ≤ c) (v : Fin c → Space3) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < c - 2), ‖v j‖ ^ 2) +
      (1 / 2 : ℝ) * ‖velPartialSum v (c - 2)‖ ^ 2 =
    (∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.1 < l), ‖v j‖ ^ 2) +
      (1 / ((c - l : ℕ) : ℝ)) * ‖velPartialSum v l‖ ^ 2 +
      ∑ q ∈ Finset.univ.filter (fun q : Fin c ↦ l ≤ q.1 ∧ q.1 < c - 2),
        (((c - q.1 : ℕ) : ℝ) / ((c - (q.1 + 1) : ℕ) : ℝ)) *
          ‖v q + (1 / ((c - q.1 : ℕ) : ℝ)) • velPartialSum v q.1‖ ^ 2 :=
  sum_sq_telescoping_aux (c - 2 - l) (by omega) v

end Papers.arxiv_2608_10612
