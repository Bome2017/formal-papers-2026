module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gjerrit Meinsma, "Planar Pendulums in
   Complex Coordinates", arXiv:2609.15448, https://arxiv.org/abs/2609.15448. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15448.LinearizationEigenmodes

/-!
# Uniform-Mass Uniform-Length Eigenmode Examples (Example 5.3)

This module formalizes Section 5, Example 5.3 of the paper: the specialization
of the linearization matrix `A = (g / ℓ₁) S⁻¹ S⁻ᵀ diag(Sᵀ 1)` when all masses equal `m₀ > 0`
and all arm lengths equal `ℓ₁ > 0`, and the explicit calculation of `A`, the eigenfrequencies
`ω_k`, and the eigenvectors `v_k` for both the standard double pendulum (`n = 2`) and the
non-standard branched triple pendulum (`n = 3`).

## Main declarations

* `linearizedMatrix_uniform`: `A = (g / ℓ₁) • (S⁻¹ * (Sᵀ)⁻¹ * diagonal (Sᵀ *ᵥ 1))`.
* `doublePendulum_uniform_linearizedMatrix` / `doublePendulum_mode1_eigen` /
  `doublePendulum_mode2_eigen` / `doublePendulum_eigVec_linearIndependent`: explicit `2 × 2`
  eigenanalysis for the standard double pendulum.
* `nonstandardTriple_uniform_linearizedMatrix` / `nonstandardTriple_mode1_eigen` /
  `nonstandardTriple_mode2_eigen` / `nonstandardTriple_mode3_eigen` /
  `nonstandardTriple_eigVec_linearIndependent`: explicit `3 × 3` eigenanalysis for the
  non-standard triple pendulum.

## Source correspondence

* Section 5, Example 5.3 (`\label{ex:dtp}`, lines 763–806).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15448

open Matrix

section UniformSpecialization

variable {n : ℕ}

/-- **Example 5.3 (Uniform mass and length specialization, line 767)**:
when all masses equal `m₀ > 0` and all arm lengths equal `ℓ₁ > 0`,
`A = (g / ℓ₁) S⁻¹ S⁻ᵀ diag(Sᵀ 1)`. -/
theorem linearizedMatrix_uniform {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m₀ ℓ₁ : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (g : ℝ) :
    linearizedMatrix S (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g =
      (g / ℓ₁) • (S⁻¹ * (Sᵀ)⁻¹ * diagonal (Sᵀ *ᵥ 1)) := by
  rw [linearizedMatrix_eq_prod hS (fun _ ↦ hm₀) (fun _ ↦ hℓ₁) g]
  have hℓ_diag :
      diagonal (fun _ : Fin n ↦ ℓ₁⁻¹) = ℓ₁⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hm_diag :
      diagonal (fun _ : Fin n ↦ m₀⁻¹) = m₀⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hSm_diag :
      diagonal (Sᵀ *ᵥ (fun _ : Fin n ↦ m₀)) = m₀ • diagonal (Sᵀ *ᵥ 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
    · simp [hij]
  rw [hℓ_diag, hm_diag, hSm_diag]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp [hm₀.ne', hℓ₁.ne']

end UniformSpecialization

section DoublePendulumExample

/-- Explicit `2 × 2` linearization matrix for the uniform standard double pendulum
(Example 5.3, line 775): `A = (g / ℓ₁) [2 -1; -2 2]`. -/
theorem doublePendulum_uniform_linearizedMatrix
    {m₀ ℓ₁ : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (g : ℝ) :
    linearizedMatrix PendulumTree.doublePendulum.connectivityMatrix
        (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g =
      (g / ℓ₁) • Matrix.of ![![2, -1], ![-2, 2]] := by
  let S := PendulumTree.doublePendulum.connectivityMatrix
  have hS : S = Matrix.of ![![1, 0], ![1, 1]] :=
    PendulumTree.doublePendulum_connectivityMatrix
  have hSinv : S⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS, Matrix.mul_apply, Fin.sum_univ_two]
  have hStinv : (Sᵀ)⁻¹ = Matrix.of ![![1, -1], ![0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS, Matrix.mul_apply, Fin.sum_univ_two]
  rw [linearizedMatrix_uniform PendulumTree.doublePendulum.isUnit_connectivityMatrix hm₀ hℓ₁ g]
  change (g / ℓ₁) • (S⁻¹ * (Sᵀ)⁻¹ * diagonal (Sᵀ *ᵥ 1)) = _
  rw [hSinv, hStinv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hS, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Slow eigenfrequency `ω₁ = √(g / ℓ₁) √(2 - √2)` of the uniform standard double pendulum
(line 778). -/
noncomputable def doublePendulumFreq1 (g ℓ₁ : ℝ) : ℝ :=
  Real.sqrt (g / ℓ₁) * Real.sqrt (2 - Real.sqrt 2)

/-- Fast eigenfrequency `ω₂ = √(g / ℓ₁) √(2 + √2)` of the uniform standard double pendulum
(line 779). -/
noncomputable def doublePendulumFreq2 (g ℓ₁ : ℝ) : ℝ :=
  Real.sqrt (g / ℓ₁) * Real.sqrt (2 + Real.sqrt 2)

/-- Slow eigenvector `v₁ = [1, √2]ᵀ` of the uniform standard double pendulum (line 781). -/
noncomputable def doublePendulumVec1 : Fin 2 → ℝ :=
  ![1, Real.sqrt 2]

/-- Fast eigenvector `v₂ = [1, -√2]ᵀ` of the uniform standard double pendulum (line 782). -/
noncomputable def doublePendulumVec2 : Fin 2 → ℝ :=
  ![1, -Real.sqrt 2]

private lemma two_sub_sqrt_two_pos : 0 < 2 - Real.sqrt 2 := by
  have hsq : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- **Example 5.3 (Double pendulum, slow mode)**: `ω₁ > 0` and `A v₁ = ω₁^2 v₁`. -/
theorem doublePendulum_mode1_eigen {m₀ ℓ₁ g : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    0 < doublePendulumFreq1 g ℓ₁ ∧
      linearizedMatrix PendulumTree.doublePendulum.connectivityMatrix
          (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g *ᵥ doublePendulumVec1 =
        (doublePendulumFreq1 g ℓ₁) ^ 2 • doublePendulumVec1 := by
  have h2m : 0 < 2 - Real.sqrt 2 := two_sub_sqrt_two_pos
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨mul_pos (Real.sqrt_pos.mpr (div_pos hg hℓ₁)) (Real.sqrt_pos.mpr h2m), ?_⟩
  rw [doublePendulum_uniform_linearizedMatrix hm₀ hℓ₁ g, Matrix.smul_mulVec]
  have hfreq_sq :
      (doublePendulumFreq1 g ℓ₁) ^ 2 = (g / ℓ₁) * (2 - Real.sqrt 2) := by
    simp only [doublePendulumFreq1, mul_pow, Real.sq_sqrt (div_pos hg hℓ₁).le,
      Real.sq_sqrt h2m.le]
  rw [hfreq_sq]
  ext i
  fin_cases i
  · have h0 :
        ((g / ℓ₁) • (Matrix.of ![![2, -1], ![-2, 2]] *ᵥ doublePendulumVec1)) 0 =
          ((g / ℓ₁) * (2 - Real.sqrt 2)) * doublePendulumVec1 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, doublePendulumVec1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
      ring
    exact h0
  · have h1 :
        ((g / ℓ₁) • (Matrix.of ![![2, -1], ![-2, 2]] *ᵥ doublePendulumVec1)) 1 =
          ((g / ℓ₁) * (2 - Real.sqrt 2)) * doublePendulumVec1 1 := by
      simp [doublePendulumVec1]
      nlinarith
    exact h1

/-- **Example 5.3 (Double pendulum, fast mode)**: `ω₂ > 0` and `A v₂ = ω₂^2 v₂`. -/
theorem doublePendulum_mode2_eigen {m₀ ℓ₁ g : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    0 < doublePendulumFreq2 g ℓ₁ ∧
      linearizedMatrix PendulumTree.doublePendulum.connectivityMatrix
          (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g *ᵥ doublePendulumVec2 =
        (doublePendulumFreq2 g ℓ₁) ^ 2 • doublePendulumVec2 := by
  have h2p : 0 < 2 + Real.sqrt 2 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨mul_pos (Real.sqrt_pos.mpr (div_pos hg hℓ₁)) (Real.sqrt_pos.mpr h2p), ?_⟩
  rw [doublePendulum_uniform_linearizedMatrix hm₀ hℓ₁ g, Matrix.smul_mulVec]
  have hfreq_sq :
      (doublePendulumFreq2 g ℓ₁) ^ 2 = (g / ℓ₁) * (2 + Real.sqrt 2) := by
    simp only [doublePendulumFreq2, mul_pow, Real.sq_sqrt (div_pos hg hℓ₁).le,
      Real.sq_sqrt h2p.le]
  rw [hfreq_sq]
  ext i
  fin_cases i
  · simp [doublePendulumVec2]
  · have h1 :
        ((g / ℓ₁) • (Matrix.of ![![2, -1], ![-2, 2]] *ᵥ doublePendulumVec2)) 1 =
          ((g / ℓ₁) * (2 + Real.sqrt 2)) * doublePendulumVec2 1 := by
      simp [doublePendulumVec2]
      nlinarith
    exact h1

/-- The two explicit eigenvectors `v₁, v₂` of the standard double pendulum are linearly
independent. -/
theorem doublePendulum_eigVec_linearIndependent :
    LinearIndependent ℝ ![doublePendulumVec1, doublePendulumVec2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 * 1 + c 1 * 1 = 0 := by
    simpa [Fin.sum_univ_two, doublePendulumVec1, doublePendulumVec2] using congrFun hc 0
  have h1 : c 0 * Real.sqrt 2 + c 1 * (-Real.sqrt 2) = 0 := by
    simpa [Fin.sum_univ_two, doublePendulumVec1, doublePendulumVec2] using congrFun hc 1
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hc_sub : (c 0 - c 1) * Real.sqrt 2 = 0 := by linarith
  have hc_eq : c 0 = c 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc_sub).resolve_right hsqrt2_ne)
  intro i
  fin_cases i <;> simp <;> linarith

/-- Explicit verification of Lemma 5.2 for the double pendulum: `1/ω₁^2 + 1/ω₂^2 = 2 ℓ₁ / g`. -/
theorem doublePendulum_sum_inv_sq_freq {ℓ₁ g : ℝ} (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    1 / (doublePendulumFreq1 g ℓ₁) ^ 2 + 1 / (doublePendulumFreq2 g ℓ₁) ^ 2 = 2 * ℓ₁ / g := by
  have h2m : 0 < 2 - Real.sqrt 2 := two_sub_sqrt_two_pos
  have h2p : 0 < 2 + Real.sqrt 2 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [doublePendulumFreq1, doublePendulumFreq2, mul_pow,
    Real.sq_sqrt (div_pos hg hℓ₁).le, Real.sq_sqrt h2m.le, Real.sq_sqrt h2p.le]
  have h1 : 2 - Real.sqrt 2 ≠ 0 := h2m.ne'
  have h2 : 2 + Real.sqrt 2 ≠ 0 := h2p.ne'
  field_simp [hg.ne', hℓ₁.ne', h1, h2]
  nlinarith

end DoublePendulumExample

section NonstandardTripleExample

/-- Explicit `3 × 3` linearization matrix for the uniform non-standard triple pendulum
(Example 5.3, line 793): `A = (g / ℓ₁) [3 -1 -1; -3 2 1; -3 1 2]`. -/
theorem nonstandardTriple_uniform_linearizedMatrix
    {m₀ ℓ₁ : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (g : ℝ) :
    linearizedMatrix PendulumTree.nonstandardTriple.connectivityMatrix
        (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g =
      (g / ℓ₁) • Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] := by
  let S := PendulumTree.nonstandardTriple.connectivityMatrix
  have hS : S = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] :=
    PendulumTree.nonstandardTriple_connectivityMatrix
  have hSinv : S⁻¹ = Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![-1, 0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS, Matrix.mul_apply, Fin.sum_univ_three]
  have hStinv : (Sᵀ)⁻¹ = Matrix.of ![![1, -1, -1], ![0, 1, 0], ![0, 0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hS, Matrix.mul_apply, Fin.sum_univ_three]
  rw [linearizedMatrix_uniform PendulumTree.nonstandardTriple.isUnit_connectivityMatrix hm₀ hℓ₁ g]
  change (g / ℓ₁) • (S⁻¹ * (Sᵀ)⁻¹ * diagonal (Sᵀ *ᵥ 1)) = _
  rw [hSinv, hStinv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hS, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Slow eigenfrequency `ω₁ = √(g / ℓ₁) √(3 - √6)` of the non-standard triple pendulum
(line 796). -/
noncomputable def nonstandardTripleFreq1 (g ℓ₁ : ℝ) : ℝ :=
  Real.sqrt (g / ℓ₁) * Real.sqrt (3 - Real.sqrt 6)

/-- Intermediate eigenfrequency `ω₂ = √(g / ℓ₁) · 1` of the non-standard triple pendulum
(line 796). -/
noncomputable def nonstandardTripleFreq2 (g ℓ₁ : ℝ) : ℝ :=
  Real.sqrt (g / ℓ₁) * 1

/-- Fast eigenfrequency `ω₃ = √(g / ℓ₁) √(3 + √6)` of the non-standard triple pendulum
(line 796). -/
noncomputable def nonstandardTripleFreq3 (g ℓ₁ : ℝ) : ℝ :=
  Real.sqrt (g / ℓ₁) * Real.sqrt (3 + Real.sqrt 6)

/-- Slow eigenvector `v₁ = [1, √(3/2), √(3/2)]ᵀ` of the non-standard triple pendulum
(line 800). -/
noncomputable def nonstandardTripleVec1 : Fin 3 → ℝ :=
  ![1, Real.sqrt (3 / 2), Real.sqrt (3 / 2)]

/-- Intermediate eigenvector `v₂ = [0, 1, -1]ᵀ` of the non-standard triple pendulum
(line 801). -/
def nonstandardTripleVec2 : Fin 3 → ℝ :=
  ![0, 1, -1]

/-- Fast eigenvector `v₃ = [1, -√(3/2), -√(3/2)]ᵀ` of the non-standard triple pendulum
(line 802). -/
noncomputable def nonstandardTripleVec3 : Fin 3 → ℝ :=
  ![1, -Real.sqrt (3 / 2), -Real.sqrt (3 / 2)]

private lemma three_sub_sqrt_six_pos : 0 < 3 - Real.sqrt 6 := by
  have hsq : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma sqrt_six_eq_two_mul_sqrt_three_div_two :
    Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
  have h1 : (6 : ℝ) = 2 ^ 2 * (3 / 2) := by norm_num
  rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **Example 5.3 (Non-standard triple pendulum, slow mode)**: `ω₁ > 0` and `A v₁ = ω₁^2 v₁`. -/
theorem nonstandardTriple_mode1_eigen {m₀ ℓ₁ g : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    0 < nonstandardTripleFreq1 g ℓ₁ ∧
      linearizedMatrix PendulumTree.nonstandardTriple.connectivityMatrix
          (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g *ᵥ nonstandardTripleVec1 =
        (nonstandardTripleFreq1 g ℓ₁) ^ 2 • nonstandardTripleVec1 := by
  have h3m : 0 < 3 - Real.sqrt 6 := three_sub_sqrt_six_pos
  have hsqrt32_sq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h6 := sqrt_six_eq_two_mul_sqrt_three_div_two
  have hgl : 0 < g / ℓ₁ := div_pos hg hℓ₁
  have hid :
      -3 + 3 * Real.sqrt (3 / 2) = (3 - Real.sqrt 6) * Real.sqrt (3 / 2) := by
    nlinarith
  refine ⟨mul_pos (Real.sqrt_pos.mpr hgl) (Real.sqrt_pos.mpr h3m), ?_⟩
  rw [nonstandardTriple_uniform_linearizedMatrix hm₀ hℓ₁ g, Matrix.smul_mulVec]
  have hfreq_sq :
      (nonstandardTripleFreq1 g ℓ₁) ^ 2 = (g / ℓ₁) * (3 - Real.sqrt 6) := by
    simp only [nonstandardTripleFreq1, mul_pow, Real.sq_sqrt hgl.le, Real.sq_sqrt h3m.le]
  rw [hfreq_sq]
  ext i
  fin_cases i
  · have h0 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec1)) 0 =
        ((g / ℓ₁) * (3 - Real.sqrt 6)) * nonstandardTripleVec1 0 := by
      have hid0 : 3 + (-Real.sqrt (3 / 2) + -Real.sqrt (3 / 2)) = 3 - Real.sqrt 6 := by linarith
      simpa [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec1] using Or.inl hid0
    exact h0
  · have h1 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec1)) 1 =
        ((g / ℓ₁) * (3 - Real.sqrt 6)) * nonstandardTripleVec1 1 := by
      simp [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec1]
      linear_combination (g / ℓ₁) * hid
    exact h1
  · have h2 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec1)) 2 =
        ((g / ℓ₁) * (3 - Real.sqrt 6)) * nonstandardTripleVec1 2 := by
      simp [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec1]
      linear_combination (g / ℓ₁) * hid
    exact h2

/-- **Example 5.3 (Non-standard triple pendulum, intermediate mode)**: `ω₂ > 0` and
`A v₂ = ω₂^2 v₂`. -/
theorem nonstandardTriple_mode2_eigen {m₀ ℓ₁ g : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    0 < nonstandardTripleFreq2 g ℓ₁ ∧
      linearizedMatrix PendulumTree.nonstandardTriple.connectivityMatrix
          (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g *ᵥ nonstandardTripleVec2 =
        (nonstandardTripleFreq2 g ℓ₁) ^ 2 • nonstandardTripleVec2 := by
  refine ⟨by simpa [nonstandardTripleFreq2] using Real.sqrt_pos.mpr (div_pos hg hℓ₁), ?_⟩
  rw [nonstandardTriple_uniform_linearizedMatrix hm₀ hℓ₁ g, Matrix.smul_mulVec]
  have hfreq_sq : (nonstandardTripleFreq2 g ℓ₁) ^ 2 = g / ℓ₁ := by
    simp [nonstandardTripleFreq2, Real.sq_sqrt (div_pos hg hℓ₁).le]
  rw [hfreq_sq]
  ext i
  fin_cases i <;>
    simp [nonstandardTripleVec2] <;> ring

/-- **Example 5.3 (Non-standard triple pendulum, fast mode)**: `ω₃ > 0` and `A v₃ = ω₃^2 v₃`. -/
theorem nonstandardTriple_mode3_eigen {m₀ ℓ₁ g : ℝ} (hm₀ : 0 < m₀) (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    0 < nonstandardTripleFreq3 g ℓ₁ ∧
      linearizedMatrix PendulumTree.nonstandardTriple.connectivityMatrix
          (fun _ ↦ m₀) (fun _ ↦ ℓ₁) g *ᵥ nonstandardTripleVec3 =
        (nonstandardTripleFreq3 g ℓ₁) ^ 2 • nonstandardTripleVec3 := by
  have h3p : 0 < 3 + Real.sqrt 6 := by positivity
  have hsqrt32_sq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h6 := sqrt_six_eq_two_mul_sqrt_three_div_two
  have hgl : 0 < g / ℓ₁ := div_pos hg hℓ₁
  have hid :
      -3 - 3 * Real.sqrt (3 / 2) = -((3 + Real.sqrt 6) * Real.sqrt (3 / 2)) := by
    nlinarith
  refine ⟨mul_pos (Real.sqrt_pos.mpr hgl) (Real.sqrt_pos.mpr h3p), ?_⟩
  rw [nonstandardTriple_uniform_linearizedMatrix hm₀ hℓ₁ g, Matrix.smul_mulVec]
  have hfreq_sq :
      (nonstandardTripleFreq3 g ℓ₁) ^ 2 = (g / ℓ₁) * (3 + Real.sqrt 6) := by
    simp only [nonstandardTripleFreq3, mul_pow, Real.sq_sqrt hgl.le, Real.sq_sqrt h3p.le]
  rw [hfreq_sq]
  ext i
  fin_cases i
  · have h0 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec3)) 0 =
        ((g / ℓ₁) * (3 + Real.sqrt 6)) * nonstandardTripleVec3 0 := by
      have hid0 : 3 + (Real.sqrt (3 / 2) + Real.sqrt (3 / 2)) = 3 + Real.sqrt 6 := by linarith
      simpa [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec3] using Or.inl hid0
    exact h0
  · have h1 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec3)) 1 =
        ((g / ℓ₁) * (3 + Real.sqrt 6)) * nonstandardTripleVec3 1 := by
      simp [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec3]
      linear_combination (g / ℓ₁) * hid
    exact h1
  · have h2 :
        ((g / ℓ₁) • (Matrix.of ![![3, -1, -1], ![-3, 2, 1], ![-3, 1, 2]] *ᵥ
          nonstandardTripleVec3)) 2 =
        ((g / ℓ₁) * (3 + Real.sqrt 6)) * nonstandardTripleVec3 2 := by
      simp [-Real.sqrt_div, -Real.sqrt_div', nonstandardTripleVec3]
      linear_combination (g / ℓ₁) * hid
    exact h2

/-- The three explicit eigenvectors `v₁, v₂, v₃` of the non-standard triple pendulum are linearly
independent. -/
theorem nonstandardTriple_eigVec_linearIndependent :
    LinearIndependent ℝ
      ![nonstandardTripleVec1, nonstandardTripleVec2, nonstandardTripleVec3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 + c 2 = 0 := by
    simpa [Fin.sum_univ_three, nonstandardTripleVec1, nonstandardTripleVec2,
      nonstandardTripleVec3] using congrFun hc 0
  have h1 : c 0 * Real.sqrt (3 / 2) + c 1 + -(c 2 * Real.sqrt (3 / 2)) = 0 := by
    simpa [Fin.sum_univ_three, nonstandardTripleVec1, nonstandardTripleVec2,
      nonstandardTripleVec3] using congrFun hc 1
  have h2 : c 0 * Real.sqrt (3 / 2) + -c 1 + -(c 2 * Real.sqrt (3 / 2)) = 0 := by
    simpa [Fin.sum_univ_three, nonstandardTripleVec1, nonstandardTripleVec2,
      nonstandardTripleVec3] using congrFun hc 2
  have hsqrt_ne : Real.sqrt (3 / 2) ≠ 0 := by positivity
  have hc_sub : (c 0 - c 2) * Real.sqrt (3 / 2) = 0 := by linarith
  have hc02 : c 0 = c 2 := sub_eq_zero.mp ((mul_eq_zero.mp hc_sub).resolve_right hsqrt_ne)
  intro i
  fin_cases i <;> simp <;> linarith

/-- Explicit verification of Lemma 5.2 for the non-standard triple pendulum:
`1/ω₁^2 + 1/ω₂^2 + 1/ω₃^2 = 3 ℓ₁ / g`. -/
theorem nonstandardTriple_sum_inv_sq_freq {ℓ₁ g : ℝ} (hℓ₁ : 0 < ℓ₁) (hg : 0 < g) :
    1 / (nonstandardTripleFreq1 g ℓ₁) ^ 2 + 1 / (nonstandardTripleFreq2 g ℓ₁) ^ 2 +
        1 / (nonstandardTripleFreq3 g ℓ₁) ^ 2 = 3 * ℓ₁ / g := by
  have h3m : 0 < 3 - Real.sqrt 6 := three_sub_sqrt_six_pos
  have h3p : 0 < 3 + Real.sqrt 6 := by positivity
  have hsqrt6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [nonstandardTripleFreq1, nonstandardTripleFreq2, nonstandardTripleFreq3, mul_pow,
    Real.sq_sqrt (div_pos hg hℓ₁).le, Real.sq_sqrt h3m.le, Real.sq_sqrt h3p.le]
  have h1 : 3 - Real.sqrt 6 ≠ 0 := h3m.ne'
  have h2 : 3 + Real.sqrt 6 ≠ 0 := h3p.ne'
  field_simp [hg.ne', hℓ₁.ne', h1, h2]
  nlinarith

end NonstandardTripleExample

end Papers.arxiv_2609_15448
