module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhibrata Mukhopadhyay, Sajid Ahmed,
   Mohamed-Slim Alouini, "MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing
   and Communication", arXiv:2606.11351 (v1), https://arxiv.org/abs/2606.11351v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Papers.arxiv_2606_11351.McCormickAlgorithm

/-!
# Intended-Domain Non-Vacuity Witnesses and Compiled-Source Discrepancies Analysis

This module provides a complete non-degenerate `3 × 3` 3-symbol intended-domain constellation
witness for the sequential MJSAC algorithm, together with formal counterexamples on positive
definite covariance matrices and repaired theorems for four mathematical discrepancies in Sections
II, III, and IV and Algorithm 1 of Mukhopadhyay, Ahmed, and Alouini, *MJSAC: McCormick
Relaxation-based Waveform Design for Joint Sensing and Communication* (`arXiv:2606.11351v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `witnessR₀`, `witnessMat`, `witnessIterate`, `witnessSqrtMat`: explicit strictly positive definite
  unit-trace reference covariance matrix on `Fin 3`, its one-parameter beampattern-invariant
  spectrahedron, the exact sequential McCormick iterates, and the exact closed-form symmetric
  positive semidefinite square roots achieving pairwise distinct constellation symbols, unit
  transmit power, identical radar beampatterns, and unique ML detection
  (`exists_nondegenerate_mjsacConstellation_fin_three`).
* `erratum1_algo1_last_symbol_disproof`, `erratum1_algo1_last_symbol_repaired`: counterexample and
  repair for setting `S_L = R` rather than `S_L = R^{1/2}` in Algorithm 1 and Section III.
* `erratum2_mccormick_unit_box_disproof`, `erratum2_mccormick_unit_box_repaired`: counterexample
  and repair for configuring the McCormick bounds as `α = 1, β = 1` in Section IV.
* `erratum3_mccormick_w_box_disproof`, `erratum3_mccormick_z_box_repaired`: counterexample and
  repair for imposing the box constraint `α ≤ w(i) ≤ β` on the lifted variable `w(i)` rather than
  `α ≤ Z_k(p,q) ≤ β` in Eq. (10c).
* `erratum4_symbol_covariance_disproof`, `erratum4_symbol_covariance_repaired`: counterexample and
  repair for claiming `(Φ * S_i)ᵀ * (Φ * S_i) = R` for every `i` rather than `(Φ * S_i)ᵀ *
  (Φ * S_i) = R_i` with shared beampattern in Section II.

## Source correspondence

* Section II, Section III, Algorithm 1, Eq. (10c), and Section IV of `arXiv:2606.11351v1`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11351

open PaperLib
open scoped Matrix MatrixOrder

section Helpers

private lemma sum_fin3 (f : Fin 3 → ℝ) : (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

private lemma dotProduct_fin3 (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [dotProduct, Fin.sum_univ_three]

private lemma dotProduct_fin2 (x y : Fin 2 → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 := by
  rw [dotProduct, Fin.sum_univ_two]

private lemma beampattern_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) :
    beampattern (c • A) θ = c * beampattern A θ := by
  simp only [beampattern_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

end Helpers

/-! ### Non-Degenerate `N = 3, L = 3` Intended-Domain MJSAC Witness -/

/-- Strictly positive definite unit-trace `3 × 3` reference covariance matrix `witnessR₀` for the
intended-domain MJSAC constellation witness. -/
noncomputable def witnessR₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, 1 / 12, 0], ![1 / 12, 1 / 3, -1 / 12], ![0, -1 / 12, 1 / 3]]

@[simp, grind =]
theorem witnessR₀_apply (i j : Fin 3) :
    witnessR₀ i j =
      (![![(1 / 3 : ℝ), 1 / 12, 0], ![1 / 12, 1 / 3, -1 / 12], ![0, -1 / 12, 1 / 3]]) i j :=
  rfl

/-- `witnessR₀` is symmetric. -/
theorem witnessR₀_isSymm : witnessR₀.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `witnessR₀` is strictly positive definite. -/
theorem witnessR₀_posDef : witnessR₀.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr witnessR₀_isSymm) fun x hx ↦ ?_
  have hquad :
      star x ⬝ᵥ witnessR₀.mulVec x =
        (1 / 4 : ℝ) * x 0 ^ 2 + (1 / 12 : ℝ) * (x 0 + x 1) ^ 2 +
          (1 / 6 : ℝ) * x 1 ^ 2 + (1 / 12 : ℝ) * (x 1 - x 2) ^ 2 +
          (1 / 4 : ℝ) * x 2 ^ 2 := by
    rw [star_trivial, dotProduct_fin3]
    simp only [Matrix.mulVec, dotProduct_fin3, witnessR₀_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hx
    ext i
    fin_cases i <;> simp [h0]
  rcases hne with h0 | h1 | h2 <;> positivity

/-- `witnessR₀` is positive semidefinite and has unit trace. -/
theorem witnessR₀_posSemidef_and_trace :
    witnessR₀.PosSemidef ∧ witnessR₀.trace = 1 := by
  refine ⟨witnessR₀_posDef.posSemidef, ?_⟩
  rw [Matrix.trace, sum_fin3]
  norm_num

/-- One-parameter family `witnessMat t` spanning `beampatternSpectrahedron witnessR₀`. -/
noncomputable def witnessMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, t, 0], ![t, 1 / 3, -t], ![0, -t, 1 / 3]]

@[simp, grind =]
theorem witnessMat_apply (t : ℝ) (i j : Fin 3) :
    witnessMat t i j =
      (![![(1 / 3 : ℝ), t, 0], ![t, 1 / 3, -t], ![0, -t, 1 / 3]]) i j :=
  rfl

/-- Exact characterization of `beampatternSpectrahedron witnessR₀`: a `3 × 3` matrix belongs to
`beampatternSpectrahedron witnessR₀` if and only if it equals `witnessMat t` with `t ^ 2 ≤ 1 / 18`.
-/
theorem mem_beampatternSpectrahedron_witnessR₀_iff (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    Z ∈ beampatternSpectrahedron witnessR₀ ↔ ∃ t : ℝ, t ^ 2 ≤ 1 / 18 ∧ Z = witnessMat t := by
  constructor
  · intro hZ
    have hsymm : Z.IsSymm := isSymm_of_mem_beampatternSpectrahedron hZ
    have h00 : Z 0 0 = 1 / 3 := by simpa using hZ.2.1 0
    have h11 : Z 1 1 = 1 / 3 := by simpa using hZ.2.1 1
    have h22 : Z 2 2 = 1 / 3 := by simpa using hZ.2.1 2
    have h10 : Z 1 0 = Z 0 1 := hsymm.apply 0 1
    have h20 : Z 2 0 = Z 0 2 := hsymm.apply 0 2
    have h21 : Z 2 1 = Z 1 2 := hsymm.apply 1 2
    have hsub1 : (subdiagMatrix 3 1 * Z).trace = (subdiagMatrix 3 1 * witnessR₀).trace :=
      hZ.2.2 1
    have hsub2 : (subdiagMatrix 3 2 * Z).trace = (subdiagMatrix 3 2 * witnessR₀).trace :=
      hZ.2.2 2
    rw [trace_subdiagMatrix_mul, trace_subdiagMatrix_mul] at hsub1 hsub2
    have hsub1' : Z 0 1 + Z 1 2 = 12⁻¹ + -1 / 12 := by simpa using hsub1
    have hsub2' : Z 0 2 = 0 := by simpa using hsub2
    have h02 : Z 0 2 = 0 := hsub2'
    have h12 : Z 1 2 = -Z 0 1 := by linarith
    have hZeq : Z = witnessMat (Z 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h02, h20, h12, h21]
    refine ⟨Z 0 1, ?_, hZeq⟩
    let v : Fin 3 → ℝ := ![3 * Z 0 1, -1, -3 * Z 0 1]
    have hv : 0 ≤ star v ⬝ᵥ Z.mulVec v := hZ.1.dotProduct_mulVec_nonneg v
    have hquad : star v ⬝ᵥ Z.mulVec v = 1 / 3 - 6 * (Z 0 1) ^ 2 := by
      rw [star_trivial, dotProduct_fin3]
      simp only [Matrix.mulVec, dotProduct_fin3, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h00, h11, h22, h10, h02, h20, h12, h21]
      ring
    linarith
  · rintro ⟨t, ht, rfl⟩
    have hsymm : (witnessMat t).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hpsd : (witnessMat t).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
      have hquad :
          star x ⬝ᵥ (witnessMat t).mulVec x =
            (1 / 3 : ℝ) * (x 0 + 3 * t * x 1) ^ 2 +
              (1 / 3 : ℝ) * (x 2 - 3 * t * x 1) ^ 2 +
              ((1 / 3 : ℝ) - 6 * t ^ 2) * x 1 ^ 2 := by
        rw [star_trivial, dotProduct_fin3]
        simp only [Matrix.mulVec, dotProduct_fin3, witnessMat_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hnonneg : 0 ≤ (1 / 3 : ℝ) - 6 * t ^ 2 := by linarith
      rw [hquad]
      positivity
    refine ⟨hpsd, fun p ↦ ?_, fun m ↦ ?_⟩
    · fin_cases p <;> simp
    · rw [trace_subdiagMatrix_mul, trace_subdiagMatrix_mul]
      fin_cases m <;> dsimp only
      · simp [Fin.sum_univ_three, witnessMat_apply, witnessR₀_apply]
      · rw [Fin.sum_univ_two]
        simp [witnessMat_apply]
        ring
      · rw [Fin.sum_univ_one]
        simp [witnessMat_apply]

private noncomputable def witnessStep : ℝ := 1 / (3 * Real.sqrt 2)

private lemma witnessStep_pos : 0 < witnessStep := by
  unfold witnessStep
  positivity

private lemma witnessStep_sq : witnessStep ^ 2 = (1 / 18 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    witnessStep ^ 2 = 1 / (9 * Real.sqrt 2 ^ 2) := by
      unfold witnessStep
      ring
    _ = 1 / 18 := by
      rw [hsq]
      norm_num

private lemma witnessStep_gt_twelfth : (1 / 12 : ℝ) < witnessStep := by
  unfold witnessStep
  have hsqrt_lt : Real.sqrt 2 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3s_pos : 0 < 3 * Real.sqrt 2 := by positivity
  exact div_lt_div_of_pos_left (by norm_num) h3s_pos (by linarith)

private lemma inSquareMcCormick_third {x : ℝ} (hx₁ : -1 / 3 ≤ x) (hx₂ : x ≤ 1 / 3) :
    Optimization.InSquareMcCormick (-1 / 3 : ℝ) (1 / 3 : ℝ) x (1 / 9 : ℝ) := by
  simp only [Optimization.inSquareMcCormick_iff, Optimization.mccormickSqLower_apply,
    Optimization.mccormickSqUpper_apply]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma witnessMat_entry_mem_Icc {t : ℝ} (ht : t ^ 2 ≤ 1 / 18) (i j : Fin 3) :
    -1 / 3 ≤ witnessMat t i j ∧ witnessMat t i j ≤ 1 / 3 := by
  have hlt : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by linarith
  have habs : |t| ≤ 1 / 3 := by simpa using sq_le_sq.mp hlt
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp habs
  constructor <;> (fin_cases i <;> fin_cases j <;> simp [witnessMat] <;> linarith)

private lemma witnessMat_inSquareMcCormick {t : ℝ} (ht : t ^ 2 ≤ 1 / 18) (i j : Fin 3) :
    Optimization.InSquareMcCormick (-1 / 3 : ℝ) (1 / 3 : ℝ)
      (witnessMat t i j) (1 / 9 : ℝ) :=
  inSquareMcCormick_third
    (witnessMat_entry_mem_Icc ht i j).1 (witnessMat_entry_mem_Icc ht i j).2

/-- Closed-form symmetric positive semidefinite square root `witnessSqrtMat t` of `witnessMat t`
for `t ^ 2 ≤ 1 / 18`. -/
noncomputable def witnessSqrtMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := 1 / (2 * Real.sqrt 3)
  let p := Real.sqrt (1 / 3 + Real.sqrt 2 * t)
  let q := Real.sqrt (1 / 3 - Real.sqrt 2 * t)
  let a := (p + q) / 4
  let b := (p - q) / (2 * Real.sqrt 2)
  Matrix.of ![![c + a, b, c - a], ![b, 2 * a, -b], ![c - a, -b, c + a]]

@[simp, grind =]
theorem witnessSqrtMat_apply (t : ℝ) (i j : Fin 3) :
    witnessSqrtMat t i j =
      (let c := 1 / (2 * Real.sqrt 3)
      let p := Real.sqrt (1 / 3 + Real.sqrt 2 * t)
      let q := Real.sqrt (1 / 3 - Real.sqrt 2 * t)
      let a := (p + q) / 4
      let b := (p - q) / (2 * Real.sqrt 2)
      (![![c + a, b, c - a], ![b, 2 * a, -b], ![c - a, -b, c + a]]) i j) :=
  rfl

private lemma witnessSqrtMat_radicands_nonneg {t : ℝ} (ht : t ^ 2 ≤ 1 / 18) :
    0 ≤ 1 / 3 + Real.sqrt 2 * t ∧ 0 ≤ 1 / 3 - Real.sqrt 2 * t := by
  have h2t : (Real.sqrt 2 * t) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    calc
      (Real.sqrt 2 * t) ^ 2 = Real.sqrt 2 ^ 2 * t ^ 2 := by ring
      _ = 2 * t ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ (1 / 3 : ℝ) ^ 2 := by linarith
  have habs : |Real.sqrt 2 * t| ≤ 1 / 3 := by
    simpa using sq_le_sq.mp h2t
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

private lemma witnessSqrtMat_mul_self {t : ℝ} (ht : t ^ 2 ≤ 1 / 18) :
    witnessSqrtMat t * witnessSqrtMat t = witnessMat t := by
  obtain ⟨hp_nonneg, hq_nonneg⟩ := witnessSqrtMat_radicands_nonneg ht
  set c : ℝ := 1 / (2 * Real.sqrt 3)
  set p : ℝ := Real.sqrt (1 / 3 + Real.sqrt 2 * t)
  set q : ℝ := Real.sqrt (1 / 3 - Real.sqrt 2 * t)
  have hc2 : c ^ 2 = 1 / 12 := by
    calc
      c ^ 2 = 1 / (4 * Real.sqrt 3 ^ 2) := by
        dsimp [c]
        ring
      _ = 1 / 12 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
  have hp2 : p ^ 2 = 1 / 3 + Real.sqrt 2 * t := Real.sq_sqrt hp_nonneg
  have hq2 : q ^ 2 = 1 / 3 - Real.sqrt 2 * t := Real.sq_sqrt hq_nonneg
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad_pq : 2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2 = 1 / 6 := by
    calc
      2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2
        = ((p + q) ^ 2 * Real.sqrt 2 ^ 2 + (p - q) ^ 2 * 2) / (8 * Real.sqrt 2 ^ 2) := by
          have h2ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp
          ring
      _ = (p ^ 2 + q ^ 2) / 4 := by
          rw [hs2]
          ring
      _ = 1 / 6 := by
          rw [hp2, hq2]
          ring
  have hcross_pq : 4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2)) = t := by
    calc
      4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2))
        = (p ^ 2 - q ^ 2) / (2 * Real.sqrt 2) := by
          have h2ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp
          ring
      _ = (2 * Real.sqrt 2 * t) / (2 * Real.sqrt 2) := by
          rw [hp2, hq2]
          ring
      _ = t := by
          have h2ne : 2 * Real.sqrt 2 ≠ 0 := by positivity
          exact mul_div_cancel_left₀ t h2ne
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [witnessMat_apply, witnessSqrtMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  · calc
      (c + (p + q) / 4) * (c + (p + q) / 4) +
          ((p - q) / (2 * Real.sqrt 2)) * ((p - q) / (2 * Real.sqrt 2)) +
          (c - (p + q) / 4) * (c - (p + q) / 4)
        = 2 * c ^ 2 + (2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2) := by ring
      _ = 1 / 3 := by
          rw [hc2, hquad_pq]
          norm_num
  · calc
      (c + (p + q) / 4) * ((p - q) / (2 * Real.sqrt 2)) +
          ((p - q) / (2 * Real.sqrt 2)) * (2 * ((p + q) / 4)) +
          (c - (p + q) / 4) * (-((p - q) / (2 * Real.sqrt 2)))
        = 4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2)) := by ring
      _ = t := hcross_pq
  · calc
      (c + (p + q) / 4) * (c - (p + q) / 4) +
          ((p - q) / (2 * Real.sqrt 2)) * (-((p - q) / (2 * Real.sqrt 2))) +
          (c - (p + q) / 4) * (c + (p + q) / 4)
        = 2 * c ^ 2 - (2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2) := by ring
      _ = 0 := by
          rw [hc2, hquad_pq]
          norm_num
  · calc
      ((p - q) / (2 * Real.sqrt 2)) * (c + (p + q) / 4) +
          (2 * ((p + q) / 4)) * ((p - q) / (2 * Real.sqrt 2)) +
          (-((p - q) / (2 * Real.sqrt 2))) * (c - (p + q) / 4)
        = 4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2)) := by ring
      _ = t := hcross_pq
  · calc
      ((p - q) / (2 * Real.sqrt 2)) * ((p - q) / (2 * Real.sqrt 2)) +
          (2 * ((p + q) / 4)) * (2 * ((p + q) / 4)) +
          (-((p - q) / (2 * Real.sqrt 2))) * (-((p - q) / (2 * Real.sqrt 2)))
        = 2 * (2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2) := by ring
      _ = 1 / 3 := by
          rw [hquad_pq]
          norm_num
  · calc
      ((p - q) / (2 * Real.sqrt 2)) * (c - (p + q) / 4) +
          (2 * ((p + q) / 4)) * (-((p - q) / (2 * Real.sqrt 2))) +
          (-((p - q) / (2 * Real.sqrt 2))) * (c + (p + q) / 4)
        = -(4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2))) := by ring
      _ = -t := by rw [hcross_pq]
  · calc
      (c - (p + q) / 4) * (c + (p + q) / 4) +
          (-((p - q) / (2 * Real.sqrt 2))) * ((p - q) / (2 * Real.sqrt 2)) +
          (c + (p + q) / 4) * (c - (p + q) / 4)
        = 2 * c ^ 2 - (2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2) := by ring
      _ = 0 := by
          rw [hc2, hquad_pq]
          norm_num
  · calc
      (c - (p + q) / 4) * ((p - q) / (2 * Real.sqrt 2)) +
          (-((p - q) / (2 * Real.sqrt 2))) * (2 * ((p + q) / 4)) +
          (c + (p + q) / 4) * (-((p - q) / (2 * Real.sqrt 2)))
        = -(4 * ((p + q) / 4) * ((p - q) / (2 * Real.sqrt 2))) := by ring
      _ = -t := by rw [hcross_pq]
  · calc
      (c - (p + q) / 4) * (c - (p + q) / 4) +
          (-((p - q) / (2 * Real.sqrt 2))) * (-((p - q) / (2 * Real.sqrt 2))) +
          (c + (p + q) / 4) * (c + (p + q) / 4)
        = 2 * c ^ 2 + (2 * ((p + q) / 4) ^ 2 + ((p - q) / (2 * Real.sqrt 2)) ^ 2) := by ring
      _ = 1 / 3 := by
          rw [hc2, hquad_pq]
          norm_num

private lemma witnessSqrtMat_posSemidef (t : ℝ) :
    (witnessSqrtMat t).PosSemidef := by
  have hsymm : (witnessSqrtMat t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  have hc_nonneg : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 3) := by positivity
  have hp_nonneg : (0 : ℝ) ≤ Real.sqrt (1 / 3 + Real.sqrt 2 * t) := Real.sqrt_nonneg _
  have hq_nonneg : (0 : ℝ) ≤ Real.sqrt (1 / 3 - Real.sqrt 2 * t) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad :
      star x ⬝ᵥ (witnessSqrtMat t).mulVec x =
        (1 / (2 * Real.sqrt 3)) * (x 0 + x 2) ^ 2 +
          (Real.sqrt (1 / 3 + Real.sqrt 2 * t) / 2) *
            ((x 0 - x 2) / Real.sqrt 2 + x 1) ^ 2 +
          (Real.sqrt (1 / 3 - Real.sqrt 2 * t) / 2) *
            ((x 0 - x 2) / Real.sqrt 2 - x 1) ^ 2 := by
    rw [star_trivial, dotProduct_fin3]
    simp only [Matrix.mulVec, dotProduct_fin3, witnessSqrtMat_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hquad]
  positivity

private lemma cfcSqrt_witnessMat {t : ℝ} (ht : t ^ 2 ≤ 1 / 18) :
    CFC.sqrt (witnessMat t) = witnessSqrtMat t := by
  have hsq : witnessSqrtMat t ^ 2 = witnessMat t := by
    rw [sq]
    exact witnessSqrtMat_mul_self ht
  have hnonneg : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ witnessSqrtMat t :=
    (witnessSqrtMat_posSemidef t).nonneg
  rw [← hsq]
  exact CFC.sqrt_sq (witnessSqrtMat t) hnonneg

private lemma witnessSqrtMat_zero_one_strictMono {t₁ t₂ : ℝ}
    (ht₁ : t₁ ^ 2 ≤ 1 / 18) (ht₂ : t₂ ^ 2 ≤ 1 / 18) (hlt : t₁ < t₂) :
    witnessSqrtMat t₁ 0 1 < witnessSqrtMat t₂ 0 1 := by
  obtain ⟨hp₁, hq₁⟩ := witnessSqrtMat_radicands_nonneg ht₁
  obtain ⟨hp₂, hq₂⟩ := witnessSqrtMat_radicands_nonneg ht₂
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hadd : 1 / 3 + Real.sqrt 2 * t₁ < 1 / 3 + Real.sqrt 2 * t₂ := by nlinarith
  have hsub : 1 / 3 - Real.sqrt 2 * t₂ < 1 / 3 - Real.sqrt 2 * t₁ := by nlinarith
  have hp_lt :
      Real.sqrt (1 / 3 + Real.sqrt 2 * t₁) < Real.sqrt (1 / 3 + Real.sqrt 2 * t₂) :=
    Real.sqrt_lt_sqrt hp₁ hadd
  have hq_lt :
      Real.sqrt (1 / 3 - Real.sqrt 2 * t₂) < Real.sqrt (1 / 3 - Real.sqrt 2 * t₁) :=
    Real.sqrt_lt_sqrt hq₂ hsub
  simp only [witnessSqrtMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Explicit sequential McCormick iterate family for `N = 3, L = 3` on `witnessR₀` with box
bounds `[-1 / 3, 1 / 3]`, given by `witnessMat (-1 / (3 * √2))` and `witnessMat (1 / (3 * √2))`.
-/
noncomputable def witnessIterate (k : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k.1 = 0 then witnessMat (-1 / (3 * Real.sqrt 2)) else witnessMat (1 / (3 * Real.sqrt 2))

private lemma witnessIterate_zero :
    witnessIterate ⟨0, by omega⟩ = witnessMat (-witnessStep) := by
  simp [witnessIterate, witnessStep, neg_div]

private lemma witnessIterate_one :
    witnessIterate ⟨1, by omega⟩ = witnessMat witnessStep := by
  unfold witnessStep
  simp [witnessIterate]

/-- Exact global McCormick optimality certificate: `witnessIterate` satisfies
`IsMJSACIterates witnessR₀ (-1 / 3) (1 / 3) 3 witnessIterate`. -/
theorem isMJSACIterates_witnessIterate :
    IsMJSACIterates witnessR₀ (-1 / 3) (1 / 3) 3 witnessIterate := by
  intro k
  let W₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 / 9 : ℝ)
  have hW₀_sum : (∑ i : Fin 3, ∑ j : Fin 3, W₀ i j) = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, W₀, Matrix.of_apply]
    norm_num
  have hW_le : ∀ {Z : Matrix (Fin 3) (Fin 3) ℝ} {W : Matrix (Fin 3) (Fin 3) ℝ},
      (Z, W) ∈ mjsacMcCormickFeasible witnessR₀ (-1 / 3) (1 / 3) →
      (∑ i : Fin 3, ∑ j : Fin 3, W i j) ≤ 1 := by
    intro Z W hZW
    have hle : ∀ i j : Fin 3, W i j ≤ (1 / 9 : ℝ) := by
      intro i j
      have h3 := ((Optimization.inSquareMcCormick_iff _ _ _ _).mp (hZW.2 i j)).2.2
      rw [Optimization.mccormickSqUpper_def] at h3
      linarith
    calc
      (∑ i : Fin 3, ∑ j : Fin 3, W i j)
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (1 / 9 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
      _ = 1 := by
            rw [Fin.sum_univ_three]
            simp_rw [Fin.sum_univ_three]
            norm_num
  have ht0_sq : (-witnessStep) ^ 2 ≤ 1 / 18 := by
    have hsq : (-witnessStep) ^ 2 = witnessStep ^ 2 := by ring
    rw [hsq, witnessStep_sq]
  have ht1_sq : witnessStep ^ 2 ≤ 1 / 18 := by
    rw [witnessStep_sq]
  fin_cases k
  · refine ⟨W₀, ⟨(mem_beampatternSpectrahedron_witnessR₀_iff _).mpr
      ⟨-witnessStep, ht0_sq, witnessIterate_zero⟩, ?_⟩, ?_⟩
    · intro i j
      rw [witnessIterate_zero]
      exact witnessMat_inSquareMcCormick ht0_sq i j
    · intro q hq
      let prev₀ : Fin 0 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun r ↦ witnessIterate ⟨r.1, Nat.lt_trans r.2 (by omega)⟩
      change mjsacMcCormickObjective 1 witnessR₀ prev₀ q ≤
        mjsacMcCormickObjective 1 witnessR₀ prev₀ (witnessIterate ⟨0, by omega⟩, W₀)
      obtain ⟨t, ht, hq1⟩ := (mem_beampatternSpectrahedron_witnessR₀_iff q.1).mp hq.1
      have ht_lb : -witnessStep ≤ t := by
        have hlt : t ^ 2 ≤ witnessStep ^ 2 := by
          rw [witnessStep_sq]
          exact ht
        have habs : |t| ≤ |witnessStep| := sq_le_sq.mp hlt
        rw [abs_of_nonneg witnessStep_pos.le] at habs
        linarith [(abs_le.mp habs).1]
      have hW := hW_le hq
      have hzero : ∀ g : Fin 0 → ℝ, (∑ r : Fin 0, g r) = 0 := fun g ↦ by
        rw [Finset.univ_eq_empty, Finset.sum_empty]
      have hcross_q :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (witnessR₀ i j + ∑ r : Fin 0, prev₀ r i j) * q.1 i j) =
            1 / 3 + (1 / 3 : ℝ) * t := by
        rw [hq1, Fin.sum_univ_three]
        simp_rw [hzero]
        simp only [Fin.sum_univ_three, add_zero, witnessR₀_apply,
          witnessMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hcross_opt :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (witnessR₀ i j + ∑ r : Fin 0, prev₀ r i j) *
              witnessIterate ⟨0, by omega⟩ i j) =
            1 / 3 + (1 / 3 : ℝ) * (-witnessStep) := by
        rw [witnessIterate_zero, Fin.sum_univ_three]
        simp_rw [hzero]
        simp only [Fin.sum_univ_three, add_zero, witnessR₀_apply,
          witnessMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [mjsacMcCormickObjective_def, mjsacMcCormickObjective_def]
      dsimp only
      rw [hW₀_sum, hcross_q, hcross_opt]
      norm_num
      linarith
  · refine ⟨W₀, ⟨(mem_beampatternSpectrahedron_witnessR₀_iff _).mpr
      ⟨witnessStep, ht1_sq, witnessIterate_one⟩, ?_⟩, ?_⟩
    · intro i j
      rw [witnessIterate_one]
      exact witnessMat_inSquareMcCormick ht1_sq i j
    · intro q hq
      change mjsacMcCormickObjective 2 witnessR₀
        (fun r : Fin 1 ↦ witnessIterate ⟨r.1, Nat.lt_trans r.2 (by omega)⟩) q ≤
        mjsacMcCormickObjective 2 witnessR₀
          (fun r : Fin 1 ↦ witnessIterate ⟨r.1, Nat.lt_trans r.2 (by omega)⟩)
          (witnessIterate ⟨1, by omega⟩, W₀)
      obtain ⟨t, ht, hq1⟩ := (mem_beampatternSpectrahedron_witnessR₀_iff q.1).mp hq.1
      have ht_ub : t ≤ witnessStep := by
        have hlt : t ^ 2 ≤ witnessStep ^ 2 := by
          rw [witnessStep_sq]
          exact ht
        have habs : |t| ≤ |witnessStep| := sq_le_sq.mp hlt
        rw [abs_of_nonneg witnessStep_pos.le] at habs
        exact (abs_le.mp habs).2
      have hcoeff_neg : (1 / 12 : ℝ) + (-witnessStep) < 0 := by
        linarith [witnessStep_gt_twelfth]
      have hW := hW_le hq
      have hcross_q :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (witnessR₀ i j +
              ∑ r : Fin 1, witnessIterate ⟨r.1, Nat.lt_trans r.2 (by omega)⟩ i j) * q.1 i j) =
            2 / 3 + 4 * ((1 / 12 : ℝ) + (-witnessStep)) * t := by
        rw [hq1, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, Fin.sum_univ_one]
        change (witnessR₀ 0 0 + witnessIterate ⟨0, by omega⟩ 0 0) * witnessMat t 0 0 +
            (witnessR₀ 0 1 + witnessIterate ⟨0, by omega⟩ 0 1) * witnessMat t 0 1 +
            (witnessR₀ 0 2 + witnessIterate ⟨0, by omega⟩ 0 2) * witnessMat t 0 2 +
            ((witnessR₀ 1 0 + witnessIterate ⟨0, by omega⟩ 1 0) * witnessMat t 1 0 +
            (witnessR₀ 1 1 + witnessIterate ⟨0, by omega⟩ 1 1) * witnessMat t 1 1 +
            (witnessR₀ 1 2 + witnessIterate ⟨0, by omega⟩ 1 2) * witnessMat t 1 2) +
            ((witnessR₀ 2 0 + witnessIterate ⟨0, by omega⟩ 2 0) * witnessMat t 2 0 +
            (witnessR₀ 2 1 + witnessIterate ⟨0, by omega⟩ 2 1) * witnessMat t 2 1 +
            (witnessR₀ 2 2 + witnessIterate ⟨0, by omega⟩ 2 2) * witnessMat t 2 2) = _
        rw [witnessIterate_zero]
        simp only [witnessR₀_apply, witnessMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hcross_opt :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (witnessR₀ i j +
              ∑ r : Fin 1, witnessIterate ⟨r.1, Nat.lt_trans r.2 (by omega)⟩ i j) *
              witnessIterate ⟨1, by omega⟩ i j) =
            2 / 3 + 4 * ((1 / 12 : ℝ) + (-witnessStep)) * witnessStep := by
        rw [witnessIterate_one, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, Fin.sum_univ_one]
        change (witnessR₀ 0 0 + witnessIterate ⟨0, by omega⟩ 0 0) *
              witnessMat witnessStep 0 0 +
            (witnessR₀ 0 1 + witnessIterate ⟨0, by omega⟩ 0 1) * witnessMat witnessStep 0 1 +
            (witnessR₀ 0 2 + witnessIterate ⟨0, by omega⟩ 0 2) * witnessMat witnessStep 0 2 +
            ((witnessR₀ 1 0 + witnessIterate ⟨0, by omega⟩ 1 0) * witnessMat witnessStep 1 0 +
            (witnessR₀ 1 1 + witnessIterate ⟨0, by omega⟩ 1 1) * witnessMat witnessStep 1 1 +
            (witnessR₀ 1 2 + witnessIterate ⟨0, by omega⟩ 1 2) * witnessMat witnessStep 1 2) +
            ((witnessR₀ 2 0 + witnessIterate ⟨0, by omega⟩ 2 0) * witnessMat witnessStep 2 0 +
            (witnessR₀ 2 1 + witnessIterate ⟨0, by omega⟩ 2 1) * witnessMat witnessStep 2 1 +
            (witnessR₀ 2 2 + witnessIterate ⟨0, by omega⟩ 2 2) * witnessMat witnessStep 2 2) = _
        rw [witnessIterate_zero]
        simp only [witnessR₀_apply, witnessMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [mjsacMcCormickObjective_def, mjsacMcCormickObjective_def]
      dsimp only
      rw [hW₀_sum, hcross_q, hcross_opt]
      norm_num
      nlinarith

private noncomputable def symbolParam (i : Fin 3) : ℝ :=
  ![-witnessStep, witnessStep, 1 / 12] i

private lemma symbolParam_sq_le (i : Fin 3) : symbolParam i ^ 2 ≤ 1 / 18 := by
  fin_cases i
  · change (-witnessStep) ^ 2 ≤ 1 / 18
    have hsq : (-witnessStep) ^ 2 = witnessStep ^ 2 := by ring
    rw [hsq, witnessStep_sq]
  · change witnessStep ^ 2 ≤ 1 / 18
    rw [witnessStep_sq]
  · simp only [symbolParam]
    norm_num

private lemma symbolParam_strictLt (i j : Fin 3) (hij : i < j) :
    (i = 0 ∧ j = 1 ∧ symbolParam 0 < symbolParam 1) ∨
      (i = 0 ∧ j = 2 ∧ symbolParam 0 < symbolParam 2) ∨
      (i = 1 ∧ j = 2 ∧ symbolParam 2 < symbolParam 1) := by
  have h1 : -witnessStep < (1 / 12 : ℝ) := by linarith [witnessStep_gt_twelfth]
  have h2 : (1 / 12 : ℝ) < witnessStep := witnessStep_gt_twelfth
  have h3 : -witnessStep < witnessStep := by linarith [witnessStep_pos]
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact Or.inl ⟨rfl, rfl, h3⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, h1⟩)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact Or.inr (Or.inr ⟨rfl, rfl, h2⟩)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

private lemma mjsacConstellationSymbol_witnessIterate_eq (i : Fin 3) :
    mjsacConstellationSymbol witnessR₀ witnessIterate i = witnessSqrtMat (symbolParam i) := by
  rw [mjsacConstellationSymbol_def]
  fin_cases i
  · split_ifs with h
    · change CFC.sqrt (witnessIterate ⟨0, h⟩) = witnessSqrtMat (-witnessStep)
      have heq : witnessIterate ⟨0, h⟩ = witnessMat (-witnessStep) := witnessIterate_zero
      rw [heq]
      exact cfcSqrt_witnessMat (symbolParam_sq_le 0)
    · exact absurd (by decide : (0 : Fin 3).1 < 3 - 1) h
  · split_ifs with h
    · change CFC.sqrt (witnessIterate ⟨1, h⟩) = witnessSqrtMat witnessStep
      have heq : witnessIterate ⟨1, h⟩ = witnessMat witnessStep := witnessIterate_one
      rw [heq]
      exact cfcSqrt_witnessMat (symbolParam_sq_le 1)
    · exact absurd (by decide : (1 : Fin 3).1 < 3 - 1) h
  · split_ifs with h
    · exact absurd h (by decide)
    · have hR : witnessR₀ = witnessMat (1 / 12) := by
        ext r c
        fin_cases r <;> fin_cases c <;> simp <;> norm_num
      rw [hR]
      exact cfcSqrt_witnessMat (symbolParam_sq_le 2)

private lemma symbolZeroOne_injective :
    Function.Injective
      (fun i : Fin 3 ↦ (mjsacConstellationSymbol witnessR₀ witnessIterate i) 0 1) := by
  have hinj : ∀ a b : Fin 3, a < b →
      (mjsacConstellationSymbol witnessR₀ witnessIterate a) 0 1 ≠
        (mjsacConstellationSymbol witnessR₀ witnessIterate b) 0 1 := by
    intro a b hab
    rw [mjsacConstellationSymbol_witnessIterate_eq a, mjsacConstellationSymbol_witnessIterate_eq b]
    rcases symbolParam_strictLt a b hab with ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hlt⟩
    · exact ne_of_lt (witnessSqrtMat_zero_one_strictMono
        (symbolParam_sq_le 0) (symbolParam_sq_le 1) hlt)
    · exact ne_of_lt (witnessSqrtMat_zero_one_strictMono
        (symbolParam_sq_le 0) (symbolParam_sq_le 2) hlt)
    · exact ne_of_gt (witnessSqrtMat_zero_one_strictMono
        (symbolParam_sq_le 2) (symbolParam_sq_le 1) hlt)
  intro a b heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim (hinj a b hlt heq)
  · rfl
  · exact False.elim (hinj b a hgt heq.symm)

private lemma steeringVector_three_pi_div_six_apply (p : Fin 3) :
    steeringVector 3 (Real.pi / 6) p = (![1, Complex.I, -1] : Fin 3 → ℂ) p := by
  rw [steeringVector_apply, Real.sin_pi_div_six]
  fin_cases p
  · simp
  · change Complex.exp (Complex.I * ↑(1 : ℕ) * ↑Real.pi * ↑(1 / 2 : ℝ)) = Complex.I
    have harg : Complex.I * ↑(1 : ℕ) * ↑Real.pi * ↑(1 / 2 : ℝ) = ↑Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  · change Complex.exp (Complex.I * ↑(2 : ℕ) * ↑Real.pi * ↑(1 / 2 : ℝ)) = -1
    have harg : Complex.I * ↑(2 : ℕ) * ↑Real.pi * ↑(1 / 2 : ℝ) = ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]

/-- Joint intended-domain non-vacuity witness on `N = 3, L = 3`: for the strictly positive
definite unit-trace covariance matrix `witnessR₀`, `witnessIterate` is a valid sequential MJSAC
iterate family producing 3 pairwise distinct constellation symbol matrices with unit synthesized
waveform power, identical radar beampatterns at all angles, pairwise distinct noiseless
received signals, and unique ML detection. -/
theorem exists_nondegenerate_mjsacConstellation_fin_three :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (Z : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ),
      R.PosDef ∧ R.trace = 1 ∧ IsMJSACIterates R (-1 / 3) (1 / 3) 3 Z ∧
        let S : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := mjsacConstellationSymbol R Z
        (∀ i j : Fin 3, i ≠ j → S i ≠ S j) ∧
        (∀ i : Fin 3, ∀ θ : ℝ, beampattern (S i * S i) θ = beampattern R θ) ∧
        (∀ {M : ℕ} (Φ : Matrix (Fin M) (Fin 3) ℝ), Φᵀ * Φ = 1 →
          ∀ i : Fin 3,
            (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ (S i)‖ ^ 2) = 1) ∧
        (∀ {M : ℕ} (Φ : Matrix (Fin M) (Fin 3) ℝ), Φᵀ * Φ = 1 →
          ∀ h₁ : ℂ, h₁ ≠ 0 →
            (∀ i j : Fin 3, i ≠ j →
              receivedSignal Φ (S i) (channelVector h₁ 3 (Real.pi / 6)) 0 ≠
                receivedSignal Φ (S j) (channelVector h₁ 3 (Real.pi / 6)) 0) ∧
            (∀ i₀ i : Fin 3,
              IsMLDetected Φ S
                (receivedSignal Φ (S i₀) (channelVector h₁ 3 (Real.pi / 6)) 0)
                (channelVector h₁ 3 (Real.pi / 6)) i ↔ i = i₀)) := by
  refine ⟨witnessR₀, witnessIterate, witnessR₀_posDef, witnessR₀_posSemidef_and_trace.2,
    isMJSACIterates_witnessIterate, ?_⟩
  dsimp only
  let S : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := mjsacConstellationSymbol witnessR₀ witnessIterate
  have hS_distinct : ∀ i j : Fin 3, i ≠ j → S i ≠ S j := fun i j hij hS ↦
    hij (symbolZeroOne_injective (by
      change S i 0 1 = S j 0 1
      rw [hS]))
  have hbp : ∀ i : Fin 3, ∀ θ : ℝ, beampattern (S i * S i) θ = beampattern witnessR₀ θ :=
    beampattern_mjsacConstellationSymbol_sq_eq
      witnessR₀_posDef.posSemidef isMJSACIterates_witnessIterate
  have hpow : ∀ {M : ℕ} (Φ : Matrix (Fin M) (Fin 3) ℝ), Φᵀ * Φ = 1 → ∀ i : Fin 3,
      (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ (S i)‖ ^ 2) = 1 :=
    fun Φ hΦ i ↦ frobenius_norm_sq_synthWaveform_mjsacConstellationSymbol_eq_one
      hΦ witnessR₀_posDef.posSemidef witnessR₀_posSemidef_and_trace.2
      isMJSACIterates_witnessIterate i
  refine ⟨hS_distinct, hbp, hpow, ?_⟩
  intro M Φ hΦ h₁ hh₁
  let h := channelVector h₁ 3 (Real.pi / 6)
  have hinj : Function.Injective (fun i : Fin 3 ↦ (S i).map Complex.ofReal *ᵥ h.ofLp) := by
    intro a b hab
    have hvec : (S a).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp =
        (S b).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp := by
      ext r
      have hr : h₁ * ((S a).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp) r =
          h₁ * ((S b).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp) r := by
        simpa [h, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using congrFun hab r
      exact mul_left_cancel₀ hh₁ hr
    have h0_eq :
        ((S a).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp) 0 =
          ((S b).map Complex.ofReal *ᵥ (steeringVector 3 (Real.pi / 6)).ofLp) 0 :=
      congrFun hvec 0
    simp only [Matrix.mulVec, dotProduct] at h0_eq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h0_eq
    simp only [Matrix.map_apply] at h0_eq
    change (↑(S a 0 0) * steeringVector 3 (Real.pi / 6) 0 +
        ↑(S a 0 1) * steeringVector 3 (Real.pi / 6) 1 +
        ↑(S a 0 2) * steeringVector 3 (Real.pi / 6) 2) =
      (↑(S b 0 0) * steeringVector 3 (Real.pi / 6) 0 +
        ↑(S b 0 1) * steeringVector 3 (Real.pi / 6) 1 +
        ↑(S b 0 2) * steeringVector 3 (Real.pi / 6) 2) at h0_eq
    rw [steeringVector_three_pi_div_six_apply 0, steeringVector_three_pi_div_six_apply 1,
      steeringVector_three_pi_div_six_apply 2] at h0_eq
    have him := congrArg Complex.im h0_eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_neg, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
      Complex.mul_I_im, Complex.ofReal_re, zero_add, neg_zero, add_zero] at him
    exact symbolZeroOne_injective him
  refine ⟨fun i j hij hrec ↦ ?_, fun i₀ i ↦ isMLDetected_noiseless_of_injective hΦ hinj i₀ i⟩
  have hdet_j :
      IsMLDetected Φ S (receivedSignal Φ (S i) h 0) h j := by
    rw [hrec]
    exact (isMLDetected_noiseless_of_injective hΦ hinj j j).mpr rfl
  exact hij ((isMLDetected_noiseless_of_injective hΦ hinj i j).mp hdet_j).symm

/-! ### Compiled-Source Discrepancy Disproofs and Repairs -/

/-- **Erratum 1 Disproof (Algorithm 1, line 5)**: Setting `S_L = R` instead of `S_L = R^{1/2}`
for `N = 3`, `R = (1 / 3 : ℝ) • 1` (`R.PosDef`, `R.trace = 1`), and `Φ = 1` (`Φᵀ * Φ = 1`) fails
covariance recovery, unit total transmit power, and radar beampattern matching. -/
theorem erratum1_algo1_last_symbol_disproof :
    let N : ℕ := 3
    let R : Matrix (Fin N) (Fin N) ℝ := (1 / 3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Φ : Matrix (Fin N) (Fin N) ℝ := 1
    R.PosDef ∧ R.trace = 1 ∧ Φᵀ * Φ = 1 ∧
      (synthWaveform Φ R)ᵀ * synthWaveform Φ R ≠ R ∧
      (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ R‖ ^ 2) ≠ 1 ∧
      beampattern (synthWaveform Φ R * synthWaveform Φ R) 0 ≠ beampattern R 0 := by
  intro N R Φ
  have hR_pd : R.PosDef := (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num)
  have hR_tr : R.trace = 1 := by
    rw [Matrix.trace, sum_fin3]
    simp only [R, Matrix.diag_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  have hΦ : Φᵀ * Φ = 1 := by simp [Φ]
  have hcov : (synthWaveform Φ R)ᵀ * synthWaveform Φ R ≠ R := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [synthWaveform_def, Φ, Matrix.one_mul, R, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    norm_num at h00
  have hpow : (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ R‖ ^ 2) ≠ 1 := by
    intro h
    have hSymm : R.IsSymm := by simpa [Matrix.IsSymm] using hR_pd.isHermitian.eq
    rw [frobenius_norm_sq_synthWaveform hΦ hSymm] at h
    rw [Matrix.trace, sum_fin3] at h
    simp only [R, Matrix.diag_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h
    exact absurd h (by norm_num)
  have hbp : beampattern (synthWaveform Φ R * synthWaveform Φ R) 0 ≠ beampattern R 0 := by
    have hprod : synthWaveform Φ R * synthWaveform Φ R = (1 / 3 : ℝ) • R := by
      simp only [synthWaveform_def, Φ, Matrix.one_mul, R, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
    have homni : beampattern R 0 = 1 := by
      simpa [R] using beampattern_omni_eq_one 3 0
    rw [hprod, beampattern_smul, homni]
    norm_num
  exact ⟨hR_pd, hR_tr, hΦ, hcov, hpow, hbp⟩

/-- **Erratum 1 Repair (Algorithm 1, line 5)**: Setting `S_L = R^{1/2}` (`CFC.sqrt R`) recovers the
exact covariance matrix `R`, unit total transmit power `1`, and identical radar beampattern
`beampattern R θ` at all angles `θ`. -/
theorem erratum1_algo1_last_symbol_repaired {M N L : ℕ} (hL : L ≥ 1)
    {Φ : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) (htr : R.trace = 1)
    (hZ : IsMJSACIterates R α β L Z) :
    let iL : Fin L := ⟨L - 1, by omega⟩
    let S_L : Matrix (Fin N) (Fin N) ℝ := mjsacConstellationSymbol R Z iL
    (synthWaveform Φ S_L)ᵀ * synthWaveform Φ S_L = R ∧
      (open scoped Matrix.Norms.Frobenius in ‖synthWaveform Φ S_L‖ ^ 2) = 1 ∧
      (∀ θ : ℝ, beampattern (S_L * S_L) θ = beampattern R θ) := by
  intro iL S_L
  refine ⟨?_, ?_, ?_⟩
  · have hcov := transpose_synthWaveform_mjsacConstellationSymbol hΦ hR hZ iL
    split_ifs at hcov with h
    · exfalso
      change (L - 1) < L - 1 at h
      exact Nat.lt_irrefl (L - 1) h
    · exact hcov
  · exact frobenius_norm_sq_synthWaveform_mjsacConstellationSymbol_eq_one hΦ hR htr hZ iL
  · exact beampattern_mjsacConstellationSymbol_sq_eq hR hZ iL

/-- **Erratum 2 Disproof (Section IV, McCormick bounds `α = 1, β = 1`)**: For `N = 3` and
`R = (1 / 3 : ℝ) • 1` (`R.PosDef`, `R.trace = 1`), configuring `α = 1, β = 1` renders the
constrained McCormick feasible set empty, and without extra bounds on `W` strictly underestimates
the true quadratic objective at `Z = R`. -/
theorem erratum2_mccormick_unit_box_disproof :
    let N : ℕ := 3
    let R : Matrix (Fin N) (Fin N) ℝ := (1 / 3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)
    R.PosDef ∧ R.trace = 1 ∧
      (¬ ∃ p ∈ mjsacMcCormickFeasible R 1 1, ∀ i j : Fin N, 1 ≤ p.2 i j ∧ p.2 i j ≤ 1) ∧
      ∃ p ∈ mjsacMcCormickFeasible R 1 1,
        mjsacMcCormickObjective 1 R Fin.elim0 p <
          mjsacSeqExpandedObjective 1 R Fin.elim0 R := by
  intro N R
  have hR_pd : R.PosDef := (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num)
  have hR_tr : R.trace = 1 := by
    rw [Matrix.trace, sum_fin3]
    simp only [R, Matrix.diag_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  have hempty :
      ¬ ∃ p ∈ mjsacMcCormickFeasible R 1 1, ∀ i j : Fin N, 1 ≤ p.2 i j ∧ p.2 i j ≤ 1 := by
    rintro ⟨p, hp, hpW⟩
    have hdiag : p.1 0 0 = 1 / 3 := by
      simpa [R] using hp.1.2.1 0
    have hmc := (Optimization.inSquareMcCormick_iff 1 1 (p.1 0 0) (p.2 0 0)).mp (hp.2 0 0)
    rw [Optimization.mccormickSqLower_def, Optimization.mccormickSqUpper_def] at hmc
    have hW00 := hpW 0 0
    linarith
  let W : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ 2 * R i j - 1
  have hmem : (R, W) ∈ mjsacMcCormickFeasible R 1 1 := by
    refine ⟨self_mem_beampatternSpectrahedron hR_pd.posSemidef, fun i j ↦ ?_⟩
    rw [Optimization.inSquareMcCormick_iff, Optimization.mccormickSqLower_def,
      Optimization.mccormickSqUpper_def]
    simp only [W, Matrix.of_apply]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hunder :
      mjsacMcCormickObjective 1 R Fin.elim0 (R, W) <
        mjsacSeqExpandedObjective 1 R Fin.elim0 R := by
    rw [mjsacMcCormickObjective_def, mjsacSeqExpandedObjective_def]
    dsimp only
    have hzero : ∀ g : Fin 0 → ℝ, (∑ r : Fin 0, g r) = 0 := fun g ↦ by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    simp_rw [hzero]
    rw [Fin.sum_univ_three]
    simp only [add_zero, W, R, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
  exact ⟨hR_pd, hR_tr, hempty, ⟨(R, W), hmem, hunder⟩⟩

/-- **Erratum 2 Repair (Section IV, symmetric unit-trace bounds `α = -1, β = 1`)**: For any
unit-trace positive semidefinite `R`, every `Z ∈ beampatternSpectrahedron R` satisfies
`-1 ≤ Z i j ≤ 1`, the McCormick relaxation over `[-1, 1]` attains a global maximum at every step,
and its optimal value upper-bounds `mjsacSeqExpandedObjective`. -/
theorem erratum2_mccormick_unit_box_repaired {N : ℕ} (k : ℕ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosSemidef) (htr : R.trace = 1)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) :
    (∀ Z ∈ beampatternSpectrahedron R, ∀ i j : Fin N, (-1 : ℝ) ≤ Z i j ∧ Z i j ≤ 1) ∧
      ∃ p ∈ mjsacMcCormickFeasible R (-1) 1,
        IsMaxOn (mjsacMcCormickObjective k R prev) (mjsacMcCormickFeasible R (-1) 1) p ∧
        ∀ Z ∈ beampatternSpectrahedron R,
          mjsacSeqExpandedObjective k R prev Z ≤ mjsacMcCormickObjective k R prev p := by
  have hbox : ∀ Z ∈ beampatternSpectrahedron R, ∀ i j : Fin N, (-1 : ℝ) ≤ Z i j ∧ Z i j ≤ 1 :=
    fun Z hZ i j ↦ abs_le.mp (abs_entry_le_one_of_mem_beampatternSpectrahedron hZ htr i j)
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_mjsacMcCormickObjective_unit_trace prev hR htr
  exact ⟨hbox, p, hp, hmax, fun Z hZ ↦
    mjsacSeqExpandedObjective_le_of_isMaxOn_mjsacMcCormick hp hmax Z hZ (hbox Z hZ)⟩

/-- **Erratum 3 Disproof (Section III, Eq. (10c): box constraint on `w(i)` vs. `Z_k(p,q)`)**:
For `N = 2`, the strictly positive definite matrix `R = diag(2, 1)`, and valid entry bounds
`[-2, 2]`, the exact square lift `(R, R^{\circ 2})` belongs to `mjsacMcCormickFeasible R (-2) 2`,
yet `R 0 0 ^ 2 = 4` violates `-2 ≤ W 0 0 ≤ 2`. -/
theorem erratum3_mccormick_w_box_disproof :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ R i j ^ 2
    R.PosDef ∧ (∀ i j : Fin 2, (-2 : ℝ) ≤ R i j ∧ R i j ≤ 2) ∧
      (R, W) ∈ mjsacMcCormickFeasible R (-2) 2 ∧ ¬ (W 0 0 ≤ 2) := by
  intro R W
  have hsymm : R.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  have hR_pd : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ R.mulVec x = 2 * x 0 ^ 2 + x 1 ^ 2 := by
      rw [star_trivial, dotProduct_fin2]
      simp only [R, Matrix.mulVec, dotProduct_fin2, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i
      fin_cases i <;> simp [h0]
    rcases hne with h0 | h1 <;> positivity
  have hbox : ∀ i j : Fin 2, (-2 : ℝ) ≤ R i j ∧ R i j ≤ 2 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [R]
    · simp [R]
    · simp [R]
    · simp [R]
      norm_num
  have hmem : (R, W) ∈ mjsacMcCormickFeasible R (-2) 2 :=
    ⟨self_mem_beampatternSpectrahedron hR_pd.posSemidef, fun i j ↦
      Optimization.inSquareMcCormick_sq_of_mem_Icc (hbox i j).1 (hbox i j).2⟩
  have hnot_ub : ¬ (W 0 0 ≤ 2) := by
    simp only [W, Matrix.of_apply, R, Matrix.cons_val_zero]
    norm_num
  exact ⟨hR_pd, hbox, hmem, hnot_ub⟩

/-- **Erratum 3 Repair (Section III, Eq. (10c): box constraint on `Z_k(p,q)`)**: Enforcing
`α ≤ Z_k(p,q) ≤ β` (`α < β`) alongside the three McCormick inequalities automatically confines
`W p q` to `[min (α ^ 2) (min (α * β) (β ^ 2)), max (α ^ 2) (β ^ 2)]`, and guarantees
feasibility of the exact square lift `(Z, Z^{\circ 2})`. -/
theorem erratum3_mccormick_z_box_repaired {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    (hαβ : α < β) :
    (∀ p ∈ mjsacMcCormickFeasible R α β, ∀ i j : Fin N,
      p.1 i j ∈ Set.Icc α β ∧
        p.2 i j ∈ Set.Icc (min (α ^ 2) (min (α * β) (β ^ 2))) (max (α ^ 2) (β ^ 2))) ∧
      (∀ Z ∈ beampatternSpectrahedron R, (∀ i j : Fin N, Z i j ∈ Set.Icc α β) →
        (Z, Matrix.of fun i j ↦ Z i j ^ 2) ∈ mjsacMcCormickFeasible R α β) := by
  refine ⟨fun p hp i j ↦ entry_mem_Icc_of_mem_mjsacMcCormickFeasible hαβ hp i j, ?_⟩
  intro Z hZ hbox
  exact ⟨hZ, fun i j ↦ Optimization.inSquareMcCormick_sq_of_mem_Icc (hbox i j).1 (hbox i j).2⟩

/-- **Erratum 4 Disproof (Section II: symbol waveform covariance matrix)**: On the non-degenerate
`3 × 3` 3-symbol constellation (`witnessR₀`, `witnessIterate`) with `Φ = 1` (`Φᵀ * Φ = 1`), the
transmitted waveform covariance `(Φ * S_0)ᵀ * (Φ * S_0)` equals `witnessIterate 0` rather than
`witnessR₀`. -/
theorem erratum4_symbol_covariance_disproof :
    let Φ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let i₀ : Fin 3 := ⟨0, by omega⟩
    let S₀ : Matrix (Fin 3) (Fin 3) ℝ := mjsacConstellationSymbol witnessR₀ witnessIterate i₀
    Φᵀ * Φ = 1 ∧ (synthWaveform Φ S₀)ᵀ * synthWaveform Φ S₀ ≠ witnessR₀ := by
  intro Φ i₀ S₀
  refine ⟨by simp [Φ], ?_⟩
  rw [transpose_synthWaveform_mjsacConstellationSymbol (by simp [Φ]) witnessR₀_posDef.posSemidef
    isMJSACIterates_witnessIterate i₀]
  split_ifs with h
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    change witnessIterate ⟨0, by omega⟩ 0 1 = witnessR₀ 0 1 at h01
    rw [witnessIterate_zero, witnessMat_apply] at h01
    simp only [witnessR₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith [witnessStep_gt_twelfth]
  · exact absurd (by decide : (0 : Fin 3).1 < 3 - 1) h

/-- **Erratum 4 Repair (Section II: symbol waveform covariance and shared beampattern)**: For
every column-orthonormal `Φ` (`Φᵀ * Φ = 1`) and every sequential MJSAC iterate family `Z`, the
`i`-th transmitted waveform has covariance `(Φ * S_i)ᵀ * (Φ * S_i) = Z_i` (with `Z_L = R`), which
belongs to `beampatternSpectrahedron R` and yields the exact same radar beampattern as `R` at every
angle `θ`. -/
theorem erratum4_symbol_covariance_repaired {M N L : ℕ}
    {Φ : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ} {α β : ℝ}
    {Z : Fin (L - 1) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hR : R.PosSemidef) (hZ : IsMJSACIterates R α β L Z) (i : Fin L) :
    let S : Matrix (Fin N) (Fin N) ℝ := mjsacConstellationSymbol R Z i
    let R_i : Matrix (Fin N) (Fin N) ℝ := if h : i.1 < L - 1 then Z ⟨i.1, h⟩ else R
    (synthWaveform Φ S)ᵀ * synthWaveform Φ S = R_i ∧
      R_i ∈ beampatternSpectrahedron R ∧
      (∀ θ : ℝ, beampattern R_i θ = beampattern R θ) := by
  intro S R_i
  have hRsymm : R.IsSymm := by simpa [Matrix.IsSymm] using hR.isHermitian.eq
  have hcov : (synthWaveform Φ S)ᵀ * synthWaveform Φ S = R_i :=
    transpose_synthWaveform_mjsacConstellationSymbol hΦ hR hZ i
  have hmem : R_i ∈ beampatternSpectrahedron R := by
    dsimp only [R_i]
    split_ifs with h
    · obtain ⟨_, hm, _⟩ := hZ ⟨i.1, h⟩
      exact hm.1
    · exact self_mem_beampatternSpectrahedron hR
  exact ⟨hcov, hmem, beampattern_eq_of_mem_beampatternSpectrahedron hRsymm hmem⟩

end Papers.arxiv_2606_11351
