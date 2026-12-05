module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34471.Defs
public import Papers.arxiv_2609_34471.ScalarPotential
public import Papers.arxiv_2609_34471.PotentialGeometry
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Three Standard Deviations Upper Bound via Reciprocal-Sinh Potential

Formalization of the upper bound for matrix discrepancy via minimization of the reciprocal-sinh
potential on the unit hypercube, under standard Lean axioms, for Victor Reis and Zhao Song,
*Three Standard Deviations Suffice While One Does Not* (`arXiv:2609.34471v1`).

## Main declarations

- **Target discrepancy & doubled rows**: `Papers.arxiv_2609_34471.targetDelta`,
  `Papers.arxiv_2609_34471.doubledRows`, `Papers.arxiv_2609_34471.doubledRowsMatrix`,
  `Papers.arxiv_2609_34471.norm_mulVec_le_iff_doubledRows`.
- **Minimization domain & potential**: `Papers.arxiv_2609_34471.potentialDomain`,
  `Papers.arxiv_2609_34471.isCompact_potentialDomain`,
  `Papers.arxiv_2609_34471.zero_mem_potentialDomain`,
  `Papers.arxiv_2609_34471.phiExt`, `Papers.arxiv_2609_34471.potentialPhi`,
  `Papers.arxiv_2609_34471.potentialPhi_zero_lt_one`,
  `Papers.arxiv_2609_34471.lowerSemicontinuousOn_potentialPhi`.
- **Fractional minimizer & upper bounds**:
  `Papers.arxiv_2609_34471.exists_isMinOn_potentialPhi`,
  `Papers.arxiv_2609_34471.residualSq_eq_four_of_isMinOn`,
  `Papers.arxiv_2609_34471.exists_signVector_norm_mulVec_le`,
  `Papers.arxiv_2609_34471.maxCubeDiscRatio_le_arsinh`,
  `Papers.arxiv_2609_34471.sqrt_three_arsinh_ten_lt`,
  `Papers.arxiv_2609_34471.maxCubeDiscRatio_lt_three`.

## Source correspondence

- `zhao_victor_spencer_single.tex` (`arXiv:2609.34471v1`):
  - Section 1 (`\label{thm:upper_intro}`, lines 126–132) and Section 3
    (`\label{thm:direct_potential_upper_bound}`, lines 280–287):
    `exists_signVector_norm_mulVec_le`, `maxCubeDiscRatio_le_arsinh`,
    `sqrt_three_arsinh_ten_lt`, `maxCubeDiscRatio_lt_three`.
  - Section 3 (`\label{eq:sinh_target}`, lines 308–323, 557–596): `targetDelta`, `doubledRows`,
    `potentialDomain`, `phiExt`, `potentialPhi`.
  - Section 3.4 (`\label{prop:sinh_fractional}`, lines 729–793):
    `potentialPhi_zero_lt_one`, `lowerSemicontinuousOn_potentialPhi`,
    `exists_isMinOn_potentialPhi`, `residualSq_eq_four_of_isMinOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34471

open scoped ENNReal Topology

/-! ### 1. Target Discrepancy and Doubled Row Matrix -/

section TargetAndDoubledRows

/-- Target fractional discrepancy $\Delta(d, n) = \sqrt{3 n \mathrm{arsinh}(10 d / n)}$. -/
noncomputable def targetDelta (d n : ℕ) : ℝ :=
  Real.sqrt (3 * (n : ℝ) * Real.arsinh (10 * (d : ℝ) / (n : ℝ)))

/-- Explicit definitional formula for `targetDelta`. -/
lemma targetDelta_def (d n : ℕ) :
    targetDelta d n = Real.sqrt (3 * (n : ℝ) * Real.arsinh (10 * (d : ℝ) / (n : ℝ))) := by
  rfl

/-- `targetDelta d n` is always nonnegative. -/
lemma targetDelta_nonneg (d n : ℕ) : 0 ≤ targetDelta d n := by
  rw [targetDelta_def]
  exact Real.sqrt_nonneg _

/-- `targetDelta d n` is strictly positive whenever `1 ≤ d` and `1 ≤ n`. -/
lemma targetDelta_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) : 0 < targetDelta d n := by
  rw [targetDelta_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hars : 0 < Real.arsinh (10 * (d : ℝ) / (n : ℝ)) :=
    Real.arsinh_pos_iff.mpr (by positivity)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared formula for `targetDelta d n`. -/
lemma targetDelta_sq (d n : ℕ) :
    targetDelta d n ^ 2 = 3 * (n : ℝ) * Real.arsinh (10 * (d : ℝ) / (n : ℝ)) := by
  rw [targetDelta_def]
  have hnn : 0 ≤ Real.arsinh (10 * (d : ℝ) / (n : ℝ)) :=
    Real.arsinh_nonneg_iff.mpr (by positivity)
  exact Real.sq_sqrt (by positivity)

/-- Appends the negation of every row of `A` to form a `2d × n` family of rows. -/
def doubledRows {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : Fin (2 * d) → Fin n → ℝ :=
  fun i j ↦ if hi : i.1 < d then A ⟨i.1, hi⟩ j else -A ⟨i.1 - d, by omega⟩ j

/-- Function-level definitional unfolding of `doubledRows`. -/
lemma doubledRows_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    doubledRows A =
      fun i j ↦ if hi : i.1 < d then A ⟨i.1, hi⟩ j else -A ⟨i.1 - d, by omega⟩ j := by
  rfl

/-- Pointwise evaluation formula for `doubledRows`. -/
@[simp] lemma doubledRows_apply {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin (2 * d)) (j : Fin n) :
    doubledRows A i j = if hi : i.1 < d then A ⟨i.1, hi⟩ j else -A ⟨i.1 - d, by omega⟩ j := by
  rfl

/-- Matrix view of `doubledRows A`. -/
def doubledRowsMatrix {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin (2 * d)) (Fin n) ℝ :=
  Matrix.of (doubledRows A)

/-- Explicit definitional formula for `doubledRowsMatrix`. -/
lemma doubledRowsMatrix_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    doubledRowsMatrix A = Matrix.of (doubledRows A) := by
  rfl

/-- Pointwise evaluation of `doubledRowsMatrix`. -/
lemma doubledRowsMatrix_apply {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin (2 * d)) (j : Fin n) :
    doubledRowsMatrix A i j = doubledRows A i j := by
  rfl

/-- Every entry of `doubledRows A` lies in `[-1, 1]` when `A` is a cube matrix. -/
lemma doubledRows_mem_Icc {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} (hA : IsCubeMatrix A)
    (i : Fin (2 * d)) (j : Fin n) : doubledRows A i j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [doubledRows_apply]
  split_ifs with hi
  · exact isCubeMatrix_iff.mp hA ⟨i.1, hi⟩ j
  · have h := isCubeMatrix_iff.mp hA ⟨i.1 - d, by omega⟩ j
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Every entry of `doubledRows A` has absolute value at most `1` when `A` is a cube matrix. -/
lemma doubledRows_abs_le_one {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ} (hA : IsCubeMatrix A)
    (i : Fin (2 * d)) (j : Fin n) : |doubledRows A i j| ≤ 1 :=
  abs_le.mpr (doubledRows_mem_Icc hA i j)

/-- For `0 ≤ Δ`, `‖A.mulVec z‖ ≤ Δ` iff every doubled row has inner product at most `Δ`
with `z`. -/
lemma norm_mulVec_le_iff_doubledRows {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (z : Fin n → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖A.mulVec z‖ ≤ Δ ↔ ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ Δ := by
  rw [pi_norm_le_iff_of_nonneg hΔ]
  constructor
  · intro h i
    by_cases hi : i.1 < d
    · simp only [doubledRows_apply, hi, ↓reduceDIte]
      have hbi := h ⟨i.1, hi⟩
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct] at hbi
      exact (abs_le.mp hbi).2
    · simp only [doubledRows_apply, hi, ↓reduceDIte]
      have hbi := h ⟨i.1 - d, by omega⟩
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct] at hbi
      have hlo := (abs_le.mp hbi).1
      calc ∑ j : Fin n, -A ⟨i.1 - d, by omega⟩ j * z j
          = -(∑ j : Fin n, A ⟨i.1 - d, by omega⟩ j * z j) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
        _ ≤ Δ := by linarith
  · intro h i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct, abs_le]
    refine ⟨?_, ?_⟩
    · have hk := h ⟨i.1 + d, by omega⟩
      have hnot : ¬ (i.1 + d < d) := by omega
      simp only [doubledRows_apply, hnot, ↓reduceDIte, Nat.add_sub_cancel] at hk
      have heq : -(∑ j : Fin n, A i j * z j) = ∑ j : Fin n, -A ⟨i.1, i.isLt⟩ j * z j := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]
      linarith
    · have hk := h ⟨i.1, by omega⟩
      simp only [doubledRows_apply, i.isLt, ↓reduceDIte] at hk
      exact hk

end TargetAndDoubledRows

/-! ### 2. Compact Minimization Domain -/

section PotentialDomain

private lemma continuous_residualSq {n : ℕ} : Continuous (@residualSq n) := by
  rw [show (@residualSq n) = fun z : Fin n → ℝ ↦ (n : ℝ) - ∑ j : Fin n, z j ^ 2 from
    funext residualSq_def]
  fun_prop

/-- The compact domain $\mathcal{K}$ of points $z \in [-1, 1]^n$ with residual $R(z) \ge 4$
and all doubled-row inner products bounded by `targetDelta d n`. -/
def potentialDomain {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) ∧ 4 ≤ residualSq z ∧
    ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ targetDelta d n}

/-- Explicit definitional formula for `potentialDomain`. -/
lemma potentialDomain_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    potentialDomain A = {z | (∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) ∧ 4 ≤ residualSq z ∧
      ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ targetDelta d n} := by
  rfl

/-- Membership characterization for `potentialDomain`. -/
@[simp, grind =] lemma mem_potentialDomain_iff {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    {z : Fin n → ℝ} :
    z ∈ potentialDomain A ↔ (∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) ∧ 4 ≤ residualSq z ∧
      ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ targetDelta d n := by
  rfl

/-- `potentialDomain A` is closed in `Fin n → ℝ`. -/
lemma isClosed_potentialDomain {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    IsClosed (potentialDomain A) := by
  have hcube : IsClosed {z : Fin n → ℝ | ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1} :=
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc).isClosed
  have hres : IsClosed {z : Fin n → ℝ | 4 ≤ residualSq z} :=
    isClosed_Ici.preimage continuous_residualSq
  have hrows : IsClosed {z : Fin n → ℝ |
      ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ targetDelta d n} := by
    rw [show {z : Fin n → ℝ |
          ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j ≤ targetDelta d n} =
        ⋂ i : Fin (2 * d),
          (fun z : Fin n → ℝ ↦ ∑ j : Fin n, doubledRows A i j * z j) ⁻¹'
            Set.Iic (targetDelta d n) by ext z; simp]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (by fun_prop)
  exact hcube.inter (hres.inter hrows)

/-- `potentialDomain A` is compact in `Fin n → ℝ`. -/
lemma isCompact_potentialDomain {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    IsCompact (potentialDomain A) :=
  (isCompact_pi_infinite fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_potentialDomain A)
    fun _ hz ↦ ((mem_potentialDomain_iff A).mp hz).1

/-- For `4 ≤ n`, the origin belongs to `potentialDomain A`. -/
lemma zero_mem_potentialDomain {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hn : 4 ≤ n) :
    (0 : Fin n → ℝ) ∈ potentialDomain A := by
  rw [mem_potentialDomain_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, fun _ ↦ ?_⟩
  · change 4 ≤ residualSq (fun _ : Fin n ↦ (0 : ℝ))
    rw [residualSq_zero]
    exact_mod_cast hn
  · simpa using targetDelta_nonneg d n

end PotentialDomain

/-! ### 3. Extended Reciprocal-Sinh Potential and Lower Semicontinuity -/

section ExtendedPotential

/-- Extended scalar potential $\phi : \mathbb{R} \to [0, \infty]$ taking $\infty$ on
$(-\infty, 0]$. -/
noncomputable def phiExt (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (phi t) else ⊤

/-- Explicit definitional formula for `phiExt`. -/
lemma phiExt_def (t : ℝ) :
    phiExt t = if 0 < t then ENNReal.ofReal (phi t) else ⊤ := by
  rfl

/-- Evaluation of `phiExt` at a positive real input. -/
@[simp] lemma phiExt_of_pos {t : ℝ} (ht : 0 < t) : phiExt t = ENNReal.ofReal (phi t) := by
  rw [phiExt_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `phiExt` at a nonpositive real input. -/
@[simp] lemma phiExt_of_nonpos {t : ℝ} (ht : t ≤ 0) : phiExt t = ⊤ := by
  rw [phiExt_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt]

/-- Extended potential $\Phi(z) \in [0, \infty]$, equal to $0$ when $R(z) \le 4$. -/
noncomputable def potentialPhi {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    (z : Fin n → ℝ) : ℝ≥0∞ :=
  if 0 < residualSq z - 4 then
    (ENNReal.ofReal (residualSq z - 4))⁻¹ *
      ∑ i : Fin m, phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4))
  else 0

/-- Explicit definitional formula for `potentialPhi`. -/
lemma potentialPhi_def {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ) (z : Fin n → ℝ) :
    potentialPhi a Δ z = if 0 < residualSq z - 4 then
      (ENNReal.ofReal (residualSq z - 4))⁻¹ *
        ∑ i : Fin m, phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4))
    else 0 := by
  rfl

/-- When `residualSq z ≤ 4`, `potentialPhi` takes the value `0`. -/
@[simp] lemma potentialPhi_of_residualSq_le_four {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    {z : Fin n → ℝ} (hz : residualSq z ≤ 4) :
    potentialPhi a Δ z = 0 := by
  rw [potentialPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]

private lemma potentialPhi_of_sub_pos {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    {z : Fin n → ℝ} (hs : 0 < residualSq z - 4) :
    potentialPhi a Δ z = (ENNReal.ofReal (residualSq z - 4))⁻¹ *
      ∑ i : Fin m, phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) := by
  rw [potentialPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- When `0 < residualSq z - 4` and every row gap is strictly positive, `potentialPhi` equals
`ENNReal.ofReal (smoothPotential a Δ z)`. -/
lemma potentialPhi_eq_ofReal_smoothPotential {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    {z : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ) :
    potentialPhi a Δ z = ENNReal.ofReal (smoothPotential a Δ z) := by
  have hsqrt_pos : 0 < Real.sqrt (residualSq z - 4) := Real.sqrt_pos.mpr hs
  have hq_pos : ∀ i : Fin m,
      0 < (Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4) := fun i ↦
    div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
  have hsum : ∑ i : Fin m,
        phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) =
      ENNReal.ofReal (∑ i : Fin m,
        phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4))) := by
    simp_rw [fun i ↦ phiExt_of_pos (hq_pos i)]
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (phi_pos (hq_pos i)).le).symm
  rw [potentialPhi_of_sub_pos a Δ hs, hsum, ← ENNReal.ofReal_inv_of_pos hs,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), smoothPotential_def, one_div]

private lemma potentialPhi_eq_top_of_row_ge {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    {z : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    {i₀ : Fin m} (hi₀ : Δ ≤ ∑ j : Fin n, a i₀ j * z j) :
    potentialPhi a Δ z = ⊤ := by
  have hsqrt_pos : 0 < Real.sqrt (residualSq z - 4) := Real.sqrt_pos.mpr hs
  have hq_nonpos : (Δ - ∑ j : Fin n, a i₀ j * z j) / Real.sqrt (residualSq z - 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi₀) hsqrt_pos.le
  have hterm : phiExt ((Δ - ∑ j : Fin n, a i₀ j * z j) / Real.sqrt (residualSq z - 4)) = ⊤ :=
    phiExt_of_nonpos hq_nonpos
  have hsum_top : ∑ i : Fin m,
      phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) = ⊤ :=
    top_le_iff.mp <| hterm ▸ Finset.single_le_sum
      (f := fun i ↦ phiExt ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
  have hinv_ne : (ENNReal.ofReal (residualSq z - 4))⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.ofReal_ne_top
  rw [potentialPhi_of_sub_pos a Δ hs, hsum_top, ENNReal.mul_top hinv_ne]

private lemma forall_row_dot_lt_of_potentialPhi_lt_top {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {Δ : ℝ} {z : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hlt : potentialPhi a Δ z < ⊤) :
    ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ := by
  intro i
  by_contra! hi
  have htop := potentialPhi_eq_top_of_row_ge a Δ hs hi
  rw [htop] at hlt
  exact lt_irrefl ⊤ hlt

/-- At the origin, `potentialPhi (doubledRows A) (targetDelta d n) 0 < 1` for `1 ≤ d`
and `4 < n`. -/
theorem potentialPhi_zero_lt_one {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hd : 1 ≤ d) (hn : 4 < n) :
    potentialPhi (doubledRows A) (targetDelta d n) (0 : Fin n → ℝ) < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hres0 : residualSq (0 : Fin n → ℝ) = n := by
    change residualSq (fun _ : Fin n ↦ (0 : ℝ)) = n
    exact residualSq_zero
  have hs0 : 0 < residualSq (0 : Fin n → ℝ) - 4 := by
    rw [hres0]
    have h4n : (4 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hΔ : 0 < targetDelta d n := targetDelta_pos hd (by omega)
  have hgap0 : ∀ i : Fin (2 * d),
      ∑ j : Fin n, doubledRows A i j * (0 : Fin n → ℝ) j < targetDelta d n := by
    intro i
    simpa using hΔ
  rw [potentialPhi_eq_ofReal_smoothPotential (doubledRows A) (targetDelta d n) hs0 hgap0]
  have hsmooth0 : smoothPotential (doubledRows A) (targetDelta d n) (0 : Fin n → ℝ) =
      (2 * (d : ℝ)) * (((n : ℝ) - 4)⁻¹ *
        phi (targetDelta d n / Real.sqrt ((n : ℝ) - 4))) := by
    rw [smoothPotential_def, hres0]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    push_cast
    ring
  have h4n : (4 : ℝ) < n := by exact_mod_cast hn
  have hmono := strictMonoOn_inv_mul_phi_div_sqrt hΔ
    (Set.mem_Ioi.mpr (sub_pos.mpr h4n))
    (Set.mem_Ioi.mpr hn_pos)
    (by linarith)
  have hval_n : (2 * (d : ℝ)) * ((n : ℝ)⁻¹ * phi (targetDelta d n / Real.sqrt n)) = 1 := by
    rw [phi_def]
    have harg :
        (targetDelta d n / Real.sqrt n) ^ 2 / 3 = Real.arsinh (10 * (d : ℝ) / (n : ℝ)) := by
      rw [div_pow, targetDelta_sq, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [harg, Real.sinh_arsinh]
    field_simp [hd_pos.ne', hn_pos.ne']
    norm_num
  have hlt_one : smoothPotential (doubledRows A) (targetDelta d n) (0 : Fin n → ℝ) < 1 := by
    rw [hsmooth0, ← hval_n]
    exact mul_lt_mul_of_pos_left hmono (by positivity)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt_one

private lemma continuousAt_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousWithinAt_potentialPhi_of_pos {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    {z : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j < targetDelta d n) :
    ContinuousWithinAt (potentialPhi (doubledRows A) (targetDelta d n))
      (potentialDomain A) z := by
  let a := doubledRows A
  let Δ := targetDelta d n
  let U : Set (Fin n → ℝ) :=
    {w | 0 < residualSq w - 4 ∧ ∀ i : Fin (2 * d), ∑ j : Fin n, a i j * w j < Δ}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {w : Fin n → ℝ | 0 < residualSq w - 4} :=
      isOpen_Ioi.preimage (continuous_residualSq.sub continuous_const)
    have h2 : IsOpen {w : Fin n → ℝ | ∀ i : Fin (2 * d), ∑ j : Fin n, a i j * w j < Δ} := by
      rw [show {w : Fin n → ℝ | ∀ i : Fin (2 * d), ∑ j : Fin n, a i j * w j < Δ} =
          ⋂ i : Fin (2 * d), (fun w : Fin n → ℝ ↦ ∑ j : Fin n, a i j * w j) ⁻¹' Set.Iio Δ by
        ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (by fun_prop)
    exact h1.inter h2
  have hzU : z ∈ U := ⟨hs, hgap⟩
  have hev_eq : ∀ᶠ w in nhds z,
      ENNReal.ofReal (smoothPotential a Δ w) = potentialPhi a Δ w := by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact (potentialPhi_eq_ofReal_smoothPotential a Δ hw.1 hw.2).symm
  have hs_ne : residualSq z - 4 ≠ 0 := hs.ne'
  have hcont_smooth : ContinuousAt (fun w : Fin n → ℝ ↦ smoothPotential a Δ w) z := by
    rw [show (fun w : Fin n → ℝ ↦ smoothPotential a Δ w) =
        fun w ↦ (1 / (residualSq w - 4)) *
          ∑ i : Fin (2 * d),
            phi ((Δ - ∑ j : Fin n, a i j * w j) / Real.sqrt (residualSq w - 4)) from
      funext (smoothPotential_def a Δ)]
    have hcont_inv : ContinuousAt (fun w : Fin n → ℝ ↦ 1 / (residualSq w - 4)) z :=
      continuousAt_const.div (continuous_residualSq.continuousAt.sub continuousAt_const) hs_ne
    have hcont_sum : ContinuousAt
        (fun w : Fin n → ℝ ↦
          ∑ i : Fin (2 * d),
            phi ((Δ - ∑ j : Fin n, a i j * w j) / Real.sqrt (residualSq w - 4))) z := by
      refine continuousAt_sum_finset Finset.univ fun i _ ↦ ?_
      have hsqrt_pos : 0 < Real.sqrt (residualSq z - 4) := Real.sqrt_pos.mpr hs
      have hq_pos : 0 < (Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4) :=
        div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
      have hcont_lin : Continuous fun w : Fin n → ℝ ↦ ∑ j : Fin n, a i j * w j := by fun_prop
      have hcont_q : ContinuousAt
          (fun w : Fin n → ℝ ↦
            (Δ - ∑ j : Fin n, a i j * w j) / Real.sqrt (residualSq w - 4)) z :=
        (continuousAt_const.sub hcont_lin.continuousAt).div
          ((continuous_residualSq.continuousAt.sub continuousAt_const).sqrt) hsqrt_pos.ne'
      exact ContinuousAt.comp (g := phi)
        (continuousOn_phi_Ioi.continuousAt (Ioi_mem_nhds hq_pos)) hcont_q
    exact hcont_inv.mul hcont_sum
  have hcont_at : ContinuousAt (potentialPhi a Δ) z :=
    (ENNReal.continuous_ofReal.continuousAt.comp hcont_smooth).congr hev_eq
  exact hcont_at.continuousWithinAt

/-- Lower semicontinuity of `potentialPhi (doubledRows A) (targetDelta d n)` on
`potentialDomain A`. -/
theorem lowerSemicontinuousOn_potentialPhi {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    LowerSemicontinuousOn (potentialPhi (doubledRows A) (targetDelta d n))
      (potentialDomain A) := by
  rw [lowerSemicontinuousOn_iff]
  intro z hz
  rw [lowerSemicontinuousWithinAt_iff]
  intro y hy
  by_cases hs : 0 < residualSq z - 4
  · by_cases hgap : ∀ i : Fin (2 * d), ∑ j : Fin n, doubledRows A i j * z j < targetDelta d n
    · exact (continuousWithinAt_potentialPhi_of_pos A hs hgap).lowerSemicontinuousWithinAt y hy
    · push Not at hgap
      obtain ⟨i₀, hi₀⟩ := hgap
      have hi₀_eq : ∑ j : Fin n, doubledRows A i₀ j * z j = targetDelta d n :=
        le_antisymm (((mem_potentialDomain_iff A).mp hz).2.2 i₀) hi₀
      have htop : potentialPhi (doubledRows A) (targetDelta d n) z = ⊤ :=
        potentialPhi_eq_top_of_row_ge (doubledRows A) (targetDelta d n) hs hi₀
      have hy_top : y < ⊤ := htop ▸ hy
      let s₀ : ℝ := residualSq z - 4
      let M : ℝ := 2 * s₀ * y.toReal + 1
      have hev_M : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), M < phi t :=
        tendsto_phi_nhdsGT_zero.eventually (Filter.eventually_gt_atTop M)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_M
      have hcont_s : ContinuousAt (fun w : Fin n → ℝ ↦ residualSq w - 4) z :=
        continuous_residualSq.continuousAt.sub continuousAt_const
      have hev_s_lo : ∀ᶠ w in nhds z, s₀ / 2 < residualSq w - 4 :=
        hcont_s.eventually (Ioi_mem_nhds (by dsimp only [s₀]; linarith))
      have hev_s_hi : ∀ᶠ w in nhds z, residualSq w - 4 < 2 * s₀ :=
        hcont_s.eventually (Iio_mem_nhds (by dsimp only [s₀]; linarith))
      let q : (Fin n → ℝ) → ℝ := fun w ↦
        (targetDelta d n - ∑ j : Fin n, doubledRows A i₀ j * w j) / Real.sqrt (residualSq w - 4)
      have hcont_lin : Continuous fun w : Fin n → ℝ ↦
          ∑ j : Fin n, doubledRows A i₀ j * w j := by
        fun_prop
      have hcont_q : ContinuousAt q z :=
        (continuousAt_const.sub hcont_lin.continuousAt).div
          (hcont_s.sqrt) (Real.sqrt_pos.mpr hs).ne'
      have hqz : q z = 0 := by
        dsimp only [q]
        rw [hi₀_eq, sub_self, zero_div]
      have hev_q : ∀ᶠ w in nhds z, q w < δ :=
        hcont_q.eventually (Iio_mem_nhds (by rw [hqz]; exact hδ_pos))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_s_lo,
        nhdsWithin_le_nhds hev_s_hi, nhdsWithin_le_nhds hev_q] with
        w hw_dom hsw_lo hsw_hi hqw_lt
      have hsw_pos : 0 < residualSq w - 4 := lt_trans (by positivity) hsw_lo
      have hsqrt_pos : 0 < Real.sqrt (residualSq w - 4) := Real.sqrt_pos.mpr hsw_pos
      have hgap_nn : 0 ≤ targetDelta d n - ∑ j : Fin n, doubledRows A i₀ j * w j :=
        sub_nonneg.mpr (((mem_potentialDomain_iff A).mp hw_dom).2.2 i₀)
      by_cases hgap_zero : targetDelta d n - ∑ j : Fin n, doubledRows A i₀ j * w j = 0
      · have hw_top : potentialPhi (doubledRows A) (targetDelta d n) w = ⊤ :=
          potentialPhi_eq_top_of_row_ge (doubledRows A) (targetDelta d n) hsw_pos (by linarith)
        rw [hw_top]
        exact hy_top
      · have hgap_pos : 0 < targetDelta d n - ∑ j : Fin n, doubledRows A i₀ j * w j :=
          lt_of_le_of_ne hgap_nn (Ne.symm hgap_zero)
        have hqw_pos : 0 < q w := div_pos hgap_pos hsqrt_pos
        have hqw_mem : q w ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
          ⟨Metric.mem_ball.mpr
              (by rw [Real.dist_eq, sub_zero, abs_of_pos hqw_pos]; exact hqw_lt),
            hqw_pos⟩
        have hphi_gt : M < phi (q w) := hδ hqw_mem
        have hinv_le : (2 * s₀)⁻¹ ≤ (residualSq w - 4)⁻¹ :=
          inv_anti₀ hsw_pos hsw_hi.le
        have hphi_pos : 0 < phi (q w) := phi_pos hqw_pos
        have hy_real_lt : y.toReal < (residualSq w - 4)⁻¹ * phi (q w) := by
          have hy_nn : 0 ≤ y.toReal := ENNReal.toReal_nonneg
          have h1 : y.toReal = (2 * s₀)⁻¹ * (2 * s₀ * y.toReal) :=
            (inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hs.ne') y.toReal).symm
          have h2 : (2 * s₀)⁻¹ * (2 * s₀ * y.toReal) < (2 * s₀)⁻¹ * phi (q w) := by
            refine mul_lt_mul_of_pos_left
              (by dsimp only [M] at hphi_gt; linarith) (by positivity)
          have h3 : (2 * s₀)⁻¹ * phi (q w) ≤ (residualSq w - 4)⁻¹ * phi (q w) :=
            mul_le_mul_of_nonneg_right hinv_le hphi_pos.le
          linarith
        have hterm_pos : 0 < (residualSq w - 4)⁻¹ * phi (q w) :=
          mul_pos (inv_pos.mpr hsw_pos) hphi_pos
        have hy_eq : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy_top.ne).symm
        calc y = ENNReal.ofReal y.toReal := hy_eq
          _ < ENNReal.ofReal ((residualSq w - 4)⁻¹ * phi (q w)) :=
              (ENNReal.ofReal_lt_ofReal_iff hterm_pos).mpr hy_real_lt
          _ = (ENNReal.ofReal (residualSq w - 4))⁻¹ * ENNReal.ofReal (phi (q w)) := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr hsw_pos.le),
                ENNReal.ofReal_inv_of_pos hsw_pos]
          _ = (ENNReal.ofReal (residualSq w - 4))⁻¹ * phiExt (q w) := by
              rw [phiExt_of_pos hqw_pos]
          _ ≤ (ENNReal.ofReal (residualSq w - 4))⁻¹ * ∑ i : Fin (2 * d),
                phiExt ((targetDelta d n - ∑ j : Fin n, doubledRows A i j * w j) /
                  Real.sqrt (residualSq w - 4)) := by
              gcongr
              exact Finset.single_le_sum
                (f := fun i ↦ phiExt
                  ((targetDelta d n - ∑ j : Fin n, doubledRows A i j * w j) /
                    Real.sqrt (residualSq w - 4)))
                (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
          _ = potentialPhi (doubledRows A) (targetDelta d n) w := by
              rw [potentialPhi_of_sub_pos (doubledRows A) (targetDelta d n) hsw_pos]
  · rw [potentialPhi_of_residualSq_le_four (doubledRows A) (targetDelta d n) (by linarith)]
      at hy
    exact absurd hy (not_lt_of_ge zero_le)

end ExtendedPotential

/-! ### 4. Minimizers Have Residual Four -/

section FractionalMinimizer

/-- For `4 ≤ n`, `potentialPhi (doubledRows A) (targetDelta d n)` attains a minimum on
`potentialDomain A`. -/
theorem exists_isMinOn_potentialPhi {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hn : 4 ≤ n) :
    ∃ z ∈ potentialDomain A,
      IsMinOn (potentialPhi (doubledRows A) (targetDelta d n)) (potentialDomain A) z :=
  (lowerSemicontinuousOn_potentialPhi A).exists_isMinOn ⟨0, zero_mem_potentialDomain A hn⟩
    (isCompact_potentialDomain A)

private lemma residualSq_le_card_freeCoords {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) :
    residualSq z ≤ ((Finset.univ.filter fun j : Fin n ↦ |z j| < 1).card : ℝ) := by
  let J := Finset.univ.filter fun j : Fin n ↦ |z j| < 1
  rw [residualSq_def, show (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) by simp, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ |z j| < 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(|z j| < 1)), (1 - z j ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : 1 ≤ |z j| := by simpa using (Finset.mem_filter.mp hj).2
    have hle : |z j| ≤ 1 := abs_le.mpr (hz j)
    have habs : |z j| = 1 := le_antisymm hle hnot
    have hsq : z j ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    linarith
  rw [hzero, add_zero]
  calc ∑ j ∈ J, (1 - z j ^ 2)
      ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by linarith [sq_nonneg (z j)]
    _ = (J.card : ℝ) := by simp

private lemma finrank_orth_free_subspace_ge {n : ℕ} (z : Fin n → ℝ) (J : Finset (Fin n))
    (hJ : 1 ≤ J.card) :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {v | ∀ j : Fin n, j ∉ J → v.ofLp j = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hu hv j hj ↦ by simp [hu j hj, hv j hj]
        smul_mem' := fun c _ hv j hj ↦ by simp [hv j hj] }
    let f : W →ₗ[ℝ] ℝ := (innerSL ℝ (WithLp.toLp 2 z)).toLinearMap.comp W.subtype
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.map W.subtype (LinearMap.ker f)
    (J.card : ℝ) - 1 ≤ (Module.finrank ℝ V : ℝ) := by
  intro W f V
  let e : W ≃ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v j ↦ v.1.ofLp j.1
      map_add' := fun u v ↦ by ext j; rfl
      map_smul' := fun c v ↦ by ext j; rfl
      invFun := fun x ↦ ⟨WithLp.toLp 2 fun j ↦ if hj : j ∈ J then x ⟨j, hj⟩ else 0,
        fun j hj ↦ by simp [hj]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun j ↦ by
        by_cases hj : j ∈ J
        · simp [hj]
        · simp [hj, v.2 j hj]
      right_inv := fun x ↦ funext fun j ↦ by simp [j.2] }
  have hfinW : Module.finrank ℝ W = J.card := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hfinV : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.ker f) :=
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
      (LinearMap.ker f)).symm.finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le (LinearMap.range f)).trans_eq (Module.finrank_self ℝ)
  have hle_nat : J.card - 1 ≤ Module.finrank ℝ V := by
    rw [hfinV]
    omega
  have hle_real : ((J.card - 1 : ℕ) : ℝ) ≤ (Module.finrank ℝ V : ℝ) := by
    exact_mod_cast hle_nat
  rwa [Nat.cast_sub hJ, Nat.cast_one] at hle_real

/-- For `1 ≤ d` and `4 < n`, every minimizer `z` of `potentialPhi` on `potentialDomain A`
satisfies `‖A.mulVec z‖ ≤ targetDelta d n` and `residualSq z = 4`. -/
theorem residualSq_eq_four_of_isMinOn {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ}
    (hA : IsCubeMatrix A) (hd : 1 ≤ d) (hn : 4 < n) {z : Fin n → ℝ}
    (hz : z ∈ potentialDomain A)
    (hmin : IsMinOn (potentialPhi (doubledRows A) (targetDelta d n)) (potentialDomain A) z) :
    ‖A.mulVec z‖ ≤ targetDelta d n ∧ residualSq z = 4 := by
  have hz_dom := (mem_potentialDomain_iff A).mp hz
  refine ⟨(norm_mulVec_le_iff_doubledRows A z (targetDelta_nonneg d n)).mpr hz_dom.2.2, ?_⟩
  by_contra! hne
  have hs : 0 < residualSq z - 4 := sub_pos.mpr (lt_of_le_of_ne hz_dom.2.1 hne.symm)
  have hphi_lt_one : potentialPhi (doubledRows A) (targetDelta d n) z < 1 :=
    (hmin (zero_mem_potentialDomain A hn.le)).trans_lt (potentialPhi_zero_lt_one A hd hn)
  have hgap : ∀ i : Fin (2 * d),
      ∑ j : Fin n, doubledRows A i j * z j < targetDelta d n :=
    forall_row_dot_lt_of_potentialPhi_lt_top hs (hphi_lt_one.trans ENNReal.one_lt_top)
  rw [potentialPhi_eq_ofReal_smoothPotential (doubledRows A) (targetDelta d n) hs hgap,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hphi_lt_one
  let s : ℝ := residualSq z - 4
  let q : Fin (2 * d) → ℝ := fun i ↦
    (targetDelta d n - ∑ j : Fin n, doubledRows A i j * z j) / Real.sqrt s
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hq_pos : ∀ i : Fin (2 * d), 0 < q i := fun i ↦ div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ |z j| < 1
  have hs_le_J : s ≤ (J.card : ℝ) - 4 := by
    have hres_le := residualSq_le_card_freeCoords hz_dom.1
    dsimp only [s, J]
    linarith
  have hJ_gt4 : (4 : ℝ) < (J.card : ℝ) := by linarith
  have hJ_pos_nat : 1 ≤ J.card := by
    have h4 : (4 : ℕ) < J.card := by exact_mod_cast hJ_gt4
    omega
  have hJ_pos : (0 : ℝ) < J.card := by positivity
  have hsum_phi_lt : ∑ i : Fin (2 * d), phi (q i) < (J.card : ℝ) - 4 := by
    have hsm := (mul_lt_mul_of_pos_left hphi_lt_one hs).trans_le (mul_one s).le
    rw [smoothPotential_def, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at hsm
    exact hsm.trans_le hs_le_J
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {v | ∀ j : Fin n, j ∉ J → v.ofLp j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv j hj ↦ by simp [hu j hj, hv j hj]
      smul_mem' := fun c _ hv j hj ↦ by simp [hv j hj] }
  let f : W →ₗ[ℝ] ℝ := (innerSL ℝ (WithLp.toLp 2 z)).toLinearMap.comp W.subtype
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.map W.subtype (LinearMap.ker f)
  have hV_supp : ∀ v ∈ V, ∀ j : Fin n, j ∉ J → v.ofLp j = 0 := by
    rintro v ⟨w, _, rfl⟩ j hj
    exact w.2 j hj
  have hV_orth : ∀ v ∈ V, ∑ j : Fin n, z j * v.ofLp j = 0 := by
    rintro v ⟨w, hw_ker, rfl⟩
    have h0 : inner ℝ (WithLp.toLp 2 z) w.1 = 0 := by
      simpa [f] using hw_ker
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
  have hV_localMin : ∀ v ∈ V, IsLocalMin
      (fun lam : ℝ ↦
        smoothPotential (doubledRows A) (targetDelta d n) (z + lam • v.ofLp)) 0 := by
    intro v hv
    have hev_box : ∀ᶠ lam : ℝ in nhds (0 : ℝ),
        ∀ j : Fin n, (z + lam • v.ofLp) j ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ J
      · have hj_abs : |z j| < 1 := (Finset.mem_filter.mp hj).2
        have hj_ioo : z j ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hj_abs
        have hcont_j : ContinuousAt (fun lam : ℝ ↦ z j + lam * v.ofLp j) 0 := by fun_prop
        filter_upwards [hcont_j.eventually (isOpen_Ioo.mem_nhds (by simpa using hj_ioo))] with
          lam hlam
        exact Set.Ioo_subset_Icc_self hlam
      · have hvj : v.ofLp j = 0 := hV_supp v hv j hj
        refine Filter.Eventually.of_forall fun lam ↦ ?_
        simpa [hvj] using hz_dom.1 j
    have hev_res : ∀ᶠ lam : ℝ in nhds (0 : ℝ), 0 < residualSq (z + lam • v.ofLp) - 4 := by
      have hcont_r : ContinuousAt (fun lam : ℝ ↦ residualSq (z + lam • v.ofLp) - 4) 0 := by
        have h1 : Continuous (fun lam : ℝ ↦ z + lam • v.ofLp) := by fun_prop
        exact (continuous_residualSq.continuousAt.comp h1.continuousAt).sub continuousAt_const
      exact hcont_r.eventually (Ioi_mem_nhds (by simpa using hs))
    have hev_rows : ∀ᶠ lam : ℝ in nhds (0 : ℝ), ∀ i : Fin (2 * d),
        ∑ j : Fin n, doubledRows A i j * (z + lam • v.ofLp) j < targetDelta d n := by
      rw [Filter.eventually_all]
      intro i
      have hcont_i : Continuous
          (fun lam : ℝ ↦ ∑ j : Fin n, doubledRows A i j * (z j + lam * v.ofLp j)) := by
        fun_prop
      exact hcont_i.continuousAt.eventually (Iio_mem_nhds (by simpa using hgap i))
    filter_upwards [hev_box, hev_res, hev_rows] with lam hbox hres hrows
    have hmem : z + lam • v.ofLp ∈ potentialDomain A :=
      (mem_potentialDomain_iff A).mpr ⟨hbox, by linarith, fun i ↦ (hrows i).le⟩
    have hle : potentialPhi (doubledRows A) (targetDelta d n) z ≤
        potentialPhi (doubledRows A) (targetDelta d n) (z + lam • v.ofLp) := hmin hmem
    rw [potentialPhi_eq_ofReal_smoothPotential (doubledRows A) (targetDelta d n) hs hgap,
      potentialPhi_eq_ofReal_smoothPotential (doubledRows A) (targetDelta d n) hres hrows]
      at hle
    have hsqrt_lam : 0 < Real.sqrt (residualSq (z + lam • v.ofLp) - 4) := Real.sqrt_pos.mpr hres
    have hsmooth_nn :
        0 ≤ smoothPotential (doubledRows A) (targetDelta d n) (z + lam • v.ofLp) := by
      rw [smoothPotential_def]
      refine mul_nonneg (one_div_nonneg.mpr hres.le) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact (phi_pos (div_pos (sub_pos.mpr (hrows i)) hsqrt_lam)).le
    simpa using (ENNReal.ofReal_le_ofReal_iff hsmooth_nn).mp hle
  let w : Fin (2 * d) → ℝ := fun i ↦ deriv (deriv phi) (q i)
  have hw : ∀ i, 0 ≤ w i := fun i ↦ (deriv2_phi_pos (hq_pos i)).le
  let L : ℝ := ∑ i : Fin (2 * d), psi (q i)
  have h2d_ne : (Finset.univ : Finset (Fin (2 * d))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hL_pos : 0 < L := Finset.sum_pos (fun i _ ↦ psi_pos (hq_pos i)) h2d_ne
  have hcurv : ∀ v ∈ V,
      L * ‖v‖ ^ 2 ≤
        ∑ i : Fin (2 * d), w i * (inner ℝ (WithLp.toLp 2 (doubledRowsMatrix A i)) v) ^ 2 := by
    intro v hv
    have hquad := quadratic_lower_bound_of_isLocalMin_smoothPotential (doubledRows A)
      (targetDelta d n) hs hgap (hV_orth v hv) (hV_localMin v hv)
    have hnorm : ‖v‖ ^ 2 = ∑ j : Fin n, v.ofLp j ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hinner : ∀ i : Fin (2 * d),
        inner ℝ (WithLp.toLp 2 (doubledRowsMatrix A i)) v =
          ∑ j : Fin n, doubledRows A i j * v.ofLp j := fun i ↦ by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        doubledRowsMatrix_apply, mul_comm]
    calc L * ‖v‖ ^ 2
        = (∑ i : Fin (2 * d), psi (q i)) * ∑ j : Fin n, v.ofLp j ^ 2 := by rw [hnorm]
      _ = ∑ i : Fin (2 * d), psi (q i) * ∑ j : Fin n, v.ofLp j ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin (2 * d), w i * (∑ j : Fin n, doubledRows A i j * v.ofLp j) ^ 2 := hquad
      _ = ∑ i : Fin (2 * d), w i * (inner ℝ (WithLp.toLp 2 (doubledRowsMatrix A i)) v) ^ 2 := by
          simp_rw [hinner]
  have hcap := dim_subspace_le_capped_sum
    (fun i j ↦ by rw [doubledRowsMatrix_apply]; exact doubledRows_mem_Icc hA i j)
    V J hV_supp hw hL_pos hcurv
  have hdim_ge : (J.card : ℝ) - 1 ≤ (Module.finrank ℝ V : ℝ) :=
    finrank_orth_free_subspace_ge z J hJ_pos_nat
  let θ : ℝ := L / (J.card : ℝ)
  have hθ_pos : 0 < θ := div_pos hL_pos hJ_pos
  have hmin_sum : ∑ i : Fin (2 * d), min (w i) θ ≤
      (3 / 4) * L + (1 / 4) * θ * ∑ i : Fin (2 * d), phi (q i) := by
    calc ∑ i : Fin (2 * d), min (w i) θ
        ≤ ∑ i : Fin (2 * d), ((3 / 4) * psi (q i) + (1 / 4) * θ * phi (q i)) :=
          Finset.sum_le_sum fun i _ ↦ min_deriv2_phi_le (hq_pos i) hθ_pos
      _ = (3 / 4) * L + (1 / 4) * θ * ∑ i : Fin (2 * d), phi (q i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hchain : (J.card : ℝ) - 1 ≤
      ((J.card : ℝ) / L) * ((3 / 4) * L + (1 / 4) * θ * ∑ i : Fin (2 * d), phi (q i)) := by
    refine hdim_ge.trans (hcap.trans ?_)
    exact mul_le_mul_of_nonneg_left hmin_sum (by positivity)
  have hsimp : ((J.card : ℝ) / L) * ((3 / 4) * L + (1 / 4) * θ * ∑ i : Fin (2 * d), phi (q i)) =
      (3 / 4) * (J.card : ℝ) + (1 / 4) * ∑ i : Fin (2 * d), phi (q i) := by
    dsimp only [θ]
    field_simp [hL_pos.ne', hJ_pos.ne']
  rw [hsimp] at hchain
  linarith

end FractionalMinimizer

/-! ### 5. Three Standard Deviations Upper Bound -/

section UpperBoundTheorems

/-- For all `d, n : ℕ` and every cube matrix `A ∈ [-1, 1]^{d × n}`, there exists a sign vector
`x ∈ {-1, 1}^n` with `‖A.mulVec x‖ ≤ √(3n arsinh(10d/n)) + 4`. -/
theorem exists_signVector_norm_mulVec_le {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ}
    (hA : IsCubeMatrix A) :
    ∃ x : Fin n → ℝ, Discrepancy.IsSignVector x ∧
      ‖A.mulVec x‖ ≤ Real.sqrt (3 * (n : ℝ) * Real.arsinh (10 * (d : ℝ) / (n : ℝ))) + 4 := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n), ?_⟩
    have hnorm0 : ‖A.mulVec (fun _ ↦ (1 : ℝ))‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      rw [pi_norm_le_iff_of_nonneg le_rfl]
      intro i
      exact Fin.elim0 i
    rw [hnorm0, ← targetDelta_def 0 n]
    linarith [targetDelta_nonneg 0 n]
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    by_cases hn4 : n ≤ 4
    · refine ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n), ?_⟩
      have hnorm4 : ‖A.mulVec (fun _ ↦ (1 : ℝ))‖ ≤ 4 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin n, A i j * 1|
            ≤ ∑ j : Fin n, |A i j * 1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [mul_one]; exact abs_le.mpr (isCubeMatrix_iff.mp hA i j)
          _ = (n : ℝ) := by simp
          _ ≤ 4 := by exact_mod_cast hn4
      rw [← targetDelta_def d n]
      linarith [targetDelta_nonneg d n]
    · have hn : 4 < n := Nat.lt_of_not_ge hn4
      obtain ⟨z, hz, hmin⟩ := exists_isMinOn_potentialPhi A hn.le
      obtain ⟨hAz, hRz⟩ := residualSq_eq_four_of_isMinOn hA hd hn hz hmin
      refine ⟨nearestSignRound z, isSignVector_nearestSignRound z, ?_⟩
      have hround :=
        norm_mulVec_nearestSignRound_le (isCubeMatrix_iff.mp hA)
          ((mem_potentialDomain_iff A).mp hz).1
      rw [← targetDelta_def d n]
      linarith

/-- Matrix discrepancy bound `matrixDisc A ≤ √(3n arsinh(10d/n)) + 4` for cube matrices. -/
theorem matrixDisc_le_targetDelta_add_four {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ}
    (hA : IsCubeMatrix A) :
    matrixDisc A ≤ Real.sqrt (3 * (n : ℝ) * Real.arsinh (10 * (d : ℝ) / (n : ℝ))) + 4 := by
  obtain ⟨x, hx, hbound⟩ := exists_signVector_norm_mulVec_le hA
  exact (matrixDisc_le_norm_mulVec A hx).trans hbound

/-- For every `n : ℕ`, $D_n \le \sqrt{3\mathrm{arsinh}(10)} + 4 / \sqrt{n}$. -/
theorem maxCubeDiscRatio_le_arsinh (n : ℕ) :
    maxCubeDiscRatio n ≤ Real.sqrt (3 * Real.arsinh 10) + 4 / Real.sqrt n := by
  obtain ⟨A, hA, hEq⟩ := exists_isCubeMatrix_div_sqrt_eq_maxCubeDiscRatio n
  rw [← hEq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, add_zero]
    exact Real.sqrt_nonneg _
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hdisc := matrixDisc_le_targetDelta_add_four hA
    rw [mul_div_cancel_right₀ (10 : ℝ) hn_pos.ne',
      show 3 * (n : ℝ) * Real.arsinh 10 = (n : ℝ) * (3 * Real.arsinh 10) by ring,
      Real.sqrt_mul hn_pos.le] at hdisc
    have hdiv := div_le_div_of_nonneg_right hdisc hsqrt_pos.le
    rwa [add_div, mul_div_cancel_left₀ _ hsqrt_pos.ne'] at hdiv

/-- Sign-matrix discrepancy ratio bound
$D_n^\pm \le \sqrt{3\mathrm{arsinh}(10)} + 4 / \sqrt{n}$. -/
theorem maxSignDiscRatio_le_arsinh (n : ℕ) :
    maxSignDiscRatio n ≤ Real.sqrt (3 * Real.arsinh 10) + 4 / Real.sqrt n :=
  (maxSignDiscRatio_le_maxCubeDiscRatio n).trans (maxCubeDiscRatio_le_arsinh n)

/-- Strict numerical bound $\sqrt{3\mathrm{arsinh}(10)} < 2.9992$. -/
theorem sqrt_three_arsinh_ten_lt : Real.sqrt (3 * Real.arsinh 10) < (2.9992 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  have harsinh_lt : Real.arsinh 10 < (2.9984 : ℝ) := by
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hexp3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    have hexp_sub : (0.9984 : ℝ) ≤ Real.exp (-0.0016 : ℝ) := by
      linarith [Real.add_one_le_exp (-0.0016 : ℝ)]
    have hexp_pos : (20.05 : ℝ) < Real.exp (2.9984 : ℝ) := by
      rw [show (2.9984 : ℝ) = 3 + (-0.0016 : ℝ) by norm_num, Real.exp_add]
      have h1 :
          (2.7182818283 : ℝ) ^ 3 * (0.9984 : ℝ) < Real.exp 3 * Real.exp (-0.0016 : ℝ) := by
        have hmul1 : (2.7182818283 : ℝ) ^ 3 * (0.9984 : ℝ) ≤
            (2.7182818283 : ℝ) ^ 3 * Real.exp (-0.0016 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_sub (by norm_num)
        have hmul2 : (2.7182818283 : ℝ) ^ 3 * Real.exp (-0.0016 : ℝ) <
            Real.exp 3 * Real.exp (-0.0016 : ℝ) :=
          mul_lt_mul_of_pos_right hexp3 (Real.exp_pos _)
        exact hmul1.trans_lt hmul2
      linarith [show (20.05 : ℝ) < (2.7182818283 : ℝ) ^ 3 * (0.9984 : ℝ) by norm_num]
    have hexp_neg : Real.exp (-2.9984 : ℝ) < (0.05 : ℝ) := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  linarith

/-- For all $n \ge 10^8$, $D_n < 3$. -/
theorem maxCubeDiscRatio_lt_three {n : ℕ} (hn : 10 ^ 8 ≤ n) : maxCubeDiscRatio n < 3 := by
  have h10000_le : (10000 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) (Nat.cast_le.mpr hn))
  have hdiv_le : 4 / Real.sqrt n ≤ (0.0004 : ℝ) := by
    calc 4 / Real.sqrt n
        ≤ 4 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10000_le
      _ = 0.0004 := by norm_num
  linarith [maxCubeDiscRatio_le_arsinh n, sqrt_three_arsinh_ten_lt]

/-- For all $n \ge 10^8$, $D_n^\pm < 3$. -/
theorem maxSignDiscRatio_lt_three {n : ℕ} (hn : 10 ^ 8 ≤ n) : maxSignDiscRatio n < 3 :=
  (maxSignDiscRatio_le_maxCubeDiscRatio n).trans_lt (maxCubeDiscRatio_lt_three hn)

end UpperBoundTheorems

end Papers.arxiv_2609_34471
