module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Paganelli, Michele Grossi, Andrea
   Giachero, Thomas E. O'Brien, Oriel Kiss, "When is randomization advantageous in quantum
   simulation?", arXiv:2604.07448, https://arxiv.org/abs/2604.07448. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Combination of Unitaries (LCU) Block-Encoding and Error Propagation

This module formalizes the Linear Combination of Unitaries (LCU) Hamiltonian decomposition,
block-encoding construction, and error propagation bounds from
Paganelli, Grossi, Giachero, O'Brien, and Kiss,
*When is randomization advantageous in quantum simulation?* (`arXiv:2604.07448`),
Sections 2, 2.3, 3.2 (`theo:MainLCUPropagation`), and Appendix A (`theo:LCUPropagationUnitary`).

## Main definitions

* `Papers.arxiv_2604_07448.hamiltonian`: linear combination `H = ∑ j, c j • H j`.
* `Papers.arxiv_2604_07448.l1Norm`: coefficient `ℓ₁` norm `λ = ∑ j, |c j|`.
* `Papers.arxiv_2604_07448.selectOracle`: controlled-unitary select operator
  `S = ∑ j, |j⟩⟨j| ⊗ H_j`.
* `Papers.arxiv_2604_07448.lcuBlockEncoding`: LCU block-encoding
  `W = (V† ⊗ I) S (V ⊗ I)` built with `Cslib.Quantum.kroneckerOne`.

## Main results

* `Papers.arxiv_2604_07448.lcuBlockEncoding_topLeftBlock`: exact recovery of `H / λ` in the
  `(i₀, i₀)` ancilla block when `V` prepares `λ⁻¹ᐟ² ∑_j √(c_j) |j⟩` (Section 2.3).
* `Papers.arxiv_2604_07448.lcu_prepare_error_bound_cstar`: abstract `C*`-algebra conjugation
  perturbation bound `‖V⋆ S V - V'⋆ S V'‖ ≤ 2 ‖V - V'‖` for contractions/unitaries.
* `Papers.arxiv_2604_07448.lcu_prepare_error_bound`: Theorem 1 (`theo:MainLCUPropagation` /
  `theo:LCUPropagationUnitary`), `‖W - W'‖ ≤ 2 ‖V - V'‖` in the spectral (`L²` operator) norm.
* `Papers.arxiv_2604_07448.lcu_select_error_bound` and
  `Papers.arxiv_2604_07448.lcu_select_error_eq`: linear Select-oracle propagation
  `‖W - W'_sel‖ ≤ ‖S - S'‖` (with exact equality for unitary `V`).
* `Papers.arxiv_2604_07448.lcu_combined_error_bound`: joint Prepare and Select error bound
  `‖W - W'‖ ≤ 2 ‖V - V'‖ + ‖S - S'‖`.
* `Papers.arxiv_2604_07448.lcu_prepare_error_bound_asymptotically_sharp` and
  `Papers.arxiv_2604_07448.lcu_prepare_error_bound_fails_without_contraction`: sharpness of the
  factor `2` and necessity of the unitary/contraction assumption on `V'`.
-/

public section

namespace Papers.arxiv_2604_07448

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Hamiltonian Decomposition and Coefficient `ℓ₁` Norm -/

section Hamiltonian

variable {ι : Type*} [Fintype ι] {A : Type*} [AddCommMonoid A] [Module ℝ A]

/-- The Hamiltonian decomposition `H = ∑ j, c j • H j` (Section 2). -/
def hamiltonian (c : ι → ℝ) (H : ι → A) : A :=
  ∑ j, c j • H j

/-- The `ℓ₁` norm `λ = ∑ j, |c j|` of the Hamiltonian coefficients (Section 2). -/
def l1Norm (c : ι → ℝ) : ℝ :=
  ∑ j, |c j|

lemma hamiltonian_eq_sum (c : ι → ℝ) (H : ι → A) :
    hamiltonian c H = ∑ j, c j • H j := by rfl

lemma l1Norm_eq_sum (c : ι → ℝ) :
    l1Norm c = ∑ j, |c j| := by rfl

lemma l1Norm_nonneg (c : ι → ℝ) : 0 ≤ l1Norm c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_eq_sum_of_nonneg {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    l1Norm c = ∑ j, c j := by
  simp only [l1Norm, abs_of_nonneg (hc _)]

lemma l1Norm_pos_iff {c : ι → ℝ} : 0 < l1Norm c ↔ ∃ j, c j ≠ 0 := by
  classical
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : l1Norm c = 0 := by
      simp [l1Norm, hall]
    linarith
  · rintro ⟨j, hj⟩
    have h1 : 0 < |c j| := abs_pos.mpr hj
    have h2 : |c j| ≤ l1Norm c :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k)) (Finset.mem_univ j)
    linarith

/-- If every term satisfies `‖H j‖ ≤ 1`, then `‖H‖ ≤ λ` (Section 2). -/
theorem norm_hamiltonian_le_l1Norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ι → ℝ) (H : ι → E) (hH : ∀ j, ‖H j‖ ≤ 1) :
    ‖hamiltonian c H‖ ≤ l1Norm c := by
  calc
    ‖hamiltonian c H‖
      ≤ ∑ j, ‖c j • H j‖ := norm_sum_le _ _
    _ = ∑ j, |c j| * ‖H j‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |c j| * 1 := by
        gcongr with j _
        exact hH j
    _ = l1Norm c := by
        simp only [mul_one, l1Norm]

end Hamiltonian

/-! ### Select Oracle and LCU Block-Encoding -/

section SelectBasic

variable {ι κ : Type*} [DecidableEq ι]

/-- The LCU **Select** oracle `S = ∑ j, |j⟩⟨j| ⊗ H j` acting on the ancilla–system tensor
product `ι × κ` (Section 2.3). -/
noncomputable def selectOracle (H : ι → Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then H p.1 p.2 q.2 else 0

@[simp]
lemma selectOracle_apply (H : ι → Matrix κ κ ℂ) (i j : ι) (x y : κ) :
    selectOracle H (i, x) (j, y) = if i = j then H i x y else 0 := by rfl

/-- The block-diagonal `selectOracle` coincides with the sum `∑ j, |j⟩⟨j| ⊗ H j` (Section 2.3). -/
theorem selectOracle_eq_sum_kronecker [Fintype ι] (H : ι → Matrix κ κ ℂ) :
    selectOracle H = ∑ j : ι, Matrix.single j j (1 : ℂ) ⊗ₖ H j := by
  ext ⟨i, x⟩ ⟨k, y⟩
  simp only [selectOracle_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hik, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro b _
    by_cases hbi : b = i
    · subst hbi
      simp [hik]
    · simp [hbi]

/-- Conjugating `selectOracle` commutes with taking pointwise Hermitian adjoints. -/
theorem selectOracle_conjTranspose (H : ι → Matrix κ κ ℂ) :
    (selectOracle H)ᴴ = selectOracle (fun j ↦ (H j)ᴴ) := by
  ext ⟨i, x⟩ ⟨k, y⟩
  simp only [Matrix.conjTranspose_apply, selectOracle_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik, Ne.symm hik]

/-- If every term `H j` is Hermitian, then `selectOracle H` is Hermitian. -/
theorem selectOracle_isHermitian {H : ι → Matrix κ κ ℂ} (hH : ∀ j, (H j).IsHermitian) :
    (selectOracle H).IsHermitian := by
  rw [Matrix.IsHermitian, selectOracle_conjTranspose]
  congr 1
  funext j
  exact hH j

/-- Multiplication of two `selectOracle` matrices acts blockwise. -/
theorem selectOracle_mul [Fintype ι] [Fintype κ] (H K : ι → Matrix κ κ ℂ) :
    selectOracle H * selectOracle K = selectOracle (fun j ↦ H j * K j) := by
  ext ⟨i, x⟩ ⟨k, y⟩
  simp only [Matrix.mul_apply, selectOracle_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hik : i = k
    · subst hik
      simp
    · simp [hik]
  · intro b _ hbi
    simp [Ne.symm hbi]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `selectOracle` of the constant identity family is the identity matrix. -/
@[simp]
theorem selectOracle_one [DecidableEq κ] :
    selectOracle (fun _ : ι ↦ (1 : Matrix κ κ ℂ)) = 1 := by
  ext ⟨i, x⟩ ⟨k, y⟩
  by_cases hik : i = k <;> by_cases hxy : x = y <;> simp [Matrix.one_apply, hik, hxy]

/-- If every term `H j` is unitary, then `selectOracle H` is unitary. -/
theorem selectOracle_mem_unitaryGroup [Fintype ι] [Fintype κ] [DecidableEq κ]
    {H : ι → Matrix κ κ ℂ} (hH : ∀ j, H j ∈ Matrix.unitaryGroup κ ℂ) :
    selectOracle H ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, selectOracle_conjTranspose,
    selectOracle_mul]
  convert selectOracle_one (ι := ι) (κ := κ) using 2
  funext j
  have hj := Matrix.mem_unitaryGroup_iff'.mp (hH j)
  rwa [Matrix.star_eq_conjTranspose] at hj

end SelectBasic

section LCUDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `L²` operator norm of `selectOracle H` is bounded by any uniform bound `M ≥ 0` on
`‖H j‖`. -/
theorem norm_selectOracle_le {H : ι → Matrix κ κ ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ j, ‖H j‖ ≤ M) :
    ‖selectOracle H‖ ≤ M := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have hsq :
      ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (selectOracle H) v‖ ^ 2 ≤
        (M * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let vi : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun y ↦ v (i, y))
    have hrow : ∀ x : κ,
        (Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (selectOracle H) v) (i, x) =
          (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) vi) x := by
      intro x
      change ((selectOracle H) *ᵥ v.ofLp) (i, x) = ((H i) *ᵥ vi.ofLp) x
      simp only [Matrix.mulVec, dotProduct, selectOracle_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [vi]
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hnorm_le : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) vi‖ ≤ M * ‖vi‖ := by
      calc
        ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) vi‖
          ≤ ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i)‖ * ‖vi‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖H i‖ * ‖vi‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ M * ‖vi‖ := mul_le_mul_of_nonneg_right (hH i) (norm_nonneg _)
    have hnorm_sq : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (H i) vi‖ ^ 2 ≤
        M ^ 2 * ‖vi‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    simpa only [hrow, EuclideanSpace.norm_sq_eq, vi] using hnorm_sq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (selectOracle H) v),
    mul_nonneg hM (norm_nonneg v)]

/-- The LCU block-encoding `W = (V† ⊗ I) S (V ⊗ I)` constructed from a Prepare matrix `V` and a
Select matrix `S` (Section 2.3 and Theorem 1). -/
noncomputable def lcuBlockEncoding (V : Matrix ι ι ℂ) (S : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  (Cslib.Quantum.kroneckerOne V)ᴴ * S * Cslib.Quantum.kroneckerOne V

lemma lcuBlockEncoding_eq (V : Matrix ι ι ℂ) (S : Matrix (ι × κ) (ι × κ) ℂ) :
    lcuBlockEncoding V S = (Vᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) * S * (V ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  simp only [lcuBlockEncoding, Cslib.Quantum.kroneckerOne_apply, conjTranspose_kronecker,
    conjTranspose_one]

/-- The `kroneckerOne` embedding maps `unitaryGroup ι ℂ` into `unitaryGroup (ι × κ) ℂ`. -/
lemma kroneckerOne_mem_unitaryGroup {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    Cslib.Quantum.kroneckerOne (κ := κ) V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hV ⊢
  rw [← map_star, ← map_mul, hV, map_one]

/-- `kroneckerOne` is injective whenever the system register `κ` is nonempty. -/
lemma kroneckerOne_injective [Nonempty κ] :
    Function.Injective (Cslib.Quantum.kroneckerOne (ι := ι) (κ := κ)) := by
  intro A B hAB
  obtain ⟨x₀⟩ := ‹Nonempty κ›
  ext i j
  have h := congr_fun (congr_fun hAB (i, x₀)) (j, x₀)
  simpa only [Cslib.Quantum.kroneckerOne_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, mul_one] using h

/-- `‖V ⊗ I‖ = ‖V‖` in the spectral (`L²` operator) norm whenever `κ` is nonempty. -/
private lemma norm_kroneckerOne [Nonempty κ] (V : Matrix ι ι ℂ) :
    ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ = ‖V‖ :=
  NonUnitalStarAlgHom.norm_map (Cslib.Quantum.kroneckerOne (κ := κ)) kroneckerOne_injective V

/-- `‖V ⊗ I‖ ≤ ‖V‖` unconditionally (including when `κ` is empty). -/
theorem norm_kroneckerOne_le (V : Matrix ι ι ℂ) :
    ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ ≤ ‖V‖ := by
  by_cases hκ : Nonempty κ
  · exact (norm_kroneckerOne V).le
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    have hzero : Cslib.Quantum.kroneckerOne (κ := κ) V = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact norm_nonneg V

private lemma unitary_star_mem {R : Type*} [Monoid R] [StarMul R] {u : R} (hu : u ∈ unitary R) :
    star u ∈ unitary R :=
  ⟨by simpa using hu.2, by simpa using hu.1⟩

private lemma norm_le_one_of_mem_unitary {A : Type*} [CStarAlgebra A] {u : A}
    (hu : u ∈ unitary A) : ‖u‖ ≤ 1 := by
  by_cases hnt : Nontrivial A
  · exact (CStarRing.norm_of_mem_unitary hu).le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : u = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    norm_num

/-- If `V` and `S` are unitary, then `lcuBlockEncoding V S` is unitary. -/
theorem lcuBlockEncoding_mem_unitaryGroup {V : Matrix ι ι ℂ} {S : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (hS : S ∈ Matrix.unitaryGroup (ι × κ) ℂ) :
    lcuBlockEncoding V S ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  have hVK : Cslib.Quantum.kroneckerOne (κ := κ) V ∈ Matrix.unitaryGroup (ι × κ) ℂ :=
    kroneckerOne_mem_unitaryGroup hV
  have hVKstar : (Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact unitary_star_mem hVK
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hVKstar hS) hVK

/-- **LCU Block-Encoding Identity** (Section 2.3): when `c j ≥ 0`, `λ = ∑ j, c j > 0`, and the
`i₀`-th column of `V` prepares `λ⁻¹ᐟ² ∑_j √(c j) |j⟩`, the `(i₀, i₀)` ancilla block of
`W = (V† ⊗ I) S (V ⊗ I)` equals `H / λ`. -/
theorem lcuBlockEncoding_topLeftBlock (i₀ : ι) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hlam : 0 < l1Norm c) (H : ι → Matrix κ κ ℂ) (V : Matrix ι ι ℂ)
    (hprep : ∀ j, V j i₀ = ((Real.sqrt (c j) / Real.sqrt (l1Norm c) : ℝ) : ℂ))
    (x y : κ) :
    lcuBlockEncoding V (selectOracle H) (i₀, x) (i₀, y) =
      (((l1Norm c)⁻¹ : ℝ) : ℂ) * hamiltonian c H x y := by
  have hsum_step :
      lcuBlockEncoding V (selectOracle H) (i₀, x) (i₀, y) =
        ∑ j : ι, (star (V j i₀) * V j i₀) * H j x y := by
    rw [lcuBlockEncoding_eq]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, selectOracle_apply, Fintype.sum_prod_type]
    have hinner : ∀ a : ι,
        (∑ b : κ, (∑ j : ι, ∑ z : κ,
          (star (V j i₀) * (if x = z then (1 : ℂ) else 0)) *
            (if j = a then H j z b else 0)) *
          (V a i₀ * (if b = y then (1 : ℂ) else 0))) =
        (star (V a i₀) * V a i₀) * H a x y := by
      intro a
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte, mul_one]
            ring
          · intro z _ hzx
            simp [Ne.symm hzx]
          · intro hx
            exact absurd (Finset.mem_univ x) hx
        · intro j _ hja
          simp [hja]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro b _ hby
        simp [hby]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    simp only [hinner]
  rw [hsum_step, hamiltonian, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hprep j, Matrix.smul_apply, Complex.real_smul]
  have hstar : star (((Real.sqrt (c j) / Real.sqrt (l1Norm c) : ℝ) : ℂ)) =
      ((Real.sqrt (c j) / Real.sqrt (l1Norm c) : ℝ) : ℂ) := by
    simp
  rw [hstar, ← Complex.ofReal_mul]
  have hreal :
      (Real.sqrt (c j) / Real.sqrt (l1Norm c)) * (Real.sqrt (c j) / Real.sqrt (l1Norm c)) =
        (l1Norm c)⁻¹ * c j := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc j), Real.mul_self_sqrt hlam.le, div_eq_inv_mul]
  rw [hreal, Complex.ofReal_mul, mul_assoc]

end LCUDefs

/-! ### Theorem 1: LCU Error Propagation -/

section Theorem1

/-- Abstract `C*`-algebra conjugation perturbation bound: for any contractions `V, V', S`
(`‖V‖ ≤ 1`, `‖V'‖ ≤ 1`, `‖S‖ ≤ 1`),
`‖V⋆ S V - V'⋆ S V'‖ ≤ 2 ‖V - V'‖`. -/
theorem lcu_prepare_error_bound_cstar {A : Type*} [CStarAlgebra A]
    {V V' S : A} (hV : ‖V‖ ≤ 1) (hV' : ‖V'‖ ≤ 1) (hS : ‖S‖ ≤ 1) :
    ‖star V * S * V - star V' * S * V'‖ ≤ 2 * ‖V - V'‖ := by
  have hsplit :
      star V * S * V - star V' * S * V' =
        star V' * S * (V - V') + (star V - star V') * S * V := by
    noncomm_ring
  rw [hsplit]
  have h1 : ‖star V' * S * (V - V')‖ ≤ ‖V - V'‖ := by
    calc
      ‖star V' * S * (V - V')‖
        ≤ ‖star V' * S‖ * ‖V - V'‖ := norm_mul_le _ _
      _ ≤ (‖star V'‖ * ‖S‖) * ‖V - V'‖ := by
          gcongr
          exact norm_mul_le _ _
      _ = (‖V'‖ * ‖S‖) * ‖V - V'‖ := by rw [norm_star]
      _ ≤ (1 * 1) * ‖V - V'‖ := by
          gcongr
      _ = ‖V - V'‖ := by ring
  have h2 : ‖(star V - star V') * S * V‖ ≤ ‖V - V'‖ := by
    calc
      ‖(star V - star V') * S * V‖
        ≤ ‖(star V - star V') * S‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ (‖star V - star V'‖ * ‖S‖) * ‖V‖ := by
          gcongr
          exact norm_mul_le _ _
      _ = (‖V - V'‖ * ‖S‖) * ‖V‖ := by rw [← star_sub, norm_star]
      _ ≤ (‖V - V'‖ * 1) * 1 := by
          gcongr
      _ = ‖V - V'‖ := by ring
  calc
    ‖star V' * S * (V - V') + (star V - star V') * S * V‖
      ≤ ‖star V' * S * (V - V')‖ + ‖(star V - star V') * S * V‖ := norm_add_le _ _
    _ ≤ ‖V - V'‖ + ‖V - V'‖ := add_le_add h1 h2
    _ = 2 * ‖V - V'‖ := by ring

/-- Unitary `C*`-algebra form of LCU Prepare error propagation. -/
theorem lcu_prepare_error_bound_cstar_unitary {A : Type*} [CStarAlgebra A]
    {V V' S : A} (hV : V ∈ unitary A) (hV' : V' ∈ unitary A) (hS : S ∈ unitary A) :
    ‖star V * S * V - star V' * S * V'‖ ≤ 2 * ‖V - V'‖ := by
  by_cases hnt : Nontrivial A
  · exact lcu_prepare_error_bound_cstar
      (CStarRing.norm_of_mem_unitary hV).le
      (CStarRing.norm_of_mem_unitary hV').le
      (CStarRing.norm_of_mem_unitary hS).le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : star V * S * V - star V' * S * V' = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- General conjugation error bound without assuming `‖V'‖ ≤ 1`:
`‖V⋆ S V - V'⋆ S V'‖ ≤ (‖V‖ + ‖V'‖) * ‖S‖ * ‖V - V'‖`. -/
theorem lcu_prepare_error_bound_cstar_general {A : Type*} [CStarAlgebra A]
    (V V' S : A) :
    ‖star V * S * V - star V' * S * V'‖ ≤ (‖V‖ + ‖V'‖) * ‖S‖ * ‖V - V'‖ := by
  have hsplit :
      star V * S * V - star V' * S * V' =
        star V' * S * (V - V') + (star V - star V') * S * V := by
    noncomm_ring
  rw [hsplit]
  have h1 : ‖star V' * S * (V - V')‖ ≤ ‖V'‖ * ‖S‖ * ‖V - V'‖ := by
    calc
      ‖star V' * S * (V - V')‖
        ≤ ‖star V' * S‖ * ‖V - V'‖ := norm_mul_le _ _
      _ ≤ (‖star V'‖ * ‖S‖) * ‖V - V'‖ := by
          gcongr
          exact norm_mul_le _ _
      _ = ‖V'‖ * ‖S‖ * ‖V - V'‖ := by rw [norm_star]
  have h2 : ‖(star V - star V') * S * V‖ ≤ ‖V‖ * ‖S‖ * ‖V - V'‖ := by
    calc
      ‖(star V - star V') * S * V‖
        ≤ ‖(star V - star V') * S‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ (‖star V - star V'‖ * ‖S‖) * ‖V‖ := by
          gcongr
          exact norm_mul_le _ _
      _ = ‖V - V'‖ * ‖S‖ * ‖V‖ := by rw [← star_sub, norm_star]
      _ = ‖V‖ * ‖S‖ * ‖V - V'‖ := by ring
  calc
    ‖star V' * S * (V - V') + (star V - star V') * S * V‖
      ≤ ‖star V' * S * (V - V')‖ + ‖(star V - star V') * S * V‖ := norm_add_le _ _
    _ ≤ ‖V'‖ * ‖S‖ * ‖V - V'‖ + ‖V‖ * ‖S‖ * ‖V - V'‖ := add_le_add h1 h2
    _ = (‖V‖ + ‖V'‖) * ‖S‖ * ‖V - V'‖ := by ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Theorem 1 (LCU Error Propagation — Prepare Oracle, Contractive Form)**
(`theo:MainLCUPropagation` / `theo:LCUPropagationUnitary`):
if `‖V‖ ≤ 1`, `‖V'‖ ≤ 1`, and `‖S‖ ≤ 1`, then
`‖W - W'‖ ≤ 2 ‖V - V'‖`, where `W = (V† ⊗ I) S (V ⊗ I)` and `W' = (V'† ⊗ I) S (V' ⊗ I)`. -/
theorem lcu_prepare_error_bound_of_norm_le_one
    {V V' : Matrix ι ι ℂ} {S : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : ‖V‖ ≤ 1) (hV' : ‖V'‖ ≤ 1) (hS : ‖S‖ ≤ 1) :
    ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ ≤ 2 * ‖V - V'‖ := by
  have h1 : ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ ≤ 1 :=
    (norm_kroneckerOne_le V).trans hV
  have h2 : ‖Cslib.Quantum.kroneckerOne (κ := κ) V'‖ ≤ 1 :=
    (norm_kroneckerOne_le V').trans hV'
  have hmain := lcu_prepare_error_bound_cstar h1 h2 hS
  have hsub :
      Cslib.Quantum.kroneckerOne (κ := κ) V - Cslib.Quantum.kroneckerOne (κ := κ) V' =
        Cslib.Quantum.kroneckerOne (κ := κ) (V - V') := (map_sub _ V V').symm
  calc
    ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖
      ≤ 2 * ‖Cslib.Quantum.kroneckerOne (κ := κ) V -
          Cslib.Quantum.kroneckerOne (κ := κ) V'‖ := hmain
    _ = 2 * ‖Cslib.Quantum.kroneckerOne (κ := κ) (V - V')‖ := by rw [hsub]
    _ ≤ 2 * ‖V - V'‖ := by
        gcongr
        exact norm_kroneckerOne_le (V - V')

/-- **Theorem 1 (LCU Error Propagation — Prepare Oracle, Unitary Form)**
(`theo:MainLCUPropagation` L458–479 and `theo:LCUPropagationUnitary` L767–794):
given exact unitary Prepare oracle `V`, approximate unitary Prepare oracle `V'`, and unitary
Select oracle `S`, the induced block-encoding error satisfies `‖W - W'‖ ≤ 2 ‖V - V'‖`. -/
theorem lcu_prepare_error_bound
    {V V' : Matrix ι ι ℂ} {S : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (hV' : V' ∈ Matrix.unitaryGroup ι ℂ)
    (hS : S ∈ Matrix.unitaryGroup (ι × κ) ℂ) :
    ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ ≤ 2 * ‖V - V'‖ :=
  lcu_prepare_error_bound_of_norm_le_one
    (norm_le_one_of_mem_unitary hV)
    (norm_le_one_of_mem_unitary hV')
    (norm_le_one_of_mem_unitary hS)

/-- **Theorem 1 (LCU Error Propagation — Select Oracle)** (`theo:MainLCUPropagation` L478 and
Appendix A L796–799): an error `ε_sel = ‖S - S'‖` in the Select oracle propagates linearly as
`‖W - W'‖ ≤ ‖S - S'‖` whenever `‖V‖ ≤ 1`. -/
theorem lcu_select_error_bound {V : Matrix ι ι ℂ} {S S' : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : ‖V‖ ≤ 1) :
    ‖lcuBlockEncoding V S - lcuBlockEncoding V S'‖ ≤ ‖S - S'‖ := by
  have hVK : ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ ≤ 1 :=
    (norm_kroneckerOne_le V).trans hV
  have hfactor :
      lcuBlockEncoding V S - lcuBlockEncoding V S' =
        (Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ * (S - S') *
          Cslib.Quantum.kroneckerOne (κ := κ) V := by
    simp only [lcuBlockEncoding]
    noncomm_ring
  rw [hfactor]
  calc
    ‖(Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ * (S - S') *
        Cslib.Quantum.kroneckerOne (κ := κ) V‖
      ≤ ‖(Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ * (S - S')‖ *
          ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ := norm_mul_le _ _
    _ ≤ (‖(Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ‖ * ‖S - S'‖) *
          ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ := by
        gcongr
        exact norm_mul_le _ _
    _ = (‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ * ‖S - S'‖) *
          ‖Cslib.Quantum.kroneckerOne (κ := κ) V‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (1 * ‖S - S'‖) * 1 := by
        gcongr
    _ = ‖S - S'‖ := by ring

/-- Exact Select-oracle error identity for unitary Prepare `V`:
`‖lcuBlockEncoding V S - lcuBlockEncoding V S'‖ = ‖S - S'‖`. -/
theorem lcu_select_error_eq {V : Matrix ι ι ℂ} {S S' : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    ‖lcuBlockEncoding V S - lcuBlockEncoding V S'‖ = ‖S - S'‖ := by
  have hVK : Cslib.Quantum.kroneckerOne (κ := κ) V ∈ unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
    kroneckerOne_mem_unitaryGroup hV
  have hVKstar :
      (Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ ∈ unitary (Matrix (ι × κ) (ι × κ) ℂ) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact unitary_star_mem hVK
  have hfactor :
      lcuBlockEncoding V S - lcuBlockEncoding V S' =
        (Cslib.Quantum.kroneckerOne (κ := κ) V)ᴴ * ((S - S') *
          Cslib.Quantum.kroneckerOne (κ := κ) V) := by
    simp only [lcuBlockEncoding]
    noncomm_ring
  rw [hfactor, CStarRing.norm_mem_unitary_mul _ hVKstar, CStarRing.norm_mul_mem_unitary _ hVK]

/-- Combined Prepare and Select error propagation bound:
`‖(V† ⊗ I) S (V ⊗ I) - (V'† ⊗ I) S' (V' ⊗ I)‖ ≤ 2 ‖V - V'‖ + ‖S - S'‖`. -/
theorem lcu_combined_error_bound
    {V V' : Matrix ι ι ℂ} {S S' : Matrix (ι × κ) (ι × κ) ℂ}
    (hV : ‖V‖ ≤ 1) (hV' : ‖V'‖ ≤ 1) (hS : ‖S‖ ≤ 1) :
    ‖lcuBlockEncoding V S - lcuBlockEncoding V' S'‖ ≤ 2 * ‖V - V'‖ + ‖S - S'‖ := by
  calc
    ‖lcuBlockEncoding V S - lcuBlockEncoding V' S'‖
      = ‖(lcuBlockEncoding V S - lcuBlockEncoding V' S) +
          (lcuBlockEncoding V' S - lcuBlockEncoding V' S')‖ := by
        congr 1; abel
    _ ≤ ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ +
          ‖lcuBlockEncoding V' S - lcuBlockEncoding V' S'‖ := norm_add_le _ _
    _ ≤ 2 * ‖V - V'‖ + ‖S - S'‖ :=
        add_le_add (lcu_prepare_error_bound_of_norm_le_one hV hV' hS)
          (lcu_select_error_bound hV')

end Theorem1

/-! ### Sharpness, Necessity of Contraction, and Joint Non-Vacuity Witnesses -/

section LCUWitnesses

/-- Real single-qubit rotation `R_y(2θ) = [[cos θ, -sin θ], [sin θ, cos θ]]` used for sharpness
and non-vacuity witnesses. -/
noncomputable def rotYMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos θ : ℂ)
    | false, true => (-Real.sin θ : ℂ)
    | true, false => (Real.sin θ : ℂ)
    | true, true => (Real.cos θ : ℂ)

@[simp]
lemma rotYMatrix_false_false (θ : ℝ) : rotYMatrix θ false false = (Real.cos θ : ℂ) := by rfl

@[simp]
lemma rotYMatrix_false_true (θ : ℝ) : rotYMatrix θ false true = (-Real.sin θ : ℂ) := by rfl

@[simp]
lemma rotYMatrix_true_false (θ : ℝ) : rotYMatrix θ true false = (Real.sin θ : ℂ) := by rfl

@[simp]
lemma rotYMatrix_true_true (θ : ℝ) : rotYMatrix θ true true = (Real.cos θ : ℂ) := by rfl

lemma rotYMatrix_mem_unitaryGroup (θ : ℝ) :
    rotYMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rotYMatrix, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_bool, Complex.star_def, Complex.conj_ofReal,
      map_neg, reduceCtorEq, ↓reduceIte]
  · norm_cast
    have := Real.cos_sq_add_sin_sq θ
    linarith
  · ring
  · ring
  · norm_cast
    have := Real.cos_sq_add_sin_sq θ
    linarith

/-- Concrete witness that without the unitary/contraction assumption `‖V'‖ ≤ 1` on the
approximate Prepare oracle, the bound `‖W - W'‖ ≤ 2 ‖V - V'‖` fails
(`‖W - W'‖ = 3 > 2 = 2 ‖V - V'‖`). -/
theorem lcu_prepare_error_bound_fails_without_contraction :
    ∃ (V V' : Matrix Bool Bool ℂ) (S : Matrix (Bool × Bool) (Bool × Bool) ℂ),
      V ∈ Matrix.unitaryGroup Bool ℂ ∧
      S ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
      2 * ‖V - V'‖ < ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ := by
  refine ⟨1, (2 : ℂ) • (1 : Matrix Bool Bool ℂ), 1,
    Submonoid.one_mem _, Submonoid.one_mem _, ?_⟩
  have hdiff : (1 : Matrix Bool Bool ℂ) - (2 : ℂ) • (1 : Matrix Bool Bool ℂ) = -1 := by
    ext b c
    cases b <;> cases c <;> simp <;> norm_num
  have hW1 : lcuBlockEncoding (1 : Matrix Bool Bool ℂ)
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 := by
    simp [lcuBlockEncoding]
  have hW2 : lcuBlockEncoding ((2 : ℂ) • (1 : Matrix Bool Bool ℂ))
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      (4 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
    have hstar : star ((2 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) =
        (2 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
      simp
    simp only [lcuBlockEncoding, map_smul, map_one, ← Matrix.star_eq_conjTranspose,
      hstar, smul_mul_smul_comm, mul_one]
    norm_num
  have hWdiff :
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
        (4 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      (-3 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
    ext ⟨b, x⟩ ⟨c, y⟩
    by_cases h : (b, x) = (c, y) <;> simp [h]
    ring
  rw [hdiff, hW1, hW2, hWdiff, norm_neg, CStarRing.norm_one, norm_smul, CStarRing.norm_one]
  norm_num

/-- Sharpness of the constant `2` in Theorem 1 on genuine unitaries: for `V = I`, `V' = R_y(2θ)`,
and `S = Z ⊗ I`, `‖V - V'‖ ≤ 2 |sin(θ / 2)|` while `‖W - W'‖ ≥ 2 |sin θ|`, so the ratio
`‖W - W'‖ / ‖V - V'‖` approaches `2` as `θ → 0`. -/
theorem lcu_prepare_error_bound_asymptotically_sharp (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    let V : Matrix Bool Bool ℂ := 1
    let V' : Matrix Bool Bool ℂ := rotYMatrix θ
    let S : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      Cslib.Quantum.kroneckerOne Cslib.Quantum.pauliZ
    V ∈ Matrix.unitaryGroup Bool ℂ ∧
    V' ∈ Matrix.unitaryGroup Bool ℂ ∧
    S ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
    2 * Real.sin θ ≤ ‖lcuBlockEncoding V S - lcuBlockEncoding V' S‖ ∧
    ‖V - V'‖ ≤ 2 * Real.sin (θ / 2) := by
  intro V V' S
  have hV : V ∈ Matrix.unitaryGroup Bool ℂ := Submonoid.one_mem _
  have hV' : V' ∈ Matrix.unitaryGroup Bool ℂ := rotYMatrix_mem_unitaryGroup θ
  have hS : S ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    kroneckerOne_mem_unitaryGroup Cslib.Quantum.pauliZ_mem_unitaryGroup
  refine ⟨hV, hV', hS, ?_, ?_⟩
  · -- Lower bound `2 sin θ ≤ ‖W - W'‖` via evaluating `(W - W') |0, 0⟩`.
    have hW : lcuBlockEncoding V S - lcuBlockEncoding V' S =
        Cslib.Quantum.kroneckerOne (Cslib.Quantum.pauliZ - V'ᴴ * Cslib.Quantum.pauliZ * V') := by
      simp only [lcuBlockEncoding, V, S, map_one, Matrix.mul_one,
        ← Matrix.star_eq_conjTranspose, star_one, Matrix.one_mul, ← map_star, ← map_mul, ← map_sub]
    rw [hW, norm_kroneckerOne]
    let D : Matrix Bool Bool ℂ := Cslib.Quantum.pauliZ - V'ᴴ * Cslib.Quantum.pauliZ * V'
    let e0 : EuclideanSpace ℂ Bool := WithLp.toLp 2 (fun b ↦ if b then 0 else 1)
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0]
    have hle := Matrix.l2_opNorm_mulVec D e0
    rw [he0, mul_one] at hle
    have hDf : (D *ᵥ e0.ofLp) false = ((2 * (Real.sin θ) ^ 2 : ℝ) : ℂ) := by
      simp only [D, V', Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Cslib.Quantum.pauliZ_apply, rotYMatrix, Matrix.of_apply,
        Fintype.sum_bool, e0, Complex.star_def, Complex.conj_ofReal, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte]
      have hpy : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      linear_combination -hpy
    have hDt : (D *ᵥ e0.ofLp) true = ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) := by
      simp only [D, V', Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Cslib.Quantum.pauliZ_apply, rotYMatrix, Matrix.of_apply,
        Fintype.sum_bool, e0, Complex.star_def, Complex.conj_ofReal, map_neg, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hDe0 : ‖(EuclideanSpace.equiv Bool ℂ).symm (D *ᵥ e0.ofLp)‖ = 2 * Real.sin θ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_bool]
      change Real.sqrt (‖(D *ᵥ e0.ofLp) true‖ ^ 2 + ‖(D *ᵥ e0.ofLp) false‖ ^ 2) = 2 * Real.sin θ
      rw [hDf, hDt, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have hpyth :
          (2 * Real.sin θ * Real.cos θ) ^ 2 + (2 * Real.sin θ ^ 2) ^ 2 = (2 * Real.sin θ) ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (Real.sin θ)]
      rw [hpyth, Real.sqrt_sq]
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith))
    linarith
  · -- Upper bound `‖I - R_y(2θ)‖ ≤ 2 sin(θ / 2)` by computing `(I - R_y(2θ))ᴴ (I - R_y(2θ))`.
    have hmul :
        (V - V')ᴴ * (V - V') =
          ((2 * (1 - Real.cos θ) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      ext b c
      cases b <;> cases c <;>
        simp only [V, V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, rotYMatrix, Matrix.of_apply, Fintype.sum_bool,
          star_sub, Complex.star_def, Complex.conj_ofReal, map_neg, map_one, map_zero,
          smul_eq_mul, reduceCtorEq, ↓reduceIte]
      · norm_cast
        have := Real.cos_sq_add_sin_sq θ
        linarith
      · ring
      · ring
      · norm_cast
        have := Real.cos_sq_add_sin_sq θ
        linarith
    have hsq : ‖V - V'‖ * ‖V - V'‖ = 2 * (1 - Real.cos θ) := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, norm_smul, CStarRing.norm_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith [Real.cos_le_one θ]
    have hhalf : 2 * (1 - Real.cos θ) = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hpy := Real.cos_sq_add_sin_sq (θ / 2)
        linarith
      linarith
    have hsin_nonneg : 0 ≤ 2 * Real.sin (θ / 2) :=
      mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    nlinarith [norm_nonneg (V - V')]

/-- Unconditional joint non-vacuity witness for Theorem 1 (`lcu_prepare_error_bound`,
`lcu_select_error_eq`, and `lcuBlockEncoding_topLeftBlock`) on a nontrivial 2-term Pauli
Hamiltonian `H = (3/4) X + (1/4) Z` with non-identity unitaries `V, V', S`. -/
theorem lcu_nonvacuity_witness :
    ∃ (c : Bool → ℝ) (H : Bool → Matrix Bool Bool ℂ) (V V' : Matrix Bool Bool ℂ),
      (∀ j, 0 ≤ c j) ∧
      0 < l1Norm c ∧
      (∀ j, H j ∈ Matrix.unitaryGroup Bool ℂ) ∧
      (∀ j, (H j).IsHermitian) ∧
      V ∈ Matrix.unitaryGroup Bool ℂ ∧
      V' ∈ Matrix.unitaryGroup Bool ℂ ∧
      selectOracle H ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
      (∀ j, V j false = ((Real.sqrt (c j) / Real.sqrt (l1Norm c) : ℝ) : ℂ)) ∧
      V ≠ V' ∧
      ‖lcuBlockEncoding V (selectOracle H) - lcuBlockEncoding V' (selectOracle H)‖ ≤
        2 * ‖V - V'‖ := by
  let c : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let H : Bool → Matrix Bool Bool ℂ :=
    fun b ↦ if b then Cslib.Quantum.pauliZ else Cslib.Quantum.pauliX
  let V : Matrix Bool Bool ℂ := rotYMatrix (Real.pi / 6)
  let V' : Matrix Bool Bool ℂ := rotYMatrix (Real.pi / 4)
  have hc : ∀ j, 0 ≤ c j := by intro j; cases j <;> norm_num [c]
  have hlam : l1Norm c = 1 := by
    simp [l1Norm, c]
    norm_num
  have hlam_pos : 0 < l1Norm c := by rw [hlam]; norm_num
  have hHu : ∀ j, H j ∈ Matrix.unitaryGroup Bool ℂ := by
    intro j
    cases j
    · exact Cslib.Quantum.pauliX_mem_unitaryGroup
    · exact Cslib.Quantum.pauliZ_mem_unitaryGroup
  have hHh : ∀ j, (H j).IsHermitian := by
    intro j
    cases j
    · exact Cslib.Quantum.pauliX_isHermitian
    · exact Cslib.Quantum.pauliZ_isHermitian
  have hV : V ∈ Matrix.unitaryGroup Bool ℂ := rotYMatrix_mem_unitaryGroup _
  have hV' : V' ∈ Matrix.unitaryGroup Bool ℂ := rotYMatrix_mem_unitaryGroup _
  have hS : selectOracle H ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    selectOracle_mem_unitaryGroup hHu
  have hprep : ∀ j, V j false = ((Real.sqrt (c j) / Real.sqrt (l1Norm c) : ℝ) : ℂ) := by
    intro j
    rw [hlam, Real.sqrt_one, div_one]
    cases j
    · simp only [V, rotYMatrix, Matrix.of_apply, c, Bool.false_eq_true, ↓reduceIte]
      rw [Real.cos_pi_div_six]
      congr 1
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · simp only [V, rotYMatrix, Matrix.of_apply, c, ↓reduceIte]
      rw [Real.sin_pi_div_six]
      congr 1
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  have hne : V ≠ V' := by
    intro heq
    have h := congr_fun (congr_fun heq true) false
    simp only [V, V', rotYMatrix, Matrix.of_apply, Complex.ofReal_inj,
      Real.sin_pi_div_six, Real.sin_pi_div_four] at h
    have hsq : ((1 : ℝ) / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by rw [h]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  exact ⟨c, H, V, V', hc, hlam_pos, hHu, hHh, hV, hV', hS, hprep, hne,
    lcu_prepare_error_bound hV hV' hS⟩

end LCUWitnesses

end Papers.arxiv_2604_07448
