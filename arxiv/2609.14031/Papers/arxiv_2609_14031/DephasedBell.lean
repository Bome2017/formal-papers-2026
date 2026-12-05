module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2609_14031.EntropyAndCMI

import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# The Dephased Two-Qubit Bell State and Classical Zero-Coherence Extension

This module formalizes the two-qubit dephased Bell state `ρ_c` and its classical zero-coherence
extension `η_{ABG'}` from Rabsan Galib Ahmed and Graeme Smith,
*"No cardinality bound for squashed entanglement"* (`arXiv:2609.14031v1`):

1. **The dephased Bell state** `dephasedBell c = (1/2)(|00⟩⟨00| + c|00⟩⟨11| + c|11⟩⟨00| + |11⟩⟨11|)`
   (`main.tex` eq. (8)), Hermiticity, unit trace, positive semidefiniteness for `c ∈ [-1, 1]`,
   positive definiteness for `c ∈ (-1, 1)`, single-qubit marginals, von Neumann entropy
   `S(ρ_c) = h₂((1 + c) / 2)`, and the convex mixture identity
   `ρ_c = (c/c') ρ_{c'} + (1 - c/c') ρ_0`.
2. **The classical zero-coherence extension** `classicalBellExt` on `(Fin 2 × Fin 2) × Fin 2`
   (`main.tex` line 166), density-matrix verification, marginal `Tr_{G'} η = ρ_0`, and vanishing
   conditional mutual information `I(A : B | G')_η = 0`.

## Main declarations

* `Papers.arxiv_2609_14031.dephasedBell`,
  `Papers.arxiv_2609_14031.isDensityMatrix_dephasedBell`,
  `Papers.arxiv_2609_14031.posDef_dephasedBell`,
  `Papers.arxiv_2609_14031.vonNeumannEntropyTwo_dephasedBell`,
  `Papers.arxiv_2609_14031.dephasedBell_eq_smul_add_smul_zero`.
* `Papers.arxiv_2609_14031.classicalBellExt`,
  `Papers.arxiv_2609_14031.isDensityMatrix_classicalBellExt`,
  `Papers.arxiv_2609_14031.partialTraceRight_classicalBellExt`,
  `Papers.arxiv_2609_14031.condMutualInfo_classicalBellExt`.

## Source correspondence

* `main.tex`, Section 2 (lines 85–89, 119, 162–175):
  eq. (8) (`dephasedBell`), line 119 (`vonNeumannEntropyTwo_dephasedBell`),
  eq. (25) (`dephasedBell_eq_smul_add_smul_zero`), line 166 (`classicalBellExt`),
  eq. (27) (`condMutualInfo_classicalBellExt`).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2609_14031

section DephasedBell

/-- The **dephased Bell state** `ρ_c = (1/2)(|00⟩⟨00| + c|00⟩⟨11| + c|11⟩⟨00| + |11⟩⟨11|)` on two
qubits `Fin 2 × Fin 2` with coherence parameter `c : ℝ` (`main.tex` eq. (8), line 87). -/
def dephasedBell (c : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j ↦
    if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
    else if i = (0, 0) ∧ j = (1, 1) then (c : ℂ) / 2
    else if i = (1, 1) ∧ j = (0, 0) then (c : ℂ) / 2
    else if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ)
    else 0

theorem dephasedBell_def (c : ℝ) :
    dephasedBell c = fun i j ↦
      if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
      else if i = (0, 0) ∧ j = (1, 1) then (c : ℂ) / 2
      else if i = (1, 1) ∧ j = (0, 0) then (c : ℂ) / 2
      else if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ)
      else 0 := by rfl

@[simp, grind =] theorem dephasedBell_apply (c : ℝ) (i j : Fin 2 × Fin 2) :
    dephasedBell c i j =
      if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
      else if i = (0, 0) ∧ j = (1, 1) then (c : ℂ) / 2
      else if i = (1, 1) ∧ j = (0, 0) then (c : ℂ) / 2
      else if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ)
      else 0 := by rfl

theorem dephasedBell_zero_zero_zero_zero (c : ℝ) :
    dephasedBell c (0, 0) (0, 0) = 1 / 2 := by rfl
theorem dephasedBell_zero_zero_one_one (c : ℝ) :
    dephasedBell c (0, 0) (1, 1) = (c : ℂ) / 2 := by rfl
theorem dephasedBell_one_one_zero_zero (c : ℝ) :
    dephasedBell c (1, 1) (0, 0) = (c : ℂ) / 2 := by rfl
theorem dephasedBell_one_one_one_one (c : ℝ) :
    dephasedBell c (1, 1) (1, 1) = 1 / 2 := by rfl

/-- For every `c : ℝ`, `dephasedBell c` is Hermitian. -/
theorem isHermitian_dephasedBell (c : ℝ) : (dephasedBell c).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- For every `c : ℝ`, `(dephasedBell c).trace = 1`. -/
@[simp, grind =] theorem trace_dephasedBell (c : ℝ) : (dephasedBell c).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  change (1 / 2 : ℂ) + 0 + (0 + 1 / 2) = 1; ring

/-- For `c ∈ [-1, 1]`, `dephasedBell c` is positive semidefinite. -/
theorem posSemidef_dephasedBell {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    (dephasedBell c).PosSemidef := by
  let vPos : Matrix (Fin 2 × Fin 2) Unit ℂ :=
    fun i _ ↦ if i = (0, 0) then 1 / 2 else if i = (1, 1) then 1 / 2 else 0
  let vNeg : Matrix (Fin 2 × Fin 2) Unit ℂ :=
    fun i _ ↦ if i = (0, 0) then 1 / 2 else if i = (1, 1) then -1 / 2 else 0
  have hdecomp : dephasedBell c = (1 + c) • (vPos * vPosᴴ) + (1 - c) • (vNeg * vNegᴴ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hmul (v : Matrix (Fin 2 × Fin 2) Unit ℂ) (x y : Fin 2 × Fin 2) :
        (v * vᴴ) x y = v x () * star (v y ()) := by
      rw [Matrix.mul_apply, Fintype.sum_unique]; rfl
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hmul, hmul]
    simp only [dephasedBell_apply, vPos, vNeg, Complex.real_smul, apply_ite star]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> norm_num <;> ring
  rw [hdecomp]
  exact ((posSemidef_self_mul_conjTranspose vPos).smul (by linarith)).add
    ((posSemidef_self_mul_conjTranspose vNeg).smul (by linarith))

/-- For `c ∈ [-1, 1]`, `dephasedBell c` is a density matrix. -/
theorem isDensityMatrix_dephasedBell {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    (dephasedBell c).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_dephasedBell hc₁ hc₂, trace_dephasedBell c⟩

/-- Isometry embedding the 2-dimensional Bell subspace `span {|00⟩, |11⟩}` into `Fin 2 × Fin 2`
(`main.tex` line 202: `M ⊂ A ⊗ B`). -/
def bellSubIsometry : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun (a, b) i ↦ if a = i ∧ b = i then 1 else 0

@[simp, grind =] theorem bellSubIsometry_apply (a b i : Fin 2) :
    bellSubIsometry (a, b) i = if a = i ∧ b = i then 1 else 0 := by rfl

@[simp, grind =] theorem conjTranspose_mul_self_bellSubIsometry :
    bellSubIsometryᴴ * bellSubIsometry = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- Restriction of `dephasedBell c` to the 2-dimensional Bell subspace `M = span {|00⟩, |11⟩}`
(`main.tex` line 202). -/
def dephasedBellSub (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if i = j then (1 / 2 : ℂ) else (c : ℂ) / 2

@[simp, grind =] theorem dephasedBellSub_apply (c : ℝ) (i j : Fin 2) :
    dephasedBellSub c i j = if i = j then (1 / 2 : ℂ) else (c : ℂ) / 2 := by rfl

/-- `dephasedBell c` is supported on the 2-dimensional Bell subspace `bellSubIsometry`
(`main.tex` line 202). -/
theorem dephasedBell_eq_conj_sub (c : ℝ) :
    dephasedBell c = bellSubIsometry * dephasedBellSub c * bellSubIsometryᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hconj (u : Fin 2) (x : Fin 2 × Fin 2) :
      bellSubIsometryᴴ u x = star (bellSubIsometry x u) := rfl
  simp_rw [Matrix.mul_apply, hconj]
  simp only [dephasedBell_apply, bellSubIsometry_apply, dephasedBellSub_apply,
    Fin.sum_univ_two, Fin.isValue]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp

/-- For `c ∈ (-1, 1)`, the 2-dimensional Bell-subspace restriction `dephasedBellSub c` is
strictly positive definite (`main.tex` line 216). -/
theorem posDef_dephasedBellSub {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) :
    (dephasedBellSub c).PosDef := by
  have hpos : (0 : ℝ) < (1 - |c|) / 2 := by linarith [abs_lt.mpr ⟨hc₁, hc₂⟩]
  have h1 : (((1 - |c|) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul hpos
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    dephasedBellSub c - ((1 - |c|) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM : M.PosSemidef := by
    by_cases hc0 : 0 ≤ c
    · let s : ℝ := Real.sqrt (c / 2)
      let v : Matrix (Fin 2) Unit ℂ := fun _ _ ↦ (s : ℂ)
      have hs_sq : (s : ℂ) ^ 2 = (c : ℂ) / 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
      have hMv : M = v * vᴴ := by
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]
        simp only [M, Matrix.sub_apply, dephasedBellSub_apply, Matrix.smul_apply,
          Complex.real_smul, abs_of_nonneg hc0, v]
        fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [hs_sq] <;> ring
      rw [hMv]; exact posSemidef_self_mul_conjTranspose v
    · have hc_neg : c < 0 := not_le.mp hc0
      let s : ℝ := Real.sqrt (-c / 2)
      let v : Matrix (Fin 2) Unit ℂ := fun i _ ↦ if i = 0 then (s : ℂ) else -(s : ℂ)
      have hs_sq : (s : ℂ) ^ 2 = -(c : ℂ) / 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
      have hMv : M = v * vᴴ := by
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]
        simp only [M, Matrix.sub_apply, dephasedBellSub_apply, Matrix.smul_apply,
          Complex.real_smul, abs_of_neg hc_neg, v]
        fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [hs_sq] <;> ring
      rw [hMv]; exact posSemidef_self_mul_conjTranspose v
  have hdecomp : dephasedBellSub c =
      ((1 - |c|) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M := by
    simp [M]
  rw [hdecomp]
  exact h1.add_posSemidef hM

/-- For `c ∈ [-1, 1]`, `dephasedBellSub c` is a density matrix on `Fin 2`. -/
theorem isDensityMatrix_dephasedBellSub {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    (dephasedBellSub c).IsDensityMatrix := by
  have hsub : dephasedBellSub c = bellSubIsometryᴴ * dephasedBell c * bellSubIsometry := by
    ext i j
    have hconj (u : Fin 2) (x : Fin 2 × Fin 2) :
        bellSubIsometryᴴ u x = star (bellSubIsometry x u) := rfl
    simp_rw [Matrix.mul_apply, hconj]
    simp only [dephasedBellSub_apply, dephasedBell_apply, bellSubIsometry_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    fin_cases i <;> fin_cases j <;> simp
  refine isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [hsub]; exact (posSemidef_dephasedBell hc₁ hc₂).conjTranspose_mul_mul_same bellSubIsometry
  · simp [Matrix.trace]

/-- **Convex mixture identity for dephased Bell states** (`main.tex` eq. (25), line 164):
for any `c' ≠ 0`, `ρ_c = (c / c') ρ_{c'} + (1 - c / c') ρ_0`. -/
theorem dephasedBell_eq_smul_add_smul_zero {c c' : ℝ} (hc' : c' ≠ 0) :
    dephasedBell c = (c / c') • dephasedBell c' + (1 - c / c') • dephasedBell 0 := by
  have hc'_C : (c' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc'
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, dephasedBell_apply, Complex.real_smul]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp
  · field_simp [hc'_C]; ring
  · field_simp [hc'_C]
  · field_simp [hc'_C]
  · field_simp [hc'_C]; ring

/-- Both single-qubit reduced states of `dephasedBell c` are the maximally mixed qubit state
`(1 / 2 : ℝ) • 1`. -/
@[simp, grind =] theorem partialTraceRight_dephasedBell (c : ℝ) :
    (dephasedBell c).partialTraceRight = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; rw [Matrix.partialTraceRight_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

@[simp, grind =] theorem partialTraceLeft_dephasedBell (c : ℝ) :
    (dephasedBell c).partialTraceLeft = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; rw [Matrix.partialTraceLeft_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The base-2 von Neumann entropy of `dephasedBell c` equals `binEntropy2 ((1 + c) / 2)`
(`main.tex` line 119). -/
@[simp, grind =] theorem vonNeumannEntropyTwo_dephasedBell (c : ℝ) :
    (dephasedBell c).vonNeumannEntropyTwo = binEntropy2 ((1 + c) / 2) := by
  let s : ℝ := 1 / Real.sqrt 2
  let W : Matrix (Fin 2 × Fin 2) (Unit ⊕ Unit) ℂ := fun i u ↦
    match u with
    | Sum.inl () => if i = (0, 0) then s else if i = (1, 1) then s else 0
    | Sum.inr () => if i = (0, 0) then s else if i = (1, 1) then -s else 0
  have hs_sq : (s : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow]
    norm_num [s]
  have hW : Wᴴ * W = 1 := by
    ext u₁ u₂
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    rcases u₁ with ⟨⟩ | ⟨⟩ <;> rcases u₂ with ⟨⟩ | ⟨⟩ <;>
      simp [W] <;> ring_nf <;> simp [hs_sq]
  let D : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    Matrix.fromBlocks (((1 + c) / 2 : ℝ) • (1 : Matrix Unit Unit ℂ)) 0 0
      (((1 - c) / 2 : ℝ) • (1 : Matrix Unit Unit ℂ))
  have hW_conj (u : Unit ⊕ Unit) (j : Fin 2 × Fin 2) : Wᴴ u j = star (W j u) := rfl
  have hconj : dephasedBell c = W * D * Wᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp_rw [Matrix.mul_apply, hW_conj]
    simp only [dephasedBell_apply, W, D, Fintype.sum_sum_type, Fintype.sum_unique, Fin.isValue]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Complex.real_smul] <;> ring_nf <;> simp [hs_sq]
  rw [hconj, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hW]
  have h1 : (1 : Matrix Unit Unit ℂ).IsHermitian := isHermitian_one
  have htr1 : RCLike.re (1 : Matrix Unit Unit ℂ).trace = 1 := by simp
  have hsub : (1 : ℝ) - (1 + c) / 2 = (1 - c) / 2 := by ring
  have hsmul := vonNeumannEntropyTwo_fromBlocks_smul h1 h1 htr1 htr1 ((1 + c) / 2)
  rw [hsub] at hsmul
  rw [hsmul, Matrix.vonNeumannEntropyTwo_one]
  ring

private lemma vonNeumannEntropyTwo_twoPointState {X : Type*} [Fintype X] [DecidableEq X]
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    (Matrix.of fun i j : X ↦
        if i = x₀ ∧ j = x₀ then (1 / 2 : ℂ)
        else if i = x₁ ∧ j = x₁ then (1 / 2 : ℂ)
        else 0).vonNeumannEntropyTwo = 1 := by
  let W : Matrix X (Unit ⊕ Unit) ℂ :=
    (1 : Matrix X X ℂ).submatrix id (Sum.elim (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ x₁))
  have hinj : Function.Injective (Sum.elim (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ x₁)) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all [hne.symm]
  have hW : Wᴴ * W = 1 := by
    ext u₁ u₂
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (Sum.elim (fun _ ↦ x₀) (fun _ ↦ x₁) u₁)]
    · simp [hinj.eq_iff]
    · intro x hx; simp [hx]
  let D : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℂ)) 0 0
      ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℂ))
  have hconj : (Matrix.of fun i j : X ↦
      if i = x₀ ∧ j = x₀ then (1 / 2 : ℂ)
      else if i = x₁ ∧ j = x₁ then (1 / 2 : ℂ)
      else 0) = W * D * Wᴴ := by
    ext i j
    simp only [Matrix.of_apply, W, D, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.one_apply]
    by_cases hi₀ : i = x₀ <;> by_cases hj₀ : j = x₀ <;>
      by_cases hi₁ : i = x₁ <;> by_cases hj₁ : j = x₁ <;>
      simp_all [hne.symm]
  rw [hconj, vonNeumannEntropyTwo_conj_of_conjTranspose_mul_self hW]
  have h1 : (1 : Matrix Unit Unit ℂ).IsHermitian := isHermitian_one
  have htr1 : RCLike.re (1 : Matrix Unit Unit ℂ).trace = 1 := by simp
  rw [vonNeumannEntropyTwo_fromBlocks_half h1 h1 htr1 htr1, Matrix.vonNeumannEntropyTwo_one]
  ring

/-- The **classical extension** `η_{ABG'} = (1/2)(|00, 0⟩⟨00, 0| + |11, 1⟩⟨11, 1|)` of `ρ_0`
(`dephasedBell 0`) on `G' = Fin 2` (`main.tex` line 166). -/
def classicalBellExt : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  fun i j ↦
    if i = ((0, 0), 0) ∧ j = ((0, 0), 0) then (1 / 2 : ℂ)
    else if i = ((1, 1), 1) ∧ j = ((1, 1), 1) then (1 / 2 : ℂ)
    else 0

theorem classicalBellExt_def :
    classicalBellExt = fun i j ↦
      if i = ((0, 0), 0) ∧ j = ((0, 0), 0) then (1 / 2 : ℂ)
      else if i = ((1, 1), 1) ∧ j = ((1, 1), 1) then (1 / 2 : ℂ)
      else 0 := by rfl

@[simp, grind =] theorem classicalBellExt_apply (i j : (Fin 2 × Fin 2) × Fin 2) :
    classicalBellExt i j =
      if i = ((0, 0), 0) ∧ j = ((0, 0), 0) then (1 / 2 : ℂ)
      else if i = ((1, 1), 1) ∧ j = ((1, 1), 1) then (1 / 2 : ℂ)
      else 0 := by rfl

/-- `classicalBellExt` is a density matrix on `(Fin 2 × Fin 2) × Fin 2`. -/
theorem isDensityMatrix_classicalBellExt : classicalBellExt.IsDensityMatrix := by
  let v₀ : Matrix ((Fin 2 × Fin 2) × Fin 2) Unit ℂ :=
    fun i _ ↦ if i = ((0, 0), 0) then 1 else 0
  let v₁ : Matrix ((Fin 2 × Fin 2) × Fin 2) Unit ℂ :=
    fun i _ ↦ if i = ((1, 1), 1) then 1 else 0
  have hdecomp : classicalBellExt = (1 / 2 : ℝ) • (v₀ * v₀ᴴ) + (1 / 2 : ℝ) • (v₁ * v₁ᴴ) := by
    ext i j
    have hmul (v : Matrix ((Fin 2 × Fin 2) × Fin 2) Unit ℂ)
        (x y : (Fin 2 × Fin 2) × Fin 2) :
        (v * vᴴ) x y = v x () * star (v y ()) := by
      rw [Matrix.mul_apply, Fintype.sum_unique]; rfl
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hmul, hmul]
    simp only [classicalBellExt_apply, v₀, v₁, Complex.real_smul, apply_ite star]
    by_cases hi₀ : i = ((0, 0), 0) <;> by_cases hj₀ : j = ((0, 0), 0) <;>
      by_cases hi₁ : i = ((1, 1), 1) <;> by_cases hj₁ : j = ((1, 1), 1) <;>
      simp_all
  refine isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [hdecomp]
    exact ((posSemidef_self_mul_conjTranspose v₀).smul (by positivity)).add
      ((posSemidef_self_mul_conjTranspose v₁).smul (by positivity))
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, classicalBellExt_apply]
    norm_num

/-- Tracing out `G' = Fin 2` from `classicalBellExt` recovers `dephasedBell 0` (`ρ_0`). -/
@[simp, grind =] theorem partialTraceRight_classicalBellExt :
    classicalBellExt.partialTraceRight = dephasedBell 0 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [Matrix.partialTraceRight_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- The conditional mutual information of the classical extension `classicalBellExt` vanishes:
`I(A : B | G')_η = 0` (`main.tex` line 172). -/
@[simp, grind =] theorem condMutualInfo_classicalBellExt :
    condMutualInfo classicalBellExt = 0 := by
  have hS_ABE : classicalBellExt.vonNeumannEntropyTwo = 1 :=
    vonNeumannEntropyTwo_twoPointState (x₀ := (((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)))
      (x₁ := (((1 : Fin 2), (1 : Fin 2)), (1 : Fin 2))) (by decide)
  have hAE_eq : reducedAE classicalBellExt =
      Matrix.of fun i j : Fin 2 × Fin 2 ↦
        if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
        else if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ)
        else 0 := by
    ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩; rw [reducedAE_apply]
    fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;> simp
  have hBE_eq : reducedBE classicalBellExt =
      Matrix.of fun i j : Fin 2 × Fin 2 ↦
        if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
        else if i = (1, 1) ∧ j = (1, 1) then (1 / 2 : ℂ)
        else 0 := by
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩; rw [reducedBE_apply]
    fin_cases b₁ <;> fin_cases e₁ <;> fin_cases b₂ <;> fin_cases e₂ <;> simp
  have hE_eq : reducedE classicalBellExt =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 / 2 : ℂ)
        else if i = 1 ∧ j = 1 then (1 / 2 : ℂ)
        else 0 := by
    ext e₁ e₂; rw [reducedE_apply]; fin_cases e₁ <;> fin_cases e₂ <;> simp
  have hS_AE : (reducedAE classicalBellExt).vonNeumannEntropyTwo = 1 := by
    rw [hAE_eq]
    exact vonNeumannEntropyTwo_twoPointState (x₀ := ((0 : Fin 2), (0 : Fin 2)))
      (x₁ := ((1 : Fin 2), (1 : Fin 2))) (by decide)
  have hS_BE : (reducedBE classicalBellExt).vonNeumannEntropyTwo = 1 := by
    rw [hBE_eq]
    exact vonNeumannEntropyTwo_twoPointState (x₀ := ((0 : Fin 2), (0 : Fin 2)))
      (x₁ := ((1 : Fin 2), (1 : Fin 2))) (by decide)
  have hS_E : (reducedE classicalBellExt).vonNeumannEntropyTwo = 1 := by
    rw [hE_eq]
    exact vonNeumannEntropyTwo_twoPointState (x₀ := (0 : Fin 2)) (x₁ := (1 : Fin 2)) (by decide)
  rw [condMutualInfo_def, hS_AE, hS_BE, hS_ABE, hS_E]
  ring

end DephasedBell

end Papers.arxiv_2609_14031
