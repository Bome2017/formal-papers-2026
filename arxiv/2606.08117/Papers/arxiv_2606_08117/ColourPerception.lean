module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08117.ColourMeasurement
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.LindbladRebit
public import Papers.arxiv_2606_08117.MarkovianAffine
public import Papers.arxiv_2606_08117.SemigroupGenerator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Illuminant Channels, Opponency Channels, and Chromatic Distinguishability

Formalization of Sections 4.1–4.4 (`MarkovRebit.tex:1229-1480`) of Berthier, Niebel, and Provenzi
(`arXiv:2606.08117v1`): illuminant channels (§4.1), opponency channels (§4.2), parameter
admissibility (§4.3), and relative-entropy level sets and chromatic distinguishability (§4.4).

## Formalization notes

* `MarkovRebit.tex:1276-1277` (`Lindill`) prints spurious `± θ̇(0)` terms despite `R₁ = R₂ = I₂`
  (`θ̇(0) = 0`) and line 1275 having no commutator (`exists_illuminantLindbladian_rot_discrepancy`).
* `MarkovRebit.tex:1354` states PSD opponency eigenvalues (`eq:eigenvs`) are negative; on the
  rank-deficient boundary `α₁₁ * α₂₂ = α₁₂²`, `λ_+ = 0` (`exists_opponencyEigenvaluePos_eq_zero`).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Private matrix exponential and 1D affine ODE helpers -/

private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * s)) s := by
  simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp

section MatrixExp
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma hasDerivAt_matrix_linfty {n : ℕ} {y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {y' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hy : ∀ i j : Fin n, HasDerivAt (fun u ↦ y u i j) (y' i j) s) : HasDerivAt y y' s := by
  have hsum : HasDerivAt (fun u ↦ ∑ i, ∑ j, y u i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, y' i j • Matrix.single i j (1 : ℝ)) s := HasDerivAt.fun_sum fun i _ ↦
    HasDerivAt.fun_sum fun j _ ↦ (hy i j).smul_const (Matrix.single i j (1 : ℝ))
  have hrew (M : Matrix (Fin n) (Fin n) ℝ) :
      ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) = M := by
    conv_rhs => rw [matrix_eq_sum_single M]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_single, smul_eq_mul, mul_one]
  convert hsum using 1
  · exact funext fun u ↦ (hrew (y u)).symm
  · exact (hrew y').symm

private lemma eq_exp_smul_linfty {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Matrix (Fin n) (Fin n) ℝ) (hy0 : y 0 = 1)
    (hy' : ∀ t : ℝ, HasDerivAt y (G * y t) t) (t : ℝ) : y t = NormedSpace.exp (t • G) := by
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp ((-s) • G) * y s
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ NormedSpace.exp ((-u) • G))
        (-(NormedSpace.exp ((-s) • G) * G)) s := by
      simpa [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const G (-s)).scomp s (hasDerivAt_id s).neg
    convert h1.mul (hy' s) using 1; rw [neg_mul, mul_assoc, neg_add_cancel]
  have heq : NormedSpace.exp ((-t) • G) * y t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
      (fun s ↦ (hf s).deriv) t 0).trans (by simp [f, hy0])
  have hcomm : Commute (t • G) ((-t) • G) := by
    simp only [Commute, SemiconjBy, smul_mul_smul_comm, mul_comm]
  calc y t = (NormedSpace.exp (t • G) * NormedSpace.exp ((-t) • G)) * y t := by
        rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (t • G) := by rw [mul_assoc, heq, mul_one]

private lemma eq_exp_smul_of_entries_linfty {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Matrix (Fin n) (Fin n) ℝ) (hy0 : y 0 = 1)
    (hy' : ∀ s i j, HasDerivAt (fun u ↦ y u i j) ((G * y s) i j) s) (t : ℝ) :
    y t = NormedSpace.exp (t • G) :=
  eq_exp_smul_linfty G y hy0 (fun s ↦ hasDerivAt_matrix_linfty (hy' s)) t

private lemma hasDerivAt_exp_smul_entry_linfty {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • G) i j) ((G * NormedSpace.exp (s • G)) i j) s := by
  let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcont : Continuous φ := by
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j
    rw [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]; fun_prop
  have hexp : HasDerivAt (fun u ↦ NormedSpace.exp (u • G)) (G * NormedSpace.exp (s • G)) s := by
    rw [(((Commute.refl G).smul_right s).exp_right).eq]; exact hasDerivAt_exp_smul_const G s
  exact (⟨φ, hcont⟩ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hexp

end MatrixExp

private lemma eq_exp_smul_of_entries {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (y : ℝ → Matrix (Fin n) (Fin n) ℝ) (hy0 : y 0 = 1)
    (hy' : ∀ s i j, HasDerivAt (fun u ↦ y u i j) ((G * y s) i j) s) (t : ℝ) :
    y t = NormedSpace.exp (t • G) := by
  convert eq_exp_smul_of_entries_linfty G y hy0 hy' t
  exact (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm

private lemma hasDerivAt_exp_smul_entry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • G) i j) ((G * NormedSpace.exp (s • G)) i j) s := by
  convert hasDerivAt_exp_smul_entry_linfty G i j s <;>
    exact (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm

private lemma exp_smul_scaleMat (a b t : ℝ) :
    NormedSpace.exp (t • scaleMat a b) = scaleMat (Real.exp (a * t)) (Real.exp (b * t)) := by
  symm
  let y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ scaleMat (Real.exp (a * u)) (Real.exp (b * u))
  refine eq_exp_smul_of_entries (scaleMat a b) y
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [y]) (fun s i j ↦ ?_) t
  fin_cases i <;> fin_cases j
  · simpa [y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_mul a s
  · simpa [y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
  · simpa [y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s (0 : ℝ)
  · simpa [y, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_exp_mul b s

private lemma hasDerivAt_aff1d (a b x t : ℝ) :
    HasDerivAt (fun u ↦ if a = 0 then x + 2 * b * u
        else x * Real.exp (-2 * a * u) + (b / a) * (1 - Real.exp (-2 * a * u)))
      (-2 * a * (if a = 0 then x + 2 * b * t
        else x * Real.exp (-2 * a * t) + (b / a) * (1 - Real.exp (-2 * a * t))) + 2 * b) t := by
  by_cases h0 : a = 0
  · simp only [h0, ↓reduceIte, mul_zero, zero_mul, zero_add]
    convert (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).const_mul (2 * b)) using 1; ring
  · simp only [h0, ↓reduceIte]
    have h1 := ((hasDerivAt_exp_mul (-2 * a) t).const_mul x).fun_add
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_exp_mul (-2 * a) t)).const_mul (b / a))
    convert h1 using 1; field_simp [h0]; ring

private lemma tendsto_aff1d {a x lim : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ ↦ x * Real.exp (-2 * a * t) + lim * (1 - Real.exp (-2 * a * t)))
      Filter.atTop (nhds lim) := by
  have he : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * a * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (r := -2 * a) (by linarith) Filter.tendsto_id)
  simpa using ((tendsto_const_nhds (x := x)).mul he).add
    ((tendsto_const_nhds (x := lim)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub he))

private lemma aff1d_zero_eq_zero_iff (a b t : ℝ) (ht : 0 < t) :
    (if a = 0 then 4 * b * t else (2 * b / a) * (1 - Real.exp (-2 * a * t))) = 0 → b = 0 := by
  intro heq; split_ifs at heq with hc
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right ht.ne')).resolve_left (by norm_num)
  · have hexp : 1 - Real.exp (-2 * a * t) ≠ 0 := by
      have hne : (-2 : ℝ) * a * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) ht.ne'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [Real.exp_lt_one_iff.mpr hlt]
      · linarith [Real.one_lt_exp_iff.mpr hgt]
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp
      ((mul_eq_zero.mp heq).resolve_right hexp)).resolve_right hc)).resolve_left (by norm_num)

/-! ### Part 1: Illuminant channels (`def3.1`, §4.1, `MarkovRebit.tex:1229-1315`) -/

/-- Kossakowski matrix of an illuminant channel (`MarkovRebit.tex:1275`). -/
def illuminantMatrix (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![α₁₁, 0, α₁₃], ![0, α₂₂, α₂₃], ![α₁₃, α₂₃, α₃₃]]

theorem illuminantMatrix_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ =
      Matrix.of ![![α₁₁, 0, α₁₃], ![0, α₂₂, α₂₃], ![α₁₃, α₂₃, α₃₃]] := by rfl

@[simp] theorem illuminantMatrix_apply (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) (i j : Fin 3) :
    illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ i j =
      ![![α₁₁, 0, α₁₃], ![0, α₂₂, α₂₃], ![α₁₃, α₂₃, α₃₃]] i j := by rfl

theorem isSymm_illuminantMatrix (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Illuminant Lindbladian generator (`def3.1`, `Lindill`) with zero unitary rotation (`ω = 0`).
-/
def illuminantLindbladian (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  rebitLindbladian 0 (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃)

theorem illuminantLindbladian_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) : illuminantLindbladian α₁₁ α₂₂ α₃₃
    α₁₃ α₂₃ = rebitLindbladian 0 (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) := by rfl

/-- Decomposition of `illuminantLindbladian` (`Lindill`, line 1275). -/
theorem illuminantLindbladian_eq_sum (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ =
      α₁₁ • rebitDiagL 0 + α₂₂ • rebitDiagL 1 + α₃₃ • rebitDiagL 2 +
        α₁₃ • rebitSymmOffDiagL 0 2 + α₂₃ • rebitSymmOffDiagL 1 2 := by
  ext1 X; rw [illuminantLindbladian_def, rebitLindbladian_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, LinearMap.add_apply, LinearMap.smul_apply,
    rebitDiagL_apply, rebitSymmOffDiagL_apply, rebitCommutator_def, zero_smul,
    Matrix.commutatorDerivation_apply, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add,
    illuminantMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add]
  abel

theorem illuminantLindbladian_genMat (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    rebitLindbladianGenMat 0 (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) =
      scaleMat (-2 * (α₂₂ + α₃₃)) (-2 * (α₁₁ + α₃₃)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem illuminantLindbladian_drift (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    rebitLindbladianDrift (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) =
      blochVec (-4 * α₂₃) (4 * α₁₃) := by apply ext_blochVec <;> simp

/-- Action of `illuminantLindbladian` on `rebitDensity s` (without the spurious `θ̇(0)` terms in
`MarkovRebit.tex:1276-1277`). -/
theorem illuminantLindbladian_rebitDensity (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ (rebitDensity s) =
      -((α₂₂ + α₃₃) * s 0 + 2 * α₂₃) • sigma1 - ((α₁₁ + α₃₃) * s 1 - 2 * α₁₃) • sigma2 := by
  rw [illuminantLindbladian_def,
    rebitLindbladian_rebitDensity 0 (isSymm_illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃),
    illuminantLindbladian_genMat, illuminantLindbladian_drift]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Errata witness (`MarkovRebit.tex:1276-1277`): whenever `θdot ≠ 0`, the expanded formula in
`Lindill` with `± θdot` terms differs from `illuminantLindbladian` at `s = (1, 0)`. -/
theorem exists_illuminantLindbladian_rot_discrepancy
    (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ θdot : ℝ) (hθ : θdot ≠ 0) :
    ∃ s : EuclideanSpace ℝ (Fin 2),
      illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ (rebitDensity s) ≠
        -((α₂₂ + α₃₃) * s 0 + 2 * α₂₃ + θdot * s 1) • sigma1 -
          ((α₁₁ + α₃₃) * s 1 - 2 * α₁₃ - θdot * s 0) • sigma2 := by
  refine ⟨blochVec 1 0, fun h ↦ hθ ?_⟩
  rw [illuminantLindbladian_rebitDensity] at h; have h1 := congr_fun₂ h 0 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, sigma1_zero_one, sigma2_zero_one, smul_eq_mul,
    mul_zero, mul_one, zero_sub, blochVec_zero, blochVec_one] at h1
  linarith

/-- Explicit Bloch-vector flow `s(t)` generated by `illuminantLindbladian` (`eq:system`, extended
continuously at vanishing marginal rates by linear drift). -/
def illuminantBlochFlow (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  blochVec
    (if α₂₂ + α₃₃ = 0 then s 0 - 4 * α₂₃ * t
     else s 0 * Real.exp (-2 * (α₂₂ + α₃₃) * t) -
       (2 * α₂₃ / (α₂₂ + α₃₃)) * (1 - Real.exp (-2 * (α₂₂ + α₃₃) * t)))
    (if α₁₁ + α₃₃ = 0 then s 1 + 4 * α₁₃ * t
     else s 1 * Real.exp (-2 * (α₁₁ + α₃₃) * t) +
       (2 * α₁₃ / (α₁₁ + α₃₃)) * (1 - Real.exp (-2 * (α₁₁ + α₃₃) * t)))

theorem illuminantBlochFlow_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s = blochVec
      (if α₂₂ + α₃₃ = 0 then s 0 - 4 * α₂₃ * t
       else s 0 * Real.exp (-2 * (α₂₂ + α₃₃) * t) -
         (2 * α₂₃ / (α₂₂ + α₃₃)) * (1 - Real.exp (-2 * (α₂₂ + α₃₃) * t)))
      (if α₁₁ + α₃₃ = 0 then s 1 + 4 * α₁₃ * t
       else s 1 * Real.exp (-2 * (α₁₁ + α₃₃) * t) +
         (2 * α₁₃ / (α₁₁ + α₃₃)) * (1 - Real.exp (-2 * (α₁₁ + α₃₃) * t))) := by rfl

@[simp] theorem illuminantBlochFlow_zero_time (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) : illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 s = s := by
  apply ext_blochVec <;> simp [illuminantBlochFlow_def]

theorem illuminantBlochFlow_eq_system {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (h₂₃ : α₂₂ + α₃₃ ≠ 0) (h₁₃ : α₁₁ + α₃₃ ≠ 0) (t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s = blochVec
      (s 0 * Real.exp (-2 * (α₂₂ + α₃₃) * t) -
        (2 * α₂₃ / (α₂₂ + α₃₃)) * (1 - Real.exp (-2 * (α₂₂ + α₃₃) * t)))
      (s 1 * Real.exp (-2 * (α₁₁ + α₃₃) * t) +
        (2 * α₁₃ / (α₁₁ + α₃₃)) * (1 - Real.exp (-2 * (α₁₁ + α₃₃) * t))) := by
  simp [illuminantBlochFlow_def, h₂₃, h₁₃]

theorem hasDerivAt_illuminantBlochFlow_zero (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun u ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ u s 0)
      (-2 * (α₂₂ + α₃₃) * illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s 0 - 4 * α₂₃) t := by
  convert hasDerivAt_aff1d (α₂₂ + α₃₃) (-2 * α₂₃) (s 0) t using 1
  · ext u; simp only [illuminantBlochFlow_def, blochVec_zero]; split_ifs <;> ring
  · simp only [illuminantBlochFlow_def, blochVec_zero]; split_ifs <;> ring

theorem hasDerivAt_illuminantBlochFlow_one (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun u ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ u s 1)
      (-2 * (α₁₁ + α₃₃) * illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s 1 + 4 * α₁₃) t := by
  convert hasDerivAt_aff1d (α₁₁ + α₃₃) (2 * α₁₃) (s 1) t using 1
  · ext u; simp only [illuminantBlochFlow_def, blochVec_one]; split_ifs <;> ring
  · simp only [illuminantBlochFlow_def, blochVec_one]; split_ifs <;> ring

private lemma exp_smul_illuminantHomogGenMat (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ) :
    NormedSpace.exp (t • homogGenMat (rebitLindbladianGenMat 0
        (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃))
      (rebitLindbladianDrift (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃))) = Matrix.of ![![1, 0, 0],
        ![illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 0, Real.exp (-2 * (α₂₂ + α₃₃) * t), 0],
        ![illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 1, 0,
          Real.exp (-2 * (α₁₁ + α₃₃) * t)]] := by
  symm
  let G := homogGenMat (rebitLindbladianGenMat 0 (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃))
    (rebitLindbladianDrift (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃))
  let y : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ Matrix.of ![![1, 0, 0],
    ![illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ u 0 0, Real.exp (-2 * (α₂₂ + α₃₃) * u), 0],
    ![illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ u 0 1, 0, Real.exp (-2 * (α₁₁ + α₃₃) * u)]]
  refine eq_exp_smul_of_entries G y (by ext i j; fin_cases i <;> fin_cases j <;> simp [y])
    (fun s i j ↦ ?_) t
  dsimp only [G]; rw [illuminantLindbladian_genMat, illuminantLindbladian_drift]
  fin_cases i <;> fin_cases j <;> simp only [y, Matrix.of_apply]
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · refine (hasDerivAt_illuminantBlochFlow_zero α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine (hasDerivAt_exp_mul (-2 * (α₂₂ + α₃₃)) s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three]
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · refine (hasDerivAt_illuminantBlochFlow_one α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · refine (hasDerivAt_exp_mul (-2 * (α₁₁ + α₃₃)) s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three]

private lemma illuminantBlochFlow_eq_add_scale (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s =
      (scaleMat (Real.exp (-2 * (α₂₂ + α₃₃) * t))
        (Real.exp (-2 * (α₁₁ + α₃₃) * t))).toEuclideanLin s +
          illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 := by
  apply ext_blochVec <;>
    · simp only [illuminantBlochFlow_def, PiLp.add_apply, toEuclideanLin_apply_zero,
        toEuclideanLin_apply_one, scaleMat_apply_zero_zero, scaleMat_apply_zero_one,
        scaleMat_apply_one_zero, scaleMat_apply_one_one, blochVec_zero, blochVec_one,
        PiLp.zero_apply, zero_mul, add_zero, zero_add]
      split_ifs with h <;> simp [h] <;> ring

theorem expSuperop_illuminantLindbladian_rebitDensity (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) (rebitDensity s) =
      rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s) := by
  rw [illuminantLindbladian_def,
    expSuperop_rebitLindbladian_rebitDensity 0 (isSymm_illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃),
    exp_smul_illuminantHomogGenMat]
  dsimp only; congr 1; rw [illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s]
  apply ext_blochVec <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem isCompletelyPositiveMap_expSuperop_illuminantLindbladian {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsCompletelyPositiveMap
      (Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃)) :=
  isCompletelyPositiveMap_expSuperop_rebitLindbladian 0 hM ht

theorem isTracePreservingMap_expSuperop_illuminantLindbladian (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t : ℝ) :
    Matrix.IsTracePreservingMap
      (Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃)) :=
  isTracePreservingMap_expSuperop_rebitLindbladian 0 _ t

theorem preservesBlochDisk_illuminantBlochFlow {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    PreservesBlochDisk (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t) := by
  rw [preservesBlochDisk_iff]; intro s hs
  have h := (preservesBlochDisk_iff.mp
    (preservesBlochDisk_expSuperop_rebitLindbladian 0 hM ht)) s hs
  change blochVecOf (Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃)
    (rebitDensity s)) ∈ blochDisk at h
  rwa [expSuperop_illuminantLindbladian_rebitDensity, blochVecOf_rebitDensity] at h

theorem illuminantBlochFlow_add (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₁ t₂ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ (t₁ + t₂) s =
      illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₁
        (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₂ s) := by
  apply rebitDensity_injective
  rw [← expSuperop_illuminantLindbladian_rebitDensity,
    ← expSuperop_illuminantLindbladian_rebitDensity,
    ← expSuperop_illuminantLindbladian_rebitDensity, Matrix.expSuperop_add_apply]

/-- Adapted post-measurement state (`eq:rhost`, `MarkovRebit.tex:1257`): for an adapted observer
`e_a` (`v_{e_a} = 0`, `0 < e₀`), `φ^t_{e_a}(s) = ρ_{s(t)} = C(t)(ρ_s)`. -/
theorem ludersPostState_illuminant_adapted {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ e₀ t : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) (ht : 0 ≤ t)
    (he₀ : 0 < e₀) {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ blochDisk) :
    (ludersExpectation e₀ 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s))⁻¹ •
        ludersPostGeneral e₀ 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s) =
      Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) (rebitDensity s) := by
  rw [ludersPostState_eq he₀ zero_mem_blochDisk
    (preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht) s hs)
    (by simp), einsteinAdd_zero_left, expSuperop_illuminantLindbladian_rebitDensity]

/-- Stationary Bloch vector `v_{s_0} = (-2 α₂₃ / (α₂₂ + α₃₃), 2 α₁₃ / (α₁₁ + α₃₃))`
(`MarkovRebit.tex:1297-1299`). -/
def illuminantStationary (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  blochVec (-(2 * α₂₃ / (α₂₂ + α₃₃))) (2 * α₁₃ / (α₁₁ + α₃₃))

theorem illuminantStationary_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ =
      blochVec (-(2 * α₂₃ / (α₂₂ + α₃₃))) (2 * α₁₃ / (α₁₁ + α₃₃)) := by rfl

@[simp] theorem illuminantStationary_zero (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 = -(2 * α₂₃ / (α₂₂ + α₃₃)) := by
  simp [illuminantStationary_def]

@[simp] theorem illuminantStationary_one (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 1 = 2 * α₁₃ / (α₁₁ + α₃₃) := by
  simp [illuminantStationary_def]

theorem illuminantBlochFlow_stationary {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (h₂₃ : α₂₂ + α₃₃ ≠ 0) (h₁₃ : α₁₁ + α₃₃ ≠ 0) (t : ℝ) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t (illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) =
      illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ := by
  rw [illuminantBlochFlow_eq_system h₂₃ h₁₃]; apply ext_blochVec <;> simp <;> ring

theorem tendsto_illuminantBlochFlow_atTop {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (h₂₃ : 0 < α₂₂ + α₃₃) (h₁₃ : 0 < α₁₁ + α₃₃) (s : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s) Filter.atTop
      (nhds (illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃)) := by
  have hpi : Filter.Tendsto (fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s i) Filter.atTop
      (nhds (WithLp.toLp 2 fun i : Fin 2 ↦ illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ i)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · change Filter.Tendsto (fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s 0)
        Filter.atTop (nhds (illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0))
      rw [illuminantStationary_zero]
      exact (tendsto_aff1d (x := s 0) (lim := -(2 * α₂₃ / (α₂₂ + α₃₃))) h₂₃).congr fun t ↦ by
        simp [illuminantBlochFlow_eq_system h₂₃.ne' h₁₃.ne']; ring
    · change Filter.Tendsto (fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s 1)
        Filter.atTop (nhds (illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 1))
      rw [illuminantStationary_one]
      exact (tendsto_aff1d (x := s 1) (lim := 2 * α₁₃ / (α₁₁ + α₃₃)) h₁₃).congr fun t ↦ by
        simp [illuminantBlochFlow_eq_system h₂₃.ne' h₁₃.ne']
  simpa [show ∀ u : EuclideanSpace ℝ (Fin 2), WithLp.toLp 2 (fun i : Fin 2 ↦ u i) = u from
    fun u ↦ by ext i; rfl] using hpi

theorem illuminantStationary_mem_blochDisk {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef)
    (h₂₃ : 0 < α₂₂ + α₃₃) (h₁₃ : 0 < α₁₁ + α₃₃) :
    illuminantStationary α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ ∈ blochDisk :=
  isCompact_blochDisk.isClosed.mem_of_tendsto (tendsto_illuminantBlochFlow_atTop h₂₃ h₁₃ 0)
    (Filter.eventually_atTop.mpr ⟨0, fun _ ht ↦
      preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht)
        0 zero_mem_blochDisk⟩)

theorem illuminantBlochFlow_apply_zero_eq_zero_iff (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 = 0 ↔ α₁₃ = 0 ∧ α₂₃ = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [illuminantBlochFlow_def, blochVec_zero, blochVec_one, PiLp.zero_apply,
      zero_mul, zero_sub, zero_add] at h0 h1
    refine ⟨aff1d_zero_eq_zero_iff (α₁₁ + α₃₃) α₁₃ t ht h1,
      aff1d_zero_eq_zero_iff (α₂₂ + α₃₃) α₂₃ t ht ?_⟩
    split_ifs at h0 ⊢ with hc <;> linarith
  · rintro ⟨rfl, rfl⟩; apply ext_blochVec <;> simp [illuminantBlochFlow_def]

/-- Unitality characterization (`MarkovRebit.tex:1304`): an illuminant channel preserves `0` for
all `t ≥ 0` if and only if `α₁₃ = 0 ∧ α₂₃ = 0`. -/
theorem illuminant_unital_iff (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    (∀ t : ℝ, 0 ≤ t → illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 = 0) ↔
      α₁₃ = 0 ∧ α₂₃ = 0 :=
  ⟨fun h ↦ (illuminantBlochFlow_apply_zero_eq_zero_iff α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ zero_lt_one).mp
      (h 1 zero_le_one),
   fun ⟨h1, h2⟩ t _ ↦ by subst h1 h2; apply ext_blochVec <;> simp [illuminantBlochFlow_def]⟩

theorem expSuperop_illuminantLindbladian_sigma0_eq_iff (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    (∀ t : ℝ, 0 ≤ t →
        Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) sigma0 = sigma0) ↔
      α₁₃ = 0 ∧ α₂₃ = 0 := by
  simp_rw [show ∀ t : ℝ,
      Matrix.expSuperop t (illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) sigma0 = sigma0 ↔
        illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 = 0 from fun t ↦ by
    have hs : sigma0 = (2 : ℝ) • rebitDensity 0 := by
      rw [rebitDensity_zero_vec, smul_smul]; norm_num
    rw [hs, map_smul, expSuperop_illuminantLindbladian_rebitDensity,
      smul_right_inj (by norm_num : (2 : ℝ) ≠ 0), rebitDensity_eq_iff]]
  exact illuminant_unital_iff α₁₁ α₂₂ α₃₃ α₁₃ α₂₃

private lemma coupling_zero_of_diag_zero_of_posSemidef_illuminant {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) :
    (α₂₂ + α₃₃ = 0 → α₂₃ = 0) ∧ (α₁₁ + α₃₃ = 0 → α₁₃ = 0) := by
  have h11 : 0 ≤ α₁₁ := by simpa using hM.diag_nonneg (i := 0)
  have h22 : 0 ≤ α₂₂ := by simpa using hM.diag_nonneg (i := 1)
  have h33 : 0 ≤ α₃₃ := by simpa using hM.diag_nonneg (i := 2)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM
  refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun hz ↦ by_contra fun hne ↦ ?_⟩
  · have hq := hM.2 ![0, -1, α₂₃]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, show α₂₂ = 0 by linarith,
      show α₃₃ = 0 by linarith] at hq
    nlinarith [sq_pos_iff.mpr hne]
  · have hq := hM.2 ![-1, 0, α₁₃]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, show α₁₁ = 0 by linarith,
      show α₃₃ = 0 by linarith] at hq
    nlinarith [sq_pos_iff.mpr hne]

/-- Every valid illuminant channel defines a `MarkovianRebitChannel` whose affine component is
itself Markovian (`HasMarkovianAffineComponent`). -/
theorem exists_markovianAffineComponent_of_illuminant {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) :
    ∃ C : MarkovianRebitChannel, C.HasMarkovianAffineComponent ∧
      (∀ t, C.θ₁ t = 0) ∧ (∀ t, C.θ₂ t = 0) ∧
      (∀ t, C.lam₁ t = Real.exp (-2 * (α₂₂ + α₃₃) * t)) ∧
      (∀ t, C.lam₂ t = Real.exp (-2 * (α₁₁ + α₃₃) * t)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s, C.action t s = illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s := by
  obtain ⟨h23, h13⟩ := coupling_zero_of_diag_zero_of_posSemidef_illuminant hM
  have hcont (a b : ℝ) (hab : a = 0 → b = 0) : ContinuousOn
      (fun t ↦ if a = 0 then -4 * b * t else -(2 * b / a) * (1 - Real.exp (-2 * a * t)))
      (Set.Ici 0) := by
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, hab ha, mul_zero, zero_mul]; exact continuousOn_const
    · simp only [ha, ↓reduceIte]; fun_prop
  have hcont_w : ContinuousOn (fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)
      (Set.Ici 0) := by
    rw [show (fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0) =
        fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0 i
      from funext fun t ↦ by ext i; rfl]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · simpa [illuminantBlochFlow_def] using hcont (α₂₂ + α₃₃) α₂₃ h23
    · convert hcont (α₁₁ + α₃₃) (-α₁₃) (fun h ↦ neg_eq_zero.mpr (h13 h)) using 2 with t
      simp [illuminantBlochFlow_def]; split_ifs <;> ring
  have hact (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      rebitChannelAction 0 (Real.exp (-2 * (α₂₂ + α₃₃) * t)) (Real.exp (-2 * (α₁₁ + α₃₃) * t)) 0
          (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0) v =
        illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t v := by
    rw [rebitChannelAction_eq_linear_add_shift, rotMat_zero, one_mul, mul_one,
      illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t v]
    apply ext_blochVec <;> simp
  let C : MarkovianRebitChannel :=
    { θ₁ := fun _ ↦ 0, lam₁ := fun t ↦ Real.exp (-2 * (α₂₂ + α₃₃) * t)
      lam₂ := fun t ↦ Real.exp (-2 * (α₁₁ + α₃₃) * t), θ₂ := fun _ ↦ 0
      w := fun t ↦ illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0
      semigroup := fun _ _ _ _ _ _ ↦ by rw [hact, hact, hact, illuminantBlochFlow_add]
      zero_id := fun _ _ ↦ by rw [hact, illuminantBlochFlow_zero_time]
      continuousOn_θ₁ := continuousOn_const, continuousOn_lam₁ := by fun_prop
      continuousOn_lam₂ := by fun_prop, continuousOn_θ₂ := continuousOn_const
      continuousOn_w := hcont_w
      preserves_blochDisk := fun t ht ↦ by
        rw [preservesBlochDisk_iff]; intro v hv; rw [hact]
        exact preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht) v hv
      channel_constraints := fun t ht ↦ by
        have hcp := isCompletelyPositiveMap_expSuperop_illuminantLindbladian hM ht
        rw [illuminantLindbladian_def, expSuperop_rebitLindbladian_eq_rebitLinearMap 0
          (isSymm_illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) t, exp_smul_illuminantHomogGenMat,
          illuminantLindbladian_genMat, exp_smul_scaleMat] at hcp
        have hcp' : Matrix.IsCompletelyPositiveMap (rebitLinearMap
            (rotMat 0 * scaleMat (Real.exp (-2 * (α₂₂ + α₃₃) * t))
              (Real.exp (-2 * (α₁₁ + α₃₃) * t)) * rotMat 0)
            ((rotMat 0).toEuclideanLin (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0))
            (Real.exp (-2 * (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 0 +
              illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 1 1) * t))) := by
          convert hcp using 2 <;> simp [rotMat_zero]
        exact satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_of_nonneg
          (Real.exp_pos _).le (Real.exp_pos _).le hcp' }
  refine ⟨C, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun t _ s ↦ by simpa [C] using hact t s⟩
  rw [MarkovianRebitChannel.hasMarkovianAffineComponent_iff]; intro t₁ t₂ _ _ v _
  simp only [MarkovianRebitChannel.affinePart_apply, affineAction_def, C]
  rw [← illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃,
    ← illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃,
    ← illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃, illuminantBlochFlow_add]

theorem illuminantBlochFlow_hasMarkovianAffineComponent_iff (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ) :
    (∃ C : MarkovianRebitChannel, C.HasMarkovianAffineComponent ∧
        ∀ t : ℝ, 0 ≤ t → ∀ s, C.action t s = illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t s) ↔
      ∃ α₁₁' α₂₂' α₃₃' : ℝ, α₂₂' + α₃₃' = α₂₂ + α₃₃ ∧ α₁₁' + α₃₃' = α₁₁ + α₃₃ ∧
        (illuminantMatrix α₁₁' α₂₂' α₃₃' α₁₃ α₂₃).PosSemidef := by
  constructor
  · rintro ⟨C, _, hact⟩
    have hpres : ∀ t : ℝ, 0 ≤ t →
        PreservesBlochDisk (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t) := fun t ht ↦ by
      rw [preservesBlochDisk_iff]; intro v hv; rw [← hact t ht v, C.action_apply]
      exact (preservesBlochDisk_iff.mp (C.preserves_blochDisk t ht)) v hv
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M
        (2 * (α₂₂ + α₃₃)) (2 * (α₁₁ + α₃₃)) (-4 * α₂₃) (4 * α₁₃) := by
      refine (proposition_5_preservesBlochDisk_iff 0 (2 * (α₂₂ + α₃₃)) (2 * (α₁₁ + α₃₃))
        (-4 * α₂₃) (4 * α₁₃)).mp fun t ht ↦ ?_
      have hG : unitalGenMat (-(2 * (α₂₂ + α₃₃) + 2 * (α₁₁ + α₃₃)) / 2)
          (-(2 * (α₂₂ + α₃₃) - 2 * (α₁₁ + α₃₃)) / 2) (2 * 0) =
          rebitLindbladianGenMat 0 (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      have hd : blochVec (-4 * α₂₃) (4 * α₁₃) =
          rebitLindbladianDrift (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃) := by
        apply ext_blochVec <;> simp
      rw [hG, hd, exp_smul_illuminantHomogGenMat, preservesBlochDisk_iff]; intro v hv
      convert (preservesBlochDisk_iff.mp (hpres t ht)) v hv using 1
      rw [illuminantBlochFlow_eq_add_scale α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t v]
      apply ext_blochVec <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hsymm := hM.isSymm
    obtain ⟨hpsd, h01, ha1, ha2, hb1, hb2⟩ := prop5KossakowskiMatrix_iff.mp hM
    have hMeq : M = illuminantMatrix (M 0 0) (M 1 1) (M 2 2) α₁₃ α₂₃ := by
      have h10 : M 1 0 = 0 := by simpa [h01] using congr_fun₂ hsymm 0 1
      have h20 : M 2 0 = M 0 2 := congr_fun₂ hsymm 0 2
      have h21 : M 2 1 = M 1 2 := congr_fun₂ hsymm 1 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h20, h21] <;> linarith
    exact ⟨M 0 0, M 1 1, M 2 2, by linarith, by linarith, hMeq ▸ hpsd⟩
  · rintro ⟨α₁₁', α₂₂', α₃₃', heq1, heq2, hM'⟩
    obtain ⟨C, haff, _, _, _, _, hact⟩ := exists_markovianAffineComponent_of_illuminant hM'
    exact ⟨C, haff, fun t ht s ↦ by rw [hact t ht s]; simp [illuminantBlochFlow_def, heq1, heq2]⟩

/-! ### Part 2: Opponency channels (`def3.2`, §4.2, `MarkovRebit.tex:1317-1380`) -/

/-- Kossakowski matrix of an opponency channel (`MarkovRebit.tex:1350-1352`). -/
def opponencyMatrix (α₁₁ α₂₂ α₁₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![α₁₁, α₁₂, 0], ![α₁₂, α₂₂, 0], ![0, 0, 0]]

theorem opponencyMatrix_def (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyMatrix α₁₁ α₂₂ α₁₂ =
    Matrix.of ![![α₁₁, α₁₂, 0], ![α₁₂, α₂₂, 0], ![0, 0, 0]] := by rfl

@[simp] theorem opponencyMatrix_apply (α₁₁ α₂₂ α₁₂ : ℝ) (i j : Fin 3) :
    opponencyMatrix α₁₁ α₂₂ α₁₂ i j =
      ![![α₁₁, α₁₂, 0], ![α₁₂, α₂₂, 0], ![0, 0, 0]] i j := by rfl

theorem isSymm_opponencyMatrix (α₁₁ α₂₂ α₁₂ : ℝ) : (opponencyMatrix α₁₁ α₂₂ α₁₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem posSemidef_opponencyMatrix_iff (α₁₁ α₂₂ α₁₂ : ℝ) :
    (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef ↔ 0 ≤ α₁₁ ∧ 0 ≤ α₂₂ ∧ α₁₂ ^ 2 ≤ α₁₁ * α₂₂ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; constructor
  · rintro ⟨_, hq⟩
    have h0 : 0 ≤ α₁₁ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hq ![1, 0, 0]
    have h1 : 0 ≤ α₂₂ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hq ![0, 1, 0]
    refine ⟨h0, h1, ?_⟩
    rcases eq_or_lt_of_le h0 with rfl | h0p
    · by_contra hlt; push Not at hlt; have ht := hq ![-(α₂₂ + 1), 2 * α₁₂, 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, star_trivial, Fin.isValue,
        opponencyMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
      nlinarith
    · have ht := hq ![-α₁₂ / α₁₁, 1, 0]
      have hq' : star ![-α₁₂ / α₁₁, 1, 0] ⬝ᵥ opponencyMatrix α₁₁ α₂₂ α₁₂ *ᵥ
          ![-α₁₂ / α₁₁, 1, 0] = α₂₂ - α₁₂ ^ 2 / α₁₁ := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [h0p.ne']; ring
      have ht' : 0 ≤ α₂₂ - α₁₂ ^ 2 / α₁₁ := by linarith
      linarith [(div_le_iff₀ h0p).mp (sub_nonneg.mp ht'), mul_comm α₁₁ α₂₂]
  · rintro ⟨h0, h1, hdet⟩
    refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
               exact isSymm_opponencyMatrix α₁₁ α₂₂ α₁₂, fun x ↦ ?_⟩
    rw [show star x ⬝ᵥ opponencyMatrix α₁₁ α₂₂ α₁₂ *ᵥ x =
        α₁₁ * x 0 ^ 2 + 2 * α₁₂ * x 0 * x 1 + α₂₂ * x 1 ^ 2 by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
    rcases eq_or_lt_of_le h0 with rfl | h0p
    · have ha12 : α₁₂ = 0 := by nlinarith [sq_nonneg α₁₂]
      simp only [ha12, zero_mul, mul_zero, zero_add]; positivity
    · rw [show α₁₁ * x 0 ^ 2 + 2 * α₁₂ * x 0 * x 1 + α₂₂ * x 1 ^ 2 =
          α₁₁ * (x 0 + α₁₂ / α₁₁ * x 1) ^ 2 + (α₂₂ - α₁₂ ^ 2 / α₁₁) * x 1 ^ 2 by
        field_simp [h0p.ne']; ring]
      have hd : 0 ≤ α₂₂ - α₁₂ ^ 2 / α₁₁ := by
        rw [sub_nonneg, div_le_iff₀ h0p]; linarith [mul_comm α₂₂ α₁₁]
      positivity

/-- Opponency Lindbladian generator (`def3.2`, `Lindopp`). -/
def opponencyLindbladian (α₁₁ α₂₂ α₁₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  rebitLindbladian 0 (opponencyMatrix α₁₁ α₂₂ α₁₂)

theorem opponencyLindbladian_def (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyLindbladian α₁₁ α₂₂ α₁₂ =
    rebitLindbladian 0 (opponencyMatrix α₁₁ α₂₂ α₁₂) := by rfl

/-- `2 × 2` linear Bloch-vector generator matrix (`MarkovRebit.tex:1341`). -/
def opponencySystemMat (α₁₁ α₂₂ α₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * α₂₂, 2 * α₁₂], ![2 * α₁₂, -2 * α₁₁]]

theorem opponencySystemMat_def (α₁₁ α₂₂ α₁₂ : ℝ) : opponencySystemMat α₁₁ α₂₂ α₁₂ =
    Matrix.of ![![-2 * α₂₂, 2 * α₁₂], ![2 * α₁₂, -2 * α₁₁]] := by rfl

@[simp] theorem opponencySystemMat_apply (α₁₁ α₂₂ α₁₂ : ℝ) (i j : Fin 2) :
    opponencySystemMat α₁₁ α₂₂ α₁₂ i j =
      ![![-2 * α₂₂, 2 * α₁₂], ![2 * α₁₂, -2 * α₁₁]] i j := by rfl

theorem opponencyLindbladian_genMat (α₁₁ α₂₂ α₁₂ : ℝ) :
    rebitLindbladianGenMat 0 (opponencyMatrix α₁₁ α₂₂ α₁₂) = opponencySystemMat α₁₁ α₂₂ α₁₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem opponencyLindbladian_drift (α₁₁ α₂₂ α₁₂ : ℝ) :
    rebitLindbladianDrift (opponencyMatrix α₁₁ α₂₂ α₁₂) = 0 := by apply ext_blochVec <;> simp

theorem opponencyLindbladian_eq_sum (α₁₁ α₂₂ α₁₂ : ℝ) :
    opponencyLindbladian α₁₁ α₂₂ α₁₂ =
      α₁₁ • rebitDiagL 0 + α₂₂ • rebitDiagL 1 + α₁₂ • rebitSymmOffDiagL 0 1 := by
  ext1 X; rw [opponencyLindbladian_def, rebitLindbladian_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, LinearMap.add_apply, LinearMap.smul_apply,
    rebitDiagL_apply, rebitSymmOffDiagL_apply, rebitCommutator_def, zero_smul,
    Matrix.commutatorDerivation_apply, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add,
    opponencyMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add]
  abel

theorem opponencyLindbladian_rebitDensity (α₁₁ α₂₂ α₁₂ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    opponencyLindbladian α₁₁ α₂₂ α₁₂ (rebitDensity s) =
      (α₁₂ * s 1 - α₂₂ * s 0) • sigma1 + (α₁₂ * s 0 - α₁₁ * s 1) • sigma2 := by
  rw [opponencyLindbladian_def,
    rebitLindbladian_rebitDensity 0 (isSymm_opponencyMatrix α₁₁ α₂₂ α₁₂),
    opponencyLindbladian_genMat, opponencyLindbladian_drift]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Fixed-hues opponency Lindbladian (`α₁₂ = 0`, `MarkovRebit.tex:1336`). -/
theorem opponencyLindbladian_fixed_hues (α₁₁ α₂₂ : ℝ) :
    opponencyLindbladian α₁₁ α₂₂ 0 = α₁₁ • rebitDiagL 0 + α₂₂ • rebitDiagL 1 := by
  simp [opponencyLindbladian_eq_sum]

theorem opponencyLindbladian_fixed_hues_rebitDensity (α₁₁ α₂₂ : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    opponencyLindbladian α₁₁ α₂₂ 0 (rebitDensity s) =
      -((α₂₂ * s 0) • sigma1 + (α₁₁ * s 1) • sigma2) := by
  rw [opponencyLindbladian_rebitDensity]; simp [add_comm]

/-- Bloch-vector flow generated by `opponencyLindbladian`. -/
def opponencyBlochFlow (α₁₁ α₂₂ α₁₂ t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂)).toEuclideanLin s

theorem opponencyBlochFlow_def (α₁₁ α₂₂ α₁₂ t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    opponencyBlochFlow α₁₁ α₂₂ α₁₂ t s =
      (NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂)).toEuclideanLin s := by rfl

private lemma exp_smul_homogGenMat_zero_drift (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    NormedSpace.exp (t • homogGenMat G 0) = Matrix.of ![![1, 0, 0],
      ![0, NormedSpace.exp (t • G) 0 0, NormedSpace.exp (t • G) 0 1],
      ![0, NormedSpace.exp (t • G) 1 0, NormedSpace.exp (t • G) 1 1]] := by
  symm
  let y : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦ Matrix.of ![![1, 0, 0],
    ![0, NormedSpace.exp (u • G) 0 0, NormedSpace.exp (u • G) 0 1],
    ![0, NormedSpace.exp (u • G) 1 0, NormedSpace.exp (u • G) 1 1]]
  refine eq_exp_smul_of_entries (homogGenMat G 0) y
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [y]) (fun s i j ↦ ?_) t
  fin_cases i <;> fin_cases j <;> simp only [y, Matrix.of_apply]
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · refine (hasDerivAt_exp_smul_entry G 0 0 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · refine (hasDerivAt_exp_smul_entry G 0 1 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · simpa [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
  · refine (hasDerivAt_exp_smul_entry G 1 0 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · refine (hasDerivAt_exp_smul_entry G 1 1 s).congr_deriv ?_
    simp [homogGenMat_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

theorem expSuperop_opponencyLindbladian_rebitDensity (α₁₁ α₂₂ α₁₂ t : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    Matrix.expSuperop t (opponencyLindbladian α₁₁ α₂₂ α₁₂) (rebitDensity s) =
      rebitDensity (opponencyBlochFlow α₁₁ α₂₂ α₁₂ t s) := by
  rw [opponencyLindbladian_def,
    expSuperop_rebitLindbladian_rebitDensity 0 (isSymm_opponencyMatrix α₁₁ α₂₂ α₁₂),
    opponencyLindbladian_genMat, opponencyLindbladian_drift, exp_smul_homogGenMat_zero_drift]
  dsimp only; congr 1; apply ext_blochVec <;>
    simp [opponencyBlochFlow_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem isCompletelyPositiveMap_expSuperop_opponencyLindbladian {α₁₁ α₂₂ α₁₂ : ℝ}
    (hM : (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsCompletelyPositiveMap (Matrix.expSuperop t (opponencyLindbladian α₁₁ α₂₂ α₁₂)) :=
  isCompletelyPositiveMap_expSuperop_rebitLindbladian 0 hM ht

theorem isTracePreservingMap_expSuperop_opponencyLindbladian (α₁₁ α₂₂ α₁₂ t : ℝ) :
    Matrix.IsTracePreservingMap (Matrix.expSuperop t (opponencyLindbladian α₁₁ α₂₂ α₁₂)) :=
  isTracePreservingMap_expSuperop_rebitLindbladian 0 _ t

theorem preservesBlochDisk_opponencyBlochFlow {α₁₁ α₂₂ α₁₂ : ℝ}
    (hM : (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    PreservesBlochDisk (opponencyBlochFlow α₁₁ α₂₂ α₁₂ t) := by
  rw [preservesBlochDisk_iff]; intro s hs
  have h := (preservesBlochDisk_iff.mp
    (preservesBlochDisk_expSuperop_rebitLindbladian 0 hM ht)) s hs
  change blochVecOf (Matrix.expSuperop t (opponencyLindbladian α₁₁ α₂₂ α₁₂)
    (rebitDensity s)) ∈ blochDisk at h
  rwa [expSuperop_opponencyLindbladian_rebitDensity, blochVecOf_rebitDensity] at h

@[simp] theorem opponencyBlochFlow_zero_vec (α₁₁ α₂₂ α₁₂ t : ℝ) :
    opponencyBlochFlow α₁₁ α₂₂ α₁₂ t 0 = 0 := by rw [opponencyBlochFlow_def, map_zero]

theorem expSuperop_opponencyLindbladian_sigma0 (α₁₁ α₂₂ α₁₂ t : ℝ) :
    Matrix.expSuperop t (opponencyLindbladian α₁₁ α₂₂ α₁₂) sigma0 = sigma0 := by
  have hs : sigma0 = (2 : ℝ) • rebitDensity 0 := by rw [rebitDensity_zero_vec, smul_smul]; norm_num
  rw [hs, map_smul, expSuperop_opponencyLindbladian_rebitDensity, opponencyBlochFlow_zero_vec]

section MatrixExpOpponency
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exp_smul_opponencySystemMat_linfty (α₁₁ α₂₂ α₁₂ t : ℝ) :
    NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂) =
      let r := √((α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2)
      let K := (α₁₁ - α₂₂) • sigma1 + (2 * α₁₂) • sigma2
      Real.exp (-(α₁₁ + α₂₂) * t) •
        (Real.cosh (t * r) • sigma0 + (if r = 0 then t else Real.sinh (t * r) / r) • K) := by
  dsimp only; symm; set r := √((α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2)
  set K := (α₁₁ - α₂₂) • sigma1 + (2 * α₁₂) • sigma2
  let y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Real.exp (-(α₁₁ + α₂₂) * u) •
    (Real.cosh (u * r) • sigma0 + (if r = 0 then u else Real.sinh (u * r) / r) • K)
  refine eq_exp_smul_linfty (opponencySystemMat α₁₁ α₂₂ α₁₂) y
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [y]) (fun s ↦ ?_) t
  have hK2 : K * K = r ^ 2 • sigma0 := by
    have hr_sq : r ^ 2 = (α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2 := Real.sq_sqrt (by positivity)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_two, hr_sq] <;> ring
  have hG : opponencySystemMat α₁₁ α₂₂ α₁₂ = (-(α₁₁ + α₂₂)) • sigma0 + K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K] <;> ring
  have hmat : HasDerivAt
      (fun u ↦ Real.cosh (u * r) • sigma0 + (if r = 0 then u else Real.sinh (u * r) / r) • K)
      ((Real.sinh (s * r) * r) • sigma0 + Real.cosh (s * r) • K) s := by
    have hc : HasDerivAt (fun u ↦ Real.cosh (u * r)) (Real.sinh (s * r) * r) s := by
      simpa using ((hasDerivAt_id s).mul_const r).cosh
    by_cases hr : r = 0
    · simp only [hr, mul_zero, Real.cosh_zero, Real.sinh_zero, ↓reduceIte, one_smul, zero_smul,
        zero_add]
      simpa using (hasDerivAt_const s sigma0).fun_add ((hasDerivAt_id' s).smul_const K)
    · simp only [hr, ↓reduceIte]
      have hs : HasDerivAt (fun u ↦ Real.sinh (u * r) / r) (Real.cosh (s * r)) s := by
        simpa [mul_div_cancel_right₀ _ hr] using (((hasDerivAt_id s).mul_const r).sinh).div_const r
      exact (hc.smul_const sigma0).fun_add (hs.smul_const K)
  convert (hasDerivAt_exp_mul (-(α₁₁ + α₂₂)) s).smul hmat using 1
  by_cases hr : r = 0
  · have hsq : (α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2)]; simp [r, hr]
    have hK0 : K = 0 := by
      simp [K, show α₁₁ - α₂₂ = 0 by nlinarith [sq_nonneg (2 * α₁₂)],
        show 2 * α₁₂ = 0 by nlinarith [sq_nonneg (α₁₁ - α₂₂)]]
    simp only [y, hr, mul_zero, Real.sinh_zero, Real.cosh_zero, one_smul, ↓reduceIte, hK0,
      add_zero, smul_zero, hG, Matrix.smul_mul, Matrix.mul_smul, sigma0_mul, smul_smul,
      zero_smul, zero_add, mul_comm]
  · simp only [y, hr, ↓reduceIte]
    have hmul : opponencySystemMat α₁₁ α₂₂ α₁₂ *
        (Real.cosh (s * r) • sigma0 + (Real.sinh (s * r) / r) • K) =
        (Real.sinh (s * r) * r - (α₁₁ + α₂₂) * Real.cosh (s * r)) • sigma0 +
        (Real.cosh (s * r) - (α₁₁ + α₂₂) * (Real.sinh (s * r) / r)) • K := by
      simp only [hG, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sigma0_mul, mul_sigma0,
        hK2, smul_smul]
      rw [show Real.sinh (s * r) / r * r ^ 2 = Real.sinh (s * r) * r by field_simp [hr]]; module
    rw [Matrix.mul_smul, hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [K] <;> ring

end MatrixExpOpponency

theorem exp_smul_opponencySystemMat (α₁₁ α₂₂ α₁₂ t : ℝ) :
    NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂) =
      let r := √((α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2)
      let K := (α₁₁ - α₂₂) • sigma1 + (2 * α₁₂) • sigma2
      Real.exp (-(α₁₁ + α₂₂) * t) •
        (Real.cosh (t * r) • sigma0 + (if r = 0 then t else Real.sinh (t * r) / r) • K) := by
  convert exp_smul_opponencySystemMat_linfty α₁₁ α₂₂ α₁₂ t
  exact (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ).symm

/-- Closed-form fixed-hues evolution when `α₁₂ = 0` (`MarkovRebit.tex:1375-1378`). -/
theorem opponencyBlochFlow_fixed_hues (α₁₁ α₂₂ t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    opponencyBlochFlow α₁₁ α₂₂ 0 t s =
      blochVec (s 0 * Real.exp (-2 * α₂₂ * t)) (s 1 * Real.exp (-2 * α₁₁ * t)) := by
  have hM : opponencySystemMat α₁₁ α₂₂ 0 = scaleMat (-2 * α₂₂) (-2 * α₁₁) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [opponencyBlochFlow_def, hM, exp_smul_scaleMat]; apply ext_blochVec <;> simp <;> ring

/-- Larger eigenvalue `λ_+ = -(α₂₂ + α₁₁) + √((α₂₂ - α₁₁)² + 4 α₁₂²)` (`eq:eigenvs`). -/
def opponencyEigenvaluePos (α₁₁ α₂₂ α₁₂ : ℝ) : ℝ :=
  -(α₂₂ + α₁₁) + √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)

/-- Smaller eigenvalue `λ_- = -(α₂₂ + α₁₁) - √((α₂₂ - α₁₁)² + 4 α₁₂²)` (`eq:eigenvs`). -/
def opponencyEigenvalueNeg (α₁₁ α₂₂ α₁₂ : ℝ) : ℝ :=
  -(α₂₂ + α₁₁) - √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)

theorem opponencyEigenvaluePos_def (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyEigenvaluePos α₁₁ α₂₂ α₁₂ =
    -(α₂₂ + α₁₁) + √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2) := by rfl

theorem opponencyEigenvalueNeg_def (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyEigenvalueNeg α₁₁ α₂₂ α₁₂ =
    -(α₂₂ + α₁₁) - √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2) := by rfl

theorem opponencyEigenvaluePos_nonpos {α₁₁ α₂₂ α₁₂ : ℝ}
    (hM : (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef) : opponencyEigenvaluePos α₁₁ α₂₂ α₁₂ ≤ 0 := by
  obtain ⟨h0, h1, hdet⟩ := (posSemidef_opponencyMatrix_iff α₁₁ α₂₂ α₁₂).mp hM
  have hsq : √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2) ≤ α₂₂ + α₁₁ :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [opponencyEigenvaluePos_def]; linarith

theorem opponencyEigenvalueNeg_nonpos {α₁₁ α₂₂ α₁₂ : ℝ}
    (hM : (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef) : opponencyEigenvalueNeg α₁₁ α₂₂ α₁₂ ≤ 0 := by
  have hp := opponencyEigenvaluePos_nonpos hM; rw [opponencyEigenvaluePos_def] at hp
  rw [opponencyEigenvalueNeg_def]; linarith [Real.sqrt_nonneg ((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)]

/-- Errata witness (`MarkovRebit.tex:1354`): on the rank-1 PSD boundary `α₁₁ = α₂₂ = α₁₂ = 1`,
`λ_+ = 0`. -/
theorem exists_opponencyEigenvaluePos_eq_zero :
    ∃ α₁₁ α₂₂ α₁₂ : ℝ, (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef ∧
      opponencyEigenvaluePos α₁₁ α₂₂ α₁₂ = 0 :=
  ⟨1, 1, 1, (posSemidef_opponencyMatrix_iff _ _ _).mpr ⟨zero_le_one, zero_le_one, by norm_num⟩,
    by rw [opponencyEigenvaluePos_def, show (1 - 1 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 by norm_num,
         Real.sqrt_sq (by norm_num)]
       norm_num⟩

/-- Orthogonal eigenvector of `opponencySystemMat` associated with `opponencyEigenvaluePos`. -/
def opponencyEigvecPos (α₁₁ α₂₂ α₁₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := α₂₂ - α₁₁; let r := √(d ^ 2 + 4 * α₁₂ ^ 2)
  if d = 0 ∧ α₁₂ = 0 then blochVec 1 0
  else if d ≤ 0 then blochVec (r - d) (2 * α₁₂) else blochVec (2 * α₁₂) (r + d)

/-- Orthogonal eigenvector of `opponencySystemMat` associated with `opponencyEigenvalueNeg`. -/
def opponencyEigvecNeg (α₁₁ α₂₂ α₁₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := α₂₂ - α₁₁; let r := √(d ^ 2 + 4 * α₁₂ ^ 2)
  if d = 0 ∧ α₁₂ = 0 then blochVec 0 1
  else if d ≤ 0 then blochVec (-2 * α₁₂) (r - d) else blochVec (-(r + d)) (2 * α₁₂)

theorem opponencyEigvecPos_ne_zero (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyEigvecPos α₁₁ α₂₂ α₁₂ ≠ 0 := by
  dsimp only [opponencyEigvecPos]; have hr := Real.sqrt_nonneg ((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)
  split_ifs with h0 hd <;> intro h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [blochVec_zero, blochVec_one, PiLp.zero_apply] at hx hy
    exact h0 ⟨by linarith, by linarith⟩
  · have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [blochVec_one, PiLp.zero_apply] at hy; linarith

theorem opponencyEigvecNeg_ne_zero (α₁₁ α₂₂ α₁₂ : ℝ) : opponencyEigvecNeg α₁₁ α₂₂ α₁₂ ≠ 0 := by
  dsimp only [opponencyEigvecNeg]; have hr := Real.sqrt_nonneg ((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)
  split_ifs with h0 hd <;> intro h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  · have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [blochVec_zero, blochVec_one, PiLp.zero_apply] at hx hy
    exact h0 ⟨by linarith, by linarith⟩
  · have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [blochVec_zero, PiLp.zero_apply] at hx; linarith

theorem opponencySystemMat_eigvecPos (α₁₁ α₂₂ α₁₂ : ℝ) :
    (opponencySystemMat α₁₁ α₂₂ α₁₂).toEuclideanLin (opponencyEigvecPos α₁₁ α₂₂ α₁₂) =
      opponencyEigenvaluePos α₁₁ α₂₂ α₁₂ • opponencyEigvecPos α₁₁ α₂₂ α₁₂ := by
  dsimp only [opponencyEigvecPos]; rw [opponencyEigenvaluePos_def]
  set r := √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)
  have hrsq : r ^ 2 = (α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2 := Real.sq_sqrt (by positivity)
  split_ifs with h0 hd
  · have ha : α₂₂ = α₁₁ := sub_eq_zero.mp h0.1
    have hr0 : r = 0 := by simp [r, h0.1, h0.2]
    apply ext_blochVec <;> simp [ha, h0.2, hr0]; ring
  all_goals
    apply ext_blochVec <;>
      (simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, PiLp.smul_apply,
        smul_eq_mul, blochVec_zero, blochVec_one, opponencySystemMat_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
       first | (ring_nf; done) | (ring_nf; simp only [hrsq]; ring))

theorem opponencySystemMat_eigvecNeg (α₁₁ α₂₂ α₁₂ : ℝ) :
    (opponencySystemMat α₁₁ α₂₂ α₁₂).toEuclideanLin (opponencyEigvecNeg α₁₁ α₂₂ α₁₂) =
      opponencyEigenvalueNeg α₁₁ α₂₂ α₁₂ • opponencyEigvecNeg α₁₁ α₂₂ α₁₂ := by
  dsimp only [opponencyEigvecNeg]; rw [opponencyEigenvalueNeg_def]
  set r := √((α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2)
  have hrsq : r ^ 2 = (α₂₂ - α₁₁) ^ 2 + 4 * α₁₂ ^ 2 := Real.sq_sqrt (by positivity)
  split_ifs with h0 hd
  · have ha : α₂₂ = α₁₁ := sub_eq_zero.mp h0.1
    have hr0 : r = 0 := by simp [r, h0.1, h0.2]
    apply ext_blochVec <;> simp [ha, h0.2, hr0]; ring
  all_goals
    apply ext_blochVec <;>
      (simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, PiLp.smul_apply,
        smul_eq_mul, blochVec_zero, blochVec_one, opponencySystemMat_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
       first | (ring_nf; done) | (ring_nf; simp only [hrsq]; ring))

theorem inner_opponencyEigvecPos_neg (α₁₁ α₂₂ α₁₂ : ℝ) :
    ⟪opponencyEigvecPos α₁₁ α₂₂ α₁₂, opponencyEigvecNeg α₁₁ α₂₂ α₁₂⟫_ℝ = 0 := by
  rw [inner_eq_coords]; dsimp only [opponencyEigvecPos, opponencyEigvecNeg]
  split_ifs <;> simp <;> ring

/-- Change-of-basis diagonalization example (`MarkovRebit.tex:1355-1370`). -/
theorem opponencyLindbladian_example_eq :
    ((1 / 2 : ℝ) • (rebitDiagL 0 + rebitDiagL 1) + (1 / 4 : ℝ) • rebitSymmOffDiagL 0 1) =
      (3 / 4 : ℝ) • Matrix.lindbladTermLinearMap ((1 / 2 : ℝ) • (sigma1 + sigma2))
            ((1 / 2 : ℝ) • (sigma1 + sigma2)) +
        (1 / 4 : ℝ) • Matrix.lindbladTermLinearMap ((1 / 2 : ℝ) • (sigma1 - sigma2))
            ((1 / 2 : ℝ) • (sigma1 - sigma2)) := by
  ext1 X
  have h2 : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [LinearMap.add_apply, LinearMap.smul_apply, rebitDiagL_apply, rebitSymmOffDiagL_apply,
    Matrix.lindbladTermLinearMap_apply, Matrix.lindbladTerm_def, rebitJumpOp_def,
    conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add, transpose_sub,
    sigma1_transpose, sigma2_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j; fin_cases i <;> fin_cases j <;> · simp [Matrix.mul_apply, Fin.sum_univ_two, h2]; ring

theorem rebitDensity_diagBasis_eq (s : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) • (sigma0 + ((s 0 + s 1) / 2) • (sigma1 + sigma2) +
        ((s 0 - s 1) / 2) • (sigma1 - sigma2)) = rebitDensity s := by
  rw [rebitDensity_def]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem opponency_rotated_jump_orthonormal :
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (sigma1 + sigma2)
    let F₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (sigma1 - sigma2)
    F₁.trace = 0 ∧ F₂.trace = 0 ∧ (F₁ * F₁ᵀ).trace = 1 ∧ (F₂ * F₂ᵀ).trace = 1 ∧
      (F₁ * F₂ᵀ).trace = 0 := by
  refine ⟨by simp, by simp, ?_, ?_, by simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]⟩ <;>
    · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

theorem rebitLindbladianGenMat_opponency_ne_scaleMat {α₁₁ α₂₂ α₁₂ : ℝ} (h₁₂ : α₁₂ ≠ 0)
    (d₁ d₂ : ℝ) : rebitLindbladianGenMat 0 (opponencyMatrix α₁₁ α₂₂ α₁₂) ≠ scaleMat d₁ d₂ := by
  intro h; have h01 := congr_fun₂ h 0 1
  simp only [rebitLindbladianGenMat_zero_one, opponencyMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero, scaleMat_apply_zero_one] at h01
  exact h₁₂ (by linarith)

theorem exp_opponencySystemMat_ne_scaleMat {α₁₁ α₂₂ α₁₂ t : ℝ} (h₁₂ : α₁₂ ≠ 0) (ht : t ≠ 0)
    (d₁ d₂ : ℝ) : NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂) ≠ scaleMat d₁ d₂ := by
  intro h; have h01 := congr_fun₂ h 0 1; rw [exp_smul_opponencySystemMat] at h01
  set r := √((α₁₁ - α₂₂) ^ 2 + (2 * α₁₂) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsinh_ne : Real.sinh (t * r) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero ht hr_pos.ne')
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, sigma0_zero_one, sigma1_zero_one,
    sigma2_zero_one, mul_zero, zero_add, mul_one, hr_pos.ne', ↓reduceIte,
    scaleMat_apply_zero_one] at h01
  rcases mul_eq_zero.mp h01 with he | hrest
  · exact (Real.exp_pos _).ne' he
  · rcases mul_eq_zero.mp hrest with hd | ha
    · exact hsinh_ne ((div_eq_zero_iff.mp hd).resolve_right hr_pos.ne')
    · exact h₁₂ (by linarith)

theorem exists_opponency_offDiag_witness :
    ∃ (α₁₁ α₂₂ α₁₂ t : ℝ), (opponencyMatrix α₁₁ α₂₂ α₁₂).PosSemidef ∧ 0 < t ∧
      (∀ d₁ d₂ : ℝ, rebitLindbladianGenMat 0 (opponencyMatrix α₁₁ α₂₂ α₁₂) ≠ scaleMat d₁ d₂) ∧
      (∀ d₁ d₂ : ℝ, NormedSpace.exp (t • opponencySystemMat α₁₁ α₂₂ α₁₂) ≠ scaleMat d₁ d₂) :=
  ⟨1 / 2, 1 / 2, 1 / 4, 1,
    (posSemidef_opponencyMatrix_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    one_pos, rebitLindbladianGenMat_opponency_ne_scaleMat (by norm_num),
    exp_opponencySystemMat_ne_scaleMat (by norm_num) one_ne_zero⟩

/-! ### Part 3: Parameter admissibility (§4.1–§4.4, `MarkovRebit.tex:1312, 1391-1416, 1475`) -/

private lemma posSemidef_illuminant_of_ineq {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (h₁ : 0 < α₁₁) (h₂ : 0 < α₂₂) (h₃ : α₁₃ ^ 2 / α₁₁ + α₂₃ ^ 2 / α₂₂ ≤ α₃₃) :
    (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
             exact isSymm_illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃, fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ *ᵥ x =
      α₁₁ * (x 0 + α₁₃ / α₁₁ * x 2) ^ 2 + α₂₂ * (x 1 + α₂₃ / α₂₂ * x 2) ^ 2 +
        (α₃₃ - α₁₃ ^ 2 / α₁₁ - α₂₃ ^ 2 / α₂₂) * x 2 ^ 2 by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [h₁.ne', h₂.ne']; ring]
  have hr : 0 ≤ α₃₃ - α₁₃ ^ 2 / α₁₁ - α₂₃ ^ 2 / α₂₂ := by linarith
  positivity

theorem posSemidef_illuminantMatrix_fig4Left :
    (illuminantMatrix 2 (1 / 3) 1 (1 / 7) (1 / 5)).PosSemidef :=
  posSemidef_illuminant_of_ineq (by norm_num) (by norm_num) (by norm_num)

theorem posSemidef_illuminantMatrix_fig4Right :
    (illuminantMatrix (1 / 8) (1 / 4) (1 / 10) (-1 / 20) (-1 / 10)).PosSemidef :=
  posSemidef_illuminant_of_ineq (by norm_num) (by norm_num) (by norm_num)

/-- Figure 5 (`exp1`, `orangeEVO.pdf`, `L1391-1396`): with `α₁₁ = 0.1`, `α₂₂ = 0.25`,
`α₃₃ = 0.15` and stationary state `s₀ = (1/3, 0.2)`, the stationary-state equations uniquely
force `α₁₃ = 1/40` and `α₂₃ = -1/15`, giving a positive semidefinite Lindblad matrix. -/
theorem posSemidef_illuminantMatrix_exp1 :
    (illuminantMatrix (1 / 10) (1 / 4) (3 / 20) (1 / 40) (-1 / 15)).PosSemidef :=
  posSemidef_illuminant_of_ineq (by norm_num) (by norm_num) (by norm_num)

theorem illuminantStationary_exp1 :
    illuminantStationary (1 / 10) (1 / 4) (3 / 20) (1 / 40) (-1 / 15) =
      blochVec (1 / 3) (1 / 5) := by
  apply ext_blochVec <;> simp [illuminantStationary_def] <;> norm_num

/-- Figure 7 (`exp3`, `Opposition.pdf`, `L1411-1416`): PSD opponency matrix. -/
theorem posSemidef_opponencyMatrix_exp3 : (opponencyMatrix (1 / 200) (2 / 5) 0).PosSemidef :=
  (posSemidef_opponencyMatrix_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- Figure 9 (`fig:levelset04`, `Simu17.png`, `L1470-1476`): PSD illuminant matrix. -/
theorem posSemidef_illuminantMatrix_fig9 :
    (illuminantMatrix (1 / 8) (1 / 4) (3 / 10) (-1 / 20) (-1 / 10)).PosSemidef :=
  posSemidef_illuminant_of_ineq (by norm_num) (by norm_num) (by norm_num)

/-! ### Part 4: Relative entropy level sets and chromatic distinguishability (§4.4) -/

/-- Relative entropy level set `ℛ_{μ, t} = {s ∈ 𝒟 : R(ρ_s ‖ ρ_t) = μ}` (`L1422`). -/
def relativeEntropyLevelSet (μ : ℝ) (vt : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {vs ∈ blochDisk | rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) = (μ : EReal)}

theorem relativeEntropyLevelSet_def (μ : ℝ) (vt : EuclideanSpace ℝ (Fin 2)) :
    relativeEntropyLevelSet μ vt =
      {vs ∈ blochDisk | rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) = (μ : EReal)} :=
  by rfl

@[simp] theorem mem_relativeEntropyLevelSet_iff {μ : ℝ} {vt vs : EuclideanSpace ℝ (Fin 2)} :
    vs ∈ relativeEntropyLevelSet μ vt ↔
      vs ∈ blochDisk ∧ rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) = (μ : EReal) :=
  Iff.rfl

/-- Evolved relative entropy level set `ℛ^t_μ = {s ∈ 𝒟 : R(ρ_s(t) ‖ ρ_0(t)) = μ}` (`L1464`). -/
def evolvedLevelSet (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vs ∈ blochDisk | rebitRelativeEntropy
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vs))
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) = (μ : EReal)}

theorem evolvedLevelSet_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ) :
    evolvedLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ = {vs ∈ blochDisk | rebitRelativeEntropy
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vs))
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) = (μ : EReal)} := by rfl

@[simp] theorem mem_evolvedLevelSet_iff {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ}
    {vs : EuclideanSpace ℝ (Fin 2)} :
    vs ∈ evolvedLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ ↔ vs ∈ blochDisk ∧ rebitRelativeEntropy
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vs))
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) = (μ : EReal) := Iff.rfl

/-- Shifted-reference level set `ℛ̃^t_μ = {s ∈ 𝒟 : R(ρ_s ‖ ρ_0(t)) = μ}` (`L1468`). -/
def shiftedRefLevelSet (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vs ∈ blochDisk | rebitRelativeEntropy (rebitDensity vs)
      (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) = (μ : EReal)}

theorem shiftedRefLevelSet_def (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ) :
    shiftedRefLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ = {vs ∈ blochDisk | rebitRelativeEntropy
      (rebitDensity vs) (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) =
      (μ : EReal)} := by rfl

@[simp] theorem mem_shiftedRefLevelSet_iff {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ}
    {vs : EuclideanSpace ℝ (Fin 2)} :
    vs ∈ shiftedRefLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ ↔ vs ∈ blochDisk ∧ rebitRelativeEntropy
      (rebitDensity vs) (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) =
      (μ : EReal) := Iff.rfl

theorem shiftedRefLevelSet_eq_relativeEntropyLevelSet (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ) :
    shiftedRefLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ =
      relativeEntropyLevelSet μ (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0) := by rfl

theorem evolvedLevelSet_eq_inter_preimage {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) (ht : 0 ≤ t) :
    evolvedLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ = blochDisk ∩
      (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t) ⁻¹'
        relativeEntropyLevelSet μ (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0) := by
  ext vs; simp only [mem_evolvedLevelSet_iff, Set.mem_inter_iff, Set.mem_preimage,
    mem_relativeEntropyLevelSet_iff]
  exact ⟨fun ⟨hvs, heq⟩ ↦
      ⟨hvs, preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht) vs hvs, heq⟩,
    fun ⟨hvs, _, heq⟩ ↦ ⟨hvs, heq⟩⟩

theorem evolvedLevelSet_zero (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ μ : ℝ) :
    evolvedLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 μ = relativeEntropyLevelSet μ 0 := by
  ext vs; simp [evolvedLevelSet_def, relativeEntropyLevelSet_def]

theorem shiftedRefLevelSet_zero (α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ μ : ℝ) :
    shiftedRefLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ 0 μ = relativeEntropyLevelSet μ 0 := by
  ext vs; simp [shiftedRefLevelSet_def, relativeEntropyLevelSet_def]

/-- **Chromatic distinguishability monotonicity (`MarkovRebit.tex:1456-1460`)**: for an observer
`e_a` adapted to an achromatic illuminant (`v_{e_a} = 0`) and any valid illuminant channel,
chromatic distinguishability measured by `rebitRelativeEntropy` cannot increase under `C(t)`. -/
theorem distinguishability_mono_illuminant {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {vs vt : EuclideanSpace ℝ (Fin 2)}
    (hvs : vs ∈ blochDisk) (hvt : vt ∈ blochDisk) :
    rebitRelativeEntropy
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vs)))
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vt))) ≤
      rebitRelativeEntropy (rebitDensity vs) (rebitDensity vt) := by
  rw [einsteinAdd_zero_left, einsteinAdd_zero_left,
    ← expSuperop_illuminantLindbladian_rebitDensity,
    ← expSuperop_illuminantLindbladian_rebitDensity]
  exact rebitRelativeEntropy_le_of_isCPTP
    (isCompletelyPositiveMap_expSuperop_illuminantLindbladian hM ht)
    (isTracePreservingMap_expSuperop_illuminantLindbladian α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t)
    ((posSemidef_rebitDensity_iff vs).mpr hvs) ((posSemidef_rebitDensity_iff vt).mpr hvt)

theorem distinguishability_antitone_illuminant {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) {vs vt : EuclideanSpace ℝ (Fin 2)}
    (hvs : vs ∈ blochDisk) (hvt : vt ∈ blochDisk) :
    rebitRelativeEntropy
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₂ vs)))
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₂ vt))) ≤
      rebitRelativeEntropy
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₁ vs)))
        (rebitDensity (einsteinAdd 0 (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t₁ vt))) := by
  rw [einsteinAdd_zero_left, einsteinAdd_zero_left, show t₂ = (t₂ - t₁) + t₁ by ring,
    illuminantBlochFlow_add, illuminantBlochFlow_add]
  simpa only [einsteinAdd_zero_left] using distinguishability_mono_illuminant hM
    (sub_nonneg.mpr ht₁₂)
    (preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht₁) vs hvs)
    (preservesBlochDisk_iff.mp (preservesBlochDisk_illuminantBlochFlow hM ht₁) vt hvt)

theorem distinguishability_mono_illuminant_achromatic {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {vs : EuclideanSpace ℝ (Fin 2)} (hvs : vs ∈ blochDisk) :
    rebitRelativeEntropy
        (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t vs))
        (rebitDensity (illuminantBlochFlow α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t 0)) ≤
      rebitRelativeEntropy (rebitDensity vs) (rebitDensity 0) := by
  simpa only [einsteinAdd_zero_left] using
    distinguishability_mono_illuminant hM ht hvs zero_mem_blochDisk

theorem le_rebitRelativeEntropy_zero_of_mem_evolvedLevelSet {α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ : ℝ}
    (hM : (illuminantMatrix α₁₁ α₂₂ α₃₃ α₁₃ α₂₃).PosSemidef) (ht : 0 ≤ t)
    {vs : EuclideanSpace ℝ (Fin 2)} (hmem : vs ∈ evolvedLevelSet α₁₁ α₂₂ α₃₃ α₁₃ α₂₃ t μ) :
    (μ : EReal) ≤ rebitRelativeEntropy (rebitDensity vs) (rebitDensity 0) := by
  obtain ⟨hvs, heq⟩ := mem_evolvedLevelSet_iff.mp hmem
  exact heq ▸ distinguishability_mono_illuminant_achromatic hM ht hvs

end Papers.arxiv_2606_08117
end
