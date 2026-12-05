module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Chernoff Distance, Audenaert's Inequality, and Pure-State Trace Distance

This module develops the matrix-analytic inequalities for the quantum Chernoff overlap
`Q(ρ, σ) = inf_{s ∈ [0, 1]} Re Tr(ρ^s σ^{1-s})` and quantum Chernoff distance
`C_Q(ρ, σ) = -ln Q(ρ, σ)` used throughout `arXiv:2607.07572`.

## Main results

* `re_trace_posPow_mul_posPow_eq_sum`: spectral expansion of `Re Tr(ρ^s σ^{1-s})`.
* `quantumChernoffOverlap_matrixTensorPower`: multiplicativity `Q(ρ^{⊗t}, σ^{⊗t}) = Q(ρ, σ)^t`.
* `traceDistance_le_sqrt_one_sub_quantumChernoffOverlap_sq`: lower-bound direction
  `T(ρ, σ) ≤ √(1 - Q(ρ, σ)^2)` via Fuchs–van de Graaf (`Cslib.Quantum`).
* `one_sub_traceDistance_le_quantumChernoffOverlap`: Audenaert's trace inequality
  `1 - T(ρ, σ) ≤ Q(ρ, σ)` proved from Löwner–Heinz (`CFC.rpow_le_rpow`).
* `quantumChernoffDist_le_traceNorm`: `C_Q(ρ, σ) ≤ ‖ρ - σ‖_1` when `‖ρ - σ‖_1 ≤ 1`.
* `traceDistance_pureState`: exact pure-state trace distance `T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ|φ⟩|^2)`.
* `posPow_block_kronecker`, `re_trace_posPow_block_kronecker`: block-diagonal calculus on
  classical-quantum states `A ⊗ |0⟩⟨0| + B ⊗ |1⟩⟨1|`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Spectral calculus for `posPow` -/

section PosPow

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem trace_diagonal_mul_conj_re_local (a b : κ → ℝ) (W : Matrix κ κ ℂ) :
    (diagonal (fun i => (a i : ℂ)) * (W * diagonal (fun j => (b j : ℂ)) * Wᴴ)).trace.re =
      ∑ i, ∑ j, a i * b j * Complex.normSq (W i j) := by
  rw [Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply]
  rw [show (a i : ℂ) * (W i j * (b j : ℂ) * star (W i j)) =
    ((a i : ℂ) * (b j : ℂ)) * (W i j * star (W i j)) by ring]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem trace_cfc_mul_cfc_re_local (A B : Matrix κ κ ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re = ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
      Complex.normSq (((hA.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *
        (hB.eigenvectorUnitary : Matrix κ κ ℂ)) i j) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let D := diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  let E := diagonal (fun j => (g (hB.eigenvalues j) : ℂ))
  let W : Matrix κ κ ℂ := (U : Matrix κ κ ℂ)ᴴ * (V : Matrix κ κ ℂ)
  have hD : cfc f A = Unitary.conjStarAlgAut ℂ _ U D := hA.cfc_eq f
  have hE : cfc g B = Unitary.conjStarAlgAut ℂ _ V E := hB.cfc_eq g
  have htrace : (cfc f A * cfc g B).trace = (D * (W * E * Wᴴ)).trace := by
    rw [hD, hE, ← trace_conjStarAlgAut (star U), map_mul]
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    have hu : (U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ) = 1 := Unitary.coe_star_mul_self U
    simp only [← Matrix.mul_assoc]
    rw [hu, Matrix.one_mul, Matrix.mul_assoc D (U : Matrix κ κ ℂ)ᴴ (U : Matrix κ κ ℂ),
      hu, Matrix.mul_one]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rw [htrace]
  exact trace_diagonal_mul_conj_re_local _ _ _

/-- Spectral expansion of `posPow ρ s`. -/
theorem posPow_spectral {ρ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian) (s : ℝ) :
    posPow ρ s = Unitary.conjStarAlgAut ℂ _ hρ.eigenvectorUnitary
      (diagonal fun i => ((if 0 < hρ.eigenvalues i then hρ.eigenvalues i ^ s else 0 : ℝ) : ℂ)) := by
  rw [posPow_eq_cfc]
  exact hρ.cfc_eq (fun x : ℝ => if 0 < x then x ^ s else 0)

/-- `posPow ρ s` is positive semidefinite for any Hermitian `ρ`. -/
theorem posSemidef_posPow {ρ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian) (s : ℝ) :
    (posPow ρ s).PosSemidef := by
  rw [posPow_spectral hρ s, Unitary.conjStarAlgAut_apply]
  have hdiag : (diagonal fun i =>
      ((if 0 < hρ.eigenvalues i then hρ.eigenvalues i ^ s else 0 : ℝ) : ℂ)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    split_ifs with hi
    · exact Complex.nonneg_iff.mpr ⟨Real.rpow_nonneg hi.le s, rfl⟩
    · simp
  exact hdiag.mul_mul_conjTranspose_same _

/-- For `ρ.PosSemidef` and `s > 0`, `posPow ρ s = CFC.rpow ρ s`. -/
theorem posPow_eq_cfc_rpow {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) {s : ℝ} (hs : 0 < s) :
    posPow ρ s = CFC.rpow ρ s := by
  rw [posPow_eq_cfc, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.nonneg]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hρ.nonneg hx
  rcases hx0.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hs.ne']
  · simp [hpos]

/-- For `ρ.PosSemidef`, `posPow ρ (1 / 2) = CFC.sqrt ρ`. -/
theorem posPow_half_eq_sqrt {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    posPow ρ (1 / 2) = CFC.sqrt ρ := by
  rw [posPow_eq_cfc_rpow hρ (by norm_num), CFC.sqrt_eq_real_sqrt ρ hρ.nonneg,
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero), CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.nonneg]
  refine cfc_congr fun x _ => (Real.sqrt_eq_rpow x).symm

/-- For `ρ.PosSemidef`, `posPow ρ 1 = ρ`. -/
theorem posPow_one {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) : posPow ρ 1 = ρ := by
  rw [posPow_eq_cfc_rpow hρ one_pos, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.nonneg]
  simpa using (cfc_congr (a := ρ) (f := fun x : ℝ => x ^ (1 : ℝ)) (g := id)
    (fun x _ => Real.rpow_one x)).trans (cfc_id ℝ ρ hρ.isHermitian.isSelfAdjoint)

/-- For Hermitian `ρ` and any `s, t : ℝ`, `posPow ρ s * posPow ρ t = posPow ρ (s + t)`. -/
theorem posPow_mul_posPow {ρ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian) (s t : ℝ) :
    posPow ρ s * posPow ρ t = posPow ρ (s + t) := by
  rw [posPow_spectral hρ s, posPow_spectral hρ t, posPow_spectral hρ (s + t), ← map_mul,
    diagonal_mul_diagonal]
  congr 1
  congr 1
  funext i
  by_cases hi : 0 < hρ.eigenvalues i
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, ← Complex.ofReal_mul, ← Real.rpow_add hi]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]; simp

/-- For `ρ.PosSemidef`, `posPow ρ s * posPow ρ (1 - s) = ρ`. -/
theorem posPow_mul_posPow_one_sub {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (s : ℝ) :
    posPow ρ s * posPow ρ (1 - s) = ρ := by
  rw [posPow_mul_posPow hρ.isHermitian, add_sub_cancel, posPow_one hρ]

/-- Unitary conjugation commutes with `posPow`. -/
theorem posPow_conj_unitary {ρ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian)
    {U : Matrix κ κ ℂ} (hU : U ∈ unitaryGroup κ ℂ) (s : ℝ) :
    posPow (U * ρ * Uᴴ) s = U * posPow ρ s * Uᴴ := by
  let u : unitary (Matrix κ κ ℂ) := ⟨U, hU⟩
  let F := Unitary.conjStarAlgAut ℂ (Matrix κ κ ℂ) u
  have hF : ∀ A : Matrix κ κ ℂ, F A = U * A * Uᴴ := fun A => by
    simp [F, Unitary.conjStarAlgAut_apply, u, star_eq_conjTranspose]
  rw [← hF, ← hF, posPow_eq_cfc, posPow_eq_cfc]
  exact (StarAlgHomClass.map_cfc F _ ρ (ρ.finite_real_spectrum.continuousOn _)
    F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    hρ.isSelfAdjoint (hρ.isSelfAdjoint.map F)).symm

private def diagonalAlgHom :
    (κ → ℂ) →ₐ[ℝ] Matrix κ κ ℂ where
  toFun := diagonal
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
  map_zero' := diagonal_zero
  map_add' _ _ := (diagonal_add _ _).symm
  commutes' z := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, diagonal_apply, Matrix.one_apply]

private theorem cfc_diagonal_real (f : ℝ → ℝ) (d : κ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix κ κ ℂ := diagonal fun i => (d i : ℂ)
  let T := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp : ∀ r ∈ T, P.eval r = f r := fun r hr =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hD : IsSelfAdjoint D := by
    change Dᴴ = D
    rw [diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P D hD)]
  change Polynomial.aeval (diagonalAlgHom fun i => (d i : ℂ)) P = _
  rw [Polynomial.aeval_algHom_apply]
  change diagonal _ = _
  congr 1; funext i
  rw [Polynomial.aeval_pi_apply, ← hp (d i) (Or.inr ⟨i, rfl⟩)]
  simpa using (Polynomial.aeval_algebraMap_apply ℂ (d i) P)

/-- Transpose commutes with `posPow` on Hermitian matrices. -/
theorem posPow_transpose {ρ : Matrix κ κ ℂ} (hρ : ρ.IsHermitian) (s : ℝ) :
    posPow ρᵀ s = (posPow ρ s)ᵀ := by
  let U : Matrix κ κ ℂ := hρ.eigenvectorUnitary
  let Ubar : Matrix κ κ ℂ := U.map (starRingEnd ℂ)
  have hUbar_h : Ubarᴴ = Uᵀ := by
    ext i j; simp [Ubar, conjTranspose_apply, Matrix.map_apply]
  have hUbar : Ubar ∈ unitaryGroup κ ℂ := by
    rw [mem_unitaryGroup_iff']
    change Ubarᴴ * Ubar = 1
    rw [hUbar_h]
    have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
    ext i j
    have h2 := congrArg (starRingEnd ℂ) (congrFun (congrFun h1 i) j)
    have h3 : (Uᵀ * Ubar) i j = (starRingEnd ℂ) ((Uᴴ * U) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Ubar, Matrix.map_apply,
        conjTranspose_apply, map_sum, map_mul, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [h3, h2]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hspec : ρᵀ = Ubar * diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Ubarᴴ := by
    have h1 := congrArg Matrix.transpose hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h1
    change ρᵀ = (U * diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ)ᵀ at h1
    have hUht : (Uᴴ)ᵀ = Ubar := by
      ext i j; simp [Ubar, conjTranspose_apply, Matrix.map_apply]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose, hUht, ← hUbar_h,
      ← Matrix.mul_assoc] at h1
    exact h1
  have hdiag_h : (diagonal (fun i => (hρ.eigenvalues i : ℂ))).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1; funext i; exact Complex.conj_ofReal _
  have hpos_diag : posPow (diagonal (fun i => (hρ.eigenvalues i : ℂ))) s =
      diagonal fun i => ((if 0 < hρ.eigenvalues i then hρ.eigenvalues i ^ s else 0 : ℝ) : ℂ) := by
    rw [posPow_eq_cfc, cfc_diagonal_real]
  rw [hspec, posPow_conj_unitary hdiag_h hUbar s, hpos_diag, posPow_spectral hρ s,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  change Ubar * diagonal _ * Ubarᴴ = (U * diagonal _ * Uᴴ)ᵀ
  have hUht : (Uᴴ)ᵀ = Ubar := by
    ext i j; simp [Ubar, conjTranspose_apply, Matrix.map_apply]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose, hUht, ← hUbar_h,
    ← Matrix.mul_assoc]

/-- Scaling by a positive scalar pulls out of `posPow`. -/
theorem posPow_smul_pos {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    posPow (c • ρ) s = (c ^ s) • posPow ρ s := by
  let hU := hρ.isHermitian.eigenvectorUnitary
  have hdiag_h : (diagonal fun i =>
      ((c * hρ.isHermitian.eigenvalues i : ℝ) : ℂ)).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  have hspec : c • ρ = (hU : Matrix κ κ ℂ) *
      diagonal (fun i => ((c * hρ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hU : Matrix κ κ ℂ)ᴴ := by
    conv_lhs => rw [hρ.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
  rw [hspec, posPow_conj_unitary hdiag_h hU.2 s, posPow_eq_cfc, cfc_diagonal_real,
    posPow_spectral hρ.isHermitian s, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, Complex.real_smul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hge := hρ.eigenvalues_nonneg i
    by_cases hpos : 0 < hρ.isHermitian.eigenvalues i
    · have hcp : 0 < c * hρ.isHermitian.eigenvalues i := mul_pos hc hpos
      rw [ite_eq_left hcp, ite_eq_left hpos, Real.mul_rpow hc.le hpos.le, Complex.ofReal_mul]
    · have hz : hρ.isHermitian.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) hge
      simp [hz]
  · simp [hij]

/-- `posPow` of the zero matrix is zero. -/
@[simp] theorem posPow_zero (s : ℝ) : posPow (0 : Matrix κ κ ℂ) s = 0 := by
  have h0 : (0 : Matrix κ κ ℂ) = diagonal (fun _ => ((0 : ℝ) : ℂ)) := by ext i j; simp
  rw [h0, posPow_eq_cfc, cfc_diagonal_real]
  ext i j; simp

/-- `posPow` of a normalized pure state `|ψ⟩⟨ψ|` is `|ψ⟩⟨ψ|`. -/
theorem posPow_pureState {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ = 1) (s : ℝ) :
    posPow (pureState ψ) s = pureState ψ := by
  have hP := posSemidef_pureState ψ
  have hidem : pureState ψ * pureState ψ = pureState ψ :=
    pureState_mul_self_of_norm_eq_one ψ hψ
  rw [posPow_spectral hP.isHermitian s]
  have heig : ∀ i, hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
    intro i
    have h1 := congrArg (Unitary.conjStarAlgAut ℂ (Matrix κ κ ℂ)
      (star hP.isHermitian.eigenvectorUnitary)) hidem
    rw [map_mul, hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, diagonal_mul_diagonal] at h1
    have h2 := congrArg (fun M : Matrix κ κ ℂ => (M i i).re) h1
    simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at h2
    have hsq : ((hP.isHermitian.eigenvalues i : ℂ) * (hP.isHermitian.eigenvalues i : ℂ)).re =
        hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsq, Complex.ofReal_re] at h2
    have h3 : hP.isHermitian.eigenvalues i * (hP.isHermitian.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have hdiag : (diagonal fun i =>
      ((if 0 < hP.isHermitian.eigenvalues i
        then hP.isHermitian.eigenvalues i ^ s else 0 : ℝ) : ℂ)) =
      diagonal fun i => (hP.isHermitian.eigenvalues i : ℂ) := by
    congr 1; funext i
    rcases heig i with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hdiag]
  exact hP.isHermitian.spectral_theorem.symm

/-- `posPow` commutes with tensor powers `matrixTensorPower t`. -/
theorem posPow_matrixTensorPower (t : ℕ) {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (s : ℝ) :
    posPow (matrixTensorPower t ρ) s = matrixTensorPower t (posPow ρ s) := by
  let U : Matrix κ κ ℂ := hρ.isHermitian.eigenvectorUnitary
  let Ut := matrixTensorPower t U
  have hUt : Ut ∈ unitaryGroup (Fin t → κ) ℂ := by
    rw [mem_unitaryGroup_iff']
    change (matrixTensorPower t U)ᴴ * matrixTensorPower t U = 1
    rw [matrixTensorPower_conjTranspose, ← matrixTensorPower_mul]
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    rw [hUU, matrixTensorPower_one]
  let D : Matrix κ κ ℂ := diagonal fun i => (hρ.isHermitian.eigenvalues i : ℂ)
  have hDt : matrixTensorPower t D =
      diagonal fun u : Fin t → κ => ((∏ j : Fin t, hρ.isHermitian.eigenvalues (u j) : ℝ) : ℂ) := by
    ext u v
    simp only [matrixTensorPower_apply, D, diagonal_apply, Complex.ofReal_prod]
    by_cases h : u = v
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ j : Fin t, u j ≠ v j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have hspec : matrixTensorPower t ρ = Ut * matrixTensorPower t D * Utᴴ := by
    conv_lhs => rw [hρ.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, matrixTensorPower_mul,
      matrixTensorPower_mul, matrixTensorPower_conjTranspose]
    rfl
  have hDt_h : (matrixTensorPower t D).IsHermitian := by
    rw [hDt, IsHermitian, diagonal_conjTranspose]
    congr 1; funext u; exact Complex.conj_ofReal _
  rw [hspec, posPow_conj_unitary hDt_h hUt s, hDt, posPow_eq_cfc, cfc_diagonal_real]
  conv_rhs =>
    rw [posPow_spectral hρ.isHermitian s, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      matrixTensorPower_mul, matrixTensorPower_mul, ← matrixTensorPower_conjTranspose]
  congr 2
  ext u v
  simp only [matrixTensorPower_apply, diagonal_apply]
  by_cases h : u = v
  · subst h
    simp only [ite_true]
    rw [← Complex.ofReal_prod]
    congr 1
    by_cases hall : ∀ j : Fin t, 0 < hρ.isHermitian.eigenvalues (u j)
    · have hprod_pos : 0 < ∏ j : Fin t, hρ.isHermitian.eigenvalues (u j) :=
        Finset.prod_pos fun j _ => hall j
      have hprod_rpow : ∀ (A : Finset (Fin t)),
          (∏ j ∈ A, hρ.isHermitian.eigenvalues (u j)) ^ s =
            ∏ j ∈ A, (hρ.isHermitian.eigenvalues (u j)) ^ s := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | insert a B ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hall a).le (Finset.prod_nonneg fun j _ => (hall j).le), ih]
      rw [ite_eq_left hprod_pos, hprod_rpow]
      exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hall j)).symm
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hzero : hρ.isHermitian.eigenvalues (u j₀) = 0 :=
        le_antisymm hj₀ (hρ.eigenvalues_nonneg _)
      have hprod_zero : ∏ j : Fin t, hρ.isHermitian.eigenvalues (u j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hzero
      rw [hprod_zero, ite_eq_right (lt_irrefl 0)]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hzero])).symm
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin t, u j ≠ v j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- Block-diagonal `posPow` for classical-quantum matrices `A ⊗ |0⟩⟨0| + B ⊗ |1⟩⟨1|`. -/
theorem posPow_block_kronecker {A B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) :
    posPow (A ⊗ₖ pureState (ketBool false) + B ⊗ₖ pureState (ketBool true)) s =
      posPow A s ⊗ₖ pureState (ketBool false) + posPow B s ⊗ₖ pureState (ketBool true) := by
  let UA : Matrix κ κ ℂ := hA.eigenvectorUnitary
  let UB : Matrix κ κ ℂ := hB.eigenvectorUnitary
  let U : Matrix (κ × Bool) (κ × Bool) ℂ :=
    UA ⊗ₖ pureState (ketBool false) + UB ⊗ₖ pureState (ketBool true)
  have h00 : pureState (ketBool false) * pureState (ketBool false) = pureState (ketBool false) :=
    pureState_mul_self_of_norm_eq_one _ (norm_ketBool false)
  have h11 : pureState (ketBool true) * pureState (ketBool true) = pureState (ketBool true) :=
    pureState_mul_self_of_norm_eq_one _ (norm_ketBool true)
  have h01 : pureState (ketBool false) * pureState (ketBool true) = 0 := by
    ext i j; simp [pureState_ketBool, Matrix.mul_apply, Matrix.single_apply]
  have h10 : pureState (ketBool true) * pureState (ketBool false) = 0 := by
    ext i j; simp [pureState_ketBool, Matrix.mul_apply, Matrix.single_apply]
  have h0h : (pureState (ketBool false))ᴴ = pureState (ketBool false) :=
    (posSemidef_pureState _).isHermitian.eq
  have h1h : (pureState (ketBool true))ᴴ = pureState (ketBool true) :=
    (posSemidef_pureState _).isHermitian.eq
  have hsum_ket : pureState (ketBool false) + pureState (ketBool true) = 1 := by
    ext i j; cases i <;> cases j <;> simp [pureState_ketBool]
  have hUA : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUB : UBᴴ * UB = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_mem : U ∈ unitaryGroup (κ × Bool) ℂ := by
    rw [mem_unitaryGroup_iff']
    change Uᴴ * U = 1
    simp only [U, conjTranspose_add, conjTranspose_kronecker, h0h, h1h,
      Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, h00, h11, h01, h10,
      kronecker_zero, add_zero, zero_add, hUA, hUB]
    rw [← kronecker_add, hsum_ket, one_kronecker_one]
  let DA : Matrix κ κ ℂ := diagonal fun i => (hA.eigenvalues i : ℂ)
  let DB : Matrix κ κ ℂ := diagonal fun i => (hB.eigenvalues i : ℂ)
  let D : Matrix (κ × Bool) (κ × Bool) ℂ :=
    diagonal fun ib => ((if ib.2 then hB.eigenvalues ib.1 else hA.eigenvalues ib.1 : ℝ) : ℂ)
  have hD_eq : D = DA ⊗ₖ pureState (ketBool false) + DB ⊗ₖ pureState (ketBool true) := by
    ext ⟨i, b⟩ ⟨j, b'⟩
    cases b <;> cases b' <;>
      simp [D, DA, DB, diagonal_apply, pureState_ketBool]
  have hspec : A ⊗ₖ pureState (ketBool false) + B ⊗ₖ pureState (ketBool true) = U * D * Uᴴ := by
    rw [hD_eq]
    simp only [U, conjTranspose_add, conjTranspose_kronecker, h0h, h1h,
      Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, h00, h11, h01, h10,
      kronecker_zero, add_zero, zero_add]
    have hAs : UA * DA * UAᴴ = A := by
      have h := hA.spectral_theorem.symm
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
      exact h
    have hBs : UB * DB * UBᴴ = B := by
      have h := hB.spectral_theorem.symm
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
      exact h
    rw [hAs, hBs]
  have hDh : D.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext ib; exact Complex.conj_ofReal _
  rw [hspec, posPow_conj_unitary hDh hU_mem s, posPow_eq_cfc, cfc_diagonal_real]
  let DAs : Matrix κ κ ℂ := diagonal fun i =>
    ((if 0 < hA.eigenvalues i then hA.eigenvalues i ^ s else 0 : ℝ) : ℂ)
  let DBs : Matrix κ κ ℂ := diagonal fun i =>
    ((if 0 < hB.eigenvalues i then hB.eigenvalues i ^ s else 0 : ℝ) : ℂ)
  have hDs_eq : (diagonal fun ib : κ × Bool =>
      ((if 0 < (if ib.2 then hB.eigenvalues ib.1 else hA.eigenvalues ib.1) then
        (if ib.2 then hB.eigenvalues ib.1 else hA.eigenvalues ib.1) ^ s else 0 : ℝ) : ℂ)) =
      DAs ⊗ₖ pureState (ketBool false) + DBs ⊗ₖ pureState (ketBool true) := by
    ext ⟨i, b⟩ ⟨j, b'⟩
    cases b <;> cases b' <;>
      simp [DAs, DBs, diagonal_apply, pureState_ketBool]
  rw [hDs_eq]
  simp only [U, conjTranspose_add, conjTranspose_kronecker, h0h, h1h,
    Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, h00, h11, h01, h10,
    kronecker_zero, add_zero, zero_add]
  rw [posPow_spectral hA s, posPow_spectral hB s]
  simp [UA, UB, DAs, DBs, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

/-- Trace of a product of two block-diagonal classical-quantum powers splits as the sum of the
two block traces. -/
theorem re_trace_posPow_block_kronecker {A₁ B₁ A₂ B₂ : Matrix κ κ ℂ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) (s : ℝ) :
    (posPow (A₁ ⊗ₖ pureState (ketBool false) + B₁ ⊗ₖ pureState (ketBool true)) s *
      posPow (A₂ ⊗ₖ pureState (ketBool false) + B₂ ⊗ₖ pureState (ketBool true)) (1 - s)).trace.re =
      (posPow A₁ s * posPow A₂ (1 - s)).trace.re +
        (posPow B₁ s * posPow B₂ (1 - s)).trace.re := by
  rw [posPow_block_kronecker hA₁ hB₁ s, posPow_block_kronecker hA₂ hB₂ (1 - s)]
  have h00 : pureState (ketBool false) * pureState (ketBool false) = pureState (ketBool false) :=
    pureState_mul_self_of_norm_eq_one _ (norm_ketBool false)
  have h11 : pureState (ketBool true) * pureState (ketBool true) = pureState (ketBool true) :=
    pureState_mul_self_of_norm_eq_one _ (norm_ketBool true)
  have h01 : pureState (ketBool false) * pureState (ketBool true) = 0 := by
    ext i j; simp [pureState_ketBool, Matrix.mul_apply, Matrix.single_apply]
  have h10 : pureState (ketBool true) * pureState (ketBool false) = 0 := by
    ext i j; simp [pureState_ketBool, Matrix.mul_apply, Matrix.single_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, h00, h11, h01, h10,
    kronecker_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_kronecker,
    trace_pureState, norm_ketBool, one_pow, Complex.ofReal_one, mul_one, Complex.add_re]

end PosPow

/-! ### Quantum Chernoff overlap `Q(ρ, σ)` and its fundamental bounds -/

section QuantumChernoff

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Spectral sum formula for `Re Tr(ρ^s σ^{1-s})`. -/
theorem re_trace_posPow_mul_posPow_eq_sum {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (s : ℝ) :
    (posPow ρ s * posPow σ (1 - s)).trace.re =
      ∑ i, ∑ j,
        (if 0 < hρ.eigenvalues i then hρ.eigenvalues i ^ s else 0) *
        (if 0 < hσ.eigenvalues j then hσ.eigenvalues j ^ (1 - s) else 0) *
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix κ κ ℂ)) i j) := by
  rw [posPow_eq_cfc, posPow_eq_cfc]
  exact trace_cfc_mul_cfc_re_local ρ σ hρ hσ _ _

theorem re_trace_posPow_mul_posPow_nonneg {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (s : ℝ) :
    0 ≤ (posPow ρ s * posPow σ (1 - s)).trace.re :=
  (Complex.nonneg_iff.mp ((posSemidef_posPow hρ s).trace_mul_nonneg (posSemidef_posPow hσ _))).1

theorem re_trace_posPow_mul_posPow_le_one {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (posPow ρ s * posPow σ (1 - s)).trace.re ≤ 1 := by
  rw [re_trace_posPow_mul_posPow_eq_sum hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian s]
  let U : Matrix κ κ ℂ := hρ.posSemidef.isHermitian.eigenvectorUnitary
  let V : Matrix κ κ ℂ := hσ.posSemidef.isHermitian.eigenvectorUnitary
  let W : Matrix κ κ ℂ := Uᴴ * V
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.posSemidef.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.posSemidef.isHermitian.eigenvectorUnitary
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hσ.posSemidef.isHermitian.eigenvectorUnitary
  have hV'V : Vᴴ * V = 1 := Unitary.coe_star_mul_self hσ.posSemidef.isHermitian.eigenvectorUnitary
  have hW_row : ∀ i, ∑ j, Complex.normSq (W i j) = 1 := fun i => by
    have hWW : W * Wᴴ = 1 := by
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ U, hVV, Matrix.one_mul, hU'U]
    have h' := congrArg (fun M : Matrix κ κ ℂ => (M i i).re) hWW
    simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h'
  have hW_col : ∀ j, ∑ i, Complex.normSq (W i j) = 1 := fun j => by
    have hWW : Wᴴ * W = 1 := by
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ V, hUU, Matrix.one_mul, hV'V]
    have h' := congrArg (fun M : Matrix κ κ ℂ => (M j j).re) hWW
    have hterm : ∀ i, (Wᴴ j i * W i j).re = Complex.normSq (W i j) := fun i => by
      rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simpa only [Matrix.mul_apply, Complex.re_sum, hterm, Matrix.one_apply_eq, Complex.one_re]
      using h'
  have hterm : ∀ i j,
      (if 0 < hρ.posSemidef.isHermitian.eigenvalues i then
        hρ.posSemidef.isHermitian.eigenvalues i ^ s else 0) *
      (if 0 < hσ.posSemidef.isHermitian.eigenvalues j then
        hσ.posSemidef.isHermitian.eigenvalues j ^ (1 - s) else 0) ≤
      s * hρ.posSemidef.isHermitian.eigenvalues i +
        (1 - s) * hσ.posSemidef.isHermitian.eigenvalues j := by
    intro i j
    set a := hρ.posSemidef.isHermitian.eigenvalues i
    set b := hσ.posSemidef.isHermitian.eigenvalues j
    have ha : 0 ≤ a := hρ.posSemidef.eigenvalues_nonneg i
    have hb : 0 ≤ b := hσ.posSemidef.eigenvalues_nonneg j
    by_cases hap : 0 < a
    · by_cases hbp : 0 < b
      · rw [ite_eq_left hap, ite_eq_left hbp]
        exact Real.geom_mean_le_arith_mean2_weighted hs0 (sub_nonneg.mpr hs1) ha hb
          (add_sub_cancel s 1)
      · rw [ite_eq_right hbp, mul_zero]; positivity
    · rw [ite_eq_right hap, zero_mul]; positivity
  have hsum_le : ∑ i, ∑ j,
      (if 0 < hρ.posSemidef.isHermitian.eigenvalues i then
        hρ.posSemidef.isHermitian.eigenvalues i ^ s else 0) *
      (if 0 < hσ.posSemidef.isHermitian.eigenvalues j then
        hσ.posSemidef.isHermitian.eigenvalues j ^ (1 - s) else 0) * Complex.normSq (W i j) ≤
      ∑ i, ∑ j, (s * hρ.posSemidef.isHermitian.eigenvalues i +
        (1 - s) * hσ.posSemidef.isHermitian.eigenvalues j) * Complex.normSq (W i j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (hterm i j) (Complex.normSq_nonneg _)
  have htr_ρ : ∑ i, hρ.posSemidef.isHermitian.eigenvalues i = 1 := by
    have ht := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    have ht' := congrArg Complex.re ht.symm
    simpa [Complex.re_sum] using ht'
  have htr_σ : ∑ j, hσ.posSemidef.isHermitian.eigenvalues j = 1 := by
    have ht := hσ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at ht
    have ht' := congrArg Complex.re ht.symm
    simpa [Complex.re_sum] using ht'
  have hrhs : ∑ i, ∑ j, (s * hρ.posSemidef.isHermitian.eigenvalues i +
      (1 - s) * hσ.posSemidef.isHermitian.eigenvalues j) * Complex.normSq (W i j) = 1 := by
    simp_rw [add_mul, sum_add_distrib, ← Finset.mul_sum, hW_row, mul_one]
    rw [← Finset.mul_sum, htr_ρ, mul_one, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hW_col, mul_one, ← Finset.mul_sum, htr_σ, mul_one]
    ring
  exact hsum_le.trans_eq hrhs

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `s ↦ Re Tr(ρ^s σ^{1-s})` on `ℝ` (hence on `[0, 1]`). -/
theorem continuous_re_trace_posPow_mul_posPow {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Continuous fun s : ℝ => (posPow ρ s * posPow σ (1 - s)).trace.re := by
  have heq : (fun s : ℝ => (posPow ρ s * posPow σ (1 - s)).trace.re) =
      fun s => ∑ i, ∑ j,
        (if 0 < hρ.eigenvalues i then hρ.eigenvalues i ^ s else 0) *
        (if 0 < hσ.eigenvalues j then hσ.eigenvalues j ^ (1 - s) else 0) *
        Complex.normSq (((hρ.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *
          (hσ.eigenvectorUnitary : Matrix κ κ ℂ)) i j) := by
    funext s; exact re_trace_posPow_mul_posPow_eq_sum hρ hσ s
  rw [heq]
  refine continuous_finset_sum_real _ _ fun i _ => continuous_finset_sum_real _ _ fun j _ => ?_
  refine Continuous.mul (Continuous.mul ?_ ?_) continuous_const
  · by_cases hi : 0 < hρ.eigenvalues i
    · simp only [ite_eq_left hi]
      exact Continuous.rpow continuous_const continuous_id (fun _ => Or.inl hi.ne')
    · simp only [ite_eq_right hi]; exact continuous_const
  · by_cases hj : 0 < hσ.eigenvalues j
    · simp only [ite_eq_left hj]
      exact Continuous.rpow continuous_const (continuous_const.sub continuous_id)
        (fun _ => Or.inl hj.ne')
    · simp only [ite_eq_right hj]; exact continuous_const

/-- AM-GM midpoint inequality: `f(1/2) ≤ (f(s) + f(1 - s)) / 2` for `f(s) = Re Tr(ρ^s σ^{1-s})`. -/
theorem re_trace_posPow_half_le_avg {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (s : ℝ) :
    (posPow ρ (1 / 2) * posPow σ (1 / 2)).trace.re ≤
      ((posPow ρ s * posPow σ (1 - s)).trace.re +
        (posPow ρ (1 - s) * posPow σ s).trace.re) / 2 := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1s : (1 : ℝ) - (1 - s) = s := by ring
  rw [show (posPow ρ (1 / 2) * posPow σ (1 / 2)).trace.re =
      (posPow ρ (1 / 2) * posPow σ (1 - 1 / 2)).trace.re by rw [h12],
    re_trace_posPow_mul_posPow_eq_sum hρ hσ (1 / 2),
    re_trace_posPow_mul_posPow_eq_sum hρ hσ s,
    show (posPow ρ (1 - s) * posPow σ s).trace.re =
      (posPow ρ (1 - s) * posPow σ (1 - (1 - s))).trace.re by rw [h1s],
    re_trace_posPow_mul_posPow_eq_sum hρ hσ (1 - s)]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  set a := hρ.eigenvalues i
  set b := hσ.eigenvalues j
  set w := Complex.normSq (((hρ.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *
    (hσ.eigenvectorUnitary : Matrix κ κ ℂ)) i j)
  have hw : 0 ≤ w := Complex.normSq_nonneg _
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · simp only [ite_eq_left ha, ite_eq_left hb, h12, h1s]
      have hsq : (a ^ s * b ^ (1 - s)) * (a ^ (1 - s) * b ^ s) =
          (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 := by
        calc
          (a ^ s * b ^ (1 - s)) * (a ^ (1 - s) * b ^ s) =
              (a ^ s * a ^ (1 - s)) * (b ^ (1 - s) * b ^ s) := by ring
          _ = a ^ (s + (1 - s)) * b ^ ((1 - s) + s) := by
            rw [← Real.rpow_add ha, ← Real.rpow_add hb]
          _ = a * b := by simp
          _ = (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * (b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add ha, ← Real.rpow_add hb]; norm_num
          _ = (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 := by ring
      have hamgm : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤
          (a ^ s * b ^ (1 - s) + a ^ (1 - s) * b ^ s) / 2 := by
        have hpos1 : 0 ≤ a ^ s * b ^ (1 - s) := by positivity
        have hpos2 : 0 ≤ a ^ (1 - s) * b ^ s := by positivity
        have hpos3 : 0 ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by positivity
        nlinarith [sq_nonneg (a ^ s * b ^ (1 - s) - a ^ (1 - s) * b ^ s), hsq]
      calc
        a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * w ≤
            ((a ^ s * b ^ (1 - s) + a ^ (1 - s) * b ^ s) / 2) * w :=
          mul_le_mul_of_nonneg_right hamgm hw
        _ = (a ^ s * b ^ (1 - s) * w + a ^ (1 - s) * b ^ s * w) / 2 := by ring
    · simp [hb]
  · simp [ha]

/-- `Q(ρ, σ)` is nonnegative for Hermitian matrices. -/
theorem quantumChernoffOverlap_nonneg {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    0 ≤ quantumChernoffOverlap ρ σ := by
  rw [quantumChernoffOverlap_eq_sInf]
  refine le_csInf ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨s, -, rfl⟩
  exact re_trace_posPow_mul_posPow_nonneg hρ hσ s

/-- Symmetry of the quantum Chernoff overlap: `Q(ρ, σ) = Q(σ, ρ)`. -/
theorem quantumChernoffOverlap_comm {ρ σ : Matrix κ κ ℂ} :
    quantumChernoffOverlap ρ σ = quantumChernoffOverlap σ ρ := by
  rw [quantumChernoffOverlap_eq_sInf, quantumChernoffOverlap_eq_sInf]
  congr 1
  ext x
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only; rw [sub_sub_cancel, Matrix.trace_mul_comm]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨1 - s, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only; rw [sub_sub_cancel, Matrix.trace_mul_comm]

/-- Symmetry of the quantum Chernoff distance: `C_Q(ρ, σ) = C_Q(σ, ρ)`. -/
theorem quantumChernoffDist_comm {ρ σ : Matrix κ κ ℂ} :
    quantumChernoffDist ρ σ = quantumChernoffDist σ ρ := by
  rw [quantumChernoffDist_eq_negLog, quantumChernoffDist_eq_negLog, quantumChernoffOverlap_comm]

/-- `Q(ρ, σ) ≤ Re Tr(ρ^s σ^{1-s})` for every `s ∈ [0, 1]`. -/
theorem quantumChernoffOverlap_le {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    quantumChernoffOverlap ρ σ ≤ (posPow ρ s * posPow σ (1 - s)).trace.re := by
  rw [quantumChernoffOverlap_eq_sInf]
  refine csInf_le ⟨0, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨t, -, rfl⟩
  exact re_trace_posPow_mul_posPow_nonneg hρ hσ t

/-- Lower bound on `Q(ρ, σ)` from a uniform lower bound on `[0, 1]`. -/
theorem le_quantumChernoffOverlap {ρ σ : Matrix κ κ ℂ} {c : ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, c ≤ (posPow ρ s * posPow σ (1 - s)).trace.re) :
    c ≤ quantumChernoffOverlap ρ σ := by
  rw [quantumChernoffOverlap_eq_sInf]
  refine le_csInf ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hc s hs

/-- `Q(ρ, σ) ≤ 1` for density matrices. -/
theorem quantumChernoffOverlap_le_one {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    quantumChernoffOverlap ρ σ ≤ 1 :=
  (quantumChernoffOverlap_le hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian
    ⟨le_rfl, zero_le_one⟩).trans (re_trace_posPow_mul_posPow_le_one hρ hσ le_rfl zero_le_one)

/-- Multiplicativity of `Re Tr((ρ^{⊗t})^s (σ^{⊗t})^{1-s}) = (Re Tr(ρ^s σ^{1-s}))^t`. -/
theorem re_trace_posPow_matrixTensorPower (t : ℕ) {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (s : ℝ) :
    (posPow (matrixTensorPower t ρ) s * posPow (matrixTensorPower t σ) (1 - s)).trace.re =
      ((posPow ρ s * posPow σ (1 - s)).trace.re) ^ t := by
  rw [posPow_matrixTensorPower t hρ s, posPow_matrixTensorPower t hσ (1 - s),
    ← matrixTensorPower_mul, matrixTensorPower_trace]
  have hnn := (posSemidef_posPow hρ.isHermitian s).trace_mul_nonneg
    (posSemidef_posPow hσ.isHermitian (1 - s))
  have hreal : (posPow ρ s * posPow σ (1 - s)).trace =
      (((posPow ρ s * posPow σ (1 - s)).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
  rw [hreal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

/-- Multiplicativity of the quantum Chernoff overlap under tensor powers:
`Q(ρ^{⊗t}, σ^{⊗t}) = Q(ρ, σ)^t`. -/
theorem quantumChernoffOverlap_matrixTensorPower (t : ℕ) {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    quantumChernoffOverlap (matrixTensorPower t ρ) (matrixTensorPower t σ) =
      quantumChernoffOverlap ρ σ ^ t := by
  have hρt := posSemidef_matrixTensorPower t hρ
  have hσt := posSemidef_matrixTensorPower t hσ
  have hcont : ContinuousOn (fun s : ℝ => (posPow ρ s * posPow σ (1 - s)).trace.re)
      (Set.Icc 0 1) :=
    (continuous_re_trace_posPow_mul_posPow hρ.isHermitian hσ.isHermitian).continuousOn
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hQeq : quantumChernoffOverlap ρ σ = (posPow ρ s₀ * posPow σ (1 - s₀)).trace.re := by
    apply le_antisymm
    · exact quantumChernoffOverlap_le hρ.isHermitian hσ.isHermitian hs₀
    · exact le_quantumChernoffOverlap fun s hs => hmin hs
  apply le_antisymm
  · calc
      quantumChernoffOverlap (matrixTensorPower t ρ) (matrixTensorPower t σ) ≤
          (posPow (matrixTensorPower t ρ) s₀ *
            posPow (matrixTensorPower t σ) (1 - s₀)).trace.re :=
        quantumChernoffOverlap_le hρt.isHermitian hσt.isHermitian hs₀
      _ = ((posPow ρ s₀ * posPow σ (1 - s₀)).trace.re) ^ t :=
        re_trace_posPow_matrixTensorPower t hρ hσ s₀
      _ = quantumChernoffOverlap ρ σ ^ t := by rw [hQeq]
  · refine le_quantumChernoffOverlap fun s hs => ?_
    rw [re_trace_posPow_matrixTensorPower t hρ hσ s]
    exact pow_le_pow_left₀ (quantumChernoffOverlap_nonneg hρ.isHermitian hσ.isHermitian)
      (quantumChernoffOverlap_le hρ.isHermitian hσ.isHermitian hs) t

/-- `Q(ρ, σ) ≤ rootFidelity ρ σ` (taking `s = 1/2` and comparing trace with trace norm). -/
theorem quantumChernoffOverlap_le_rootFidelity {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    quantumChernoffOverlap ρ σ ≤ rootFidelity ρ σ := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle := quantumChernoffOverlap_le hρ.isHermitian hσ.isHermitian h12
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    posPow_half_eq_sqrt hρ, posPow_half_eq_sqrt hσ] at hle
  have hf := re_trace_conjTranspose_mul_le_traceNorm (CFC.sqrt ρ * CFC.sqrt σ) 1 (one_mem _)
  rw [conjTranspose_one, Matrix.one_mul] at hf
  exact hle.trans hf

/-- **Fuchs–van de Graaf / Chernoff upper bound on trace distance** (`main.tex:642`):
`T(ρ, σ) ≤ √(1 - Q(ρ, σ)^2)`. -/
theorem traceDistance_le_sqrt_one_sub_quantumChernoffOverlap_sq {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance ρ σ ≤ Real.sqrt (1 - quantumChernoffOverlap ρ σ ^ 2) := by
  have hfvg := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  have hqf := quantumChernoffOverlap_le_rootFidelity hρ.posSemidef hσ.posSemidef
  have hqnn := quantumChernoffOverlap_nonneg hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian
  have hsq : quantumChernoffOverlap ρ σ ^ 2 ≤ rootFidelity ρ σ ^ 2 :=
    pow_le_pow_left₀ hqnn hqf 2
  exact hfvg.trans (Real.sqrt_le_sqrt (by linarith))

/-- Tensor-power form of `main.tex:642`:
`T(ρ^{⊗t}, σ^{⊗t}) ≤ √(1 - Q(ρ, σ)^{2t})`. -/
theorem traceDistance_matrixTensorPower_le_sqrt_one_sub_quantumChernoffOverlap_pow
    (t : ℕ) {ρ σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance (matrixTensorPower t ρ) (matrixTensorPower t σ) ≤
      Real.sqrt (1 - quantumChernoffOverlap ρ σ ^ (2 * t)) := by
  have h := traceDistance_le_sqrt_one_sub_quantumChernoffOverlap_sq
    (isDensityMatrix_matrixTensorPower t hρ) (isDensityMatrix_matrixTensorPower t hσ)
  rw [quantumChernoffOverlap_matrixTensorPower t hρ.posSemidef hσ.posSemidef,
    ← pow_mul, mul_comm t 2] at h
  exact h

/-- **Audenaert's trace inequality** (Audenaert et al. 2007, Eq. (6); used in `main.tex:311`):
for all density matrices `ρ, σ` and `s ∈ [0, 1]`, `1 - T(ρ, σ) ≤ Re Tr(ρ^s σ^{1-s})`. -/
theorem one_sub_traceDistance_le_re_trace_posPow {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - traceDistance ρ σ ≤ (posPow ρ s * posPow σ (1 - s)).trace.re := by
  have hopen : ∀ s' ∈ Set.Ioo (0 : ℝ) 1,
      1 - traceDistance ρ σ ≤ (posPow ρ s' * posPow σ (1 - s')).trace.re := by
    open scoped Matrix.Norms.L2Operator in
    intro s' hs'
    have hH : (ρ - σ).IsHermitian :=
      hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    let Hpos : Matrix κ κ ℂ := cfc (fun x : ℝ => max x 0) (ρ - σ)
    let Hneg : Matrix κ κ ℂ := cfc (fun x : ℝ => max (-x) 0) (ρ - σ)
    have hHpos_psd : Hpos.PosSemidef := by
      rw [show Hpos = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
        Unitary.conjStarAlgAut_apply]
      refine PosSemidef.mul_mul_conjTranspose_same ?_ _
      rw [posSemidef_diagonal_iff]
      intro i; exact Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
    have hHneg_psd : Hneg.PosSemidef := by
      rw [show Hneg = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
        Unitary.conjStarAlgAut_apply]
      refine PosSemidef.mul_mul_conjTranspose_same ?_ _
      rw [posSemidef_diagonal_iff]
      intro i; exact Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
    have hH_sub : Hpos - Hneg = ρ - σ := by
      rw [show Hpos = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
        show Hneg = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
        ← map_sub]
      conv_rhs => rw [hH.spectral_theorem]
      congr 1
      ext i j
      simp only [Matrix.sub_apply, diagonal_apply]
      split_ifs
      · rw [← Complex.ofReal_sub]; congr 1
        rcases le_total 0 (hH.eigenvalues i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]; rfl
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]; rfl
      · simp
    have hHpos_tr : Hpos.trace.re = traceDistance ρ σ := by
      have htr_pos : Hpos.trace.re = ∑ i, max (hH.eigenvalues i) 0 := by
        rw [show Hpos = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
          trace_conjStarAlgAut, trace_diagonal, Complex.re_sum]
        simp
      have htr_neg : Hneg.trace.re = ∑ i, max (-hH.eigenvalues i) 0 := by
        rw [show Hneg = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) from hH.cfc_eq _,
          trace_conjStarAlgAut, trace_diagonal, Complex.re_sum]
        simp
      have htr_diff : Hpos.trace.re - Hneg.trace.re = 0 := by
        have := congrArg (fun M : Matrix κ κ ℂ => M.trace.re) hH_sub
        simp only [trace_sub, Complex.sub_re, hρ.trace_eq_one, hσ.trace_eq_one, sub_self] at this
        exact this
      have htr_sum : Hpos.trace.re + Hneg.trace.re = (ρ - σ).traceNorm := by
        rw [htr_pos, htr_neg, hH.traceNorm_eq_sum_abs_eigenvalues, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total 0 (hH.eigenvalues i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      unfold traceDistance
      linarith
    let C : Matrix κ κ ℂ := ρ + Hneg
    have hC_eq : C = σ + Hpos := by
      have h1 : ρ + Hneg = σ + (ρ - σ) + Hneg := by ext i j; simp
      rw [← hH_sub] at h1
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [C, Matrix.add_apply, Matrix.sub_apply] at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have hρC : ρ ≤ C := Matrix.le_iff.mpr (by simpa [C] using hHneg_psd)
    have hσC : σ ≤ C := Matrix.le_iff.mpr (by simpa [hC_eq] using hHpos_psd)
    have hC_psd : C.PosSemidef := hρ.posSemidef.add hHneg_psd
    have hs'_mem : s' ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2.le⟩
    have h1s'_pos : 0 < 1 - s' := sub_pos.mpr hs'.2
    have h1s'_mem : 1 - s' ∈ Set.Icc (0 : ℝ) 1 := ⟨h1s'_pos.le, by linarith [hs'.1]⟩
    have hρC_s : posPow ρ s' ≤ posPow C s' := by
      rw [posPow_eq_cfc_rpow hρ.posSemidef hs'.1, posPow_eq_cfc_rpow hC_psd hs'.1,
        CFC.rpow_eq_pow, CFC.rpow_eq_pow]
      exact CFC.rpow_le_rpow hs'_mem hρC
    have hρC_1s : posPow ρ (1 - s') ≤ posPow C (1 - s') := by
      rw [posPow_eq_cfc_rpow hρ.posSemidef h1s'_pos, posPow_eq_cfc_rpow hC_psd h1s'_pos,
        CFC.rpow_eq_pow, CFC.rpow_eq_pow]
      exact CFC.rpow_le_rpow h1s'_mem hρC
    have hσC_s : posPow σ s' ≤ posPow C s' := by
      rw [posPow_eq_cfc_rpow hσ.posSemidef hs'.1, posPow_eq_cfc_rpow hC_psd hs'.1,
        CFC.rpow_eq_pow, CFC.rpow_eq_pow]
      exact CFC.rpow_le_rpow hs'_mem hσC
    have hσC_1s : posPow σ (1 - s') ≤ posPow C (1 - s') := by
      rw [posPow_eq_cfc_rpow hσ.posSemidef h1s'_pos, posPow_eq_cfc_rpow hC_psd h1s'_pos,
        CFC.rpow_eq_pow, CFC.rpow_eq_pow]
      exact CFC.rpow_le_rpow h1s'_mem hσC
    have h1 : 0 ≤ (posPow ρ s' * (posPow C (1 - s') - posPow ρ (1 - s'))).trace.re :=
      (Complex.nonneg_iff.mp ((posSemidef_posPow hρ.posSemidef.isHermitian s').trace_mul_nonneg
        (Matrix.le_iff.mp hρC_1s))).1
    have h2 : 0 ≤ ((posPow C s' - posPow ρ s') *
        (posPow C (1 - s') - posPow σ (1 - s'))).trace.re :=
      (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hρC_s).trace_mul_nonneg
        (Matrix.le_iff.mp hσC_1s))).1
    have h3 : 0 ≤ ((posPow C s' - posPow σ s') * posPow σ (1 - s')).trace.re :=
      (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hσC_s).trace_mul_nonneg
        (posSemidef_posPow hσ.posSemidef.isHermitian (1 - s')))).1
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re,
      posPow_mul_posPow_one_sub hρ.posSemidef s', hρ.trace_eq_one, Complex.one_re] at h1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      posPow_mul_posPow_one_sub hC_psd s'] at h2
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re,
      posPow_mul_posPow_one_sub hσ.posSemidef s', hσ.trace_eq_one, Complex.one_re] at h3
    have hCtr : C.trace.re = 1 + traceDistance ρ σ := by
      rw [hC_eq, trace_add, Complex.add_re, hσ.trace_eq_one, Complex.one_re, hHpos_tr]
    linarith
  have hclos : s ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact hs
  have hclosed : IsClosed {t : ℝ | 1 - traceDistance ρ σ ≤
      (posPow ρ t * posPow σ (1 - t)).trace.re} :=
    isClosed_le continuous_const
      (continuous_re_trace_posPow_mul_posPow hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian)
  exact closure_minimal (fun t ht => hopen t ht) hclosed hclos

/-- **Audenaert's inequality for the quantum Chernoff overlap**:
`1 - T(ρ, σ) ≤ Q(ρ, σ)`. -/
theorem one_sub_traceDistance_le_quantumChernoffOverlap {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    1 - traceDistance ρ σ ≤ quantumChernoffOverlap ρ σ :=
  le_quantumChernoffOverlap fun _ hs => one_sub_traceDistance_le_re_trace_posPow hρ hσ hs

/-- **Proposition 5 helper (`main.tex:311`)**: `C_Q(ρ, σ) ≤ -ln(1 - T(ρ, σ))`. -/
theorem quantumChernoffDist_le_negLog_one_sub_traceDistance {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    quantumChernoffDist ρ σ ≤ negLogENNReal (1 - traceDistance ρ σ) := by
  rw [quantumChernoffDist_eq_negLog]
  exact negLogENNReal_antitone (one_sub_traceDistance_le_quantumChernoffOverlap hρ hσ)

/-- **Proposition 5 helper (`main.tex:305`)**: if `‖ρ - σ‖_1 ≤ 1`, then
`C_Q(ρ, σ) ≤ ‖ρ - σ‖_1`. -/
theorem quantumChernoffDist_le_traceNorm {ρ σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (h1 : (ρ - σ).traceNorm ≤ 1) :
    quantumChernoffDist ρ σ ≤ ENNReal.ofReal (ρ - σ).traceNorm := by
  have htd : traceDistance ρ σ = (ρ - σ).traceNorm / 2 := rfl
  have hpos : 0 < 1 - traceDistance ρ σ := by rw [htd]; linarith
  refine (quantumChernoffDist_le_negLog_one_sub_traceDistance hρ hσ).trans ?_
  rw [negLogENNReal_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  have hlog : (1 - traceDistance ρ σ)⁻¹ - 1 ≥ -Real.log (1 - traceDistance ρ σ) := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hle
    exact hle
  have halg : (1 - traceDistance ρ σ)⁻¹ - 1 ≤ (ρ - σ).traceNorm := by
    rw [htd]
    have hden : 0 < 2 - (ρ - σ).traceNorm := by linarith
    have h2 : (1 - (ρ - σ).traceNorm / 2)⁻¹ - 1 =
        (ρ - σ).traceNorm / (2 - (ρ - σ).traceNorm) := by
      field_simp; ring
    rw [h2, div_le_iff₀ hden]
    have hnn := Matrix.traceNorm_nonneg (ρ - σ)
    nlinarith
  linarith

/-! ### Exact pure-state trace distance -/

/-- Exact trace distance between two normalized pure states:
`T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ|φ⟩|^2)`. -/
theorem traceDistance_pureState {ψ φ : EuclideanSpace ℂ κ}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) =
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  let A : Matrix κ κ ℂ := pureState ψ - pureState φ
  let z : ℂ := inner ℂ ψ φ
  have hnorm_le : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have h1sub : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let c : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1sub
  have hψψ : pureState ψ * pureState ψ = pureState ψ :=
    pureState_mul_self_of_norm_eq_one ψ hψ
  have hφφ : pureState φ * pureState φ = pureState φ :=
    pureState_mul_self_of_norm_eq_one φ hφ
  have hψφ_mul : pureState ψ * pureState φ = z • vecMulVec ψ.ofLp (star φ.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, z, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hφψ_mul : pureState φ * pureState ψ = star z • vecMulVec φ.ofLp (star ψ.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, z, PiLp.inner_apply, RCLike.inner_apply,
      Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hψφψ : pureState ψ * pureState φ * pureState ψ = ((‖z‖ ^ 2 : ℝ) : ℂ) • pureState ψ := by
    rw [hψφ_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, pureState_apply,
      Pi.star_apply, smul_eq_mul]
    have hdot : ∑ k, star (φ.ofLp k) * ψ.ofLp k = star z := by
      simp only [z, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      ∑ k, z * (ψ.ofLp i * star (φ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp j)) =
          z * (∑ k, star (φ.ofLp k) * ψ.ofLp k) * (ψ.ofLp i * star (ψ.ofLp j)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = z * star z * (ψ.ofLp i * star (ψ.ofLp j)) := by rw [hdot]
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (ψ.ofLp i * star (ψ.ofLp j)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hφψφ : pureState φ * pureState ψ * pureState φ = ((‖z‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
    rw [hφψ_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, pureState_apply,
      Pi.star_apply, smul_eq_mul]
    have hdot : ∑ k, star (ψ.ofLp k) * φ.ofLp k = z := by
      simp only [z, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    calc
      ∑ k, star z * (φ.ofLp i * star (ψ.ofLp k)) * (φ.ofLp k * star (φ.ofLp j)) =
          star z * (∑ k, star (ψ.ofLp k) * φ.ofLp k) * (φ.ofLp i * star (φ.ofLp j)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = star z * z * (φ.ofLp i * star (φ.ofLp j)) := by rw [hdot]
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (φ.ofLp i * star (φ.ofLp j)) := by
        rw [mul_comm (star z) z, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
  have hA2 : A * A = pureState ψ + pureState φ -
      pureState ψ * pureState φ - pureState φ * pureState ψ := by
    simp only [A, Matrix.sub_mul, Matrix.mul_sub, hψψ, hφφ]
    abel
  have hA3 : A * A * A = ((c ^ 2 : ℝ) : ℂ) • A := by
    rw [hA2]
    have h1 : (pureState ψ + pureState φ - pureState ψ * pureState φ - pureState φ * pureState ψ) *
        (pureState ψ - pureState φ) =
        pureState ψ * pureState ψ - pureState ψ * pureState φ +
        pureState φ * pureState ψ - pureState φ * pureState φ -
        (pureState ψ * pureState φ * pureState ψ - pureState ψ * pureState φ * pureState φ) -
        (pureState φ * pureState ψ * pureState ψ - pureState φ * pureState ψ * pureState φ) := by
      noncomm_ring
    change _ * (pureState ψ - pureState φ) = _
    rw [h1, hψψ, hφφ, hψφψ, hφψφ,
      Matrix.mul_assoc (pureState ψ) (pureState φ) (pureState φ), hφφ,
      Matrix.mul_assoc (pureState φ) (pureState ψ) (pureState ψ), hψψ, hc_sq]
    ext i j
    simp [A, Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  have hAtr : (A * A).trace.re = 2 * c ^ 2 := by
    have htr_ψφ : (pureState ψ * pureState φ).trace = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hψφ_mul, trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
      have hdot : ψ.ofLp ⬝ᵥ star φ.ofLp = star z := by
        simp only [dotProduct, Pi.star_apply, z, PiLp.inner_apply, RCLike.inner_apply,
          Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hdot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have htr_φψ : (pureState φ * pureState ψ).trace = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm, htr_ψφ]
    rw [hA2, trace_sub, trace_sub, trace_add, trace_pureState, trace_pureState, hψ, hφ,
      htr_ψφ, htr_φψ, hc_sq]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, one_pow]
    ring
  have hAh : Aᴴ = A :=
    ((posSemidef_pureState ψ).isHermitian.sub (posSemidef_pureState φ).isHermitian).eq
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hAA0 : (Aᴴ * A).trace = 0 := by
      have hpsd := posSemidef_conjTranspose_mul_self A
      rw [hAh] at hpsd ⊢
      exact Complex.ext (by rw [hAtr, ← hc0]; norm_num)
        (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
    have hA0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hAA0
    rw [traceDistance, show pureState ψ - pureState φ = A from rfl, hA0,
      Matrix.traceNorm_zero, zero_div]
    exact hc0
  · have hAA_psd : (A * A).PosSemidef := by
      simpa [hAh] using posSemidef_conjTranspose_mul_self A
    have hsqrt : CFC.sqrt (Aᴴ * A) = c⁻¹ • (A * A) := by
      apply CFC.sqrt_unique
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAh, ← Matrix.mul_assoc (A * A) A A, hA3,
          Matrix.smul_mul]
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        field_simp
      · exact (hAA_psd.smul (inv_nonneg.mpr hc_pos.le)).nonneg
    rw [traceDistance, Matrix.traceNorm, hsqrt, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      hAtr]
    have hfin : c⁻¹ * (2 * c ^ 2) / 2 = c := by field_simp
    exact hfin

end QuantumChernoff

end Papers.arxiv_2607_07572
