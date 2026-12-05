module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e
   feedback systems", arXiv:2609.14336v1, https://arxiv.org/abs/2609.14336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14336.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Amplitude Bounds for Periodic Fixed-Points and Relay Feedback Systems

This module formalizes Section V.B (`\label{sec:main}`, subsection on amplitude bounds) of Tong,
Grussler, and Chong, *Periodic fixed-points and their algebraic characteristics in discrete-time
Lur'e feedback systems* (`arXiv:2609.14336v1`), together with the relay nonlinearity API, the
continuous completion of the relay characteristic, the rational periodic orbits in Example 1, and
concrete counterexample witnesses for the three statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- Theorem 2 (`\label{thm:amplitude_bound}`, `\eqref{eq:bound_psi}`):
  `linftyNorm_le_l1Norm_mul_rangeBound`, `linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound`.
- Relay nonlinearity API & continuous completion (`\label{fig:gamma_rel}`):
  `relayFn_isPassive`, `relayFn_odd`, `relayFn_hasBoundedRange`, `relayFn_rangeBound_eq_one`,
  `relayFn_comp_linftyNorm_eq_one_of_matrixLureFixedPoint`,
  `continuousCompletion_relayFn_subset`, `continuousCompletion_relayFn`.
- Repaired Corollary 1 (`\label{cor:amplitude_bound_rfs}`, `\eqref{eq:bound_for_RFS}`):
  `rfs_amplitude_upper_bounds`, `rfs_amplitude_bounds_of_full_rank`.
- Example 1 (`\begin{exm}`, `\label{tab:osci_bounds}`, `\label{fig:five_osci}`):
  `example1_system3_equilibrium`, `example1_system5_period2`, `example1_system2_period4`.
- Counterexample witnesses (`README.md#formalization-notes`):
  `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2609.14336v1`):
- Section II.C (Figure 2, lines 149–185): `relayFn_isPassive`, `relayFn_odd`,
  `continuousCompletion_relayFn_subset`, `continuousCompletion_relayFn`.
- Section V.B (Theorem 2, Equation (23), lines 451–464 & 733–746):
  `linftyNorm_le_l1Norm_mul_rangeBound`, `linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound`.
- Section V.B (Corollary 1, Equation (24), lines 469–479 & 750–753):
  `relayFn_hasBoundedRange`, `relayFn_rangeBound_eq_one`,
  `relayFn_comp_linftyNorm_eq_one_of_matrixLureFixedPoint`,
  `rfs_amplitude_upper_bounds`, `rfs_amplitude_bounds_of_full_rank`.
- Section V.B (Example 1, Table I, Figure 4, lines 488–609):
  `example1_system3_equilibrium`, `example1_system5_period2`, `example1_system2_period4`.
- Section V.A & Appendix (Lemma 1, Theorem 1, Corollary 1, lines 403–426, 469–479, 681–728,
  750–753): `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for detailed discussion of:
1. Missing square on `σ₁(H)` and `σ_r(H)` in Lemma 1 (Equation (20)), witnessed by
   `erratum1_counterexample`.
2. Disconnectedness at the origin in Theorem 1, Part 2 (Equation (22)) for general passive
   nonlinearities, witnessed by `erratum2_counterexample`, together with the behavior of
   `continuousCompletion (relayFn χ₀)` in `ℝ²` (`continuousCompletion_relayFn`).
3. Omission of the kernel component `u_ker` in the lower bound of Corollary 1 (Equation (24))
   when `rank(H) < P`, witnessed by `erratum3_counterexample` and repaired in
   `rfs_amplitude_bounds_of_full_rank`.
-/

public section

namespace Papers.arxiv_2609_14336

local instance instStarOrderedRingReal : StarOrderedRing ℝ := RCLike.toStarOrderedRing

/-! ### Auxiliary Norm, Circulant, and Euclidean Embedding Lemmas -/

private lemma rangeBound_nonneg {ψ : ℝ → ℝ} (hψ : HasBoundedRange ψ) :
    0 ≤ rangeBound ψ :=
  (abs_nonneg (ψ 0)).trans (abs_apply_le_rangeBound hψ 0)

private lemma realVecLinftyNorm_mulVec_circulant_le {P : ℕ} (g w : Fin P → ℝ) :
    realVecLinftyNorm ((Matrix.circulant g).mulVec w) ≤
      realVecL1Norm g * realVecLinftyNorm w := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp [realVecLinftyNorm_def]
  have : NeZero P := ⟨Nat.ne_of_gt hP⟩
  rw [realVecLinftyNorm_le_iff _ (mul_nonneg (realVecL1Norm_nonneg g) (realVecLinftyNorm_nonneg w))]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  have hsum :
      |∑ j : Fin P, g (i - j) * w j| ≤ ∑ j : Fin P, |g (i - j)| * realVecLinftyNorm w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_realVecLinftyNorm w j) (abs_nonneg _)
  have hreindex : (∑ j : Fin P, |g (i - j)|) = realVecL1Norm g := by
    rw [realVecL1Norm_def]
    exact Equiv.sum_comp (Equiv.subLeft i) (fun k : Fin P ↦ |g k|)
  calc |∑ j : Fin P, g (i - j) * w j|
      ≤ ∑ j : Fin P, |g (i - j)| * realVecLinftyNorm w := hsum
    _ = (∑ j : Fin P, |g (i - j)|) * realVecLinftyNorm w := (Finset.sum_mul _ _ _).symm
    _ = realVecL1Norm g * realVecLinftyNorm w := by rw [hreindex]

private noncomputable def toComplexEuclidean {P : ℕ} (v : Fin P → ℝ) :
    EuclideanSpace ℂ (Fin P) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℂ))

private lemma norm_toComplexEuclidean {P : ℕ} (v : Fin P → ℝ) :
    ‖toComplexEuclidean v‖ = realVecL2Norm v := by
  rw [EuclideanSpace.norm_eq, realVecL2Norm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toComplexEuclidean, Complex.norm_real, Real.norm_eq_abs]

private lemma toEuclideanLin_apply_ofLp {P : ℕ}
    (M : Matrix (Fin P) (Fin P) ℂ) (x : EuclideanSpace ℂ (Fin P)) (i : Fin P) :
    (M.toEuclideanLin x).ofLp i = (M.mulVec x.ofLp) i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma toEuclideanLin_map_ofReal_toComplexEuclidean {P : ℕ}
    (H : Matrix (Fin P) (Fin P) ℝ) (v : Fin P → ℝ) :
    (H.map Complex.ofReal).toEuclideanLin (toComplexEuclidean v) =
      toComplexEuclidean (H.mulVec v) := by
  ext i
  rw [toEuclideanLin_apply_ofLp]
  simp [toComplexEuclidean, Matrix.mulVec, dotProduct]

private lemma abs_le_realVecL2Norm {P : ℕ} (v : Fin P → ℝ) (i : Fin P) :
    |v i| ≤ realVecL2Norm v := by
  rw [realVecL2Norm_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j : Fin P ↦ (v j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma realVecLinftyNorm_le_realVecL2Norm {P : ℕ} (v : Fin P → ℝ) :
    realVecLinftyNorm v ≤ realVecL2Norm v := by
  rw [realVecLinftyNorm_le_iff _ (realVecL2Norm_nonneg v)]
  exact abs_le_realVecL2Norm v

private lemma realVecL2Norm_le_sqrt_mul_realVecLinftyNorm {P : ℕ} (v : Fin P → ℝ) :
    realVecL2Norm v ≤ Real.sqrt P * realVecLinftyNorm v := by
  rw [realVecL2Norm_def]
  have hsum : ∑ i : Fin P, (v i) ^ 2 ≤ (P : ℝ) * (realVecLinftyNorm v) ^ 2 := by
    calc ∑ i : Fin P, (v i) ^ 2
        ≤ ∑ _i : Fin P, (realVecLinftyNorm v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            nlinarith [abs_nonneg (v i), abs_le_realVecLinftyNorm v i, sq_abs (v i)]
      _ = (P : ℝ) * (realVecLinftyNorm v) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin P, (v i) ^ 2)
      ≤ Real.sqrt ((P : ℝ) * (realVecLinftyNorm v) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt P * Real.sqrt ((realVecLinftyNorm v) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg P) _
    _ = Real.sqrt P * realVecLinftyNorm v := by
          rw [Real.sqrt_sq (realVecLinftyNorm_nonneg v)]

private lemma spanIndices_univ_eq_top {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) :
    b.spanIndices Set.univ = ⊤ := by
  rw [b.spanIndices_eq_span, Set.image_univ]
  exact b.toBasis.span_eq

private lemma norm_toEuclideanLin_le_maxSingularValue {P : ℕ}
    (M : Matrix (Fin P) (Fin P) ℂ) (x : EuclideanSpace ℂ (Fin P)) :
    ‖M.toEuclideanLin x‖ ≤ maxSingularValue M * ‖x‖ := by
  have hx : x ∈ M.toEuclideanLin.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    have huniv :
        {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin P))) | 0 ≤ (i : ℕ)} = Set.univ := by
      ext i
      simp
    rw [huniv, spanIndices_univ_eq_top]
    exact Submodule.mem_top
  simpa only [maxSingularValue_def, singularValueAt_def] using
    M.toEuclideanLin.norm_apply_le_singularValues_mul_norm hx

private lemma minPosSingularValue_mul_norm_le_toEuclideanLin {P : ℕ} (hP : 0 < P)
    {M : Matrix (Fin P) (Fin P) ℂ} (hrank : M.rank = P) (x : EuclideanSpace ℂ (Fin P)) :
    minPosSingularValue M * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := by
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin P)) = P := by
    simp
  have hx : x ∈ M.toEuclideanLin.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ P - 1} := by
    have huniv :
        {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin P))) | (i : ℕ) ≤ P - 1} = Set.univ := by
      ext i
      have hi : (i : ℕ) < P := by simpa [hfinrank] using i.isLt
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [huniv, spanIndices_univ_eq_top]
    exact Submodule.mem_top
  have hle := M.toEuclideanLin.singularValues_mul_norm_le_norm_apply hx
  rwa [minPosSingularValue_def, singularValueAt_def, hrank]

private lemma minPosSingularValue_pos_of_rank_eq {P : ℕ} (hP : 0 < P)
    {M : Matrix (Fin P) (Fin P) ℂ} (hrank : M.rank = P) :
    0 < minPosSingularValue M := by
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin P)) = P := by simp
  have hinj : Function.Injective M.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot]
    have hsum := M.toEuclideanLin.finrank_range_add_finrank_ker
    have hrange : Module.finrank ℂ (LinearMap.range M.toEuclideanLin) = P := by
      rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    rw [hrange, hfinrank] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  rw [minPosSingularValue_def, singularValueAt_def, hrank]
  exact (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos M.toEuclideanLin).mp
    hinj (P - 1) (by omega)

private lemma circulant_isUnit_of_rank_eq {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} (hrank : H.rank = P) :
    IsUnit H := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← H.rank_eq_card_iff_mulVec_injective,
    Fintype.card_fin]
  exact hrank

private lemma map_ofReal_isUnit_of_isUnit {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} (hH : IsUnit H) :
    IsUnit (H.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hH ⊢
  have hdet : (H.map Complex.ofReal).det = (H.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom H).symm
  rw [hdet]
  exact IsUnit.map Complex.ofRealHom hH

private lemma circulant_pinv_eq_circulant {P : ℕ} [NeZero P]
    {g : Fin P → ℝ} (hrank : (Matrix.circulant g).rank = P) :
    (Matrix.circulant g).pinv =
      Matrix.circulant (fun i ↦ (Matrix.circulant g).pinv i 0) := by
  rcases eq_or_ne P 1 with rfl | hP1
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.circulant_apply]
  let H : Matrix (Fin P) (Fin P) ℝ := Matrix.circulant g
  have hH : IsUnit H := circulant_isUnit_of_rank_eq hrank
  rw [Matrix.IsUnit.pinv_eq_inv hH]
  let S : Matrix (Fin P) (Fin P) ℝ := Matrix.circulant (Pi.single (1 : Fin P) (1 : ℝ))
  have hHS : H * S = S * H := Matrix.Fin.circulant_mul_comm _ _
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hinvS : H⁻¹ * S = S * H⁻¹ := by
    calc H⁻¹ * S = H⁻¹ * (S * (H * H⁻¹)) := by rw [H.mul_nonsing_inv hdet, Matrix.mul_one]
      _ = H⁻¹ * ((S * H) * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * ((H * S) * H⁻¹) := by rw [hHS]
      _ = (H⁻¹ * H) * S * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * H⁻¹ := by rw [H.nonsing_inv_mul hdet, Matrix.one_mul]
  have hshift : ∀ i j : Fin P, H⁻¹ (i - 1) j = H⁻¹ i (j + 1) := by
    intro i j
    have hij := congrFun (congrFun hinvS i) j
    have hLHS : (H⁻¹ * S) i j = H⁻¹ i (j + 1) := by
      simp only [S, Matrix.mul_apply, Matrix.circulant_apply]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro k _ hk
        have hne1 : k - j ≠ 1 := by
          intro h
          apply hk
          rw [sub_eq_iff_eq_add, add_comm] at h
          exact h
        simp [Pi.single_eq_of_ne hne1]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hRHS : (S * H⁻¹) i j = H⁻¹ (i - 1) j := by
      simp only [S, Matrix.mul_apply, Matrix.circulant_apply]
      rw [Finset.sum_eq_single (i - 1)]
      · simp
      · intro k _ hk
        have hne1 : i - k ≠ 1 := by
          intro h
          apply hk
          rw [sub_eq_iff_eq_add, add_comm] at h
          simp [h]
        simp [Pi.single_eq_of_ne hne1]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hLHS, hRHS] at hij
    exact hij.symm
  have hshiftNat :
      ∀ (k : ℕ) (i j : Fin P), H⁻¹ (i - Fin.ofNat P k) j = H⁻¹ i (j + Fin.ofNat P k) := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      have hcast : Fin.ofNat P (k + 1) = Fin.ofNat P k + 1 := by
        ext
        simp [Fin.val_add, Nat.add_mod]
      rw [hcast, ← sub_sub, hshift, ih, add_assoc, add_comm (1 : Fin P)]
  ext i j
  rw [Matrix.circulant_apply]
  have hval := hshiftNat j.val i 0
  have hjcast : Fin.ofNat P j.val = j := Fin.ofNat_val_eq_self j
  rw [hjcast, zero_add] at hval
  exact hval.symm

/-! ### Theorem 2: Amplitude Upper Bounds for Bounded Nonlinearities -/

/-- **Theorem 2 (`\label{thm:amplitude_bound}`, first bound `\eqref{eq:bound_psi}`)**:
If `v : Fin P → ℝ` solves the circulant Lur'e fixed-point equation
`v = -H_{ḡ^P} ψ(v)` where `ψ` has bounded range `B(ψ) = rangeBound ψ`, then
`‖v‖_∞ ≤ ‖ḡ^P‖₁ · B(ψ)`. -/
theorem linftyNorm_le_l1Norm_mul_rangeBound {P : ℕ} (_hP : 0 < P) (gbar : Fin P → ℝ)
    {ψ : ℝ → ℝ} (hψ : HasBoundedRange ψ) {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    realVecLinftyNorm v ≤ realVecL1Norm gbar * rangeBound ψ := by
  have hcomp : realVecLinftyNorm (ψ ∘ v) ≤ rangeBound ψ := by
    rw [realVecLinftyNorm_le_iff _ (rangeBound_nonneg hψ)]
    intro i
    exact abs_apply_le_rangeBound hψ (v i)
  calc realVecLinftyNorm v
      = realVecLinftyNorm (-((Matrix.circulant gbar).mulVec (ψ ∘ v))) := by rw [← hv]
    _ = realVecLinftyNorm ((Matrix.circulant gbar).mulVec (ψ ∘ v)) := by
          simp [realVecLinftyNorm_def]
    _ ≤ realVecL1Norm gbar * realVecLinftyNorm (ψ ∘ v) :=
          realVecLinftyNorm_mulVec_circulant_le gbar (ψ ∘ v)
    _ ≤ realVecL1Norm gbar * rangeBound ψ :=
          mul_le_mul_of_nonneg_left hcomp (realVecL1Norm_nonneg gbar)

/-- **Theorem 2 (`\label{thm:amplitude_bound}`, spectral bound)**:
Under the hypotheses of `linftyNorm_le_l1Norm_mul_rangeBound`,
`‖v‖_∞ ≤ √P · σ₁(H_{ḡ^P}) · B(ψ)`. -/
theorem linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound {P : ℕ} (_hP : 0 < P)
    (gbar : Fin P → ℝ) {ψ : ℝ → ℝ} (hψ : HasBoundedRange ψ) {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    realVecLinftyNorm v ≤
      Real.sqrt P * maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal) *
        rangeBound ψ := by
  let HC := (Matrix.circulant gbar).map Complex.ofReal
  have hcomp_inf : realVecLinftyNorm (ψ ∘ v) ≤ rangeBound ψ := by
    rw [realVecLinftyNorm_le_iff _ (rangeBound_nonneg hψ)]
    intro i
    exact abs_apply_le_rangeBound hψ (v i)
  have hcomp_l2 : realVecL2Norm (ψ ∘ v) ≤ Real.sqrt P * rangeBound ψ :=
    (realVecL2Norm_le_sqrt_mul_realVecLinftyNorm (ψ ∘ v)).trans
      (mul_le_mul_of_nonneg_left hcomp_inf (Real.sqrt_nonneg P))
  have hv_l2 : realVecL2Norm v ≤ maxSingularValue HC * realVecL2Norm (ψ ∘ v) := by
    have heq : toComplexEuclidean v = -(HC.toEuclideanLin (toComplexEuclidean (ψ ∘ v))) := by
      rw [toEuclideanLin_map_ofReal_toComplexEuclidean]
      ext i
      have hvi := congrFun hv i
      simp [toComplexEuclidean, hvi]
    calc realVecL2Norm v = ‖toComplexEuclidean v‖ := (norm_toComplexEuclidean v).symm
      _ = ‖HC.toEuclideanLin (toComplexEuclidean (ψ ∘ v))‖ := by rw [heq, norm_neg]
      _ ≤ maxSingularValue HC * ‖toComplexEuclidean (ψ ∘ v)‖ :=
            norm_toEuclideanLin_le_maxSingularValue HC _
      _ = maxSingularValue HC * realVecL2Norm (ψ ∘ v) := by
            rw [norm_toComplexEuclidean]
  calc realVecLinftyNorm v ≤ realVecL2Norm v := realVecLinftyNorm_le_realVecL2Norm v
    _ ≤ maxSingularValue HC * realVecL2Norm (ψ ∘ v) := hv_l2
    _ ≤ maxSingularValue HC * (Real.sqrt P * rangeBound ψ) :=
          mul_le_mul_of_nonneg_left hcomp_l2 (singularValueAt_nonneg HC 0)
    _ = Real.sqrt P * maxSingularValue HC * rangeBound ψ := by ring

/-! ### Relay Nonlinearity API and Continuous Completion -/

/-- The symmetric dead-zone relay `relayFn χ₀` with `χ₀ ≥ 0` is passive (`relayFn χ₀ x * x ≥ 0`). -/
theorem relayFn_isPassive {χ₀ : ℝ} (hχ : 0 ≤ χ₀) : IsPassive (relayFn χ₀) := by
  intro x
  rw [relayFn_def]
  split_ifs with h1 h2
  · nlinarith
  · nlinarith
  · simp

/-- The symmetric dead-zone relay `relayFn χ₀` with `χ₀ ≥ 0` is an odd function. -/
theorem relayFn_odd {χ₀ : ℝ} (hχ : 0 ≤ χ₀) (u : ℝ) : relayFn χ₀ (-u) = -relayFn χ₀ u := by
  rw [relayFn_def, relayFn_def]
  split_ifs <;> linarith

private lemma abs_relayFn_le_one (χ₀ u : ℝ) : |relayFn χ₀ u| ≤ 1 := by
  rw [relayFn_def]
  split_ifs <;> norm_num

/-- For every `χ₀ : ℝ`, `relayFn χ₀` has bounded range (`|relayFn χ₀ u| ≤ 1`). -/
theorem relayFn_hasBoundedRange (χ₀ : ℝ) : HasBoundedRange (relayFn χ₀) :=
  ⟨1, by rintro _ ⟨u, rfl⟩; exact abs_relayFn_le_one χ₀ u⟩

/-- For `χ₀ ≥ 0`, the supremum range bound of `relayFn χ₀` equals `1`. -/
theorem relayFn_rangeBound_eq_one {χ₀ : ℝ} (hχ : 0 ≤ χ₀) : rangeBound (relayFn χ₀) = 1 := by
  apply le_antisymm
  · rw [rangeBound_def]
    refine csSup_le ⟨|relayFn χ₀ 0|, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact abs_relayFn_le_one χ₀ u
  · have h1 : relayFn χ₀ (χ₀ + 1) = 1 := relayFn_of_gt (by linarith) hχ
    calc (1 : ℝ) = |relayFn χ₀ (χ₀ + 1)| := by rw [h1, abs_one]
      _ ≤ rangeBound (relayFn χ₀) :=
            abs_apply_le_rangeBound (relayFn_hasBoundedRange χ₀) (χ₀ + 1)

/-- At any nontrivial periodic fixed-point `v ≠ 0` of a circulant relay feedback system with
`χ₀ ≥ 0`, the relay output `relayFn χ₀ ∘ v` achieves `‖relayFn χ₀ ∘ v‖_∞ = 1`. -/
theorem relayFn_comp_linftyNorm_eq_one_of_matrixLureFixedPoint {P : ℕ} (_hP : 0 < P)
    (gbar : Fin P → ℝ) {χ₀ : ℝ} (_hχ : 0 ≤ χ₀) {v : Fin P → ℝ} (hv0 : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) (relayFn χ₀) v) :
    realVecLinftyNorm (relayFn χ₀ ∘ v) = 1 := by
  apply le_antisymm
  · rw [realVecLinftyNorm_le_iff _ zero_le_one]
    intro i
    exact abs_relayFn_le_one χ₀ (v i)
  · by_cases hzero : ∀ i : Fin P, relayFn χ₀ (v i) = 0
    · exfalso
      apply hv0
      have hw : (relayFn χ₀ ∘ v) = 0 := funext hzero
      rw [hv, hw, Matrix.mulVec_zero, neg_zero]
    · push Not at hzero
      obtain ⟨i, hi⟩ := hzero
      have habs : |relayFn χ₀ (v i)| = 1 := by
        rw [relayFn_def] at hi ⊢
        split_ifs at hi ⊢ <;> simp_all
      calc (1 : ℝ) = |(relayFn χ₀ ∘ v) i| := habs.symm
        _ ≤ realVecLinftyNorm (relayFn χ₀ ∘ v) := abs_le_realVecLinftyNorm _ i

/-- The continuous completion `continuousCompletion (relayFn χ₀)` is contained in the 5-piece
connected closed curve (`\label{fig:gamma_rel}`) obtained by adjoining the vertical jump segments
`{-χ₀} × [-1, 0]` and `{χ₀} × [0, 1]` to the graph of `relayFn χ₀`. -/
theorem continuousCompletion_relayFn_subset {χ₀ : ℝ} (hχ : 0 ≤ χ₀) :
    continuousCompletion (relayFn χ₀) ⊆
      ((Set.Iic (-χ₀)) ×ˢ ({-1} : Set ℝ)) ∪
        (({-χ₀} : Set ℝ) ×ˢ Set.Icc (-1) 0) ∪
        (Set.Icc (-χ₀) χ₀ ×ˢ ({0} : Set ℝ)) ∪
        (({χ₀} : Set ℝ) ×ˢ Set.Icc 0 1) ∪
        (Set.Ici χ₀ ×ˢ ({1} : Set ℝ)) := by
  let S₁ : Set (ℝ × ℝ) := Set.Iic (-χ₀) ×ˢ ({-1} : Set ℝ)
  let S₂ : Set (ℝ × ℝ) := ({-χ₀} : Set ℝ) ×ˢ Set.Icc (-1) 0
  let S₃ : Set (ℝ × ℝ) := Set.Icc (-χ₀) χ₀ ×ˢ ({0} : Set ℝ)
  let S₄ : Set (ℝ × ℝ) := ({χ₀} : Set ℝ) ×ˢ Set.Icc 0 1
  let S₅ : Set (ℝ × ℝ) := Set.Ici χ₀ ×ˢ ({1} : Set ℝ)
  refine continuousCompletion_subset_of_isClosed_isConnected ?_ ?_ ?_
  · exact ((((isClosed_Iic.prod isClosed_singleton).union
      (isClosed_singleton.prod isClosed_Icc)).union
      (isClosed_Icc.prod isClosed_singleton)).union
      (isClosed_singleton.prod isClosed_Icc)).union
      (isClosed_Ici.prod isClosed_singleton)
  · have hc₁ : IsConnected S₁ :=
      ⟨⟨(-χ₀, -1), ⟨le_rfl, rfl⟩⟩,
        ((convex_Iic (-χ₀)).prod (convex_singleton (-1))).isPreconnected⟩
    have hc₂ : IsConnected S₂ :=
      ⟨⟨(-χ₀, -1), ⟨rfl, by norm_num⟩⟩,
        ((convex_singleton (-χ₀)).prod (convex_Icc (-1) 0)).isPreconnected⟩
    have hc₃ : IsConnected S₃ :=
      ⟨⟨(-χ₀, 0), ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩,
        ((convex_Icc (-χ₀) χ₀).prod (convex_singleton 0)).isPreconnected⟩
    have hc₄ : IsConnected S₄ :=
      ⟨⟨(χ₀, 0), ⟨rfl, by norm_num⟩⟩,
        ((convex_singleton χ₀).prod (convex_Icc 0 1)).isPreconnected⟩
    have hc₅ : IsConnected S₅ :=
      ⟨⟨(χ₀, 1), ⟨le_rfl, rfl⟩⟩, ((convex_Ici χ₀).prod (convex_singleton 1)).isPreconnected⟩
    have h12 : (S₁ ∩ S₂).Nonempty := ⟨(-χ₀, -1), ⟨le_rfl, rfl⟩, ⟨rfl, by norm_num⟩⟩
    have h123 : ((S₁ ∪ S₂) ∩ S₃).Nonempty :=
      ⟨(-χ₀, 0), Or.inr ⟨rfl, by norm_num⟩, ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩
    have h1234 : ((S₁ ∪ S₂ ∪ S₃) ∩ S₄).Nonempty :=
      ⟨(χ₀, 0), Or.inr ⟨⟨by linarith, le_rfl⟩, rfl⟩, ⟨rfl, by norm_num⟩⟩
    have h12345 : ((S₁ ∪ S₂ ∪ S₃ ∪ S₄) ∩ S₅).Nonempty :=
      ⟨(χ₀, 1), Or.inr ⟨rfl, by norm_num⟩, ⟨le_rfl, rfl⟩⟩
    exact IsConnected.union h12345
      (IsConnected.union h1234 (IsConnected.union h123 (IsConnected.union h12 hc₁ hc₂) hc₃) hc₄) hc₅
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [relayFn_def]
    split_ifs with h1 h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨le_of_lt h1, rfl⟩)))
    · exact Or.inr ⟨le_of_lt h2, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩))

/-- In `ℝ × ℝ`, the intersection `continuousCompletion (relayFn χ₀)` of all closed connected
supersets of the graph of `relayFn χ₀` coincides with the 3-piece closure of its graph
`((-∞, -χ₀] × {-1}) ∪ ([-χ₀, χ₀] × {0}) ∪ ([χ₀, ∞) × {1})`, because closed connected subsets
of `ℝ²` containing the graph can bypass the jump discontinuities at `x = ±χ₀` via upper and
lower detour arcs in the second coordinate. -/
theorem continuousCompletion_relayFn {χ₀ : ℝ} (hχ : 0 ≤ χ₀) :
    continuousCompletion (relayFn χ₀) =
      ((Set.Iic (-χ₀)) ×ˢ ({-1} : Set ℝ)) ∪
        (Set.Icc (-χ₀) χ₀ ×ˢ ({0} : Set ℝ)) ∪
        (Set.Ici χ₀ ×ˢ ({1} : Set ℝ)) := by
  let G₁ : Set (ℝ × ℝ) := Set.Iic (-χ₀) ×ˢ ({-1} : Set ℝ)
  let G₂ : Set (ℝ × ℝ) := Set.Icc (-χ₀) χ₀ ×ˢ ({0} : Set ℝ)
  let G₃ : Set (ℝ × ℝ) := Set.Ici χ₀ ×ˢ ({1} : Set ℝ)
  apply le_antisymm
  · let a : ℝ := χ₀ + 1
    let U₁ : Set (ℝ × ℝ) := ({-a} : Set ℝ) ×ˢ Set.Icc (-1) 2
    let U₂ : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ ({2} : Set ℝ)
    let U₃ : Set (ℝ × ℝ) := ({a} : Set ℝ) ×ˢ Set.Icc 1 2
    let J₄ : Set (ℝ × ℝ) := ({χ₀} : Set ℝ) ×ˢ Set.Icc 0 1
    let L₁ : Set (ℝ × ℝ) := ({-a} : Set ℝ) ×ˢ Set.Icc (-2) (-1)
    let L₂ : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ ({-2} : Set ℝ)
    let L₃ : Set (ℝ × ℝ) := ({a} : Set ℝ) ×ˢ Set.Icc (-2) 1
    let J₂ : Set (ℝ × ℝ) := ({-χ₀} : Set ℝ) ×ˢ Set.Icc (-1) 0
    let B₁ : Set (ℝ × ℝ) := G₁ ∪ U₁ ∪ U₂ ∪ U₃ ∪ G₃ ∪ J₄ ∪ G₂
    let B₂ : Set (ℝ × ℝ) := G₁ ∪ J₂ ∪ G₂ ∪ L₁ ∪ L₂ ∪ L₃ ∪ G₃
    have ha_bounds : -a ≤ a ∧ -a ≤ -χ₀ ∧ χ₀ ≤ a := by
      dsimp [a]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hB₁ : continuousCompletion (relayFn χ₀) ⊆ B₁ := by
      refine continuousCompletion_subset_of_isClosed_isConnected ?_ ?_ ?_
      · exact ((((((isClosed_Iic.prod isClosed_singleton).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Icc.prod isClosed_singleton)).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Ici.prod isClosed_singleton)).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Icc.prod isClosed_singleton)
      · have hG₁ : IsConnected G₁ :=
          ⟨⟨(-χ₀, -1), ⟨le_rfl, rfl⟩⟩,
            ((convex_Iic (-χ₀)).prod (convex_singleton (-1))).isPreconnected⟩
        have hU₁ : IsConnected U₁ :=
          ⟨⟨(-a, -1), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton (-a)).prod (convex_Icc (-1) 2)).isPreconnected⟩
        have hU₂ : IsConnected U₂ :=
          ⟨⟨(-a, 2), ⟨⟨le_rfl, ha_bounds.1⟩, rfl⟩⟩,
            ((convex_Icc (-a) a).prod (convex_singleton 2)).isPreconnected⟩
        have hU₃ : IsConnected U₃ :=
          ⟨⟨(a, 1), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton a).prod (convex_Icc 1 2)).isPreconnected⟩
        have hG₃ : IsConnected G₃ :=
          ⟨⟨(χ₀, 1), ⟨le_rfl, rfl⟩⟩, ((convex_Ici χ₀).prod (convex_singleton 1)).isPreconnected⟩
        have hJ₄ : IsConnected J₄ :=
          ⟨⟨(χ₀, 0), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton χ₀).prod (convex_Icc 0 1)).isPreconnected⟩
        have hG₂ : IsConnected G₂ :=
          ⟨⟨(χ₀, 0), ⟨⟨by linarith, le_rfl⟩, rfl⟩⟩,
            ((convex_Icc (-χ₀) χ₀).prod (convex_singleton 0)).isPreconnected⟩
        have i₁ : (G₁ ∩ U₁).Nonempty := ⟨(-a, -1), ⟨ha_bounds.2.1, rfl⟩, ⟨rfl, by norm_num⟩⟩
        have i₂ : ((G₁ ∪ U₁) ∩ U₂).Nonempty :=
          ⟨(-a, 2), Or.inr ⟨rfl, by norm_num⟩, ⟨⟨le_rfl, ha_bounds.1⟩, rfl⟩⟩
        have i₃ : ((G₁ ∪ U₁ ∪ U₂) ∩ U₃).Nonempty :=
          ⟨(a, 2), Or.inr ⟨⟨ha_bounds.1, le_rfl⟩, rfl⟩, ⟨rfl, by norm_num⟩⟩
        have i₄ : ((G₁ ∪ U₁ ∪ U₂ ∪ U₃) ∩ G₃).Nonempty :=
          ⟨(a, 1), Or.inr ⟨rfl, by norm_num⟩, ⟨ha_bounds.2.2, rfl⟩⟩
        have i₅ : ((G₁ ∪ U₁ ∪ U₂ ∪ U₃ ∪ G₃) ∩ J₄).Nonempty :=
          ⟨(χ₀, 1), Or.inr ⟨le_rfl, rfl⟩, ⟨rfl, by norm_num⟩⟩
        have i₆ : ((G₁ ∪ U₁ ∪ U₂ ∪ U₃ ∪ G₃ ∪ J₄) ∩ G₂).Nonempty :=
          ⟨(χ₀, 0), Or.inr ⟨rfl, by norm_num⟩, ⟨⟨by linarith, le_rfl⟩, rfl⟩⟩
        exact IsConnected.union i₆ (IsConnected.union i₅ (IsConnected.union i₄
          (IsConnected.union i₃ (IsConnected.union i₂ (IsConnected.union i₁ hG₁ hU₁) hU₂) hU₃)
          hG₃) hJ₄) hG₂
      · rintro _ ⟨x, rfl⟩
        dsimp only
        rw [relayFn_def]
        split_ifs with h1 h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨le_of_lt h1, rfl⟩)))))
        · exact Or.inl (Or.inl (Or.inr ⟨le_of_lt h2, rfl⟩))
        · exact Or.inr ⟨⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩
    have hB₂ : continuousCompletion (relayFn χ₀) ⊆ B₂ := by
      refine continuousCompletion_subset_of_isClosed_isConnected ?_ ?_ ?_
      · exact ((((((isClosed_Iic.prod isClosed_singleton).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Icc.prod isClosed_singleton)).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Icc.prod isClosed_singleton)).union
          (isClosed_singleton.prod isClosed_Icc)).union
          (isClosed_Ici.prod isClosed_singleton)
      · have hG₁ : IsConnected G₁ :=
          ⟨⟨(-χ₀, -1), ⟨le_rfl, rfl⟩⟩,
            ((convex_Iic (-χ₀)).prod (convex_singleton (-1))).isPreconnected⟩
        have hJ₂ : IsConnected J₂ :=
          ⟨⟨(-χ₀, -1), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton (-χ₀)).prod (convex_Icc (-1) 0)).isPreconnected⟩
        have hG₂ : IsConnected G₂ :=
          ⟨⟨(-χ₀, 0), ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩,
            ((convex_Icc (-χ₀) χ₀).prod (convex_singleton 0)).isPreconnected⟩
        have hL₁ : IsConnected L₁ :=
          ⟨⟨(-a, -1), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton (-a)).prod (convex_Icc (-2) (-1))).isPreconnected⟩
        have hL₂ : IsConnected L₂ :=
          ⟨⟨(-a, -2), ⟨⟨le_rfl, ha_bounds.1⟩, rfl⟩⟩,
            ((convex_Icc (-a) a).prod (convex_singleton (-2))).isPreconnected⟩
        have hL₃ : IsConnected L₃ :=
          ⟨⟨(a, 1), ⟨rfl, by norm_num⟩⟩,
            ((convex_singleton a).prod (convex_Icc (-2) 1)).isPreconnected⟩
        have hG₃ : IsConnected G₃ :=
          ⟨⟨(χ₀, 1), ⟨le_rfl, rfl⟩⟩, ((convex_Ici χ₀).prod (convex_singleton 1)).isPreconnected⟩
        have j₁ : (G₁ ∩ J₂).Nonempty := ⟨(-χ₀, -1), ⟨le_rfl, rfl⟩, ⟨rfl, by norm_num⟩⟩
        have j₂ : ((G₁ ∪ J₂) ∩ G₂).Nonempty :=
          ⟨(-χ₀, 0), Or.inr ⟨rfl, by norm_num⟩, ⟨⟨le_rfl, by linarith⟩, rfl⟩⟩
        have j₃ : ((G₁ ∪ J₂ ∪ G₂) ∩ L₁).Nonempty :=
          ⟨(-a, -1), Or.inl (Or.inl ⟨ha_bounds.2.1, rfl⟩), ⟨rfl, by norm_num⟩⟩
        have j₄ : ((G₁ ∪ J₂ ∪ G₂ ∪ L₁) ∩ L₂).Nonempty :=
          ⟨(-a, -2), Or.inr ⟨rfl, by norm_num⟩, ⟨⟨le_rfl, ha_bounds.1⟩, rfl⟩⟩
        have j₅ : ((G₁ ∪ J₂ ∪ G₂ ∪ L₁ ∪ L₂) ∩ L₃).Nonempty :=
          ⟨(a, -2), Or.inr ⟨⟨ha_bounds.1, le_rfl⟩, rfl⟩, ⟨rfl, by norm_num⟩⟩
        have j₆ : ((G₁ ∪ J₂ ∪ G₂ ∪ L₁ ∪ L₂ ∪ L₃) ∩ G₃).Nonempty :=
          ⟨(a, 1), Or.inr ⟨rfl, by norm_num⟩, ⟨ha_bounds.2.2, rfl⟩⟩
        exact IsConnected.union j₆ (IsConnected.union j₅ (IsConnected.union j₄
          (IsConnected.union j₃ (IsConnected.union j₂ (IsConnected.union j₁ hG₁ hJ₂) hG₂) hL₁)
          hL₂) hL₃) hG₃
      · rintro _ ⟨x, rfl⟩
        dsimp only
        rw [relayFn_def]
        split_ifs with h1 h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨le_of_lt h1, rfl⟩)))))
        · exact Or.inr ⟨le_of_lt h2, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩))))
    intro p hp
    have hp₁ := hB₁ hp
    have hp₂ := hB₂ hp
    rcases p with ⟨x, y⟩
    simp only [B₁, B₂, G₁, G₂, G₃, U₁, U₂, U₃, L₁, L₂, L₃, J₂, J₄, a, Set.mem_union, Set.mem_prod,
      Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_singleton_iff] at hp₁ hp₂ ⊢
    rcases hp₁ with (((((⟨hx, rfl⟩ | ⟨hx, hy1, hy2⟩) | ⟨_, rfl⟩) | ⟨hx, hy1, hy2⟩) |
      ⟨hx, rfl⟩) | ⟨hx, hy1, hy2⟩) | ⟨hx, rfl⟩
    · exact Or.inl (Or.inl ⟨hx, rfl⟩)
    · rcases eq_or_lt_of_le hy1 with rfl | hgt
      · exact Or.inl (Or.inl ⟨by linarith, rfl⟩)
      · exfalso
        rcases hp₂ with (((((⟨hx', _⟩ | ⟨hx', _⟩) | ⟨_, hy'⟩) | ⟨hx', hy'1, hy'2⟩) |
          ⟨_, hy'⟩) | ⟨hx', _⟩) | ⟨hx', _⟩ <;> linarith
    · exfalso
      rcases hp₂ with (((((⟨_, hy'⟩ | ⟨_, hy'⟩) | ⟨_, hy'⟩) | ⟨_, hy'⟩) | ⟨_, hy'⟩) |
        ⟨_, hy'⟩) | ⟨_, hy'⟩ <;> linarith
    · rcases eq_or_lt_of_le hy1 with rfl | hgt
      · exact Or.inr ⟨by linarith, rfl⟩
      · exfalso
        rcases hp₂ with (((((⟨hx', _⟩ | ⟨hx', _⟩) | ⟨hx', _⟩) | ⟨hx', _⟩) | ⟨_, hy'⟩) |
          ⟨hx', hy'1, hy'2⟩) | ⟨hx', _⟩ <;> linarith
    · exact Or.inr ⟨hx, rfl⟩
    · rw [hx] at hp₂ ⊢
      rcases hp₂ with (((((⟨_, rfl⟩ | ⟨hx', hy'1, hy'2⟩) | ⟨_, rfl⟩) | ⟨hx', _⟩) |
        ⟨_, rfl⟩) | ⟨hx', _⟩) | ⟨_, rfl⟩
      · exact Or.inl (Or.inl ⟨by linarith, rfl⟩)
      · have hzero : χ₀ = 0 := by linarith
        have hy0 : y = 0 := by linarith
        exact Or.inl (Or.inr ⟨⟨by linarith, le_rfl⟩, hy0⟩)
      · exact Or.inl (Or.inr ⟨⟨by linarith, le_rfl⟩, rfl⟩)
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inr ⟨le_rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨hx, rfl⟩)
  · intro p hp
    have hclosed := isClosed_continuousCompletion (relayFn χ₀)
    rcases p with ⟨x, y⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici,
      Set.mem_singleton_iff] at hp
    rcases hp with (⟨hx, rfl⟩ | ⟨hx, rfl⟩) | ⟨hx, rfl⟩
    · rcases lt_or_eq_of_le hx with hlt | rfl
      · have hval : relayFn χ₀ x = -1 := relayFn_of_lt_neg hlt
        exact hval ▸ mem_continuousCompletion_self (relayFn χ₀) x
      · have hseq : Filter.Tendsto (fun n : ℕ ↦ (-χ₀ - 1 / ((n : ℝ) + 1), (-1 : ℝ)))
            Filter.atTop (nhds (-χ₀, -1)) := by
          refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hclosed.mem_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
        have hn : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hval : relayFn χ₀ (-χ₀ - 1 / ((n : ℝ) + 1)) = -1 := relayFn_of_lt_neg (by linarith)
        have hmem := mem_continuousCompletion_self (relayFn χ₀) (-χ₀ - 1 / ((n : ℝ) + 1))
        rwa [hval] at hmem
    · have hval : relayFn χ₀ x = 0 := relayFn_of_mem_Icc hx.1 hx.2
      exact hval ▸ mem_continuousCompletion_self (relayFn χ₀) x
    · rcases lt_or_eq_of_le hx with hlt | rfl
      · have hval : relayFn χ₀ x = 1 := relayFn_of_gt hlt hχ
        exact hval ▸ mem_continuousCompletion_self (relayFn χ₀) x
      · have hseq : Filter.Tendsto (fun n : ℕ ↦ (χ₀ + 1 / ((n : ℝ) + 1), (1 : ℝ)))
            Filter.atTop (nhds (χ₀, 1)) := by
          refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hclosed.mem_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
        have hn : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hval : relayFn χ₀ (χ₀ + 1 / ((n : ℝ) + 1)) = 1 := relayFn_of_gt (by linarith) hχ
        have hmem := mem_continuousCompletion_self (relayFn χ₀) (χ₀ + 1 / ((n : ℝ) + 1))
        rwa [hval] at hmem

/-! ### Repaired Corollary 1: Amplitude Bounds for Relay Feedback Systems -/

/-- **Corollary 1 (`\label{cor:amplitude_bound_rfs}`, unconditional upper bounds)**:
Every nontrivial `P`-periodic fixed-point `v ≠ 0` of a relay feedback system with dead zone
`χ₀ ≥ 0` satisfies `‖v‖_∞ ≤ ‖ḡ^P‖₁` and `‖v‖_∞ ≤ √P · σ₁(H_{ḡ^P})`. -/
theorem rfs_amplitude_upper_bounds {P : ℕ} (hP : 0 < P) (gbar : Fin P → ℝ)
    {χ₀ : ℝ} (hχ : 0 ≤ χ₀) {v : Fin P → ℝ} (_hv0 : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) (relayFn χ₀) v) :
    realVecLinftyNorm v ≤ realVecL1Norm gbar ∧
      realVecLinftyNorm v ≤
        Real.sqrt P * maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal) := by
  have hb := relayFn_hasBoundedRange χ₀
  have hrb := relayFn_rangeBound_eq_one hχ
  refine ⟨?_, ?_⟩
  · simpa only [hrb, mul_one] using linftyNorm_le_l1Norm_mul_rangeBound hP gbar hb hv
  · simpa only [hrb, mul_one] using
      linftyNorm_le_sqrt_mul_maxSingularValue_mul_rangeBound hP gbar hb hv

/-- **Repaired Corollary 1 (`\label{cor:amplitude_bound_rfs}`, `\eqref{eq:bound_for_RFS}`)**:
When the circulant transfer matrix `H_{ḡ^P}` has full rank `P`, its Moore–Penrose pseudoinverse
is circulant with generating column `g̃^P_i = (H_{ḡ^P}†)_{i,0}`, and every nontrivial `P`-periodic
fixed-point `v ≠ 0` of the relay feedback system with `χ₀ ≥ 0` satisfies both the `ℓ₁` bounds
`‖g̃^P‖₁⁻¹ ≤ ‖v‖_∞ ≤ ‖ḡ^P‖₁` and the singular-value bounds
`P^{-1/2} σ_r(H_{ḡ^P}) ≤ ‖v‖_∞ ≤ P^{1/2} σ₁(H_{ḡ^P})`. -/
theorem rfs_amplitude_bounds_of_full_rank {P : ℕ} (hP : 0 < P) (gbar : Fin P → ℝ)
    (hrank : (Matrix.circulant gbar).rank = P) {χ₀ : ℝ} (hχ : 0 ≤ χ₀)
    {v : Fin P → ℝ} (hv0 : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) (relayFn χ₀) v) :
    let gtilde : Fin P → ℝ := fun i ↦ (Matrix.circulant gbar).pinv i ⟨0, hP⟩
    let HC := (Matrix.circulant gbar).map Complex.ofReal
    ((realVecL1Norm gtilde)⁻¹ ≤ realVecLinftyNorm v ∧ realVecLinftyNorm v ≤ realVecL1Norm gbar) ∧
      ((1 / Real.sqrt P) * minPosSingularValue HC ≤ realVecLinftyNorm v ∧
        realVecLinftyNorm v ≤ Real.sqrt P * maxSingularValue HC) := by
  intro gtilde HC
  have : NeZero P := ⟨Nat.ne_of_gt hP⟩
  obtain ⟨hup_l1, hup_sv⟩ := rfs_amplitude_upper_bounds hP gbar hχ hv0 hv
  have hrel1 : realVecLinftyNorm (relayFn χ₀ ∘ v) = 1 :=
    relayFn_comp_linftyNorm_eq_one_of_matrixLureFixedPoint hP gbar hχ hv0 hv
  let H : Matrix (Fin P) (Fin P) ℝ := Matrix.circulant gbar
  have hH : IsUnit H := circulant_isUnit_of_rank_eq hrank
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hpinv_mul : H.pinv * H = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hH, H.nonsing_inv_mul hdet]
  have hpinv_eq : H.pinv.mulVec v = -(relayFn χ₀ ∘ v) := by
    calc H.pinv.mulVec v = H.pinv.mulVec (-H.mulVec (relayFn χ₀ ∘ v)) := by rw [← hv]
      _ = -(H.pinv.mulVec (H.mulVec (relayFn χ₀ ∘ v))) := Matrix.mulVec_neg _ _
      _ = -((H.pinv * H).mulVec (relayFn χ₀ ∘ v)) := by rw [Matrix.mulVec_mulVec]
      _ = -(relayFn χ₀ ∘ v) := by rw [hpinv_mul, Matrix.one_mulVec]
  have hlow_l1 : (realVecL1Norm gtilde)⁻¹ ≤ realVecLinftyNorm v := by
    have hcirc : H.pinv = Matrix.circulant gtilde := circulant_pinv_eq_circulant hrank
    have h1 : 1 ≤ realVecL1Norm gtilde * realVecLinftyNorm v := by
      calc (1 : ℝ) = realVecLinftyNorm (relayFn χ₀ ∘ v) := hrel1.symm
        _ = realVecLinftyNorm (-(relayFn χ₀ ∘ v)) := by simp [realVecLinftyNorm_def]
        _ = realVecLinftyNorm (H.pinv.mulVec v) := by rw [hpinv_eq]
        _ = realVecLinftyNorm ((Matrix.circulant gtilde).mulVec v) := by rw [hcirc]
        _ ≤ realVecL1Norm gtilde * realVecLinftyNorm v :=
              realVecLinftyNorm_mulVec_circulant_le gtilde v
    have hgtilde_pos : 0 < realVecL1Norm gtilde := by
      rcases lt_or_eq_of_le (realVecL1Norm_nonneg gtilde) with hpos | heq
      · exact hpos
      · rw [← heq, zero_mul] at h1
        linarith
    rw [inv_le_iff_one_le_mul₀ hgtilde_pos, mul_comm]
    exact h1
  have hlow_sv : (1 / Real.sqrt P) * minPosSingularValue HC ≤ realVecLinftyNorm v := by
    have hHC_unit : IsUnit HC := map_ofReal_isUnit_of_isUnit hH
    have hHC_rank : HC.rank = P := by
      have hinj : Function.Injective HC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hHC_unit
      simpa using HC.rank_eq_card_iff_mulVec_injective.mpr hinj
    have hv_l2_low : minPosSingularValue HC * realVecL2Norm (relayFn χ₀ ∘ v) ≤ realVecL2Norm v := by
      have heq :
          toComplexEuclidean v = -(HC.toEuclideanLin (toComplexEuclidean (relayFn χ₀ ∘ v))) := by
        rw [toEuclideanLin_map_ofReal_toComplexEuclidean]
        ext i
        have hvi := congrFun hv i
        simp [toComplexEuclidean, hvi]
      calc minPosSingularValue HC * realVecL2Norm (relayFn χ₀ ∘ v)
          = minPosSingularValue HC * ‖toComplexEuclidean (relayFn χ₀ ∘ v)‖ := by
              rw [norm_toComplexEuclidean]
        _ ≤ ‖HC.toEuclideanLin (toComplexEuclidean (relayFn χ₀ ∘ v))‖ :=
              minPosSingularValue_mul_norm_le_toEuclideanLin hP hHC_rank _
        _ = ‖toComplexEuclidean v‖ := by rw [heq, norm_neg]
        _ = realVecL2Norm v := norm_toComplexEuclidean v
    have hrel_l2 : (1 : ℝ) ≤ realVecL2Norm (relayFn χ₀ ∘ v) := by
      rw [← hrel1]
      exact realVecLinftyNorm_le_realVecL2Norm (relayFn χ₀ ∘ v)
    have hchain : minPosSingularValue HC ≤ Real.sqrt P * realVecLinftyNorm v := by
      calc minPosSingularValue HC = minPosSingularValue HC * 1 := (mul_one _).symm
        _ ≤ minPosSingularValue HC * realVecL2Norm (relayFn χ₀ ∘ v) :=
              mul_le_mul_of_nonneg_left hrel_l2
                (le_of_lt (minPosSingularValue_pos_of_rank_eq hP hHC_rank))
        _ ≤ realVecL2Norm v := hv_l2_low
        _ ≤ Real.sqrt P * realVecLinftyNorm v := realVecL2Norm_le_sqrt_mul_realVecLinftyNorm v
    have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hP)
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt_pos]
    linarith [mul_comm (Real.sqrt P) (realVecLinftyNorm v)]
  exact ⟨⟨hlow_l1, hup_l1⟩, ⟨hlow_sv, hup_sv⟩⟩

/-! ### Example 1: Exact Rational Periodic Orbits and Bounds -/

/-- **Example 1 (`G₃(z) = -1 / (z + 0.5)`, `P = 1`, `χ₀ = 0.1`)**:
The constant equilibrium `v₃ = ![-2/3]` is a nontrivial `1`-periodic fixed-point with
`‖v₃‖_∞ = 2/3`, matching both the lower bound `‖g̃₃‖₁⁻¹ = 2/3` and upper bound `‖ḡ₃‖₁ = 2/3`. -/
theorem example1_system3_equilibrium :
    let gbar₃ : Fin 1 → ℝ := ![-2 / 3]
    let gtilde₃ : Fin 1 → ℝ := fun i ↦ (Matrix.circulant gbar₃).pinv i 0
    let v₃ : Fin 1 → ℝ := ![-2 / 3]
    v₃ ≠ 0 ∧
      IsMatrixLureFixedPoint (Matrix.circulant gbar₃) (relayFn (1 / 10)) v₃ ∧
      realVecLinftyNorm v₃ = 2 / 3 ∧
      (realVecL1Norm gtilde₃)⁻¹ = 2 / 3 ∧
      realVecL1Norm gbar₃ = 2 / 3 := by
  intro gbar₃ gtilde₃ v₃
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.circulant gbar₃
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.circulant ![-3 / 2]
  have hMP : Matrix.IsMoorePenroseInverse H G := by
    have hHG : H * G = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [H, G, gbar₃, Matrix.mul_apply, Matrix.circulant_apply]; norm_num
    have hGH : G * H = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [H, G, gbar₃, Matrix.mul_apply, Matrix.circulant_apply]; norm_num
    rw [Matrix.isMoorePenroseInverse_iff, hHG, hGH, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩
  have hpinv : H.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v₃] at h
  · rw [isMatrixLureFixedPoint_def]
    ext i; fin_cases i
    have hr : relayFn 10⁻¹ (-2 / 3) = -1 := relayFn_of_lt_neg (by norm_num)
    simp [gbar₃, v₃, hr, Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  · apply le_antisymm
    · rw [realVecLinftyNorm_le_iff _ (by norm_num)]
      intro i; fin_cases i; simp [v₃]; norm_num
    · calc (2 / 3 : ℝ) = |v₃ 0| := by simp [v₃]; norm_num
        _ ≤ realVecLinftyNorm v₃ := abs_le_realVecLinftyNorm v₃ 0
  · have hgtilde : gtilde₃ = ![-3 / 2] := by
      ext i; fin_cases i
      dsimp only [gtilde₃]
      change H.pinv 0 0 = _
      rw [hpinv]
      simp [G, Matrix.circulant_apply]
    rw [hgtilde, realVecL1Norm_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  · rw [realVecL1Norm_def]
    simp only [gbar₃, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num

/-- **Example 1 (`G₅(z) = -1 / (z + 1.5)`, `P = 2`, `χ₀ = 1.5`)**:
The period-`2` self-oscillation `v₅ = ![-2, 2]` satisfies `‖v₅‖_∞ = 2` with lower bound
`‖g̃₅‖₁⁻¹ = 2/5` and upper bound `‖ḡ₅‖₁ = 2`. -/
theorem example1_system5_period2 :
    let gbar₅ : Fin 2 → ℝ := ![-6 / 5, 4 / 5]
    let gtilde₅ : Fin 2 → ℝ := fun i ↦ (Matrix.circulant gbar₅).pinv i 0
    let v₅ : Fin 2 → ℝ := ![-2, 2]
    v₅ ≠ 0 ∧
      IsMatrixLureFixedPoint (Matrix.circulant gbar₅) (relayFn (3 / 2)) v₅ ∧
      realVecLinftyNorm v₅ = 2 ∧
      (realVecL1Norm gtilde₅)⁻¹ = 2 / 5 ∧
      realVecL1Norm gbar₅ = 2 := by
  intro gbar₅ gtilde₅ v₅
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.circulant gbar₅
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.circulant ![-3 / 2, -1]
  have hMP : Matrix.IsMoorePenroseInverse H G := by
    have hHG : H * G = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, G, gbar₅, Matrix.mul_apply, Fin.sum_univ_two, Matrix.circulant_apply] <;> norm_num
    have hGH : G * H = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, G, gbar₅, Matrix.mul_apply, Fin.sum_univ_two, Matrix.circulant_apply] <;> norm_num
    rw [Matrix.isMoorePenroseInverse_iff, hHG, hGH, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩
  have hpinv : H.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hr0 : relayFn (3 / 2) (-2) = -1 := relayFn_of_lt_neg (by norm_num)
  have hr1 : relayFn (3 / 2) 2 = 1 := relayFn_of_gt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v₅] at h
  · rw [isMatrixLureFixedPoint_def]
    ext i; fin_cases i <;>
      simp [gbar₅, v₅, hr0, hr1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.circulant_apply] <;> norm_num
  · apply le_antisymm
    · rw [realVecLinftyNorm_le_iff _ (by norm_num)]
      intro i; fin_cases i <;> simp [v₅]
    · calc (2 : ℝ) = |v₅ 0| := by simp [v₅]
        _ ≤ realVecLinftyNorm v₅ := abs_le_realVecLinftyNorm v₅ 0
  · have hgtilde : gtilde₅ = ![-3 / 2, -1] := by
      ext i; fin_cases i <;>
        (dsimp only [gtilde₅]; change H.pinv _ 0 = _; rw [hpinv]
         simp [G, Matrix.circulant_apply])
    rw [hgtilde, realVecL1Norm_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [realVecL1Norm_def]
    simp only [gbar₅, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- **Example 1 (`G₂(z) = (z - 1) / (z⁴ + z³ + 0.25 z²)`, `P = 4`, `χ₀ = 0`)**:
With the 4-periodic impulse-response summation `ḡ₂ = ![-64/25, 52/25, -36/25, 48/25]`, the
period-`4` self-oscillation `v₂ = ![-32/25, -24/25, 32/25, 24/25]` satisfies `‖v₂‖_∞ = 32/25`
(`= 1.28`) and `‖v₂‖_∞ ≤ ‖ḡ₂‖₁`. -/
theorem example1_system2_period4 :
    let gbar₂ : Fin 4 → ℝ := ![-64 / 25, 52 / 25, -36 / 25, 48 / 25]
    let v₂ : Fin 4 → ℝ := ![-32 / 25, -24 / 25, 32 / 25, 24 / 25]
    v₂ ≠ 0 ∧
      IsMatrixLureFixedPoint (Matrix.circulant gbar₂) (relayFn 0) v₂ ∧
      realVecLinftyNorm v₂ = 32 / 25 ∧
      realVecLinftyNorm v₂ ≤ realVecL1Norm gbar₂ := by
  intro gbar₂ v₂
  have hr0 : relayFn 0 (-32 / 25) = -1 := relayFn_of_lt_neg (by norm_num)
  have hr1 : relayFn 0 (-24 / 25) = -1 := relayFn_of_lt_neg (by norm_num)
  have hr2 : relayFn 0 (32 / 25) = 1 := relayFn_of_gt (by norm_num) le_rfl
  have hr3 : relayFn 0 (24 / 25) = 1 := relayFn_of_gt (by norm_num) le_rfl
  have hsub4 : ∀ a b : Fin 4,
      a - b = if a = b then 0 else if a = b + 1 then 1 else if a = b + 2 then 2 else 3 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hnorm : realVecLinftyNorm v₂ = 32 / 25 := by
    apply le_antisymm
    · rw [realVecLinftyNorm_le_iff _ (by norm_num)]
      intro i; fin_cases i <;> simp [v₂] <;> norm_num
    · calc (32 / 25 : ℝ) = |v₂ 0| := by simp [v₂]; norm_num
        _ ≤ realVecLinftyNorm v₂ := abs_le_realVecLinftyNorm v₂ 0
  have hl1 : realVecL1Norm gbar₂ = 8 := by
    rw [realVecL1Norm_def]
    simp only [gbar₂, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  refine ⟨?_, ?_, hnorm, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v₂] at h
  · rw [isMatrixLureFixedPoint_def]
    ext i; fin_cases i <;>
      simp [gbar₂, v₂, hr0, hr1, hr2, hr3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Fin.isValue, Matrix.circulant_apply, hsub4] <;> norm_num
  · rw [hnorm, hl1]
    norm_num

/-! ### Counterexample Witnesses -/

/-- **Erratum 1 counterexample (`\label{lem:2_norm_range}`, `main.tex` line 406)**:
For `P = 1`, `ḡ = ![2]`, `ψ(x) = -x / 2`, and `v = ![1]`, `v` is a nontrivial fixed point of
`v = -H_{ḡ} ψ(v)`, yet `‖v‖₂² / σ₁(H_{ḡ}) = 1 / 2 > 1 / 4 = ‖ψ(v)‖₂² - ‖ψ(v) + H_{ḡ}† v‖₂²`,
disproving the unsquared denominator `σ₁(H_{ḡ})` in Lemma 1 (`\eqref{eq:2_norm_range}`). -/
theorem erratum1_counterexample :
    let gbar : Fin 1 → ℝ := ![2]
    let ψ : ℝ → ℝ := fun x ↦ -(1 / 2) * x
    let v : Fin 1 → ℝ := ![1]
    v ≠ 0 ∧
      IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v ∧
      ¬ (realVecL2Norm v ^ 2 / maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal) ≤
        realVecL2Norm (ψ ∘ v) ^ 2 -
          realVecL2Norm ((ψ ∘ v) + (Matrix.circulant gbar).pinv.mulVec v) ^ 2) := by
  intro gbar ψ v
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.circulant gbar
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.circulant ![1 / 2]
  have hMP : Matrix.IsMoorePenroseInverse H G := by
    have hHG : H * G = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [H, G, gbar, Matrix.mul_apply, Matrix.circulant_apply]
    have hGH : G * H = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [H, G, gbar, Matrix.mul_apply, Matrix.circulant_apply]
    rw [Matrix.isMoorePenroseInverse_iff, hHG, hGH, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩
  have hpinv : H.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  let HC := H.map Complex.ofReal
  have hsv : maxSingularValue HC = 2 := by
    let x : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    have hxnorm : ‖x‖ = 1 := by simp [x]
    have hHxx : HC.toEuclideanLin x = (2 : ℂ) • x := by
      ext i; fin_cases i
      rw [toEuclideanLin_apply_ofLp]
      simp [x, HC, H, gbar, Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    have hfin1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by simp
    have hsv_eq : HC.toEuclideanLin.singularValues = Finsupp.single 0 ‖HC.toEuclideanLin x‖ :=
      HC.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin1 hxnorm
    rw [maxSingularValue_def, singularValueAt_def, hsv_eq, Finsupp.single_eq_same, hHxx,
      norm_smul, hxnorm, mul_one]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v] at h
  · rw [isMatrixLureFixedPoint_def]
    ext i; fin_cases i
    simp [gbar, ψ, v, Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  · have hv2 : realVecL2Norm v ^ 2 = 1 := by
      rw [realVecL2Norm_sq]
      simp [v]
    have hψv2 : realVecL2Norm (ψ ∘ v) ^ 2 = 1 / 4 := by
      rw [realVecL2Norm_sq]
      simp [ψ, v]
      norm_num
    have hker : (ψ ∘ v) + H.pinv.mulVec v = 0 := by
      ext i; fin_cases i
      simp [ψ, v, hpinv, G, Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    have hker2 : realVecL2Norm ((ψ ∘ v) + H.pinv.mulVec v) ^ 2 = 0 := by
      rw [hker, realVecL2Norm_sq]
      simp
    change ¬ (realVecL2Norm v ^ 2 / maxSingularValue HC ≤
      realVecL2Norm (ψ ∘ v) ^ 2 - realVecL2Norm ((ψ ∘ v) + H.pinv.mulVec v) ^ 2)
    rw [hv2, hsv, hψv2, hker2]
    norm_num

/-- **Erratum 2 counterexample (`\label{thm:necessary_cond_osci}`, `main.tex` line 423)**:
With `P = 3`, `M = Matrix.circulant ![-1, -100, -10]`, `H = -M⁻¹`, passive continuous
nonlinearity `ψ(x) = max(0, 999 x)`, and `v = ![-10, 1, 0]`, `v` is a nontrivial fixed point of
`v = -H ψ(v)`, yet no point `(x, y) ∈ continuousCompletion ψ` with `x ≠ 0` satisfies the sector
inequality `x² / σ₁(H) ≤ x y ≤ x² / σ_r(H)` (for `x < 0` we have `x y = 0 < x² / σ₁(H)`, while
for `x > 0` we have `x y = 999 x² > 300 x² ≥ x² / σ_r(H)`). -/
theorem erratum2_counterexample :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.circulant ![-1, -100, -10]
    let H : Matrix (Fin 3) (Fin 3) ℝ := -M⁻¹
    let ψ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 999 * x
    let v : Fin 3 → ℝ := ![-10, 1, 0]
    IsPassive ψ ∧
      Continuous ψ ∧
      v ≠ 0 ∧
      IsMatrixLureFixedPoint H ψ v ∧
      ¬ ∃ p ∈ continuousCompletion ψ,
        p.1 ≠ 0 ∧
        p.1 ^ 2 / maxSingularValue (H.map Complex.ofReal) ≤ p.1 * p.2 ∧
        p.1 * p.2 ≤ p.1 ^ 2 / minPosSingularValue (H.map Complex.ofReal) := by
  intro M H ψ v
  have hpass : IsPassive ψ := by
    intro x
    dsimp [ψ]
    split_ifs with hx
    · simp
    · nlinarith
  have hcont : Continuous ψ := by
    dsimp [ψ]
    refine Continuous.if_le continuous_const (continuous_const.mul continuous_id)
      continuous_id continuous_const ?_
    intro x hx
    simp [hx]
  have hMv : M.mulVec v = ψ ∘ v := by
    ext i; fin_cases i <;>
      simp [M, v, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.circulant_apply] <;>
      norm_num
  have hdetM : M.det = -998001 := by
    rw [Matrix.det_fin_three]
    simp [M, Fin.isValue, Matrix.circulant_apply]
    norm_num
  have hdetUnit : IsUnit M.det := by
    rw [hdetM]
    norm_num
  have hinvUnit : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹, M, M.nonsing_inv_mul hdetUnit, M.mul_nonsing_inv hdetUnit⟩, rfl⟩
  have hHUnit : IsUnit H := IsUnit.neg hinvUnit
  have hMH0 : M * H = -1 := by
    dsimp [H]
    rw [Matrix.mul_neg, M.mul_nonsing_inv hdetUnit]
  have hfix : IsMatrixLureFixedPoint H ψ v := by
    rw [isMatrixLureFixedPoint_def]
    dsimp [H]
    rw [Matrix.neg_mulVec, neg_neg, ← hMv, Matrix.mulVec_mulVec, M.nonsing_inv_mul hdetUnit,
      Matrix.one_mulVec]
  clear_value H
  let HC := H.map Complex.ofReal
  let MC := M.map Complex.ofReal
  have hHC_unit : IsUnit HC := map_ofReal_isUnit_of_isUnit hHUnit
  have hHC_rank : HC.rank = 3 := by
    have hinj : Function.Injective HC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hHC_unit
    have hr : HC.rank = Fintype.card (Fin 3) := HC.rank_eq_card_iff_mulVec_injective.mpr hinj
    simpa using hr
  have hmax_pos : 0 < maxSingularValue HC := by
    have hmin_le : minPosSingularValue HC ≤ maxSingularValue HC := by
      rw [minPosSingularValue_def, maxSingularValue_def, singularValueAt_def,
        singularValueAt_def, hHC_rank]
      exact HC.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
    exact lt_of_lt_of_le (minPosSingularValue_pos_of_rank_eq (by decide) hHC_rank) hmin_le
  have hMC_bound : ∀ z : EuclideanSpace ℂ (Fin 3), ‖MC.toEuclideanLin z‖ ≤ 300 * ‖z‖ := by
    intro z
    have hrow : ∀ i : Fin 3, ‖(MC.toEuclideanLin z).ofLp i‖ ≤ 100 * Real.sqrt 3 * ‖z‖ := by
      intro i
      rw [toEuclideanLin_apply_ofLp]
      have hsum :
          ‖∑ j : Fin 3, MC i j * z.ofLp j‖ ≤ ∑ j : Fin 3, (100 : ℝ) * ‖z.ofLp j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        fin_cases i <;> fin_cases j <;>
          simp [MC, M, Matrix.circulant_apply] <;> norm_num
      have hcs : ∑ j : Fin 3, ‖z.ofLp j‖ ≤ Real.sqrt 3 * ‖z‖ := by
        have hsq : (∑ j : Fin 3, ‖z.ofLp j‖) ^ 2 ≤ 3 * ∑ j : Fin 3, ‖z.ofLp j‖ ^ 2 := by
          simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (‖z.ofLp 0‖ - ‖z.ofLp 1‖), sq_nonneg (‖z.ofLp 1‖ - ‖z.ofLp 2‖),
            sq_nonneg (‖z.ofLp 0‖ - ‖z.ofLp 2‖)]
        have hsqrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          Real.sqrt_mul (by norm_num), ← EuclideanSpace.norm_eq] at hsqrt
        exact hsqrt
      calc ‖(MC.mulVec z.ofLp) i‖ = ‖∑ j : Fin 3, MC i j * z.ofLp j‖ := rfl
        _ ≤ ∑ j : Fin 3, (100 : ℝ) * ‖z.ofLp j‖ := hsum
        _ = 100 * ∑ j : Fin 3, ‖z.ofLp j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ 100 * (Real.sqrt 3 * ‖z‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ = 100 * Real.sqrt 3 * ‖z‖ := by ring
    have hsq : ‖MC.toEuclideanLin z‖ ^ 2 ≤ (300 * ‖z‖) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ i : Fin 3, ‖(MC.toEuclideanLin z).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin 3, (100 * Real.sqrt 3 * ‖z‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              nlinarith [norm_nonneg ((MC.toEuclideanLin z).ofLp i), hrow i]
        _ = 3 * (100 * Real.sqrt 3 * ‖z‖) ^ 2 := by simp
        _ = 30000 * (Real.sqrt 3) ^ 2 * ‖z‖ ^ 2 := by ring
        _ = 30000 * 3 * ‖z‖ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (300 * ‖z‖) ^ 2 := by ring
    nlinarith [norm_nonneg (MC.toEuclideanLin z), norm_nonneg z]
  have hmin_ge : (1 / 300 : ℝ) ≤ minPosSingularValue HC := by
    have hfin3 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by simp
    let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3))) := ⟨2, by omega⟩
    let y : EuclideanSpace ℂ (Fin 3) := HC.toEuclideanLin.rightSingularBasis idx
    have hynorm : ‖y‖ = 1 := HC.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have hHy : ‖HC.toEuclideanLin y‖ = minPosSingularValue HC := by
      rw [HC.toEuclideanLin.norm_apply_rightSingularBasis idx, minPosSingularValue_def,
        singularValueAt_def, hHC_rank]
    clear_value y
    have hMHy : MC.toEuclideanLin (HC.toEuclideanLin y) = -y := by
      have hMH : MC * HC = -1 := by
        have hmap := congrArg (Matrix.map · Complex.ofRealHom) hMH0
        rw [Matrix.map_mul] at hmap
        ext i j
        have hij := congrFun (congrFun hmap i) j
        change (M.map Complex.ofRealHom * H.map Complex.ofRealHom) i j =
          (-1 : Matrix (Fin 3) (Fin 3) ℂ) i j
        fin_cases i <;> fin_cases j <;> simpa using hij
      ext i
      rw [toEuclideanLin_apply_ofLp]
      have h1 : (MC.mulVec (HC.toEuclideanLin y).ofLp) i = (MC.mulVec (HC.mulVec y.ofLp)) i := by
        have hy_eq : (HC.toEuclideanLin y).ofLp = HC.mulVec y.ofLp := by
          ext j
          exact toEuclideanLin_apply_ofLp HC y j
        rw [hy_eq]
      rw [h1, Matrix.mulVec_mulVec, hMH, Matrix.neg_mulVec, Matrix.one_mulVec]
      simp only [WithLp.ofLp_neg, Pi.neg_apply]
    have h1le : (1 : ℝ) ≤ 300 * minPosSingularValue HC := by
      calc (1 : ℝ) = ‖y‖ := hynorm.symm
        _ = ‖-y‖ := (norm_neg y).symm
        _ = ‖MC.toEuclideanLin (HC.toEuclideanLin y)‖ := by rw [hMHy]
        _ ≤ 300 * ‖HC.toEuclideanLin y‖ := hMC_bound _
        _ = 300 * minPosSingularValue HC := by rw [hHy]
    linarith
  have hcomp_eq : continuousCompletion ψ = Set.range fun x : ℝ ↦ (x, ψ x) := by
    apply le_antisymm
    · refine continuousCompletion_subset_of_isClosed_isConnected ?_ ?_ (Set.Subset.refl _)
      · have hgraph : (Set.range fun x : ℝ ↦ (x, ψ x)) = {p : ℝ × ℝ | p.2 = ψ p.1} := by
          ext p
          simp only [Set.mem_range, Set.mem_ofPred_eq]
          exact ⟨by rintro ⟨x, rfl⟩; rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩
        rw [hgraph]
        exact isClosed_eq continuous_snd (hcont.comp continuous_fst)
      · exact isConnected_range (continuous_id.prodMk hcont)
    · exact graph_subset_continuousCompletion ψ
  refine ⟨hpass, hcont, ?_, hfix, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v] at h
  · rintro ⟨p, hp, hx0, hlow, hup⟩
    rw [hcomp_eq] at hp
    rcases hp with ⟨x, rfl⟩
    simp only at hx0 hlow hup
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hψx : ψ x = 0 := ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hneg))
      rw [hψx, mul_zero] at hlow
      have hx2 : 0 < x ^ 2 := sq_pos_of_neg hneg
      have hdiv : 0 < x ^ 2 / maxSingularValue HC := div_pos hx2 hmax_pos
      linarith
    · exact hx0 rfl
    · have hψx : ψ x = 999 * x := ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hpos) h)
      rw [hψx] at hup
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hpos
      have hmin_pos : 0 < minPosSingularValue HC := by linarith
      have hdiv : x ^ 2 / minPosSingularValue HC ≤ 300 * x ^ 2 := by
        rw [div_le_iff₀ hmin_pos]
        nlinarith
      nlinarith

/-- **Erratum 3 counterexample (`\label{cor:amplitude_bound_rfs}`, `main.tex` line 472)**:
For `P = 3`, `ḡ = ![-2/3, 1/3, 1/3]` (rank `2 < 3`), `χ₀ = 1/2`, and `v = ![2/3, -1/3, -1/3]`,
`v` is a nontrivial `3`-periodic fixed-point of `v = -H_{ḡ} rel_{1/2}(v)` whose amplitude
`‖v‖_∞ = 2/3` is strictly smaller than `‖g̃‖₁⁻¹ = 3/4` (since `H_{ḡ}† = H_{ḡ}` and `‖ḡ‖₁ = 4/3`),
disproving the unguarded lower bound in Corollary 1 (`\eqref{eq:bound_for_RFS}`). -/
theorem erratum3_counterexample :
    let gbar : Fin 3 → ℝ := ![-2 / 3, 1 / 3, 1 / 3]
    let v : Fin 3 → ℝ := ![2 / 3, -1 / 3, -1 / 3]
    v ≠ 0 ∧
      IsMatrixLureFixedPoint (Matrix.circulant gbar) (relayFn (1 / 2)) v ∧
      realVecLinftyNorm v < (realVecL1Norm (fun i ↦ (Matrix.circulant gbar).pinv i 0))⁻¹ := by
  intro gbar v
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.circulant gbar
  have hsub3 : ∀ a b : Fin 3,
      a - b = if a = b then 0 else if a = b + 1 then 1 else 2 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hHH : H * H = -H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, gbar, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.circulant_apply, hsub3] <;> norm_num
  have hHsymm : H.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [H, gbar, Fin.isValue, Matrix.circulant_apply]
  have hMP : Matrix.IsMoorePenroseInverse H H := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hHH, Matrix.neg_mul, hHH, neg_neg]
    · rw [hHH, Matrix.neg_mul, hHH, neg_neg]
    · rw [hHH]; exact hHsymm.neg
    · rw [hHH]; exact hHsymm.neg
  have hpinv : H.pinv = H := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hr0 : relayFn 2⁻¹ (2 / 3) = 1 := relayFn_of_gt (by norm_num) (by norm_num)
  have hr1 : relayFn 2⁻¹ (-1 / 3) = 0 := relayFn_of_mem_Icc (by norm_num) (by norm_num)
  have hnorm : realVecLinftyNorm v = 2 / 3 := by
    apply le_antisymm
    · rw [realVecLinftyNorm_le_iff _ (by norm_num)]
      intro i; fin_cases i <;> simp [v] <;> norm_num
    · calc (2 / 3 : ℝ) = |v 0| := by simp [v]; norm_num
        _ ≤ realVecLinftyNorm v := abs_le_realVecLinftyNorm v 0
  have hl1 : realVecL1Norm (fun i ↦ H.pinv i 0) = 4 / 3 := by
    have hcol : (fun i : Fin 3 ↦ H.pinv i 0) = gbar := by
      rw [hpinv]
      ext i; fin_cases i <;> simp [H, gbar, Fin.isValue, Matrix.circulant_apply]
    rw [hcol, realVecL1Norm_def]
    simp only [gbar, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [v] at h
  · rw [isMatrixLureFixedPoint_def]
    ext i; fin_cases i <;>
      simp [gbar, v, hr0, hr1, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.circulant_apply, hsub3] <;> norm_num
  · change realVecLinftyNorm v < (realVecL1Norm (fun i ↦ H.pinv i 0))⁻¹
    rw [hnorm, hl1]
    norm_num

end Papers.arxiv_2609_14336
