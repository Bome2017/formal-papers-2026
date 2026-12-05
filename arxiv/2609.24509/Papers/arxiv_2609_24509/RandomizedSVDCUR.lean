module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Thanasis, Erin Carson, "Error
   Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions",
   arXiv:2609.24509, https://arxiv.org/abs/2609.24509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Papers.arxiv_2609_24509.GaussianRangeFinder
public import Papers.arxiv_2609_24509.InexactCUR
public import Papers.arxiv_2609_24509.SpecificSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Mixed-Precision Error Bounds for Randomized SVD DEIM-CUR

Under standard Lean axioms, this module formalizes Section 5.2 (`specSVD.tex`) of Ioannis
Thanasis and Erin Carson, *Error Analysis and Precision Selection for Mixed-Precision
DEIM-CUR Decompositions* (`arXiv:2609.24509`), establishing finite-precision postprocessing
bounds (Connolly, Higham, and Pranesh, Theorem 2.5), singular-vector conditioning bounds,
explicit $(\theta, \varphi)$ constants combining the Halko–Martinsson–Tropp Gaussian
rangefinder, high-probability DEIM-CUR approximation guarantees, precision-selection rules,
and a joint `Fin 6` non-vacuity witness.

## Main declarations

* **Randomized SVD postprocessing (Subsection 5.2)**: `flSumMap`, `flMatMulMap`,
  `flRsvdQhat`, `flRsvdBhat`, `flRsvdShat`, `flRsvdWhat`, `flRsvdVhat`, `rsvdRoundingCoeff`,
  `rsvdLeftVecErr`, `l2_opNorm_le_frobenius_norm`, `frobenius_sub_flRsvdPostprocess_le`,
  `flRsvdWhat_conditioning_bounds`, `flRsvdVhat_conditioning_bounds`.
* **Randomized SVD $(\theta, \varphi)$, high-probability CUR, and witness**: `rsvdTheta`,
  `rsvdPhi`, `rsvdPhi_eq_sum_singularValues`, `frobenius_sub_rsvd_of_mem_hmtGoodEvent`,
  `l2_opNorm_sub_rsvd_of_mem_hmtGoodEvent`, `l2_opNorm_sub_curApprox_rsvd_of_mem_hmtGoodEvent`,
  `one_sub_le_measureReal_rsvd_inexact_svd`, `one_sub_le_measureReal_rsvd_curApprox`,
  `rsvd_precision_selection_bound`, `rsvd_cur_witness_fin_six`.

## Source correspondence

* `specSVD.tex`, Section 5.2 (lines 53–110):
  `\label{eq:errrsvd}` (`frobenius_sub_flRsvdPostprocess_le`), `\label{eq:AQQTA}` and
  $(\theta, \varphi)$ (`rsvdTheta`, `rsvdPhi`, `one_sub_le_measureReal_rsvd_inexact_svd`,
  `one_sub_le_measureReal_rsvd_curApprox`), `\label{eq:usvdcond2}` and singular-vector bounds
  (`rsvd_precision_selection_bound`, `flRsvdVhat_conditioning_bounds`,
  `flRsvdWhat_conditioning_bounds`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2609_24509

/-! ### 3. Finite-Precision Randomized SVD Postprocessing and Conditioning Bounds -/

section RsvdPostprocess

/-- Left-to-right floating-point summation induced by a scalar rounding map `fl : ℝ → ℝ`. -/
def flSumMap (fl : ℝ → ℝ) : {r : ℕ} → (Fin r → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => fl (flSumMap fl (Fin.init x) + x (Fin.last _))

/-- Conventional inner-product floating-point matrix multiplication induced by `fl : ℝ → ℝ`. -/
def flMatMulMap (fl : ℝ → ℝ) {I J : Type*} {r : ℕ}
    (A : Matrix I (Fin r) ℝ) (B : Matrix (Fin r) J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flSumMap fl fun s ↦ fl (A i s * B s j)

/-- Definitional entrywise formula for `flMatMulMap`. -/
@[simp, grind =]
theorem flMatMulMap_apply (fl : ℝ → ℝ) {I J : Type*} {r : ℕ}
    (A : Matrix I (Fin r) ℝ) (B : Matrix (Fin r) J ℝ) (i : I) (j : J) :
    flMatMulMap fl A B i j = flSumMap fl fun s ↦ fl (A i s * B s j) := by rfl

private def relErrMap (fl : ℝ → ℝ) (x : ℝ) : ℝ := if x = 0 then 0 else (fl x - x) / x

private lemma isFloatRound_nonneg {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x)) : 0 ≤ u := by
  obtain ⟨δ, hδ, _⟩ := (FloatingPoint.isFloatRound_iff u 0 (fl 0)).mp (hfl 0)
  exact (abs_nonneg δ).trans hδ

private lemma relErrMap_spec {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x)) (x : ℝ) :
    fl x = x * (1 + relErrMap fl x) ∧ |relErrMap fl x| ≤ u := by
  by_cases hx : x = 0
  · subst hx; obtain ⟨δ, hδ, h0⟩ := (FloatingPoint.isFloatRound_iff u 0 (fl 0)).mp (hfl 0)
    rw [zero_mul] at h0; simp [relErrMap, h0, (abs_nonneg δ).trans hδ]
  · refine ⟨by simp [relErrMap, hx]; field_simp; ring, ?_⟩
    simp only [relErrMap, hx, ↓reduceIte, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (hfl x).abs_sub_le

private def flSumMapEta (fl : ℝ → ℝ) : {r : ℕ} → (Fin r → ℝ) → Fin r → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, x => Fin.snoc (flSumMapEta fl (Fin.init x))
      (relErrMap fl (flSumMap fl (Fin.init x) + x (Fin.last _)))

private lemma flSumMap_eq_flSum {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x)) :
    ∀ {r : ℕ} (x : Fin r → ℝ),
      flSumMap fl x = FloatingPoint.flSum x (flSumMapEta fl x) ∧
        ∀ s : Fin r, |flSumMapEta fl x s| ≤ u
  | 0, _ => ⟨by simp [flSumMap], fun s ↦ s.elim0⟩
  | 1, _ => ⟨by simp [flSumMap], fun _ ↦ by simp [flSumMapEta, isFloatRound_nonneg hfl]⟩
  | _ + 2, x => by
    obtain ⟨ih_eq, ih_le⟩ := flSumMap_eq_flSum hfl (Fin.init x)
    obtain ⟨heq_last, hle_last⟩ := relErrMap_spec hfl (flSumMap fl (Fin.init x) + x (Fin.last _))
    refine ⟨?_, fun s ↦ s.lastCases (by simpa [flSumMapEta] using hle_last)
      fun i ↦ by simpa [flSumMapEta] using ih_le i⟩
    simp only [flSumMap]
    rw [heq_last, FloatingPoint.flSum_succ_succ, flSumMapEta, Fin.init_snoc, Fin.snoc_last, ih_eq]

private lemma abs_flMatMulMap_sub_mul_le_norm {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x))
    {I J : Type*} {r : ℕ} (A : Matrix I (Fin r) ℝ) (B : Matrix (Fin r) J ℝ) (i : I) (j : J) :
    |(flMatMulMap fl A B - A * B) i j| ≤
      ((1 + u) ^ r - 1) * ‖WithLp.toLp 2 (fun s ↦ A i s)‖ * ‖WithLp.toLp 2 (fun s ↦ B s j)‖ := by
  let δ : Fin r → ℝ := fun s ↦ relErrMap fl (A i s * B s j)
  let p : Fin r → ℝ := fun s ↦ A i s * B s j * (1 + δ s)
  obtain ⟨hsum_eq, hη⟩ := flSumMap_eq_flSum hfl p
  have hfl_eq : flMatMulMap fl A B i j = FloatingPoint.flDot (fun s ↦ A i s) (fun s ↦ B s j)
      δ (flSumMapEta fl p) := by
    rw [flMatMulMap_apply, show (fun s ↦ fl (A i s * B s j)) = p from
      funext fun s ↦ (relErrMap_spec hfl (A i s * B s j)).1, hsum_eq, FloatingPoint.flDot_def]
  rw [Matrix.sub_apply, abs_sub_comm, Matrix.mul_apply, hfl_eq]
  exact FloatingPoint.abs_dot_sub_flDot_le_norm
    (WithLp.toLp 2 fun s ↦ A i s) (WithLp.toLp 2 fun s ↦ B s j) δ (flSumMapEta fl p)
    (isFloatRound_nonneg hfl) (fun s ↦ (relErrMap_spec hfl _).2) hη

private lemma one_add_pow_sub_one_le_highamGamma (r : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hru : (r : ℝ) * u < 1) : (1 + u) ^ r - 1 ≤ highamGamma r u := by
  have hle : ∀ q : ℕ, (q : ℝ) * u < 1 → (1 + u) ^ q ≤ 1 / (1 - (q : ℝ) * u) := by
    intro q; induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hqu
      have hqu' : (q : ℝ) * u < 1 := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hu) hqu
      calc (1 + u) ^ (q + 1) = (1 + u) ^ q * (1 + u) := pow_succ (1 + u) q
        _ ≤ (1 / (1 - (q : ℝ) * u)) * (1 + u) := mul_le_mul_of_nonneg_right (ih hqu') (by linarith)
        _ = (1 + u) / (1 - (q : ℝ) * u) := by ring
        _ ≤ 1 / (1 - ((q + 1 : ℕ) : ℝ) * u) := by
            rw [div_le_div_iff₀ (sub_pos.mpr hqu') (sub_pos.mpr hqu), Nat.cast_add, Nat.cast_one]
            nlinarith [sq_nonneg u]
  have hpos : 0 < 1 - (r : ℝ) * u := sub_pos.mpr hru
  have hid : 1 / (1 - (r : ℝ) * u) - 1 = highamGamma r u := by
    rw [highamGamma_def]; field_simp [hpos.ne']; ring
  linarith [hle r hru]

/-- Rounded rangefinder factor `\widehat{Q} = Q.map fl` in finite-precision randomized SVD. -/
def flRsvdQhat (fl : ℝ → ℝ) {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Q.map fl

/-- Projected matrix `\widehat{B} = \mathrm{fl}(\widehat{Q}^{\mathsf{T}} A)` in Algorithm 2.2 of
Connolly, Higham, and Pranesh. -/
def flRsvdBhat (fl : ℝ → ℝ) {m n k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  flMatMulMap fl (flRsvdQhat fl Q)ᵀ A

/-- Computed diagonal singular-value factor `\widehat{S}_k` from the exact thin SVD of
`flRsvdBhat fl Q A` (`k ≤ n`). -/
def flRsvdShat (fl : ℝ → ℝ) {m n k : ℕ} (hkn : k ≤ n) (Q : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j : Fin k ↦
    (Matrix.canonicalThinSVD (flRsvdBhat fl Q A)).s (finCongr (Nat.min_eq_left hkn).symm j)

/-- Computed right singular-vector factor `\widehat{W}_k` from the exact thin SVD of
`flRsvdBhat fl Q A` (`k ≤ n`). -/
def flRsvdWhat (fl : ℝ → ℝ) {m n k : ℕ} (hkn : k ≤ n) (Q : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  (Matrix.canonicalThinSVD (flRsvdBhat fl Q A)).V.submatrix id
    (finCongr (Nat.min_eq_left hkn).symm)

/-- Computed left singular-vector factor `\widehat{V}_k = \mathrm{fl}(\widehat{Q} U_B)` in
Algorithm 2.2 of Connolly, Higham, and Pranesh (`k ≤ n`). -/
def flRsvdVhat (fl : ℝ → ℝ) {m n k : ℕ} (hkn : k ≤ n) (Q : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  flMatMulMap fl (flRsvdQhat fl Q)
    ((Matrix.canonicalThinSVD (flRsvdBhat fl Q A)).U.submatrix id
      (finCongr (Nat.min_eq_left hkn).symm))

/-- Connolly–Higham–Pranesh relative Frobenius rounding coefficient
`(1 + √k) \widetilde{\gamma}_{m k}^S + √k \gamma_n^S (1 + \widetilde{\gamma}_{m n}^S) +
√k (\widetilde{\gamma}_{m n}^S)^2`. -/
def rsvdRoundingCoeff (c m n k : ℕ) (u_S : ℝ) : ℝ :=
  (1 + Real.sqrt k) * highamGammaTilde c (m * k) u_S +
    Real.sqrt k * highamGamma n u_S * (1 + highamGammaTilde c (m * n) u_S) +
    Real.sqrt k * (highamGammaTilde c (m * n) u_S) ^ 2

/-- Definitional expansion of `rsvdRoundingCoeff`. -/
theorem rsvdRoundingCoeff_def (c m n k : ℕ) (u_S : ℝ) :
    rsvdRoundingCoeff c m n k u_S =
      (1 + Real.sqrt k) * highamGammaTilde c (m * k) u_S +
        Real.sqrt k * highamGamma n u_S * (1 + highamGammaTilde c (m * n) u_S) +
        Real.sqrt k * (highamGammaTilde c (m * n) u_S) ^ 2 := by rfl

/-- At exact arithmetic `u_S = 0`, `rsvdRoundingCoeff` vanishes. -/
@[simp, grind =]
theorem rsvdRoundingCoeff_zero_right (c m n k : ℕ) :
    rsvdRoundingCoeff c m n k 0 = 0 := by simp [rsvdRoundingCoeff_def]

/-- Nonnegativity of `rsvdRoundingCoeff` under `1 ≤ c`, `k ≤ n`, `1 ≤ m`, `0 ≤ u_S`, and
`((c * (m * n) : ℕ) : ℝ) * u_S < 1`. -/
theorem rsvdRoundingCoeff_nonneg {c m n k : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hkn : k ≤ n)
    {u_S : ℝ} (hu : 0 ≤ u_S) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1) :
    0 ≤ rsvdRoundingCoeff c m n k u_S := by
  have hmk_le : c * (m * k) ≤ c * (m * n) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left m hkn)
  have hn_le : n ≤ c * (m * n) := by
    calc n = 1 * (1 * n) := by ring
      _ ≤ c * (m * n) := Nat.mul_le_mul hc (Nat.mul_le_mul_right n hm)
  have h1 := highamGammaTilde_nonneg c (m * k) hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk_le) hu) hcmn)
  have h2 := highamGamma_nonneg n hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le) hu) hcmn)
  have h3 := highamGammaTilde_nonneg c (m * n) hu hcmn
  rw [rsvdRoundingCoeff_def]; positivity

/-- Left singular-vector forward error bound `√k u_S + k \gamma_k(u_S) (1 + u_S)` for
`flRsvdVhat`. -/
def rsvdLeftVecErr (k : ℕ) (u_S : ℝ) : ℝ :=
  Real.sqrt k * u_S + (k : ℝ) * highamGamma k u_S * (1 + u_S)

/-- Definitional expansion of `rsvdLeftVecErr`. -/
theorem rsvdLeftVecErr_def (k : ℕ) (u_S : ℝ) :
    rsvdLeftVecErr k u_S = Real.sqrt k * u_S + (k : ℝ) * highamGamma k u_S * (1 + u_S) := by rfl

/-- `rsvdLeftVecErr k 0 = 0`. -/
@[simp, grind =]
theorem rsvdLeftVecErr_zero_right (k : ℕ) : rsvdLeftVecErr k 0 = 0 := by simp [rsvdLeftVecErr_def]

/-- Nonnegativity of `rsvdLeftVecErr k u_S` when `0 ≤ u_S` and `k * u_S < 1`. -/
theorem rsvdLeftVecErr_nonneg {k : ℕ} {u_S : ℝ} (hu : 0 ≤ u_S) (hku : (k : ℝ) * u_S < 1) :
    0 ≤ rsvdLeftVecErr k u_S := by
  have := highamGamma_nonneg k hu hku; rw [rsvdLeftVecErr_def]; positivity

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_eq_sqrt_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, M i j ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg M), frobenius_norm_sq_eq_sum_sq]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- The Euclidean spectral norm of any real matrix is bounded above by its Frobenius norm. -/
theorem l2_opNorm_le_frobenius_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_eq_sqrt_sum_sq]; exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries M

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_opNorm_mul {r d q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (X : Matrix (Fin d) (Fin q) ℝ) :
    ‖T * X‖ ≤ ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, frobenius_norm_sq_eq_sum_sq,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a j ↦ X a j ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let vj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a ↦ X a j)
  have hcol : ∑ i : Fin r, (T * X) i j ^ 2 = ‖T.toEuclideanLin.toContinuousLinearMap vj‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ((T * X) i j) ^ 2 = ((T *ᵥ vj.ofLp) i) ^ 2
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, vj]
  rw [hcol, ← EuclideanSpace.real_norm_sq_eq vj, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm T.toEuclideanLin.toContinuousLinearMap vj) 2

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_of_isUnitaryCols {m k p : ℕ} (hk : 1 ≤ k)
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) (M : Matrix (Fin k) (Fin p) ℝ) :
    ‖Q * M‖ ≤ ‖M‖ := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h1 : ‖Q.toEuclideanLin.toContinuousLinearMap‖ = 1 := l2_opNorm_eq_one_of_isUnitaryCols hQ
  simpa only [h1, one_mul] using frobenius_norm_mul_le_opNorm_mul Q M

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose_mul_le_of_isUnitaryCols {m k n : ℕ} (hk : 1 ≤ k)
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Qᵀ * A‖ ≤ ‖A‖ := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h1 : ‖Qᵀ.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    open scoped Matrix.Norms.L2Operator in
    change ‖Qᵀ‖ = 1; rw [Matrix.l2_opNorm_transpose]; exact l2_opNorm_eq_one_of_isUnitaryCols hQ
  simpa only [h1, one_mul] using frobenius_norm_mul_le_opNorm_mul Qᵀ A

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_isUnitaryCols_eq_sqrt {m k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) : ‖Q‖ = Real.sqrt k := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg k)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hQtQ, Real.sq_sqrt (Nat.cast_nonneg k)]
  simp [Matrix.trace]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_map_fl_sub_le {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x))
    {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ‖M.map fl - M‖ ≤ u * ‖M‖ := by
  have hu : 0 ≤ u := isFloatRound_nonneg hfl
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg M))).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa only [Matrix.sub_apply, Matrix.map_apply, sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hfl (M i j)).abs_sub_le 2

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_flMatMulMap_sub_mul_le {u : ℝ} {fl : ℝ → ℝ}
    (hfl : ∀ x, FloatingPoint.IsFloatRound u x (fl x)) {p r q : ℕ} (hru : (r : ℝ) * u < 1)
    (X : Matrix (Fin p) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ) :
    ‖flMatMulMap fl X Y - X * Y‖ ≤ highamGamma r u * ‖X‖ * ‖Y‖ := by
  have hu : 0 ≤ u := isFloatRound_nonneg hfl
  have hγ_nn := highamGamma_nonneg r hu hru
  have hpow_le := one_add_pow_sub_one_le_highamGamma r hu hru
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  have hentry (i : Fin p) (j : Fin q) :
      ((flMatMulMap fl X Y - X * Y) i j) ^ 2 ≤
        (highamGamma r u ^ 2 * ∑ s : Fin r, X i s ^ 2) * ∑ s : Fin r, Y s j ^ 2 := by
    have h1 := (abs_flMatMulMap_sub_mul_le_norm hfl X Y i j).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq] at hsq; exact hsq
  calc ∑ i : Fin p, ∑ j : Fin q, ((flMatMulMap fl X Y - X * Y) i j) ^ 2
      ≤ ∑ i : Fin p, ∑ j : Fin q,
          (highamGamma r u ^ 2 * ∑ s : Fin r, X i s ^ 2) * ∑ s : Fin r, Y s j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (∑ i : Fin p, highamGamma r u ^ 2 * ∑ s : Fin r, X i s ^ 2) *
          ∑ j : Fin q, ∑ s : Fin r, Y s j ^ 2 :=
        (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm).trans
          (Finset.sum_mul _ _ _).symm
    _ = (highamGamma r u * ‖X‖ * ‖Y‖) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm (f := fun j s ↦ Y s j ^ 2),
          ← frobenius_norm_sq_eq_sum_sq, ← frobenius_norm_sq_eq_sum_sq]; ring

private lemma rsvd_quad_scalar_le {s u a b d G g : ℝ}
    (hs1 : 1 ≤ s) (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hG0 : 0 ≤ G) (huG : u ≤ G) (haG : a ≤ G) (hbG : b ≤ G) (hdG : d ≤ G) (hGg : 3 * G ≤ g) :
    a ^ 2 + b * (u + (1 + u) * a) + s * d * (u + (1 + u) * a + (1 + u) ^ 2 * b) ≤ s * g ^ 2 := by
  have hp1 : a ^ 2 ≤ s * G ^ 2 := by have := pow_le_pow_left₀ ha0 haG 2; nlinarith
  have h43 : (1 + u) * a ≤ (4 / 3 : ℝ) * G := mul_le_mul (by linarith) haG ha0 (by norm_num)
  have hp2 : b * (u + (1 + u) * a) ≤ (7 / 3 : ℝ) * s * G ^ 2 := by
    have := mul_le_mul hbG (by linarith : u + (1 + u) * a ≤ (7 / 3 : ℝ) * G) (by positivity) hG0
    nlinarith
  have hp3 : s * d * (u + (1 + u) * a + (1 + u) ^ 2 * b) ≤ (37 / 9 : ℝ) * s * G ^ 2 := by
    have hb16 : (1 + u) ^ 2 * b ≤ (16 / 9 : ℝ) * G :=
      mul_le_mul (by nlinarith) hbG hb0 (by norm_num)
    have hd_in := mul_le_mul hdG
      (by linarith : u + (1 + u) * a + (1 + u) ^ 2 * b ≤ (37 / 9 : ℝ) * G) (by positivity) hG0
    nlinarith [mul_le_mul_of_nonneg_left hd_in (by linarith : 0 ≤ s)]
  have hG2 : 9 * G ^ 2 ≤ g ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * G) hGg 2; linarith
  have hsG : (67 / 9 : ℝ) * s * G ^ 2 ≤ s * g ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hG2 (by linarith : 0 ≤ s)]
  linarith

private lemma rsvd_algebraic_rounding_le {c m n k : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k)
    (hkm : k ≤ m) (hkn : k ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (hcmn : ((c * (m * n) : ℕ) : ℝ) * u < 1) :
    let γm := highamGamma m u; let γk := highamGamma k u
    (2 * Real.sqrt k * u + (Real.sqrt k * u) ^ 2) +
      (1 + Real.sqrt k * u) * (Real.sqrt k * γm * (1 + u)) +
      γk * (Real.sqrt k * (1 + u)) * (1 + Real.sqrt k * u + Real.sqrt k * γm * (1 + u)) ≤
      rsvdRoundingCoeff c m n k u := by
  intro γm γk
  have hm : 1 ≤ m := hk.trans hkm; have hn : 1 ≤ n := hk.trans hkn
  have hmn_ge1 : 1 ≤ m * n := Nat.mul_pos hm hn
  have h3_le : 3 ≤ c * (m * n) := by
    calc 3 = 3 * 1 := by ring
      _ ≤ c * (m * n) := Nat.mul_le_mul hc hmn_ge1
  have hu3 : u ≤ 1 / 3 := by
    have := mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr h3_le) hu; linarith
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk)
  have hsqrt_k_le : Real.sqrt k ≤ (k : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; nlinarith
  have hmk_le : c * (m * k) ≤ c * (m * n) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left m hkn)
  have hmk_u := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk_le) hu) hcmn
  have hm_le_cmk : m ≤ c * (m * k) := by
    calc m = 1 * (m * 1) := by ring
      _ ≤ c * (m * k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left m hk)
  have hn_le_cmn : n ≤ c * (m * n) := by
    calc n = 1 * (1 * n) := by ring
      _ ≤ c * (m * n) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hm)
  have hn_u := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le_cmn) hu) hcmn
  have hm_u := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm_le_cmk.trans hmk_le)) hu) hcmn
  have hk_u := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hu) hn_u
  set G : ℝ := ((m * n : ℕ) : ℝ) * u / (1 - ((c * (m * n) : ℕ) : ℝ) * u)
  have hden_cmn : 0 < 1 - ((c * (m * n) : ℕ) : ℝ) * u := sub_pos.mpr hcmn
  have hG_nn : 0 ≤ G := div_nonneg (by positivity) hden_cmn.le
  have hdiv_le_G {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ ((m * n : ℕ) : ℝ))
      (hbc : b ≤ ((c * (m * n) : ℕ) : ℝ)) (hbu : b * u < 1) : a * u / (1 - b * u) ≤ G := by
    dsimp only [G]; rw [div_le_div_iff₀ (sub_pos.mpr hbu) hden_cmn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha hu)
      (by have := mul_le_mul_of_nonneg_right hbc hu; linarith) hden_cmn.le (by positivity)
  have hk_mn : (k : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
    exact_mod_cast hkn.trans (Nat.le_mul_of_pos_left n hm)
  have h0u : (0 : ℝ) * u < 1 := by norm_num
  have hu_le_G : u ≤ G := by
    simpa using hdiv_le_G zero_le_one (Nat.one_le_cast.mpr hmn_ge1) (by positivity) h0u
  have hku_le_G : Real.sqrt k * u ≤ G := by
    simpa using hdiv_le_G (Real.sqrt_nonneg k) (hsqrt_k_le.trans hk_mn) (by positivity) h0u
  have hkγm_le_G : Real.sqrt k * γm ≤ G := by
    have ha_mn : Real.sqrt k * (m : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_comm (Real.sqrt k) (m : ℝ) ▸
        mul_le_mul_of_nonneg_left (hsqrt_k_le.trans (Nat.cast_le.mpr hkn)) (Nat.cast_nonneg m)
    simpa only [γm, highamGamma_def, mul_assoc, mul_div_assoc'] using
      hdiv_le_G (by positivity) ha_mn (Nat.cast_le.mpr (hm_le_cmk.trans hmk_le)) hm_u
  have hγk_le_G : γk ≤ G := by
    dsimp only [γk]; rw [highamGamma_def]
    exact hdiv_le_G (Nat.cast_nonneg k) hk_mn (Nat.cast_le.mpr (hkn.trans hn_le_cmn)) hk_u
  have h3G : 3 * G ≤ highamGammaTilde c (m * n) u := by
    have hcG : (c : ℝ) * G = highamGammaTilde c (m * n) u := by
      dsimp only [G]; rw [highamGammaTilde_eq_div, mul_div_assoc']; congr 1 <;> (push_cast; ring)
    exact (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr hc) hG_nn).trans_eq hcG
  have hlin1 : 2 * Real.sqrt k * u + Real.sqrt k * γm ≤
      (1 + Real.sqrt k) * highamGammaTilde c (m * k) u := by
    have h2k_cmk : 2 * Real.sqrt k ≤ ((c * (m * k) : ℕ) : ℝ) := by
      have h2k_3mk : 2 * k ≤ c * (m * k) :=
        (show 2 * k ≤ 3 * (1 * k) by omega).trans (Nat.mul_le_mul hc (Nat.mul_le_mul_right k hm))
      calc 2 * Real.sqrt k ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ ((c * (m * k) : ℕ) : ℝ) := Nat.cast_le.mpr h2k_3mk
    have h2k_le : 2 * Real.sqrt k * u ≤ highamGammaTilde c (m * k) u := by
      rw [highamGammaTilde_def]
      exact (mul_le_mul_of_nonneg_right h2k_cmk hu).trans (le_highamGamma (c * (m * k)) hu hmk_u)
    have hγm_le : Real.sqrt k * γm ≤ Real.sqrt k * highamGammaTilde c (m * k) u := by
      rw [highamGammaTilde_def]
      exact mul_le_mul_of_nonneg_left (highamGamma_mono_nat hm_le_cmk hu hmk_u) (Real.sqrt_nonneg k)
    linarith
  have hlin2 := mul_le_mul_of_nonneg_left (highamGamma_mono_nat hkn hu hn_u) (Real.sqrt_nonneg k)
  have hquad := rsvd_quad_scalar_le hsqrt_k_ge1 hu hu3 (by positivity)
    (mul_nonneg (Real.sqrt_nonneg k) (highamGamma_nonneg m hu hm_u))
    hG_nn hu_le_G hku_le_G hkγm_le_G hγk_le_G h3G
  have hmid_nn := mul_nonneg (mul_nonneg (Real.sqrt_nonneg k) (highamGamma_nonneg n hu hn_u))
    (highamGammaTilde_nonneg c (m * n) hu hcmn)
  rw [rsvdRoundingCoeff_def]
  linarith [show (2 * Real.sqrt k * u + (Real.sqrt k * u) ^ 2) +
      (1 + Real.sqrt k * u) * (Real.sqrt k * γm * (1 + u)) +
      γk * (Real.sqrt k * (1 + u)) * (1 + Real.sqrt k * u + Real.sqrt k * γm * (1 + u)) =
    (2 * Real.sqrt k * u + Real.sqrt k * γm) + Real.sqrt k * γk +
      ((Real.sqrt k * u) ^ 2 + (Real.sqrt k * γm) * (u + (1 + u) * (Real.sqrt k * u)) +
        Real.sqrt k * γk *
          (u + (1 + u) * (Real.sqrt k * u) + (1 + u) ^ 2 * (Real.sqrt k * γm))) by ring]

private lemma isUnitaryCols_submatrix_finCongr {d k r : ℕ} (hkr : k = r)
    {M : Matrix (Fin d) (Fin r) ℝ} (hM : M.IsOrthonormalCols) :
    (M.submatrix id (finCongr hkr)).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hgram := Matrix.isOrthonormalCols_iff.mp hM
  ext a b; have hab := congrFun (congrFun hgram (finCongr hkr a)) (finCongr hkr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(finCongr hkr).injective.eq_iff] using hab

open scoped Matrix.Norms.Frobenius in
/-- **Connolly–Higham–Pranesh finite-precision randomized SVD error bound**:
for any scalar rounding map `fl` satisfying `IsFloatRound u_S`, any matrix `A : Matrix (Fin m)
(Fin n) ℝ`, and any `m × k` orthonormal-column factor `Q` (`3 ≤ c`, `1 ≤ k`, `k ≤ m`, `k ≤ n`,
`c m n u_S < 1`), the finite-precision postprocessed factors `Vhat_k, Shat_k, What_k` (with exact
`k × n` small SVD) satisfy
`‖A - Vhat_k * Shat_k * What_kᵀ‖_F ≤ ‖A - Q * Qᵀ * A‖_F + rsvdRoundingCoeff c m n k u_S * ‖A‖_F`.
-/
theorem frobenius_sub_flRsvdPostprocess_le
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    (A : Matrix (Fin m) (Fin n) ℝ) {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) :
    ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
      ‖A - Q * Qᵀ * A‖ + rsvdRoundingCoeff c m n k u_S * ‖A‖ := by
  have hu : 0 ≤ u_S := isFloatRound_nonneg hfl; have hm : 1 ≤ m := hk.trans hkm
  have hm_u : (m : ℝ) * u_S < 1 := by
    have : m ≤ c * (m * n) := (show m = 1 * (m * 1) by ring).trans_le
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left m (hk.trans hkn)))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) hu) hcmn
  have hk_u : (k : ℝ) * u_S < 1 := by
    have : k ≤ c * (m * n) := (show k ≤ 1 * (1 * n) by simpa using hkn).trans
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hm))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) hu) hcmn
  let Qhat := flRsvdQhat fl Q; let ΔQ := Qhat - Q
  let Bhat := flRsvdBhat fl Q A; let ΔB := Bhat - Qhatᵀ * A
  let D_B := Matrix.canonicalThinSVD Bhat
  have hD_B : D_B.IsOrderedThinSVD Bhat := Matrix.isOrderedThinSVD_canonicalThinSVD Bhat
  let e_kn : Fin k ≃ Fin (min k n) := finCongr (Nat.min_eq_left hkn).symm
  let U_B : Matrix (Fin k) (Fin k) ℝ := D_B.U.submatrix id e_kn
  let Shat_k := flRsvdShat fl hkn Q A; let What_k := flRsvdWhat fl hkn Q A
  let Vhat_k := flRsvdVhat fl hkn Q A; let ΔV_mul := Vhat_k - Qhat * U_B
  have hBhat_fac : U_B * Shat_k * What_kᵀ = Bhat := by
    ext i j; conv_rhs => rw [hD_B.1.2.2.2, CompactSVD.eval_def]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e_kn _ _ fun r ↦ by
      simp [U_B, Shat_k, What_k, Bhat, flRsvdShat, flRsvdWhat, D_B, e_kn, Matrix.mul_diagonal]
  have hUB_unit := isUnitaryCols_submatrix_finCongr (Nat.min_eq_left hkn).symm hD_B.1.1
  have hWhat_unit := isUnitaryCols_submatrix_finCongr (Nat.min_eq_left hkn).symm hD_B.1.2.1
  have hQ_frob : ‖Q‖ = Real.sqrt k := frobenius_norm_isUnitaryCols_eq_sqrt hQ
  have hΔQ : ‖ΔQ‖ ≤ Real.sqrt k * u_S := by
    simpa only [ΔQ, Qhat, flRsvdQhat, hQ_frob, mul_comm u_S] using
      frobenius_norm_map_fl_sub_le hfl Q
  have hQh_eq : Qhat = Q + ΔQ := by ext i j; simp [ΔQ]
  have hQhat_frob : ‖Qhat‖ ≤ Real.sqrt k * (1 + u_S) := by
    have ht := norm_add_le Q ΔQ; rw [← hQh_eq, hQ_frob] at ht; linarith
  have hQtA_le : ‖Qᵀ * A‖ ≤ ‖A‖ := frobenius_norm_transpose_mul_le_of_isUnitaryCols hk hQ A
  have hQQt_diff : ‖Qhat * Qhatᵀ * A - Q * Qᵀ * A‖ ≤
      (2 * Real.sqrt k * u_S + (Real.sqrt k * u_S) ^ 2) * ‖A‖ := by
    have hsplit : Qhat * Qhatᵀ * A - Q * Qᵀ * A =
        Q * (ΔQᵀ * A) + ΔQ * (Qᵀ * A) + ΔQ * (ΔQᵀ * A) := by
      rw [hQh_eq, Matrix.transpose_add]
      ext i j; simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; ring
    have h1 : ‖Q * (ΔQᵀ * A)‖ ≤ Real.sqrt k * u_S * ‖A‖ :=
      (frobenius_norm_mul_le_of_isUnitaryCols hk hQ _).trans
        ((Matrix.frobenius_norm_mul ΔQᵀ A).trans
          (by rw [frobenius_norm_transpose]; exact mul_le_mul_of_nonneg_right hΔQ (norm_nonneg A)))
    have h2 : ‖ΔQ * (Qᵀ * A)‖ ≤ Real.sqrt k * u_S * ‖A‖ :=
      (Matrix.frobenius_norm_mul ΔQ (Qᵀ * A)).trans
        (mul_le_mul hΔQ hQtA_le (norm_nonneg _) (by positivity))
    have h3 : ‖ΔQ * (ΔQᵀ * A)‖ ≤ (Real.sqrt k * u_S) ^ 2 * ‖A‖ := by
      have hm := (Matrix.frobenius_norm_mul ΔQ (ΔQᵀ * A)).trans
        (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul ΔQᵀ A) (norm_nonneg ΔQ))
      rw [frobenius_norm_transpose] at hm
      exact hm.trans ((mul_le_mul hΔQ (mul_le_mul_of_nonneg_right hΔQ (norm_nonneg A))
        (by positivity) (by positivity)).trans_eq (by ring))
    rw [hsplit]
    linarith [norm_add_le (Q * (ΔQᵀ * A) + ΔQ * (Qᵀ * A)) (ΔQ * (ΔQᵀ * A)),
      norm_add_le (Q * (ΔQᵀ * A)) (ΔQ * (Qᵀ * A))]
  have hΔB : ‖ΔB‖ ≤ Real.sqrt k * highamGamma m u_S * (1 + u_S) * ‖A‖ := by
    have h := frobenius_flMatMulMap_sub_mul_le hfl hm_u Qhatᵀ A
    rw [frobenius_norm_transpose] at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQhat_frob (highamGamma_nonneg m hu hm_u))
      (norm_nonneg A)).trans_eq (by ring))
  have hQhat_ΔB : ‖Qhat * ΔB‖ ≤
      (1 + Real.sqrt k * u_S) * (Real.sqrt k * highamGamma m u_S * (1 + u_S)) * ‖A‖ := by
    rw [show Qhat * ΔB = Q * ΔB + ΔQ * ΔB by rw [hQh_eq, Matrix.add_mul]]
    have h1 := frobenius_norm_mul_le_of_isUnitaryCols hk hQ ΔB
    have h2 := (Matrix.frobenius_norm_mul ΔQ ΔB).trans
      (mul_le_mul_of_nonneg_right hΔQ (norm_nonneg ΔB))
    have h3 := mul_le_mul_of_nonneg_left hΔB (by positivity : 0 ≤ 1 + Real.sqrt k * u_S)
    linarith [norm_add_le (Q * ΔB) (ΔQ * ΔB)]
  have hBhat_frob : ‖Bhat‖ ≤
      (1 + Real.sqrt k * u_S + Real.sqrt k * highamGamma m u_S * (1 + u_S)) * ‖A‖ := by
    have hB_split : Bhat = Qᵀ * A + ΔQᵀ * A + ΔB := by
      have hQtA_add : Qhatᵀ * A = Qᵀ * A + ΔQᵀ * A := by
        rw [hQh_eq, Matrix.transpose_add, Matrix.add_mul]
      ext i j; have h := congrFun (congrFun hQtA_add i) j
      simp only [ΔB, Matrix.sub_apply, Matrix.add_apply] at h ⊢; linarith
    have hΔQtA : ‖ΔQᵀ * A‖ ≤ Real.sqrt k * u_S * ‖A‖ :=
      (Matrix.frobenius_norm_mul ΔQᵀ A).trans
        (by rw [frobenius_norm_transpose]; exact mul_le_mul_of_nonneg_right hΔQ (norm_nonneg A))
    rw [hB_split]
    linarith [norm_add_le (Qᵀ * A + ΔQᵀ * A) ΔB, norm_add_le (Qᵀ * A) (ΔQᵀ * A)]
  have hUB_col_norm (j : Fin k) : ‖WithLp.toLp 2 (fun s : Fin k ↦ U_B s j)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    have hUB_u : U_B.IsUnitaryCols := hUB_unit
    have hjj := congrFun (congrFun (show U_Bᵀ * U_B = 1 by
      simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hUB_u) j) j
    simpa [Matrix.mul_apply, sq] using hjj
  have hΔV_S_W : ‖ΔV_mul * Shat_k * What_kᵀ‖ ≤
      highamGamma k u_S * (Real.sqrt k * (1 + u_S)) *
        (1 + Real.sqrt k * u_S + Real.sqrt k * highamGamma m u_S * (1 + u_S)) * ‖A‖ := by
    have hW_drop : ‖ΔV_mul * Shat_k * What_kᵀ‖ ≤ ‖ΔV_mul * Shat_k‖ := by
      rw [← frobenius_norm_transpose (ΔV_mul * Shat_k * What_kᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      exact (frobenius_norm_mul_le_of_isUnitaryCols hk hWhat_unit _).trans_eq
        (frobenius_norm_transpose _)
    have hγk_nn := highamGamma_nonneg k hu hk_u
    have hpow_le := one_add_pow_sub_one_le_highamGamma k hu hk_u
    have hB_sum : ∑ j : Fin k, (D_B.s (e_kn j)) ^ 2 = ‖Bhat‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, ← hD_B.1.sum_sq_eq_sum_sq_entries]
      exact Fintype.sum_equiv e_kn _ _ fun _ ↦ rfl
    have hstep1 : ‖ΔV_mul * Shat_k‖ ≤ highamGamma k u_S * ‖Qhat‖ * ‖Bhat‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [frobenius_norm_sq_eq_sum_sq]
      have hentry (i : Fin m) (j : Fin k) :
          ((ΔV_mul * Shat_k) i j) ^ 2 ≤
            (highamGamma k u_S ^ 2 * ∑ s : Fin k, Qhat i s ^ 2) * (D_B.s (e_kn j)) ^ 2 := by
        have hdiag : (ΔV_mul * Shat_k) i j = ΔV_mul i j * D_B.s (e_kn j) := by
          simp [Shat_k, flRsvdShat, D_B, Bhat, e_kn, Matrix.mul_diagonal]
        have hdot := abs_flMatMulMap_sub_mul_le_norm hfl Qhat U_B i j
        rw [hUB_col_norm j, mul_one] at hdot
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (hdot.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))) 2
        rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq] at hsq
        rw [hdiag, mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      calc ∑ i : Fin m, ∑ j : Fin k, ((ΔV_mul * Shat_k) i j) ^ 2
          ≤ ∑ i : Fin m, ∑ j : Fin k,
              (highamGamma k u_S ^ 2 * ∑ s : Fin k, Qhat i s ^ 2) * (D_B.s (e_kn j)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = (∑ i : Fin m, highamGamma k u_S ^ 2 * ∑ s : Fin k, Qhat i s ^ 2) *
              ∑ j : Fin k, (D_B.s (e_kn j)) ^ 2 :=
            (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm).trans
              (Finset.sum_mul _ _ _).symm
        _ = (highamGamma k u_S * ‖Qhat‖ * ‖Bhat‖) ^ 2 := by
            rw [← Finset.mul_sum, ← frobenius_norm_sq_eq_sum_sq, hB_sum]; ring
    exact (hW_drop.trans hstep1).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hQhat_frob hγk_nn) hBhat_frob
        (norm_nonneg Bhat) (by positivity)).trans_eq (by ring))
  have htotal_split : A - Vhat_k * Shat_k * What_kᵀ =
      (A - Q * Qᵀ * A) - (Qhat * Qhatᵀ * A - Q * Qᵀ * A) - Qhat * ΔB -
        ΔV_mul * Shat_k * What_kᵀ := by
    have hV : Vhat_k = Qhat * U_B + ΔV_mul := by ext i j; simp [ΔV_mul]
    have hB : Bhat = Qhatᵀ * A + ΔB := by ext i j; simp [ΔB]
    rw [hV, Matrix.add_mul, Matrix.add_mul, show Qhat * U_B * Shat_k * What_kᵀ =
      Qhat * (U_B * Shat_k * What_kᵀ) by simp only [Matrix.mul_assoc], hBhat_fac, hB,
      Matrix.mul_add, ← Matrix.mul_assoc Qhat Qhatᵀ A]; ext i j; simp; ring
  have hcoeff_mul := mul_le_mul_of_nonneg_right
    (rsvd_algebraic_rounding_le hc hk hkm hkn hu hcmn) (norm_nonneg A)
  rw [htotal_split]
  linarith [norm_sub_le ((A - Q * Qᵀ * A) - (Qhat * Qhatᵀ * A - Q * Qᵀ * A) - Qhat * ΔB)
    (ΔV_mul * Shat_k * What_kᵀ),
    norm_sub_le ((A - Q * Qᵀ * A) - (Qhat * Qhatᵀ * A - Q * Qᵀ * A)) (Qhat * ΔB),
    norm_sub_le (A - Q * Qᵀ * A) (Qhat * Qhatᵀ * A - Q * Qᵀ * A)]

open scoped Matrix.Norms.L2Operator in
/-- **Right singular-vector conditioning for finite-precision randomized SVD**:
`flRsvdWhat fl hkn Q A` has exact orthonormal columns (`What_k.IsUnitaryCols`), unit minimum
singular value, and unit spectral norm (`1 ≤ k`, `k ≤ n`); furthermore, if rounded entrywise by
`fl`, `What_k.map fl` satisfies `1 - √k u_S ≤ (What_k.map fl).minSingularValue` and
`‖What_k.map fl‖_2 ≤ 1 + √k u_S`. -/
theorem flRsvdWhat_conditioning_bounds
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (Q : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    let What_k := flRsvdWhat fl hkn Q A
    What_k.IsUnitaryCols ∧ What_k.minSingularValue = 1 ∧ ‖What_k‖ = 1 ∧
      1 - Real.sqrt k * u_S ≤ (What_k.map fl).minSingularValue ∧
      ‖What_k.map fl‖ ≤ 1 + Real.sqrt k * u_S := by
  intro What_k; have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hD_B := Matrix.isOrderedThinSVD_canonicalThinSVD (flRsvdBhat fl Q A)
  have hWhat_unit : What_k.IsUnitaryCols :=
    isUnitaryCols_submatrix_finCongr (Nat.min_eq_left hkn).symm hD_B.1.2.1
  have hmin1 : What_k.minSingularValue = 1 := minSingularValue_eq_one_of_isUnitaryCols hk hWhat_unit
  have hop1 : ‖What_k‖ = 1 := l2_opNorm_eq_one_of_isUnitaryCols hWhat_unit
  have herr : ‖What_k.map fl - What_k‖ ≤ Real.sqrt k * u_S := by
    refine (l2_opNorm_le_frobenius_norm _).trans ?_
    open scoped Matrix.Norms.Frobenius in
    have hWhat_frob : ‖What_k‖ = Real.sqrt k := frobenius_norm_isUnitaryCols_eq_sqrt hWhat_unit
    open scoped Matrix.Norms.Frobenius in
    simpa only [hWhat_frob, mul_comm u_S] using frobenius_norm_map_fl_sub_le hfl What_k
  have hweyl := minSingularValue_sub_l2_opNorm_le_add What_k (What_k.map fl - What_k)
  rw [add_sub_cancel, hmin1] at hweyl
  have htri : ‖What_k.map fl‖ ≤ ‖What_k‖ + ‖What_k.map fl - What_k‖ := by
    simpa using norm_add_le What_k (What_k.map fl - What_k)
  exact ⟨hWhat_unit, hmin1, hop1, by linarith, by linarith⟩

open scoped Matrix.Norms.L2Operator in
/-- **Left singular-vector conditioning for finite-precision randomized SVD**:
for any `Q : Matrix (Fin m) (Fin k) ℝ` with `Q.IsUnitaryCols` (`1 ≤ k`, `k ≤ n`, `k * u_S < 1`),
`Vhat_k = flRsvdVhat fl hkn Q A` satisfies
`1 - rsvdLeftVecErr k u_S ≤ Vhat_k.minSingularValue` and `‖Vhat_k‖_2 ≤ 1 + rsvdLeftVecErr k u_S`. -/
theorem flRsvdVhat_conditioning_bounds
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hku : (k : ℝ) * u_S < 1)
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) (A : Matrix (Fin m) (Fin n) ℝ) :
    let Vhat_k := flRsvdVhat fl hkn Q A
    1 - rsvdLeftVecErr k u_S ≤ Vhat_k.minSingularValue ∧
      ‖Vhat_k‖ ≤ 1 + rsvdLeftVecErr k u_S := by
  intro Vhat_k; have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hu : 0 ≤ u_S := isFloatRound_nonneg hfl
  let Qhat := flRsvdQhat fl Q
  let D_B := Matrix.canonicalThinSVD (flRsvdBhat fl Q A)
  have hD_B := Matrix.isOrderedThinSVD_canonicalThinSVD (flRsvdBhat fl Q A)
  let U_B : Matrix (Fin k) (Fin k) ℝ := D_B.U.submatrix id (finCongr (Nat.min_eq_left hkn).symm)
  have hUB_unit := isUnitaryCols_submatrix_finCongr (Nat.min_eq_left hkn).symm hD_B.1.1
  have hQUB_unit : (Q * U_B).IsUnitaryCols := hQ.mul hUB_unit
  have hmin1 := minSingularValue_eq_one_of_isUnitaryCols hk hQUB_unit
  have hop1 := l2_opNorm_eq_one_of_isUnitaryCols hQUB_unit
  have hUB_op : ‖U_B‖ = 1 := l2_opNorm_eq_one_of_isUnitaryCols hUB_unit
  have hfrob_diff : ‖Vhat_k - Q * U_B‖ ≤ rsvdLeftVecErr k u_S := by
    have hsplit : Vhat_k - Q * U_B = (Vhat_k - Qhat * U_B) + (Qhat - Q) * U_B := by
      ext i j; simp [Matrix.sub_mul]
    have hpart2 : ‖(Qhat - Q) * U_B‖ ≤ Real.sqrt k * u_S := by
      have hm := Matrix.l2_opNorm_mul (Qhat - Q) U_B; rw [hUB_op, mul_one] at hm
      refine hm.trans ((l2_opNorm_le_frobenius_norm _).trans ?_)
      open scoped Matrix.Norms.Frobenius in
      simpa only [Qhat, flRsvdQhat, frobenius_norm_isUnitaryCols_eq_sqrt hQ, mul_comm u_S] using
        frobenius_norm_map_fl_sub_le hfl Q
    have hpart1 : ‖Vhat_k - Qhat * U_B‖ ≤ (k : ℝ) * highamGamma k u_S * (1 + u_S) := by
      refine (l2_opNorm_le_frobenius_norm _).trans ?_
      open scoped Matrix.Norms.Frobenius in
      have hQ_frob := frobenius_norm_isUnitaryCols_eq_sqrt hQ
      have hUB_frob := frobenius_norm_isUnitaryCols_eq_sqrt hUB_unit
      have hΔQ : ‖Qhat - Q‖ ≤ Real.sqrt k * u_S := by
        simpa only [Qhat, flRsvdQhat, hQ_frob, mul_comm u_S] using
          frobenius_norm_map_fl_sub_le hfl Q
      have hQhat_frob : ‖Qhat‖ ≤ Real.sqrt k * (1 + u_S) := by
        have hQh : Qhat = Q + (Qhat - Q) := by ext i j; simp
        have ht := norm_add_le Q (Qhat - Q); rw [← hQh, hQ_frob] at ht; linarith
      have hm := frobenius_flMatMulMap_sub_mul_le hfl hku Qhat U_B; rw [hUB_frob] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQhat_frob (highamGamma_nonneg k hu hku))
        (Real.sqrt_nonneg k)).trans_eq
        (by calc highamGamma k u_S * (Real.sqrt k * (1 + u_S)) * Real.sqrt k
              = (Real.sqrt k * Real.sqrt k) * highamGamma k u_S * (1 + u_S) := by ring
            _ = (k : ℝ) * highamGamma k u_S * (1 + u_S) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]))
    rw [hsplit, rsvdLeftVecErr_def]
    linarith [norm_add_le (Vhat_k - Qhat * U_B) ((Qhat - Q) * U_B)]
  have hweyl := minSingularValue_sub_l2_opNorm_le_add (Q * U_B) (Vhat_k - Q * U_B)
  rw [add_sub_cancel, hmin1] at hweyl
  have htri : ‖Vhat_k‖ ≤ ‖Q * U_B‖ + ‖Vhat_k - Q * U_B‖ := by
    simpa using norm_add_le (Q * U_B) (Vhat_k - Q * U_B)
  exact ⟨by linarith, by linarith⟩

end RsvdPostprocess

/-! ### 4. Randomized SVD $(\theta, \varphi)$ Constants, High-Probability CUR & Precision -/

section RsvdThetaPhiAndCur

/-- Multiplicative approximation constant `θ` for finite-precision randomized SVD:
`√k * (1 + τ * √(3 k / (s + 1))) + α * τ * (e * √(k + s) / (s + 1))`. -/
def rsvdTheta (k s : ℕ) (τ α : ℝ) : ℝ :=
  Real.sqrt k * (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) +
    α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1))

/-- Definitional expansion of `rsvdTheta`. -/
theorem rsvdTheta_def (k s : ℕ) (τ α : ℝ) :
    rsvdTheta k s τ α =
      Real.sqrt k * (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) +
        α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) := by rfl

/-- Nonnegativity of `rsvdTheta k s τ α` for `0 ≤ τ` and `0 ≤ α`. -/
theorem rsvdTheta_nonneg (k s : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) :
    0 ≤ rsvdTheta k s τ α := by rw [rsvdTheta_def]; positivity

open scoped Matrix.Norms.Frobenius in
/-- Additive perturbation constant `φ` for finite-precision randomized SVD: combines the
Connolly–Higham–Pranesh Frobenius rounding term with the singular-value tail from index `2 k`. -/
def rsvdPhi {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ u_S : ℝ) : ℝ :=
  rsvdRoundingCoeff c m n k u_S * ‖A‖ +
    (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) *
      Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ)),
        (Matrix.toEuclideanLin A).singularValues j ^ 2)

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `rsvdPhi`. -/
theorem rsvdPhi_def {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ u_S : ℝ) :
    rsvdPhi c A k s τ u_S =
      rsvdRoundingCoeff c m n k u_S * ‖A‖ +
        (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) *
          Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ)),
            (Matrix.toEuclideanLin A).singularValues j ^ 2) := by rfl

/-- Spectral representation of `rsvdPhi` expressing `‖A‖_F` as `√(∑ j, σ_j(A) ^ 2)`. -/
theorem rsvdPhi_eq_sum_singularValues {m n : ℕ} (c : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (k s : ℕ) (τ u_S : ℝ) :
    rsvdPhi c A k s τ u_S =
      rsvdRoundingCoeff c m n k u_S *
        Real.sqrt (∑ j : Fin (min m n), (Matrix.toEuclideanLin A).singularValues j ^ 2) +
        (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) *
          Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ)),
            (Matrix.toEuclideanLin A).singularValues j ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [rsvdPhi_def]
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hfrob : ‖A‖ =
      Real.sqrt (∑ j : Fin (min m n), (Matrix.toEuclideanLin A).singularValues j ^ 2) := by
    rw [frobenius_norm_eq_sqrt_sum_sq, ← hD.1.sum_sq_eq_sum_sq_entries]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hD.singularValues_eq j]
  rw [hfrob]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sub_truncatedSVD_le_sqrt_mul_add_tail2k
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖A - A.truncatedSVD k‖ ≤
      Real.sqrt k * (Matrix.toEuclideanLin A).singularValues k +
        Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ)),
          (Matrix.toEuclideanLin A).singularValues j ^ 2) := by
  let σ := (Matrix.toEuclideanLin A).singularValues
  let S := Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ))
  let S₁ := S.filter (fun j : Fin (min m n) ↦ (j : ℕ) < 2 * k)
  let S₂ := Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ))
  have hS₂ : S.filter (fun j : Fin (min m n) ↦ ¬ (j : ℕ) < 2 * k) = S₂ := by
    ext j; simp only [S, S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsplit : ∑ j ∈ S, σ j ^ 2 = (∑ j ∈ S₁, σ j ^ 2) + ∑ j ∈ S₂, σ j ^ 2 := by
    rw [← hS₂]; exact (Finset.sum_filter_add_sum_filter_not S _ (fun j ↦ σ j ^ 2)).symm
  have hmem₁ : ∀ j : Fin (min m n), j ∈ S₁ ↔ k ≤ (j : ℕ) ∧ (j : ℕ) < 2 * k := fun j ↦ by
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : S₁.card ≤ k := by
    rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn (fun j : Fin (min m n) ↦ j.1 - k)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · obtain ⟨h1, h2⟩ := (hmem₁ j).mp hj
      exact Finset.mem_range.mpr (by dsimp; omega)
    · obtain ⟨h1, _⟩ := (hmem₁ j₁).mp hj₁
      obtain ⟨h2, _⟩ := (hmem₁ j₂).mp hj₂
      exact Fin.ext (by dsimp at heq; omega)
  have hS₁_le : ∑ j ∈ S₁, σ j ^ 2 ≤ (Real.sqrt k * σ k) ^ 2 := by
    calc ∑ j ∈ S₁, σ j ^ 2
        ≤ ∑ _j ∈ S₁, σ k ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          obtain ⟨h1, _⟩ := (hmem₁ j).mp hj
          exact pow_le_pow_left₀ ((Matrix.toEuclideanLin A).singularValues_nonneg _)
            ((Matrix.toEuclideanLin A).singularValues_antitone h1) 2
      _ = (S₁.card : ℝ) * σ k ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * σ k ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
      _ = (Real.sqrt k * σ k) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hσk_nn : 0 ≤ Real.sqrt k * σ k :=
    mul_nonneg (Real.sqrt_nonneg k) ((Matrix.toEuclideanLin A).singularValues_nonneg k)
  let tail := Real.sqrt (∑ j ∈ S₂, σ j ^ 2)
  have htail_sq : ∑ j ∈ S₂, σ j ^ 2 = tail ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg hσk_nn (Real.sqrt_nonneg _))).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_eq_sqrt_sum_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  change ∑ j ∈ S, σ j ^ 2 ≤ (Real.sqrt k * σ k + tail) ^ 2
  rw [hsplit, htail_sq]; nlinarith [Real.sqrt_nonneg (∑ j ∈ S₂, σ j ^ 2)]

open scoped Matrix.Norms.Frobenius in
/-- Deterministic Frobenius error bound on `hmtGoodEvent A k s τ α` combining the rangefinder bound
with Connolly–Higham–Pranesh postprocessing and the `(rsvdTheta, rsvdPhi)` decomposition. -/
theorem frobenius_sub_rsvd_of_mem_hmtGoodEvent
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    {A : Matrix (Fin m) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin (k + s)) ℝ}
    (hΩ : Ω ∈ hmtGoodEvent A k s τ α) :
    let Q := rsvdExactLeftFactor A Ω k hkm
    ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
        hmtFrobeniusBound A k s τ α + rsvdRoundingCoeff c m n k u_S * ‖A‖ ∧
      ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
        rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
          rsvdPhi c A k s τ u_S := by
  intro Q
  have hQ : Q.IsUnitaryCols := rsvdExactLeftFactor_isUnitaryCols A Ω k hkm
  have hb1 : ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
      hmtFrobeniusBound A k s τ α + rsvdRoundingCoeff c m n k u_S * ‖A‖ :=
    (frobenius_sub_flRsvdPostprocess_le hfl hc hk hkm hkn hcmn A hQ).trans
      (add_le_add_left (frobenius_rsvdExactLeftFactor_le_of_mem_hmtGoodEvent hkm hΩ)
        (rsvdRoundingCoeff c m n k u_S * ‖A‖))
  refine ⟨hb1, hb1.trans ?_⟩
  have htail := mul_le_mul_of_nonneg_left (frobenius_sub_truncatedSVD_le_sqrt_mul_add_tail2k A k)
    (by positivity : 0 ≤ 1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)))
  rw [hmtFrobeniusBound_def, rsvdTheta_def, rsvdPhi_def]; linarith

open scoped Matrix.Norms.L2Operator in
/-- Deterministic spectral-norm $(\theta, \varphi)$ inexact-SVD bound on `hmtGoodEvent A k s τ α`.
-/
theorem l2_opNorm_sub_rsvd_of_mem_hmtGoodEvent
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    {A : Matrix (Fin m) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin (k + s)) ℝ}
    (hΩ : Ω ∈ hmtGoodEvent A k s τ α) :
    let Q := rsvdExactLeftFactor A Ω k hkm
    ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
      rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
        rsvdPhi c A k s τ u_S :=
  (l2_opNorm_le_frobenius_norm _).trans
    (frobenius_sub_rsvd_of_mem_hmtGoodEvent hfl hc hk hkm hkn hτ hcmn hΩ).2

private lemma linearIndependent_col_of_minSingularValue_pos {d r : ℕ}
    {M : Matrix (Fin d) (Fin r) ℝ} (hpos : 0 < M.minSingularValue) : LinearIndependent ℝ M.col := by
  have hinj := ((Matrix.minSingularValue_pos_iff M).mp hpos).2
  exact Matrix.mulVec_injective_iff.mp fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj (WithLp.ofLp_injective 2 hxy))

private lemma amp_mul_le_of_bounds {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x s amp : ℝ} (hamp0 : 0 ≤ amp) (hx : x ≤ a) (hs : b ≤ s) (hamp : amp ≤ c * (d / s)) :
    x * amp ≤ (a / b) * c * d := by
  have hdiv : d / s ≤ d / b := div_le_div_of_nonneg_left hd hb hs
  exact (mul_le_mul hx (hamp.trans (mul_le_mul_of_nonneg_left hdiv hc)) hamp0 ha).trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- Deterministic end-to-end DEIM-CUR spectral approximation bound for finite-precision randomized
SVD on `hmtGoodEvent A k s τ α`. -/
theorem l2_opNorm_sub_curApprox_rsvd_of_mem_hmtGoodEvent
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} [NeZero m] [NeZero n] (hc : 3 ≤ c) (hk : 1 ≤ k) (hmn : k < min m n)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    (hVerr : rsvdLeftVecErr k u_S < 1)
    {A : Matrix (Fin m) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin (k + s)) ℝ}
    (hΩ : Ω ∈ hmtGoodEvent A k s τ α) :
    let hkm : k ≤ m := le_of_lt (lt_of_lt_of_le hmn (min_le_left m n))
    let hkn : k ≤ n := le_of_lt (lt_of_lt_of_le hmn (min_le_right m n))
    let Q := rsvdExactLeftFactor A Ω k hkm
    let Vhat_k := flRsvdVhat fl hkn Q A
    let What_k := flRsvdWhat fl hkn Q A
    0 < Vhat_k.minSingularValue ∧ What_k.minSingularValue = 1 ∧
      ‖A - curApprox A (Matrix.deimIndices Vhat_k) (Matrix.deimIndices What_k)‖ ≤
        (Real.sqrt ((n : ℝ) * k / 3) +
            ((1 + rsvdLeftVecErr k u_S) / (1 - rsvdLeftVecErr k u_S)) *
              Real.sqrt ((m : ℝ) * k / 3)) * (2 : ℝ) ^ k *
          (rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
            rsvdPhi c A k s τ u_S) := by
  intro hkm hkn Q Vhat_k What_k
  have hu : 0 ≤ u_S := isFloatRound_nonneg hfl
  have hm : 1 ≤ m := hk.trans hkm
  have hku : (k : ℝ) * u_S < 1 := by
    have : k ≤ c * (m * n) := (show k ≤ 1 * (1 * n) by simpa using hkn).trans
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n hm))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) hu) hcmn
  have hQ : Q.IsUnitaryCols := rsvdExactLeftFactor_isUnitaryCols A Ω k hkm
  have hSVD := l2_opNorm_sub_rsvd_of_mem_hmtGoodEvent hfl hc hk hkm hkn hτ hcmn hΩ
  obtain ⟨_, hW_min, hW_op, _, _⟩ := flRsvdWhat_conditioning_bounds hfl hk hkn Q A
  obtain ⟨hV_min, hV_op⟩ := flRsvdVhat_conditioning_bounds hfl hk hkn hku hQ A
  have h1_pos : 0 < 1 - rsvdLeftVecErr k u_S := sub_pos.mpr hVerr
  have hV_pos : 0 < Vhat_k.minSingularValue := h1_pos.trans_le hV_min
  have hW_pos : 0 < What_k.minSingularValue := by linarith
  have hcur := l2_opNorm_sub_curApprox_deimIndices_le hk hmn A Vhat_k (flRsvdShat fl hkn Q A) What_k
    (linearIndependent_col_of_minSingularValue_pos hV_pos)
    (linearIndependent_col_of_minSingularValue_pos hW_pos) hSVD
  have herr_nn : 0 ≤ rsvdLeftVecErr k u_S := rsvdLeftVecErr_nonneg hu hku
  have hfac_p := amp_mul_le_of_bounds (by positivity) h1_pos (Real.sqrt_nonneg _) (by positivity)
    (leftAmpFactor_nonneg _ _) hV_op hV_min (leftAmpFactor_deimIndices_le Vhat_k hV_pos)
  have hfac_q : ‖What_k‖ * rightAmpFactor What_k (Matrix.deimIndices What_k) ≤
      Real.sqrt ((n : ℝ) * k / 3) * (2 : ℝ) ^ k := by
    have h := rightAmpFactor_deimIndices_le What_k hW_pos
    have hW_op' : ‖What_k‖ = 1 := hW_op
    have hW_min' : What_k.minSingularValue = 1 := hW_min
    rw [hW_min', div_one] at h
    rw [hW_op', one_mul]
    exact h
  have hrhs_nn : 0 ≤ rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
      rsvdPhi c A k s τ u_S := by
    have := rsvdTheta_nonneg k s hτ hα
    have := (Matrix.toEuclideanLin A).singularValues_nonneg k
    have := rsvdRoundingCoeff_nonneg (by omega) hm hkn hu hcmn
    rw [rsvdPhi_def]; open scoped Matrix.Norms.Frobenius in positivity
  exact ⟨hV_pos, hW_min, hcur.trans
    ((mul_le_mul_of_nonneg_right (add_le_add hfac_q hfac_p) hrhs_nn).trans_eq (by ring))⟩

open scoped Matrix.Norms.L2Operator in
/-- **High-probability $(\theta, \varphi)$ inexact-SVD bound for finite-precision randomized SVD**:
holds with Gaussian probability at least `1 - (2 * τ ^ (-s) + exp (-α ^ 2 / 2))` (`1 ≤ k`, `4 ≤ s`,
`3 ≤ c`, `1 ≤ τ`, `0 ≤ α`, `c m n u_S < 1`). -/
theorem one_sub_le_measureReal_rsvd_inexact_svd
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    1 - (2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2)) ≤
      (stdGaussianMatrix n (k + s)).real
        {Ω | let Q := rsvdExactLeftFactor A Ω k hkm
          ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖ ≤
            rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
              rsvdPhi c A k s τ u_S} :=
  (one_sub_le_measureReal_hmtGoodEvent A hk hs hτ hα).trans
    (measureReal_mono fun _ hΩ ↦
      l2_opNorm_sub_rsvd_of_mem_hmtGoodEvent hfl hc hk hkm hkn (zero_le_one.trans hτ) hcmn hΩ)

open scoped Matrix.Norms.L2Operator in
/-- **High-probability end-to-end DEIM-CUR bound for finite-precision randomized SVD**:
holds with Gaussian probability at least `1 - (2 * τ ^ (-s) + exp (-α ^ 2 / 2))`. -/
theorem one_sub_le_measureReal_rsvd_curApprox
    {fl : ℝ → ℝ} {u_S : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} [NeZero m] [NeZero n] (hc : 3 ≤ c) (hk : 1 ≤ k) (hmn : k < min m n)
    (hs : 4 ≤ s) {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α)
    (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1) (hVerr : rsvdLeftVecErr k u_S < 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let hkm : k ≤ m := le_of_lt (lt_of_lt_of_le hmn (min_le_left m n))
    let hkn : k ≤ n := le_of_lt (lt_of_lt_of_le hmn (min_le_right m n))
    1 - (2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2)) ≤
      (stdGaussianMatrix n (k + s)).real
        {Ω | let Q := rsvdExactLeftFactor A Ω k hkm
          let Vhat_k := flRsvdVhat fl hkn Q A
          let What_k := flRsvdWhat fl hkn Q A
          0 < Vhat_k.minSingularValue ∧ What_k.minSingularValue = 1 ∧
            ‖A - curApprox A (Matrix.deimIndices Vhat_k) (Matrix.deimIndices What_k)‖ ≤
              (Real.sqrt ((n : ℝ) * k / 3) +
                  ((1 + rsvdLeftVecErr k u_S) / (1 - rsvdLeftVecErr k u_S)) *
                    Real.sqrt ((m : ℝ) * k / 3)) * (2 : ℝ) ^ k *
                (rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
                  rsvdPhi c A k s τ u_S)} := by
  intro hkm hkn
  exact (one_sub_le_measureReal_hmtGoodEvent A hk hs hτ hα).trans
    (measureReal_mono fun _ hΩ ↦ l2_opNorm_sub_curApprox_rsvd_of_mem_hmtGoodEvent hfl hc hk hmn
      (zero_le_one.trans hτ) hα hcmn hVerr hΩ)

/-- **Precision-selection criterion for randomized SVD**:
under the first-order precision bound `u_S ≤ ε * (target / (((c * m * k) * (1 + √k) + n * √k) *
‖A‖_F))` (`A ≠ 0`, `1 ≤ c`, `1 ≤ k`, `k ≤ m`), the linearized rounding error is bounded by
`ε * target`, and whenever the full nonlinear rounding error `rsvdRoundingCoeff c m n k u_S * ‖A‖_F`
is bounded by `ε * target`, any `Ω ∈ hmtGoodEvent A k s τ α` satisfies
`‖A - Vhat_k * Shat_k * What_kᵀ‖_2 ≤ (1 + ε) * target`. -/
theorem rsvd_precision_selection_bound
    {fl : ℝ → ℝ} {u_S ε : ℝ} (hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x))
    {c m n k s : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hcmn : ((c * (m * n) : ℕ) : ℝ) * u_S < 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    let linCoeff : ℝ := ((c * (m * k) : ℕ) : ℝ) * (1 + Real.sqrt k) + (n : ℝ) * Real.sqrt k
    let target : ℝ := rsvdTheta k s τ α * (Matrix.toEuclideanLin A).singularValues k +
      (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) *
        Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ 2 * k ≤ (j : ℕ)),
          (Matrix.toEuclideanLin A).singularValues j ^ 2)
    (u_S ≤ ε * (target / (linCoeff * (open scoped Matrix.Norms.Frobenius in ‖A‖))) →
      linCoeff * u_S * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤ ε * target) ∧
    (∀ {Ω : Matrix (Fin n) (Fin (k + s)) ℝ}, Ω ∈ hmtGoodEvent A k s τ α →
      rsvdRoundingCoeff c m n k u_S * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤ ε * target →
      let Q := rsvdExactLeftFactor A Ω k hkm
      (open scoped Matrix.Norms.L2Operator in
        ‖A - flRsvdVhat fl hkn Q A * flRsvdShat fl hkn Q A * (flRsvdWhat fl hkn Q A)ᵀ‖) ≤
        (1 + ε) * target) := by
  intro linCoeff target
  refine ⟨fun hu_sel ↦ ?_, fun {Ω} hΩ hround ↦ ?_⟩
  · open scoped Matrix.Norms.Frobenius in
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hm : 1 ≤ m := hk.trans hkm
    have hcmk_pos : 0 < c * (m * k) := Nat.mul_pos (by omega) (Nat.mul_pos hm hk)
    have hlin_pos : 0 < linCoeff := by
      dsimp [linCoeff]
      have : 0 < ((c * (m * k) : ℕ) : ℝ) := Nat.cast_pos.mpr hcmk_pos
      positivity
    have hden_pos : 0 < linCoeff * ‖A‖ := mul_pos hlin_pos hA_pos
    have hmul := mul_le_mul_of_nonneg_left hu_sel hden_pos.le
    have hcancel : (linCoeff * ‖A‖) * (ε * (target / (linCoeff * ‖A‖))) = ε * target := by
      field_simp [hden_pos.ne']
    rw [hcancel] at hmul; linarith
  · have hSVD := l2_opNorm_sub_rsvd_of_mem_hmtGoodEvent hfl hc hk hkm hkn hτ hcmn hΩ
    rw [rsvdPhi_def] at hSVD; linarith

end RsvdThetaPhiAndCur

/-! ### 5. Intended-Domain Non-Vacuity Witness (`m = 6, n = 6, k = 1, s = 4, fp32`) -/

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator in
/-- **Joint intended-domain non-vacuity witness** on `m = 6, n = 6, k = 1, s = 4, c = 3, τ = 2,
α = 2` in IEEE-754 binary single precision (`prec = 24`, `u_S = unitRoundoff 24 = 2 ^ (-24)`):
exhibits a nonsingular `6 × 6` matrix `A` satisfying every hypothesis of both the deterministic
`GESVD` DEIM-CUR bound and the high-probability randomized SVD DEIM-CUR bound simultaneously, with
Gaussian success probability at least `5 / 8`. -/
theorem rsvd_cur_witness_fin_six :
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ,
      let fl := FloatingPoint.rnBinade 24
      let u_S := FloatingPoint.unitRoundoff 24
      A.det ≠ 0 ∧
      ((3 * (6 * 6) : ℕ) : ℝ) * u_S < 1 ∧
      rsvdLeftVecErr 1 u_S < 1 ∧
      (5 / 8 : ℝ) ≤
        (stdGaussianMatrix 6 (1 + 4)).real
          {Ω | let Q := rsvdExactLeftFactor A Ω 1 (by decide)
            let Vhat_k := flRsvdVhat fl (by decide) Q A
            let What_k := flRsvdWhat fl (by decide) Q A
            0 < Vhat_k.minSingularValue ∧ What_k.minSingularValue = 1 ∧
              ‖A - curApprox A (Matrix.deimIndices Vhat_k) (Matrix.deimIndices What_k)‖ ≤
                (Real.sqrt ((6 : ℝ) * 1 / 3) +
                    ((1 + rsvdLeftVecErr 1 u_S) / (1 - rsvdLeftVecErr 1 u_S)) *
                      Real.sqrt ((6 : ℝ) * 1 / 3)) * (2 : ℝ) ^ 1 *
                  (rsvdTheta 1 4 2 2 * (Matrix.toEuclideanLin A).singularValues 1 +
                    rsvdPhi 3 A 1 4 2 u_S)} := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i : Fin 6 ↦ (6 - (i : ℝ))
  let fl := FloatingPoint.rnBinade 24
  let u_S := FloatingPoint.unitRoundoff 24
  have hfl : ∀ x, FloatingPoint.IsFloatRound u_S x (fl x) := FloatingPoint.isFloatRound_rnBinade 24
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_six]; norm_num
  have hu_eq : u_S = (2 : ℝ) ^ (-(24 : ℤ)) := by
    dsimp [u_S]; rw [FloatingPoint.unitRoundoff_def]; norm_num
  have hcmn : ((3 * (6 * 6) : ℕ) : ℝ) * u_S < 1 := by rw [hu_eq]; norm_num
  have hVerr : rsvdLeftVecErr 1 u_S < 1 := by
    rw [rsvdLeftVecErr_def, highamGamma_def, hu_eq]; norm_num
  have hprob := one_sub_le_measureReal_rsvd_curApprox hfl (c := 3) (m := 6) (n := 6) (k := 1)
    (s := 4) (by decide) (by decide) (by decide) (by decide) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2) hcmn hVerr A
  have hprob' : 1 - (2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(2 : ℝ) ^ 2 / 2)) ≤
      (stdGaussianMatrix 6 (1 + 4)).real
        {Ω | let Q := rsvdExactLeftFactor A Ω 1 (by decide)
          let Vhat_k := flRsvdVhat fl (by decide) Q A
          let What_k := flRsvdWhat fl (by decide) Q A
          0 < Vhat_k.minSingularValue ∧ What_k.minSingularValue = 1 ∧
            ‖A - curApprox A (Matrix.deimIndices Vhat_k) (Matrix.deimIndices What_k)‖ ≤
              (Real.sqrt ((6 : ℝ) * 1 / 3) +
                  ((1 + rsvdLeftVecErr 1 u_S) / (1 - rsvdLeftVecErr 1 u_S)) *
                    Real.sqrt ((6 : ℝ) * 1 / 3)) * (2 : ℝ) ^ 1 *
                (rsvdTheta 1 4 2 2 * (Matrix.toEuclideanLin A).singularValues 1 +
                  rsvdPhi 3 A 1 4 2 u_S)} := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hprob
  exact ⟨A, hdet, hcmn, hVerr, five_eighths_le_one_sub_hmt_failure_prob_two.trans hprob'⟩

end NonVacuityWitness

end Papers.arxiv_2609_24509
