module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.DecoupledAndFlatRefutations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Granular Realisation, Parity Theorem, and Toy Entropy Surface

Formalizes the parity theorem of Remark 1 (`main.tex:171-173`), the granular two-channel ODE and
correction-estimate refutation (`main.tex:178-190`), and the core calculus, Ruppeiner metric, and
MCTE invariance of the toy granular entropy surface (`main.tex:192, 198-206`, SM S8--S10,
`anc/mcte_toymodel.py`). All results hold under standard Lean axioms only.

## Main declarations
- `Papers.arxiv_2605_15653.skewSymmetric_det_eq_zero_of_odd`,
  `Papers.arxiv_2605_15653.skewSymmetric_exists_zero_mode_of_odd`,
  `Papers.arxiv_2605_15653.skewSymmetric_twoByTwo_det_eq`,
  `Papers.arxiv_2605_15653.skewSymmetric_twoByTwo_det_ne_zero_iff`,
  `Papers.arxiv_2605_15653.exists_nonsingular_skewSymmetric_of_even`: Parity and determinants of
  skew-symmetric matrices (Remark 1).
- `Papers.arxiv_2605_15653.normalProj`, `Papers.arxiv_2605_15653.normalProj_pos_of_posDef`,
  `Papers.arxiv_2605_15653.granularZetaSlope`,
  `Papers.arxiv_2605_15653.hasDerivAt_beta_twoDim_levelSet_granular`,
  `Papers.arxiv_2605_15653.granularZetaSlope_ne_zero_when_decoupled`,
  `Papers.arxiv_2605_15653.decoupled_correction_estimate_witness`: Granular two-channel coupling
  ODE (`eq:granular-zeta-ode`) and decoupled nonvanishing of `eq:correction-estimate`.
- `Papers.arxiv_2605_15653.toyEntropy`, `Papers.arxiv_2605_15653.toyDomain`,
  `Papers.arxiv_2605_15653.toyAccessibleDomain`,
  `Papers.arxiv_2605_15653.contDiffOn_toyEntropy`,
  `Papers.arxiv_2605_15653.beta_toyEntropy_zero`,
  `Papers.arxiv_2605_15653.beta_toyEntropy_one`,
  `Papers.arxiv_2605_15653.ruppeinerMetric_toyEntropy_00`, `_01`, `_10`, `_11`,
  `Papers.arxiv_2605_15653.toyEntropy_g12_neg`,
  `Papers.arxiv_2605_15653.det_ruppeinerMetric_toyEntropy`,
  `Papers.arxiv_2605_15653.toyEntropy_mcte_invariant_on_levelSet`: Exact calculus and MCTE
  invariance on the toy granular entropy surface.

## Source correspondence
- `main.tex:171-173` (Remark 1): system parity and skew-symmetric determinants.
- `main.tex:178-190`: scalar
  coupling ODE and correction estimate.
- `main.tex:192, 198-206`, SM S8--S10, `anc/mcte_toymodel.py`: toy entropy surface, Ruppeiner
  metric, and MCTE invariance.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ### Part 1: System Parity (Remark 1) -/

/-- Any skew-symmetric matrix of odd dimension over a characteristic-zero integral domain has
zero determinant. -/
theorem skewSymmetric_det_eq_zero_of_odd {N : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {A : Matrix (Fin N) (Fin N) R} (hA : Aᵀ = -A) (hN : Odd N) :
    A.det = 0 := by
  have hdet : A.det = -A.det := by
    calc A.det = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hA]
      _ = (-1 : R) ^ Fintype.card (Fin N) * A.det := Matrix.det_neg A
      _ = (-1 : R) ^ N * A.det := by rw [Fintype.card_fin]
      _ = -A.det := by rw [hN.neg_one_pow, neg_one_mul]
  have htwo : (2 : R) * A.det = 0 := by
    calc (2 : R) * A.det = A.det + A.det := two_mul A.det
      _ = 0 := eq_neg_iff_add_eq_zero.mp hdet
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Any skew-symmetric matrix of odd dimension over a characteristic-zero integral domain has a
nonzero null vector (topological zero mode). -/
theorem skewSymmetric_exists_zero_mode_of_odd {N : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {A : Matrix (Fin N) (Fin N) R} (hA : Aᵀ = -A) (hN : Odd N) :
    ∃ v : Fin N → R, v ≠ 0 ∧ A *ᵥ v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (skewSymmetric_det_eq_zero_of_odd hA hN)

/-- Determinant of a real $2 \times 2$ skew-symmetric matrix equals $\alpha^2$. -/
theorem skewSymmetric_twoByTwo_det_eq (α : ℝ) :
    (!![(0 : ℝ), α; -α, 0]).det = α ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- A real $2 \times 2$ skew-symmetric matrix is nonsingular if and only if its off-diagonal
entry is nonzero. -/
theorem skewSymmetric_twoByTwo_det_ne_zero_iff (α : ℝ) :
    (!![(0 : ℝ), α; -α, 0]).det ≠ 0 ↔ α ≠ 0 := by
  rw [skewSymmetric_twoByTwo_det_eq, ne_eq, sq_eq_zero_iff]

/-- For every even dimension `N`, there exists a nonsingular real skew-symmetric matrix of size
`N × N`. -/
theorem exists_nonsingular_skewSymmetric_of_even {N : ℕ} (hN : Even N) :
    ∃ A : Matrix (Fin N) (Fin N) ℝ, Aᵀ = -A ∧ A.det ≠ 0 := by
  obtain ⟨k, rfl⟩ := hN
  let B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 0 (1 : Matrix (Fin k) (Fin k) ℝ) (-1) 0
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  refine ⟨Matrix.reindex e e B, ?_, ?_⟩
  · have hB_skew : Bᵀ = -B := by
      dsimp [B]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.fromBlocks_neg, neg_zero, neg_neg]
    rw [Matrix.transpose_reindex, hB_skew, Matrix.reindex_apply, Matrix.submatrix_neg]
    rfl
  · have hB_sq : B * B = -(1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) := by
      dsimp [B]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
    have hdet_sq : B.det ^ 2 = 1 := by
      calc B.det ^ 2 = B.det * B.det := sq B.det
        _ = (B * B).det := (Matrix.det_mul B B).symm
        _ = (-(1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).det := by rw [hB_sq]
        _ = (-1 : ℝ) ^ Fintype.card (Fin k ⊕ Fin k) * 1 := by
              rw [Matrix.det_neg, Matrix.det_one]
        _ = (-1 : ℝ) ^ (k + k) := by simp [Fintype.card_sum]
        _ = 1 := (Even.add_self k).neg_one_pow
    rw [Matrix.det_reindex_self]
    intro h0
    rw [h0] at hdet_sq
    norm_num at hdet_sq

/-! ### Part 2: Granular 2-Channel ODE and Correction Estimate -/

/-- Normal projection $n^\top M n = \sum_{i,j} n_i M_{ij} n_j$ of a matrix `M` along a vector
`n`. -/
def normalProj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℝ) : ℝ :=
  n ⬝ᵥ (M *ᵥ n)

theorem normalProj_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℝ) :
    normalProj M n = n ⬝ᵥ (M *ᵥ n) := by
  rw [normalProj]

@[simp]
theorem normalProj_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : Fin d → ℝ) :
    normalProj M n = ∑ i : Fin d, ∑ j : Fin d, n i * M i j * n j := by
  rw [normalProj_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positivity of the normal projection along any nonzero direction `n` when `M` is positive
definite. -/
theorem normalProj_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {n : Fin d → ℝ}
    (hM : M.PosDef) (hn : n ≠ 0) :
    0 < normalProj M n := by
  rw [normalProj_def]
  simpa using hM.dotProduct_mulVec_pos hn

/-- Scalar coupling ODE slope $(g_{VV} \mathcal{A}^{-1} - g_{V\sigma} \chi^{-1}) / \chi^{-2}$
in the two-channel granular volume--stress system. -/
def granularZetaSlope (gVV gVs χ A : ℝ) : ℝ :=
  (gVV * A⁻¹ - gVs * χ⁻¹) / (χ⁻¹) ^ 2

theorem granularZetaSlope_def (gVV gVs χ A : ℝ) :
    granularZetaSlope gVV gVs χ A = (gVV * A⁻¹ - gVs * χ⁻¹) / (χ⁻¹) ^ 2 := by
  rw [granularZetaSlope]

/-- Algebraic simplification of `granularZetaSlope` for nonzero compactivity `χ`. -/
theorem granularZetaSlope_eq {gVV gVs χ A : ℝ} (hχ : χ ≠ 0) :
    granularZetaSlope gVV gVs χ A = gVV * χ ^ 2 / A - gVs * χ := by
  rw [granularZetaSlope_def]
  field_simp

/-- Identification of the channel-0 off-diagonal connection coefficient `omegaCoeff S q 0 1` with
`granularZetaSlope`. -/
theorem omegaCoeff_eq_granularZetaSlope (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    omegaCoeff S q 0 1 =
      granularZetaSlope (ruppeinerMetric S q 0 0) (ruppeinerMetric S q 0 1)
        (temp S 0 q) (temp S 1 q) := by
  rw [omegaCoeff_of_ne S q (by decide), granularZetaSlope_def, temp_def, temp_def,
    inv_inv, inv_inv]

/-- Relation between the level-set flow slope and `granularZetaSlope`. -/
theorem levelSetFlowSlope_eq_beta_mul_granularZetaSlope
    (S : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (hβ : beta S 0 q ≠ 0) :
    levelSetFlowSlope S q 0 1 =
      beta S 0 q *
        granularZetaSlope (ruppeinerMetric S q 0 0) (ruppeinerMetric S q 0 1)
          (temp S 0 q) (temp S 1 q) := by
  rw [levelSetFlowSlope_def, granularZetaSlope_def, temp_def, temp_def, inv_inv, inv_inv]
  field_simp

/-- Two-channel level-set derivative of $\beta_0$ expressed via `granularZetaSlope`. -/
theorem hasDerivAt_beta_twoDim_levelSet_granular
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S 0 (γ t) ≠ 0)
    (hγ : HasDerivAt γ v t) (hv1 : v 1 = 1)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ beta S 0 (γ s))
      (beta S 0 (γ t) *
        granularZetaSlope (ruppeinerMetric S (γ t) 0 0) (ruppeinerMetric S (γ t) 0 1)
          (temp S 0 (γ t)) (temp S 1 (γ t))) t := by
  rw [← levelSetFlowSlope_eq_beta_mul_granularZetaSlope S (γ t) hβ]
  exact hasDerivAt_beta_twoDim_levelSet hS hβ (by decide) hγ hv1 hlevel

/-- Logarithmic derivative of $\beta_0$ along a stress-parameterized level-set trajectory equals
`granularZetaSlope`. -/
theorem hasDerivAt_log_beta_twoDim_levelSet_granular
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S 0 (γ t) ≠ 0)
    (hγ : HasDerivAt γ v t) (hv1 : v 1 = 1)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ Real.log (beta S 0 (γ s)))
      (granularZetaSlope (ruppeinerMetric S (γ t) 0 0) (ruppeinerMetric S (γ t) 0 1)
        (temp S 0 (γ t)) (temp S 1 (γ t))) t := by
  have hb := hasDerivAt_beta_twoDim_levelSet_granular hS hβ hγ hv1 hlevel
  simpa [mul_div_cancel_left₀ _ hβ] using hb.log hβ

/-- Even when the off-diagonal coupling `gVs` vanishes, `|granularZetaSlope gVV gVs χ A|`
remains strictly nonzero when `0 < gVV`, `0 < χ`, `0 < A`, whereas `|gVs / gVV * (χ / A)| = 0`. -/
theorem granularZetaSlope_ne_zero_when_decoupled {gVV gVs χ A : ℝ}
    (hgVs : gVs = 0) (hgVV : 0 < gVV) (hχ : 0 < χ) (hA : 0 < A) :
    |granularZetaSlope gVV gVs χ A| ≠ 0 ∧ |gVs / gVV * (χ / A)| = 0 := by
  rw [hgVs, granularZetaSlope_eq hχ.ne']
  constructor
  · simp only [zero_mul, sub_zero]
    exact ne_of_gt (abs_pos.mpr (div_pos (mul_pos hgVV (sq_pos_of_pos hχ)) hA).ne')
  · simp

/-- Concrete `IsConcaveEntropyOn` witness against the decoupled vanishing claim in
`eq:correction-estimate` (`main.tex:186-192`): on `decoupledQuadEntropy` over `Metric.ball 0 1`,
`g_{01} = 0` everywhere so `|(g_{01}/g_{00}) * (χ/A)| = 0`, yet `|omegaCoeff S 0 0 1| = 1/5 ≠ 0`.
-/
theorem decoupled_correction_estimate_witness :
    let S := decoupledQuadEntropy
    let q : EuclideanSpace ℝ (Fin 2) := 0
    IsConcaveEntropyOn S (Metric.ball 0 1) ∧ q ∈ Metric.ball 0 1 ∧
      ruppeinerMetric S q 0 1 = 0 ∧
      |omegaCoeff S q 0 1| ≠ 0 ∧
      |(ruppeinerMetric S q 0 1 / ruppeinerMetric S q 0 0) * (temp S 0 q / temp S 1 q)| = 0 := by
  intro S q
  have hmem : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := Metric.mem_ball_self zero_lt_one
  have hg01 : ruppeinerMetric S q 0 1 = 0 := by
    rw [ruppeinerMetric_decoupledQuadEntropy,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
  have hcoeff : omegaCoeff S q 0 1 = 1 / 5 := by
    dsimp only [S, q]
    rw [omegaCoeff_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
      ruppeinerMetric_decoupledQuadEntropy, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      beta_decoupledQuadEntropy_zero, beta_decoupledQuadEntropy_one]
    norm_num
  refine ⟨isConcaveEntropyOn_decoupledQuadEntropy, hmem, hg01, ?_, ?_⟩
  · rw [hcoeff]; norm_num
  · rw [hg01]; simp

/-- Refutation of the universal Eq. (8) (`main.tex:186-192`) dilute-limit vanishing claim:
even on a `C^2` strictly concave entropy surface over an open domain with `g_{01} = 0`,
the fractional MCTE slope `|omegaCoeff S q 0 1|` need not equal
`|(g_{01}/g_{00}) * (χ/A)| = 0`. -/
theorem refute_decoupled_correction_estimate_zero :
    ¬ ∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      IsConcaveEntropyOn S Ω → ∀ q ∈ Ω, ruppeinerMetric S q 0 1 = 0 →
        |omegaCoeff S q 0 1| =
          |(ruppeinerMetric S q 0 1 / ruppeinerMetric S q 0 0) * (temp S 0 q / temp S 1 q)| := by
  intro h
  obtain ⟨hS, hq, hg01, hne, hzero⟩ := decoupled_correction_estimate_witness
  exact hne ((h _ _ hS _ hq hg01).trans hzero)

/-! ### Part 3: Toy Granular Entropy Surface -/

/-- Toy two-channel granular entropy surface
$S(V, \sigma) = a \ln(V - V_J) + b \ln(\sigma_{\max} - \sigma) - c \sigma / (V - V_J)$. -/
def toyEntropy (a b VJ sigmaMax c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * Real.log (q 0 - VJ) + b * Real.log (sigmaMax - q 1) - c * q 1 / (q 0 - VJ)

theorem toyEntropy_def (a b VJ sigmaMax c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toyEntropy a b VJ sigmaMax c q =
      a * Real.log (q 0 - VJ) + b * Real.log (sigmaMax - q 1) - c * q 1 / (q 0 - VJ) := by
  rw [toyEntropy]

/-- Open mathematical domain $\{q \mid V_J < q_0 \land q_1 < \sigma_{\max}\}$ of `toyEntropy`. -/
def toyDomain (VJ sigmaMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | VJ < q 0 ∧ q 1 < sigmaMax}

theorem toyDomain_def (VJ sigmaMax : ℝ) :
    toyDomain VJ sigmaMax = {q | VJ < q 0 ∧ q 1 < sigmaMax} := by
  rw [toyDomain]

@[simp]
theorem mem_toyDomain_iff (VJ sigmaMax : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ toyDomain VJ sigmaMax ↔ VJ < q 0 ∧ q 1 < sigmaMax := by
  rw [toyDomain_def, Set.mem_ofPred_eq]

/-- Physical accessible domain $\{q \mid V_J < q_0 \land 0 \le q_1 < \sigma_{\max}\}$. -/
def toyAccessibleDomain (VJ sigmaMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | VJ < q 0 ∧ 0 ≤ q 1 ∧ q 1 < sigmaMax}

theorem toyAccessibleDomain_def (VJ sigmaMax : ℝ) :
    toyAccessibleDomain VJ sigmaMax = {q | VJ < q 0 ∧ 0 ≤ q 1 ∧ q 1 < sigmaMax} := by
  rw [toyAccessibleDomain]

@[simp]
theorem mem_toyAccessibleDomain_iff (VJ sigmaMax : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ toyAccessibleDomain VJ sigmaMax ↔ VJ < q 0 ∧ 0 ≤ q 1 ∧ q 1 < sigmaMax := by
  rw [toyAccessibleDomain_def, Set.mem_ofPred_eq]

theorem toyAccessibleDomain_subset_toyDomain (VJ sigmaMax : ℝ) :
    toyAccessibleDomain VJ sigmaMax ⊆ toyDomain VJ sigmaMax := by
  intro q hq
  rw [mem_toyAccessibleDomain_iff] at hq
  rw [mem_toyDomain_iff]
  exact ⟨hq.1, hq.2.2⟩

/-- The mathematical domain `toyDomain VJ sigmaMax` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_toyDomain (VJ sigmaMax : ℝ) : IsOpen (toyDomain VJ sigmaMax) := by
  have hset : toyDomain VJ sigmaMax =
      ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) ⁻¹' Set.Ioi VJ) ∩
        ((fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) ⁻¹' Set.Iio sigmaMax) := by
    ext q; simp
  rw [hset]
  exact (isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- The toy entropy surface `toyEntropy` is $C^2$ on `toyDomain VJ sigmaMax`. -/
theorem contDiffOn_toyEntropy (a b VJ sigmaMax c : ℝ) :
    ContDiffOn ℝ 2 (toyEntropy a b VJ sigmaMax c) (toyDomain VJ sigmaMax) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hu : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 - VJ)
      (toyDomain VJ sigmaMax) := p0.contDiff.contDiffOn.sub contDiffOn_const
  have hw : ContDiffOn ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ sigmaMax - q 1)
      (toyDomain VJ sigmaMax) := contDiffOn_const.sub p1.contDiff.contDiffOn
  have hu_ne : ∀ q ∈ toyDomain VJ sigmaMax, q 0 - VJ ≠ 0 :=
    fun q hq ↦ sub_ne_zero.mpr ((mem_toyDomain_iff VJ sigmaMax q).mp hq).1.ne'
  have hw_ne : ∀ q ∈ toyDomain VJ sigmaMax, sigmaMax - q 1 ≠ 0 :=
    fun q hq ↦ sub_ne_zero.mpr ((mem_toyDomain_iff VJ sigmaMax q).mp hq).2.ne'
  have hfun : toyEntropy a b VJ sigmaMax c = fun q ↦
      a * Real.log (q 0 - VJ) + b * Real.log (sigmaMax - q 1) - c * q 1 / (q 0 - VJ) := by
    ext q; exact toyEntropy_def a b VJ sigmaMax c q
  rw [hfun]
  exact ((contDiffOn_const.mul (hu.log hu_ne)).add
    (contDiffOn_const.mul (hw.log hw_ne))).sub
      ((contDiffOn_const.mul p1.contDiff.contDiffOn).div hu hu_ne)

private lemma inv_comp_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {q : E} (hg : HasFDerivAt g g' q) (hne : g q ≠ 0) :
    HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g q ^ 2)⁻¹) • g') q :=
  (hasDerivAt_inv hne).comp_hasFDerivAt q hg

private lemma toyEntropy_hasFDerivAt {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    HasFDerivAt (toyEntropy a b VJ sigmaMax c)
      ((a / (q 0 - VJ) + c * q 1 / (q 0 - VJ) ^ 2) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-b / (sigmaMax - q 1) - c / (q 0 - VJ)) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - VJ) p0 q :=
    p0.hasFDerivAt.sub_const VJ
  have hw : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ sigmaMax - x 1) (-p1) q :=
    p1.hasFDerivAt.const_sub sigmaMax
  have hq' := (mem_toyDomain_iff VJ sigmaMax q).mp hq
  have hu0 : q 0 - VJ ≠ 0 := sub_ne_zero.mpr hq'.1.ne'
  have hw0 : sigmaMax - q 1 ≠ 0 := sub_ne_zero.mpr hq'.2.ne'
  have hS := (((hu.log hu0).const_mul a).fun_add ((hw.log hw0).const_mul b)).fun_sub
    ((p1.hasFDerivAt.const_mul c).fun_mul (inv_comp_hasFDerivAt hu hu0))
  refine (hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp only [toyEntropy_def, div_eq_mul_inv, PiLp.proj_apply, p1]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, neg_apply,
      PiLp.proj_apply, smul_eq_mul, p0, p1]
    field_simp
    ring

/-- Volumetric conjugate intensity $\beta_0 = \frac{a}{V - V_J} + \frac{c\sigma}{(V - V_J)^2}$
on `toyDomain`. -/
theorem beta_toyEntropy_zero {a b VJ sigmaMax c : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ toyDomain VJ sigmaMax) :
    beta (toyEntropy a b VJ sigmaMax c) 0 q =
      a / (q 0 - VJ) + c * q 1 / (q 0 - VJ) ^ 2 := by
  rw [beta_def, (toyEntropy_hasFDerivAt hq).fderiv]; simp

/-- Stress conjugate intensity $\beta_1 = -\frac{b}{\sigma_{\max} - \sigma} - \frac{c}{V - V_J}$
on `toyDomain`. -/
theorem beta_toyEntropy_one {a b VJ sigmaMax c : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ toyDomain VJ sigmaMax) :
    beta (toyEntropy a b VJ sigmaMax c) 1 q =
      -b / (sigmaMax - q 1) - c / (q 0 - VJ) := by
  rw [beta_def, (toyEntropy_hasFDerivAt hq).fderiv]; simp

/-- Positivity of the volumetric inverse compactivity $\beta_0 > 0$ on `toyAccessibleDomain` when
`0 < a` and `0 ≤ c`. -/
theorem beta_toyEntropy_zero_pos {a b VJ sigmaMax c : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hc : 0 ≤ c) (hq : q ∈ toyAccessibleDomain VJ sigmaMax) :
    0 < beta (toyEntropy a b VJ sigmaMax c) 0 q := by
  have hqD := toyAccessibleDomain_subset_toyDomain VJ sigmaMax hq
  rw [beta_toyEntropy_zero hqD]
  have hq' := (mem_toyAccessibleDomain_iff VJ sigmaMax q).mp hq
  have h1 : 0 < a / (q 0 - VJ) := div_pos ha (sub_pos.mpr hq'.1)
  have h2 : 0 ≤ c * q 1 / (q 0 - VJ) ^ 2 :=
    div_nonneg (mul_nonneg hc hq'.2.1) (sq_nonneg _)
  linarith

/-- Negativity of the stress inverse angoricity $\beta_1 < 0$ on `toyDomain` when `0 < b` and
`0 ≤ c`. -/
theorem beta_toyEntropy_one_neg {a b VJ sigmaMax c : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hb : 0 < b) (hc : 0 ≤ c) (hq : q ∈ toyDomain VJ sigmaMax) :
    beta (toyEntropy a b VJ sigmaMax c) 1 q < 0 := by
  rw [beta_toyEntropy_one hq, neg_div]
  have hq' := (mem_toyDomain_iff VJ sigmaMax q).mp hq
  have h1 : 0 < b / (sigmaMax - q 1) := div_pos hb (sub_pos.mpr hq'.2)
  have h2 : 0 ≤ c / (q 0 - VJ) := div_nonneg hc (sub_pos.mpr hq'.1).le
  linarith

private lemma toyEntropy_hasFDerivAt_fderiv {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    HasFDerivAt (fderiv ℝ (toyEntropy a b VJ sigmaMax c))
      (((-a / (q 0 - VJ) ^ 2 - 2 * c * q 1 / (q 0 - VJ) ^ 3) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (c / (q 0 - VJ) ^ 2) •
            (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ((c / (q 0 - VJ) ^ 2) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (-b / (sigmaMax - q 1) ^ 2) •
            (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - VJ) p0 q :=
    p0.hasFDerivAt.sub_const VJ
  have hw : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ sigmaMax - x 1) (-p1) q :=
    p1.hasFDerivAt.const_sub sigmaMax
  have hq' := (mem_toyDomain_iff VJ sigmaMax q).mp hq
  have hu0 : q 0 - VJ ≠ 0 := sub_ne_zero.mpr hq'.1.ne'
  have hw0 : sigmaMax - q 1 ≠ 0 := sub_ne_zero.mpr hq'.2.ne'
  have hu_inv := inv_comp_hasFDerivAt hu hu0
  have hu2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - VJ) ^ 2)
      ((2 * (q 0 - VJ)) • p0) q := by
    simpa [smul_smul] using hu.pow 2
  have hu2_inv := inv_comp_hasFDerivAt hu2 (pow_ne_zero 2 hu0)
  have hw_inv := inv_comp_hasFDerivAt hw hw0
  have hb0_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      a / (x 0 - VJ) + c * x 1 / (x 0 - VJ) ^ 2)
      ((-a / (q 0 - VJ) ^ 2 - 2 * c * q 1 / (q 0 - VJ) ^ 3) • p0 +
        (c / (q 0 - VJ) ^ 2) • p1) q := by
    have hs := (hu_inv.const_mul a).fun_add ((p1.hasFDerivAt.const_mul c).fun_mul hu2_inv)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp only [div_eq_mul_inv, PiLp.proj_apply, p1]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, p0, p1]
      field_simp; ring
  have hb1_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -b / (sigmaMax - x 1) - c / (x 0 - VJ))
      ((c / (q 0 - VJ) ^ 2) • p0 + (-b / (sigmaMax - q 1) ^ 2) • p1) q := by
    have hs := (hw_inv.const_mul (-b)).fun_sub (hu_inv.const_mul c)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp only [div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, sub_apply, smul_apply, neg_apply,
        PiLp.proj_apply, smul_eq_mul, p0, p1]
      field_simp; ring
  have hsum := (hb0_deriv.smul_const p0).fun_add (hb1_deriv.smul_const p1)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_toyDomain VJ sigmaMax).mem_nhds hq] with x hx
  exact (toyEntropy_hasFDerivAt hx).fderiv

/-- Ruppeiner metric diagonal component $g_{00} = \frac{a}{(V - V_J)^2} +
\frac{2c\sigma}{(V - V_J)^3}$ on `toyDomain`. -/
theorem ruppeinerMetric_toyEntropy_00 {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q 0 0 =
      a / (q 0 - VJ) ^ 2 + 2 * c * q 1 / (q 0 - VJ) ^ 3 := by
  rw [ruppeinerMetric_apply, (toyEntropy_hasFDerivAt_fderiv hq).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]; ring

/-- Ruppeiner metric off-diagonal component $g_{01} = -\frac{c}{(V - V_J)^2}$ on `toyDomain`. -/
theorem ruppeinerMetric_toyEntropy_01 {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q 0 1 = -c / (q 0 - VJ) ^ 2 := by
  rw [ruppeinerMetric_apply, (toyEntropy_hasFDerivAt_fderiv hq).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]; ring

/-- Ruppeiner metric off-diagonal component $g_{10} = -\frac{c}{(V - V_J)^2}$ on `toyDomain`. -/
theorem ruppeinerMetric_toyEntropy_10 {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q 1 0 = -c / (q 0 - VJ) ^ 2 := by
  rw [ruppeinerMetric_apply, (toyEntropy_hasFDerivAt_fderiv hq).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]; ring

/-- Ruppeiner metric diagonal component $g_{11} = \frac{b}{(\sigma_{\max} - \sigma)^2}$ on
`toyDomain`. -/
theorem ruppeinerMetric_toyEntropy_11 {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q 1 1 = b / (sigmaMax - q 1) ^ 2 := by
  rw [ruppeinerMetric_apply, (toyEntropy_hasFDerivAt_fderiv hq).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]; ring

/-- Stress-softening off-diagonal curvature sign: for positive coupling `0 < c`, `g_{01} < 0` on
`toyDomain`. -/
theorem toyEntropy_g12_neg {a b VJ sigmaMax c : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hq : q ∈ toyDomain VJ sigmaMax) :
    ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q 0 1 < 0 := by
  rw [ruppeinerMetric_toyEntropy_01 hq, neg_div]
  have hq' := (mem_toyDomain_iff VJ sigmaMax q).mp hq
  have hpos : 0 < c / (q 0 - VJ) ^ 2 :=
    div_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hq'.1.ne'))
  linarith

/-- Determinant of the Ruppeiner metric for `toyEntropy` on `toyDomain`. -/
theorem det_ruppeinerMetric_toyEntropy {a b VJ sigmaMax c : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ toyDomain VJ sigmaMax) :
    (ruppeinerMetric (toyEntropy a b VJ sigmaMax c) q).det =
      (b / (sigmaMax - q 1) ^ 2) *
          (a / (q 0 - VJ) ^ 2 + 2 * c * q 1 / (q 0 - VJ) ^ 3) -
        c ^ 2 / (q 0 - VJ) ^ 4 := by
  rw [Matrix.det_fin_two, ruppeinerMetric_toyEntropy_00 hq, ruppeinerMetric_toyEntropy_11 hq,
    ruppeinerMetric_toyEntropy_01 hq, ruppeinerMetric_toyEntropy_10 hq]
  have hq' := (mem_toyDomain_iff VJ sigmaMax q).mp hq
  have hu : q 0 - VJ ≠ 0 := sub_ne_zero.mpr hq'.1.ne'
  field_simp

/-- Sound MCTE invariance for channel 0 along any smooth entropy level set of `toyEntropy` in
`toyAccessibleDomain` (`0 < a`, `0 ≤ c`), holding even though $\beta_1 < 0$. -/
theorem toyEntropy_mcte_invariant_on_levelSet {a b VJ sigmaMax c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam t₀ t : ℝ}
    (hγ : ∀ s ∈ Set.uIcc t₀ t, γ s ∈ toyAccessibleDomain VJ sigmaMax)
    (hγ_diff : ∀ s ∈ Set.uIcc t₀ t, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc t₀ t))
    (hlevel : ∀ s ∈ Set.uIcc t₀ t,
      HasDerivAt (fun u ↦ toyEntropy a b VJ sigmaMax c (γ u)) 0 s) :
    zetaAlongPath (toyEntropy a b VJ sigmaMax c) 0 lam γ t₀ t *
        temp (toyEntropy a b VJ sigmaMax c) 0 (γ t) =
      lam * temp (toyEntropy a b VJ sigmaMax c) 0 (γ t₀) :=
  mcte_invariant_on_levelSet_of_pos (isOpen_toyDomain VJ sigmaMax)
    (contDiffOn_toyEntropy a b VJ sigmaMax c)
    (fun s hs ↦ beta_toyEntropy_zero_pos ha hc (hγ s hs))
    (fun s hs ↦ toyAccessibleDomain_subset_toyDomain VJ sigmaMax (hγ s hs))
    hγ_diff hγ_cont hlevel

end

end

end Papers.arxiv_2605_15653
