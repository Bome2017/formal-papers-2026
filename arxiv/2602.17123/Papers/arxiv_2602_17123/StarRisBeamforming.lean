module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.PowerControl

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# STAR-RIS Coefficient Matrix Lifting, SDP Relaxation, and Algorithm 1 Convergence

Semidefinite lifting trace identities (eqs. (12) and (14)), rank-one positive semidefinite
recovery and subproblem equivalence (eqs. (13) and (15)), Rayleigh quotient and maximum-eigenvalue
subgradient inequalities (eq. (17)), trace-eigenvalue rank characterization, convexity of the
penalized SDP relaxation (18), and monotone convergence of Algorithm 1 (Theorem 2) for STAR-RIS-
enhanced Metaverse AR systems (`arXiv:2602.17123v1`).

## Main declarations

- **Matrix lifting & trace identity**: `liftedBeamMatrix_posSemidef`,
  `liftedChannelMatrix_posSemidef`, `liftedBeamMatrix_rank`,
  `trace_liftedBeamMatrix_mul_liftedChannelMatrix`, `sdmaRateLifted_eq_sdmaRateSurrogate`.
- **Rank-one recovery & equivalence**: `exists_starRisConfig_of_rank_one_posSemidef`,
  `beamformingSubproblem_iff_config`.
- **Spectral subgradient & rank-1 characterization**: `rayleigh_le_maxEigenvalue`,
  `maxEigenvalue_subgradient`, `maxEigenvalue_le_trace_re`,
  `trace_re_eq_maxEigenvalue_iff_rank_one`.
- **SDP relaxation & Algorithm 1 (Theorem 2)**: `convex_sdpRelaxationFeasible`,
  `convexOn_algorithm1SurrogateObj`, `algorithm1_penalizedObj_antitone`,
  `algorithm1_penalizedObj_bddBelow`, `algorithm1_penalizedObj_tendsto`,
  `algorithm1_rank_one_recovery`, `algorithm1_improves_beamformingStep`.

## Source correspondence

Corresponds to Section III-B of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`:
- Trace lifting identity (eq. (12)) and lifted subproblems (eqs. (13)–(15)).
- Maximum eigenvalue subgradient (eq. (17)), SDP relaxation (18), Algorithm 1, and Theorem 2.

## Formalization Notes

Theorem 2 literally asserts convergence to the optimal STAR-RIS coefficient matrix in finitely many
iterations; we prove monotone descent, boundedness below, convergence of the penalized objective
sequence (`Tendsto`), finite-iteration `ε`-stationarity, and rank-one recovery when the penalty
residual vanishes, with a compiling counterexample to literal finite-step global optimality in
`Papers/arxiv_2602_17123/Errata.lean`.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

/-! ### 1. Matrix Lifting Trace Identities and Rank-One Recovery (Eqs. (12)–(15)) -/

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simp [Complex.mul_conj]

private lemma posSemidef_vecMulVec_star {ι : Type*} (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star, mul_comm]
  · have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec v (star v) i j * xj) =
          (Complex.normSq (x.sum fun i xi ↦ star xi * v i) : ℂ) := by
      dsimp only [Finsupp.sum]
      rw [← mul_star_self_eq_normSq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
      ring
    rw [hquad]
    simpa using Complex.normSq_nonneg (x.sum fun i xi ↦ star xi * v i)

/-- Positive semidefiniteness of the lifted STAR-RIS beamforming matrix `V̂_i = v̂_i v̂_i^H`. -/
theorem liftedBeamMatrix_posSemidef {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    (liftedBeamMatrix cfg m).PosSemidef := by
  rw [liftedBeamMatrix_def]
  exact posSemidef_vecMulVec_star _

/-- Positive semidefiniteness of the lifted channel matrix `H_k = h_k h_k^H`. -/
theorem liftedChannelMatrix_posSemidef {K N : ℕ} (net : StarRisNetwork K N) (k : Fin K) :
    (liftedChannelMatrix net k).PosSemidef := by
  rw [liftedChannelMatrix_def]
  exact posSemidef_vecMulVec_star _

/-- First `N` diagonal entries of `liftedBeamMatrix cfg m` equal `γ_{m,n}`. -/
@[simp] theorem liftedBeamMatrix_diag_castSucc {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode)
    (n : Fin N) :
    liftedBeamMatrix cfg m n.castSucc n.castSucc = (cfg.amp m n : ℂ) := by
  rw [liftedBeamMatrix_def, Matrix.vecMulVec_apply, Pi.star_apply, risSteeringVec_castSucc,
    ← StarRisConfig.coeffVec_apply, mul_star_self_eq_normSq, cfg.normSq_coeffVec m n]

/-- Last diagonal entry of `liftedBeamMatrix cfg m` equals `1`. -/
@[simp] theorem liftedBeamMatrix_diag_last {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    liftedBeamMatrix cfg m (Fin.last N) (Fin.last N) = 1 := by
  rw [liftedBeamMatrix_def, Matrix.vecMulVec_apply, Pi.star_apply, risSteeringVec_last,
    star_one, mul_one]

private lemma rank_pos_of_ne_zero {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : A ≠ 0) : 0 < A.rank := by
  by_contra h0
  have hr : A.rank = 0 := by omega
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hzero : A = 0 := by
    ext i j
    have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hmem i
  exact hA hzero

/-- Rank of `liftedBeamMatrix cfg m` equals `1`. -/
theorem liftedBeamMatrix_rank {N : ℕ} (cfg : StarRisConfig N) (m : StarRisMode) :
    (liftedBeamMatrix cfg m).rank = 1 := by
  rw [liftedBeamMatrix_def]
  have hle : (Matrix.vecMulVec (risSteeringVec N (cfg.amp m) (cfg.phase m))
      (star (risSteeringVec N (cfg.amp m) (cfg.phase m)))).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le _ _
  have hne : Matrix.vecMulVec (risSteeringVec N (cfg.amp m) (cfg.phase m))
      (star (risSteeringVec N (cfg.amp m) (cfg.phase m))) ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 (Fin.last N)) (Fin.last N)
    rw [← liftedBeamMatrix_def, liftedBeamMatrix_diag_last] at hent
    exact one_ne_zero hent
  have hpos : 0 < (Matrix.vecMulVec (risSteeringVec N (cfg.amp m) (cfg.phase m))
      (star (risSteeringVec N (cfg.amp m) (cfg.phase m)))).rank :=
    rank_pos_of_ne_zero hne
  omega

private lemma trace_vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (v h : ι → ℂ) :
    ((Matrix.vecMulVec v (star v) * Matrix.vecMulVec h (star h)).trace).re =
      Complex.normSq (star h ⬝ᵥ v) := by
  have htr :
      (Matrix.vecMulVec v (star v) * Matrix.vecMulVec h (star h)).trace =
        (Complex.normSq (star h ⬝ᵥ v) : ℂ) := by
    rw [← mul_star_self_eq_normSq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [htr, Complex.ofReal_re]

/-- Trace lifting identity: `Re(Tr(V̂_{i(k)} H_k)) = |h_{d,k} + h_r^H Γ_{i(k)} h_{I,k}|^2`. -/
theorem trace_liftedBeamMatrix_mul_liftedChannelMatrix {K N : ℕ} (net : StarRisNetwork K N)
    (cfg : StarRisConfig N) (k : Fin K) :
    ((liftedBeamMatrix cfg (net.space k) * liftedChannelMatrix net k).trace).re =
      effectiveGain net cfg k := by
  rw [liftedBeamMatrix_def, liftedChannelMatrix_def, trace_vecMulVec_mul_vecMulVec]
  have hdot :
      star (cascadedChannelVec net k) ⬝ᵥ
          risSteeringVec N (cfg.amp (net.space k)) (cfg.phase (net.space k)) =
        effectiveChannel net cfg k := by
    rw [dotProduct, Fin.sum_univ_castSucc, effectiveChannel_eq_sum]
    simp only [Pi.star_apply, cascadedChannelVec_castSucc, cascadedChannelVec_last,
      risSteeringVec_castSucc, risSteeringVec_last, star_mul', star_star, mul_one,
      ← StarRisConfig.coeffVec_apply]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdot, effectiveGain_def, Complex.normSq_eq_norm_sq]

/-- Agreement of the lifted surrogate rate `sdmaRateLifted` with `sdmaRateSurrogate` on lifted
rank-one STAR-RIS matrices `(V̂_t, V̂_r)`. -/
theorem sdmaRateLifted_eq_sdmaRateSurrogate {K N : ℕ} (net : StarRisNetwork K N)
    (p : Fin K → ℝ) (cfg : StarRisConfig N) (y : Fin K → ℝ) (k : Fin K) :
    sdmaRateLifted net p (liftedBeamMatrix cfg .transmit)
      (liftedBeamMatrix cfg .reflect) y k =
      sdmaRateSurrogate net p cfg y k := by
  rw [sdmaRateLifted_def, sdmaRateSurrogate_def]
  have hgain :
      ∀ j : Fin K,
        ((selectModeMatrix (net.space j) (liftedBeamMatrix cfg .reflect)
            (liftedBeamMatrix cfg .transmit) * liftedChannelMatrix net j).trace).re =
          effectiveGain net cfg j := by
    intro j
    have hsel :
        selectModeMatrix (net.space j) (liftedBeamMatrix cfg .reflect)
            (liftedBeamMatrix cfg .transmit) =
          liftedBeamMatrix cfg (net.space j) := by
      cases net.space j <;> rfl
    rw [hsel, trace_liftedBeamMatrix_mul_liftedChannelMatrix]
  simp_rw [hgain]
  rfl

private lemma rank_one_hermitian_factor {N : ℕ}
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hH : V.IsHermitian)
    (hrank : V.rank = 1) (hlast : V (Fin.last N) (Fin.last N) = 1) :
    let w : Fin (N + 1) → ℂ := fun a ↦ V a (Fin.last N)
    V = Matrix.vecMulVec w (star w) := by
  intro w
  have hw_mem : w ∈ LinearMap.range V.mulVecLin := by
    refine ⟨Pi.single (Fin.last N) 1, ?_⟩
    ext a
    simp [Matrix.mulVec_single, w]
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : w (Fin.last N) = 0 := congrFun h0 (Fin.last N)
    simp only [w, hlast] at h1
    exact one_ne_zero h1
  have hfin : Module.finrank ℂ (LinearMap.range V.mulVecLin) = 1 := hrank
  have hspan := (finrank_eq_one_iff_of_ne_zero' ⟨w, hw_mem⟩
    (Subtype.coe_ne_coe.mp hw_ne)).mp hfin
  ext a b
  have hcol_mem : (fun x ↦ V x b) ∈ LinearMap.range V.mulVecLin := by
    refine ⟨Pi.single b 1, ?_⟩
    ext x
    simp [Matrix.mulVec_single]
  obtain ⟨c, hc⟩ := hspan ⟨fun x ↦ V x b, hcol_mem⟩
  have hca : ∀ x, c * w x = V x b := fun x ↦ congrFun (congrArg Subtype.val hc) x
  have hc_eq : c = star (w b) := by
    have hclast := hca (Fin.last N)
    simp only [w, hlast, mul_one] at hclast
    dsimp only [w]
    rw [hclast, ← hH.apply b (Fin.last N), star_star]
  rw [← hca a, hc_eq, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]

private lemma exists_phases_of_rank_one_factor {N : ℕ}
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hH : V.IsHermitian)
    (hrank : V.rank = 1) (hlast : V (Fin.last N) (Fin.last N) = 1)
    (γ : Fin N → ℝ) (hdiag : ∀ n, V n.castSucc n.castSucc = (γ n : ℂ)) :
    ∃ θ : Fin N → ℝ,
      (∀ n, 0 ≤ θ n ∧ θ n ≤ 2 * Real.pi) ∧
      V = Matrix.vecMulVec (risSteeringVec N γ θ) (star (risSteeringVec N γ θ)) := by
  let w : Fin (N + 1) → ℂ := fun a ↦ V a (Fin.last N)
  have hfac : V = Matrix.vecMulVec w (star w) :=
    rank_one_hermitian_factor V hH hrank hlast
  let θ : Fin N → ℝ := fun n ↦
    if 0 ≤ Complex.arg (w n.castSucc) then Complex.arg (w n.castSucc)
    else Complex.arg (w n.castSucc) + 2 * Real.pi
  refine ⟨θ, fun n ↦ ?_, ?_⟩
  · dsimp only [θ]
    split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · have hgt : -Real.pi < Complex.arg (w n.castSucc) := Complex.neg_pi_lt_arg _
      have hlt : Complex.arg (w n.castSucc) < 0 := not_le.mp h0
      exact ⟨by linarith, by linarith⟩
  · rw [hfac]
    have hw_eq : risSteeringVec N γ θ = w := by
      ext a
      induction a using Fin.lastCases with
      | last =>
        rw [risSteeringVec_last]
        exact hlast.symm
      | cast n =>
        rw [risSteeringVec_castSucc]
        have hwn : w n.castSucc * star (w n.castSucc) = (γ n : ℂ) := by
          have hd := congrFun (congrFun hfac n.castSucc) n.castSucc
          rw [hdiag n, Matrix.vecMulVec_apply, Pi.star_apply] at hd
          exact hd.symm
        have hnorm : ‖w n.castSucc‖ = Real.sqrt (γ n) := by
          have hsq : ‖w n.castSucc‖ ^ 2 = γ n := by
            rw [← Complex.normSq_eq_norm_sq]
            have hre : (w n.castSucc * star (w n.castSucc)).re = Complex.normSq (w n.castSucc) := by
              rw [mul_star_self_eq_normSq, Complex.ofReal_re]
            rw [← hre, hwn, Complex.ofReal_re]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have hexp : Complex.exp ((θ n : ℂ) * Complex.I) =
            Complex.exp ((Complex.arg (w n.castSucc) : ℂ) * Complex.I) := by
          dsimp only [θ]
          split_ifs
          · rfl
          · push_cast
            rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [← hnorm, mul_comm Complex.I (θ n : ℂ), hexp]
        exact Complex.norm_mul_exp_arg_mul_I (w n.castSucc)
    rw [hw_eq]

/-- Rank-one positive semidefinite recovery: any pair of rank-one positive semidefinite matrices
`(V̂_t, V̂_r)` with diagonal entries `γ_t, γ_r`, unit `(N+1, N+1)` entry, `γ_{t,n} + γ_{r,n} = 1`,
and `0 ≤ γ_{i,n}` arises from a passive `StarRisConfig N`. -/
theorem exists_starRisConfig_of_rank_one_posSemidef {N : ℕ}
    {Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {γt γr : Fin N → ℝ}
    (hVt_psd : Vt.PosSemidef) (hVr_psd : Vr.PosSemidef)
    (hVt_rank : Vt.rank = 1) (hVr_rank : Vr.rank = 1)
    (hdiag : ∀ n, Vt n.castSucc n.castSucc = (γt n : ℂ) ∧
      Vr n.castSucc n.castSucc = (γr n : ℂ))
    (hVt_last : Vt (Fin.last N) (Fin.last N) = 1)
    (hVr_last : Vr (Fin.last N) (Fin.last N) = 1)
    (hsum : ∀ n, γt n + γr n = 1)
    (hnn : ∀ n, 0 ≤ γt n ∧ 0 ≤ γr n) :
    ∃ cfg : StarRisConfig N,
      liftedBeamMatrix cfg .transmit = Vt ∧ liftedBeamMatrix cfg .reflect = Vr := by
  obtain ⟨θt, hθt, hVt_eq⟩ := exists_phases_of_rank_one_factor Vt hVt_psd.isHermitian hVt_rank
    hVt_last γt (fun n ↦ (hdiag n).1)
  obtain ⟨θr, hθr, hVr_eq⟩ := exists_phases_of_rank_one_factor Vr hVr_psd.isHermitian hVr_rank
    hVr_last γr (fun n ↦ (hdiag n).2)
  refine ⟨{
    ampReflect := γr
    ampTransmit := γt
    phaseReflect := θr
    phaseTransmit := θt
    phaseReflect_nonneg := fun n ↦ (hθr n).1
    phaseReflect_le_two_pi := fun n ↦ (hθr n).2
    phaseTransmit_nonneg := fun n ↦ (hθt n).1
    phaseTransmit_le_two_pi := fun n ↦ (hθt n).2
    amp_sum_eq_one := hsum
    ampReflect_nonneg := fun n ↦ (hnn n).2
    ampTransmit_nonneg := fun n ↦ (hnn n).1
  }, ?_, ?_⟩
  · rw [liftedBeamMatrix_def]
    exact hVt_eq.symm
  · rw [liftedBeamMatrix_def]
    exact hVr_eq.symm

/-- Equivalence between the rank-one lifted STAR-RIS beamforming subproblem and passive
configuration feasibility `IsBeamformingConfigFeasible`. -/
theorem beamformingSubproblem_iff_config {K N : ℕ} (net : StarRisNetwork K N)
    (fL p fS y : Fin K → ℝ) (t : ℝ) :
    (∃ Vt Vr γt γr, IsBeamformingSubproblemFeasible net fL p fS y Vt Vr γt γr t) ↔
      (∃ cfg : StarRisConfig N, IsBeamformingConfigFeasible net fL p fS y cfg t) := by
  constructor
  · rintro ⟨Vt, Vr, γt, γr, hfeas⟩
    rw [isBeamformingSubproblemFeasible_def] at hfeas
    rcases hfeas with ⟨hR, hdt, hT, hEl, hE, hdiag, hVt1, hVr1, hVt_psd, hVr_psd,
      hVt_rk, hVr_rk, hsum, hnn⟩
    obtain ⟨cfg, hVt_eq, hVr_eq⟩ := exists_starRisConfig_of_rank_one_posSemidef
      hVt_psd hVr_psd hVt_rk hVr_rk hdiag hVt1 hVr1 hsum hnn
    refine ⟨cfg, ?_⟩
    rw [isBeamformingConfigFeasible_def]
    have hrate : ∀ k, sdmaRateSurrogate net p cfg y k = sdmaRateLifted net p Vt Vr y k := by
      intro k
      rw [← hVt_eq, ← hVr_eq, sdmaRateLifted_eq_sdmaRateSurrogate]
    simp_rw [hrate]
    exact ⟨hR, hdt, hT, hEl, hE⟩
  · rintro ⟨cfg, hfeas⟩
    rw [isBeamformingConfigFeasible_def] at hfeas
    rcases hfeas with ⟨hR, hdt, hT, hEl, hE⟩
    refine ⟨liftedBeamMatrix cfg .transmit, liftedBeamMatrix cfg .reflect,
      cfg.ampTransmit, cfg.ampReflect, ?_⟩
    rw [isBeamformingSubproblemFeasible_def]
    have hrate : ∀ k, sdmaRateLifted net p (liftedBeamMatrix cfg .transmit)
        (liftedBeamMatrix cfg .reflect) y k = sdmaRateSurrogate net p cfg y k :=
      fun k ↦ sdmaRateLifted_eq_sdmaRateSurrogate net p cfg y k
    simp_rw [hrate]
    refine ⟨hR, hdt, hT, hEl, hE, fun n ↦ ⟨?_, ?_⟩, ?_, ?_,
      liftedBeamMatrix_posSemidef cfg .transmit, liftedBeamMatrix_posSemidef cfg .reflect,
      liftedBeamMatrix_rank cfg .transmit, liftedBeamMatrix_rank cfg .reflect,
      cfg.amp_sum_eq_one, fun n ↦ ⟨cfg.ampTransmit_nonneg n, cfg.ampReflect_nonneg n⟩⟩
    · exact liftedBeamMatrix_diag_castSucc cfg .transmit n
    · exact liftedBeamMatrix_diag_castSucc cfg .reflect n
    · exact liftedBeamMatrix_diag_last cfg .transmit
    · exact liftedBeamMatrix_diag_last cfg .reflect

/-! ### 2. Rayleigh Quotient, Eigenvalue Subgradient (17), and Rank-1 Trace Equality -/

/-- **Rayleigh quotient upper bound**: for any Hermitian matrix `A` and unit vector `u`,
`Re(u^H A u) ≤ λ_max(A)`. -/
theorem rayleigh_le_maxEigenvalue {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : A.IsHermitian) {u : Fin (m + 1) → ℂ} (hu : ‖WithLp.toLp 2 u‖ = 1) :
    (star u ⬝ᵥ A *ᵥ u).re ≤ maxEigenvalue A hA := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := hA.eigenvectorUnitary
  let Uh : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Uᴴ
  let w : Fin (m + 1) → ℂ := Uh *ᵥ u
  have hUh_eq : Uh = star U := (Matrix.star_eq_conjTranspose U).symm
  have hUU : U * Uh = 1 := by
    rw [hUh_eq]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hw_normSq : ∑ i : Fin (m + 1), Complex.normSq (w i) = 1 := by
    have hdot : (star w ⬝ᵥ w).re = (star u ⬝ᵥ u).re := by
      have h1 : star w ⬝ᵥ w = star u ⬝ᵥ u := by
        calc
          star w ⬝ᵥ w
            = (star u ᵥ* U) ⬝ᵥ (Uh *ᵥ u) := by
                simp only [w, Matrix.star_mulVec, Uh, Matrix.conjTranspose_conjTranspose]
          _ = star u ⬝ᵥ (U *ᵥ (Uh *ᵥ u)) := by
                rw [← Matrix.dotProduct_mulVec]
          _ = star u ⬝ᵥ (U * Uh) *ᵥ u := by
                rw [← Matrix.mulVec_mulVec]
          _ = star u ⬝ᵥ u := by rw [hUU, Matrix.one_mulVec]
      rw [h1]
    have hsum_w : (star w ⬝ᵥ w).re = ∑ i : Fin (m + 1), Complex.normSq (w i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, mul_star_self_eq_normSq, Complex.ofReal_re]
    have hsum_u : (star u ⬝ᵥ u).re = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, mul_star_self_eq_normSq, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hsum_w, hdot, hsum_u, hu, one_pow]
  have hspec : A = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uh) := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hUh_eq, Matrix.mul_assoc] at hs
    exact hs
  have hray :
      (star u ⬝ᵥ A *ᵥ u).re = ∑ i : Fin (m + 1), hA.eigenvalues i * Complex.normSq (w i) := by
    have hquad : star u ⬝ᵥ A *ᵥ u =
        ∑ i : Fin (m + 1), (hA.eigenvalues i : ℂ) * (w i * star (w i)) := by
      calc
        star u ⬝ᵥ A *ᵥ u
          = star u ⬝ᵥ (U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uh)) *ᵥ u := by
              conv_lhs => rw [hspec]
        _ = star u ⬝ᵥ
              (U *ᵥ ((Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uh) *ᵥ u)) := by
              rw [← Matrix.mulVec_mulVec]
        _ = (star u ᵥ* U) ⬝ᵥ
              (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *ᵥ (Uh *ᵥ u)) := by
              rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *ᵥ w := by
              simp only [w, Matrix.star_mulVec, Uh, Matrix.conjTranspose_conjTranspose]
        _ = ∑ i : Fin (m + 1), (hA.eigenvalues i : ℂ) * (w i * star (w i)) := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    rw [hquad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_star_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hray, maxEigenvalue_def]
  let e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have hreidx :
      ∑ i : Fin (m + 1), hA.eigenvalues i * Complex.normSq (w i) =
        ∑ j : Fin (Fintype.card (Fin (m + 1))), hA.eigenvalues₀ j * Complex.normSq (w (e j)) := by
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
    rw [hA.eigenvalues_apply_equivOfCardEq j]
  have hw_normSq' : ∑ j : Fin (Fintype.card (Fin (m + 1))), Complex.normSq (w (e j)) = 1 :=
    (Fintype.sum_equiv e (fun j ↦ Complex.normSq (w (e j)))
      (fun i ↦ Complex.normSq (w i)) fun _ ↦ rfl).trans hw_normSq
  rw [hreidx]
  calc
    ∑ j : Fin (Fintype.card (Fin (m + 1))), hA.eigenvalues₀ j * Complex.normSq (w (e j))
      ≤ ∑ j : Fin (Fintype.card (Fin (m + 1))),
          hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * Complex.normSq (w (e j)) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
          exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    _ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ∑ j : Fin (Fintype.card (Fin (m + 1))), Complex.normSq (w (e j)) :=
          (Finset.mul_sum _ _ _).symm
    _ = hA.eigenvalues₀ 0 := by
          rw [hw_normSq', mul_one]
          congr 1

/-- Maximum eigenvalue subgradient inequality: if `u` is a unit eigenvector of Hermitian `B` for
`λ_max(B)`, then for any Hermitian `A`, `λ_max(B) + Re(u^H (A - B) u) ≤ λ_max(A)`. -/
theorem maxEigenvalue_subgradient {m : ℕ}
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {u : Fin (m + 1) → ℂ} (hu : ‖WithLp.toLp 2 u‖ = 1)
    (heig : B *ᵥ u = (maxEigenvalue B hB : ℂ) • u) :
    maxEigenvalue B hB + (star u ⬝ᵥ (A - B) *ᵥ u).re ≤ maxEigenvalue A hA := by
  have hu_norm : star u ⬝ᵥ u = 1 := by
    have hu2 : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [hu, one_pow]
    have hsum : (star u ⬝ᵥ u).re = 1 := by
      rw [← hu2, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, mul_star_self_eq_normSq, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have him : (star u ⬝ᵥ u).im = 0 := by
      dsimp only [dotProduct, Pi.star_apply]
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_comm, mul_star_self_eq_normSq, Complex.ofReal_im]
    exact Complex.ext hsum him
  have hB_ray : (star u ⬝ᵥ B *ᵥ u).re = maxEigenvalue B hB := by
    rw [heig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsub : (star u ⬝ᵥ (A - B) *ᵥ u).re = (star u ⬝ᵥ A *ᵥ u).re - (star u ⬝ᵥ B *ᵥ u).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hsub, hB_ray]
  linarith [rayleigh_le_maxEigenvalue A hA hu]

private lemma trace_re_eq_sum_eigenvalues₀ {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.IsHermitian) :
    (A.trace).re = ∑ i : Fin (Fintype.card (Fin (m + 1))), hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ ?_).symm
  erw [Complex.ofReal_re]
  exact (hA.eigenvalues_apply_equivOfCardEq i).symm

/-- For any positive semidefinite matrix `A`, `λ_max(A) ≤ Re(Tr(A))`. -/
theorem maxEigenvalue_le_trace_re {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.PosSemidef) :
    maxEigenvalue A hA.isHermitian ≤ (A.trace).re := by
  rw [maxEigenvalue_def, trace_re_eq_sum_eigenvalues₀ A hA.isHermitian]
  have h0 : (0 : Fin (Fintype.card (Fin (m + 1)))) = ⟨0, Fintype.card_pos⟩ := rfl
  rw [h0]
  exact Finset.single_le_sum (fun i _ ↦ hA.eigenvalues₀_nonneg i) (Finset.mem_univ _)

/-- Rank-one trace characterization: for any nonzero positive semidefinite matrix `A`,
`Re(Tr(A)) = λ_max(A)` if and only if `A.rank = 1`. -/
theorem trace_re_eq_maxEigenvalue_iff_rank_one {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hA : A.PosSemidef) (hne : A ≠ 0) :
    (A.trace).re = maxEigenvalue A hA.isHermitian ↔ A.rank = 1 := by
  rw [maxEigenvalue_def, trace_re_eq_sum_eigenvalues₀ A hA.isHermitian]
  have hpos : 0 < A.rank := rank_pos_of_ne_zero hne
  let idx0 : Fin (Fintype.card (Fin (m + 1))) := ⟨0, Fintype.card_pos⟩
  have h0 : (0 : Fin (Fintype.card (Fin (m + 1)))) = idx0 := rfl
  rw [h0]
  constructor
  · intro hsum
    have hrest : ∑ i ∈ Finset.univ.erase idx0, hA.isHermitian.eigenvalues₀ i = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ hA.isHermitian.eigenvalues₀
        (Finset.mem_univ idx0)
      linarith
    have hzero : ∀ i : Fin (Fintype.card (Fin (m + 1))),
        1 ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0 := by
      intro i hi
      have hne0 : i ≠ idx0 := fun h0' ↦ by
        have hv : (i : ℕ) = 0 := congrArg Fin.val h0'
        omega
      exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hA.eigenvalues₀_nonneg j) |>.mp
        hrest i (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ i⟩)
    have hle1 : A.rank ≤ 1 := (hA.rank_le_iff_eigenvalues₀_eq_zero 1).mpr hzero
    omega
  · intro hrk
    have hzero : ∀ i : Fin (Fintype.card (Fin (m + 1))),
        1 ≤ (i : ℕ) → hA.isHermitian.eigenvalues₀ i = 0 :=
      fun i hi ↦ hA.eigenvalues₀_eq_zero_of_rank_le hrk.le i hi
    rw [← Finset.add_sum_erase Finset.univ hA.isHermitian.eigenvalues₀ (Finset.mem_univ idx0)]
    have hrest : ∑ i ∈ Finset.univ.erase idx0, hA.isHermitian.eigenvalues₀ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ hzero i ?_
      have hne0 : i ≠ idx0 := (Finset.mem_erase.mp hi).1
      exact Nat.pos_of_ne_zero fun hval ↦ hne0 (Fin.ext hval)
    linarith

/-! ### 3. SDP Relaxation (18) Convexity and Algorithm 1 Convergence (Theorem 2) -/

private lemma log_comb_ge {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log u + b * Real.log v ≤ Real.log (a * u + b * v) := by
  have hw : 0 < a * u + b * v := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)
  have h1 : Real.log u - Real.log (a * u + b * v) ≤ u / (a * u + b * v) - 1 := by
    rw [← Real.log_div hu.ne' hw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hw)
  have h2 : Real.log v - Real.log (a * u + b * v) ≤ v / (a * u + b * v) - 1 := by
    rw [← Real.log_div hv.ne' hw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hv hw)
  have hcomb :
      a * (Real.log u - Real.log (a * u + b * v)) +
        b * (Real.log v - Real.log (a * u + b * v)) ≤
      a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) = 0 := by
    have hw' : a * u + b * v ≠ 0 := hw.ne'
    calc
      a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1)
        = (a * u + b * v) / (a * u + b * v) - (a + b) := by ring
      _ = 1 - 1 := by rw [div_self hw', hab]
      _ = 0 := sub_self 1
  have hlhs :
      a * (Real.log u - Real.log (a * u + b * v)) +
        b * (Real.log v - Real.log (a * u + b * v)) =
      a * Real.log u + b * Real.log v - Real.log (a * u + b * v) := by
    calc
      a * (Real.log u - Real.log (a * u + b * v)) +
          b * (Real.log v - Real.log (a * u + b * v))
        = a * Real.log u + b * Real.log v - (a + b) * Real.log (a * u + b * v) := by ring
      _ = a * Real.log u + b * Real.log v - Real.log (a * u + b * v) := by rw [hab, one_mul]
  linarith

private lemma trace_selectMode_comb {K N : ℕ} (net : StarRisNetwork K N)
    (Vt₁ Vr₁ Vt₂ Vr₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (a b : ℝ) (j : Fin K) :
    ((selectModeMatrix (net.space j) (a • Vr₁ + b • Vr₂) (a • Vt₁ + b • Vt₂) *
        liftedChannelMatrix net j).trace).re =
      a * ((selectModeMatrix (net.space j) Vr₁ Vt₁ * liftedChannelMatrix net j).trace).re +
        b * ((selectModeMatrix (net.space j) Vr₂ Vt₂ * liftedChannelMatrix net j).trace).re := by
  have hsel :
      selectModeMatrix (net.space j) (a • Vr₁ + b • Vr₂) (a • Vt₁ + b • Vt₂) =
        a • selectModeMatrix (net.space j) Vr₁ Vt₁ +
          b • selectModeMatrix (net.space j) Vr₂ Vt₂ := by
    cases net.space j <;> simp
  rw [hsel, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma trace_selectMode_nonneg_of_posSemidef {K N : ℕ} (net : StarRisNetwork K N)
    {Vt Vr : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hVt : Vt.PosSemidef) (hVr : Vr.PosSemidef) (j : Fin K) :
    0 ≤ ((selectModeMatrix (net.space j) Vr Vt * liftedChannelMatrix net j).trace).re := by
  have hM : (selectModeMatrix (net.space j) Vr Vt).PosSemidef := by
    cases net.space j
    · exact hVr
    · exact hVt
  rw [liftedChannelMatrix_def]
  have htr :
      (selectModeMatrix (net.space j) Vr Vt *
          Matrix.vecMulVec (cascadedChannelVec net j) (star (cascadedChannelVec net j))).trace =
        star (cascadedChannelVec net j) ⬝ᵥ
          selectModeMatrix (net.space j) Vr Vt *ᵥ cascadedChannelVec net j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [htr]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg _)).1

private lemma sdmaRateLifted_comb {K N : ℕ} (net : StarRisNetwork K N)
    (p : Fin K → ℝ) (hp : ∀ j, 0 ≤ p j) (y : Fin K → ℝ)
    {Vt₁ Vr₁ Vt₂ Vr₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hVt₁ : Vt₁.PosSemidef) (hVr₁ : Vr₁.PosSemidef)
    (hVt₂ : Vt₂.PosSemidef) (hVr₂ : Vr₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (k : Fin K) :
    a * sdmaRateLifted net p Vt₁ Vr₁ y k + b * sdmaRateLifted net p Vt₂ Vr₂ y k ≤
      sdmaRateLifted net p (a • Vt₁ + b • Vt₂) (a • Vr₁ + b • Vr₂) y k := by
  rw [sdmaRateLifted_def, sdmaRateLifted_def, sdmaRateLifted_def]
  set g₁ : Fin K → ℝ := fun j ↦
    ((selectModeMatrix (net.space j) Vr₁ Vt₁ * liftedChannelMatrix net j).trace).re
  set g₂ : Fin K → ℝ := fun j ↦
    ((selectModeMatrix (net.space j) Vr₂ Vt₂ * liftedChannelMatrix net j).trace).re
  set g : Fin K → ℝ := fun j ↦
    ((selectModeMatrix (net.space j) (a • Vr₁ + b • Vr₂) (a • Vt₁ + b • Vt₂) *
      liftedChannelMatrix net j).trace).re
  have hg : ∀ j, g j = a * g₁ j + b * g₂ j :=
    fun j ↦ trace_selectMode_comb net Vt₁ Vr₁ Vt₂ Vr₂ a b j
  have hs₁ : 0 < (∑ j : Fin K, p j * g₁ j) + net.bandwidth * net.noisePsd := by
    have hnn : 0 ≤ ∑ j : Fin K, p j * g₁ j :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hp j) (trace_selectMode_nonneg_of_posSemidef net hVt₁ hVr₁ j)
    linarith [mul_pos net.bandwidth_pos net.noisePsd_pos]
  have hs₂ : 0 < (∑ j : Fin K, p j * g₂ j) + net.bandwidth * net.noisePsd := by
    have hnn : 0 ≤ ∑ j : Fin K, p j * g₂ j :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hp j) (trace_selectMode_nonneg_of_posSemidef net hVt₂ hVr₂ j)
    linarith [mul_pos net.bandwidth_pos net.noisePsd_pos]
  have hnoise :
      net.bandwidth * net.noisePsd =
        a * (net.bandwidth * net.noisePsd) + b * (net.bandwidth * net.noisePsd) := by
    calc
      net.bandwidth * net.noisePsd
        = (a + b) * (net.bandwidth * net.noisePsd) := by rw [hab, one_mul]
      _ = a * (net.bandwidth * net.noisePsd) + b * (net.bandwidth * net.noisePsd) := by ring
  have hs_eq :
      (∑ j : Fin K, p j * g j) + net.bandwidth * net.noisePsd =
        a * ((∑ j : Fin K, p j * g₁ j) + net.bandwidth * net.noisePsd) +
          b * ((∑ j : Fin K, p j * g₂ j) + net.bandwidth * net.noisePsd) := by
    simp_rw [hg, mul_add, mul_left_comm (p _), Finset.sum_add_distrib, ← Finset.mul_sum]
    conv_lhs => rhs; rw [hnoise]
    ring
  have hint_eq :
      (∑ j ∈ Finset.univ.erase k, p j * g j) + net.bandwidth * net.noisePsd =
        a * ((∑ j ∈ Finset.univ.erase k, p j * g₁ j) + net.bandwidth * net.noisePsd) +
          b * ((∑ j ∈ Finset.univ.erase k, p j * g₂ j) + net.bandwidth * net.noisePsd) := by
    simp_rw [hg, mul_add, mul_left_comm (p _), Finset.sum_add_distrib, ← Finset.mul_sum]
    conv_lhs => rhs; rw [hnoise]
    ring
  have hlog :
      a * Real.log ((∑ j : Fin K, p j * g₁ j) + net.bandwidth * net.noisePsd) +
        b * Real.log ((∑ j : Fin K, p j * g₂ j) + net.bandwidth * net.noisePsd) ≤
      Real.log ((∑ j : Fin K, p j * g j) + net.bandwidth * net.noisePsd) := by
    rw [hs_eq]
    exact log_comb_ge hs₁ hs₂ ha hb hab
  have hconst : Real.log (y k) + 1 = a * (Real.log (y k) + 1) + b * (Real.log (y k) + 1) := by
    calc
      Real.log (y k) + 1 = (a + b) * (Real.log (y k) + 1) := by rw [hab, one_mul]
      _ = a * (Real.log (y k) + 1) + b * (Real.log (y k) + 1) := by ring
  have hcore :
      a * (Real.log ((∑ j : Fin K, p j * g₁ j) + net.bandwidth * net.noisePsd) -
            y k * ((∑ j ∈ Finset.univ.erase k, p j * g₁ j) + net.bandwidth * net.noisePsd) +
            Real.log (y k) + 1) +
        b * (Real.log ((∑ j : Fin K, p j * g₂ j) + net.bandwidth * net.noisePsd) -
            y k * ((∑ j ∈ Finset.univ.erase k, p j * g₂ j) + net.bandwidth * net.noisePsd) +
            Real.log (y k) + 1) ≤
      Real.log ((∑ j : Fin K, p j * g j) + net.bandwidth * net.noisePsd) -
        y k * ((∑ j ∈ Finset.univ.erase k, p j * g j) + net.bandwidth * net.noisePsd) +
        Real.log (y k) + 1 := by
    rw [hint_eq]
    linarith
  have hpos : 0 ≤ net.bandwidth / Real.log 2 :=
    (div_pos net.bandwidth_pos (Real.log_pos one_lt_two)).le
  have hscale := mul_le_mul_of_nonneg_left hcore hpos
  linarith

/-- Convexity of the feasible set of the semidefinite relaxation in
`(V̂_t, V̂_r, γ_t, γ_r, t)` for nonnegative transmit power `p`. -/
theorem convex_sdpRelaxationFeasible {K N : ℕ} (net : StarRisNetwork K N)
    (fL : Fin K → ℝ) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (fS y : Fin K → ℝ) :
    Convex ℝ {x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ×
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × (Fin N → ℝ) × (Fin N → ℝ) × ℝ |
      IsSdpRelaxationFeasible net fL p fS y x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
  rintro ⟨Vt₁, Vr₁, γt₁, γr₁, t₁⟩ hx₁ ⟨Vt₂, Vr₂, γt₂, γr₂, t₂⟩ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSdpRelaxationFeasible_def] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hR₁, hdt₁, hT₁, hEl₁, hE₁, hdiag₁, hVt1₁, hVr1₁, hVt_psd₁, hVr_psd₁, hsum₁, hnn₁⟩
  rcases hx₂ with ⟨hR₂, hdt₂, hT₂, hEl₂, hE₂, hdiag₂, hVt1₂, hVr1₂, hVt_psd₂, hVr_psd₂, hsum₂, hnn₂⟩
  dsimp only at hdiag₁ hdiag₂ hVt1₁ hVt1₂ hVr1₁ hVr1₂
  have hconc := fun k ↦ sdmaRateLifted_comb net p hp y hVt_psd₁ hVr_psd₁ hVt_psd₂ hVr_psd₂
    ha hb hab k
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hEl₁, fun k ↦ ?_, fun n ↦ ⟨?_, ?_⟩,
      ?_, ?_, (hVt_psd₁.smul ha).add (hVt_psd₂.smul hb),
      (hVr_psd₁.smul ha).add (hVr_psd₂.smul hb), fun n ↦ ?_, fun n ↦ ?_⟩
  · have hpos :
        0 < a * sdmaRateLifted net p Vt₁ Vr₁ y k + b * sdmaRateLifted net p Vt₂ Vr₂ y k := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hR₂ k
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hR₁ k)) (mul_nonneg hb (hR₂ k).le)
    exact hpos.trans_le (hconc k)
  · calc
      localLatency net fL k + edgeLatency net fS k
        = (a + b) * (localLatency net fL k + edgeLatency net fS k) := by rw [hab, one_mul]
      _ = a * (localLatency net fL k + edgeLatency net fS k) +
            b * (localLatency net fL k + edgeLatency net fS k) := by ring
      _ < a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab
          rw [hab, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul]
          exact hdt₂ k
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hdt₁ k) ha_pos)
            (mul_le_mul_of_nonneg_left (hdt₂ k).le hb)
      _ = (a • (Vt₁, Vr₁, γt₁, γr₁, t₁) + b • (Vt₂, Vr₂, γt₂, γr₂, t₂)).2.2.2.2 := rfl
  · set c₀ : ℝ := localLatency net fL k + edgeLatency net fS k
    set c : ℝ := net.pixelBits * net.modelSize k ^ 2
    have hc : 0 ≤ c := mul_nonneg net.pixelBits_pos.le (sq_nonneg _)
    have hinv := (convexOn_inv_sub hc c₀).2 (hdt₁ k) (hdt₂ k) ha hb hab
    have hsub1 : t₁ - localLatency net fL k - edgeLatency net fS k = t₁ - c₀ := by ring
    have hsub2 : t₂ - localLatency net fL k - edgeLatency net fS k = t₂ - c₀ := by ring
    have hsub3 :
        (a • (Vt₁, Vr₁, γt₁, γr₁, t₁) + b • (Vt₂, Vr₂, γt₂, γr₂, t₂)).2.2.2.2 -
          localLatency net fL k - edgeLatency net fS k = a * t₁ + b * t₂ - c₀ := by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, c₀]
      ring
    rw [hsub3]
    calc
      c / (a * t₁ + b * t₂ - c₀)
        ≤ a * (c / (t₁ - c₀)) + b * (c / (t₂ - c₀)) := hinv
      _ ≤ a * sdmaRateLifted net p Vt₁ Vr₁ y k + b * sdmaRateLifted net p Vt₂ Vr₂ y k := by
        rw [← hsub1, ← hsub2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hT₁ k) ha)
          (mul_le_mul_of_nonneg_left (hT₂ k) hb)
      _ ≤ sdmaRateLifted net p (a • Vt₁ + b • Vt₂) (a • Vr₁ + b • Vr₂) y k := hconc k
  · calc
      net.pixelBits * p k * net.modelSize k ^ 2 / (net.userMaxEnergy k - localEnergy net fL k)
        = (a + b) * (net.pixelBits * p k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k)) := by rw [hab, one_mul]
      _ = a * (net.pixelBits * p k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k)) +
          b * (net.pixelBits * p k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k)) := by ring
      _ ≤ a * sdmaRateLifted net p Vt₁ Vr₁ y k + b * sdmaRateLifted net p Vt₂ Vr₂ y k :=
          add_le_add (mul_le_mul_of_nonneg_left (hE₁ k) ha)
            (mul_le_mul_of_nonneg_left (hE₂ k) hb)
      _ ≤ sdmaRateLifted net p (a • Vt₁ + b • Vt₂) (a • Vr₁ + b • Vr₂) y k := hconc k
  · change (a • Vt₁ + b • Vt₂) n.castSucc n.castSucc = ((a * γt₁ n + b * γt₂ n : ℝ) : ℂ)
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, (hdiag₁ n).1, (hdiag₂ n).1]
    push_cast
    rfl
  · change (a • Vr₁ + b • Vr₂) n.castSucc n.castSucc = ((a * γr₁ n + b * γr₂ n : ℝ) : ℂ)
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, (hdiag₁ n).2, (hdiag₂ n).2]
    push_cast
    rfl
  · change (a • Vt₁ + b • Vt₂) (Fin.last N) (Fin.last N) = 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hVt1₁, hVt1₂, mul_one, habC]
  · change (a • Vr₁ + b • Vr₂) (Fin.last N) (Fin.last N) = 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hVr1₁, hVr1₂, mul_one, habC]
  · calc
      (a * γt₁ n + b * γt₂ n) + (a * γr₁ n + b * γr₂ n)
        = a * (γt₁ n + γr₁ n) + b * (γt₂ n + γr₂ n) := by ring
      _ = a * 1 + b * 1 := by rw [hsum₁ n, hsum₂ n]
      _ = 1 := by linarith
  · exact ⟨add_nonneg (mul_nonneg ha (hnn₁ n).1) (mul_nonneg hb (hnn₂ n).1),
      add_nonneg (mul_nonneg ha (hnn₁ n).2) (mul_nonneg hb (hnn₂ n).2)⟩

private lemma quadForm_re_smul_add {m : ℕ} (u : Fin m → ℂ) (A B : Matrix (Fin m) (Fin m) ℂ)
    (a b : ℝ) :
    (star u ⬝ᵥ (a • A + b • B) *ᵥ u).re =
      a * (star u ⬝ᵥ A *ᵥ u).re + b * (star u ⬝ᵥ B *ᵥ u).re := by
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ),
      (r • M) *ᵥ u = (r : ℂ) • (M *ᵥ u) := by
    intro r M
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [Matrix.add_mulVec, hsmul a A, hsmul b B, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

private lemma trace_re_smul_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (a b : ℝ) :
    ((a • A + b • B).trace).re = a * (A.trace).re + b * (B.trace).re := by
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Convexity of the linearized spectral penalty objective on the semidefinite relaxation
feasible set. -/
theorem convexOn_algorithm1SurrogateObj {K N : ℕ} (net : StarRisNetwork K N)
    (fL : Fin K → ℝ) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (fS y : Fin K → ℝ)
    (ν : ℝ) (VtRef VrRef : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (uR uT : Fin (N + 1) → ℂ) :
    ConvexOn ℝ {x : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ×
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ × (Fin N → ℝ) × (Fin N → ℝ) × ℝ |
      IsSdpRelaxationFeasible net fL p fS y x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}
      (fun x ↦ algorithm1SurrogateObj ν VtRef VrRef x.1 x.2.1 uR uT x.2.2.2.2) := by
  refine ⟨convex_sdpRelaxationFeasible net fL hp fS y, ?_⟩
  rintro ⟨Vt₁, Vr₁, γt₁, γr₁, t₁⟩ _ ⟨Vt₂, Vr₂, γt₂, γr₂, t₂⟩ _ a b _ _ hab
  simp only [algorithm1SurrogateObj_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hsub : ∀ V₁ V₂ Vref : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      a • V₁ + b • V₂ - Vref = a • (V₁ - Vref) + b • (V₂ - Vref) := by
    intro V₁ V₂ Vref
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc
      (a : ℂ) * V₁ i j + (b : ℂ) * V₂ i j - Vref i j
        = (a : ℂ) * V₁ i j + (b : ℂ) * V₂ i j - ((a : ℂ) + (b : ℂ)) * Vref i j := by
          rw [habC, one_mul]
      _ = (a : ℂ) * (V₁ i j - Vref i j) + (b : ℂ) * (V₂ i j - Vref i j) := by ring
  rw [hsub Vt₁ Vt₂ VtRef, hsub Vr₁ Vr₂ VrRef, trace_re_smul_add Vt₁ Vt₂ a b,
    trace_re_smul_add Vr₁ Vr₂ a b, quadForm_re_smul_add uT (Vt₁ - VtRef) (Vt₂ - VtRef) a b,
    quadForm_re_smul_add uR (Vr₁ - VrRef) (Vr₂ - VrRef) a b]
  exact le_of_eq (by ring)

/-- Spectral penalized objective value along an `Algorithm1Iterate` at step `j`. -/
noncomputable def algorithm1Obj {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν)
    (j : ℕ) : ℝ :=
  algorithm1PenalizedObj ν
    (maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian)
    (maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian)
    (alg.Vt j) (alg.Vr j) (alg.t j)

lemma algorithm1Obj_def {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν)
    (j : ℕ) :
    algorithm1Obj alg j =
      algorithm1PenalizedObj ν
        (maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian)
        (maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian)
        (alg.Vt j) (alg.Vr j) (alg.t j) :=
  rfl

/-- Monotone non-increasing descent of the spectral penalized objective `algorithm1Obj alg` along
any successive convex approximation trajectory. -/
theorem algorithm1_penalizedObj_antitone {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν) :
    Antitone (algorithm1Obj alg) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [algorithm1Obj_def, algorithm1Obj_def, algorithm1PenalizedObj_def, algorithm1PenalizedObj_def]
  have hsubT := maxEigenvalue_subgradient (alg.Vt (j + 1)) (alg.Vt j)
    (alg.feasible (j + 1)).vt_posSemidef.isHermitian (alg.feasible j).vt_posSemidef.isHermitian
    (alg.u_unit j).1 (alg.u_eig j).1
  have hsubR := maxEigenvalue_subgradient (alg.Vr (j + 1)) (alg.Vr j)
    (alg.feasible (j + 1)).vr_posSemidef.isHermitian (alg.feasible j).vr_posSemidef.isHermitian
    (alg.u_unit j).2 (alg.u_eig j).2
  have hopt := alg.optimal_step j (alg.Vt j) (alg.Vr j) (alg.γt j) (alg.γr j) (alg.t j)
    (alg.feasible j)
  rw [algorithm1SurrogateObj_def, algorithm1SurrogateObj_def] at hopt
  have hselfT : (star (alg.uT j) ⬝ᵥ (alg.Vt j - alg.Vt j) *ᵥ alg.uT j).re = 0 := by
    simp
  have hselfR : (star (alg.uR j) ⬝ᵥ (alg.Vr j - alg.Vr j) *ᵥ alg.uR j).re = 0 := by
    simp
  rw [hselfT, hselfR, sub_zero, sub_zero] at hopt
  have hν : 0 < ν := alg.ν_pos
  have hpen_le :
      ((alg.Vt (j + 1)).trace.re -
          maxEigenvalue (alg.Vt (j + 1)) (alg.feasible (j + 1)).vt_posSemidef.isHermitian) +
        ((alg.Vr (j + 1)).trace.re -
          maxEigenvalue (alg.Vr (j + 1)) (alg.feasible (j + 1)).vr_posSemidef.isHermitian) ≤
      ((alg.Vt (j + 1)).trace.re -
          (star (alg.uT j) ⬝ᵥ (alg.Vt (j + 1) - alg.Vt j) *ᵥ alg.uT j).re) +
        ((alg.Vr (j + 1)).trace.re -
          (star (alg.uR j) ⬝ᵥ (alg.Vr (j + 1) - alg.Vr j) *ᵥ alg.uR j).re) -
        (maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian +
          maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpen_le hν.le
  nlinarith

/-- At every step `j`, the epigraph latency `alg.t j` is bounded above by the penalized objective
`algorithm1Obj alg j`. -/
theorem algorithm1_t_le_penalizedObj {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν)
    (j : ℕ) :
    alg.t j ≤ algorithm1Obj alg j := by
  rw [algorithm1Obj_def, algorithm1PenalizedObj_def]
  have hT := maxEigenvalue_le_trace_re (alg.Vt j) (alg.feasible j).vt_posSemidef
  have hR := maxEigenvalue_le_trace_re (alg.Vr j) (alg.feasible j).vr_posSemidef
  have hnonneg :
      0 ≤ ν *
        (((alg.Vt j).trace.re -
            maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian) +
          ((alg.Vr j).trace.re -
            maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian)) :=
    mul_nonneg alg.ν_pos.le (by linarith)
  linarith

/-- Boundedness below of `algorithm1Obj alg` by `localLatency net fL 0 + edgeLatency net fS 0`
for any nonempty user population `[NeZero K]`. -/
theorem algorithm1_penalizedObj_bddBelow {K N : ℕ} [NeZero K] {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν) :
    BddBelow (Set.range (algorithm1Obj alg)) := by
  refine ⟨localLatency net fL 0 + edgeLatency net fS 0, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hfeas := alg.feasible j
  rw [isSdpRelaxationFeasible_def] at hfeas
  exact (hfeas.2.1 0).le.trans (algorithm1_t_le_penalizedObj alg j)

/-- Convergence of the spectral penalized objective sequence `algorithm1Obj alg` to its infimum
as `j → ∞` for any nonempty user population `[NeZero K]`. -/
theorem algorithm1_penalizedObj_tendsto {K N : ℕ} [NeZero K] {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν) :
    Filter.Tendsto (algorithm1Obj alg) Filter.atTop (nhds (⨅ j, algorithm1Obj alg j)) :=
  tendsto_atTop_ciInf (algorithm1_penalizedObj_antitone alg)
    (algorithm1_penalizedObj_bddBelow alg)

/-- Rank-one recovery at vanishing penalty residual: whenever
`Tr(V̂_t^{(j)}) - λ_max(V̂_t^{(j)}) + Tr(V̂_r^{(j)}) - λ_max(V̂_r^{(j)}) = 0`, both matrices have
rank `1` and yield a passive `StarRisConfig N` satisfying `IsBeamformingConfigFeasible`. -/
theorem algorithm1_rank_one_recovery {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν) (j : ℕ)
    (hres :
      ((alg.Vt j).trace.re -
          maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian) +
        ((alg.Vr j).trace.re -
          maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian) = 0) :
    (alg.Vt j).rank = 1 ∧ (alg.Vr j).rank = 1 ∧
      ∃ cfg : StarRisConfig N,
        liftedBeamMatrix cfg .transmit = alg.Vt j ∧
        liftedBeamMatrix cfg .reflect = alg.Vr j ∧
        IsBeamformingConfigFeasible net fL p fS y cfg (alg.t j) := by
  have hfeas := alg.feasible j
  rw [isSdpRelaxationFeasible_def] at hfeas
  rcases hfeas with ⟨hR, hdt, hT, hEl, hE, hdiag, hVt1, hVr1, hVt_psd, hVr_psd, hsum, hnn⟩
  have hT_le := maxEigenvalue_le_trace_re (alg.Vt j) hVt_psd
  have hR_le := maxEigenvalue_le_trace_re (alg.Vr j) hVr_psd
  have hT_eq :
      (alg.Vt j).trace.re = maxEigenvalue (alg.Vt j) hVt_psd.isHermitian := by linarith
  have hR_eq :
      (alg.Vr j).trace.re = maxEigenvalue (alg.Vr j) hVr_psd.isHermitian := by linarith
  have hVt_ne : alg.Vt j ≠ 0 := by
    intro h0
    have h1 : alg.Vt j (Fin.last N) (Fin.last N) = 0 := congrFun (congrFun h0 _) _
    rw [hVt1] at h1
    exact one_ne_zero h1
  have hVr_ne : alg.Vr j ≠ 0 := by
    intro h0
    have h1 : alg.Vr j (Fin.last N) (Fin.last N) = 0 := congrFun (congrFun h0 _) _
    rw [hVr1] at h1
    exact one_ne_zero h1
  have hVt_rk : (alg.Vt j).rank = 1 :=
    (trace_re_eq_maxEigenvalue_iff_rank_one (alg.Vt j) hVt_psd hVt_ne).mp hT_eq
  have hVr_rk : (alg.Vr j).rank = 1 :=
    (trace_re_eq_maxEigenvalue_iff_rank_one (alg.Vr j) hVr_psd hVr_ne).mp hR_eq
  obtain ⟨cfg, hVt_eq, hVr_eq⟩ := exists_starRisConfig_of_rank_one_posSemidef
    hVt_psd hVr_psd hVt_rk hVr_rk hdiag hVt1 hVr1 hsum hnn
  refine ⟨hVt_rk, hVr_rk, cfg, hVt_eq, hVr_eq, ?_⟩
  rw [isBeamformingConfigFeasible_def]
  have hrate : ∀ k, sdmaRateSurrogate net p cfg y k =
      sdmaRateLifted net p (alg.Vt j) (alg.Vr j) y k := by
    intro k
    rw [← hVt_eq, ← hVr_eq, sdmaRateLifted_eq_sdmaRateSurrogate]
  simp_rw [hrate]
  exact ⟨hR, hdt, hT, hEl, hE⟩

/-- Monotone descent bridge for passive STAR-RIS beamforming: if an `Algorithm1Iterate` is
initialized from `cfgPrev` with optimal initial latency and attains vanishing penalty residual at
step `j`, then the recovered `cfgNext` satisfies `IsImprovingBeamformingStep` with
`alg.t j ≤ tPrev`. -/
theorem algorithm1_improves_beamformingStep {K N : ℕ} {net : StarRisNetwork K N}
    {fL p fS y : Fin K → ℝ} {ν : ℝ} (alg : Algorithm1Iterate K N net fL p fS y ν)
    (cfgPrev : StarRisConfig N)
    (hinitT : alg.Vt 0 = liftedBeamMatrix cfgPrev .transmit)
    (hinitR : alg.Vr 0 = liftedBeamMatrix cfgPrev .reflect)
    (hinit_opt : ∀ tPrev, IsBeamformingConfigFeasible net fL p fS y cfgPrev tPrev →
      alg.t 0 ≤ tPrev)
    (j : ℕ)
    (hres :
      ((alg.Vt j).trace.re -
          maxEigenvalue (alg.Vt j) (alg.feasible j).vt_posSemidef.isHermitian) +
        ((alg.Vr j).trace.re -
          maxEigenvalue (alg.Vr j) (alg.feasible j).vr_posSemidef.isHermitian) = 0) :
    ∃ cfgNext : StarRisConfig N,
      IsImprovingBeamformingStep net fL p fS cfgPrev cfgNext y (alg.t j) := by
  obtain ⟨_, _, cfgNext, _, _, hfeasNext⟩ := algorithm1_rank_one_recovery alg j hres
  refine ⟨cfgNext, ?_⟩
  rw [isImprovingBeamformingStep_def]
  refine ⟨hfeasNext, fun tPrev htPrev ↦ ?_⟩
  have h0T_ne : alg.Vt 0 ≠ 0 := by
    rw [hinitT]
    intro h0
    have h1 := congrFun (congrFun h0 (Fin.last N)) (Fin.last N)
    rw [liftedBeamMatrix_diag_last] at h1
    exact one_ne_zero h1
  have h0R_ne : alg.Vr 0 ≠ 0 := by
    rw [hinitR]
    intro h0
    have h1 := congrFun (congrFun h0 (Fin.last N)) (Fin.last N)
    rw [liftedBeamMatrix_diag_last] at h1
    exact one_ne_zero h1
  have h0T_eq : (alg.Vt 0).trace.re =
      maxEigenvalue (alg.Vt 0) (alg.feasible 0).vt_posSemidef.isHermitian := by
    refine (trace_re_eq_maxEigenvalue_iff_rank_one (alg.Vt 0)
      (alg.feasible 0).vt_posSemidef h0T_ne).mpr ?_
    rw [hinitT]
    exact liftedBeamMatrix_rank cfgPrev .transmit
  have h0R_eq : (alg.Vr 0).trace.re =
      maxEigenvalue (alg.Vr 0) (alg.feasible 0).vr_posSemidef.isHermitian := by
    refine (trace_re_eq_maxEigenvalue_iff_rank_one (alg.Vr 0)
      (alg.feasible 0).vr_posSemidef h0R_ne).mpr ?_
    rw [hinitR]
    exact liftedBeamMatrix_rank cfgPrev .reflect
  have hobj0 : algorithm1Obj alg 0 = alg.t 0 := by
    rw [algorithm1Obj_def, algorithm1PenalizedObj_def, h0T_eq, h0R_eq]
    ring
  calc
    alg.t j ≤ algorithm1Obj alg j := algorithm1_t_le_penalizedObj alg j
    _ ≤ algorithm1Obj alg 0 := algorithm1_penalizedObj_antitone alg (Nat.zero_le j)
    _ = alg.t 0 := hobj0
    _ ≤ tPrev := hinit_opt tPrev htPrev

end Papers.arxiv_2602_17123
