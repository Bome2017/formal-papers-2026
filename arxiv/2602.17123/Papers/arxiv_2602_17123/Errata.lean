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

public import Papers.arxiv_2602_17123.ConvergenceComplexity
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.ErrataTheorem7
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Formal Counterexamples to Unqualified Finite-Time Global Optimality Claims

Explicit, machine-verified counterexamples on genuine `StarRisNetwork` and `StarRisConfig`
inhabitants (with all physical and budget parameters strictly positive) demonstrating two exact
discrepancies in `arXiv:2602.17123v1`:

1. **Theorem 2 (`arXiv:2602.17123v1`, Section III-B, eqs. (18)–(19))**: Theorem 2 asserts that
   Algorithm 1 converges to the optimal rank-1 transmit/reflect coefficient matrix after a finite
   number of iterations. Because subproblem (18) linearizes only `λ_max(V̂_i)` around its current
   leading eigenvector while `Tr(V̂_t) + Tr(V̂_r) = N + 2` is constant across all feasible points, a
   rank-2 stationary point can satisfy the global minimization step (18) at every iteration
   `j : ℕ`, remaining rank-2 forever while strictly lower penalized objectives exist on rank-1
   feasible configurations. The sharp statement is monotone non-increasing convergence of the
   penalized objective (proved in `StarRisBeamforming.lean`).
2. **Theorem 7 (`arXiv:2602.17123v1`, Section III-F, Algorithm 2)**: Theorem 7 asserts that the
   alternating optimization method converges to the optimal solution within a finite number of
   iterations. Even when the STAR-RIS channels are already constructively aligned and every
   alternating-optimization block — transmit power control, passive STAR-RIS beamforming over all
   configurations and over the full SDP relaxation (with a stationary rank-1 `Algorithm1Iterate`
   for every penalty parameter `ν > 0`), local CPU frequency, and base-station frequency — is
   solved to exact global optimality at every iteration `n : ℕ`, the nonlinear energy-budget
   coupling between `f_l` and `p` traps Algorithm 2 at a coordinatewise-globally-optimal
   stationary schedule with service latency `23 / 10`, while a distinct feasible schedule achieves
   strictly lower service latency `9 / 4 < 23 / 10`. The sharp statement is monotone descent of
   worst-case latency converging to its infimum with finite-step `ε`-stationarity for every
   `ε > 0` (proved in `ConvergenceComplexity.lean`).

## Main declarations

- `errataAlgorithm1Network`: Two-user single-element STAR-RIS network with blocked RIS-user
  links.
- `counterexample_theorem2_rank2_stationary`: Stationary rank-2 `Algorithm1Iterate` counterexample
  to unqualified finite-time rank-1 convergence.
- `errataNetwork`: Single-user single-element STAR-RIS network with tight energy-budget coupling
  between local CPU frequency and uplink transmit power.
- `counterexample_theorem7_suboptimal_stationary`: Coordinatewise-globally-optimal stationary
  suboptimal `Algorithm2Iterate` counterexample to unqualified finite-time global optimality.

## Source correspondence

- Counterexample 1 (`counterexample_theorem2_rank2_stationary`): `arXiv:2602.17123v1`,
  Section III-B, Theorem 2.
- Counterexample 2 (`counterexample_theorem7_suboptimal_stationary`): `arXiv:2602.17123v1`,
  Section III-F, Theorem 7.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

/-! ### 1. Counterexample 1: Rank-2 Stationary Trajectory for Algorithm 1 -/

/-- Two-user single-element STAR-RIS network with active direct links and blocked RIS-user links,
giving every feasible SDP matrix pair identical trace `Tr(V̂_t) + Tr(V̂_r) = 3`. -/
def errataAlgorithm1Network : StarRisNetwork 2 1 where
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  pixelBits := 1
  bsMaxFreq := 2
  space := ![.reflect, .transmit]
  directChannel := ![1, 1]
  bsRisChannel := ![1]
  risUserChannel := ![0, 0]
  workload := ![1, 1]
  modelSize := ![1, 1]
  cyclesPerBit := ![1, 1]
  userMaxFreq := ![1, 1]
  userMaxPower := ![1, 1]
  userMaxEnergy := ![4, 4]
  bandwidth_pos := zero_lt_one
  noisePsd_pos := zero_lt_one
  switchedCap_pos := zero_lt_one
  pixelBits_pos := zero_lt_one
  bsMaxFreq_pos := by norm_num
  workload_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  modelSize_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  cyclesPerBit_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxFreq_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxPower_pos := fun k ↦ by fin_cases k <;> exact zero_lt_one
  userMaxEnergy_pos := fun k ↦ by fin_cases k <;> norm_num

private noncomputable def statMatrix2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (1 / 2 : ℂ) else 1 else 0

private lemma statMatrix2_posSemidef : statMatrix2.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [statMatrix2]
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * statMatrix2 i j * xj) =
          (((1 / 2 : ℝ) * Complex.normSq (x 0) + Complex.normSq (x 1) : ℝ) : ℂ) := by
      have hz1 : ∀ i : Fin 2, (x.sum fun j xj ↦ star (0 : ℂ) * statMatrix2 i j * xj) = 0 :=
        fun i ↦ by simp only [Finsupp.sum, star_zero, zero_mul, Finset.sum_const_zero]
      have hz2 : ∀ i j : Fin 2, star (x i) * statMatrix2 i j * (0 : ℂ) = 0 :=
        fun i j ↦ mul_zero _
      rw [Finsupp.sum_fintype x _ hz1]
      simp_rw [Finsupp.sum_fintype x _ (fun j ↦ hz2 _ j)]
      simp only [Fin.sum_univ_two, statMatrix2, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
      have h0 : star (x 0) * x 0 = (Complex.normSq (x 0) : ℂ) := by
        rw [mul_comm]
        exact Complex.mul_conj (x 0)
      have h1 : star (x 1) * x 1 = (Complex.normSq (x 1) : ℂ) := by
        rw [mul_comm]
        exact Complex.mul_conj (x 1)
      push_cast
      linear_combination (1 / 2 : ℂ) * h0 + h1
    rw [hsum]
    have hnn : 0 ≤ (1 / 2 : ℝ) * Complex.normSq (x 0) + Complex.normSq (x 1) :=
      add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    exact_mod_cast hnn

private lemma statMatrix2_rank_eq_two : statMatrix2.rank = 2 := by
  refine le_antisymm ?_ ?_
  · exact le_trans (Matrix.rank_le_card_height statMatrix2) (by norm_num)
  · have hli : LinearIndependent ℂ (fun i : Fin 2 ↦ statMatrix2.mulVec (Pi.single i 1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc0 := congrFun hc 0
      have hc1 := congrFun hc 1
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        statMatrix2, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
      fin_cases i <;> dsimp only
      · exact (mul_eq_zero.mp hc0).resolve_right (by norm_num)
      · exact hc1
    have hli_sub :
        LinearIndependent ℂ (fun i : Fin 2 ↦
          (⟨statMatrix2.mulVec (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ :
            LinearMap.range statMatrix2.mulVecLin)) :=
      hli.of_comp (LinearMap.range statMatrix2.mulVecLin).subtype
    exact hli_sub.fintype_card_le_finrank

private def statVec2 : Fin 2 → ℂ := ![0, 1]

private lemma statVec2_norm_eq_one : ‖WithLp.toLp 2 statVec2‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [statVec2]

private lemma statMatrix2_mulVec_statVec2 : statMatrix2 *ᵥ statVec2 = statVec2 := by
  ext i
  fin_cases i <;> simp [statMatrix2, statVec2, Matrix.mulVec, dotProduct]

private lemma maxEigenvalue_statMatrix2 :
    maxEigenvalue statMatrix2 statMatrix2_posSemidef.isHermitian = 1 := by
  have hH : statMatrix2.IsHermitian := statMatrix2_posSemidef.isHermitian
  have hlb : 1 ≤ maxEigenvalue statMatrix2 hH := by
    have hray := rayleigh_le_maxEigenvalue statMatrix2 hH statVec2_norm_eq_one
    have hdot : (star statVec2 ⬝ᵥ statMatrix2 *ᵥ statVec2).re = 1 := by
      simp [dotProduct, statMatrix2, statVec2, Matrix.mulVec]
    linarith
  have hub : maxEigenvalue statMatrix2 hH ≤ 1 := by
    let U : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    let Uh : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ
    have hUh_eq : Uh = star U := (Matrix.star_eq_conjTranspose U).symm
    have hUhU : Uh * U = 1 := by
      rw [hUh_eq]
      exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin 2)
    let j0 : Fin 2 := e ⟨0, Nat.zero_lt_two⟩
    let u : Fin 2 → ℂ := U *ᵥ (Pi.single j0 (1 : ℂ))
    have hUhu : Uh *ᵥ u = Pi.single j0 (1 : ℂ) := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
    have hu_norm : (star u ⬝ᵥ u).re = 1 := by
      have h1 : star u ⬝ᵥ u = star (Pi.single j0 (1 : ℂ)) ⬝ᵥ (Pi.single j0 (1 : ℂ)) := by
        calc
          star u ⬝ᵥ u
            = (star (Pi.single j0 (1 : ℂ)) ᵥ* Uᴴ) ⬝ᵥ u := by
                simp only [u, Matrix.star_mulVec]
          _ = star (Pi.single j0 (1 : ℂ)) ⬝ᵥ (Uh *ᵥ u) := by
                rw [← Matrix.dotProduct_mulVec]
          _ = star (Pi.single j0 (1 : ℂ)) ⬝ᵥ (Pi.single j0 (1 : ℂ)) := by rw [hUhu]
      have h2 : star (Pi.single j0 (1 : ℂ)) ⬝ᵥ (Pi.single j0 (1 : ℂ)) = 1 := by
        rw [dotProduct, Finset.sum_eq_single j0]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ j0) h
      rw [h1, h2, Complex.one_re]
    have hspec :
        statMatrix2 = U * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uh) := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, ← hUh_eq, Matrix.mul_assoc] at hs
      exact hs
    have hray_eq : (star u ⬝ᵥ statMatrix2 *ᵥ u).re = hH.eigenvalues j0 := by
      have hquad : star u ⬝ᵥ statMatrix2 *ᵥ u = (hH.eigenvalues j0 : ℂ) := by
        calc
          star u ⬝ᵥ statMatrix2 *ᵥ u
            = star u ⬝ᵥ (U * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uh)) *ᵥ u := by
                conv_lhs => rw [hspec]
          _ = (star u ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ (Uh *ᵥ u)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
          _ = star (Uh *ᵥ u) ⬝ᵥ Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ (Uh *ᵥ u) := by
                simp only [Matrix.star_mulVec, Uh, Matrix.conjTranspose_conjTranspose]
          _ = star (Pi.single j0 (1 : ℂ)) ⬝ᵥ
                Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *ᵥ (Pi.single j0 (1 : ℂ)) := by
                rw [hUhu]
          _ = (hH.eigenvalues j0 : ℂ) := by
                rw [dotProduct, Finset.sum_eq_single j0]
                · simp
                · intro b _ hb
                  simp [hb]
                · intro h
                  exact absurd (Finset.mem_univ j0) h
      rw [hquad, Complex.ofReal_re]
    have heig_eq : hH.eigenvalues j0 = maxEigenvalue statMatrix2 hH := by
      rw [maxEigenvalue_def]
      exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH ⟨0, Nat.zero_lt_two⟩
    have hquad_le : (star u ⬝ᵥ statMatrix2 *ᵥ u).re ≤ (star u ⬝ᵥ u).re := by
      have hsq : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z ↦ by
        have h : star z * z = (Complex.normSq z : ℂ) := by
          rw [mul_comm]
          exact Complex.mul_conj z
        rw [h, Complex.ofReal_re]
      have hhalf :
          (star (u 0) * ((1 / 2 : ℂ) * u 0)).re = (1 / 2 : ℝ) * Complex.normSq (u 0) := by
        have hmul :
            star (u 0) * ((1 / 2 : ℂ) * u 0) = ((1 / 2 : ℝ) : ℂ) * (star (u 0) * u 0) := by
          push_cast
          ring
        have h0 : star (u 0) * u 0 = (Complex.normSq (u 0) : ℂ) := by
          rw [mul_comm]
          exact Complex.mul_conj (u 0)
        rw [hmul, h0, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hAu :
          (star u ⬝ᵥ statMatrix2 *ᵥ u).re =
            (1 / 2 : ℝ) * Complex.normSq (u 0) + Complex.normSq (u 1) := by
        have hdot :
            star u ⬝ᵥ statMatrix2 *ᵥ u =
              star (u 0) * ((1 / 2 : ℂ) * u 0) + star (u 1) * u 1 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, statMatrix2,
            Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
          ring
        rw [hdot, Complex.add_re, hhalf, hsq (u 1)]
      have huu : (star u ⬝ᵥ u).re = Complex.normSq (u 0) + Complex.normSq (u 1) := by
        have hdot : star u ⬝ᵥ u = star (u 0) * u 0 + star (u 1) * u 1 := by
          simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
        rw [hdot, Complex.add_re, hsq (u 0), hsq (u 1)]
      linarith [Complex.normSq_nonneg (u 0)]
    linarith
  exact le_antisymm hub hlb

private lemma trace_mul_errataChannel_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M 1 1 = 1)
    (k : Fin 2) :
    ((M * liftedChannelMatrix errataAlgorithm1Network k).trace).re = 1 := by
  have hvec : cascadedChannelVec errataAlgorithm1Network k = ![0, 1] := by
    ext i
    fin_cases k <;> fin_cases i <;> dsimp only
    · change cascadedChannelVec errataAlgorithm1Network 0 (Fin.castSucc 0) = ![0, 1] 0
      rw [cascadedChannelVec_castSucc]
      simp [errataAlgorithm1Network]
    · change cascadedChannelVec errataAlgorithm1Network 0 (Fin.last 1) = ![0, 1] 1
      rw [cascadedChannelVec_last]
      simp [errataAlgorithm1Network]
    · change cascadedChannelVec errataAlgorithm1Network 1 (Fin.castSucc 0) = ![0, 1] 0
      rw [cascadedChannelVec_castSucc]
      simp [errataAlgorithm1Network]
    · change cascadedChannelVec errataAlgorithm1Network 1 (Fin.last 1) = ![0, 1] 1
      rw [cascadedChannelVec_last]
      simp [errataAlgorithm1Network]
  rw [liftedChannelMatrix_def, hvec]
  have htr :
      (M * Matrix.vecMulVec ![0, 1] (star ![0, 1])).trace = M 1 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero,
      star_one, mul_zero, mul_one, zero_add, add_zero]
  rw [htr, hM, Complex.one_re]

private lemma errataAlg1_rate_eq {Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ}
    (hVt1 : Vt' 1 1 = 1) (hVr1 : Vr' 1 1 = 1) (k : Fin 2) :
    sdmaRateLifted errataAlgorithm1Network ![1, 1] Vt' Vr' ![1 / 2, 1 / 2] k =
      Real.logb 2 (3 / 2) := by
  rw [sdmaRateLifted_def]
  have htr : ∀ j : Fin 2,
      ((selectModeMatrix (errataAlgorithm1Network.space j) Vr' Vt' *
        liftedChannelMatrix errataAlgorithm1Network j).trace).re = 1 := by
    intro j
    fin_cases j <;> dsimp only
    · change ((Vr' * liftedChannelMatrix errataAlgorithm1Network 0).trace).re = 1
      exact trace_mul_errataChannel_eq_one hVr1 0
    · change ((Vt' * liftedChannelMatrix errataAlgorithm1Network 1).trace).re = 1
      exact trace_mul_errataChannel_eq_one hVt1 1
  simp_rw [htr]
  have hB : errataAlgorithm1Network.bandwidth = 1 := rfl
  have hBN : errataAlgorithm1Network.bandwidth * errataAlgorithm1Network.noisePsd = 1 := by
    norm_num [errataAlgorithm1Network]
  rw [hBN, hB]
  have hyk : (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1 / 2 := by fin_cases k <;> rfl
  have herase_k : (∑ j ∈ Finset.univ.erase k, (![1, 1] : Fin 2 → ℝ) j * 1) = 1 := by
    rcases k with ⟨_ | n, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [hk0, herase, Finset.sum_singleton]
      norm_num
    · obtain rfl : n = 0 := by omega
      have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [hk1, herase, Finset.sum_singleton]
      norm_num
  rw [Fin.sum_univ_two, herase_k, hyk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  have hlog :
      Real.log ((1 : ℝ) + 1 + 1) - (1 / 2 : ℝ) * (1 + 1) + Real.log (1 / 2) + 1 =
        Real.log (3 / 2) := by
    have hdiv : Real.log 3 + Real.log (1 / 2) = Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hlog, one_div_mul_eq_div]
  rfl

private lemma errataAlg1_log_gt_half : (1 : ℝ) / 2 < Real.logb 2 (3 / 2) := by
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hlt : (2 : ℝ) ^ ((1 : ℝ) / 2) < 3 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h2pow]
    norm_num
  have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
  rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog

private lemma errataAlg1_sdp_feasible :
    IsSdpRelaxationFeasible errataAlgorithm1Network ![1, 1] ![1, 1] ![1, 1] ![1 / 2, 1 / 2]
      statMatrix2 statMatrix2 ![1 / 2] ![1 / 2] (2 + 1 / Real.logb 2 (3 / 2)) := by
  set r : ℝ := Real.logb 2 (3 / 2)
  have hr_pos : 0 < r := Real.logb_pos one_lt_two (by norm_num)
  have hr_gt : (1 : ℝ) / 2 < r := errataAlg1_log_gt_half
  have hstat1 : statMatrix2 (Fin.last 1) (Fin.last 1) = 1 := by simp [statMatrix2]
  have hstat0 : statMatrix2 (Fin.castSucc 0) (Fin.castSucc 0) = ((1 / 2 : ℝ) : ℂ) := by
    simp [statMatrix2]
  rw [isSdpRelaxationFeasible_def]
  refine ⟨fun k ↦ by rw [errataAlg1_rate_eq hstat1 hstat1 k]; exact hr_pos,
    fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ by rw [localEnergy_def]; fin_cases k <;> norm_num [errataAlgorithm1Network],
    fun k ↦ ?_,
    fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact ⟨hstat0, hstat0⟩,
    hstat1, hstat1, statMatrix2_posSemidef, statMatrix2_posSemidef,
    fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num,
    fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact ⟨by norm_num, by norm_num⟩⟩
  · have hloc : localLatency errataAlgorithm1Network ![1, 1] k = 1 := by
      rw [localLatency_def]
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hedge : edgeLatency errataAlgorithm1Network ![1, 1] k = 1 := by
      rw [edgeLatency_def]
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hinv : 0 < 1 / r := one_div_pos.mpr hr_pos
    linarith
  · have hloc : localLatency errataAlgorithm1Network ![1, 1] k = 1 := by
      rw [localLatency_def]
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hedge : edgeLatency errataAlgorithm1Network ![1, 1] k = 1 := by
      rw [edgeLatency_def]
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hnum :
        errataAlgorithm1Network.pixelBits * errataAlgorithm1Network.modelSize k ^ 2 = 1 := by
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    rw [hloc, hedge, hnum, errataAlg1_rate_eq hstat1 hstat1 k]
    have hsub : 2 + 1 / r - 1 - 1 = 1 / r := by ring
    rw [hsub, one_div_one_div]
  · have hlocE : localEnergy errataAlgorithm1Network ![1, 1] k = 1 := by
      rw [localEnergy_def]
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hnum :
        errataAlgorithm1Network.pixelBits * (![1, 1] : Fin 2 → ℝ) k *
          errataAlgorithm1Network.modelSize k ^ 2 = 1 := by
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    have hEmax : errataAlgorithm1Network.userMaxEnergy k = 4 := by
      fin_cases k <;> norm_num [errataAlgorithm1Network]
    rw [hlocE, hnum, hEmax, errataAlg1_rate_eq hstat1 hstat1 k]
    norm_num
    linarith

private lemma errataAlg1_optimal_step {Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ}
    {γt' γr' : Fin 1 → ℝ} {t' : ℝ}
    (hfeas' : IsSdpRelaxationFeasible errataAlgorithm1Network ![1, 1] ![1, 1] ![1, 1]
      ![1 / 2, 1 / 2] Vt' Vr' γt' γr' t') :
    algorithm1SurrogateObj 1 statMatrix2 statMatrix2 statMatrix2 statMatrix2
        statVec2 statVec2 (2 + 1 / Real.logb 2 (3 / 2)) ≤
      algorithm1SurrogateObj 1 statMatrix2 statMatrix2 Vt' Vr' statVec2 statVec2 t' := by
  set r : ℝ := Real.logb 2 (3 / 2)
  have hr_pos : 0 < r := Real.logb_pos one_lt_two (by norm_num)
  have hstat1 : statMatrix2 (Fin.last 1) (Fin.last 1) = 1 := by simp [statMatrix2]
  have hstat0 : statMatrix2 (Fin.castSucc 0) (Fin.castSucc 0) = ((1 / 2 : ℝ) : ℂ) := by
    simp [statMatrix2]
  have hpen_term : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ γ : ℝ,
      M 0 0 = (γ : ℂ) → M 1 1 = 1 →
      (M.trace).re - (star statVec2 ⬝ᵥ (M - statMatrix2) *ᵥ statVec2).re = γ + 1 := by
    intro M γ h00 h11
    have htr : (M.trace).re = γ + 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11, Complex.add_re,
        Complex.ofReal_re, Complex.one_re]
    have hray : (star statVec2 ⬝ᵥ (M - statMatrix2) *ᵥ statVec2).re = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, statVec2, statMatrix2, h11]
    linarith
  rw [isSdpRelaxationFeasible_def] at hfeas'
  rcases hfeas' with ⟨_, hdt', hT', _, _, hdiag', hVt1', hVr1', _, _, hsum', _⟩
  have hVt1 : Vt' 1 1 = 1 := hVt1'
  have hVr1 : Vr' 1 1 = 1 := hVr1'
  have ht0_le : 2 + 1 / r ≤ t' := by
    have hloc0 : localLatency errataAlgorithm1Network ![1, 1] 0 = 1 := by
      rw [localLatency_def]
      norm_num [errataAlgorithm1Network]
    have hedge0 : edgeLatency errataAlgorithm1Network ![1, 1] 0 = 1 := by
      rw [edgeLatency_def]
      norm_num [errataAlgorithm1Network]
    have hdt0 : 0 < t' - 2 := by
      have h0 := hdt' 0
      linarith
    have hT0 := hT' 0
    have hnum0 :
        errataAlgorithm1Network.pixelBits * errataAlgorithm1Network.modelSize 0 ^ 2 = 1 := by
      norm_num [errataAlgorithm1Network]
    rw [hloc0, hedge0, hnum0, errataAlg1_rate_eq hVt1 hVr1 0] at hT0
    have h1 : 1 ≤ r * (t' - 1 - 1) := (div_le_iff₀ (by linarith)).mp hT0
    have hinv : 1 / r ≤ t' - 2 := by
      rw [div_le_iff₀' hr_pos]
      linarith
    linarith
  rw [algorithm1SurrogateObj_def, algorithm1SurrogateObj_def]
  have hpL1 := hpen_term statMatrix2 (1 / 2) hstat0 hstat1
  have hpR1 := hpen_term Vt' (γt' 0) (hdiag' 0).1 hVt1
  have hpR2 := hpen_term Vr' (γr' 0) (hdiag' 0).2 hVr1
  have hγsum : γt' 0 + γr' 0 = 1 := hsum' 0
  linarith

/-- Explicit counterexample to unqualified finite-time rank-1 convergence: there exists a valid
`Algorithm1Iterate` on `errataAlgorithm1Network` whose matrices `(Vt j, Vr j)` are stationary of
rank `2` for **every** iteration `j : ℕ`, never converging to any rank-1 STAR-RIS configuration
`(liftedBeamMatrix cfg .transmit, liftedBeamMatrix cfg .reflect)`, while rank-1 feasible points
achieve strictly lower penalized objective. -/
theorem counterexample_theorem2_rank2_stationary :
    ∃ alg : Algorithm1Iterate 2 1 errataAlgorithm1Network ![1, 1] ![1, 1] ![1, 1] ![1 / 2, 1 / 2] 1,
      (∀ j : ℕ, (alg.Vt j).rank = 2 ∧ (alg.Vr j).rank = 2) ∧
      (∀ j : ℕ, ∀ cfg : StarRisConfig 1,
        alg.Vt j ≠ liftedBeamMatrix cfg .transmit ∧
        alg.Vr j ≠ liftedBeamMatrix cfg .reflect) ∧
      (∀ j : ℕ,
        algorithm1PenalizedObj 1
          (maxEigenvalue (liftedBeamMatrix (StarRisConfig.reflectingOnly 1) .transmit)
            (liftedBeamMatrix_posSemidef _ _).isHermitian)
          (maxEigenvalue (liftedBeamMatrix (StarRisConfig.reflectingOnly 1) .reflect)
            (liftedBeamMatrix_posSemidef _ _).isHermitian)
          (liftedBeamMatrix (StarRisConfig.reflectingOnly 1) .transmit)
          (liftedBeamMatrix (StarRisConfig.reflectingOnly 1) .reflect) (alg.t j) <
        algorithm1Obj alg j) := by
  set t0 : ℝ := 2 + 1 / Real.logb 2 (3 / 2)
  let alg : Algorithm1Iterate 2 1 errataAlgorithm1Network
      ![1, 1] ![1, 1] ![1, 1] ![1 / 2, 1 / 2] 1 := {
    Vt := fun _ ↦ statMatrix2
    Vr := fun _ ↦ statMatrix2
    γt := fun _ ↦ ![1 / 2]
    γr := fun _ ↦ ![1 / 2]
    t := fun _ ↦ t0
    uT := fun _ ↦ statVec2
    uR := fun _ ↦ statVec2
    ν_pos := zero_lt_one
    feasible := fun _ ↦ errataAlg1_sdp_feasible
    u_unit := fun _ ↦ ⟨statVec2_norm_eq_one, statVec2_norm_eq_one⟩
    u_eig := fun _ ↦ by
      rw [maxEigenvalue_statMatrix2, Complex.ofReal_one, one_smul, statMatrix2_mulVec_statVec2]
      exact ⟨rfl, rfl⟩
    optimal_step := fun _ _ _ _ _ _ hfeas' ↦ errataAlg1_optimal_step hfeas'
  }
  refine ⟨alg, fun _ ↦ ⟨statMatrix2_rank_eq_two, statMatrix2_rank_eq_two⟩,
    fun _ cfg ↦ ⟨?_, ?_⟩, fun _ ↦ ?_⟩
  · intro h
    have hr := congrArg Matrix.rank h
    change statMatrix2.rank = (liftedBeamMatrix cfg .transmit).rank at hr
    rw [statMatrix2_rank_eq_two, liftedBeamMatrix_rank] at hr
    omega
  · intro h
    have hr := congrArg Matrix.rank h
    change statMatrix2.rank = (liftedBeamMatrix cfg .reflect).rank at hr
    rw [statMatrix2_rank_eq_two, liftedBeamMatrix_rank] at hr
    omega
  · let cfg0 := StarRisConfig.reflectingOnly 1
    let Vt1 := liftedBeamMatrix cfg0 .transmit
    let Vr1 := liftedBeamMatrix cfg0 .reflect
    have hVt1_ne : Vt1 ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun h0 (Fin.last 1)) (Fin.last 1)
      dsimp only [Vt1] at h1
      rw [liftedBeamMatrix_diag_last] at h1
      exact one_ne_zero h1
    have hVr1_ne : Vr1 ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun h0 (Fin.last 1)) (Fin.last 1)
      dsimp only [Vr1] at h1
      rw [liftedBeamMatrix_diag_last] at h1
      exact one_ne_zero h1
    have hVt1_tr :
        (Vt1.trace).re =
          maxEigenvalue Vt1 (liftedBeamMatrix_posSemidef cfg0 .transmit).isHermitian :=
      (trace_re_eq_maxEigenvalue_iff_rank_one Vt1
        (liftedBeamMatrix_posSemidef cfg0 .transmit) hVt1_ne).mpr
        (liftedBeamMatrix_rank cfg0 .transmit)
    have hVr1_tr :
        (Vr1.trace).re =
          maxEigenvalue Vr1 (liftedBeamMatrix_posSemidef cfg0 .reflect).isHermitian :=
      (trace_re_eq_maxEigenvalue_iff_rank_one Vr1
        (liftedBeamMatrix_posSemidef cfg0 .reflect) hVr1_ne).mpr
        (liftedBeamMatrix_rank cfg0 .reflect)
    rw [algorithm1Obj_def, algorithm1PenalizedObj_def, algorithm1PenalizedObj_def]
    have hstat_tr : (statMatrix2.trace).re = 3 / 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, statMatrix2]
      norm_num
    change t0 + 1 * ((Vt1.trace.re - maxEigenvalue Vt1 _) +
        (Vr1.trace.re - maxEigenvalue Vr1 _)) <
      t0 + 1 * ((statMatrix2.trace.re - maxEigenvalue statMatrix2 _) +
        (statMatrix2.trace.re - maxEigenvalue statMatrix2 _))
    rw [← hVt1_tr, ← hVr1_tr, hstat_tr, maxEigenvalue_statMatrix2]
    linarith

end Papers.arxiv_2602_17123
