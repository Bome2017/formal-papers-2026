module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Secure RIS-Aided Multicasting: Globally Optimal Beam Management and Discrete-Phase RIS
   Configuration", arXiv:2609.21723 (v1), https://arxiv.org/abs/2609.21723, DOI:
   https://doi.org/10.1109/TVT.2026.3697584. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21723.SystemModel
public import Mathlib.Algebra.Order.Chebyshev

/-!
# MIQCP Reformulation Propositions (`arXiv:2609.21723v1`, Section III and Appendix)

This module formalizes Propositions 1–4 and the reformulated mixed-integer quadratically
constrained program (MIQCP) $\mathcal{P}'$ from Section III and the Appendix of Abanto-Leon and
Maghsudi (`arXiv:2609.21723v1`):
- **Proposition 1**: Epigraph and per-eavesdropper decomposition (`D_1`–`D_4`) of the collusive
  wiretap SNR objective `f(Ω) = SNR̃(Ω)`.
- **Proposition 2**: Big-`M` decoupling (`E_1`) of the bilinear product `α_k w` in `D_4` via the
  Cauchy–Schwarz upper bound `L_e`.
- **Proposition 3**: One-hot binary encoding (`F_1`–`F_3`) of the discrete RIS phase shifts `C_3`.
- **Proposition 4**: Exact outer-product lifting (`G_1`–`G_7`) of the user QoS constraint `C_4`.
- **Problem `𝒫'`**: Complete MIQCP formulation `FeasibleP'` and `IsGlobalOptimalP'`.
-/

namespace Papers.arxiv_2609_21723

open scoped BigOperators Matrix Matrix.Norms.Frobenius

public section

noncomputable section

/-- Hermitian inner product `v^H w = ∑_{m ∈ ℳ} v_m^* w_m` of two complex vectors.
Source correspondence: `arXiv:2609.21723v1`, Section I (`Notation`) and Section III. -/
@[expose]
def conjTransposeMulVec {M : ℕ} (v w : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, star (v m) * w m

/-- Equivalent eavesdropper channel vector `p_{e,k} = diag(G^* t_k^*) f_e^*`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 1. -/
@[expose]
def eaveChannelVec (sys : SystemParams) (e : Fin sys.E) (k : Fin sys.K) : Fin sys.M → ℂ :=
  fun m =>
    star (Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m) * star (sys.channelEave e m)

/-- Equivalent legitimate-user channel vector `d_{u,k} = diag(G^* t_k^*) h_u^*`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4. -/
@[expose]
def userChannelVec (sys : SystemParams) (u : Fin sys.U) (k : Fin sys.K) : Fin sys.M → ℂ :=
  fun m =>
    star (Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m) * star (sys.channelUser u m)

lemma conjTranspose_eaveChannelVec_mulVec (sys : SystemParams) (e : Fin sys.E)
    (k : Fin sys.K) (w : Fin sys.M → ℂ) :
    conjTransposeMulVec (eaveChannelVec sys e k) w =
      cascadedGain sys.channelRISBS w (sys.channelEave e) (sys.beamCodebook k) := by
  rw [cascadedGain_eq_sum]
  unfold conjTransposeMulVec eaveChannelVec
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [star_mul, star_star]
  ring

lemma conjTranspose_userChannelVec_mulVec (sys : SystemParams) (u : Fin sys.U)
    (k : Fin sys.K) (w : Fin sys.M → ℂ) :
    conjTransposeMulVec (userChannelVec sys u k) w =
      cascadedGain sys.channelRISBS w (sys.channelUser u) (sys.beamCodebook k) := by
  rw [cascadedGain_eq_sum]
  unfold conjTransposeMulVec userChannelVec
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [star_mul, star_star]
  ring

/-- Constraint `D_1`: non-negativity of epigraph variable `μ ∈ ℝ_+`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 1 (`D_1`). -/
@[expose]
def ConstraintD1 (mu : ℝ) : Prop :=
  0 ≤ mu

/-- Constraint `D_2`: non-negativity of auxiliary eavesdropper bounds `δ_e ∈ ℝ_+`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 1 (`D_2`). -/
@[expose]
def ConstraintD2 {E : ℕ} (delta : Fin E → ℝ) : Prop :=
  ∀ e : Fin E, 0 ≤ delta e

/-- Constraint `D_3`: quadratic epigraph bound `∑_{e ∈ ℰ} δ_e^2 ≤ μ`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 1 (`D_3`). -/
@[expose]
def ConstraintD3 {E : ℕ} (delta : Fin E → ℝ) (mu : ℝ) : Prop :=
  ∑ e : Fin E, delta e ^ 2 ≤ mu

/-- Constraint `D_4`: per-eavesdropper amplitude bound `|∑_k α_k p_{e,k}^H w| / σ̄_e ≤ δ_e`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 1 (`D_4`). -/
@[expose]
def ConstraintD4 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M)
    (delta : Fin sys.E → ℝ) : Prop :=
  ∀ e : Fin sys.E,
    ‖∑ k : Fin sys.K, (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
      sys.noiseStdEave e ≤ delta e

/-- **Proposition 1** (`arXiv:2609.21723v1`, Section III-A and Appendix):
Under positive eavesdropper noise standard deviations, the epigraph inequality `f(Ω) ≤ μ` holds
if and only if there exists `δ : Fin E → ℝ` satisfying constraints `D_1`–`D_4`.
Source correspondence: `arXiv:2609.21723v1`, Proposition 1 (`thm:proposition-1`). -/
theorem proposition1 (sys : SystemParams) (hwp : sys.WellPosed)
    (Ω : DecisionVarsP sys.K sys.M) (mu : ℝ) :
    wiretapSNR sys Ω ≤ mu ↔
      ∃ delta : Fin sys.E → ℝ,
        ConstraintD1 mu ∧ ConstraintD2 delta ∧
        ConstraintD3 delta mu ∧ ConstraintD4 sys Ω delta := by
  rcases hwp with ⟨_, _, _, hσe, _⟩
  constructor
  · intro hle
    refine ⟨fun e =>
      ‖∑ k : Fin sys.K, (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
        sys.noiseStdEave e, ?_, ?_, ?_, ?_⟩
    · exact le_trans (wiretapSNR_nonneg sys Ω) hle
    · intro e
      exact div_nonneg (norm_nonneg _) (le_of_lt (hσe e))
    · have hsum :
          (∑ e : Fin sys.E,
            (‖∑ k : Fin sys.K,
              (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
              sys.noiseStdEave e) ^ 2) = wiretapSNR sys Ω := by
        rw [wiretapSNR_def]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [eaveSNR_def]
        simp only [conjTranspose_eaveChannelVec_mulVec, div_pow]
      exact le_of_eq_of_le hsum hle
    · intro e
      exact le_rfl
  · rintro ⟨delta, _, hd2, hd3, hd4⟩
    have hterm : ∀ e : Fin sys.E, eaveSNR sys Ω e ≤ delta e ^ 2 := by
      intro e
      have h1 := hd4 e
      have h0 : 0 ≤ ‖∑ k : Fin sys.K,
          (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
          sys.noiseStdEave e :=
        div_nonneg (norm_nonneg _) (le_of_lt (hσe e))
      have hsq :
          (‖∑ k : Fin sys.K,
            (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
            sys.noiseStdEave e) ^ 2 ≤ delta e ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (hd2 e)]; exact h1)
      have heq : eaveSNR sys Ω e =
          (‖∑ k : Fin sys.K,
            (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ /
            sys.noiseStdEave e) ^ 2 := by
        rw [eaveSNR_def]
        simp only [conjTranspose_eaveChannelVec_mulVec, div_pow]
      rwa [heq]
    calc
      wiretapSNR sys Ω = ∑ e : Fin sys.E, eaveSNR sys Ω e := rfl
      _ ≤ ∑ e : Fin sys.E, delta e ^ 2 := Finset.sum_le_sum fun e _ => hterm e
      _ ≤ mu := hd3

/-- Big-`M` upper-bound constant `L_e = √(M P_tx) ‖f_e‖₂ ‖G‖_F / σ̄_e` in Proposition 2.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 2. -/
@[expose]
def bigMConst (sys : SystemParams) (e : Fin sys.E) : ℝ :=
  Real.sqrt ((sys.M : ℝ) * sys.Ptx) * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ /
    sys.noiseStdEave e

/-- Cauchy–Schwarz upper bound `|p_{e,k}^H w| ≤ √(M P_tx) ‖f_e‖₂ ‖G‖_F` for any discrete-phase
RIS vector `w` satisfying `C_3`.
Source correspondence: `arXiv:2609.21723v1`, Appendix (`Proof of Proposition 2`). -/
lemma norm_conjTranspose_eaveChannelVec_mulVec_le (sys : SystemParams) (hwp : sys.WellPosed)
    {w : Fin sys.M → ℂ} (hc3 : ∀ m : Fin sys.M, ∃ q : Fin sys.Q, w m = discretePhaseVec sys q)
    (e : Fin sys.E) (k : Fin sys.K) :
    ‖conjTransposeMulVec (eaveChannelVec sys e k) w‖ ≤
      Real.sqrt ((sys.M : ℝ) * sys.Ptx) * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ := by
  rcases hwp with ⟨hPtx, hbeam, _, _, _⟩
  have hstep1 :
      ‖conjTransposeMulVec (eaveChannelVec sys e k) w‖ ≤
        ∑ m : Fin sys.M,
          ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ := by
    calc
      ‖conjTransposeMulVec (eaveChannelVec sys e k) w‖ ≤
          ∑ m : Fin sys.M, ‖star (eaveChannelVec sys e k m) * w m‖ := norm_sum_le _ _
      _ = ∑ m : Fin sys.M,
          ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases hc3 m with ⟨q, hwm⟩
        unfold eaveChannelVec
        simp only [star_mul, star_star, norm_mul, hwm, norm_discretePhaseVec, one_mul, mul_comm]
  have hrow_sq : ∀ m : Fin sys.M,
      ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ^ 2 ≤
        (∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ ^ 2) * sys.Ptx := by
    intro m
    have htri :
        ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ≤
          ∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ * ‖sys.beamCodebook k n‖ := by
      unfold Matrix.mulVec dotProduct
      calc
        ‖∑ n : Fin sys.N, sys.channelRISBS m n * sys.beamCodebook k n‖ ≤
            ∑ n : Fin sys.N, ‖sys.channelRISBS m n * sys.beamCodebook k n‖ := norm_sum_le _ _
        _ = ∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ * ‖sys.beamCodebook k n‖ := by
          simp only [norm_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin sys.N))
      (fun n => ‖sys.channelRISBS m n‖) (fun n => ‖sys.beamCodebook k n‖)
    have hpow :
        ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ^ 2 ≤
          (∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ * ‖sys.beamCodebook k n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [← vecL2Norm_sq_eq_sum (sys.beamCodebook k), hbeam k] at hcs
    exact le_trans hpow hcs
  have hcs_m := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin sys.M))
    (fun m => ‖sys.channelEave e m‖)
    (fun m => ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖)
  have hsum_m_sq :
      (∑ m : Fin sys.M, ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ^ 2) ≤
        ‖sys.channelRISBS‖ ^ 2 * sys.Ptx := by
    calc
      (∑ m : Fin sys.M, ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ^ 2) ≤
          ∑ m : Fin sys.M, (∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ ^ 2) * sys.Ptx :=
        Finset.sum_le_sum fun m _ => hrow_sq m
      _ = (∑ m : Fin sys.M, ∑ n : Fin sys.N, ‖sys.channelRISBS m n‖ ^ 2) * sys.Ptx := by
        rw [← Finset.sum_mul]
      _ = ‖sys.channelRISBS‖ ^ 2 * sys.Ptx := by
        rw [frobeniusNorm_sq_eq_sum]
  rw [← vecL2Norm_sq_eq_sum] at hcs_m
  have hsq_bound :
      (∑ m : Fin sys.M,
        ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖) ^ 2 ≤
        (Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖) ^ 2 := by
    calc
      (∑ m : Fin sys.M,
        ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖) ^ 2 ≤
          vecL2Norm (sys.channelEave e) ^ 2 *
            ∑ m : Fin sys.M, ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ^ 2 := hcs_m
      _ ≤ vecL2Norm (sys.channelEave e) ^ 2 * (‖sys.channelRISBS‖ ^ 2 * sys.Ptx) :=
        mul_le_mul_of_nonneg_left hsum_m_sq (sq_nonneg _)
      _ = (Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hPtx]
        ring
  have hnonneg_lhs :
      0 ≤ ∑ m : Fin sys.M,
        ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ :=
    Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnonneg_rhs : 0 ≤ Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _)) (norm_nonneg _)
  have hbound0 :
      ∑ m : Fin sys.M,
        ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ ≤
        Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ := by
    have habs := sq_le_sq.mp hsq_bound
    rwa [abs_of_nonneg hnonneg_lhs, abs_of_nonneg hnonneg_rhs] at habs
  rcases Nat.eq_zero_or_pos sys.M with hM0 | hMpos
  · calc
      ‖conjTransposeMulVec (eaveChannelVec sys e k) w‖ ≤
          ∑ m : Fin sys.M,
            ‖sys.channelEave e m‖ * ‖Matrix.mulVec sys.channelRISBS (sys.beamCodebook k) m‖ :=
        hstep1
      _ = 0 := by
        have hempty : (Finset.univ : Finset (Fin sys.M)) = ∅ := by
          ext m
          exact Fin.elim0 (hM0 ▸ m)
        rw [hempty, Finset.sum_empty]
      _ ≤ Real.sqrt ((sys.M : ℝ) * sys.Ptx) * vecL2Norm (sys.channelEave e) *
            ‖sys.channelRISBS‖ :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _)) (norm_nonneg _)
  · have hM1 : (1 : ℝ) ≤ (sys.M : ℝ) := by exact_mod_cast hMpos
    have hsqrt : Real.sqrt sys.Ptx ≤ Real.sqrt ((sys.M : ℝ) * sys.Ptx) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hscale :
        Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ ≤
          Real.sqrt ((sys.M : ℝ) * sys.Ptx) * vecL2Norm (sys.channelEave e) *
            ‖sys.channelRISBS‖ := by
      have hprod_nonneg : 0 ≤ vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ :=
        mul_nonneg (vecL2Norm_nonneg _) (norm_nonneg _)
      calc
        Real.sqrt sys.Ptx * vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖ =
            Real.sqrt sys.Ptx * (vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖) := by ring
        _ ≤ Real.sqrt ((sys.M : ℝ) * sys.Ptx) *
              (vecL2Norm (sys.channelEave e) * ‖sys.channelRISBS‖) :=
            mul_le_mul_of_nonneg_right hsqrt hprod_nonneg
        _ = Real.sqrt ((sys.M : ℝ) * sys.Ptx) * vecL2Norm (sys.channelEave e) *
              ‖sys.channelRISBS‖ := by ring
    exact le_trans hstep1 (le_trans hbound0 hscale)

/-- Constraint `E_1`: big-`M` decoupled eavesdropper SNR constraint
`|p_{e,k}^H w| / σ̄_e ≤ δ_e + (1 - α_k) L_e`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 2 (`E_1`). -/
@[expose]
def ConstraintE1 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M)
    (delta : Fin sys.E → ℝ) : Prop :=
  ∀ (e : Fin sys.E) (k : Fin sys.K),
    ‖conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ / sys.noiseStdEave e ≤
      delta e + (1 - Ω.alpha k) * bigMConst sys e

/-- **Proposition 2** (`arXiv:2609.21723v1`, Section III-B and Appendix):
Under `C_1`–`C_3` and `D_2`, constraint `D_4` is equivalent to the big-`M` decoupled constraint
`E_1`.
Source correspondence: `arXiv:2609.21723v1`, Proposition 2 (`thm:proposition-2`). -/
theorem proposition2 (sys : SystemParams) (hwp : sys.WellPosed)
    (Ω : DecisionVarsP sys.K sys.M) (delta : Fin sys.E → ℝ)
    (hc1 : ConstraintC1 Ω) (hc2 : ConstraintC2 Ω) (hc3 : ConstraintC3 sys Ω)
    (hd2 : ConstraintD2 delta) :
    ConstraintD4 sys Ω delta ↔ ConstraintE1 sys Ω delta := by
  rcases exists_one_of_isBinary_sum_eq_one hc1 hc2 with ⟨kstar, hkstar1, hkstar0⟩
  have hsum_eq : ∀ e : Fin sys.E,
      (∑ k : Fin sys.K, (Ω.alpha k : ℂ) * conjTransposeMulVec (eaveChannelVec sys e k) Ω.w) =
        conjTransposeMulVec (eaveChannelVec sys e kstar) Ω.w := by
    intro e
    rw [Finset.sum_eq_single kstar]
    · simp [hkstar1]
    · intro k _ hne
      simp [hkstar0 k hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ kstar))
  have hσe := hwp.2.2.2.1
  constructor
  · intro hd4 e k
    by_cases hk : k = kstar
    · subst hk
      have h := hd4 e
      rw [hsum_eq e] at h
      simpa [hkstar1] using h
    · have h0 : Ω.alpha k = 0 := hkstar0 k hk
      have hcs := norm_conjTranspose_eaveChannelVec_mulVec_le sys hwp hc3 e k
      have hdiv :
          ‖conjTransposeMulVec (eaveChannelVec sys e k) Ω.w‖ / sys.noiseStdEave e ≤
            bigMConst sys e :=
        div_le_div_of_nonneg_right hcs (le_of_lt (hσe e))
      have hd := hd2 e
      simp only [h0, sub_zero, one_mul]
      linarith
  · intro he1 e
    rw [hsum_eq e]
    have h := he1 e kstar
    simpa [hkstar1] using h

/-- Constraint `F_1`: binary phase-selection matrix `Z ∈ 𝔹^{M × Q}`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 3 (`F_1`). -/
@[expose]
def ConstraintF1 {M Q : ℕ} (Z : Fin M → Fin Q → ℝ) : Prop :=
  ∀ (m : Fin M) (q : Fin Q), IsBinary (Z m q)

/-- Constraint `F_2`: single-phase selection `1^T z_m = 1` for each RIS element `m ∈ ℳ`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 3 (`F_2`). -/
@[expose]
def ConstraintF2 {M Q : ℕ} (Z : Fin M → Fin Q → ℝ) : Prop :=
  ∀ m : Fin M, ∑ q : Fin Q, Z m q = 1

/-- Constraint `F_3`: linear phase-mapping `[w]_m = q^T z_m` for each RIS element `m ∈ ℳ`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 3 (`F_3`). -/
@[expose]
def ConstraintF3 (sys : SystemParams) (w : Fin sys.M → ℂ)
    (Z : Fin sys.M → Fin sys.Q → ℝ) : Prop :=
  ∀ m : Fin sys.M, w m = ∑ q : Fin sys.Q, discretePhaseVec sys q * (Z m q : ℂ)

/-- **Proposition 3** (`arXiv:2609.21723v1`, Section III-C and Appendix):
The discrete RIS phase constraint `C_3` is equivalent to the existence of one-hot binary vectors
`z_m ∈ 𝔹^Q` satisfying `F_1`–`F_3`.
Source correspondence: `arXiv:2609.21723v1`, Proposition 3 (`thm:proposition-3`). -/
theorem proposition3 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) :
    ConstraintC3 sys Ω ↔
      ∃ Z : Fin sys.M → Fin sys.Q → ℝ,
        ConstraintF1 Z ∧ ConstraintF2 Z ∧ ConstraintF3 sys Ω.w Z := by
  classical
  constructor
  · intro hc3
    choose qsel hqsel using hc3
    refine ⟨fun m q => if q = qsel m then 1 else 0, ?_, ?_, ?_⟩
    · intro m q
      dsimp only
      split_ifs <;> simp
    · intro m
      simp
    · intro m
      rw [hqsel m, Finset.sum_eq_single (qsel m)]
      · simp
      · intro q _ hne
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (qsel m)))
  · rintro ⟨Z, hf1, hf2, hf3⟩ m
    rcases exists_one_of_isBinary_sum_eq_one (hf1 m) (hf2 m) with ⟨q0, hq01, hq00⟩
    refine ⟨q0, ?_⟩
    rw [hf3 m, Finset.sum_eq_single q0]
    · simp [hq01]
    · intro q _ hne
      simp [hq00 q hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ q0))

/-- Complex quadratic form `d^H R d = ∑_{m, m'} d_m^* R_{m,m'} d_{m'}`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_1`). -/
@[expose]
def quadFormHermitian {M : ℕ} (d : Fin M → ℂ) (R : Matrix (Fin M) (Fin M) ℂ) : ℂ :=
  ∑ m : Fin M, ∑ m' : Fin M, star (d m) * R m m' * d m'

/-- Bilinear discrete-phase form `q^T Y q^* = ∑_{i, j} q_i Y_{i,j} q_j^*`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_4`). -/
@[expose]
def bilinearPhaseForm (sys : SystemParams) (Y : Matrix (Fin sys.Q) (Fin sys.Q) ℝ) : ℂ :=
  ∑ i : Fin sys.Q, ∑ j : Fin sys.Q,
    discretePhaseVec sys i * (Y i j : ℂ) * star (discretePhaseVec sys j)

/-- Constraint `G_1`: lifted user QoS inequality `Re(d_{u,k}^H R d_{u,k}) ≥ α_k Γ_th σ_u^2`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_1`). -/
@[expose]
def ConstraintG1 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M)
    (R : Matrix (Fin sys.M) (Fin sys.M) ℂ) : Prop :=
  ∀ (u : Fin sys.U) (k : Fin sys.K),
    Ω.alpha k * sys.snrThreshold * (sys.noiseStdUser u) ^ 2 ≤
      (quadFormHermitian (userChannelVec sys u k) R).re

/-- Constraint `G_2`: unit diagonal `[R]_{m,m} = 1` for all `m ∈ ℳ`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_2`). -/
@[expose]
def ConstraintG2 {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ m : Fin M, R m m = 1

/-- Constraint `G_3`: Hermitian symmetry `[R]_{m,m'} = [R]_{m',m}^*` for `m' > m`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_3`). -/
@[expose]
def ConstraintG3 {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ (m m' : Fin M), m < m' → R m m' = star (R m' m)

/-- Constraint `G_4`: upper-triangular phase lifting `[R]_{m,m'} = q^T Y_{m,m'} q^*` for `m' > m`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_4`). -/
@[expose]
def ConstraintG4 (sys : SystemParams) (R : Matrix (Fin sys.M) (Fin sys.M) ℂ)
    (Y : Fin sys.M → Fin sys.M → Matrix (Fin sys.Q) (Fin sys.Q) ℝ) : Prop :=
  ∀ (m m' : Fin sys.M), m < m' → R m m' = bilinearPhaseForm sys (Y m m')

/-- Constraint `G_5`: row marginal `Y_{m,m'} 1 = z_m` for `m' > m`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_5`). -/
@[expose]
def ConstraintG5 {M Q : ℕ} (Z : Fin M → Fin Q → ℝ)
    (Y : Fin M → Fin M → Matrix (Fin Q) (Fin Q) ℝ) : Prop :=
  ∀ (m m' : Fin M) (i : Fin Q), m < m' → ∑ j : Fin Q, Y m m' i j = Z m i

/-- Constraint `G_6`: column marginal `Y_{m,m'}^T 1 = z_{m'}` for `m' > m`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_6`). -/
@[expose]
def ConstraintG6 {M Q : ℕ} (Z : Fin M → Fin Q → ℝ)
    (Y : Fin M → Fin M → Matrix (Fin Q) (Fin Q) ℝ) : Prop :=
  ∀ (m m' : Fin M) (j : Fin Q), m < m' → ∑ i : Fin Q, Y m m' i j = Z m' j

/-- Constraint `G_7`: binary RLT matrix entries `Y_{m,m'} ∈ 𝔹^{Q × Q}` for `m' > m`.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 4 (`G_7`). -/
@[expose]
def ConstraintG7 {M Q : ℕ} (Y : Fin M → Fin M → Matrix (Fin Q) (Fin Q) ℝ) : Prop :=
  ∀ (m m' : Fin M) (i j : Fin Q), m < m' → IsBinary (Y m m' i j)

/-- Exact binary outer-product lemma: any binary matrix `Y ∈ 𝔹^{Q × Q}` whose row and column
sums equal one-hot binary vectors `z` and `z'` necessarily satisfies `Y_{i,j} = z_i z'_j`.
Source correspondence: `arXiv:2609.21723v1`, Appendix (`Proof of Proposition 4`, `G_5`–`G_7`). -/
lemma binary_matrix_eq_outer_of_marginals {Q : ℕ} {z z' : Fin Q → ℝ}
    {Y : Matrix (Fin Q) (Fin Q) ℝ}
    (hz : ∀ i, IsBinary (z i)) (hsumz : ∑ i, z i = 1)
    (hz' : ∀ j, IsBinary (z' j)) (hsumz' : ∑ j, z' j = 1)
    (hYbin : ∀ i j, IsBinary (Y i j))
    (hrow : ∀ i, ∑ j, Y i j = z i)
    (hcol : ∀ j, ∑ i, Y i j = z' j) :
    ∀ i j, Y i j = z i * z' j := by
  rcases exists_one_of_isBinary_sum_eq_one hz hsumz with ⟨i0, hi01, hi00⟩
  rcases exists_one_of_isBinary_sum_eq_one hz' hsumz' with ⟨j0, hj01, hj00⟩
  have hzero_row : ∀ i j, i ≠ i0 → Y i j = 0 := by
    intro i j hne
    have hsum0 : ∑ j', Y i j' = 0 := by rw [hrow i, hi00 i hne]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => (hYbin i j').nonneg)).mp hsum0 j
      (Finset.mem_univ j)
  have hzero_col : ∀ i j, j ≠ j0 → Y i j = 0 := by
    intro i j hne
    have hsum0 : ∑ i', Y i' j = 0 := by rw [hcol j, hj00 j hne]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => (hYbin i' j).nonneg)).mp hsum0 i
      (Finset.mem_univ i)
  intro i j
  by_cases hi : i = i0
  · rw [hi]
    by_cases hj : j = j0
    · rw [hj]
      have h1 : ∑ j', Y i0 j' = 1 := by rw [hrow i0, hi01]
      rw [Finset.sum_eq_single j0] at h1
      · simp [h1, hi01, hj01]
      · intro j' _ hne
        exact hzero_col i0 j' hne
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j0))
    · rw [hzero_col i0 j hj, hj00 j hj, mul_zero]
  · rw [hzero_row i j hi, hi00 i hi, zero_mul]

/-- When `R = w w^H`, the quadratic form `d^H R d` equals `‖d^H w‖^2`.
Source correspondence: `arXiv:2609.21723v1`, Appendix (`Proof of Proposition 4`, `G_1`). -/
lemma quadFormHermitian_outer_eq_norm_sq {M : ℕ} (d w : Fin M → ℂ) :
    quadFormHermitian d (Matrix.of fun m m' => w m * star (w m')) =
      ((‖conjTransposeMulVec d w‖ ^ 2 : ℝ) : ℂ) := by
  unfold quadFormHermitian conjTransposeMulVec
  simp only [Matrix.of_apply]
  have h1 :
      (∑ m : Fin M, ∑ m' : Fin M, star (d m) * (w m * star (w m')) * d m') =
        (∑ m : Fin M, star (d m) * w m) * star (∑ m' : Fin M, star (d m') * w m') := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [star_mul, star_star]
    ring
  rw [h1, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Proposition 4** (`arXiv:2609.21723v1`, Section III-D and Appendix):
Under `C_1`, `C_2`, and `F_1`–`F_3`, the user QoS constraint `C_4` is equivalent to the
existence of Hermitian phase-lifting matrix `R ∈ ℂ^{M × M}` and binary RLT matrices
`Y_{m,m'} ∈ 𝔹^{Q × Q}` (`m' > m`) satisfying `G_1`–`G_7`.
Source correspondence: `arXiv:2609.21723v1`, Proposition 4 (`thm:proposition-4`). -/
theorem proposition4 (sys : SystemParams) (hwp : sys.WellPosed)
    (Ω : DecisionVarsP sys.K sys.M) (Z : Fin sys.M → Fin sys.Q → ℝ)
    (hc1 : ConstraintC1 Ω) (hc2 : ConstraintC2 Ω)
    (hf1 : ConstraintF1 Z) (hf2 : ConstraintF2 Z) (hf3 : ConstraintF3 sys Ω.w Z) :
    ConstraintC4 sys Ω ↔
      ∃ (R : Matrix (Fin sys.M) (Fin sys.M) ℂ)
        (Y : Fin sys.M → Fin sys.M → Matrix (Fin sys.Q) (Fin sys.Q) ℝ),
        ConstraintG1 sys Ω R ∧ ConstraintG2 R ∧ ConstraintG3 R ∧
        ConstraintG4 sys R Y ∧ ConstraintG5 Z Y ∧ ConstraintG6 Z Y ∧ ConstraintG7 Y := by
  rcases hwp with ⟨_, _, hσu, _, _⟩
  rcases exists_one_of_isBinary_sum_eq_one hc1 hc2 with ⟨kstar, hkstar1, hkstar0⟩
  have hsum_u : ∀ u : Fin sys.U,
      (∑ k : Fin sys.K, (Ω.alpha k : ℂ) * conjTransposeMulVec (userChannelVec sys u k) Ω.w) =
        conjTransposeMulVec (userChannelVec sys u kstar) Ω.w := by
    intro u
    rw [Finset.sum_eq_single kstar]
    · simp [hkstar1]
    · intro k _ hne
      simp [hkstar0 k hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ kstar))
  have hw_unit : ∀ m : Fin sys.M, Ω.w m * star (Ω.w m) = 1 := by
    intro m
    rcases exists_one_of_isBinary_sum_eq_one (hf1 m) (hf2 m) with ⟨q0, hq01, hq00⟩
    have hwm : Ω.w m = discretePhaseVec sys q0 := by
      rw [hf3 m, Finset.sum_eq_single q0]
      · simp [hq01]
      · intro q _ hne
        simp [hq00 q hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ q0))
    rw [hwm, discretePhaseVec_apply, phaseAtom_mul_star]
  constructor
  · intro hc4
    refine ⟨Matrix.of fun m m' => Ω.w m * star (Ω.w m'),
      fun m m' => Matrix.of fun i j => Z m i * Z m' j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u k
      rw [quadFormHermitian_outer_eq_norm_sq, Complex.ofReal_re]
      by_cases hk : k = kstar
      · rw [hk]
        have hu := hc4 u
        rw [userSNR_def] at hu
        have heq :
            (∑ k' : Fin sys.K,
              (Ω.alpha k' : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelUser u)
                (sys.beamCodebook k')) =
              conjTransposeMulVec (userChannelVec sys u kstar) Ω.w := by
          rw [← hsum_u u]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [conjTranspose_userChannelVec_mulVec]
        rw [heq] at hu
        have hpos : 0 < (sys.noiseStdUser u) ^ 2 := sq_pos_of_pos (hσu u)
        rw [le_div_iff₀ hpos] at hu
        simpa [hkstar1] using hu
      · simp only [hkstar0 k hk, zero_mul]
        exact sq_nonneg _
    · intro m
      simp only [Matrix.of_apply]
      exact hw_unit m
    · intro m m' _
      simp [mul_comm]
    · intro m m' _
      simp only [Matrix.of_apply, bilinearPhaseForm, hf3 m, hf3 m', Complex.ofReal_mul]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
      ring
    · intro m m' i _
      simp only [Matrix.of_apply, ← Finset.mul_sum, hf2 m', mul_one]
    · intro m m' j _
      simp only [Matrix.of_apply, ← Finset.sum_mul, hf2 m, one_mul]
    · intro m m' i j _
      simp only [Matrix.of_apply]
      rcases hf1 m i with h0 | h1 <;> rcases hf1 m' j with h0' | h1'
      · simp [h0, h0']
      · simp [h0, h1']
      · simp [h1, h0']
      · simp [h1, h1']
  · rintro ⟨R, Y, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
    have hR_outer : ∀ m m' : Fin sys.M, R m m' = Ω.w m * star (Ω.w m') := by
      intro m m'
      rcases lt_trichotomy m m' with hlt | rfl | hgt
      · have hY := binary_matrix_eq_outer_of_marginals
          (hf1 m) (hf2 m) (hf1 m') (hf2 m') (fun i j => hg7 m m' i j hlt)
          (fun i => hg5 m m' i hlt) (fun j => hg6 m m' j hlt)
        rw [hg4 m m' hlt]
        unfold bilinearPhaseForm
        simp only [hf3 m, hf3 m', hY, Complex.ofReal_mul]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
        ring
      · rw [hg2 m, hw_unit m]
      · have hY := binary_matrix_eq_outer_of_marginals
          (hf1 m') (hf2 m') (hf1 m) (hf2 m) (fun i j => hg7 m' m i j hgt)
          (fun i => hg5 m' m i hgt) (fun j => hg6 m' m j hgt)
        have hR' : R m' m = Ω.w m' * star (Ω.w m) := by
          rw [hg4 m' m hgt]
          unfold bilinearPhaseForm
          simp only [hf3 m', hf3 m, hY, Complex.ofReal_mul]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
          ring
        have hsym := hg3 m' m hgt
        have hstar : star (R m' m) = R m m' := by
          rw [hsym, star_star]
        rw [← hstar, hR', star_mul, star_star, mul_comm]
    have hR_mat : R = Matrix.of fun m m' => Ω.w m * star (Ω.w m') := by
      ext m m'
      exact hR_outer m m'
    intro u
    have hg1u := hg1 u kstar
    rw [hR_mat, quadFormHermitian_outer_eq_norm_sq, Complex.ofReal_re, hkstar1, one_mul] at hg1u
    rw [userSNR_def]
    have heq :
        (∑ k' : Fin sys.K,
          (Ω.alpha k' : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelUser u)
            (sys.beamCodebook k')) =
          conjTransposeMulVec (userChannelVec sys u kstar) Ω.w := by
      rw [← hsum_u u]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [conjTranspose_userChannelVec_mulVec]
    rw [heq]
    have hpos : 0 < (sys.noiseStdUser u) ^ 2 := sq_pos_of_pos (hσu u)
    exact (le_div_iff₀ hpos).mpr hg1u

/-- Decision variables `Ω' = (μ, α, δ, w, Z, R, Y)` of the reformulated MIQCP `𝒫'`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E (`Reformulated problem`). -/
structure DecisionVarsP' (K E M Q : ℕ) where
  /-- Epigraph objective variable `μ ∈ ℝ_+`. -/
  mu : ℝ
  /-- Binary BS beam-selection vector `α ∈ 𝔹^K`. -/
  alpha : Fin K → ℝ
  /-- Auxiliary eavesdropper SNR-root bounds `δ ∈ ℝ_+^E`. -/
  delta : Fin E → ℝ
  /-- RIS discrete phase-shift vector `w ∈ ℂ^M`. -/
  w : Fin M → ℂ
  /-- One-hot RIS phase-selection binary matrix `Z ∈ 𝔹^{M × Q}`. -/
  Z : Fin M → Fin Q → ℝ
  /-- Hermitian phase outer-product matrix `R ∈ ℂ^{M × M}`. -/
  R : Matrix (Fin M) (Fin M) ℂ
  /-- RLT linearization matrices `Y_{m,m'} ∈ 𝔹^{Q × Q}` for `m' > m`. -/
  Y : Fin M → Fin M → Matrix (Fin Q) (Fin Q) ℝ

/-- Projection of `Ω'` onto the original decision variables `Ω = (α, w)` of `𝒫`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
@[expose]
def DecisionVarsP'.toDecisionVarsP {K E M Q : ℕ}
    (Ω' : DecisionVarsP' K E M Q) : DecisionVarsP K M :=
  ⟨Ω'.alpha, Ω'.w⟩

/-- Linear objective `g(Ω') ≜ μ` of the reformulated MIQCP `𝒫'`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E, Problem `𝒫'`. -/
@[expose]
def objectiveP' {K E M Q : ℕ} (Ω' : DecisionVarsP' K E M Q) : ℝ :=
  Ω'.mu

lemma objectiveP'_def {K E M Q : ℕ} (Ω' : DecisionVarsP' K E M Q) :
    objectiveP' Ω' = Ω'.mu :=
  rfl

/-- Feasibility predicate for the reformulated MIQCP `𝒫'` (`C_1`–`C_2`, `D_1`–`D_3`, `E_1`,
`F_1`–`F_3`, `G_1`–`G_7`).
Source correspondence: `arXiv:2609.21723v1`, Section III-E, Problem `𝒫'`. -/
@[expose]
def FeasibleP' (sys : SystemParams)
    (Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q) : Prop :=
  ConstraintC1 Ω'.toDecisionVarsP ∧
  ConstraintC2 Ω'.toDecisionVarsP ∧
  ConstraintD1 Ω'.mu ∧
  ConstraintD2 Ω'.delta ∧
  ConstraintD3 Ω'.delta Ω'.mu ∧
  ConstraintE1 sys Ω'.toDecisionVarsP Ω'.delta ∧
  ConstraintF1 Ω'.Z ∧
  ConstraintF2 Ω'.Z ∧
  ConstraintF3 sys Ω'.w Ω'.Z ∧
  ConstraintG1 sys Ω'.toDecisionVarsP Ω'.R ∧
  ConstraintG2 Ω'.R ∧
  ConstraintG3 Ω'.R ∧
  ConstraintG4 sys Ω'.R Ω'.Y ∧
  ConstraintG5 Ω'.Z Ω'.Y ∧
  ConstraintG6 Ω'.Z Ω'.Y ∧
  ConstraintG7 Ω'.Y

lemma feasibleP'_def (sys : SystemParams)
    (Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q) :
    FeasibleP' sys Ω' ↔
      ConstraintC1 Ω'.toDecisionVarsP ∧
      ConstraintC2 Ω'.toDecisionVarsP ∧
      ConstraintD1 Ω'.mu ∧
      ConstraintD2 Ω'.delta ∧
      ConstraintD3 Ω'.delta Ω'.mu ∧
      ConstraintE1 sys Ω'.toDecisionVarsP Ω'.delta ∧
      ConstraintF1 Ω'.Z ∧
      ConstraintF2 Ω'.Z ∧
      ConstraintF3 sys Ω'.w Ω'.Z ∧
      ConstraintG1 sys Ω'.toDecisionVarsP Ω'.R ∧
      ConstraintG2 Ω'.R ∧
      ConstraintG3 Ω'.R ∧
      ConstraintG4 sys Ω'.R Ω'.Y ∧
      ConstraintG5 Ω'.Z Ω'.Y ∧
      ConstraintG6 Ω'.Z Ω'.Y ∧
      ConstraintG7 Ω'.Y :=
  Iff.rfl

/-- Global optimality predicate for the reformulated MIQCP `𝒫'`: `Ω'*` is feasible for `𝒫'` and
minimizes `g(Ω') = μ` over all feasible solutions of `𝒫'`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E, Problem `𝒫'`. -/
@[expose]
def IsGlobalOptimalP' (sys : SystemParams)
    (Ω'star : DecisionVarsP' sys.K sys.E sys.M sys.Q) : Prop :=
  FeasibleP' sys Ω'star ∧
  ∀ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q, FeasibleP' sys Ω' →
    objectiveP' Ω'star ≤ objectiveP' Ω'

lemma isGlobalOptimalP'_def (sys : SystemParams)
    (Ω'star : DecisionVarsP' sys.K sys.E sys.M sys.Q) :
    IsGlobalOptimalP' sys Ω'star ↔
      FeasibleP' sys Ω'star ∧
      ∀ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q, FeasibleP' sys Ω' →
        objectiveP' Ω'star ≤ objectiveP' Ω' :=
  Iff.rfl

end

end

end Papers.arxiv_2609_21723
