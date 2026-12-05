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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# System Model and Problem Formulation (`arXiv:2609.21723v1`, Section II)

This module formalizes the secure reconfigurable intelligent surface (RIS)-aided multicast
system model, the discrete-phase RIS constraint, the base-station (BS) beam selection codebook,
the legitimate-user and collusive-eavesdropper signal-to-noise ratios (SNRs), the Rician LoS/NLoS
channel steering-vector model, and the nonconvex mixed-integer nonlinear program (MINLP)
$\mathcal{P}$ from Section II of Abanto-Leon and Maghsudi (`arXiv:2609.21723v1`).
-/

namespace Papers.arxiv_2609_21723

open scoped BigOperators Matrix Matrix.Norms.Frobenius

public section

noncomputable section

/-- Binary membership predicate `x ∈ {0, 1}` corresponding to `x ∈ 𝔹` in Section I-A.
Source correspondence: `arXiv:2609.21723v1`, Section I (`Notation`). -/
@[expose]
def IsBinary (x : ℝ) : Prop :=
  x = 0 ∨ x = 1

lemma isBinary_def (x : ℝ) : IsBinary x ↔ x = 0 ∨ x = 1 :=
  Iff.rfl

@[simp]
lemma isBinary_zero : IsBinary 0 :=
  Or.inl rfl

@[simp]
lemma isBinary_one : IsBinary 1 :=
  Or.inr rfl

lemma IsBinary.nonneg {x : ℝ} (hx : IsBinary x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

lemma IsBinary.le_one {x : ℝ} (hx : IsBinary x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

lemma IsBinary.sq_eq {x : ℝ} (hx : IsBinary x) : x ^ 2 = x := by
  rcases hx with rfl | rfl <;> norm_num

lemma IsBinary.one_sub {x : ℝ} (hx : IsBinary x) : IsBinary (1 - x) := by
  rcases hx with rfl | rfl
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)

/-- A family of binary scalars summing to `1` selects a unique active index `i₀` with value `1`
and vanishes everywhere else.
Source correspondence: `arXiv:2609.21723v1`, Section II (`C_1`–`C_2`) and
Section III (`F_1`–`F_2`). -/
lemma exists_unique_one_of_isBinary_sum_eq_one {ι : Type*} [Fintype ι]
    {α : ι → ℝ} (hbin : ∀ i, IsBinary (α i)) (hsum : ∑ i, α i = 1) :
    ∃! i₀ : ι, α i₀ = 1 ∧ ∀ i, i ≠ i₀ → α i = 0 := by
  classical
  have hex : ∃ i₀ : ι, α i₀ = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i, α i = 0 := fun i => (hbin i).resolve_right (hall i)
    simp [hzero] at hsum
  rcases hex with ⟨i₀, hi₀⟩
  have hrest : ∀ i, i ≠ i₀ → α i = 0 := by
    intro i hne
    by_contra hnz
    have hi1 : α i = 1 := (hbin i).resolve_left hnz
    have hge : α i₀ + α i ≤ ∑ j, α j := by
      have hsub : ({i₀, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hbin j).nonneg)
      rwa [Finset.sum_pair hne.symm] at hle
    linarith
  refine ⟨i₀, ⟨hi₀, hrest⟩, ?_⟩
  intro j hj
  by_contra hne
  have := hrest j hne
  linarith [hj.1]

/-- Non-unique existential corollary of `exists_unique_one_of_isBinary_sum_eq_one`. -/
lemma exists_one_of_isBinary_sum_eq_one {ι : Type*} [Fintype ι]
    {α : ι → ℝ} (hbin : ∀ i, IsBinary (α i)) (hsum : ∑ i, α i = 1) :
    ∃ i₀ : ι, α i₀ = 1 ∧ ∀ i, i ≠ i₀ → α i = 0 :=
  (exists_unique_one_of_isBinary_sum_eq_one hbin hsum).exists

/-- Unit-modulus complex phase shift `exp(j φ)` associated with phase angle `φ : ℝ`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`RIS phase shift model`, `C_3`). -/
@[expose]
def phaseAtom (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ : ℂ))

lemma phaseAtom_def (φ : ℝ) : phaseAtom φ = Complex.exp (Complex.I * (φ : ℂ)) :=
  rfl

@[simp]
lemma norm_phaseAtom (φ : ℝ) : ‖phaseAtom φ‖ = 1 := by
  rw [phaseAtom_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I φ

lemma phaseAtom_mul_star (φ : ℝ) : phaseAtom φ * star (phaseAtom φ) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseAtom]
  norm_num

/-- Euclidean `ℓ²` norm of a finite complex vector, defined via Mathlib's `EuclideanSpace ℂ`. -/
@[expose]
def vecL2Norm {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma vecL2Norm_def {m : ℕ} (v : Fin m → ℂ) : vecL2Norm v = ‖WithLp.toLp 2 v‖ :=
  rfl

lemma vecL2Norm_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ vecL2Norm v :=
  norm_nonneg _

lemma vecL2Norm_sq_eq_sum {m : ℕ} (v : Fin m → ℂ) :
    vecL2Norm v ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 := by
  rw [vecL2Norm_def, PiLp.norm_sq_eq_of_L2]

lemma frobeniusNorm_sq_eq_sum {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℂ) :
    ‖G‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖G i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- System parameters for the secure RIS-aided multicast network of Section II.
Source correspondence: `arXiv:2609.21723v1`, Section II. -/
structure SystemParams where
  /-- Number of candidate BS illumination beams `K = |𝒦|`. -/
  K : ℕ
  /-- Number of BS transmit antennas `N`. -/
  N : ℕ
  /-- Number of RIS reflecting elements `M = |ℳ|`. -/
  M : ℕ
  /-- Number of legitimate multicast users `U = |𝒰|`. -/
  U : ℕ
  /-- Number of colluding eavesdroppers `E = |ℰ|`. -/
  E : ℕ
  /-- Number of discrete RIS phase shifts `Q = |𝒬|`. -/
  Q : ℕ
  /-- Total BS transmit power `P_tx`. -/
  Ptx : ℝ
  /-- Predefined BS illumination beam codebook `{t_k}_{k ∈ 𝒦}`. -/
  beamCodebook : Fin K → Fin N → ℂ
  /-- Admissible discrete RIS phase angles `{φ_1, ..., φ_Q}`. -/
  phaseAngles : Fin Q → ℝ
  /-- RIS-to-BS channel matrix `G ∈ ℂ^{M × N}`. -/
  channelRISBS : Matrix (Fin M) (Fin N) ℂ
  /-- RIS-to-user channels `{h_u}_{u ∈ 𝒰}`. -/
  channelUser : Fin U → Fin M → ℂ
  /-- RIS-to-eavesdropper channels `{f_e}_{e ∈ ℰ}`. -/
  channelEave : Fin E → Fin M → ℂ
  /-- AWGN standard deviations `{σ_u}_{u ∈ 𝒰}` at legitimate users. -/
  noiseStdUser : Fin U → ℝ
  /-- AWGN standard deviations `{σ̄_e}_{e ∈ ℰ}` at eavesdroppers. -/
  noiseStdEave : Fin E → ℝ
  /-- Minimum required user SNR threshold `Γ_th`. -/
  snrThreshold : ℝ

/-- Standing physical well-posedness assumptions of Section II: non-negative transmit power,
constant codebook beam power `‖t_k‖₂² = P_tx`, strictly positive receiver noise variances, and
non-negative SNR threshold `Γ_th ≥ 0`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`Beam management`, `Communication`,
`Eavesdropping`). -/
@[expose]
def SystemParams.WellPosed (sys : SystemParams) : Prop :=
  0 ≤ sys.Ptx ∧
  (∀ k : Fin sys.K, vecL2Norm (sys.beamCodebook k) ^ 2 = sys.Ptx) ∧
  (∀ u : Fin sys.U, 0 < sys.noiseStdUser u) ∧
  (∀ e : Fin sys.E, 0 < sys.noiseStdEave e) ∧
  0 ≤ sys.snrThreshold

/-- Decision variables `Ω = (α, w)` of the original MINLP `𝒫`.
Source correspondence: `arXiv:2609.21723v1`, Section II, Eq. (2). -/
structure DecisionVarsP (K M : ℕ) where
  /-- Binary BS beam-selection vector `α = [α_1, ..., α_K]^T`. -/
  alpha : Fin K → ℝ
  /-- RIS phase-shift configuration vector `w ∈ ℂ^M`. -/
  w : Fin M → ℂ

/-- Vector `q = [e^{j φ_1}, ..., e^{j φ_Q}]^T` of admissible unit-modulus RIS phase shifts.
Source correspondence: `arXiv:2609.21723v1`, Section III, Proposition 3. -/
@[expose]
def discretePhaseVec (sys : SystemParams) : Fin sys.Q → ℂ :=
  fun q => phaseAtom (sys.phaseAngles q)

lemma discretePhaseVec_apply (sys : SystemParams) (q : Fin sys.Q) :
    discretePhaseVec sys q = phaseAtom (sys.phaseAngles q) :=
  rfl

@[simp]
lemma norm_discretePhaseVec (sys : SystemParams) (q : Fin sys.Q) :
    ‖discretePhaseVec sys q‖ = 1 :=
  norm_phaseAtom _

/-- Active BS transmit beam `b = ∑_{k ∈ 𝒦} α_k t_k` (Equation (1)).
Source correspondence: `arXiv:2609.21723v1`, Section II, Eq. (1). -/
@[expose]
def activeBeam (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) : Fin sys.N → ℂ :=
  fun n => ∑ k : Fin sys.K, (Ω.alpha k : ℂ) * sys.beamCodebook k n

/-- Cascaded BS-RIS-receiver channel gain `ch^T diag(w) G beam`.
Source correspondence: `arXiv:2609.21723v1`, Section II, Eqs. (2)–(3). -/
@[expose]
def cascadedGain {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin M → ℂ)
    (ch : Fin M → ℂ) (beam : Fin N → ℂ) : ℂ :=
  dotProduct ch (Matrix.mulVec (Matrix.diagonal w * G) beam)

lemma cascadedGain_eq_sum {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (w : Fin M → ℂ)
    (ch : Fin M → ℂ) (beam : Fin N → ℂ) :
    cascadedGain G w ch beam = ∑ m : Fin M, ch m * w m * Matrix.mulVec G beam m := by
  unfold cascadedGain dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, dotProduct, Finset.mul_sum, mul_assoc]

/-- Signal-to-noise ratio `SNR_u(Ω)` at legitimate user `U_u` (Equation (2)).
Source correspondence: `arXiv:2609.21723v1`, Section II, Eq. (2). -/
@[expose]
def userSNR (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) (u : Fin sys.U) : ℝ :=
  ‖∑ k : Fin sys.K,
    (Ω.alpha k : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelUser u)
      (sys.beamCodebook k)‖ ^ 2 / (sys.noiseStdUser u) ^ 2

lemma userSNR_def (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) (u : Fin sys.U) :
    userSNR sys Ω u =
      ‖∑ k : Fin sys.K,
        (Ω.alpha k : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelUser u)
          (sys.beamCodebook k)‖ ^ 2 / (sys.noiseStdUser u) ^ 2 :=
  rfl

/-- Signal-to-noise ratio `SNR̄_e(Ω)` at eavesdropper `E_e` (Equation (3)).
Source correspondence: `arXiv:2609.21723v1`, Section II, Eq. (3). -/
@[expose]
def eaveSNR (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) (e : Fin sys.E) : ℝ :=
  ‖∑ k : Fin sys.K,
    (Ω.alpha k : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelEave e)
      (sys.beamCodebook k)‖ ^ 2 / (sys.noiseStdEave e) ^ 2

lemma eaveSNR_def (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) (e : Fin sys.E) :
    eaveSNR sys Ω e =
      ‖∑ k : Fin sys.K,
        (Ω.alpha k : ℂ) * cascadedGain sys.channelRISBS Ω.w (sys.channelEave e)
          (sys.beamCodebook k)‖ ^ 2 / (sys.noiseStdEave e) ^ 2 :=
  rfl

lemma eaveSNR_nonneg (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) (e : Fin sys.E) :
    0 ≤ eaveSNR sys Ω e := by
  rw [eaveSNR_def]
  positivity

/-- Collusive wiretap SNR `f(Ω) ≜ SNR̃(Ω) = ∑_{e ∈ ℰ} SNR̄_e(Ω)` (Equation (4)).
Source correspondence: `arXiv:2609.21723v1`, Section II, Eq. (4). -/
@[expose]
def wiretapSNR (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) : ℝ :=
  ∑ e : Fin sys.E, eaveSNR sys Ω e

lemma wiretapSNR_def (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) :
    wiretapSNR sys Ω = ∑ e : Fin sys.E, eaveSNR sys Ω e :=
  rfl

lemma wiretapSNR_nonneg (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) :
    0 ≤ wiretapSNR sys Ω :=
  Finset.sum_nonneg fun e _ => eaveSNR_nonneg sys Ω e

/-- Constraint `C_1`: binary beam-selection indicators `α_k ∈ 𝔹` for all `k ∈ 𝒦`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`C_1`). -/
@[expose]
def ConstraintC1 {K M : ℕ} (Ω : DecisionVarsP K M) : Prop :=
  ∀ k : Fin K, IsBinary (Ω.alpha k)

/-- Constraint `C_2`: single-beam selection `∑_{k ∈ 𝒦} α_k = 1`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`C_2`). -/
@[expose]
def ConstraintC2 {K M : ℕ} (Ω : DecisionVarsP K M) : Prop :=
  ∑ k : Fin K, Ω.alpha k = 1

lemma constraintC2_def {K M : ℕ} (Ω : DecisionVarsP K M) :
    ConstraintC2 Ω ↔ ∑ k : Fin K, Ω.alpha k = 1 :=
  Iff.rfl

/-- Constraint `C_3`: discrete RIS phase shifts `[w]_m ∈ {e^{j φ_1}, ..., e^{j φ_Q}}`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`C_3`). -/
@[expose]
def ConstraintC3 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) : Prop :=
  ∀ m : Fin sys.M, ∃ q : Fin sys.Q, Ω.w m = discretePhaseVec sys q

/-- Constraint `C_4`: multicast user quality-of-service guarantee `SNR_u(Ω) ≥ Γ_th`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`C_4`). -/
@[expose]
def ConstraintC4 (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) : Prop :=
  ∀ u : Fin sys.U, sys.snrThreshold ≤ userSNR sys Ω u

/-- Feasibility predicate for the original MINLP `𝒫` (`C_1`–`C_4`).
Source correspondence: `arXiv:2609.21723v1`, Section II, Problem `𝒫`. -/
@[expose]
def FeasibleP (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) : Prop :=
  ConstraintC1 Ω ∧ ConstraintC2 Ω ∧ ConstraintC3 sys Ω ∧ ConstraintC4 sys Ω

lemma feasibleP_def (sys : SystemParams) (Ω : DecisionVarsP sys.K sys.M) :
    FeasibleP sys Ω ↔
      ConstraintC1 Ω ∧ ConstraintC2 Ω ∧ ConstraintC3 sys Ω ∧ ConstraintC4 sys Ω :=
  Iff.rfl

/-- Global optimality predicate for the original MINLP `𝒫`: `Ω*` is feasible and minimizes
`f(Ω) = SNR̃(Ω)` over all feasible solutions of `𝒫`.
Source correspondence: `arXiv:2609.21723v1`, Section II, Problem `𝒫`. -/
@[expose]
def IsGlobalOptimalP (sys : SystemParams) (Ωstar : DecisionVarsP sys.K sys.M) : Prop :=
  FeasibleP sys Ωstar ∧ ∀ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω →
    wiretapSNR sys Ωstar ≤ wiretapSNR sys Ω

lemma isGlobalOptimalP_def (sys : SystemParams) (Ωstar : DecisionVarsP sys.K sys.M) :
    IsGlobalOptimalP sys Ωstar ↔
      FeasibleP sys Ωstar ∧ ∀ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω →
        wiretapSNR sys Ωstar ≤ wiretapSNR sys Ω :=
  Iff.rfl

/-- Unit propagation direction vector `v(γ^az, γ^el) = [sin γ^el cos γ^az, sin γ^el sin γ^az,
cos γ^el]^T` in Section II (`Channel model`).
Source correspondence: `arXiv:2609.21723v1`, Section II (`Channel model`). -/
@[expose]
def losDirection (az el : ℝ) : Fin 3 → ℝ
  | 0 => Real.sin el * Real.cos az
  | 1 => Real.sin el * Real.sin az
  | 2 => Real.cos el

/-- Array steering vector `a(γ^az, γ^el)` with `m`-th entry `exp(j (2π f_0 / v) v^T p_m)`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`Channel model`). -/
@[expose]
def steeringVector {m : ℕ} (f0 c : ℝ) (coords : Fin m → Fin 3 → ℝ) (az el : ℝ) : Fin m → ℂ :=
  fun i => phaseAtom ((2 * Real.pi * f0 / c) * dotProduct (losDirection az el) (coords i))

@[simp]
lemma norm_steeringVector_apply {m : ℕ} (f0 c : ℝ) (coords : Fin m → Fin 3 → ℝ)
    (az el : ℝ) (i : Fin m) :
    ‖steeringVector f0 c coords az el i‖ = 1 :=
  norm_phaseAtom _

/-- Rician fading channel matrix `G = ω (√(χ/(χ+1)) G^LoS + √(1/(χ+1)) G^NLoS)`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`Channel model`). -/
@[expose]
def ricianChannelMatrix {M N : ℕ} (ω χ : ℝ)
    (G_LoS G_NLoS : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  (ω : ℂ) • ((Real.sqrt (χ / (χ + 1)) : ℂ) • G_LoS + (Real.sqrt (1 / (χ + 1)) : ℂ) • G_NLoS)

/-- Rician fading channel vector `h = ω (√(χ/(χ+1)) h^LoS + √(1/(χ+1)) h^NLoS)`.
Source correspondence: `arXiv:2609.21723v1`, Section II (`Channel model`). -/
@[expose]
def ricianChannelVector {M : ℕ} (ω χ : ℝ) (h_LoS h_NLoS : Fin M → ℂ) : Fin M → ℂ :=
  fun m => (ω : ℂ) * ((Real.sqrt (χ / (χ + 1)) : ℂ) * h_LoS m +
    (Real.sqrt (1 / (χ + 1)) : ℂ) * h_NLoS m)

end

end

end Papers.arxiv_2609_21723
