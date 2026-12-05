module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28913.Defs
public import Papers.arxiv_2606_28913.Identifiability
public import Papers.arxiv_2606_28913.MatrixAlgebra

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Deterministic Lyapunov Energy Recursion, Curvature Bounds, and Precision Unrolling

This module formalizes the deterministic core of Section 3 of arXiv:2606.28913 under standard Lean
axioms:
1. The quadratic Lyapunov energy `lyapunovEnergy` (`V_k = Θ̃_kᵀ 𝒫_k⁻¹ Θ̃_k`) and prediction error
   functional `predErrorTerm` (`E_k = ∑_i ⟪φ_{k,i}, θ̃_{k,i}⟫^2`), together with the one-step
   Lyapunov energy inequality (`\eqref{eq:Vk-next}`–`\eqref{eq:V-expansion}`).
2. The mean-value-theorem curvature bound on the nonlinear cdf mismatch `gammaBias`
   (`\eqref{eq:Gamma-lb-B}`) and the deterministic telescoping Lyapunov–log-determinant bound
   (`\eqref{eq:master-sum-B}` and `\eqref{eq:logdet-bound-B}`).
3. The accumulated network regret identity `regretCumul = ∑_{k=0}^t E_k`.
4. The unrolled node precision recursion `(P_{t+1,i})⁻¹`, the uniform positive lower bound on
   powers `(A^d)_{ij} ≥ aUnder > 0` for `d ≥ max D(G) 1` when `A` has positive diagonal self-loops
   and `G` is connected (along with an explicit `n = 2` bipartite counterexample when self-loops
   vanish), and the deterministic eigenvalue bound for Theorem 3.3 (`\ref{thm:param-rate}`).
-/

namespace Papers.arxiv_2606_28913

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix MatrixOrder InnerProductSpace

public section

/-! ### Lyapunov Energy and One-Step Expansion Terms -/

/-- Quadratic Lyapunov energy `V_k(ω) = Θ̃_k(ω)ᵀ 𝒫_k(ω)⁻¹ Θ̃_k(ω)`. -/
@[expose] noncomputable def lyapunovEnergy {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  dotProduct (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp
    ((blockP comm tp paramSet plant F fMin st0 ω k)⁻¹ *ᵥ
      (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp)

/-- Definitional unfolding of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    lyapunovEnergy comm tp paramSet plant F fMin st0 ω k =
      dotProduct (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp
        ((blockP comm tp paramSet plant F fMin st0 ω k)⁻¹ *ᵥ
          (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp) :=
  rfl

/-- Network prediction-error quadratic sum `E_k(ω) = ∑_{i=1}^n ⟪φ_{k,i}(ω), θ̃_{k,i}(ω)⟫^2`. -/
@[expose] noncomputable def predErrorTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n,
    (inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i)) ^ 2

/-- Definitional unfolding of `predErrorTerm`. -/
theorem predErrorTerm_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    predErrorTerm comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        (inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i)) ^ 2 :=
  rfl

/-- Quadratic nonlinear-bias term `Γ_kᵀ (B^2 a_k) Φ_kᵀ 𝒫_k Φ_k Γ_k` in the Lyapunov expansion. -/
@[expose] noncomputable def quadGammaTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n,
    (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
      dotProduct (plant.φ k i ω).ofLp
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
      (gammaBias comm tp paramSet plant F fMin st0 ω k i) ^ 2

/-- Definitional unfolding of `quadGammaTerm`. -/
theorem quadGammaTerm_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    quadGammaTerm comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
          (gammaBias comm tp paramSet plant F fMin st0 ω k i) ^ 2 :=
  rfl

/-- Quadratic observation-noise term `Ξ_{k+1}ᵀ (B^2 a_k) Φ_kᵀ 𝒫_k Φ_k Ξ_{k+1}`. -/
@[expose] noncomputable def quadXiTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n,
    (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
      dotProduct (plant.φ k i ω).ofLp
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
      (epsNoise tp plant F ω k i) ^ 2

/-- Definitional unfolding of `quadXiTerm`. -/
theorem quadXiTerm_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    quadXiTerm comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
          (epsNoise tp plant F ω k i) ^ 2 :=
  rfl

/-- Martingale-difference cross term `Θ̃_kᵀ (B ⊗ I_p) Φ_k Ξ_{k+1}`. -/
@[expose] noncomputable def martThetaTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n,
    betaNode tp fMin i *
      inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i) *
      epsNoise tp plant F ω k i

/-- Definitional unfolding of `martThetaTerm`. -/
theorem martThetaTerm_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    martThetaTerm comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        betaNode tp fMin i *
          inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i) *
          epsNoise tp plant F ω k i :=
  rfl

/-- Martingale-difference cross term `Γ_kᵀ (B^2 a_k) Φ_kᵀ 𝒫_k Φ_k Ξ_{k+1}`. -/
@[expose] noncomputable def martGammaTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  ∑ i : Fin n,
    (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
      dotProduct (plant.φ k i ω).ofLp
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
      gammaBias comm tp paramSet plant F fMin st0 ω k i *
      epsNoise tp plant F ω k i

/-- Definitional unfolding of `martGammaTerm`. -/
theorem martGammaTerm_def {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    martGammaTerm comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
          gammaBias comm tp paramSet plant F fMin st0 ω k i *
          epsNoise tp plant F ω k i :=
  rfl

/-! ### Private Matrix and Quadratic-Form Helpers -/

private lemma posDef_isSymm {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    P.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq

private lemma posDef_dotProduct_nonneg {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (v : Fin p → ℝ) :
    0 ≤ dotProduct v (P *ᵥ v) := by
  simpa only [RCLike.re_to_real, star_trivial] using hP.posSemidef.re_dotProduct_nonneg v

private lemma weightedNormSq_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Optimization.weightedNormSq M x = dotProduct x.ofLp (M *ᵥ x.ofLp) := by
  rw [Optimization.weightedNormSq_def, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma weightedInner_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    Optimization.weightedInner M x y = dotProduct x.ofLp (M *ᵥ y.ofLp) := by
  rw [Optimization.weightedInner_def, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dotProduct_vecMulVec_self {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    dotProduct v.ofLp (Matrix.vecMulVec u.ofLp u.ofLp *ᵥ v.ofLp) = (inner ℝ u v) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply]
  have hfactor : ∀ r : Fin p,
      v.ofLp r * (∑ c : Fin p, u.ofLp r * u.ofLp c * v.ofLp c) =
        (v.ofLp r * u.ofLp r) * (∑ c : Fin p, v.ofLp c * u.ofLp c) := by
    intro r
    have hpull : (∑ c : Fin p, u.ofLp r * u.ofLp c * v.ofLp c) =
        u.ofLp r * ∑ c : Fin p, v.ofLp c * u.ofLp c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpull]; ring
  simp only [hfactor, ← Finset.sum_mul, sq]

private lemma blockDiagSquare_inv {n p : ℕ} {M : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ i : Fin n, IsUnit (M i)) :
    (blockDiagSquare M)⁻¹ = blockDiagSquare fun i ↦ (M i)⁻¹ := by
  have hmul : blockDiagSquare M * blockDiagSquare (fun i ↦ (M i)⁻¹) = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagSquare_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      have hrow : (∑ l : Fin n, ∑ m : Fin p,
          (if i = l then M i r m else 0) * (if l = i then (M l)⁻¹ m c else 0)) =
          (M i * (M i)⁻¹) r c := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.mul_apply]
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hrow, Matrix.mul_nonsing_inv (M i) ((Matrix.isUnit_iff_isUnit_det (M i)).mp (hM i)),
        Matrix.one_apply]
      simp
    · have hzero : (∑ l : Fin n, ∑ m : Fin p,
          (if i = l then M i r m else 0) * (if l = j then (M l)⁻¹ m c else 0)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hil : i = l
        · subst hil; simp [hij]
        · simp [hil]
      rw [hzero]; simp [hij]
  exact Matrix.inv_eq_right_inv hmul

private lemma blockDiagSquare_mulVec {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (v : Fin n × Fin p → ℝ) (i : Fin n) (r : Fin p) :
    (blockDiagSquare M *ᵥ v) (i, r) = (M i *ᵥ fun c ↦ v (i, c)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagSquare_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma blockCommA_isSymm {n : ℕ} (comm : CommunicationGraph n) (p : ℕ) :
    (blockCommA comm p)ᵀ = blockCommA comm p := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.transpose_apply, blockCommA_apply]
  by_cases hrc : r = c
  · subst hrc; simp [comm.hA_symm.apply]
  · simp [hrc, Ne.symm hrc]

private lemma weightedNormSq_blockDiagSquare_stackedVec {n p : ℕ}
    (M : Fin n → Matrix (Fin p) (Fin p) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    Optimization.weightedNormSq (blockDiagSquare M) (stackedVec x) =
      ∑ i : Fin n, Optimization.weightedNormSq (M i) (x i) := by
  simp only [weightedNormSq_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [blockDiagSquare_mulVec]
  rfl

private lemma lyapunovEnergy_eq_sum_weightedNormSq {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    lyapunovEnergy comm tp paramSet plant F fMin st0 ω k =
      ∑ i : Fin n,
        Optimization.weightedNormSq (matP comm tp paramSet plant F fMin st0 ω k i)⁻¹
          (thetaErr comm tp paramSet plant F fMin st0 ω k i) := by
  have hP_unit : ∀ i : Fin n, IsUnit (matP comm tp paramSet plant F fMin st0 ω k i) :=
    fun i ↦ (matP_posDef hP0 ω k i).isUnit
  have hst : stackedThetaErr comm tp paramSet plant F fMin st0 ω k =
      stackedVec fun i : Fin n ↦ thetaErr comm tp paramSet plant F fMin st0 ω k i := by
    ext ⟨i, r⟩; rfl
  rw [lyapunovEnergy_def, ← weightedNormSq_eq_dotProduct, hst, blockP_def,
    blockDiagSquare_inv hP_unit, weightedNormSq_blockDiagSquare_stackedVec]

private lemma matP_succ_inv_eq {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹ =
      ∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ := by
  rw [matP_succ, nextPMat_def]
  have hS_inv :
      (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹)⁻¹.PosDef := by
    rw [← nextPMat_def]
    exact nextPMat_posDef comm.hA_ds
      (fun j ↦ barP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω k j) i
  have hS_det :
      IsUnit (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_nonsing_inv_iff
        (A := ∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹)).mp
        hS_inv.isUnit)
  exact Matrix.nonsing_inv_nonsing_inv _ hS_det

/-! ### One-Step Lyapunov Energy Recursion (`eq:Vk-next` through `eq:V-expansion`) -/

/-- Contraction across the network combination step (`\eqref{eq:Vk-next}`):
`V_{k+1}(ω) ≤ ‖Ψ̃_{k+1}(ω)‖_{P̄_{k+1}(ω)⁻¹}^2`. -/
theorem lyapunovEnergy_succ_le_weightedNormSq_stackedPsiErr {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    lyapunovEnergy comm tp paramSet plant F fMin st0 ω (k + 1) ≤
      Optimization.weightedNormSq (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹
        (stackedPsiErr comm tp paramSet plant F fMin st0 ω k) := by
  set Pnext := blockP comm tp paramSet plant F fMin st0 ω (k + 1)
  set Pbar := blockBarP comm tp paramSet plant F fMin st0 ω k
  set Ablk := blockCommA comm p
  set Ψerr := stackedPsiErr comm tp paramSet plant F fMin st0 ω k
  have hPnext_pd : Pnext.PosDef := blockP_posDef hP0 ω (k + 1)
  have hPbar_pd : Pbar.PosDef := blockBarP_posDef hP0 ω k
  have hPnext_det : IsUnit Pnext.det := (Matrix.isUnit_iff_isUnit_det Pnext).mp hPnext_pd.isUnit
  have hPbar_det : IsUnit Pbar.det := (Matrix.isUnit_iff_isUnit_det Pbar).mp hPbar_pd.isUnit
  have hPnext_sym : Pnextᵀ = Pnext :=
    (posDef_isSymm (blockP_posDef (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := F) (fMin := fMin) hP0 ω (k + 1))).eq
  have hPbar_sym : Pbarᵀ = Pbar :=
    (posDef_isSymm (blockBarP_posDef (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := F) (fMin := fMin) hP0 ω k)).eq
  set v : Fin n × Fin p → ℝ := Ablk *ᵥ (Pbar⁻¹ *ᵥ Ψerr.ofLp)
  have hrec : (stackedThetaErr comm tp paramSet plant F fMin st0 ω (k + 1)).ofLp = Pnext *ᵥ v := by
    rw [stackedThetaErr_succ hP0 ω k]
    simp only [v, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rfl
  have hinv_cancel : Pnext⁻¹ *ᵥ (Pnext *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pnext hPnext_det, Matrix.one_mulVec]
  have hV_eq : lyapunovEnergy comm tp paramSet plant F fMin st0 ω (k + 1) =
      Optimization.weightedNormSq (Ablk * Pnext * Ablk) (Pbar⁻¹.toEuclideanLin Ψerr) := by
    set w : Fin n × Fin p → ℝ := Pbar⁻¹ *ᵥ Ψerr.ofLp
    rw [lyapunovEnergy_def, hrec, hinv_cancel, weightedNormSq_eq_dotProduct]
    change dotProduct (Pnext *ᵥ (Ablk *ᵥ w)) (Ablk *ᵥ w) =
      dotProduct w ((Ablk * Pnext * Ablk) *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      blockCommA_isSymm comm p, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  rw [hV_eq]
  have hloew := Optimization.weightedNormSq_le_of_le
    (blockCommA_mul_blockP_mul_blockCommA_le (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := F) (fMin := fMin) hP0 ω k)
    (Pbar⁻¹.toEuclideanLin Ψerr)
  rw [Optimization.weightedNormSq_inv_mulVec hPbar_det hPbar_sym,
    ← Optimization.weightedNormSq_def Pbar⁻¹ Ψerr] at hloew
  exact hloew

/-- One-step deterministic Lyapunov energy inequality
(`\eqref{eq:Vk-next}`–`\eqref{eq:V-expansion}`):
`V_{k+1} ≤ V_k + β̄^2 E_k + 2 ∑_i β_i ⟪φ_{k,i}, θ̃_{k,i}⟫ γ_{k,i} + quad_Γ + quad_Ξ +`
`2 mart_Θ + 2 mart_Γ`. -/
theorem lyapunovEnergy_succ_le {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hθ : plant.θ ∈ paramSet.Ω) (ω : Ω) (k : ℕ) :
    lyapunovEnergy comm tp paramSet plant F fMin st0 ω (k + 1) ≤
      lyapunovEnergy comm tp paramSet plant F fMin st0 ω k +
        (betaBar tp fMin) ^ 2 * predErrorTerm comm tp paramSet plant F fMin st0 ω k +
        2 * ∑ i : Fin n,
          betaNode tp fMin i *
            inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i) *
            gammaBias comm tp paramSet plant F fMin st0 ω k i +
        quadGammaTerm comm tp paramSet plant F fMin st0 ω k +
        quadXiTerm comm tp paramSet plant F fMin st0 ω k +
        2 * martThetaTerm comm tp paramSet plant F fMin st0 ω k +
        2 * martGammaTerm comm tp paramSet plant F fMin st0 ω k := by
  have hbar_unit : ∀ i : Fin n, IsUnit (barP comm tp paramSet plant F fMin st0 ω k i) :=
    fun i ↦ (barP_posDef hP0 ω k i).isUnit
  have hpsi_stack : stackedPsiErr comm tp paramSet plant F fMin st0 ω k =
      stackedVec fun i : Fin n ↦ psiErr comm tp paramSet plant F fMin st0 ω k i := by
    ext ⟨i, r⟩; rfl
  have hstep1 := lyapunovEnergy_succ_le_weightedNormSq_stackedPsiErr (comm := comm) (tp := tp)
    (paramSet := paramSet) (plant := plant) (F := F) (fMin := fMin) hP0 ω k
  rw [hpsi_stack, blockBarP_def, blockDiagSquare_inv hbar_unit,
    weightedNormSq_blockDiagSquare_stackedVec] at hstep1
  have hnode : ∀ i : Fin n,
      Optimization.weightedNormSq (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹
          (psiErr comm tp paramSet plant F fMin st0 ω k i) ≤
        Optimization.weightedNormSq (matP comm tp paramSet plant F fMin st0 ω k i)⁻¹
            (thetaErr comm tp paramSet plant F fMin st0 ω k i) +
          (betaBar tp fMin) ^ 2 *
            (inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i)) ^ 2 +
          2 * (betaNode tp fMin i *
            inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i) *
            gammaBias comm tp paramSet plant F fMin st0 ω k i) +
          (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
            (gammaBias comm tp paramSet plant F fMin st0 ω k i) ^ 2 +
          (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
            (epsNoise tp plant F ω k i) ^ 2 +
          2 * (betaNode tp fMin i *
            inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant F fMin st0 ω k i) *
            epsNoise tp plant F ω k i) +
          2 * ((betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) *
            gammaBias comm tp paramSet plant F fMin st0 ω k i *
            epsNoise tp plant F ω k i) := by
    intro i
    set Q := (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹
    set θerr := thetaErr comm tp paramSet plant F fMin st0 ω k i
    set g := WithLp.toLp 2
      ((aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i) •
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))
    set γ := gammaBias comm tp paramSet plant F fMin st0 ω k i
    set ε := epsNoise tp plant F ω k i
    have hQ_pd : Q.PosDef := (barP_posDef hP0 ω k i).inv
    have hQ_sym : Qᵀ = Q := (posDef_isSymm hQ_pd).eq
    have hproj := projQ_dist_sq_le paramSet hQ_pd
      (thetaEst comm tp paramSet plant F fMin st0 ω k i +
        (aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i *
          sTildeAt comm tp paramSet plant F fMin st0 ω k i) •
            WithLp.toLp 2 ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))
      hθ
    have hsplit :
        thetaEst comm tp paramSet plant F fMin st0 ω k i +
            (aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i *
              sTildeAt comm tp paramSet plant F fMin st0 ω k i) •
                WithLp.toLp 2
                  ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) -
            plant.θ =
          θerr + (γ • g + ε • g) := by
      ext r
      rw [sTildeAt_eq_gammaBias_add_epsNoise]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
        θerr, thetaErr_def, g, γ, ε]
      ring
    have hQ_g : Q *ᵥ g.ofLp = betaNode tp fMin i • (plant.φ k i ω).ofLp :=
      barP_inv_mul_gain_vec hP0 ω k i
    have hinner_θ_g : Optimization.weightedInner Q θerr g =
        betaNode tp fMin i * inner ℝ (plant.φ k i ω) θerr := by
      rw [weightedInner_eq_dotProduct, hQ_g, dotProduct_smul, smul_eq_mul, real_inner_comm,
        PiLp.inner_apply, dotProduct]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_g : Optimization.weightedNormSq Q g =
        (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) := by
      rw [weightedNormSq_eq_dotProduct]
      change dotProduct
          ((aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i) •
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))
          (Q *ᵥ ((aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i) •
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq]
      exact quad_gain_barP_inv hP0 ω k i
    have hnorm_θ : Optimization.weightedNormSq Q θerr =
        Optimization.weightedNormSq (matP comm tp paramSet plant F fMin st0 ω k i)⁻¹ θerr +
          (betaBar tp fMin) ^ 2 * (inner ℝ (plant.φ k i ω) θerr) ^ 2 := by
      rw [weightedNormSq_eq_dotProduct, weightedNormSq_eq_dotProduct]
      simp only [Q]
      rw [barP_inv_eq hP0 ω k i, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, betaNode_sq, dotProduct_vecMulVec_self]
    have hexp : Optimization.weightedNormSq Q (θerr + (γ • g + ε • g)) =
        Optimization.weightedNormSq Q θerr +
          2 * γ * Optimization.weightedInner Q θerr g +
          2 * ε * Optimization.weightedInner Q θerr g +
          γ ^ 2 * Optimization.weightedNormSq Q g +
          ε ^ 2 * Optimization.weightedNormSq Q g +
          2 * γ * ε * Optimization.weightedNormSq Q g := by
      rw [Optimization.weightedNormSq_add_eq hQ_sym, Optimization.weightedInner_add_right,
        Optimization.weightedInner_smul_right, Optimization.weightedInner_smul_right,
        Optimization.weightedNormSq_add_eq hQ_sym, Optimization.weightedNormSq_smul,
        Optimization.weightedNormSq_smul, Optimization.weightedInner_smul_left,
        Optimization.weightedInner_smul_right, ← Optimization.weightedNormSq_eq_weightedInner]
      ring
    calc
      Optimization.weightedNormSq Q (psiErr comm tp paramSet plant F fMin st0 ω k i)
          ≤ Optimization.weightedNormSq Q (θerr + (γ • g + ε • g)) := by
            rw [← hsplit]; exact hproj
      _ = _ := by
            rw [hexp, hnorm_θ, hinner_θ_g, hnorm_g]
            ring
  calc
    lyapunovEnergy comm tp paramSet plant F fMin st0 ω (k + 1)
        ≤ ∑ i : Fin n,
            Optimization.weightedNormSq (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹
              (psiErr comm tp paramSet plant F fMin st0 ω k i) := hstep1
    _ ≤ _ := by
          refine (Finset.sum_le_sum fun i _ ↦ hnode i).trans_eq ?_
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            lyapunovEnergy_eq_sum_weightedNormSq hP0 ω k, predErrorTerm_def, quadGammaTerm_def,
            quadXiTerm_def, martThetaTerm_def, martGammaTerm_def]

/-! ### Mean-Value-Theorem Curvature Bound and Telescoping Sum -/

/-- Uniform unit bound `|γ_{k,i}(ω)| ≤ 1` on the nonlinear cdf mismatch term. -/
theorem abs_gammaBias_le_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) (i : Fin n) :
    |gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i| ≤ 1 := by
  rw [gammaBias_def, abs_mul]
  obtain ⟨hp0, hp1⟩ := tp.hp i
  obtain ⟨hq0, hq1⟩ := tp.hq i
  obtain ⟨hF1_0, hF1_1⟩ := assump.hF_range k i ω
    (plant.C - inner ℝ (plant.φ k i ω)
      (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i))
  obtain ⟨hF2_0, hF2_1⟩ := assump.hF_range k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)
  have h1 : |1 - (tp.p i + tp.q i)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω)
      (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)) -
    assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (1 - (tp.p i + tp.q i)),
    abs_nonneg (assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω)
      (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)) -
    assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ))]

/-- Nodewise mean-value-theorem curvature inequality on `gammaBias`:
`β_i ⟪φ_{k,i}, θ̃_{k,i}⟫ γ_{k,i} ≤ -β̄^2 ⟪φ_{k,i}, θ̃_{k,i}⟫^2`. -/
theorem betaNode_mul_inner_mul_gammaBias_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} {ω : Ω} {k : ℕ} {i : Fin n}
    (hθ_est : ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ)
    (hφ : ‖plant.φ k i ω‖ ≤ assump.M) :
    betaNode tp assump.fMin i *
        inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i) *
        gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i ≤
      -((betaBar tp assump.fMin) ^ 2 *
        (inner ℝ (plant.φ k i ω)
          (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ^ 2) := by
  set x₁ := plant.C -
    inner ℝ (plant.φ k i ω) (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)
  set x₂ := plant.C - inner ℝ (plant.φ k i ω) plant.θ
  set z := inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)
  have hx_sub : x₁ - x₂ = -z := by
    simp only [x₁, x₂, z, thetaErr_def, inner_sub_right]
    ring
  have hx₁_mem :
      x₁ ∈ Set.Icc (plant.C - assump.Lθ * assump.M) (plant.C + assump.Lθ * assump.M) := by
    have hcs : |inner ℝ (plant.φ k i ω)
        (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)| ≤
        assump.Lθ * assump.M := by
      calc
        |inner ℝ (plant.φ k i ω)
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)|
            ≤ ‖plant.φ k i ω‖ *
                ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ assump.M * assump.Lθ :=
              mul_le_mul hφ hθ_est (norm_nonneg _) assump.hM_pos.le
        _ = assump.Lθ * assump.M := mul_comm _ _
    rw [Set.mem_Icc]
    have habs := abs_le.mp hcs
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  have hx₂_mem :
      x₂ ∈ Set.Icc (plant.C - assump.Lθ * assump.M) (plant.C + assump.Lθ * assump.M) := by
    have hθ_norm : ‖plant.θ‖ ≤ assump.Lθ :=
      (paramSet.hL_bound plant.θ assump.hθ_mem).trans assump.hL_le
    have hcs : |inner ℝ (plant.φ k i ω) plant.θ| ≤ assump.Lθ * assump.M := by
      calc
        |inner ℝ (plant.φ k i ω) plant.θ| ≤ ‖plant.φ k i ω‖ * ‖plant.θ‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ assump.M * assump.Lθ := mul_le_mul hφ hθ_norm (norm_nonneg _) assump.hM_pos.le
        _ = assump.Lθ * assump.M := mul_comm _ _
    rw [Set.mem_Icc]
    have habs := abs_le.mp hcs
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  have hmvt : ∃ ξ ∈ Set.Icc (plant.C - assump.Lθ * assump.M) (plant.C + assump.Lθ * assump.M),
      assump.F k i ω x₁ - assump.F k i ω x₂ = -(assump.f k i ω ξ * z) := by
    rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · have hcont : ContinuousOn (assump.F k i ω) (Set.Icc x₁ x₂) :=
        fun x _ ↦ (assump.hF_deriv k i ω x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (assump.F k i ω) (assump.f k i ω) hlt
        hcont (fun x _ ↦ assump.hF_deriv k i ω x)
      refine ⟨ξ, ⟨le_trans hx₁_mem.1 hξ.1.le, le_trans hξ.2.le hx₂_mem.2⟩, ?_⟩
      have h21 : x₂ - x₁ = z := by linarith
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne'), h21] at hslope
      linarith
    · refine ⟨x₁, hx₁_mem, ?_⟩
      have hz0 : z = 0 := by linarith
      rw [heq, hz0]
      ring
    · have hcont : ContinuousOn (assump.F k i ω) (Set.Icc x₂ x₁) :=
        fun x _ ↦ (assump.hF_deriv k i ω x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (assump.F k i ω) (assump.f k i ω) hgt
        hcont (fun x _ ↦ assump.hF_deriv k i ω x)
      refine ⟨ξ, ⟨le_trans hx₂_mem.1 hξ.1.le, le_trans hξ.2.le hx₁_mem.2⟩, ?_⟩
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne'), hx_sub] at hslope
      linarith
  obtain ⟨ξ, hξ_mem, hF_diff⟩ := hmvt
  have hf_ge : assump.fMin ≤ assump.f k i ω ξ := assump.hf_lower k i ω ξ hξ_mem
  have hβ_pos : 0 ≤ betaBar tp assump.fMin := (betaBar_pos tp assump.hfMin_pos).le
  have hβ_le : betaBar tp assump.fMin ≤ |1 - (tp.p i + tp.q i)| * assump.fMin := by
    rw [betaBar_def]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hcoeff_ge :
      (betaBar tp assump.fMin) ^ 2 ≤
        betaBar tp assump.fMin * (|1 - (tp.p i + tp.q i)| * assump.f k i ω ξ) := by
    have h1 : |1 - (tp.p i + tp.q i)| * assump.fMin ≤ |1 - (tp.p i + tp.q i)| * assump.f k i ω ξ :=
      mul_le_mul_of_nonneg_left hf_ge (abs_nonneg _)
    nlinarith
  have hprod :
      betaNode tp assump.fMin i * z *
          gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i =
        -(betaBar tp assump.fMin * (|1 - (tp.p i + tp.q i)| * assump.f k i ω ξ) * z ^ 2) := by
    rw [gammaBias_def]
    change betaNode tp assump.fMin i * z *
        ((1 - (tp.p i + tp.q i)) * (assump.F k i ω x₁ - assump.F k i ω x₂)) = _
    rw [hF_diff]
    have hsign := betaNode_mul_one_sub_add tp assump.fMin i
    calc
      betaNode tp assump.fMin i * z * ((1 - (tp.p i + tp.q i)) * -(assump.f k i ω ξ * z))
          = -((betaNode tp assump.fMin i * (1 - (tp.p i + tp.q i))) *
              assump.f k i ω ξ * z ^ 2) := by
            ring
      _ = -(betaBar tp assump.fMin * (|1 - (tp.p i + tp.q i)| * assump.f k i ω ξ) * z ^ 2) := by
            rw [hsign]; ring
  rw [hprod]
  nlinarith [sq_nonneg z]

/-- Network-summed mean-value-theorem curvature inequality (`\eqref{eq:Gamma-lb-B}`):
`2 ∑_{i=1}^n β_i ⟪φ_{k,i}, θ̃_{k,i}⟫ γ_{k,i} ≤ -2 β̄^2 E_k`. -/
theorem beta_mul_gammaBias_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} {ω : Ω} {k : ℕ}
    (hθ_est : ∀ i : Fin n,
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ)
    (hφ : ∀ i : Fin n, ‖plant.φ k i ω‖ ≤ assump.M) :
    2 * ∑ i : Fin n,
        betaNode tp assump.fMin i *
          inner ℝ (plant.φ k i ω) (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i) *
          gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i ≤
      -2 * (betaBar tp assump.fMin) ^ 2 *
        predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k := by
  have hsum :
      ∑ i : Fin n,
          betaNode tp assump.fMin i *
            inner ℝ (plant.φ k i ω)
              (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i) *
            gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i ≤
        ∑ i : Fin n,
          -((betaBar tp assump.fMin) ^ 2 *
            (inner ℝ (plant.φ k i ω)
              (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦
      betaNode_mul_inner_mul_gammaBias_le assump (hθ_est i) (hφ i)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← predErrorTerm_def] at hsum
  linarith

/-- Deterministic telescoping Lyapunov–log-determinant inequality (`\eqref{eq:master-sum-B}` and
`\eqref{eq:logdet-bound-B}`): for all `t : ℕ`,
`V_{t+1} + β̄^2 ∑_{k=0}^t E_k ≤ 2 n β̄^2 (β̄⁻² (log |𝒫_{t+1}⁻¹| - log |𝒫_0⁻¹|)) +`
`2 ∑_{k=0}^t mart_Θ(k) + 2 ∑_{k=0}^t mart_Γ(k) + V_0`. -/
theorem lyapunov_telescoping_bound
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (t : ℕ)
    (hθ_bound : ∀ k ∈ Finset.range (t + 1), ∀ i : Fin n,
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ)
    (hφ_bound : ∀ k ∈ Finset.range (t + 1), ∀ i : Fin n, ‖plant.φ k i ω‖ ≤ assump.M) :
    lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) +
        (betaBar tp assump.fMin) ^ 2 *
          ∑ k ∈ Finset.range (t + 1),
            predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
      2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
          ((betaBar tp assump.fMin)⁻¹ ^ 2 *
            (Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
              Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) +
        2 * ∑ k ∈ Finset.range (t + 1),
          martThetaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
        2 * ∑ k ∈ Finset.range (t + 1),
          martGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
        lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω 0 := by
  have hstep : ∀ k ∈ Finset.range (t + 1),
      (lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) -
          lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω k) +
          (betaBar tp assump.fMin) ^ 2 *
            predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        quadGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
          quadXiTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
          2 * martThetaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
          2 * martGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k := by
    intro k hk
    have h1 := lyapunovEnergy_succ_le (comm := comm) (tp := tp) (F := assump.F)
      (fMin := assump.fMin) hP0 assump.hθ_mem ω k
    have h2 := beta_mul_gammaBias_le assump (hθ_bound k hk) (hφ_bound k hk)
    linarith
  have hsum_steps := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_steps
  rw [Finset.sum_range_sub
    (fun k ↦ lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω k) (t + 1)]
    at hsum_steps
  have hquad_step : ∀ k : ℕ,
      quadGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
          quadXiTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
          (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
            dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                  (plant.φ k i ω).ofLp) /
              (1 + (betaNode tp assump.fMin i) ^ 2 *
                dotProduct (plant.φ k i ω).ofLp
                  ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                    (plant.φ k i ω).ofLp))) := by
    intro k
    set supVal := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      dotProduct (plant.φ k i ω).ofLp
          ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
            (plant.φ k i ω).ofLp) /
        (1 + (betaNode tp assump.fMin i) ^ 2 *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
              (plant.φ k i ω).ofLp))
    have hnode_q : ∀ i : Fin n,
        (betaNode tp assump.fMin i) ^ 2 *
            aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                (plant.φ k i ω).ofLp) ≤
          (betaBar tp assump.fMin) ^ 2 * supVal := by
      intro i
      rw [betaNode_sq, aGainAt_def, aGain_def, mul_assoc, inv_mul_eq_div]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact Finset.le_sup'
        (fun j : Fin n ↦
          dotProduct (plant.φ k j ω).ofLp
              ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                (plant.φ k j ω).ofLp) /
            (1 + (betaNode tp assump.fMin j) ^ 2 *
              dotProduct (plant.φ k j ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                  (plant.φ k j ω).ofLp)))
        (Finset.mem_univ i)
    have hcoeff_nn : ∀ i : Fin n,
        0 ≤ (betaNode tp assump.fMin i) ^ 2 *
          aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
              (plant.φ k i ω).ofLp) := by
      intro i
      exact mul_nonneg
        (mul_nonneg (sq_nonneg _) (aGain_pos _ (matP_posDef hP0 ω k i) _).le)
        (posDef_dotProduct_nonneg (matP_posDef hP0 ω k i) (plant.φ k i ω).ofLp)
    have hγ_le : quadGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        (n : ℝ) * ((betaBar tp assump.fMin) ^ 2 * supVal) := by
      rw [quadGammaTerm_def]
      calc
        ∑ i : Fin n,
            (betaNode tp assump.fMin i) ^ 2 *
              aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
              dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                  (plant.φ k i ω).ofLp) *
              (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) ^ 2
            ≤ ∑ i : Fin n,
                (betaNode tp assump.fMin i) ^ 2 *
                  aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
                  dotProduct (plant.φ k i ω).ofLp
                    ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                      (plant.φ k i ω).ofLp) * 1 := by
              refine Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left ?_ (hcoeff_nn i)
              have habs := abs_gammaBias_le_one assump st0 ω k i
              rw [← sq_abs]
              nlinarith [abs_nonneg
                (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i)]
        _ ≤ ∑ _i : Fin n, ((betaBar tp assump.fMin) ^ 2 * supVal) := by
              simp only [mul_one]
              exact Finset.sum_le_sum fun i _ ↦ hnode_q i
        _ = (n : ℝ) * ((betaBar tp assump.fMin) ^ 2 * supVal) := by simp
    have hε_le : quadXiTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        (n : ℝ) * ((betaBar tp assump.fMin) ^ 2 * supVal) := by
      rw [quadXiTerm_def]
      calc
        ∑ i : Fin n,
            (betaNode tp assump.fMin i) ^ 2 *
              aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
              dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                  (plant.φ k i ω).ofLp) *
              (epsNoise tp plant assump.F ω k i) ^ 2
            ≤ ∑ i : Fin n,
                (betaNode tp assump.fMin i) ^ 2 *
                  aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
                  dotProduct (plant.φ k i ω).ofLp
                    ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                      (plant.φ k i ω).ofLp) * 1 := by
              refine Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left ?_ (hcoeff_nn i)
              have habs := abs_epsNoise_le_one assump k i ω
              rw [← sq_abs]
              nlinarith [abs_nonneg (epsNoise tp plant assump.F ω k i)]
        _ ≤ ∑ _i : Fin n, ((betaBar tp assump.fMin) ^ 2 * supVal) := by
              simp only [mul_one]
              exact Finset.sum_le_sum fun i _ ↦ hnode_q i
        _ = (n : ℝ) * ((betaBar tp assump.fMin) ^ 2 * supVal) := by simp
    linarith
  have hlogdet := sum_max_gain_quad_le_log_det (comm := comm) (tp := tp) (paramSet := paramSet)
    (plant := plant) (F := assump.F) assump.hfMin_pos hP0 ω t
  have hquad_sum :
      (∑ k ∈ Finset.range (t + 1),
          quadGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k) +
        ∑ k ∈ Finset.range (t + 1),
          quadXiTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
      2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
        ((betaBar tp assump.fMin)⁻¹ ^ 2 *
          (Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ k ∈ Finset.range (t + 1),
          (quadGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k +
            quadXiTerm comm tp paramSet plant assump.F assump.fMin st0 ω k)
          ≤ ∑ k ∈ Finset.range (t + 1),
              2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
                (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
                  dotProduct (plant.φ k i ω).ofLp
                      ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                        (plant.φ k i ω).ofLp) /
                    (1 + (betaNode tp assump.fMin i) ^ 2 *
                      dotProduct (plant.φ k i ω).ofLp
                        ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                          (plant.φ k i ω).ofLp))) :=
            Finset.sum_le_sum fun k _ ↦ hquad_step k
      _ = 2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ∑ k ∈ Finset.range (t + 1),
              (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
                dotProduct (plant.φ k i ω).ofLp
                    ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                      (plant.φ k i ω).ofLp) /
                  (1 + (betaNode tp assump.fMin i) ^ 2 *
                    dotProduct (plant.φ k i ω).ofLp
                      ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                        (plant.φ k i ω).ofLp))) := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ((betaBar tp assump.fMin)⁻¹ ^ 2 *
              (Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
                Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) :=
            mul_le_mul_of_nonneg_left hlogdet (by positivity)
  linarith

/-! ### Accumulated Regret Identity -/

/-- Accumulated network prediction regret identity (`ifacconf.tex:999–1002`):
`∑_{i=1}^n ∑_{k=0}^t R_{k,i} = ∑_{k=0}^t E_k`. -/
theorem regretCumul_eq_sum_predErrorTerm {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (t : ℕ) :
    regretCumul comm tp paramSet plant F fMin st0 ω t =
      ∑ k ∈ Finset.range (t + 1),
        predErrorTerm comm tp paramSet plant F fMin st0 ω k := by
  rw [regretCumul_def, Finset.sum_comm]
  rfl

/-! ### Precision Unrolling, Primitive Mixing Lower Bound, and Parameter Eigenvalue Bound -/

/-- Unrolled node precision matrix identity (`ifacconf.tex:1053–1056`):
`(P_{t+1,i})⁻¹ = ∑_{j=1}^n (A^{t+1})_{ij} P_{0,j}⁻¹ +`
`∑_{j=1}^n ∑_{k=0}^t (A^{t-k+1})_{ij} β_j^2 φ_{k,j} φ_{k,j}ᵀ`. -/
theorem matP_inv_unroll {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (t : ℕ) (i : Fin n) :
    (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹ =
      (∑ j : Fin n, (comm.A ^ (t + 1)) i j • (st0.P j)⁻¹) +
        ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1),
          ((comm.A ^ (t - k + 1)) i j * (betaNode tp fMin j) ^ 2) •
            Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp := by
  induction t generalizing i with
  | zero =>
    rw [matP_succ_inv_eq hP0 ω 0 i]
    simp only [barP_inv_eq hP0 ω 0, matP_zero, smul_add, Finset.sum_add_distrib, zero_add,
      pow_one, Finset.range_one, Finset.sum_singleton, tsub_self, smul_smul]
  | succ t ih =>
    rw [matP_succ_inv_eq hP0 ω (t + 1) i]
    simp_rw [barP_inv_eq hP0 ω (t + 1), ih, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul]
    rw [add_assoc]
    congr 1
    · conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, pow_succ' comm.A (t + 1), Matrix.mul_apply]
    · have hhist :
          (∑ l : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1),
              (comm.A i l * ((comm.A ^ (t - k + 1)) l j * (betaNode tp fMin j) ^ 2)) •
                Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp) =
            ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1),
              ((comm.A ^ (t + 1 - k + 1)) i j * (betaNode tp fMin j) ^ 2) •
                Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : t + 1 - k + 1 = (t - k + 1) + 1 := by omega
        rw [hexp, pow_succ' comm.A (t - k + 1), Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hhist, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_rhs => rw [Finset.sum_range_succ]
      simp

private lemma mat_pow_nonneg_of_comm {n : ℕ} (comm : CommunicationGraph n) (d : ℕ) (i j : Fin n) :
    0 ≤ (comm.A ^ d) i j :=
  nonneg_of_mem_doublyStochastic (pow_mem comm.hA_ds d)

private lemma mat_pow_add_pos_of_pos {n : ℕ} (comm : CommunicationGraph n) {a b : ℕ}
    {u w v : Fin n} (ha : 0 < (comm.A ^ a) u w) (hb : 0 < (comm.A ^ b) w v) :
    0 < (comm.A ^ (a + b)) u v := by
  rw [pow_add, Matrix.mul_apply]
  have hterm : (comm.A ^ a) u w * (comm.A ^ b) w v ≤
      ∑ x : Fin n, (comm.A ^ a) u x * (comm.A ^ b) x v :=
    Finset.single_le_sum (fun x _ ↦ mul_nonneg (mat_pow_nonneg_of_comm comm a u x)
      (mat_pow_nonneg_of_comm comm b x v)) (Finset.mem_univ w)
  exact lt_of_lt_of_le (mul_pos ha hb) hterm

private lemma mat_pow_walk_length_pos {n : ℕ} (comm : CommunicationGraph n) {u v : Fin n}
    (p : comm.G.Walk u v) :
    0 < (comm.A ^ p.length) u v := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hadj_pos : 0 < (comm.A ^ 1) u w := by
      rw [pow_one]
      exact (comm.hA_adj u w).mpr (Or.inl hadj)
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact mat_pow_add_pos_of_pos comm hadj_pos ih

private lemma mat_pow_add_selfLoop_pos {n : ℕ} (comm : CommunicationGraph n) {a : ℕ}
    {i j : Fin n} (ha : 0 < (comm.A ^ a) i j) (r : ℕ) :
    0 < (comm.A ^ (a + r)) i j := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have hdiag : 0 < (comm.A ^ 1) j j := by
      rw [pow_one]
      exact (comm.hA_adj j j).mpr (Or.inr rfl)
    rw [← Nat.add_assoc]
    exact mat_pow_add_pos_of_pos comm ih hdiag

/-- Uniform positive lower bound on powers of a connected doubly stochastic matrix with positive
diagonal self-loops: with `m₀ := max (graphDiameter comm.G) 1`, `(A^d)_{ij} > 0` for all `d ≥ m₀`,
and there exists `aUnder > 0` with `aUnder ≤ (A^d)_{ij}` for all `d ≥ m₀` and `i, j : Fin n`. -/
theorem exists_pos_lower_bound_mat_pow {n : ℕ} [NeZero n] (comm : CommunicationGraph n) :
    let m₀ := max (graphDiameter comm.G) 1
    (∀ d ≥ m₀, ∀ i j : Fin n, 0 < (comm.A ^ d) i j) ∧
      ∃ aUnder : ℝ, 0 < aUnder ∧ ∀ d ≥ m₀, ∀ i j : Fin n, aUnder ≤ (comm.A ^ d) i j := by
  intro m₀
  have hpos : ∀ d ≥ m₀, ∀ i j : Fin n, 0 < (comm.A ^ d) i j := by
    intro d hd i j
    obtain ⟨p, hp⟩ := comm.hG_conn.exists_walk_length_eq_dist i j
    have hdist_le : p.length ≤ d := by
      have hdiam : comm.G.dist i j ≤ graphDiameter comm.G :=
        Finset.le_sup (f := fun q : Fin n × Fin n ↦ comm.G.dist q.1 q.2) (Finset.mem_univ (i, j))
      have hm₀_ge : graphDiameter comm.G ≤ m₀ := le_max_left _ _
      omega
    have hwalk := mat_pow_walk_length_pos comm p
    have hd_eq : d = p.length + (d - p.length) := (Nat.add_sub_of_le hdist_le).symm
    rw [hd_eq]
    exact mat_pow_add_selfLoop_pos comm hwalk (d - p.length)
  refine ⟨hpos, ?_⟩
  let aUnder : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun q : Fin n × Fin n ↦ (comm.A ^ m₀) q.1 q.2
  have ha_pos : 0 < aUnder := by
    rw [Finset.lt_inf'_iff]
    intro q _
    exact hpos m₀ le_rfl q.1 q.2
  refine ⟨aUnder, ha_pos, fun d hd i j ↦ ?_⟩
  have hd_eq : d = m₀ + (d - m₀) := (Nat.add_sub_of_le hd).symm
  rw [hd_eq, pow_add, Matrix.mul_apply]
  have hr_ds := pow_mem comm.hA_ds (d - m₀)
  calc
    aUnder = aUnder * ∑ l : Fin n, (comm.A ^ (d - m₀)) l j := by
          rw [sum_col_of_mem_doublyStochastic hr_ds j, mul_one]
    _ = ∑ l : Fin n, aUnder * (comm.A ^ (d - m₀)) l j := Finset.mul_sum _ _ _
    _ ≤ ∑ l : Fin n, (comm.A ^ m₀) i l * (comm.A ^ (d - m₀)) l j := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_
            (nonneg_of_mem_doublyStochastic hr_ds)
          exact Finset.inf'_le (fun q : Fin n × Fin n ↦ (comm.A ^ m₀) q.1 q.2)
            (Finset.mem_univ (i, l))

/-- Bipartite periodicity counterexample (for `README.md#formalization-notes`): without positive
diagonal self-loops,
`A = !![0, 1; 1, 0]` is symmetric and doubly stochastic on the connected graph `K_2`
(`graphDiameter = 1`), yet `(A ^ (2 * m)) 0 1 = 0` for every `m ≥ 1`. -/
theorem exists_bipartite_zero_even_pow :
    ∃ (G : SimpleGraph (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ),
      A = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] ∧
      A.IsSymm ∧
      A ∈ doublyStochastic ℝ (Fin 2) ∧
      G.Connected ∧
      graphDiameter G = 1 ∧
      ∀ m : ℕ, 1 ≤ m → (A ^ (2 * m)) 0 1 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_ds : A ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [A]
    · fin_cases i <;> norm_num [A, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [A, Fin.sum_univ_two]
  have hdiam : graphDiameter (⊤ : SimpleGraph (Fin 2)) = 1 := by
    rw [graphDiameter_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro p _
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · simp
      · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)).le
      · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)).le
      · simp
    · have h01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
      calc
        1 = (⊤ : SimpleGraph (Fin 2)).dist 0 1 := h01.symm
        _ ≤ Finset.univ.sup fun q : Fin 2 × Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).dist q.1 q.2 :=
              Finset.le_sup (f := fun q : Fin 2 × Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).dist q.1 q.2)
                (Finset.mem_univ (0, 1))
  have hA_sq : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_even : ∀ m : ℕ, A ^ (2 * m) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_add, Nat.mul_one, pow_add, pow_two, ih, hA_sq, mul_one]
  refine ⟨⊤, A, rfl, hA_symm, hA_ds, SimpleGraph.connected_top, hdiam, fun m _ ↦ ?_⟩
  rw [hA_even m]
  simp

private lemma isHermitian_eigenvalues₀_last_congr {p : ℕ} [NeZero p]
    {A B : Matrix (Fin p) (Fin p) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hB.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  subst h
  rfl

private lemma realMinEig_eq_isHermitian_minEigenvalue {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    realMinEig M = (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue := by
  rw [realMinEig_def, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    ← isHermitian_eigenvalues₀_last_congr (symPart_of_isSymm hM) _ _]
  exact congrArg (isHermitian_symPart M).eigenvalues₀ (Fin.ext (by simp))

/-- Deterministic eigenvalue bound for Theorem 3.3 (`\ref{thm:param-rate}`): for
`t + 1 ≥ max (graphDiameter comm.G) 1` and `aUnder > 0` lower-bounding `(A^d)_{ij}` for
`d ≥ max (graphDiameter comm.G) 1`,
`‖Θ̃_{t+1}‖^2 ≤ V_{t+1} / (aUnder * min 1 (β̄^2) * λ_min^{n,t})`. -/
theorem norm_sq_stackedThetaErr_le_div_lambdaMin {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ} (hfMin : 0 < fMin)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (t : ℕ)
    (ht : max (graphDiameter comm.G) 1 ≤ t + 1)
    {aUnder : ℝ} (ha_pos : 0 < aUnder)
    (ha_bound : ∀ d ≥ max (graphDiameter comm.G) 1, ∀ i j : Fin n, aUnder ≤ (comm.A ^ d) i j) :
    ‖stackedThetaErr comm tp paramSet plant F fMin st0 ω (t + 1)‖ ^ 2 ≤
      lyapunovEnergy comm tp paramSet plant F fMin st0 ω (t + 1) /
        (aUnder * min 1 ((betaBar tp fMin) ^ 2) *
          lambdaMinCooperative comm plant st0.P ω t) := by
  let D := graphDiameter comm.G
  let m₀ := max D 1
  let c₀ : ℝ := aUnder * min 1 ((betaBar tp fMin) ^ 2)
  let Mcoop : Matrix (Fin p) (Fin p) ℝ :=
    (∑ j : Fin n, (st0.P j)⁻¹) +
      ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (D - 1)),
        Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp
  have hβ_pos : 0 < betaBar tp fMin := betaBar_pos tp hfMin
  have hc₀_pos : 0 < c₀ := mul_pos ha_pos (lt_min zero_lt_one (sq_pos_of_pos hβ_pos))
  have hM_pd : Mcoop.PosDef := by
    have hP0_sum : (∑ j : Fin n, (st0.P j)⁻¹).PosDef :=
      Matrix.PosDef.finset_sum Finset.univ_nonempty fun j _ ↦ (hP0 j).inv
    have hphi_sum :
        (∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (D - 1)),
          Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp).PosSemidef := by
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun j _ ↦ ?_
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun k _ ↦ ?_
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (plant.φ k j ω).ofLp
    exact hP0_sum.add_posSemidef hphi_sum
  have hM_symm : Mcoop.IsSymm := posDef_isSymm hM_pd
  have heig_eq : lambdaMinCooperative comm plant st0.P ω t =
      (Matrix.isHermitian_iff_isSymm.mpr hM_symm).minEigenvalue := by
    rw [lambdaMinCooperative_def]
    exact realMinEig_eq_isHermitian_minEigenvalue hM_symm
  have heig_pos : 0 < lambdaMinCooperative comm plant st0.P ω t := by
    rw [heig_eq]
    exact hM_pd.minEigenvalue_pos
  have hloew : ∀ i : Fin n,
      c₀ • Mcoop ≤ (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹ := by
    intro i
    dsimp only [Mcoop]
    rw [matP_inv_unroll hP0 ω t i]
    simp only [smul_add, Finset.smul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
    · have hle_a : c₀ ≤ (comm.A ^ (t + 1)) i j :=
        (mul_le_of_le_one_right ha_pos.le (min_le_left _ _)).trans (ha_bound (t + 1) ht i j)
      have hdiff_psd : (((comm.A ^ (t + 1)) i j - c₀) • (st0.P j)⁻¹).PosSemidef :=
        (hP0 j).inv.posSemidef.smul (sub_nonneg.mpr hle_a)
      rw [Matrix.le_iff]
      convert hdiff_psd using 1
      ext r c
      simp
      ring
    · have hsub : Finset.range (t + 1 - (D - 1)) ⊆ Finset.range (t + 1) :=
        Finset.range_mono (by omega)
      have hterm_le : ∀ k ∈ Finset.range (t + 1 - (D - 1)),
          c₀ • Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp ≤
            ((comm.A ^ (t - k + 1)) i j * (betaNode tp fMin j) ^ 2) •
              Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp := by
        intro k hk
        have hk_lt : k < t + 1 - (D - 1) := Finset.mem_range.mp hk
        have hexp_ge : m₀ ≤ t - k + 1 := by
          dsimp only [m₀, D] at ht hk_lt ⊢
          omega
        have hle_a : c₀ ≤ (comm.A ^ (t - k + 1)) i j * (betaNode tp fMin j) ^ 2 := by
          rw [betaNode_sq]
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ha_pos.le).trans
            (mul_le_mul_of_nonneg_right (ha_bound (t - k + 1) hexp_ge i j) (sq_nonneg _))
        have hphi_psd :
            (Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp).PosSemidef := by
          simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (plant.φ k j ω).ofLp
        rw [Matrix.le_iff]
        convert hphi_psd.smul (sub_nonneg.mpr hle_a) using 1
        ext r c
        simp
        ring
      have hrest_nonneg : ∀ k ∈ Finset.range (t + 1), k ∉ Finset.range (t + 1 - (D - 1)) →
          (0 : Matrix (Fin p) (Fin p) ℝ) ≤
            ((comm.A ^ (t - k + 1)) i j * (betaNode tp fMin j) ^ 2) •
              Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp := by
        intro k _ _
        have hphi_psd :
            (Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp).PosSemidef := by
          simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (plant.φ k j ω).ofLp
        rw [Matrix.le_iff, sub_zero]
        exact hphi_psd.smul (mul_nonneg (mat_pow_nonneg_of_comm comm _ i j) (sq_nonneg _))
      exact (Finset.sum_le_sum hterm_le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub hrest_nonneg)
  have hnode_sq : ∀ i : Fin n,
      (c₀ * lambdaMinCooperative comm plant st0.P ω t) *
          ‖thetaErr comm tp paramSet plant F fMin st0 ω (t + 1) i‖ ^ 2 ≤
        Optimization.weightedNormSq (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹
          (thetaErr comm tp paramSet plant F fMin st0 ω (t + 1) i) := by
    intro i
    set θi := thetaErr comm tp paramSet plant F fMin st0 ω (t + 1) i
    have hray : lambdaMinCooperative comm plant st0.P ω t * ‖θi‖ ^ 2 ≤
        Optimization.weightedNormSq Mcoop θi := by
      rw [heig_eq]
      simpa only [RCLike.re_to_real, Optimization.weightedNormSq_def] using
        (Matrix.isHermitian_iff_isSymm.mpr hM_symm).minEigenvalue_mul_norm_sq_le_re_inner θi
    calc
      (c₀ * lambdaMinCooperative comm plant st0.P ω t) * ‖θi‖ ^ 2
          = c₀ * (lambdaMinCooperative comm plant st0.P ω t * ‖θi‖ ^ 2) := by ring
      _ ≤ c₀ * Optimization.weightedNormSq Mcoop θi :=
            mul_le_mul_of_nonneg_left hray hc₀_pos.le
      _ = Optimization.weightedNormSq (c₀ • Mcoop) θi :=
            (Optimization.weightedNormSq_smul_matrix c₀ Mcoop θi).symm
      _ ≤ Optimization.weightedNormSq
            (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹ θi :=
            Optimization.weightedNormSq_le_of_le (hloew i) θi
  have htot :
      (c₀ * lambdaMinCooperative comm plant st0.P ω t) *
          ‖stackedThetaErr comm tp paramSet plant F fMin st0 ω (t + 1)‖ ^ 2 ≤
        lyapunovEnergy comm tp paramSet plant F fMin st0 ω (t + 1) := by
    have hst : stackedThetaErr comm tp paramSet plant F fMin st0 ω (t + 1) =
        stackedVec fun i : Fin n ↦ thetaErr comm tp paramSet plant F fMin st0 ω (t + 1) i := by
      ext ⟨i, r⟩; rfl
    rw [hst, norm_sq_stackedVec, Finset.mul_sum,
      lyapunovEnergy_eq_sum_weightedNormSq hP0 ω (t + 1)]
    exact Finset.sum_le_sum fun i _ ↦ hnode_sq i
  exact (le_div_iff₀ (mul_pos hc₀_pos heig_pos)).mpr (by linarith)

end

end Papers.arxiv_2606_28913
