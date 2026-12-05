module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28385.OperatorTransfer
public import Papers.arxiv_2605_28385.QuasiLieCohomology
public import Papers.arxiv_2605_28385.RealRepAndGOSL
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sliding Mode Control and Cohomological Matching

This module formalizes Sections 3.1–3.4, 4, and 5 (together with the residual absorption of
Section 6.1 and LMI feasibility at `P = I`) of Athmouni, Brahmia, Fajraoui, and Mabrouk
(`arXiv:2605.28385`) under standard Lean axioms:

- **Standing assumptions & residual absorption**: `HasFullColumnRank`, `HasFullRowRank`,
  `IsAlignedGain`, `IsPosDefGain`, `IsHurwitzMat`, `reducedNonlinearTerm`,
  `HasQuadraticResidual`, `effectiveRho`, `norm_reducedNonlinearTerm_sub_le`, and
  `isGOSL_deltaProj_add_reducedNonlinearTerm`.
- **Non-commutative residual**: `opNormPhi`, `opNormPhi_eq_quatSpectralNorm`, `cBplus`,
  `minSingularValuePhi`, `cBplus_eq_one_div_minSingularValuePhi`, `RncB`, `Rmax`, `norm_RncB_le`,
  `norm_G_mulVec_RncB_le` (structural, generic bookkeeping, and conservative regimes),
  `IsConservativeRegime`, and LMI feasibility at `P = 1` (`lmi_simplified_feasible_at_one`,
  `lmi_rigorous_feasible_at_one`).
- **Cohomological Matching Condition (CMC)**: `imEvalCoboundary`, `IsCohomMatched`,
  `mem_range_B_of_isCohomMatched`, `exactFeedforward`, `cohomFeedforward`,
  `B_mulVec_exactFeedforward`, `B_mulVec_cohomFeedforward`, `B_mulVec_RncB`,
  `deltaProj_eq_proj_domega_add_proj_R0`, and `B_mulVec_cohomFeedforward_sub_exactFeedforward`.
- **Sliding surface & finite-time reaching**: `isUnit_G_of_alignment`, `sliding_var_deriv`,
  `sliding_var_deriv_intervalIntegral`, `slidingControlLaw`, `closedLoop_sliding_rhs`,
  `sliding_lyapunov_deriv_le`, `sliding_lyapunov_deriv_le_relaxed`,
  `finite_time_reaching_of_lyapunov_decay`, and the end-to-end reaching theorem
  `sliding_mode_control_reaching`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2605_28385

/-- Definitional bridge between `quatJacobi` and `jacobiator`. -/
@[simp]
theorem quatJacobi_eq_jacobiator {ι : Type*} :
    (quatJacobi : (QuatVec ι → QuatVec ι → QuatVec ι) →
      QuatVec ι → QuatVec ι → QuatVec ι → QuatVec ι) = jacobiator :=
  rfl

/-! ### Section 3.1 & 3.3: Problem Formulation and Standing Assumptions -/

section ProblemFormulation

/-- Full column rank assumption on the input matrix $B \in M_{n \times m}(\mathbb{H})$
(`ass:rank`). -/
def HasFullColumnRank {n m : Type*} [Fintype m] (B : Matrix n m ℍ) : Prop :=
  Function.Injective B.mulVec

theorem hasFullColumnRank_def {n m : Type*} [Fintype m] (B : Matrix n m ℍ) :
    HasFullColumnRank B ↔ Function.Injective B.mulVec :=
  Iff.rfl

/-- Full row rank assumption on the output matrix $C \in M_{m \times n}(\mathbb{H})$
(`ass:output`). -/
def HasFullRowRank {m n : Type*} [Fintype n] (C : Matrix m n ℍ) : Prop :=
  Function.Surjective C.mulVec

theorem hasFullRowRank_def {m n : Type*} [Fintype n] (C : Matrix m n ℍ) :
    HasFullRowRank C ↔ Function.Surjective C.mulVec :=
  Iff.rfl

/-- Alignment condition (`ass:alignment`): $G = C B \in M_m(\mathbb{H})$ satisfies
$\mathrm{Re}(x^* G^* G x) > \alpha \|x\|^2$ for some $\alpha > 0$ and all $x \neq 0$. -/
def IsAlignedGain {m : Type*} [Fintype m] (G : Matrix m m ℍ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x : m → ℍ, x ≠ 0 →
    α * ‖WithLp.toLp 2 x‖ ^ 2 < (star x ⬝ᵥ ((Gᴴ * G) *ᵥ x)).re

theorem isAlignedGain_def {m : Type*} [Fintype m] (G : Matrix m m ℍ) (α : ℝ) :
    IsAlignedGain G α ↔
      0 < α ∧ ∀ x : m → ℍ, x ≠ 0 →
        α * ‖WithLp.toLp 2 x‖ ^ 2 < (star x ⬝ᵥ ((Gᴴ * G) *ᵥ x)).re :=
  Iff.rfl

/-- Positive-definite sliding gain condition (`ass:gain_K`):
$\Phi(K) + \Phi(K)^{\mathsf{T}} \succ 0$. -/
def IsPosDefGain {m : Type*} [Fintype m] (K : Matrix m m ℍ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin 4 × m), v ≠ 0 →
    0 < @inner ℝ _ _ v (WithLp.toLp 2 ((phiMat K + (phiMat K)ᵀ) *ᵥ v.ofLp))

theorem isPosDefGain_def {m : Type*} [Fintype m] (K : Matrix m m ℍ) :
    IsPosDefGain K ↔
      ∀ v : EuclideanSpace ℝ (Fin 4 × m), v ≠ 0 →
        0 < @inner ℝ _ _ v (WithLp.toLp 2 ((phiMat K + (phiMat K)ᵀ) *ᵥ v.ofLp)) :=
  Iff.rfl

/-- Hurwitz condition on the linearized sliding matrix $A_s \in M_n(\mathbb{H})$
(`ass:hurwitz`): $\Phi(A_s) + \Phi(A_s)^{\mathsf{T}} \preceq -2 \alpha_s I$ with $\alpha_s > 0$.
-/
def IsHurwitzMat {n : Type*} [Fintype n] (As : Matrix n n ℍ) (αs : ℝ) : Prop :=
  0 < αs ∧ ∀ v : EuclideanSpace ℝ (Fin 4 × n),
    @inner ℝ _ _ v (WithLp.toLp 2 ((phiMat As + (phiMat As)ᵀ) *ᵥ v.ofLp)) ≤
      -2 * αs * ‖v‖ ^ 2

theorem isHurwitzMat_def {n : Type*} [Fintype n] (As : Matrix n n ℍ) (αs : ℝ) :
    IsHurwitzMat As αs ↔
      0 < αs ∧ ∀ v : EuclideanSpace ℝ (Fin 4 × n),
        @inner ℝ _ _ v (WithLp.toLp 2 ((phiMat As + (phiMat As)ᵀ) *ᵥ v.ofLp)) ≤
          -2 * αs * ‖v‖ ^ 2 :=
  Iff.rfl

private theorem inner_phiMat_add_transpose {k : Type*} [Fintype k]
    (M : Matrix k k ℍ) (s : QuatVec k) :
    @inner ℝ (EuclideanSpace ℝ (Fin 4 × k)) _ (phiVec k s)
        (WithLp.toLp 2 ((phiMat M + (phiMat M)ᵀ) *ᵥ (phiVec k s).ofLp)) =
      2 * quatInner s (WithLp.toLp 2 (M *ᵥ s.ofLp)) := by
  let v := phiVec k s
  have h1 : @inner ℝ (EuclideanSpace ℝ (Fin 4 × k)) _ v
      (WithLp.toLp 2 (phiMat M *ᵥ v.ofLp)) =
      quatInner s (WithLp.toLp 2 (M *ᵥ s.ofLp)) := by
    rw [← phiVec_inner s (WithLp.toLp 2 (M *ᵥ s.ofLp)), phiVec_mulVec M s]
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin 4 × k)) _ v
      (WithLp.toLp 2 ((phiMat M)ᵀ *ᵥ v.ofLp)) =
      quatInner s (WithLp.toLp 2 (M *ᵥ s.ofLp)) := by
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hadd : WithLp.toLp 2 ((phiMat M + (phiMat M)ᵀ) *ᵥ v.ofLp) =
      WithLp.toLp 2 (phiMat M *ᵥ v.ofLp) + WithLp.toLp 2 ((phiMat M)ᵀ *ᵥ v.ofLp) := by
    ext p : 1
    simp [Matrix.add_mulVec]
  rw [hadd, inner_add_right, h1, h2, two_mul]

/-- Dissipativity of the sliding gain `K` under `IsPosDefGain`:
$\langle s, K s \rangle_{\mathbb{R}} \ge 0$ for all $s \in \mathbb{H}^m$. -/
theorem quatInner_mulVec_nonneg_of_isPosDefGain {m : Type*} [Fintype m]
    {K : Matrix m m ℍ} (hK : IsPosDefGain K) (s : QuatVec m) :
    0 ≤ quatInner s (WithLp.toLp 2 (K *ᵥ s.ofLp)) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hv : phiVec m s ≠ 0 := fun h0 ↦ hs ((phiVec m).injective (by simpa using h0))
    have hpos := hK (phiVec m s) hv
    rw [inner_phiMat_add_transpose] at hpos
    linarith

/-- Quadratic Lyapunov decay for a Hurwitz matrix `As`:
$\langle x, A_s x \rangle_{\mathbb{R}} \le -\alpha_s \|x\|^2$ for all $x \in \mathbb{H}^n$. -/
theorem quatInner_mulVec_le_of_isHurwitzMat {n : Type*} [Fintype n]
    {As : Matrix n n ℍ} {αs : ℝ} (hAs : IsHurwitzMat As αs) (x : QuatVec n) :
    quatInner x (WithLp.toLp 2 (As *ᵥ x.ofLp)) ≤ -αs * ‖x‖ ^ 2 := by
  have hle := hAs.2 (phiVec n x)
  rw [inner_phiMat_add_transpose, (phiVec n).norm_map] at hle
  linarith

/-- Reduced nonlinear residual term $r(x) := (A_{\mathrm{nom}}(x) - A_s) x$
(`eq:reduced_dyn`). -/
def reducedNonlinearTerm {n : Type*} [Fintype n]
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ) (x : QuatVec n) : QuatVec n :=
  WithLp.toLp 2 ((Anom x - As) *ᵥ x.ofLp)

theorem reducedNonlinearTerm_def {n : Type*} [Fintype n]
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ) (x : QuatVec n) :
    reducedNonlinearTerm Anom As x = WithLp.toLp 2 ((Anom x - As) *ᵥ x.ofLp) :=
  rfl

@[simp]
theorem reducedNonlinearTerm_apply {n : Type*} [Fintype n]
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ) (x : QuatVec n) :
    reducedNonlinearTerm Anom As x = WithLp.toLp 2 ((Anom x - As) *ᵥ x.ofLp) :=
  rfl

/-- Quadratic growth condition on the reduced nonlinear residual (`ass:residual`):
$L_r \ge 0$ and $\|r(x)\| \le L_r \|x\|^2$ for all $x \in \mathbb{H}^n$. -/
def HasQuadraticResidual {n : Type*} [Fintype n]
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ) (Lr : ℝ) : Prop :=
  0 ≤ Lr ∧ ∀ x : QuatVec n, ‖reducedNonlinearTerm Anom As x‖ ≤ Lr * ‖x‖ ^ 2

theorem hasQuadraticResidual_def {n : Type*} [Fintype n]
    (Anom : QuatVec n → Matrix n n ℍ) (As : Matrix n n ℍ) (Lr : ℝ) :
    HasQuadraticResidual Anom As Lr ↔
      0 ≤ Lr ∧ ∀ x : QuatVec n, ‖reducedNonlinearTerm Anom As x‖ ≤ Lr * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Effective GOSL trilinear constant absorbing the quadratic residual (`rem:residual_absorbed`):
$\rho_\delta^{\mathrm{eff}} := \rho_\delta^{\mathrm{tight}} + 2 L_r M_{\mathcal{X}}$. -/
def effectiveRho (ρTight Lr MX : ℝ) : ℝ :=
  ρTight + 2 * Lr * MX

theorem effectiveRho_def (ρTight Lr MX : ℝ) :
    effectiveRho ρTight Lr MX = ρTight + 2 * Lr * MX :=
  rfl

private theorem norm_symmBilinear_le_of_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E → E → E}
    (hadd₁ : ∀ u₁ u₂ v, A (u₁ + u₂) v = A u₁ v + A u₂ v)
    (hsmul₁ : ∀ (c : ℝ) u v, A (c • u) v = c • A u v)
    (hadd₂ : ∀ u v₁ v₂, A u (v₁ + v₂) = A u v₁ + A u v₂)
    (hsmul₂ : ∀ (c : ℝ) u v, A u (c • v) = c • A u v)
    (hsymm : ∀ u v, A u v = A v u)
    {Lr : ℝ} (hLr : 0 ≤ Lr) (hdiag : ∀ x, ‖A x x‖ ≤ Lr * ‖x‖ ^ 2) (u v : E) :
    ‖A u v‖ ≤ Lr * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst hu; have h0 : A 0 v = 0 := by simpa using hsmul₁ 0 0 v
    rw [h0, norm_zero]; positivity
  by_cases hv : v = 0
  · subst hv; have h0 : A u 0 = 0 := by simpa using hsmul₂ 0 u 0
    rw [h0, norm_zero]; positivity
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := Real.sqrt (‖v‖ / ‖u‖)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hv_pos hu_pos)
  have ht_sq : t ^ 2 = ‖v‖ / ‖u‖ := Real.sq_sqrt (div_pos hv_pos hu_pos).le
  let u' : E := t • u
  let v' : E := t⁻¹ • v
  have huv' : A u' v' = A u v := by
    rw [hsmul₁, hsmul₂, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hpol : (4 : ℝ) • A u v = A (u' + v') (u' + v') - A (u' - v') (u' - v') := by
    have hsub₁ : ∀ a b c : E, A (a - b) c = A a c - A b c := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd₁, ← neg_one_smul ℝ b, hsmul₁, neg_one_smul, ← sub_eq_add_neg]
    have hsub₂ : ∀ a b c : E, A a (b - c) = A a b - A a c := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd₂, ← neg_one_smul ℝ c, hsmul₂, neg_one_smul, ← sub_eq_add_neg]
    rw [hadd₁, hadd₂, hadd₂, hsub₁, hsub₂, hsub₂, hsymm v' u', ← huv']
    module
  have hu'_sq : ‖u'‖ ^ 2 = ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, ht_sq]
    calc
      ‖v‖ / ‖u‖ * ‖u‖ ^ 2 = (‖v‖ / ‖u‖ * ‖u‖) * ‖u‖ := by ring
      _ = ‖u‖ * ‖v‖ := by rw [div_mul_cancel₀ _ hu_pos.ne', mul_comm]
  have hv'_sq : ‖v'‖ ^ 2 = ‖u‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, ht_sq,
      inv_div]
    calc
      ‖u‖ / ‖v‖ * ‖v‖ ^ 2 = (‖u‖ / ‖v‖ * ‖v‖) * ‖v‖ := by ring
      _ = ‖u‖ * ‖v‖ := by rw [div_mul_cancel₀ _ hv_pos.ne']
  have h4 : 4 * ‖A u v‖ ≤ 4 * (Lr * ‖u‖ * ‖v‖) := by
    have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 2 * ‖u'‖ ^ 2 + 2 * ‖v'‖ ^ 2 := by
      rw [sq, sq, sq, sq]
      linarith [parallelogram_law_with_norm ℝ u' v']
    calc
      4 * ‖A u v‖ = ‖(4 : ℝ) • A u v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖A (u' + v') (u' + v') - A (u' - v') (u' - v')‖ := by rw [hpol]
      _ ≤ ‖A (u' + v') (u' + v')‖ + ‖A (u' - v') (u' - v')‖ := norm_sub_le _ _
      _ ≤ Lr * ‖u' + v'‖ ^ 2 + Lr * ‖u' - v'‖ ^ 2 :=
        add_le_add (hdiag (u' + v')) (hdiag (u' - v'))
      _ = Lr * (‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2) := by ring
      _ = Lr * (2 * ‖u'‖ ^ 2 + 2 * ‖v'‖ ^ 2) := by rw [hpar]
      _ = 4 * (Lr * ‖u‖ * ‖v‖) := by rw [hu'_sq, hv'_sq]; ring
  linarith

/-- Mean-value Lipschitz estimate for the quadratic reduced nonlinear residual
(`rem:residual_absorbed`): when $(u, v) \mapsto (A_{\mathrm{nom}}(u) - A_s) v$ is
$\mathbb{R}$-bilinear and satisfies $\|r(x)\| \le L_r \|x\|^2$, on $\overline{B}_{M_{\mathcal{X}}}$
we have $\|r(x) - r(z)\| \le 2 L_r M_{\mathcal{X}} \|x - z\|$. -/
theorem norm_reducedNonlinearTerm_sub_le {n : Type*} [Fintype n]
    {Anom : QuatVec n → Matrix n n ℍ} {As : Matrix n n ℍ} {Lr MX : ℝ}
    (hres : HasQuadraticResidual Anom As Lr)
    (hbilin : IsRBilinear fun u v : QuatVec n ↦ WithLp.toLp 2 ((Anom u - As) *ᵥ v.ofLp))
    {x z : QuatVec n} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hz : z ∈ Metric.closedBall (0 : QuatVec n) MX) :
    ‖reducedNonlinearTerm Anom As x - reducedNonlinearTerm Anom As z‖ ≤
      2 * Lr * MX * ‖x - z‖ := by
  let B : QuatVec n → QuatVec n → QuatVec n :=
    fun u v ↦ WithLp.toLp 2 ((Anom u - As) *ᵥ v.ofLp)
  let A : QuatVec n → QuatVec n → QuatVec n := fun u v ↦ ((1 / 2 : ℝ)) • (B u v + B v u)
  have hA_diag : ∀ y, A y y = reducedNonlinearTerm Anom As y := fun y ↦ by
    dsimp only [A, B]
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hA_add₁ : ∀ u₁ u₂ v, A (u₁ + u₂) v = A u₁ v + A u₂ v := fun u₁ u₂ v ↦ by
    dsimp only [A, B]
    rw [hbilin.add_left, hbilin.add_right, ← smul_add]
    congr 1
    abel
  have hA_smul₁ : ∀ (c : ℝ) u v, A (c • u) v = c • A u v := fun c u v ↦ by
    dsimp only [A, B]
    rw [hbilin.smul_left, hbilin.smul_right, ← smul_add, smul_comm c]
  have hA_add₂ : ∀ u v₁ v₂, A u (v₁ + v₂) = A u v₁ + A u v₂ := fun u v₁ v₂ ↦ by
    dsimp only [A, B]
    rw [hbilin.add_right, hbilin.add_left, ← smul_add]
    congr 1
    abel
  have hA_smul₂ : ∀ (c : ℝ) u v, A u (c • v) = c • A u v := fun c u v ↦ by
    dsimp only [A, B]
    rw [hbilin.smul_right, hbilin.smul_left, ← smul_add, smul_comm c]
  have hA_symm : ∀ u v, A u v = A v u := fun u v ↦ by
    dsimp only [A]
    rw [add_comm]
  have hA_bound : ∀ u v, ‖A u v‖ ≤ Lr * ‖u‖ * ‖v‖ :=
    norm_symmBilinear_le_of_diag hA_add₁ hA_smul₁ hA_add₂ hA_smul₂ hA_symm
      hres.1 (fun y ↦ by rw [hA_diag]; exact hres.2 y)
  have hA_sub₁ : ∀ u₁ u₂ v, A (u₁ - u₂) v = A u₁ v - A u₂ v := fun u₁ u₂ v ↦ by
    rw [sub_eq_add_neg, hA_add₁, ← neg_one_smul ℝ u₂, hA_smul₁, neg_one_smul, ← sub_eq_add_neg]
  have hdiff : reducedNonlinearTerm Anom As x - reducedNonlinearTerm Anom As z =
      A (x - z) (x + z) := by
    rw [← hA_diag x, ← hA_diag z, hA_sub₁, hA_add₂, hA_add₂, hA_symm z x]
    abel
  rw [Metric.mem_closedBall, dist_zero_right] at hx hz
  rw [hdiff]
  have hxz_norm : ‖x + z‖ ≤ 2 * MX := by linarith [norm_add_le x z]
  exact (hA_bound (x - z) (x + z)).trans
    ((mul_le_mul_of_nonneg_left hxz_norm (mul_nonneg hres.1 (norm_nonneg (x - z)))).trans_eq
      (by ring))

/-- Combined GOSL bound for $\delta(\cdot, t) + r(\cdot)$ on $\overline{B}_{M_{\mathcal{X}}}$ with
effective trilinear constant $\rho_\delta^{\mathrm{eff}} = \rho_\delta^{\mathrm{tight}} +
2 L_r M_{\mathcal{X}}$ (`rem:residual_absorbed`). -/
theorem isGOSL_deltaProj_add_reducedNonlinearTerm {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {Anom : QuatVec n → Matrix n n ℍ} {As : Matrix n n ℍ} {Lr MX MXprior εStar t : ℝ}
    (hres : HasQuadraticResidual Anom As Lr)
    (hbilin : IsRBilinear fun u v : QuatVec n ↦ WithLp.toLp 2 ((Anom u - As) *ᵥ v.ofLp))
    (hε : 0 ≤ εStar) (hMX₀ : 0 ≤ MX) (hMX : MX ≤ MXprior) (ht : 0 ≤ t)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (hξ_mem : ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    IsGOSL (fun x ↦ deltaProj B L ξStar x t + reducedNonlinearTerm Anom As x)
      (Metric.closedBall (0 : QuatVec n) MX)
      (effectiveRho (rhoDeltaTight C₂ MX εStar) Lr MX) (ellDeltaTight C₂ MXprior εStar) := by
  have hgosl := isGOSL_deltaProj B hB L hL hε hMX₀ hMX ht ξStar hξ_mem
  refine ⟨hgosl.1, fun x hx z hz ↦ ?_⟩
  have h1 := hgosl.2 x hx z hz
  have h2 := norm_reducedNonlinearTerm_sub_le hres hbilin hx hz
  have hinner : quatInner
      ((deltaProj B L ξStar x t + reducedNonlinearTerm Anom As x) -
       (deltaProj B L ξStar z t + reducedNonlinearTerm Anom As z)) (x - z) =
      quatInner (deltaProj B L ξStar x t - deltaProj B L ξStar z t) (x - z) +
      quatInner (reducedNonlinearTerm Anom As x - reducedNonlinearTerm Anom As z) (x - z) := by
    rw [show (deltaProj B L ξStar x t + reducedNonlinearTerm Anom As x) -
        (deltaProj B L ξStar z t + reducedNonlinearTerm Anom As z) =
        (deltaProj B L ξStar x t - deltaProj B L ξStar z t) +
        (reducedNonlinearTerm Anom As x - reducedNonlinearTerm Anom As z) by abel,
      quatInner_add_left]
  have hr_inner : quatInner
      (reducedNonlinearTerm Anom As x - reducedNonlinearTerm Anom As z) (x - z) ≤
      2 * Lr * MX * ‖x - z‖ ^ 2 :=
    ((quatInner_le_norm_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans_eq (by ring)
  rw [hinner, effectiveRho_def]
  linarith

end ProblemFormulation

/-! ### Section 3.2, 3.4 & 3.5: Non-Commutative Residual and LMI Feasibility -/

section NoncommutativeResidual

/-- Real operator norm $\|\Phi(A)\|_{\mathrm{op}}$ of a rectangular quaternionic matrix
$A \in M_{m \times n}(\mathbb{H})$. -/
noncomputable def opNormPhi {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℍ) : ℝ := by
  classical
  exact ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)‖

theorem opNormPhi_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℍ) :
    0 ≤ opNormPhi A := by
  classical
  exact norm_nonneg _

theorem norm_mulVec_le_opNormPhi {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) (x : QuatVec n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ opNormPhi A * ‖x‖ := by
  classical
  let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)
  rw [← (phiVec m).norm_map, phiVec_mulVec]
  have hLx : L (phiVec n x) = WithLp.toLp 2 (phiMat A *ᵥ (phiVec n x).ofLp) := rfl
  rw [← hLx, ← (phiVec n).norm_map x]
  exact L.le_opNorm (phiVec n x)

open scoped Matrix.Norms.L2Operator in
/-- Exact identity equating `opNormPhi A` with `A.quatSpectralNorm` (`prop:real_rep_ops`). -/
@[simp]
theorem opNormPhi_eq_quatSpectralNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) :
    opNormPhi A = A.quatSpectralNorm := by
  classical
  change ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)‖ =
    A.quatSpectralNorm
  rw [← Matrix.l2_opNorm_def, ← opNorm_quatMulVecCLM_eq_phiMat A,
    opNorm_quatMulVecCLM_eq_quatSpectralNorm A]

/-- Pseudoinverse operator norm $c_{B^+} := \|B_{\mathbb{R}}^+\|_{\mathrm{op}}$ (`eq:cBplus_def`).
-/
noncomputable def cBplus {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : ℝ := by
  classical
  exact ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv B)‖

theorem cBplus_nonneg {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : 0 ≤ cBplus B := by
  classical
  exact norm_nonneg _

/-- Symmetry/Hermiticity of the Gram matrix $\Phi(B)^{\mathsf{T}}\Phi(B)$. -/
theorem phiMat_transpose_mul_self_isHermitian {n m : Type*} [Fintype n] (B : Matrix n m ℍ) :
    ((phiMat B)ᵀ * phiMat B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm, Matrix.transpose_mul])

/-- Smallest singular value $\sigma_{\min}(B_{\mathbb{R}}) :=
\sqrt{\lambda_{\min}(B_{\mathbb{R}}^{\mathsf{T}} B_{\mathbb{R}})}$ (`eq:cBplus_def`). -/
noncomputable def minSingularValuePhi {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Nonempty m] (B : Matrix n m ℍ) : ℝ :=
  Real.sqrt (Finset.inf' Finset.univ Finset.univ_nonempty
    (phiMat_transpose_mul_self_isHermitian B).eigenvalues)

private theorem norm_sq_phiMat_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n m ℍ) (v : EuclideanSpace ℝ (Fin 4 × m)) :
    ‖WithLp.toLp 2 (phiMat B *ᵥ v.ofLp)‖ ^ 2 =
      @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

private theorem gram_eigenvalue_pos {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) (i : Fin 4 × m) :
    0 < (phiMat_transpose_mul_self_isHermitian B).eigenvalues i := by
  let hG := phiMat_transpose_mul_self_isHermitian B
  let v := hG.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i
  have heig : hG.eigenvalues i = ‖WithLp.toLp 2 (phiMat B *ᵥ v.ofLp)‖ ^ 2 := by
    rw [norm_sq_phiMat_mulVec B v]
    have hmul : WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp) =
        hG.eigenvalues i • v := by
      ext j : 1
      exact congrFun (hG.mulVec_eigenvectorBasis i) j
    rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  rw [heig]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
  have hmv : phiMat B *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp h0
  have hv0 : v.ofLp = 0 :=
    phiMat_injective_mulVec B hB (hmv.trans (Matrix.mulVec_zero _).symm)
  have hv_zero : v = 0 := by ext j; exact congrFun hv0 j
  rw [hv_zero, norm_zero] at hv_norm
  exact zero_ne_one hv_norm

theorem minSingularValuePhi_pos {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Nonempty m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    0 < minSingularValuePhi B := by
  rw [minSingularValuePhi, Real.sqrt_pos]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (phiMat_transpose_mul_self_isHermitian B).eigenvalues
  rw [hi₀]
  exact gram_eigenvalue_pos B hB i₀

theorem minSingularValuePhi_mul_norm_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Nonempty m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (v : EuclideanSpace ℝ (Fin 4 × m)) :
    minSingularValuePhi B * ‖v‖ ≤ ‖WithLp.toLp 2 (phiMat B *ᵥ v.ofLp)‖ := by
  let hG := phiMat_transpose_mul_self_isHermitian B
  let b := hG.eigenvectorBasis
  have hinf_pos : 0 < Finset.inf' Finset.univ Finset.univ_nonempty hG.eigenvalues := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hG.eigenvalues
    rw [hi₀]
    exact gram_eigenvalue_pos B hB i₀
  have hsq_inf : minSingularValuePhi B ^ 2 =
      Finset.inf' Finset.univ Finset.univ_nonempty hG.eigenvalues :=
    Real.sq_sqrt hinf_pos.le
  have hGv_norm : ‖WithLp.toLp 2 (phiMat B *ᵥ v.ofLp)‖ ^ 2 =
      ∑ i : Fin 4 × m, hG.eigenvalues i * (@inner ℝ _ _ (b i) v) ^ 2 := by
    rw [norm_sq_phiMat_mulVec B v]
    have hcoeff : ∀ i : Fin 4 × m,
        @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ (b i)
            (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) =
          hG.eigenvalues i * @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ (b i) v := fun i ↦ by
      have hsym : @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ (b i)
            (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) =
          @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _
            (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ (b i).ofLp)) v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (Matrix.isHermitian_iff_isSymm.mp hG).eq, dotProduct_comm]
      have hbi : WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ (b i).ofLp) =
          hG.eigenvalues i • b i := by
        ext j : 1; exact congrFun (hG.mulVec_eigenvectorBasis i) j
      rw [hsym, hbi, inner_smul_left]
      rfl
    have hsum : @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) =
        ∑ i : Fin 4 × m,
          @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ v (b i) *
            @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ (b i)
              (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) := by
      have hsum_v : @inner ℝ _ _ v (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) =
          @inner ℝ _ _ (∑ i : Fin 4 × m, @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ (b i) v • b i)
            (WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v.ofLp)) := by
        rw [b.sum_repr' v]
      rw [hsum_v, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm (b i) v]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff i, real_inner_comm v (b i)]
    ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin 4 × m, (@inner ℝ _ _ (b i) v) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right v).symm
  have hsq_le : (minSingularValuePhi B * ‖v‖) ^ 2 ≤
      ‖WithLp.toLp 2 (phiMat B *ᵥ v.ofLp)‖ ^ 2 := by
    rw [mul_pow, hsq_inf, hnorm_v, hGv_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-- Exact singular-value formula $c_{B^+} = \|B_{\mathbb{R}}^+\|_{\mathrm{op}} =
1 / \sigma_{\min}(B_{\mathbb{R}})$ (`eq:cBplus_def`). -/
theorem cBplus_eq_one_div_minSingularValuePhi {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Nonempty m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    cBplus B = 1 / minSingularValuePhi B := by
  classical
  let σ := minSingularValuePhi B
  have hσ_pos : 0 < σ := minSingularValuePhi_pos B hB
  let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv B)
  change ‖L‖ = 1 / σ
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (div_nonneg zero_le_one hσ_pos.le) fun w ↦ ?_
    let u : EuclideanSpace ℝ (Fin 4 × m) := L w
    have hu_proj : WithLp.toLp 2 (phiMat B *ᵥ u.ofLp) =
        phiVec n (quatProj B ((phiVec n).symm w)) := by
      ext p : 1
      have h1 : (phiMat B *ᵥ (realPseudoInv B *ᵥ w.ofLp)) p = (realProj B *ᵥ w.ofLp) p := by
        rw [Matrix.mulVec_mulVec, ← realProj_def]
      simpa [u, L, quatProj_apply, (phiVec n).apply_symm_apply] using h1
    have hproj_norm : ‖WithLp.toLp 2 (phiMat B *ᵥ u.ofLp)‖ ≤ ‖w‖ := by
      rw [hu_proj, (phiVec n).norm_map]
      have hq := (quatProj B).le_opNorm ((phiVec n).symm w)
      have h1 : ‖quatProj B‖ ≤ 1 := opNorm_quatProj_le_one B hB
      exact hq.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq
        (by rw [one_mul, (phiVec n).symm.norm_map]))
    have hlow := minSingularValuePhi_mul_norm_le B hB u
    have hmul : σ * ‖L w‖ ≤ ‖w‖ := hlow.trans hproj_norm
    rw [one_div_mul_eq_div, le_div_iff₀ hσ_pos, mul_comm]
    exact hmul
  · let hG := phiMat_transpose_mul_self_isHermitian B
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hG.eigenvalues
    let v₀ := hG.eigenvectorBasis i₀
    have hv₀_norm : ‖v₀‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i₀
    let w₀ : EuclideanSpace ℝ (Fin 4 × n) := WithLp.toLp 2 (phiMat B *ᵥ v₀.ofLp)
    have hw₀_sq : ‖w₀‖ ^ 2 = σ ^ 2 := by
      have h1 : ‖w₀‖ ^ 2 = hG.eigenvalues i₀ := by
        rw [norm_sq_phiMat_mulVec B v₀]
        have hmul : WithLp.toLp 2 (((phiMat B)ᵀ * phiMat B) *ᵥ v₀.ofLp) =
            hG.eigenvalues i₀ • v₀ := by
          ext j : 1; exact congrFun (hG.mulVec_eigenvectorBasis i₀) j
        rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
      have hinf : hG.eigenvalues i₀ = σ ^ 2 := by
        rw [← hi₀]
        exact (Real.sq_sqrt (hi₀ ▸ gram_eigenvalue_pos B hB i₀).le).symm
      exact h1.trans hinf
    have hw₀_norm : ‖w₀‖ = σ := by
      have h2 := congrArg Real.sqrt hw₀_sq
      rwa [Real.sqrt_sq (norm_nonneg w₀), Real.sqrt_sq hσ_pos.le] at h2
    have hLw₀ : L w₀ = v₀ := by
      ext j : 1
      change (realPseudoInv B *ᵥ (phiMat B *ᵥ v₀.ofLp)) j = v₀.ofLp j
      rw [Matrix.mulVec_mulVec, realPseudoInv_mul_phiMat B hB, Matrix.one_mulVec]
    have hle := L.le_opNorm w₀
    rw [hLw₀, hv₀_norm, hw₀_norm] at hle
    exact (div_le_iff₀ hσ_pos).mpr hle

/-- Back-projected non-commutative residual (`eq:RncB_def`):
$R_{\mathrm{nc}}^B(x, t) := \Phi^{-1}\!\left(B_{\mathbb{R}}^+\,\Phi(R_0(x, x+\xi_1^*(x,t),
x+\xi_2^*(x,t)))\right)$. -/
noncomputable def RncB {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) : QuatVec m :=
  (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ
    (phiVec n (R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))).ofLp))

theorem RncB_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) :
    RncB B R₀ ξStar x t =
      (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ
        (phiVec n (R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))).ofLp)) :=
  rfl

/-- Uniform residual bound $R_{\max} := C_{\mathrm{nc}} M_{\mathcal{X}}
(M_{\mathcal{X}} + \varepsilon^*)^2$ (`eq:Rncmax`). -/
def Rmax (Cnc MX εStar : ℝ) : ℝ :=
  Cnc * MX * (MX + εStar) ^ 2

theorem Rmax_def (Cnc MX εStar : ℝ) :
    Rmax Cnc MX εStar = Cnc * MX * (MX + εStar) ^ 2 :=
  rfl

theorem Rmax_nonneg {Cnc MX εStar : ℝ} (hCnc : 0 ≤ Cnc) (hMX : 0 ≤ MX) :
    0 ≤ Rmax Cnc MX εStar := by
  rw [Rmax_def]; positivity

/-- Norm bound $\|R_{\mathrm{nc}}^B(x, t)\| \le c_{B^+} R_{\max}$ (`prop:residual_bound`). -/
theorem norm_RncB_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) {Cnc MX εStar : ℝ}
    (hCnc : 0 ≤ Cnc) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar)
    (hR₀ : ∀ a b c : QuatVec n, ‖R₀ a b c‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖RncB B R₀ ξStar x t‖ ≤ cBplus B * Rmax Cnc MX εStar := by
  classical
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hξ₁ : ‖(ξStar (x, t)).1‖ ≤ εStar := by simpa [dist_zero_right] using hξ.1
  have hξ₂ : ‖(ξStar (x, t)).2‖ ≤ εStar := by simpa [dist_zero_right] using hξ.2
  have hx₁ : ‖x + (ξStar (x, t)).1‖ ≤ MX + εStar := (norm_add_le _ _).trans (add_le_add hx hξ₁)
  have hx₂ : ‖x + (ξStar (x, t)).2‖ ≤ MX + εStar := (norm_add_le _ _).trans (add_le_add hx hξ₂)
  let r := R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)
  have hr : ‖r‖ ≤ Rmax Cnc MX εStar := by
    rw [Rmax_def, sq, ← mul_assoc (Cnc * MX)]
    exact (hR₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)).trans
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hCnc) hx₁ (norm_nonneg _)
        (mul_nonneg hCnc hMX)) hx₂ (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCnc hMX) (add_nonneg hMX hε)))
  let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realPseudoInv B)
  rw [RncB_def, (phiVec m).symm.norm_map]
  change ‖L (phiVec n r)‖ ≤ cBplus B * Rmax Cnc MX εStar
  exact (L.le_opNorm (phiVec n r)).trans
    (by rw [(phiVec n).norm_map]; exact mul_le_mul_of_nonneg_left hr (cBplus_nonneg B))

/-- Projected residual bound $\|G R_{\mathrm{nc}}^B(x, t)\| \le
c_C c_B c_{B^+} R_{\max}$ (`prop:residual_bound`). -/
theorem norm_G_mulVec_RncB_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ)
    (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) {Cnc MX εStar cB cC : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hCnc : 0 ≤ Cnc) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar)
    (hR₀ : ∀ a b c : QuatVec n, ‖R₀ a b c‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ ≤
      cC * cB * cBplus B * Rmax Cnc MX εStar := by
  have hcB_nn : 0 ≤ cB := (opNormPhi_nonneg B).trans hcB
  have hcC_nn : 0 ≤ cC := (opNormPhi_nonneg C).trans hcC
  have h1 : ‖WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ ≤
      cC * ‖WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ := by
    have hmul : (C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp =
        C *ᵥ (WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp)).ofLp := by
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [hmul]
    exact (norm_mulVec_le_opNormPhi C _).trans (mul_le_mul_of_nonneg_right hcC (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ ≤
      cB * (cBplus B * Rmax Cnc MX εStar) := by
    have hB_le := (norm_mulVec_le_opNormPhi B (RncB B R₀ ξStar x t)).trans
      (mul_le_mul_of_nonneg_right hcB (norm_nonneg _))
    exact hB_le.trans (mul_le_mul_of_nonneg_left
      (norm_RncB_le B R₀ ξStar hCnc hMX hε hR₀ hx hξ) hcB_nn)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hcC_nn)).trans_eq (by ring)

/-- Structural specialization ($C_{\mathrm{nc}} = 12 C_2$) of `prop:residual_bound`. -/
theorem norm_G_mulVec_RncB_structural {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ)
    (L : QuatVec n → QuatVec n → QuatVec n) (ω₀ : QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) {C₂ MX εStar cB cC : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hC₂ : 0 ≤ C₂) (hMX : 0 ≤ MX) (hε : 0 ≤ εStar)
    (hjac : ∀ a b c, ‖jacobiator L a b c‖ ≤ 6 * C₂ * ‖a‖ * ‖b‖ * ‖c‖)
    (P_cone : ((Fin 3 → QuatVec n) → QuatVec n) → ((Fin 3 → QuatVec n) → QuatVec n))
    (hP : ∀ φ v, ‖P_cone φ v‖ ≤ ‖φ v‖)
    (hdω₀ : ∀ a b c,
      ceDiff₂ L ω₀ a b c = P_cone (fun v ↦ jacobiator L (v 0) (v 1) (v 2)) ![a, b, c])
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖WithLp.toLp 2 ((C * B) *ᵥ (RncB B (noncommResidual L ω₀) ξStar x t).ofLp)‖ ≤
      cC * cB * cBplus B * Rmax (12 * C₂) MX εStar :=
  norm_G_mulVec_RncB_le B C (noncommResidual L ω₀) ξStar hcB hcC (by positivity) hMX hε
    (fun a b c ↦ (noncommResidual_bound_of_coneProj_fun hjac P_cone hP hdω₀ a b c).trans_eq
      (by rw [noncommResidualConst_def]))
    hx hξ

/-- Generic bookkeeping regime ($\omega_{\mathrm{op}} \le 6 C_0 C_2$,
$C_{\mathrm{nc}} \le (18 C_0 + 6) C_2$) of `prop:residual_bound`. -/
theorem norm_G_mulVec_RncB_generic {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ)
    (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    {C₀ C₂ ω_op MX εStar cB cC : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hC₂ : 0 ≤ C₂) (hω : 0 ≤ ω_op) (hω_bound : ω_op ≤ 6 * C₀ * C₂)
    (hMX : 0 ≤ MX) (hε : 0 ≤ εStar)
    (hR₀ : ∀ a b c : QuatVec n, ‖R₀ a b c‖ ≤ (3 * ω_op + 6 * C₂) * ‖a‖ * ‖b‖ * ‖c‖)
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ ≤
      cC * cB * cBplus B * Rmax ((18 * C₀ + 6) * C₂) MX εStar := by
  have h1 := norm_G_mulVec_RncB_le B C R₀ ξStar hcB hcC (by positivity) hMX hε hR₀ hx hξ
  have hCnc_le : 3 * ω_op + 6 * C₂ ≤ (18 * C₀ + 6) * C₂ := by linarith
  have hRmax_le :
      Rmax (3 * ω_op + 6 * C₂) MX εStar ≤ Rmax ((18 * C₀ + 6) * C₂) MX εStar := by
    rw [Rmax_def, Rmax_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCnc_le hMX) (sq_nonneg _)
  have hpre : 0 ≤ cC * cB * cBplus B :=
    mul_nonneg (mul_nonneg ((opNormPhi_nonneg C).trans hcC) ((opNormPhi_nonneg B).trans hcB))
      (cBplus_nonneg B)
  exact h1.trans (mul_le_mul_of_nonneg_left hRmax_le hpre)

/-- Conservative regime conditions (`ass:conservative`):
$\varepsilon^* \le 1/6$, $M_0 \le \varepsilon^* / \sqrt{2}$, and $\|\omega_0\|_\varepsilon \le 1$.
-/
def IsConservativeRegime (εStar M₀ ω_op : ℝ) : Prop :=
  εStar ≤ 1 / 6 ∧ M₀ ≤ εStar / Real.sqrt 2 ∧ ω_op ≤ 1

theorem isConservativeRegime_def (εStar M₀ ω_op : ℝ) :
    IsConservativeRegime εStar M₀ ω_op ↔
      εStar ≤ 1 / 6 ∧ M₀ ≤ εStar / Real.sqrt 2 ∧ ω_op ≤ 1 :=
  Iff.rfl

/-- Conservative regime bound ($3 \omega_{\mathrm{op}} + 6 C_2 \le 3 + 6 C_2$) of
`prop:residual_bound`. -/
theorem norm_G_mulVec_RncB_conservative {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ)
    (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    {C₂ ω_op M₀ εStar cB cC : ℝ}
    (hcons : IsConservativeRegime εStar M₀ ω_op)
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC)
    (hC₂ : 0 ≤ C₂) (hω : 0 ≤ ω_op) (hM₀ : 0 ≤ M₀) (hε : 0 ≤ εStar)
    (hR₀ : ∀ a b c : QuatVec n, ‖R₀ a b c‖ ≤ (3 * ω_op + 6 * C₂) * ‖a‖ * ‖b‖ * ‖c‖)
    {x : QuatVec n} {t : ℝ} (hx : x ∈ Metric.closedBall (0 : QuatVec n) M₀)
    (hξ : ξStar (x, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp)‖ ≤
      cC * cB * cBplus B * Rmax (3 + 6 * C₂) M₀ εStar := by
  have h1 := norm_G_mulVec_RncB_le B C R₀ ξStar hcB hcC (by positivity) hM₀ hε hR₀ hx hξ
  have hCnc_le : 3 * ω_op + 6 * C₂ ≤ 3 + 6 * C₂ := by linarith [hcons.2.2]
  have hRmax_le :
      Rmax (3 * ω_op + 6 * C₂) M₀ εStar ≤ Rmax (3 + 6 * C₂) M₀ εStar := by
    rw [Rmax_def, Rmax_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCnc_le hM₀) (sq_nonneg _)
  have hpre : 0 ≤ cC * cB * cBplus B :=
    mul_nonneg (mul_nonneg ((opNormPhi_nonneg C).trans hcC) ((opNormPhi_nonneg B).trans hcB))
      (cBplus_nonneg B)
  exact h1.trans (mul_le_mul_of_nonneg_left hRmax_le hpre)

private theorem inner_add_mulVec {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    @inner ℝ (EuclideanSpace ℝ ι) _ v (WithLp.toLp 2 ((M₁ + M₂) *ᵥ v.ofLp)) =
      @inner ℝ (EuclideanSpace ℝ ι) _ v (WithLp.toLp 2 (M₁ *ᵥ v.ofLp)) +
        @inner ℝ (EuclideanSpace ℝ ι) _ v (WithLp.toLp 2 (M₂ *ᵥ v.ofLp)) := by
  have hadd : WithLp.toLp 2 ((M₁ + M₂) *ᵥ v.ofLp) =
      WithLp.toLp 2 (M₁ *ᵥ v.ofLp) + WithLp.toLp 2 (M₂ *ᵥ v.ofLp) := by
    rw [Matrix.add_mulVec]
    rfl
  rw [hadd, inner_add_right]

/-- Simplified LMI feasibility at $P = I$ (`rem:lmi_feasibility_corrected`):
when $\beta + \rho_\delta^{\mathrm{eff}} \mu_k \le 2 \alpha_s$,
$\Phi(A_s)^{\mathsf{T}} + \Phi(A_s) + \rho_\delta^{\mathrm{eff}} \mu_k I \preceq -\beta I$. -/
theorem lmi_simplified_feasible_at_one {n : Type*} [Fintype n] [DecidableEq n]
    {As : Matrix n n ℍ} {αs β ρEff μk : ℝ}
    (hAs : IsHurwitzMat As αs) (hfeas : β + ρEff * μk ≤ 2 * αs)
    (v : EuclideanSpace ℝ (Fin 4 × n)) :
    @inner ℝ _ _ v (WithLp.toLp 2
        ((phiMat As + (phiMat As)ᵀ +
          (ρEff * μk) • (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
      -β * ‖v‖ ^ 2 := by
  have h1 := hAs.2 v
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin 4 × n)) _ v
      (WithLp.toLp 2 (((ρEff * μk) • (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) =
      (ρEff * μk) * ‖v‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [inner_add_mulVec, h2]
  nlinarith [sq_nonneg ‖v‖]

/-- Rigorous KYB LMI feasibility at $P = I$ (`rem:lmi_feasibility_corrected`):
when $\beta + \mu_k (2 \rho_\delta^{\mathrm{eff}} + \mu_{\mathrm{Y}}) +
(\rho_\delta^{\mathrm{eff}} - \mu_{\mathrm{Y}}) \le 2 \alpha_s$, the rigorous LMI holds at $P = I$.
-/
theorem lmi_rigorous_feasible_at_one {n : Type*} [Fintype n] [DecidableEq n]
    {As : Matrix n n ℍ} {αs β ρEff μk μY : ℝ}
    (hAs : IsHurwitzMat As αs)
    (hfeas : β + (μk * (2 * ρEff + μY) + (ρEff - μY)) ≤ 2 * αs)
    (v : EuclideanSpace ℝ (Fin 4 × n)) :
    @inner ℝ _ _ v (WithLp.toLp 2 ((phiMat As + (phiMat As)ᵀ +
        (μk * (2 * ρEff + μY) + (ρEff - μY)) •
          (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) ≤
      -β * ‖v‖ ^ 2 := by
  have h1 := hAs.2 v
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin 4 × n)) _ v
      (WithLp.toLp 2 (((μk * (2 * ρEff + μY) + (ρEff - μY)) •
        (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℝ)) *ᵥ v.ofLp)) =
      (μk * (2 * ρEff + μY) + (ρEff - μY)) * ‖v‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.toLp_smul, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [inner_add_mulVec, h2]
  nlinarith [sq_nonneg ‖v‖]

end NoncommutativeResidual

/-! ### Section 4: Cohomological Matching Condition and Defect Rejection -/

section CohomologicalMatching

/-- Evaluation image $\mathrm{im}_{\mathrm{eval}}(d)$ of the Chevalley--Eilenberg coboundary on
continuous $\mathbb{R}$-bilinear 2-cochains over $B(0, \varepsilon^*)$ (`def:cmc`). -/
def imEvalCoboundary {n : Type*} [Fintype n]
    (L : QuatVec n → QuatVec n → QuatVec n) (εStar : ℝ) : Set (QuatVec n) :=
  {v | ∃ (ω : QuatVec n → QuatVec n → QuatVec n) (x y z : QuatVec n),
    IsRBilinear ω ∧ x ∈ Metric.ball 0 εStar ∧ y ∈ Metric.ball 0 εStar ∧
      z ∈ Metric.ball 0 εStar ∧ v = ceDiff₂ L ω x y z}

theorem imEvalCoboundary_def {n : Type*} [Fintype n]
    (L : QuatVec n → QuatVec n → QuatVec n) (εStar : ℝ) :
    imEvalCoboundary L εStar =
      {v | ∃ (ω : QuatVec n → QuatVec n → QuatVec n) (x y z : QuatVec n),
        IsRBilinear ω ∧ x ∈ Metric.ball 0 εStar ∧ y ∈ Metric.ball 0 εStar ∧
          z ∈ Metric.ball 0 εStar ∧ v = ceDiff₂ L ω x y z} :=
  rfl

theorem mem_imEvalCoboundary_iff {n : Type*} [Fintype n]
    (L : QuatVec n → QuatVec n → QuatVec n) (εStar : ℝ) (v : QuatVec n) :
    v ∈ imEvalCoboundary L εStar ↔
      ∃ (ω : QuatVec n → QuatVec n → QuatVec n) (x y z : QuatVec n),
        IsRBilinear ω ∧ x ∈ Metric.ball 0 εStar ∧ y ∈ Metric.ball 0 εStar ∧
          z ∈ Metric.ball 0 εStar ∧ v = ceDiff₂ L ω x y z :=
  Iff.rfl

/-- Cohomological Matching Condition (`def:cmc`):
$\delta(x, t) \in \mathrm{im}_{\mathrm{eval}}(d) \subseteq \mathrm{Im}(B)$. -/
def IsCohomMatched {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → QuatVec n)
    (δ : QuatVec n → ℝ → QuatVec n) (εStar : ℝ) : Prop :=
  (∀ x t, δ x t ∈ imEvalCoboundary L εStar) ∧
    (imEvalCoboundary L εStar ⊆ {v | ∃ u : m → ℍ, v = WithLp.toLp 2 (B *ᵥ u)})

theorem isCohomMatched_def {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → QuatVec n)
    (δ : QuatVec n → ℝ → QuatVec n) (εStar : ℝ) :
    IsCohomMatched B L δ εStar ↔
      (∀ x t, δ x t ∈ imEvalCoboundary L εStar) ∧
        (imEvalCoboundary L εStar ⊆ {v | ∃ u : m → ℍ, v = WithLp.toLp 2 (B *ᵥ u)}) :=
  Iff.rfl

/-- Under the Cohomological Matching Condition, the projected Jacobi defect lies in
$\mathrm{Im}(B)$ for all states and times (`prop:cmc_consequence`). -/
theorem mem_range_B_of_isCohomMatched {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix n m ℍ} {L : QuatVec n → QuatVec n → QuatVec n}
    {δ : QuatVec n → ℝ → QuatVec n} {εStar : ℝ}
    (hCMC : IsCohomMatched B L δ εStar) (x : QuatVec n) (t : ℝ) :
    ∃ u : m → ℍ, δ x t = WithLp.toLp 2 (B *ᵥ u) :=
  hCMC.2 (hCMC.1 x t)

/-- Exact feedforward term $\Delta(x, t) := \Phi^{-1}(B_{\mathbb{R}}^+ \Phi(\delta(x, t)))$
(`eq:Delta_def`). -/
noncomputable def exactFeedforward {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (δ : QuatVec n → ℝ → QuatVec n) (x : QuatVec n) (t : ℝ) : QuatVec m :=
  (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ (phiVec n (δ x t)).ofLp))

theorem exactFeedforward_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (δ : QuatVec n → ℝ → QuatVec n) (x : QuatVec n) (t : ℝ) :
    exactFeedforward B δ x t =
      (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ (phiVec n (δ x t)).ofLp)) :=
  rfl

/-- Cohomological feedforward term
$\Delta_{\mathrm{app}}(x, t) := \Phi^{-1}\!\left(B_{\mathbb{R}}^+
\Phi(\Pi_{\mathrm{Im}(B)}\,d\omega_0(x, x+\xi_1^*(x,t), x+\xi_2^*(x,t)))\right)$
(`eq:Delta_app_def`). -/
noncomputable def cohomFeedforward {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) : QuatVec m :=
  (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ
    (phiVec n (quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)))).ofLp))

theorem cohomFeedforward_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) :
    cohomFeedforward B dω₀ ξStar x t =
      (phiVec m).symm (WithLp.toLp 2 (realPseudoInv B *ᵥ
        (phiVec n (quatProj B (dω₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)))).ofLp)) :=
  rfl

private theorem B_mulVec_pseudoInv {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (v : QuatVec n) :
    WithLp.toLp 2 (B *ᵥ ((phiVec m).symm
        (WithLp.toLp 2 (realPseudoInv B *ᵥ (phiVec n v).ofLp))).ofLp) =
      quatProj B v := by
  apply (phiVec n).injective
  rw [phiVec_mulVec, (phiVec m).apply_symm_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    ← realProj_def, quatProj_apply, (phiVec n).apply_symm_apply]

/-- Left multiplication by $B$ maps the back-projected residual $R_{\mathrm{nc}}^B(x, t)$ to
$\Pi_{\mathrm{Im}(B)}(R_0(x, x+\xi_1^*(x,t), x+\xi_2^*(x,t)))$. -/
theorem B_mulVec_RncB {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (R₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) :
    WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp) =
      quatProj B (R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)) := by
  rw [RncB_def]
  exact B_mulVec_pseudoInv B (R₀ x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))

/-- Exact matching under CMC (`cor:exact_rejection` (i)): $B\,\Delta(x, t) = \delta(x, t)$. -/
theorem B_mulVec_exactFeedforward {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → QuatVec n) (δ : QuatVec n → ℝ → QuatVec n) {εStar : ℝ}
    (hCMC : IsCohomMatched B L δ εStar) (x : QuatVec n) (t : ℝ) :
    WithLp.toLp 2 (B *ᵥ (exactFeedforward B δ x t).ofLp) = δ x t := by
  obtain ⟨u, hu⟩ := mem_range_B_of_isCohomMatched hCMC x t
  rw [exactFeedforward_def, B_mulVec_pseudoInv, hu, quatProj_mulVec B hB u]

/-- Cohomological decomposition of the projected Jacobi defect (`cor:exact_rejection` (ii)):
$\delta(x, t) = \Pi_{\mathrm{Im}(B)}(d\omega_0) + \Pi_{\mathrm{Im}(B)}(R_0)$
for $R_0 = \mathcal{J} - d\omega_0$. -/
theorem deltaProj_eq_proj_domega_add_proj_R0 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) :
    let x₁ := x + (ξStar (x, t)).1
    let x₂ := x + (ξStar (x, t)).2
    deltaProj B (fun a b _ ↦ L a b) ξStar x t =
      quatProj B (dω₀ x x₁ x₂) + quatProj B (jacobiator L x x₁ x₂ - dω₀ x x₁ x₂) := by
  dsimp only
  let x₁ := x + (ξStar (x, t)).1
  let x₂ := x + (ξStar (x, t)).2
  rw [deltaProj_def, quatJacobi_eq_jacobiator, ← map_add]
  congr 1
  abel

/-- Cohomological defect cancellation (`cor:exact_rejection` (ii)–(iii)):
$B\,\Delta_{\mathrm{app}}(x, t) = \delta(x, t) - B\,R_{\mathrm{nc}}^B(x, t)$
for $R_0 = \mathcal{J} - d\omega_0$. -/
theorem B_mulVec_cohomFeedforward {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) (x : QuatVec n) (t : ℝ) :
    WithLp.toLp 2 (B *ᵥ (cohomFeedforward B dω₀ ξStar x t).ofLp) =
      deltaProj B (fun a b _ ↦ L a b) ξStar x t -
        WithLp.toLp 2
          (B *ᵥ (RncB B (fun a b c ↦ jacobiator L a b c - dω₀ a b c) ξStar x t).ofLp) := by
  let x₁ := x + (ξStar (x, t)).1
  let x₂ := x + (ξStar (x, t)).2
  rw [cohomFeedforward_def, B_mulVec_pseudoInv B (quatProj B (dω₀ x x₁ x₂)),
    quatProj_idem B hB, B_mulVec_RncB]
  change quatProj B (dω₀ x x₁ x₂) =
    quatProj B (quatJacobi L x x₁ x₂) -
      quatProj B (jacobiator L x x₁ x₂ - dω₀ x x₁ x₂)
  rw [quatJacobi_eq_jacobiator]
  have hsub : dω₀ x x₁ x₂ = jacobiator L x x₁ x₂ - (jacobiator L x x₁ x₂ - dω₀ x x₁ x₂) := by
    abel
  nth_rw 1 [hsub]
  rw [map_sub]

/-- Implementation-error identity (`cor:exact_rejection` (iii)):
$B(\Delta_{\mathrm{app}}(x, t) - \Delta(x, t)) = -\Pi_{\mathrm{Im}(B)}(R_0)$. -/
theorem B_mulVec_cohomFeedforward_sub_exactFeedforward {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n) {εStar : ℝ}
    (hCMC : IsCohomMatched B L (deltaProj B (fun a b _ ↦ L a b) ξStar) εStar)
    (x : QuatVec n) (t : ℝ) :
    let δ := deltaProj B (fun a b _ ↦ L a b) ξStar
    let x₁ := x + (ξStar (x, t)).1
    let x₂ := x + (ξStar (x, t)).2
    WithLp.toLp 2
        (B *ᵥ (cohomFeedforward B dω₀ ξStar x t - exactFeedforward B δ x t).ofLp) =
      -quatProj B (jacobiator L x x₁ x₂ - dω₀ x x₁ x₂) := by
  dsimp only
  have hsub : WithLp.toLp 2
      (B *ᵥ (cohomFeedforward B dω₀ ξStar x t -
        exactFeedforward B (deltaProj B (fun a b _ ↦ L a b) ξStar) x t).ofLp) =
      WithLp.toLp 2 (B *ᵥ (cohomFeedforward B dω₀ ξStar x t).ofLp) -
        WithLp.toLp 2
          (B *ᵥ (exactFeedforward B (deltaProj B (fun a b _ ↦ L a b) ξStar) x t).ofLp) := by
    ext i : 1
    exact congr_fun (Matrix.mulVec_sub B _ _) i
  rw [hsub, B_mulVec_cohomFeedforward B hB L dω₀ ξStar x t,
    B_mulVec_exactFeedforward B hB L _ hCMC x t, B_mulVec_RncB]
  abel

end CohomologicalMatching

/-! ### Section 5: Sliding Mode Control and Finite-Time Reaching -/

section SlidingModeControl

/-- Invertibility of $G = C B$ from the alignment condition (`lem:G_invertible`). -/
theorem isUnit_G_of_alignment {m : Type*} [Fintype m] [DecidableEq m]
    {G : Matrix m m ℍ} {α : ℝ} (hG : IsAlignedGain G α) : IsUnit G := by
  have hinj : Function.Injective G.mulVec := by
    intro x₁ x₂ h
    let x : m → ℍ := x₁ - x₂
    have hGx : G *ᵥ x = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hquad : (star x ⬝ᵥ ((Gᴴ * G) *ᵥ x)).re = 0 := by
      have hmul : (Gᴴ * G) *ᵥ x = Gᴴ *ᵥ (G *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      rw [hmul, hGx, Matrix.mulVec_zero, dotProduct_zero]
      rfl
    by_contra hne
    have hx_ne : x ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
    have hlt := hG.2 x hx_ne
    rw [hquad] at hlt
    have hpos : 0 < α * ‖WithLp.toLp 2 x‖ ^ 2 := by
      have hv : (WithLp.toLp 2 x : QuatVec m) ≠ 0 := fun h0 ↦
        hx_ne (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
      exact mul_pos hG.1 (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith
  have hphi : Function.Injective (phiMat G).mulVec := phiMat_injective_mulVec G hinj
  exact Matrix.isUnit_quatToReal_iff.mp (Matrix.mulVec_injective_iff_isUnit.mp hphi)

/-- Sliding variable derivative along system trajectories (`lem:sliding_dyn`):
if $\dot{x}(t) = \mathcal{L}_{\mathrm{nom}}(x, t) + \delta(x, t) + B u(t) + D w(t)$ and
$s(t) = C x(t) - C x(0) -
\int_0^t C(\mathcal{L}_{\mathrm{nom}}(x, \tau) + D w(\tau))\,\mathrm{d}\tau$,
then $\dot{s}(t) = C(\delta(x, t) + B u(t))$. -/
theorem sliding_var_deriv {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (D : Matrix n p ℍ)
    (x : ℝ → QuatVec n) (u : ℝ → QuatVec m) (w : ℝ → QuatVec p)
    (Lnom : QuatVec n → ℝ → QuatVec n) (δ : QuatVec n → ℝ → QuatVec n)
    (I : ℝ → QuatVec m) (t : ℝ)
    (hx : HasDerivAt x
      (Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
        WithLp.toLp 2 (D *ᵥ (w t).ofLp)) t)
    (hI : HasDerivAt I
      (WithLp.toLp 2 (C *ᵥ (Lnom (x t) t + WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp)) t) :
    HasDerivAt
      (fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I τ)
      (WithLp.toLp 2 (C *ᵥ (δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp)).ofLp)) t := by
  classical
  let Cclm : QuatVec n →L[ℝ] QuatVec m :=
    (phiVec m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat C)).comp
        (phiVec n).toContinuousLinearEquiv.toContinuousLinearMap)
  have hC_eq : ∀ y : QuatVec n, Cclm y = WithLp.toLp 2 (C *ᵥ y.ofLp) := fun y ↦ by
    apply (phiVec m).injective
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (phiVec m) ((phiVec m).symm
      (WithLp.toLp 2 (phiMat C *ᵥ (phiVec n y).ofLp))) = phiVec m (WithLp.toLp 2 (C *ᵥ y.ofLp))
    rw [(phiVec m).apply_symm_apply, phiVec_mulVec]
  have hCx : HasDerivAt (fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp))
      (Cclm (Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
        WithLp.toLp 2 (D *ᵥ (w t).ofLp))) t := by
    have hfn : (fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp)) = Cclm ∘ x :=
      funext fun τ ↦ (hC_eq (x τ)).symm
    rw [hfn]
    exact Cclm.hasFDerivAt.comp_hasDerivAt t hx
  have hsub := (hCx.sub_const (WithLp.toLp 2 (C *ᵥ (x 0).ofLp))).sub hI
  convert hsub using 1
  rw [hC_eq]
  have hvec : δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) =
      (Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
        WithLp.toLp 2 (D *ᵥ (w t).ofLp)) -
      (Lnom (x t) t + WithLp.toLp 2 (D *ᵥ (w t).ofLp)) := by
    abel
  ext q : 1
  change (C *ᵥ (δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp)).ofLp) q =
    (C *ᵥ (Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
      WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp -
    C *ᵥ (Lnom (x t) t + WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp) q
  rw [hvec]
  change (C *ᵥ ((Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
      WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp -
    (Lnom (x t) t + WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp)) q = _
  rw [Matrix.mulVec_sub]

/-- Sliding variable derivative in explicit `intervalIntegral` form (`lem:sliding_dyn`). -/
theorem sliding_var_deriv_intervalIntegral {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (D : Matrix n p ℍ)
    (x : ℝ → QuatVec n) (u : ℝ → QuatVec m) (w : ℝ → QuatVec p)
    (Lnom : QuatVec n → ℝ → QuatVec n) (δ : QuatVec n → ℝ → QuatVec n) (t : ℝ)
    (hx : HasDerivAt x
      (Lnom (x t) t + δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp) +
        WithLp.toLp 2 (D *ᵥ (w t).ofLp)) t)
    (hcont : Continuous
      (fun τ ↦ WithLp.toLp 2 (C *ᵥ (Lnom (x τ) τ + WithLp.toLp 2 (D *ᵥ (w τ).ofLp)).ofLp))) :
    HasDerivAt
      (fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) -
        ∫ s in (0 : ℝ)..τ,
          WithLp.toLp 2 (C *ᵥ (Lnom (x s) s + WithLp.toLp 2 (D *ᵥ (w s).ofLp)).ofLp))
      (WithLp.toLp 2 (C *ᵥ (δ (x t) t + WithLp.toLp 2 (B *ᵥ (u t).ofLp)).ofLp)) t :=
  sliding_var_deriv B C D x u w Lnom δ _ t hx
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt)

/-- Cohomological sliding-mode control law (`eq:control_law`):
$u(x, t) = -\Delta_{\mathrm{app}}(x, t) - G^{-1}(\eta\,\mathrm{sgn}_{\mathbb{H}}(s) + K s)$.
-/
noncomputable def slidingControlLaw {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B))
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (K : Matrix m m ℍ) (η : ℝ) (x : QuatVec n) (s : QuatVec m) (t : ℝ) : QuatVec m :=
  -(cohomFeedforward B dω₀ ξStar x t) -
    WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (η • (quatSgn s).ofLp + K *ᵥ s.ofLp))

theorem slidingControlLaw_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (hG : IsUnit (C * B))
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (K : Matrix m m ℍ) (η : ℝ) (x : QuatVec n) (s : QuatVec m) (t : ℝ) :
    slidingControlLaw B C hG dω₀ ξStar K η x s t =
      -(cohomFeedforward B dω₀ ξStar x t) -
        WithLp.toLp 2 ((↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ (η • (quatSgn s).ofLp + K *ᵥ s.ofLp)) :=
  rfl

/-- Closed-loop sliding variable right-hand side (`eq:sdot_closed`, `thm:control`):
$C(\delta + B u + D w) - C(D w) = -\eta\,\mathrm{sgn}_{\mathbb{H}}(s) - K s + G R_{\mathrm{nc}}^B$.
-/
theorem closedLoop_sliding_rhs {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (D : Matrix n p ℍ)
    (hB : Function.Injective B.mulVec) (hG : IsUnit (C * B))
    (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (K : Matrix m m ℍ) (η : ℝ) (x : QuatVec n) (s : QuatVec m) (w : QuatVec p) (t : ℝ) :
    let δ := deltaProj B (fun a b _ ↦ L a b) ξStar x t
    let R₀ := fun a b c ↦ jacobiator L a b c - dω₀ a b c
    let u := slidingControlLaw B C hG dω₀ ξStar K η x s t
    WithLp.toLp 2 (C *ᵥ (δ.ofLp + B *ᵥ u.ofLp + D *ᵥ w.ofLp)) -
        WithLp.toLp 2 (C *ᵥ (D *ᵥ w.ofLp)) =
      -(η • quatSgn s) - WithLp.toLp 2 (K *ᵥ s.ofLp) +
        WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp) := by
  dsimp only
  let δ := deltaProj B (fun a b _ ↦ L a b) ξStar x t
  let R₀ := fun a b c ↦ jacobiator L a b c - dω₀ a b c
  let v : m → ℍ := η • (quatSgn s).ofLp + K *ᵥ s.ofLp
  have hu_ofLp : (slidingControlLaw B C hG dω₀ ξStar K η x s t).ofLp =
      -(cohomFeedforward B dω₀ ξStar x t).ofLp - (↑hG.unit⁻¹ : Matrix m m ℍ) *ᵥ v :=
    rfl
  have hCB_inv : (C * B) * (↑hG.unit⁻¹ : Matrix m m ℍ) = 1 := by
    have h1 : (↑hG.unit : Matrix m m ℍ) * (↑hG.unit⁻¹ : Matrix m m ℍ) = 1 := Units.mul_inv hG.unit
    exact congrArg (· * (↑hG.unit⁻¹ : Matrix m m ℍ)) hG.unit_spec.symm |>.trans h1
  have hB_cohom : WithLp.toLp 2 (B *ᵥ (cohomFeedforward B dω₀ ξStar x t).ofLp) =
      δ - WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp) :=
    B_mulVec_cohomFeedforward B hB L dω₀ ξStar x t
  have hC_cohom : (C * B) *ᵥ (cohomFeedforward B dω₀ ξStar x t).ofLp =
      C *ᵥ δ.ofLp - (C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp := by
    have h := congrArg (fun q : QuatVec n ↦ C *ᵥ q.ofLp) hB_cohom
    have hsub_ofLp : (δ - WithLp.toLp 2 (B *ᵥ (RncB B R₀ ξStar x t).ofLp)).ofLp =
        δ.ofLp - B *ᵥ (RncB B R₀ ξStar x t).ofLp :=
      rfl
    rw [WithLp.ofLp_toLp, hsub_ofLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at h
    exact h
  ext q : 1
  change (C *ᵥ (δ.ofLp + B *ᵥ (slidingControlLaw B C hG dω₀ ξStar K η x s t).ofLp +
    D *ᵥ w.ofLp) - C *ᵥ (D *ᵥ w.ofLp)) q =
    (-(η • (quatSgn s).ofLp q) - (K *ᵥ s.ofLp) q +
      ((C * B) *ᵥ (RncB B R₀ ξStar x t).ofLp) q)
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu_ofLp, Matrix.mulVec_sub, Matrix.mulVec_neg,
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hC_cohom,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCB_inv, Matrix.one_mulVec]
  dsimp only [v]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
  abel

/-- Sliding Lyapunov dissipation inequality (`thm:control` (i)) with positive-definite gain
$K$: $\langle s, -\eta\,\mathrm{sgn}_{\mathbb{H}}(s) - K s + \tilde{w} \rangle_{\mathbb{R}} \le
-\eta_0 \|s\|$. -/
theorem sliding_lyapunov_deriv_le {m : Type*} [Fintype m]
    {K : Matrix m m ℍ} (hK : IsPosDefGain K) {wbound cK cC M₀ η₀ : ℝ}
    (hcK : 0 ≤ cK) (hcC : 0 ≤ cC) (hM₀ : 0 ≤ M₀)
    {s wtilde : QuatVec m} (hw : ‖wtilde‖ ≤ wbound) :
    let η := wbound + cK * cC * M₀ + η₀
    quatInner s (-(η • quatSgn s) - WithLp.toLp 2 (K *ᵥ s.ofLp) + wtilde) ≤ -η₀ * ‖s‖ := by
  dsimp only
  let η := wbound + cK * cC * M₀ + η₀
  have h1 : quatInner s (-(η • quatSgn s) - WithLp.toLp 2 (K *ᵥ s.ofLp) + wtilde) =
      -η * quatInner s (quatSgn s) - quatInner s (WithLp.toLp 2 (K *ᵥ s.ofLp)) +
        quatInner s wtilde := by
    rw [sub_eq_add_neg, quatInner_add_right, quatInner_add_right, quatInner_neg_right,
      quatInner_neg_right, quatInner_smul_right]
    ring
  have hK_nn := quatInner_mulVec_nonneg_of_isPosDefGain hK s
  have hw_le : quatInner s wtilde ≤ wbound * ‖s‖ :=
    (quatInner_le_norm_mul_norm s wtilde).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg s)).trans_eq (mul_comm _ _))
  have hextra : 0 ≤ cK * cC * M₀ := mul_nonneg (mul_nonneg hcK hcC) hM₀
  rw [h1, quatInner_self_quatSgn]
  nlinarith [norm_nonneg s]

/-- Relaxed sliding Lyapunov dissipation inequality (`thm:control` (i)) using the operator-norm
bound $\|K s\| \le c_K \|s\|$ and domain bound $\|s\| \le c_C M_0$. -/
theorem sliding_lyapunov_deriv_le_relaxed {m : Type*} [Fintype m]
    {K : Matrix m m ℍ} {wbound cK cC M₀ η₀ : ℝ}
    {s wtilde : QuatVec m}
    (hKs : ‖WithLp.toLp 2 (K *ᵥ s.ofLp)‖ ≤ cK * ‖s‖)
    (hs : ‖s‖ ≤ cC * M₀) (hw : ‖wtilde‖ ≤ wbound) :
    let η := wbound + cK * cC * M₀ + η₀
    quatInner s (-(η • quatSgn s) - WithLp.toLp 2 (K *ᵥ s.ofLp) + wtilde) ≤ -η₀ * ‖s‖ := by
  dsimp only
  let η := wbound + cK * cC * M₀ + η₀
  have h1 : quatInner s (-(η • quatSgn s) - WithLp.toLp 2 (K *ᵥ s.ofLp) + wtilde) =
      -η * quatInner s (quatSgn s) - quatInner s (WithLp.toLp 2 (K *ᵥ s.ofLp)) +
        quatInner s wtilde := by
    rw [sub_eq_add_neg, quatInner_add_right, quatInner_add_right, quatInner_neg_right,
      quatInner_neg_right, quatInner_smul_right]
    ring
  have hK_le : -quatInner s (WithLp.toLp 2 (K *ᵥ s.ofLp)) ≤ cK * cC * M₀ * ‖s‖ := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have ha : -quatInner s (WithLp.toLp 2 (K *ᵥ s.ofLp)) ≤
          ‖s‖ * ‖WithLp.toLp 2 (K *ᵥ s.ofLp)‖ := by
        rw [quatInner_def]
        exact (neg_le_abs _).trans (abs_real_inner_le_norm s _)
      have hb : ‖s‖ * ‖WithLp.toLp 2 (K *ᵥ s.ofLp)‖ ≤ ‖s‖ * (cK * ‖s‖) :=
        mul_le_mul_of_nonneg_left hKs (norm_nonneg s)
      have hcK_nn : 0 ≤ cK :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hKs) (norm_pos_iff.mpr hs0)
      have hc : ‖s‖ * (cK * ‖s‖) ≤ ‖s‖ * (cK * (cC * M₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hcK_nn) (norm_nonneg s)
      exact (ha.trans (hb.trans hc)).trans_eq (by ring)
  have hw_le : quatInner s wtilde ≤ wbound * ‖s‖ :=
    (quatInner_le_norm_mul_norm s wtilde).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg s)).trans_eq (mul_comm _ _))
  rw [h1, quatInner_self_quatSgn]
  linarith

/-- Finite-time reaching on the integral sliding manifold (`thm:control` (ii)):
if $s : \mathbb{R} \to \mathbb{H}^m$ is continuous on $[0, \|s(0)\| / \eta_0]$ ($\eta_0 > 0$) and
satisfies $\langle s(t), \dot{s}(t) \rangle_{\mathbb{R}} \le -\eta_0 \|s(t)\|$ whenever
$t \in (0, \|s(0)\| / \eta_0)$ and $s(t) \neq 0$, then $s(T^*) = 0$ for some
$T^* \in [0, \|s(0)\| / \eta_0]$. -/
theorem finite_time_reaching_of_lyapunov_decay {m : Type*} [Fintype m]
    (s : ℝ → QuatVec m) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hcont : ContinuousOn s (Set.Icc 0 (‖s 0‖ / η₀)))
    (hderiv : ∀ t ∈ Set.Ioo 0 (‖s 0‖ / η₀), s t ≠ 0 →
      ∃ sdot : QuatVec m, HasDerivAt s sdot t ∧ quatInner (s t) sdot ≤ -η₀ * ‖s t‖) :
    ∃ TStar ∈ Set.Icc 0 (‖s 0‖ / η₀), s TStar = 0 := by
  let Tmax : ℝ := ‖s 0‖ / η₀
  have hT_nn : 0 ≤ Tmax := div_nonneg (norm_nonneg (s 0)) hη₀.le
  by_cases hs0 : s 0 = 0
  · exact ⟨0, Set.left_mem_Icc.mpr hT_nn, hs0⟩
  · by_contra hne
    push Not at hne
    let f : ℝ → ℝ := fun τ ↦ ‖s τ‖
    have hf_cont : ContinuousOn f (Set.Icc 0 Tmax) := continuous_norm.comp_continuousOn hcont
    have hf_hasDeriv : ∀ t ∈ Set.Ioo 0 Tmax, ∃ sdot : QuatVec m,
        HasDerivAt f (quatInner (s t) sdot / ‖s t‖) t ∧ quatInner (s t) sdot ≤ -η₀ * ‖s t‖ := by
      intro t ht
      have hst_ne : s t ≠ 0 := hne t (Set.Ioo_subset_Icc_self ht)
      obtain ⟨sdot, hsdot, hdec⟩ := hderiv t ht hst_ne
      refine ⟨sdot, ?_, hdec⟩
      have hinner : HasDerivAt (fun τ ↦ ‖s τ‖ ^ 2) (2 * quatInner (s t) sdot) t := by
        have hi := HasDerivAt.inner ℝ hsdot hsdot
        have hfun : (fun τ ↦ @inner ℝ (QuatVec m) _ (s τ) (s τ)) = fun τ ↦ ‖s τ‖ ^ 2 :=
          funext fun τ ↦ real_inner_self_eq_norm_sq (s τ)
        rw [hfun] at hi
        convert hi using 1
        simp only [quatInner_def, real_inner_comm sdot (s t), two_mul]
      have hsq_ne : ‖s t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hst_ne)
      have hsqrt := hinner.sqrt hsq_ne
      have hf_eq : (fun τ ↦ Real.sqrt (‖s τ‖ ^ 2)) = f :=
        funext fun τ ↦ Real.sqrt_sq (norm_nonneg (s τ))
      rw [hf_eq, Real.sqrt_sq (norm_nonneg (s t))] at hsqrt
      convert hsqrt using 1
      field_simp [norm_ne_zero_iff.mpr hst_ne]
    have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 Tmax)) := by
      rw [interior_Icc]
      intro t ht
      obtain ⟨_, hfd, _⟩ := hf_hasDeriv t ht
      exact hfd.differentiableAt.differentiableWithinAt
    have hf_le : ∀ t ∈ interior (Set.Icc 0 Tmax), deriv f t ≤ -η₀ := by
      rw [interior_Icc]
      intro t ht
      have hst_ne : s t ≠ 0 := hne t (Set.Ioo_subset_Icc_self ht)
      have hst_pos : 0 < ‖s t‖ := norm_pos_iff.mpr hst_ne
      obtain ⟨sdot, hfd, hdec⟩ := hf_hasDeriv t ht
      rw [hfd.deriv, div_le_iff₀ hst_pos]
      exact hdec
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 Tmax) hf_cont hf_diff hf_le
      0 (Set.left_mem_Icc.mpr hT_nn) Tmax (Set.right_mem_Icc.mpr hT_nn) hT_nn
    have hT_norm : ‖s Tmax‖ ≤ 0 := by
      have hrhs : -η₀ * (Tmax - 0) = -‖s 0‖ := by
        dsimp only [Tmax]
        rw [sub_zero, neg_mul, mul_div_cancel₀ _ hη₀.ne']
      dsimp only [f] at hmvt
      linarith
    have hT_zero : s Tmax = 0 := norm_le_zero_iff.mp hT_norm
    exact hne Tmax (Set.right_mem_Icc.mpr hT_nn) hT_zero

/-- End-to-end sliding-mode control with cohomological feedforward (`thm:control`):
combining the sliding-variable dynamics (`lem:sliding_dyn`), cohomological decomposition
(`cor:exact_rejection`), residual bound (`prop:residual_bound`), Lyapunov dissipation
$V_s(t) = \tfrac{1}{2}\|s(t)\|^2$ with $\dot{V}_s \le -\eta_0 \|s\|$, and finite-time reaching
$T^* \in [0, \|s(0)\|/\eta_0]$. -/
theorem sliding_mode_control_reaching {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m]
    (B : Matrix n m ℍ) (C : Matrix m n ℍ) (D : Matrix n p ℍ) (K : Matrix m m ℍ)
    (hB : Function.Injective B.mulVec) (hG : IsUnit (C * B)) (hK : IsPosDefGain K)
    (L : QuatVec n → QuatVec n → QuatVec n)
    (dω₀ : QuatVec n → QuatVec n → QuatVec n → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (Lnom : QuatVec n → ℝ → QuatVec n)
    (x : ℝ → QuatVec n) (w : ℝ → QuatVec p) (I : ℝ → QuatVec m)
    {Cnc M₀ εStar cB cC cK η₀ : ℝ}
    (hcB : opNormPhi B ≤ cB) (hcC : opNormPhi C ≤ cC) (hcK : 0 ≤ cK)
    (hCnc : 0 ≤ Cnc) (hM₀ : 0 ≤ M₀) (hε : 0 ≤ εStar) (hη₀ : 0 < η₀)
    (hR₀ : ∀ a b c : QuatVec n, ‖jacobiator L a b c - dω₀ a b c‖ ≤ Cnc * ‖a‖ * ‖b‖ * ‖c‖)
    (hcont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I τ)
      (Set.Icc 0 (‖WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I 0‖ / η₀)))
    (hx_in : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      x t ∈ Metric.closedBall (0 : QuatVec n) M₀)
    (hξ_in : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      ξStar (x t, t) ∈
        Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    (hx : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      (WithLp.toLp 2 (C *ᵥ (x t).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I t) ≠ 0 →
      let η := cC * cB * cBplus B * Rmax Cnc M₀ εStar + cK * cC * M₀ + η₀
      let s_t := WithLp.toLp 2 (C *ᵥ (x t).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I t
      let u_t := slidingControlLaw B C hG dω₀ ξStar K η (x t) s_t t
      HasDerivAt x (Lnom (x t) t + deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t +
        WithLp.toLp 2 (B *ᵥ u_t.ofLp) + WithLp.toLp 2 (D *ᵥ (w t).ofLp)) t)
    (hI : ∀ t ∈ Set.Ioo 0
        (‖WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I 0‖ / η₀),
      (WithLp.toLp 2 (C *ᵥ (x t).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I t) ≠ 0 →
      HasDerivAt I
        (WithLp.toLp 2 (C *ᵥ (Lnom (x t) t + WithLp.toLp 2 (D *ᵥ (w t).ofLp)).ofLp)) t) :
    let η := cC * cB * cBplus B * Rmax Cnc M₀ εStar + cK * cC * M₀ + η₀
    let R₀ := fun a b c ↦ jacobiator L a b c - dω₀ a b c
    let s : ℝ → QuatVec m :=
      fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I τ
    (∀ t ∈ Set.Ioo 0 (‖s 0‖ / η₀), s t ≠ 0 →
      let sdot := -(η • quatSgn (s t)) - WithLp.toLp 2 (K *ᵥ (s t).ofLp) +
        WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp)
      HasDerivAt s sdot t ∧
        HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖s τ‖ ^ 2) (quatInner (s t) sdot) t ∧
        quatInner (s t) sdot ≤ -η₀ * ‖s t‖) ∧
    (∃ TStar ∈ Set.Icc 0 (‖s 0‖ / η₀), s TStar = 0) := by
  dsimp only
  let η := cC * cB * cBplus B * Rmax Cnc M₀ εStar + cK * cC * M₀ + η₀
  let R₀ := fun a b c ↦ jacobiator L a b c - dω₀ a b c
  let s : ℝ → QuatVec m :=
    fun τ ↦ WithLp.toLp 2 (C *ᵥ (x τ).ofLp) - WithLp.toLp 2 (C *ᵥ (x 0).ofLp) - I τ
  have hpoint : ∀ t ∈ Set.Ioo 0 (‖s 0‖ / η₀), s t ≠ 0 →
      let sdot := -(η • quatSgn (s t)) - WithLp.toLp 2 (K *ᵥ (s t).ofLp) +
        WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp)
      HasDerivAt s sdot t ∧
        HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖s τ‖ ^ 2) (quatInner (s t) sdot) t ∧
        quatInner (s t) sdot ≤ -η₀ * ‖s t‖ := by
    intro t ht hst
    dsimp only
    let u : ℝ → QuatVec m := fun τ ↦ slidingControlLaw B C hG dω₀ ξStar K η (x τ) (s τ) τ
    have hs_d := sliding_var_deriv B C D x u w Lnom
      (deltaProj B (fun a b _ ↦ L a b) ξStar) I t (hx t ht hst) (hI t ht hst)
    have hrhs := closedLoop_sliding_rhs B C D hB hG L dω₀ ξStar K η (x t) (s t) (w t) t
    have hs_eq : WithLp.toLp 2
        (C *ᵥ (deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t +
          WithLp.toLp 2 (B *ᵥ (u t).ofLp)).ofLp) =
        -(η • quatSgn (s t)) - WithLp.toLp 2 (K *ᵥ (s t).ofLp) +
          WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp) := by
      have hlhs : WithLp.toLp 2
          (C *ᵥ (deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t +
            WithLp.toLp 2 (B *ᵥ (u t).ofLp)).ofLp) =
          WithLp.toLp 2 (C *ᵥ ((deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t).ofLp +
            B *ᵥ (u t).ofLp + D *ᵥ (w t).ofLp)) -
          WithLp.toLp 2 (C *ᵥ (D *ᵥ (w t).ofLp)) := by
        ext q : 1
        change (C *ᵥ ((deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t).ofLp +
          B *ᵥ (u t).ofLp)) q =
          (C *ᵥ ((deltaProj B (fun a b _ ↦ L a b) ξStar (x t) t).ofLp +
            B *ᵥ (u t).ofLp + D *ᵥ (w t).ofLp) - C *ᵥ (D *ᵥ (w t).ofLp)) q
        rw [Matrix.mulVec_add (A := C) _ (D *ᵥ (w t).ofLp), Pi.sub_apply, Pi.add_apply,
          add_sub_cancel_right]
      exact hlhs.trans hrhs
    have hs_deriv : HasDerivAt s
        (-(η • quatSgn (s t)) - WithLp.toLp 2 (K *ᵥ (s t).ofLp) +
          WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp)) t :=
      hs_eq ▸ hs_d
    have hV_deriv : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖s τ‖ ^ 2)
        (quatInner (s t) (-(η • quatSgn (s t)) - WithLp.toLp 2 (K *ᵥ (s t).ofLp) +
          WithLp.toLp 2 ((C * B) *ᵥ (RncB B R₀ ξStar (x t) t).ofLp))) t := by
      have hi := HasDerivAt.inner ℝ hs_deriv hs_deriv
      have hfun : (fun τ ↦ @inner ℝ (QuatVec m) _ (s τ) (s τ)) = fun τ ↦ ‖s τ‖ ^ 2 :=
        funext fun τ ↦ real_inner_self_eq_norm_sq (s τ)
      rw [hfun] at hi
      convert hi.const_mul (1 / 2 : ℝ) using 1
      simp only [quatInner_def, real_inner_comm _ (s t)]
      ring
    have hw_le := norm_G_mulVec_RncB_le B C R₀ ξStar hcB hcC hCnc hM₀ hε hR₀
      (hx_in t ht) (hξ_in t ht)
    have hdec := sliding_lyapunov_deriv_le hK hcK ((opNormPhi_nonneg C).trans hcC) hM₀
      (η₀ := η₀) (s := s t) hw_le
    exact ⟨hs_deriv, hV_deriv, hdec⟩
  refine ⟨hpoint, finite_time_reaching_of_lyapunov_decay s hη₀ hcont fun t ht hst ↦ ?_⟩
  obtain ⟨hd, _, hdec⟩ := hpoint t ht hst
  exact ⟨_, hd, hdec⟩

/-- Filippov forward invariance of the sliding surface $\{s = 0\}$ (`thm:control`):
since $\|\tilde{w}\| \le c_C c_B c_{B^+} R_{\max} < \eta$, the opposing residual
$-\Phi(\tilde{w})$ lies in the Filippov convexification
$\mathrm{co}(\overline{\{-\eta\,\Phi(\mathrm{sgn}_{\mathbb{H}}(s)) : s \in \mathbb{H}^m\}})$,
so $0 \in \mathrm{co}(\overline{\{-\eta\,\Phi(\mathrm{sgn}_{\mathbb{H}}(s)) + \Phi(\tilde{w})\}})$.
-/
theorem sliding_surface_filippov_invariance {m : Type*} [Fintype m] [Nonempty m]
    {wbound cK cC M₀ η₀ : ℝ}
    (hwbound : 0 ≤ wbound) (hcK : 0 ≤ cK) (hcC : 0 ≤ cC) (hM₀ : 0 ≤ M₀) (hη₀ : 0 < η₀)
    {wtilde : QuatVec m} (hw : ‖wtilde‖ ≤ wbound) :
    -(phiVec m wtilde) ∈
      convexHull ℝ (closure (Set.range fun s : QuatVec m ↦
        -(wbound + cK * cC * M₀ + η₀) • phiVec m (quatSgn s))) := by
  have hη : 0 ≤ wbound + cK * cC * M₀ + η₀ := by
    have h1 : 0 ≤ cK * cC * M₀ := mul_nonneg (mul_nonneg hcK hcC) hM₀
    linarith
  have hw_le : ‖phiVec m wtilde‖ ≤ wbound + cK * cC * M₀ + η₀ := by
    rw [(phiVec m).norm_map]
    have h1 : 0 ≤ cK * cC * M₀ := mul_nonneg (mul_nonneg hcK hcC) hM₀
    linarith
  exact neg_mem_convexHull_filippov_sgn hη hw_le

end SlidingModeControl

end Papers.arxiv_2605_28385
