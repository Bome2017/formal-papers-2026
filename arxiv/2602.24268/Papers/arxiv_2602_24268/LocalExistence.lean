module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   Juan Giribet, Efstratios Stratoglou, "Virtual Constraint for a Quadrotor UAV Enforcing a
   Body-Axis Pointing Direction", arXiv:2602.24268 (v1), https://arxiv.org/abs/2602.24268.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24268.VirtualConstraints

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Existence of Closed-Loop Quadrotor Trajectories via Picard--Lindelöf

Local existence of closed-loop solutions to the quadrotor equations of motion on
$\mathrm{SE}(3) \times \mathfrak{se}(3)$ for arbitrary $C^1$ state-feedback laws
$(f, \tau)$, proved from Mathlib's Cauchy--Lindelöf / Picard--Lindelöf theorem
(`IsPicardLindelof.of_contDiffAt_one`) under standard Lean axioms.

To avoid matrix-norm instance diamonds on `Matrix (Fin 3) (Fin 3) ℝ`, the ODE is formulated on
the plain product-and-function Banach space
`QuadRawState = (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)`.
Along any integral curve starting at $R_0 \in \mathrm{SO}(3)$, skew-symmetry of
$\widehat{\Omega(t)}$ implies $\frac{d}{dt}(R(t) R(t)^\top) = 0$ and continuity of
$t \mapsto \det R(t)$ preserves $\det R(t) = 1$, keeping $R(t) \in \mathrm{SO}(3)$ and confining
the trajectory to any prescribed neighborhood $U$ of the initial state on $[0, T]$ for some
$T > 0$.

## Main declarations

- **Ambient Banach state space & vector field**:
  `Papers.arxiv_2602_24268.QuadRawState`,
  `Papers.arxiv_2602_24268.quadClosedLoopField`,
  `Papers.arxiv_2602_24268.quadClosedLoopField_def`.
- **$C^1$ regularity helpers**:
  `Papers.arxiv_2602_24268.contDiffAt_radialDist_inv`,
  `Papers.arxiv_2602_24268.contDiffAt_unitRadial`,
  `Papers.arxiv_2602_24268.contDiffAt_quadClosedLoopField`.
- **Main local existence theorem**:
  `Papers.arxiv_2602_24268.exists_local_quadrotor_solution_of_contDiffAt`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Sections II &
III-D):
- Closed-loop ODE existence for smooth / $C^1$ state-feedback controllers $(f, \tau)$ on the
  feasible open set $\mathcal{M}_0 = \{(R, p) \in \mathrm{SE}(3) : e_3^\top R e_3 \neq 0,\,
  p \neq 0\}$.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Ambient Banach state space and closed-loop quadrotor vector field -/

section ClosedLoopVectorField

/-- Plain function/product representation of the quadrotor state `(R, p, Ω, v)` on
`(Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)`, equipping the state space
with canonical `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` instances without
matrix-norm instance diamonds. -/
abbrev QuadRawState : Type :=
  (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Autonomous closed-loop quadrotor vector field on `QuadRawState` driven by state-feedback
thrust `fLaw` and body torque `τLaw`:
$$\dot R = R\widehat\Omega, \quad \dot p = v, \quad
\dot\Omega = J^{-1}(\tau(x) - \Omega \times J\Omega), \quad
\dot v = \frac{f(x)}{m} R e_2 - g e_2.$$ -/
noncomputable def quadClosedLoopField (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ)
    (x : QuadRawState) : QuadRawState :=
  (fun i j ↦ (Matrix.of x.1 * TauCeti.crossProductMatrix ℝ x.2.2.1) i j,
   x.2.2.2,
   Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ
     (τLaw x - x.2.2.1 ⨯₃ (Matrix.diagonal J *ᵥ x.2.2.1)),
   (fLaw x / m) • (Matrix.of x.1 *ᵥ stdBasis 2) - g • stdBasis 2)

/-- Definitional unfolding of `quadClosedLoopField`. -/
theorem quadClosedLoopField_def (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ) :
    quadClosedLoopField m g J fLaw τLaw = fun x : QuadRawState ↦
      (fun i j ↦ (Matrix.of x.1 * TauCeti.crossProductMatrix ℝ x.2.2.1) i j,
       x.2.2.2,
       Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ
         (τLaw x - x.2.2.1 ⨯₃ (Matrix.diagonal J *ᵥ x.2.2.1)),
       (fLaw x / m) • (Matrix.of x.1 *ᵥ stdBasis 2) - g • stdBasis 2) := rfl

/-- First component ($\dot R = R\widehat\Omega$) of `quadClosedLoopField`. -/
@[simp]
theorem quadClosedLoopField_fst (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ) (x : QuadRawState)
    (i j : Fin 3) :
    (quadClosedLoopField m g J fLaw τLaw x).1 i j =
      (Matrix.of x.1 * TauCeti.crossProductMatrix ℝ x.2.2.1) i j := rfl

/-- Position derivative component ($\dot p = v$) of `quadClosedLoopField`. -/
@[simp]
theorem quadClosedLoopField_snd_fst (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ) (x : QuadRawState) :
    (quadClosedLoopField m g J fLaw τLaw x).2.1 = x.2.2.2 := rfl

/-- Angular acceleration component ($\dot\Omega$) of `quadClosedLoopField`. -/
@[simp]
theorem quadClosedLoopField_snd_snd_fst (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ) (x : QuadRawState) :
    (quadClosedLoopField m g J fLaw τLaw x).2.2.1 =
      Matrix.diagonal (fun k ↦ (J k)⁻¹) *ᵥ
        (τLaw x - x.2.2.1 ⨯₃ (Matrix.diagonal J *ᵥ x.2.2.1)) := rfl

/-- Linear acceleration component ($\dot v$) of `quadClosedLoopField`. -/
@[simp]
theorem quadClosedLoopField_snd_snd_snd (m g : ℝ) (J : Fin 3 → ℝ)
    (fLaw : QuadRawState → ℝ) (τLaw : QuadRawState → Fin 3 → ℝ) (x : QuadRawState) :
    (quadClosedLoopField m g J fLaw τLaw x).2.2.2 =
      (fLaw x / m) • (Matrix.of x.1 *ᵥ stdBasis 2) - g • stdBasis 2 := rfl

end ClosedLoopVectorField

/-! ### 2. $C^1$ regularity helpers for radial terms and the closed-loop field -/

section RegularityHelpers

private lemma contDiffAt_pos_coord (x₀ : QuadRawState) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.1 i) x₀ :=
  contDiffAt_pi.mp contDiffAt_snd.fst i

private lemma contDiffAt_radialDist {x₀ : QuadRawState} (hp₀ : x₀.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : QuadRawState ↦ radialDist x.2.1) x₀ := by
  have hdot : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.1 ⬝ᵥ x.2.1) x₀ := by
    simp only [dotProduct]
    exact ContDiffAt.sum fun i _ ↦ (contDiffAt_pos_coord x₀ i).mul (contDiffAt_pos_coord x₀ i)
  have hne : x₀.2.1 ⬝ᵥ x₀.2.1 ≠ 0 := by
    rw [← radialDist_sq]
    exact pow_ne_zero 2 ((radialDist_pos_iff x₀.2.1).mpr hp₀).ne'
  have hsqrt := hdot.sqrt hne
  have hfn : (fun x : QuadRawState ↦ radialDist x.2.1) =
      (fun x : QuadRawState ↦ Real.sqrt (x.2.1 ⬝ᵥ x.2.1)) :=
    funext fun x ↦ radialDist_eq_sqrt_dotProduct x.2.1
  rwa [hfn]

/-- Away from $p_0 = 0$, the inverse radial distance $x \mapsto \|p\|^{-1}$ is $C^1$ at $x_0$. -/
theorem contDiffAt_radialDist_inv {x₀ : QuadRawState} (hp₀ : x₀.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : QuadRawState ↦ (radialDist x.2.1)⁻¹) x₀ :=
  (contDiffAt_radialDist hp₀).inv ((radialDist_pos_iff x₀.2.1).mpr hp₀).ne'

/-- Away from $p_0 = 0$, the unit radial vector $x \mapsto p / \|p\|$ is $C^1$ at $x_0$. -/
theorem contDiffAt_unitRadial {x₀ : QuadRawState} (hp₀ : x₀.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : QuadRawState ↦ unitRadial x.2.1) x₀ := by
  have hfn : (fun x : QuadRawState ↦ unitRadial x.2.1) =
      (fun x : QuadRawState ↦ (radialDist x.2.1)⁻¹ • x.2.1) :=
    funext fun x ↦ unitRadial_def x.2.1
  rw [hfn]
  exact (contDiffAt_radialDist_inv hp₀).smul contDiffAt_snd.fst

private lemma contDiffAt_crossProductMatrix_entry {ω : QuadRawState → Fin 3 → ℝ}
    {x₀ : QuadRawState} (hω : ContDiffAt ℝ 1 ω x₀) (k j : Fin 3) :
    ContDiffAt ℝ 1 (fun x ↦ TauCeti.crossProductMatrix ℝ (ω x) k j) x₀ := by
  fin_cases k <;> fin_cases j <;>
    simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  · exact contDiffAt_const
  · exact (contDiffAt_pi.mp hω 2).neg
  · exact contDiffAt_pi.mp hω 1
  · exact contDiffAt_pi.mp hω 2
  · exact contDiffAt_const
  · exact (contDiffAt_pi.mp hω 0).neg
  · exact (contDiffAt_pi.mp hω 1).neg
  · exact contDiffAt_pi.mp hω 0
  · exact contDiffAt_const

private lemma contDiffAt_cross {u v : QuadRawState → Fin 3 → ℝ} {x₀ : QuadRawState}
    (hu : ContDiffAt ℝ 1 u x₀) (hv : ContDiffAt ℝ 1 v x₀) :
    ContDiffAt ℝ 1 (fun x ↦ u x ⨯₃ v x) x₀ := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact ((contDiffAt_pi.mp hu 1).mul (contDiffAt_pi.mp hv 2)).sub
      ((contDiffAt_pi.mp hu 2).mul (contDiffAt_pi.mp hv 1))
  · exact ((contDiffAt_pi.mp hu 2).mul (contDiffAt_pi.mp hv 0)).sub
      ((contDiffAt_pi.mp hu 0).mul (contDiffAt_pi.mp hv 2))
  · exact ((contDiffAt_pi.mp hu 0).mul (contDiffAt_pi.mp hv 1)).sub
      ((contDiffAt_pi.mp hu 1).mul (contDiffAt_pi.mp hv 0))

/-- If the feedback laws `fLaw` and `τLaw` are $C^1$ at $x_0$, then the autonomous closed-loop
quadrotor vector field `quadClosedLoopField m g J fLaw τLaw` is $C^1$ at $x_0$. -/
theorem contDiffAt_quadClosedLoopField {m g : ℝ} {J : Fin 3 → ℝ}
    {fLaw : QuadRawState → ℝ} {τLaw : QuadRawState → Fin 3 → ℝ} {x₀ : QuadRawState}
    (hf : ContDiffAt ℝ 1 fLaw x₀) (hτ : ContDiffAt ℝ 1 τLaw x₀) :
    ContDiffAt ℝ 1 (quadClosedLoopField m g J fLaw τLaw) x₀ := by
  rw [quadClosedLoopField_def]
  have hR : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.1) x₀ := contDiffAt_fst
  have hΩ : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.1) x₀ := contDiffAt_snd.snd.fst
  have hv : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.2) x₀ := contDiffAt_snd.snd.snd
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk hv (ContDiffAt.prodMk ?_ ?_))
  · rw [contDiffAt_pi]
    intro i
    rw [contDiffAt_pi]
    intro j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffAt.sum fun k _ ↦
      (contDiffAt_pi.mp (contDiffAt_pi.mp hR i) k).mul
        (contDiffAt_crossProductMatrix_entry hΩ k j)
  · rw [contDiffAt_pi]
    intro i
    simp only [Matrix.mulVec_diagonal]
    have hJΩ : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ Matrix.diagonal J *ᵥ x.2.2.1) x₀ := by
      rw [contDiffAt_pi]
      intro k
      simp only [Matrix.mulVec_diagonal]
      exact contDiffAt_const.mul (contDiffAt_pi.mp hΩ k)
    have hdiff : ContDiffAt ℝ 1
        (fun x : QuadRawState ↦ τLaw x - x.2.2.1 ⨯₃ (Matrix.diagonal J *ᵥ x.2.2.1)) x₀ :=
      hτ.sub (contDiffAt_cross hΩ hJΩ)
    exact contDiffAt_const.mul (contDiffAt_pi.mp hdiff i)
  · have hb2 : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ Matrix.of x.1 *ᵥ stdBasis 2) x₀ := by
      rw [contDiffAt_pi]
      intro i
      simp only [mulVec_stdBasis, Matrix.col_apply, Matrix.of_apply]
      exact contDiffAt_pi.mp (contDiffAt_pi.mp hR i) 2
    exact ((hf.div_const m).smul hb2).sub contDiffAt_const

end RegularityHelpers

/-! ### 3. Local existence of closed-loop trajectories on $\mathrm{SO}(3) \times \mathbb{R}^9$ -/

section LocalExistenceTheorem

private lemma orthogonalGroup_of_deriv_mul_crossProductMatrix {ε : ℝ} (hε : 0 < ε)
    {Rraw : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hR0 : Rraw 0 ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hderiv : ∀ t ∈ Set.Ioo (-ε) ε, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ Rraw s i j) ((Rraw t * TauCeti.crossProductMatrix ℝ (Ω t)) i j) t) :
    ∀ t ∈ Set.Ioo (-ε) ε, Rraw t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hprod_deriv : ∀ t ∈ Set.Ioo (-ε) ε, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ (Rraw s * (Rraw s)ᵀ) i j) 0 t := by
    intro t ht i j
    have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 3, Rraw s i k * Rraw s j k)
        (∑ k : Fin 3,
          ((Rraw t * TauCeti.crossProductMatrix ℝ (Ω t)) i k * Rraw t j k +
            Rraw t i k * (Rraw t * TauCeti.crossProductMatrix ℝ (Ω t)) j k)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hderiv t ht i k).mul (hderiv t ht j k)
    have hfn : (fun s ↦ (Rraw s * (Rraw s)ᵀ) i j) =
        (fun s ↦ ∑ k : Fin 3, Rraw s i k * Rraw s j k) := by
      ext s
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfn]
    refine hsum.congr_deriv ?_
    let A := TauCeti.crossProductMatrix ℝ (Ω t)
    have hskew : Aᵀ = -A := TauCeti.transpose_crossProductMatrix (Ω t)
    have hzero : Rraw t * A * (Rraw t)ᵀ + Rraw t * (Rraw t * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        add_neg_cancel]
    have hij := congrFun (congrFun hzero i) j
    simp only [A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply] at hij
    rw [Finset.sum_add_distrib]
    convert hij using 2
    all_goals simp only [Matrix.mul_apply]
  intro t ht
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hconst := (convex_Ioo (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs ↦ (hprod_deriv s hs i j).hasDerivWithinAt) (fun _ _ ↦ by simp) ht h0
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have h0_eq : (Rraw 0 * (Rraw 0)ᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hR0]
  exact hconst.symm.trans h0_eq

private lemma specialOrthogonalGroup_of_orthogonalGroup {ε : ℝ} (hε : 0 < ε)
    {Rraw : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hR0 : Rraw 0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hderiv : ∀ t ∈ Set.Ioo (-ε) ε, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ Rraw s i j) ((Rraw t * TauCeti.crossProductMatrix ℝ (Ω t)) i j) t) :
    ∀ t ∈ Set.Ioo (-ε) ε, Rraw t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have horth := orthogonalGroup_of_deriv_mul_crossProductMatrix hε hR0.1 hderiv
  have hent : ∀ i j : Fin 3, ContinuousOn (fun s ↦ Rraw s i j) (Set.Ioo (-ε) ε) :=
    fun i j t ht ↦ (hderiv t ht i j).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ (Rraw s).det) (Set.Ioo (-ε) ε) := by
    simp_rw [Matrix.det_fin_three]
    repeat
      first
      | apply ContinuousOn.add
      | apply ContinuousOn.neg
      | apply ContinuousOn.mul
      | exact hent _ _
  intro t ht
  refine ⟨horth t ht, ?_⟩
  have hsq : (Rraw t).det * (Rraw t).det = 1 := by
    have hmul : Rraw t * (Rraw t)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (horth t ht)
    have hdet := congrArg Matrix.det hmul
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using hdet
  rcases mul_self_eq_one_iff.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hdet0 : (Rraw 0).det = 1 := hR0.2
    have h0_ex : ∃ s ∈ Set.Ioo (-ε) ε, (Rraw s).det = 0 := by
      rcases le_total t 0 with hle | hle
      · have hsub : Set.Icc t 0 ⊆ Set.Ioo (-ε) ε := fun s hs ↦
          ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hε⟩
        have hmem : (0 : ℝ) ∈ Set.Icc ((Rraw t).det) ((Rraw 0).det) := by
          rw [hneg, hdet0]; constructor <;> norm_num
        obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc hle (hcont.mono hsub) hmem
        exact ⟨s, hsub hs_mem, hs0⟩
      · have hsub : Set.Icc 0 t ⊆ Set.Ioo (-ε) ε := fun s hs ↦
          ⟨lt_of_lt_of_le h0.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have hmem : (0 : ℝ) ∈ Set.Icc ((Rraw t).det) ((Rraw 0).det) := by
          rw [hneg, hdet0]; constructor <;> norm_num
        obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc' hle (hcont.mono hsub) hmem
        exact ⟨s, hsub hs_mem, hs0⟩
    obtain ⟨s, hs_mem, hs0⟩ := h0_ex
    have hmul : Rraw s * (Rraw s)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (horth s hs_mem)
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, hs0, mul_zero] at hdet
    exact zero_ne_one hdet

/-- **Local existence of closed-loop quadrotor trajectories**: given nonzero mass $m \neq 0$,
nonsingular diagonal inertia $J_k \neq 0$, state-feedback laws $(f, \tau)$ that are $C^1$ at
$(R_0, p_0, \Omega_0, v_0)$, and an open/neighborhood set $U \in \mathcal{N}((R_0, p_0, \Omega_0,
v_0))$, there exists $T > 0$ and a closed-loop quadrotor solution $(R, p, \Omega, v)$ on $[0, T]$
initialized at $(R_0, p_0, \Omega_0, v_0)$ that stays in $U$ for all $t \in [0, T]$. -/
theorem exists_local_quadrotor_solution_of_contDiffAt {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ : ∀ k, J k ≠ 0)
    {fLaw : QuadRawState → ℝ} {τLaw : QuadRawState → Fin 3 → ℝ}
    {R₀ : SO3} {p₀ Ω₀ v₀ : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 1 fLaw (R₀.1, p₀, Ω₀, v₀))
    (hτ : ContDiffAt ℝ 1 τLaw (R₀.1, p₀, Ω₀, v₀))
    {U : Set QuadRawState} (hU : U ∈ nhds (R₀.1, p₀, Ω₀, v₀)) :
    ∃ (T : ℝ) (_ : 0 < T) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      R 0 = R₀ ∧ p 0 = p₀ ∧ Ω 0 = Ω₀ ∧ v 0 = v₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ((R t).1, p t, Ω t, v t) ∈ U) ∧
      IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
        (fun t ↦ fLaw ((R t).1, p t, Ω t, v t))
        (fun t ↦ τLaw ((R t).1, p t, Ω t, v t)) := by
  let x₀ : QuadRawState := (R₀.1, p₀, Ω₀, v₀)
  let F : QuadRawState → QuadRawState := quadClosedLoopField m g J fLaw τLaw
  have hF : ContDiffAt ℝ 1 F x₀ := contDiffAt_quadClosedLoopField hf hτ
  obtain ⟨ε, hε, _, r, _, _, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨α, hα0, hα_within⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hα_within
  have hα_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (F (α t)) t := fun t ht ↦
    (hα_within t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let Rraw : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ Matrix.of (α t).1
  have hRraw_deriv : ∀ t ∈ Set.Ioo (-ε) ε, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ Rraw s i j)
        ((Rraw t * TauCeti.crossProductMatrix ℝ (α t).2.2.1) i j) t := by
    intro t ht i j
    have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hα_deriv t ht).fst i) j
    simpa [Rraw, F] using hd
  have hR0_so : Rraw 0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have h0 : Rraw 0 = R₀.1 := by
      ext i j
      simp [Rraw, hα0, x₀]
    rw [h0]
    exact R₀.2
  have hSO3 : ∀ t ∈ Set.Ioo (-ε) ε, Rraw t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    specialOrthogonalGroup_of_orthogonalGroup hε hR0_so hRraw_deriv
  let R : ℝ → SO3 := fun t ↦ if h : t ∈ Set.Ioo (-ε) ε then ⟨Rraw t, hSO3 t h⟩ else R₀
  let p : ℝ → Fin 3 → ℝ := fun t ↦ (α t).2.1
  let Ω : ℝ → Fin 3 → ℝ := fun t ↦ (α t).2.2.1
  let v : ℝ → Fin 3 → ℝ := fun t ↦ (α t).2.2.2
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hcont0 : ContinuousAt α 0 := (hα_deriv 0 h0_mem).continuousAt
  have hU_nhds0 : α ⁻¹' U ∈ nhds (0 : ℝ) := by
    have hU' : U ∈ nhds x₀ := hU
    refine hcont0.preimage_mem_nhds ?_
    rwa [hα0]
  obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hU_nhds0
  let T : ℝ := min (ε / 2) (δ / 2)
  have hT_pos : 0 < T := lt_min (half_pos hε) (half_pos hδ)
  have hIcc_Ioo : Set.Icc (0 : ℝ) T ⊆ Set.Ioo (-ε) ε := fun t ht ↦
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) ht.1,
     lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hε)⟩
  have hIcc_ball : Set.Icc (0 : ℝ) T ⊆ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hδ)
  have hR_eq_on : ∀ t ∈ Set.Ioo (-ε) ε, (R t).1 = Rraw t := fun t ht ↦ by
    simp only [R, ht, ↓reduceDIte]
  have htuple_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ((R t).1, p t, Ω t, v t) = α t := fun t ht ↦ by
    have hRt : (R t).1 = Rraw t := hR_eq_on t (hIcc_Ioo ht)
    refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_) (Prod.ext rfl (Prod.ext rfl rfl))
    rw [hRt]
    rfl
  refine ⟨T, hT_pos, R, p, Ω, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [hR_eq_on 0 h0_mem]
    simp [Rraw, hα0, x₀]
  · simp [p, hα0, x₀]
  · simp [Ω, hα0, x₀]
  · simp [v, hα0, x₀]
  · intro t ht
    rw [htuple_eq t ht]
    exact hball_U (hIcc_ball ht)
  · refine ⟨fun t ht ↦ ⟨?_, fun i j ↦ ?_⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hp_deriv : HasDerivAt p (F (α t)).2.1 t := (hα_deriv t (hIcc_Ioo ht)).snd.fst
      simpa [F] using hp_deriv
    · have ht_ioo : t ∈ Set.Ioo (-ε) ε := hIcc_Ioo ht
      have hev : (fun s ↦ (R s).1 i j) =ᶠ[nhds t] (fun s ↦ Rraw s i j) := by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
        rw [hR_eq_on s hs]
      have hderiv_R := (hRraw_deriv t ht_ioo i j).congr_of_eventuallyEq hev
      simpa [Ω, hR_eq_on t ht_ioo] using hderiv_R
    · have ht_ioo : t ∈ Set.Ioo (-ε) ε := hIcc_Ioo ht
      have hv_deriv : HasDerivAt v (F (α t)).2.2.2 t := (hα_deriv t ht_ioo).snd.snd.snd
      have hmv := HasDerivAt.const_smul m hv_deriv
      refine hmv.congr_deriv ?_
      have hRt : (R t).1 = Rraw t := hR_eq_on t ht_ioo
      have hf_eq : fLaw ((R t).1, p t, Ω t, v t) = fLaw (α t) := congrArg fLaw (htuple_eq t ht)
      dsimp only
      rw [hf_eq, bodyAxis_def, hRt]
      simp only [F, quadClosedLoopField_snd_snd_snd, Rraw]
      rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hm]
    · have ht_ioo : t ∈ Set.Ioo (-ε) ε := hIcc_Ioo ht
      have hΩ_deriv : HasDerivAt Ω (F (α t)).2.2.1 t := (hα_deriv t ht_ioo).snd.snd.fst
      have hJΩ := Dynamics.hasDerivAt_const_mulVec (Matrix.diagonal J) hΩ_deriv
      refine hJΩ.congr_deriv ?_
      have hτ_eq : τLaw ((R t).1, p t, Ω t, v t) = τLaw (α t) := congrArg τLaw (htuple_eq t ht)
      dsimp only
      rw [hτ_eq]
      simp only [F, quadClosedLoopField_snd_snd_fst, Ω]
      ext k
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hJ k),
        one_mul]

end LocalExistenceTheorem

end Papers.arxiv_2602_24268
