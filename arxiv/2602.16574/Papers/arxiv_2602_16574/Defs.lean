module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1NodalInterp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions, Standing Assumptions, Continuous and Discrete Finite-Horizon Formulations

Core mathematical definitions and standing hypotheses for the finite-horizon optimal control
problem and its semi-Lagrangian $P_1$ finite element discretization from de Frutos and Novo
(*Optimal bounds for numerical approximations of finite horizon problems based on dynamic
programming approach*, `arXiv:2602.16574v1`):

1. **Euclidean / sup-norm bridges**: `supNorm`, `supNorm_le_norm`, `norm_le_sqrt_mul_supNorm`.
2. **Standing assumptions** (`\eqref{conti_f}`–`\eqref{lip_g}`, `\eqref{invariance}`, `(CA)`):
   `IsDynBounded`, `IsCostBounded`, `IsDynStateLip`, `IsDynTimeLip`, `IsDynCtrlLip`,
   `IsCostStateLip`, `IsCostTimeLip`, `IsCostCtrlLip`, `IsFinalCostLip`, `IsInwardDyn`,
   `HasConvexDynCostImage`.
3. **Continuous problem (`\eqref{sys}`–`\eqref{value}`)**: `IsAdmissibleCtrl`,
   `IsStateTrajectory`, `continuousTrajectory`, `continuousCostOf`, `continuousCost`,
   `continuousValue`.
4. **Piecewise-constant controls & discrete semi-Lagrangian scheme
   (`\eqref{fully_discrete}`–`(CA)`)**:
   `hstep`, `gridTime`, `deltaH`, `pcControl`, `interpDyn`, `interpCost`, `interpFinal`,
   `IsDiscreteCtrl`, `discreteStep`, `discreteTraj`, `discreteTraj_mem_closure`, `discreteCost`,
   `discreteCost_N`, `discreteCost_step`, `discreteCostPaper`, `discreteValueW`,
   `discreteValueW_N`, `discreteValueWPaper`, `fullyDiscreteVFromEnd`, `fullyDiscreteV`.

## Source correspondence

* `finite_horizon_rev.tex`:
  * `\eqref{sys}`, `\eqref{cost}`, `\eqref{value}`, `\eqref{conti_f}`–`\eqref{lip_g}`
  * `\eqref{invariance}`, `\eqref{fully_discrete}`, `\eqref{eq:funcional_fd}`,
    `\eqref{eq:eulerb}`, `\eqref{interb}`, `\eqref{eq:cha}`, `(CA)`, `\eqref{laLu}`.

## Formalization Notes

See `Papers/arxiv_2602_16574/Errata.lean` and `README.md#formalization-notes`. Here both the
repaired discrete cost `discreteCost` (`\delta_h^{N-n}` terminal weight) and the literal paper
expression `discreteCostPaper` (`e^{-\lambda(T - t_n)}` terminal weight) are defined.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Sup-Norm Bridges and $P_1$ Nodal Interpolation Helpers -/

section NormAndInterpHelpers

/-- Vector sup-norm `‖x‖_∞ = max_i |x_i|` on `EuclideanSpace ℝ (Fin d)`. -/
def supNorm {d : ℕ} (x : Euc[d]) : ℝ := ‖(x.ofLp : Fin d → ℝ)‖

theorem supNorm_def {d : ℕ} (x : Euc[d]) : supNorm x = ‖(x.ofLp : Fin d → ℝ)‖ := by rfl

theorem supNorm_nonneg {d : ℕ} (x : Euc[d]) : 0 ≤ supNorm x := by
  rw [supNorm_def]; exact norm_nonneg _

theorem abs_ofLp_le_supNorm {d : ℕ} (x : Euc[d]) (i : Fin d) : |x.ofLp i| ≤ supNorm x := by
  rw [supNorm_def, ← Real.norm_eq_abs]
  exact norm_le_pi_norm x.ofLp i

theorem supNorm_le_iff {d : ℕ} {x : Euc[d]} {c : ℝ} (hc : 0 ≤ c) :
    supNorm x ≤ c ↔ ∀ i : Fin d, |x.ofLp i| ≤ c := by
  rw [supNorm_def, pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_eq_abs]

theorem supNorm_le_norm {d : ℕ} (x : Euc[d]) : supNorm x ≤ ‖x‖ := by
  refine (supNorm_le_iff (norm_nonneg x)).mpr fun i ↦ ?_
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

theorem norm_le_sqrt_mul_supNorm {d : ℕ} (x : Euc[d]) : ‖x‖ ≤ Real.sqrt d * supNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) * supNorm x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖x.ofLp i‖ ^ 2
        ≤ ∑ _ : Fin d, supNorm x ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_of_nonneg (supNorm_nonneg x), abs_abs]
          exact abs_ofLp_le_supNorm x i
      _ = (d : ℝ) * supNorm x ^ 2 := by simp [nsmul_eq_mul]
  calc ‖x‖
      = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt ((d : ℝ) * supNorm x ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * supNorm x := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (supNorm_nonneg x)]

/-- Piecewise-affine $P_1$ nodal interpolation reproduces the identity map on `closure Ω`. -/
theorem p1NodalInterp_id {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {x : Euc[d]} (hx : x ∈ closure Ω) :
    p1NodalInterp hmesh htri (id : Euc[d] → Euc[d]) x = x := by
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  rw [p1NodalInterp_eq_sum_on_simplex _ hT hxT]
  have hcomb := (simplexAffineBasis T).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    ((simplexAffineBasis T).sum_coord_apply_eq_one x)] at hcomb
  simpa only [barycentricCoord_def, simplexAffineBasis_apply, id_eq] using hcomb

end NormAndInterpHelpers

/-! ### 2. Standing Problem Assumptions (`\eqref{conti_f}`–`\eqref{lip_g}`, `\eqref{invariance}`,
`(CA)`) -/

section StandingAssumptions

variable {d m : ℕ}

/-- Continuity and sup-norm boundedness `\eqref{conti_f}` of the state dynamics `f`. -/
def IsDynBounded (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (U : Set Euc[m])
    (t₀ T Mf : ℝ) : Prop :=
  ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) ∧
    ∀ x : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, supNorm (f x u s) ≤ Mf

theorem isDynBounded_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Mf : ℝ} :
    IsDynBounded f U t₀ T Mf ↔
      ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ f p.1 p.2.1 p.2.2)
          (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) ∧
        ∀ x : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, supNorm (f x u s) ≤ Mf := by
  rfl

theorem IsDynBounded.continuousOn {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Mf : ℝ} (h : IsDynBounded f U t₀ T Mf) :
    ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) :=
  (isDynBounded_iff.mp h).1

theorem IsDynBounded.supNorm_le {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Mf : ℝ} (h : IsDynBounded f U t₀ T Mf) (x : Euc[d]) {u : Euc[m]} (hu : u ∈ U)
    {s : ℝ} (hs : s ∈ Set.Icc t₀ T) :
    supNorm (f x u s) ≤ Mf :=
  (isDynBounded_iff.mp h).2 x u hu s hs

theorem IsDynBounded.norm_le {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Mf : ℝ} (h : IsDynBounded f U t₀ T Mf) (x : Euc[d]) {u : Euc[m]} (hu : u ∈ U)
    {s : ℝ} (hs : s ∈ Set.Icc t₀ T) :
    ‖f x u s‖ ≤ Real.sqrt d * Mf :=
  (norm_le_sqrt_mul_supNorm _).trans
    (mul_le_mul_of_nonneg_left (h.supNorm_le x hu hs) (Real.sqrt_nonneg _))

theorem IsDynBounded.Mf_nonneg {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Mf : ℝ} (h : IsDynBounded f U t₀ T Mf) (hU : U.Nonempty) (ht : t₀ ≤ T) :
    0 ≤ Mf := by
  obtain ⟨u, hu⟩ := hU
  exact (supNorm_nonneg _).trans (h.supNorm_le 0 hu (left_mem_Icc.mpr ht))

/-- Continuity and boundedness `\eqref{conti_g}` of the running and terminal costs `L`, `g`. -/
def IsCostBounded (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) (U : Set Euc[m])
    (t₀ T ML Mg : ℝ) : Prop :=
  ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ L p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) ∧
    Continuous g ∧
    (∀ x : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, |L x u s| ≤ ML) ∧
    ∀ x : Euc[d], |g x| ≤ Mg

theorem isCostBounded_iff {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]}
    {t₀ T ML Mg : ℝ} :
    IsCostBounded L g U t₀ T ML Mg ↔
      ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ L p.1 p.2.1 p.2.2)
          (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) ∧
        Continuous g ∧
        (∀ x : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, |L x u s| ≤ ML) ∧
        ∀ x : Euc[d], |g x| ≤ Mg := by
  rfl

theorem IsCostBounded.continuousOn_L {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg) :
    ContinuousOn (fun p : Euc[d] × Euc[m] × ℝ ↦ L p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ U ×ˢ Set.Icc t₀ T) :=
  (isCostBounded_iff.mp h).1

theorem IsCostBounded.continuous_g {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg) :
    Continuous g :=
  (isCostBounded_iff.mp h).2.1

theorem IsCostBounded.abs_L_le {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg)
    (x : Euc[d]) {u : Euc[m]} (hu : u ∈ U) {s : ℝ} (hs : s ∈ Set.Icc t₀ T) :
    |L x u s| ≤ ML :=
  (isCostBounded_iff.mp h).2.2.1 x u hu s hs

theorem IsCostBounded.abs_g_le {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg) (x : Euc[d]) :
    |g x| ≤ Mg :=
  (isCostBounded_iff.mp h).2.2.2 x

theorem IsCostBounded.ML_nonneg {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg)
    (hU : U.Nonempty) (ht : t₀ ≤ T) : 0 ≤ ML := by
  obtain ⟨u, hu⟩ := hU
  exact (abs_nonneg _).trans (h.abs_L_le 0 hu (left_mem_Icc.mpr ht))

theorem IsCostBounded.Mg_nonneg {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg : ℝ} (h : IsCostBounded L g U t₀ T ML Mg) : 0 ≤ Mg :=
  (abs_nonneg _).trans (h.abs_g_le 0)

/-- State Lipschitz condition `\eqref{lip_f_1}` for the dynamics `f`. -/
def IsDynStateLip (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (U : Set Euc[m]) (t₀ T Lf : ℝ) : Prop :=
  ∀ x y : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, ‖f x u s - f y u s‖ ≤ Lf * ‖x - y‖

theorem isDynStateLip_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Lf : ℝ} :
    IsDynStateLip f U t₀ T Lf ↔
      ∀ x y : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, ‖f x u s - f y u s‖ ≤ Lf * ‖x - y‖ := by
  rfl

theorem IsDynStateLip.nonneg [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Lf : ℝ} (h : IsDynStateLip f U t₀ T Lf) (hU : U.Nonempty) (ht : t₀ ≤ T) :
    0 ≤ Lf := by
  obtain ⟨u, hu⟩ := hU
  let e : Euc[d] := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := (isDynStateLip_iff.mp h) e 0 u hu t₀ (left_mem_Icc.mpr ht)
  rw [sub_zero, he, mul_one] at h1
  exact (norm_nonneg _).trans h1

/-- Time Lipschitz condition `\eqref{lip_f_2}` for the dynamics `f`. -/
def IsDynTimeLip (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (U : Set Euc[m]) (t₀ T Lf : ℝ) : Prop :=
  ∀ x : Euc[d], ∀ u ∈ U, ∀ s₁ ∈ Set.Icc t₀ T, ∀ s₂ ∈ Set.Icc t₀ T,
    ‖f x u s₁ - f x u s₂‖ ≤ Lf * |s₁ - s₂|

theorem isDynTimeLip_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Lf : ℝ} :
    IsDynTimeLip f U t₀ T Lf ↔
      ∀ x : Euc[d], ∀ u ∈ U, ∀ s₁ ∈ Set.Icc t₀ T, ∀ s₂ ∈ Set.Icc t₀ T,
        ‖f x u s₁ - f x u s₂‖ ≤ Lf * |s₁ - s₂| := by
  rfl

/-- Control Lipschitz condition `\eqref{lip_fu}` for the dynamics `f`. -/
def IsDynCtrlLip (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (U : Set Euc[m]) (t₀ T Lf : ℝ) : Prop :=
  ∀ x : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
    ‖f x u₁ s - f x u₂ s‖ ≤ Lf * ‖u₁ - u₂‖

theorem isDynCtrlLip_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Lf : ℝ} :
    IsDynCtrlLip f U t₀ T Lf ↔
      ∀ x : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
        ‖f x u₁ s - f x u₂ s‖ ≤ Lf * ‖u₁ - u₂‖ := by
  rfl

/-- State Lipschitz condition `\eqref{lip_L_1}` for the running cost `L`. -/
def IsCostStateLip (L : Euc[d] → Euc[m] → ℝ → ℝ) (U : Set Euc[m]) (t₀ T LL : ℝ) : Prop :=
  ∀ x y : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, |L x u s - L y u s| ≤ LL * ‖x - y‖

theorem isCostStateLip_iff {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]} {t₀ T LL : ℝ} :
    IsCostStateLip L U t₀ T LL ↔
      ∀ x y : Euc[d], ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, |L x u s - L y u s| ≤ LL * ‖x - y‖ := by
  rfl

theorem IsCostStateLip.nonneg [NeZero d] {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]}
    {t₀ T LL : ℝ} (h : IsCostStateLip L U t₀ T LL) (hU : U.Nonempty) (ht : t₀ ≤ T) :
    0 ≤ LL := by
  obtain ⟨u, hu⟩ := hU
  let e : Euc[d] := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := (isCostStateLip_iff.mp h) e 0 u hu t₀ (left_mem_Icc.mpr ht)
  rw [sub_zero, he, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- Time Lipschitz condition `\eqref{lip_L_2}` for the running cost `L`. -/
def IsCostTimeLip (L : Euc[d] → Euc[m] → ℝ → ℝ) (U : Set Euc[m]) (t₀ T LL : ℝ) : Prop :=
  ∀ x : Euc[d], ∀ u ∈ U, ∀ s₁ ∈ Set.Icc t₀ T, ∀ s₂ ∈ Set.Icc t₀ T,
    |L x u s₁ - L x u s₂| ≤ LL * |s₁ - s₂|

theorem isCostTimeLip_iff {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]} {t₀ T LL : ℝ} :
    IsCostTimeLip L U t₀ T LL ↔
      ∀ x : Euc[d], ∀ u ∈ U, ∀ s₁ ∈ Set.Icc t₀ T, ∀ s₂ ∈ Set.Icc t₀ T,
        |L x u s₁ - L x u s₂| ≤ LL * |s₁ - s₂| := by
  rfl

/-- Control Lipschitz condition `\eqref{lip_L_u}` for the running cost `L`. -/
def IsCostCtrlLip (L : Euc[d] → Euc[m] → ℝ → ℝ) (U : Set Euc[m]) (t₀ T LL : ℝ) : Prop :=
  ∀ x : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
    |L x u₁ s - L x u₂ s| ≤ LL * ‖u₁ - u₂‖

theorem isCostCtrlLip_iff {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]} {t₀ T LL : ℝ} :
    IsCostCtrlLip L U t₀ T LL ↔
      ∀ x : Euc[d], ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ s ∈ Set.Icc t₀ T,
        |L x u₁ s - L x u₂ s| ≤ LL * ‖u₁ - u₂‖ := by
  rfl

/-- Global Lipschitz condition `\eqref{lip_g}` for the final cost `g`. -/
def IsFinalCostLip (g : Euc[d] → ℝ) (Lg : ℝ) : Prop :=
  ∀ x y : Euc[d], |g x - g y| ≤ Lg * ‖x - y‖

theorem isFinalCostLip_iff {g : Euc[d] → ℝ} {Lg : ℝ} :
    IsFinalCostLip g Lg ↔ ∀ x y : Euc[d], |g x - g y| ≤ Lg * ‖x - y‖ := by
  rfl

theorem IsFinalCostLip.nonneg [NeZero d] {g : Euc[d] → ℝ} {Lg : ℝ} (h : IsFinalCostLip g Lg) :
    0 ≤ Lg := by
  let e : Euc[d] := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := (isFinalCostLip_iff.mp h) e 0
  rw [sub_zero, he, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- Inward-pointing step invariance `\eqref{invariance}` on `closure Ω` at step `h`:
`y + h • f y u s ∈ closure Ω` for all `y ∈ closure Ω`, `u ∈ U`, `s ∈ [t₀, T]`. -/
def IsInwardDyn (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (Ω : Set Euc[d]) (U : Set Euc[m])
    (t₀ T h : ℝ) : Prop :=
  ∀ y ∈ closure Ω, ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, y + h • f y u s ∈ closure Ω

theorem isInwardDyn_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {Ω : Set Euc[d]} {U : Set Euc[m]}
    {t₀ T h : ℝ} :
    IsInwardDyn f Ω U t₀ T h ↔
      ∀ y ∈ closure Ω, ∀ u ∈ U, ∀ s ∈ Set.Icc t₀ T, y + h • f y u s ∈ closure Ω := by
  rfl

/-- Convexity of `closure Ω` transmits inward-pointing invariance from `h > 0` to all
substeps `0 ≤ τ ≤ h`. -/
theorem IsInwardDyn.mono_step {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {Ω : Set Euc[d]}
    {U : Set Euc[m]} {t₀ T h τ : ℝ} (hconv : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T h) (hh : 0 < h) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) :
    IsInwardDyn f Ω U t₀ T τ := by
  intro y hy u hu s hs
  have hmem := hconv hy (isInwardDyn_iff.mp hinw y hy u hu s hs) (sub_nonneg.mpr (div_le_one_of_le₀
    hτh hh.le)) (div_nonneg hτ0 hh.le) (by ring)
  have heq : (1 - τ / h) • y + (τ / h) • (y + h • f y u s) = y + τ • f y u s := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hh.ne', ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul]
  rwa [heq] at hmem

/-- Convexity assumption `(CA)`: for every `y ∈ ℝ^d` and `s ∈ [t₀, T]`, the image
`{(f(y, u, s), L(y, u, s)) : u ∈ U}` is convex in `ℝ^d × ℝ`. -/
def HasConvexDynCostImage (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (U : Set Euc[m]) (t₀ T : ℝ) : Prop :=
  ∀ y : Euc[d], ∀ s ∈ Set.Icc t₀ T, Convex ℝ ((fun u ↦ (f y u s, L y u s)) '' U)

theorem hasConvexDynCostImage_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]} {t₀ T : ℝ} :
    HasConvexDynCostImage f L U t₀ T ↔
      ∀ y : Euc[d], ∀ s ∈ Set.Icc t₀ T, Convex ℝ ((fun u ↦ (f y u s, L y u s)) '' U) := by
  rfl

end StandingAssumptions

/-! ### 3. Continuous Optimal Control Problem (`\eqref{sys}`, `\eqref{cost}`, `\eqref{value}`) -/

section ContinuousDefinitions

variable {d m : ℕ}

/-- Admissible controls `\mathcal{U}` on `[s₀, T]`: measurable functions `u : ℝ → ℝ^m` mapping
`[s₀, T]` into `U`. -/
def IsAdmissibleCtrl (U : Set Euc[m]) (s₀ T : ℝ) (u : ℝ → Euc[m]) : Prop :=
  Measurable u ∧ ∀ s ∈ Set.Icc s₀ T, u s ∈ U

theorem isAdmissibleCtrl_iff {U : Set Euc[m]} {s₀ T : ℝ} {u : ℝ → Euc[m]} :
    IsAdmissibleCtrl U s₀ T u ↔ Measurable u ∧ ∀ s ∈ Set.Icc s₀ T, u s ∈ U := by
  rfl

theorem IsAdmissibleCtrl.measurable {U : Set Euc[m]} {s₀ T : ℝ} {u : ℝ → Euc[m]}
    (hu : IsAdmissibleCtrl U s₀ T u) : Measurable u :=
  (isAdmissibleCtrl_iff.mp hu).1

theorem IsAdmissibleCtrl.mem {U : Set Euc[m]} {s₀ T : ℝ} {u : ℝ → Euc[m]}
    (hu : IsAdmissibleCtrl U s₀ T u) {s : ℝ} (hs : s ∈ Set.Icc s₀ T) : u s ∈ U :=
  (isAdmissibleCtrl_iff.mp hu).2 s hs

theorem isAdmissibleCtrl_const {U : Set Euc[m]} {u₀ : Euc[m]} (hu₀ : u₀ ∈ U) (s₀ T : ℝ) :
    IsAdmissibleCtrl U s₀ T (fun _ ↦ u₀) :=
  ⟨measurable_const, fun _ _ ↦ hu₀⟩

/-- Integral-equation characterization of a Carathéodory trajectory `\eqref{sys}` on `[s₀, T]`
starting at `y(s₀) = x`. -/
def IsStateTrajectory (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (s₀ T : ℝ) (x : Euc[d])
    (u : ℝ → Euc[m]) (y : ℝ → Euc[d]) : Prop :=
  ContinuousOn y (Set.Icc s₀ T) ∧ ∀ s ∈ Set.Icc s₀ T, y s = x + ∫ τ in s₀..s, f (y τ) (u τ) τ

theorem isStateTrajectory_iff {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {s₀ T : ℝ} {x : Euc[d]}
    {u : ℝ → Euc[m]} {y : ℝ → Euc[d]} :
    IsStateTrajectory f s₀ T x u y ↔
      ContinuousOn y (Set.Icc s₀ T) ∧
        ∀ s ∈ Set.Icc s₀ T, y s = x + ∫ τ in s₀..s, f (y τ) (u τ) τ := by
  rfl

theorem IsStateTrajectory.continuousOn {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {s₀ T : ℝ}
    {x : Euc[d]} {u : ℝ → Euc[m]} {y : ℝ → Euc[d]} (hy : IsStateTrajectory f s₀ T x u y) :
    ContinuousOn y (Set.Icc s₀ T) :=
  (isStateTrajectory_iff.mp hy).1

theorem IsStateTrajectory.eq_add_intervalIntegral {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {s₀ T : ℝ} {x : Euc[d]} {u : ℝ → Euc[m]} {y : ℝ → Euc[d]}
    (hy : IsStateTrajectory f s₀ T x u y) {s : ℝ} (hs : s ∈ Set.Icc s₀ T) :
    y s = x + ∫ τ in s₀..s, f (y τ) (u τ) τ :=
  (isStateTrajectory_iff.mp hy).2 s hs

theorem IsStateTrajectory.initial {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {s₀ T : ℝ} {x : Euc[d]}
    {u : ℝ → Euc[m]} {y : ℝ → Euc[d]} (hy : IsStateTrajectory f s₀ T x u y) (hs : s₀ ≤ T) :
    y s₀ = x := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    hy.eq_add_intervalIntegral (left_mem_Icc.mpr hs)

/-- Canonical trajectory solution of `\eqref{sys}` selected via `Classical.epsilon`. Under the
standing Lipschitz and admissibility hypotheses, `IsStateTrajectory` holds uniquely on `[s₀, T]`.
-/
def continuousTrajectory (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (s₀ T : ℝ) (x : Euc[d])
    (u : ℝ → Euc[m]) : ℝ → Euc[d] :=
  Classical.epsilon (IsStateTrajectory f s₀ T x u)

theorem continuousTrajectory_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (s₀ T : ℝ) (x : Euc[d])
    (u : ℝ → Euc[m]) :
    continuousTrajectory f s₀ T x u = Classical.epsilon (IsStateTrajectory f s₀ T x u) := by
  rfl

/-- Finite-horizon cost functional evaluated along a given state trajectory `y` and control `u`. -/
def continuousCostOf (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) (lam s₀ T : ℝ)
    (y : ℝ → Euc[d]) (u : ℝ → Euc[m]) : ℝ :=
  (∫ s in s₀..T, L (y s) (u s) s * Real.exp (-lam * (s - s₀))) +
    g (y T) * Real.exp (-lam * (T - s₀))

theorem continuousCostOf_def (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) (lam s₀ T : ℝ)
    (y : ℝ → Euc[d]) (u : ℝ → Euc[m]) :
    continuousCostOf L g lam s₀ T y u =
      (∫ s in s₀..T, L (y s) (u s) s * Real.exp (-lam * (s - s₀))) +
        g (y T) * Real.exp (-lam * (T - s₀)) := by
  rfl

/-- Continuous finite-horizon cost functional `J_{x, s₀}(u)` (`\eqref{cost}`). -/
def continuousCost (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (lam s₀ T : ℝ) (x : Euc[d]) (u : ℝ → Euc[m]) : ℝ :=
  continuousCostOf L g lam s₀ T (continuousTrajectory f s₀ T x u) u

theorem continuousCost_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (lam s₀ T : ℝ) (x : Euc[d]) (u : ℝ → Euc[m]) :
    continuousCost f L g lam s₀ T x u =
      continuousCostOf L g lam s₀ T (continuousTrajectory f s₀ T x u) u := by
  rfl

/-- Continuous value function `v(x, s₀) = inf_{u ∈ \mathcal{U}} J_{x, s₀}(u)` (`\eqref{value}`).
-/
def continuousValue (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (U : Set Euc[m]) (lam s₀ T : ℝ) (x : Euc[d]) : ℝ :=
  sInf (continuousCost f L g lam s₀ T x '' {u | IsAdmissibleCtrl U s₀ T u})

theorem continuousValue_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (U : Set Euc[m]) (lam s₀ T : ℝ) (x : Euc[d]) :
    continuousValue f L g U lam s₀ T x =
      sInf (continuousCost f L g lam s₀ T x '' {u | IsAdmissibleCtrl U s₀ T u}) := by
  rfl

end ContinuousDefinitions

/-! ### 4. Time Grid, Piecewise-Constant Controls, and Semi-Lagrangian Discretization -/

section DiscreteDefinitions

/-- Temporal step size `h = (T - t₀) / N`. -/
def hstep (t₀ T : ℝ) (N : ℕ) : ℝ := (T - t₀) / N

theorem hstep_def (t₀ T : ℝ) (N : ℕ) : hstep t₀ T N = (T - t₀) / N := by rfl

theorem hstep_pos {t₀ T : ℝ} (ht : t₀ < T) {N : ℕ} (hN : 0 < N) : 0 < hstep t₀ T N :=
  div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hN)

/-- Temporal grid node `t_j = t₀ + j * h`. -/
def gridTime (t₀ T : ℝ) (N j : ℕ) : ℝ := t₀ + (j : ℝ) * hstep t₀ T N

theorem gridTime_def (t₀ T : ℝ) (N j : ℕ) : gridTime t₀ T N j = t₀ + (j : ℝ) * hstep t₀ T N := by
  rfl

@[simp]
theorem gridTime_zero (t₀ T : ℝ) (N : ℕ) : gridTime t₀ T N 0 = t₀ := by simp [gridTime_def]

theorem gridTime_N {t₀ T : ℝ} {N : ℕ} (hN : 0 < N) : gridTime t₀ T N N = T := by
  simp only [gridTime_def, hstep_def]
  have hNn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNn]
  ring

theorem gridTime_succ (t₀ T : ℝ) (N j : ℕ) :
    gridTime t₀ T N (j + 1) = gridTime t₀ T N j + hstep t₀ T N := by
  simp only [gridTime_def, Nat.cast_add, Nat.cast_one]
  ring

theorem gridTime_mono {t₀ T : ℝ} (ht : t₀ ≤ T) (N : ℕ) : Monotone (gridTime t₀ T N) := by
  intro a b hab
  simp only [gridTime_def]
  have hh : 0 ≤ hstep t₀ T N := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
  gcongr

theorem gridTime_mem_Icc {t₀ T : ℝ} (ht : t₀ ≤ T) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    gridTime t₀ T N j ∈ Set.Icc t₀ T :=
  ⟨(gridTime_zero t₀ T N).symm.trans_le (gridTime_mono ht N (Nat.zero_le j)),
    (gridTime_mono ht N hj).trans_eq (gridTime_N hN)⟩

/-- Discrete exponential-Euler discount factor `δ_h = 1 - λ h`. -/
def deltaH (t₀ T : ℝ) (N : ℕ) (lam : ℝ) : ℝ := 1 - lam * hstep t₀ T N

theorem deltaH_def (t₀ T : ℝ) (N : ℕ) (lam : ℝ) : deltaH t₀ T N lam = 1 - lam * hstep t₀ T N := by
  rfl

/-- Piecewise-constant control `\mathcal{U}^{pc}` taking constant value `uSeq l` on
`[t_l, t_{l+1})` for `0 ≤ l ≤ N - 1`, and fallback `u₀` outside `[t₀, T)`. -/
def pcControl {m : ℕ} (t₀ T : ℝ) (N : ℕ) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) (s : ℝ) : Euc[m] :=
  if s < t₀ ∨ T ≤ s then u₀
  else uSeq (min (N - 1) (Nat.floor ((s - t₀) / hstep t₀ T N)))

theorem pcControl_def {m : ℕ} (t₀ T : ℝ) (N : ℕ) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) (s : ℝ) :
    pcControl t₀ T N u₀ uSeq s =
      if s < t₀ ∨ T ≤ s then u₀
      else uSeq (min (N - 1) (Nat.floor ((s - t₀) / hstep t₀ T N))) := by
  rfl

theorem pcControl_apply_Ico {m : ℕ} {t₀ T : ℝ} (ht : t₀ < T) {N l : ℕ} (hN : 0 < N)
    (hl : l < N) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) {s : ℝ}
    (hs : s ∈ Set.Ico (gridTime t₀ T N l) (gridTime t₀ T N (l + 1))) :
    pcControl t₀ T N u₀ uSeq s = uSeq l := by
  have hh : 0 < hstep t₀ T N := hstep_pos ht hN
  have ht₀_le : t₀ ≤ s := (gridTime_mem_Icc ht.le hN hl.le).1.trans hs.1
  have hs_lt_T : s < T := hs.2.trans_le (gridTime_mem_Icc ht.le hN hl).2
  rw [pcControl_def, ite_eq_right_iff.mpr fun h ↦
    (not_or.mpr ⟨ht₀_le.not_gt, hs_lt_T.not_ge⟩ h).elim]
  have hdiv_ge : (l : ℝ) ≤ (s - t₀) / hstep t₀ T N := by
    rw [le_div_iff₀ hh]
    have hs1 := hs.1
    simp only [gridTime_def] at hs1
    linarith
  have hdiv_lt : (s - t₀) / hstep t₀ T N < (l : ℝ) + 1 := by
    rw [div_lt_iff₀ hh]
    have hs2 := hs.2
    simp only [gridTime_def, Nat.cast_add, Nat.cast_one] at hs2
    linarith
  have hfloor : Nat.floor ((s - t₀) / hstep t₀ T N) = l :=
    (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr ht₀_le) hh.le)).mpr ⟨hdiv_ge, hdiv_lt⟩
  rw [hfloor, min_eq_right (by omega)]

theorem measurable_pcControl {m : ℕ} (t₀ T : ℝ) (N : ℕ) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) :
    Measurable (pcControl t₀ T N u₀ uSeq) := by
  let k : ℝ → ℕ := fun s ↦ min (N - 1) (Nat.floor ((s - t₀) / hstep t₀ T N))
  have hk : Measurable k :=
    measurable_const.min
      ((Nat.floor_mono (R := ℝ)).measurable.comp ((measurable_id.sub_const t₀).div_const _))
  have hcond : MeasurableSet {s : ℝ | s < t₀ ∨ T ≤ s} :=
    (measurableSet_lt measurable_id measurable_const).union
      (measurableSet_le measurable_const measurable_id)
  change Measurable fun s ↦ if s < t₀ ∨ T ≤ s then u₀ else uSeq (k s)
  exact Measurable.ite hcond measurable_const (measurable_from_nat.comp hk)

theorem isAdmissibleCtrl_pcControl {m : ℕ} {U : Set Euc[m]} {t₀ T : ℝ} {N n : ℕ}
    {u₀ : Euc[m]} (hu₀ : u₀ ∈ U) {uSeq : ℕ → Euc[m]}
    (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U) (hn : n < N) (ht : t₀ < T) :
    IsAdmissibleCtrl U (gridTime t₀ T N n) T (pcControl t₀ T N u₀ uSeq) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hn
  have hh : 0 < hstep t₀ T N := hstep_pos ht hN
  refine ⟨measurable_pcControl t₀ T N u₀ uSeq, fun s hs ↦ ?_⟩
  rw [pcControl_def]
  split_ifs with h
  · exact hu₀
  · push Not at h
    have hlow : (n : ℝ) ≤ (s - t₀) / hstep t₀ T N := by
      rw [le_div_iff₀ hh]
      have hs1 := hs.1
      simp only [gridTime_def] at hs1
      linarith
    have hfl_ge : n ≤ Nat.floor ((s - t₀) / hstep t₀ T N) :=
      Nat.le_floor hlow
    have hmin_ge : n ≤ min (N - 1) (Nat.floor ((s - t₀) / hstep t₀ T N)) :=
      le_min (by omega) hfl_ge
    have hmin_lt : min (N - 1) (Nat.floor ((s - t₀) / hstep t₀ T N)) < N := by omega
    exact huSeq _ hmin_ge hmin_lt

section MeshDiscreteObjects

variable {d m : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Nodal $P_1$ spatial interpolant `I_k f(x, uNode, t)` (`\eqref{interb}`) of the dynamics `f`.
-/
def interpDyn (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (uNode : Euc[d] → Euc[m]) (t : ℝ)
    (x : Euc[d]) : Euc[d] :=
  p1NodalInterp hmesh htri (fun P ↦ f P (uNode P) t) x

theorem interpDyn_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (uNode : Euc[d] → Euc[m]) (t : ℝ)
    (x : Euc[d]) :
    interpDyn f hmesh htri uNode t x =
      p1NodalInterp hmesh htri (fun P ↦ f P (uNode P) t) x := by
  rfl

/-- Nodal $P_1$ spatial interpolant `I_k L(x, uNode, t)` (`\eqref{interb}`) of the running cost
`L`. -/
def interpCost (L : Euc[d] → Euc[m] → ℝ → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (uNode : Euc[d] → Euc[m]) (t : ℝ)
    (x : Euc[d]) : ℝ :=
  p1NodalInterp hmesh htri (fun P ↦ L P (uNode P) t) x

theorem interpCost_def (L : Euc[d] → Euc[m] → ℝ → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (uNode : Euc[d] → Euc[m]) (t : ℝ)
    (x : Euc[d]) :
    interpCost L hmesh htri uNode t x =
      p1NodalInterp hmesh htri (fun P ↦ L P (uNode P) t) x := by
  rfl

/-- Nodal $P_1$ spatial interpolant `I_k g(x)` of the terminal cost `g`. -/
def interpFinal (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (x : Euc[d]) : ℝ :=
  p1NodalInterp hmesh htri g x

theorem interpFinal_def (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (x : Euc[d]) :
    interpFinal g hmesh htri x = p1NodalInterp hmesh htri g x := by
  rfl

/-- Admissibility predicate for discrete multi-node control arrays
`uArr : ℕ → Euc[d] → Euc[m]` over steps `n ≤ j < N` and mesh nodes `P ∈ meshVertices mesh`. -/
def IsDiscreteCtrl (mesh : Finset MeshSimplex[d]) (U : Set Euc[m]) (n N : ℕ)
    (uArr : ℕ → Euc[d] → Euc[m]) : Prop :=
  ∀ j, n ≤ j → j < N → ∀ P ∈ meshVertices mesh, uArr j P ∈ U

theorem isDiscreteCtrl_iff {mesh : Finset MeshSimplex[d]} {U : Set Euc[m]} {n N : ℕ}
    {uArr : ℕ → Euc[d] → Euc[m]} :
    IsDiscreteCtrl mesh U n N uArr ↔
      ∀ j, n ≤ j → j < N → ∀ P ∈ meshVertices mesh, uArr j P ∈ U := by
  rfl

/-- Discrete Euler step sequence starting at time index `n` and state `x`, indexed by offset
`k : ℕ` (`\hat y_{n + k}`). -/
def discreteStep (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) : ℕ → Euc[d]
  | 0 => x
  | k + 1 =>
      let y := discreteStep f hmesh htri t₀ T N n x uArr k
      y + hstep t₀ T N • interpDyn f hmesh htri (uArr (n + k)) (gridTime t₀ T N (n + k)) y

/-- Discrete Euler trajectory `\hat y_j` (`\eqref{eq:eulerb}`) starting at `\hat y_n = x`. -/
def discreteTraj (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) (j : ℕ) : Euc[d] :=
  discreteStep f hmesh htri t₀ T N n x uArr (j - n)

@[simp]
theorem discreteTraj_self (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (t₀ T : ℝ) (N n : ℕ) (x : Euc[d]) (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteTraj f hmesh htri t₀ T N n x uArr n = x := by
  simp [discreteTraj, discreteStep]

theorem discreteTraj_succ (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (t₀ T : ℝ) (N : ℕ) {n j : ℕ} (hnj : n ≤ j) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteTraj f hmesh htri t₀ T N n x uArr (j + 1) =
      discreteTraj f hmesh htri t₀ T N n x uArr j +
        hstep t₀ T N • interpDyn f hmesh htri (uArr j) (gridTime t₀ T N j)
          (discreteTraj f hmesh htri t₀ T N n x uArr j) := by
  have hsub : j + 1 - n = (j - n) + 1 := by omega
  have hadd : n + (j - n) = j := by omega
  simp only [discreteTraj, hsub, discreteStep, hadd]

theorem discreteTraj_succ_start (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (t₀ T : ℝ) (N n : ℕ) (x : Euc[d]) (uArr : ℕ → Euc[d] → Euc[m]) {j : ℕ}
    (hj : n + 1 ≤ j) :
    discreteTraj f hmesh htri t₀ T N n x uArr j =
      discreteTraj f hmesh htri t₀ T N (n + 1)
        (x + hstep t₀ T N • interpDyn f hmesh htri (uArr n) (gridTime t₀ T N n) x) uArr j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero =>
    rw [add_zero, discreteTraj_self, discreteTraj_succ _ _ _ _ _ _ le_rfl, discreteTraj_self]
  | succ k ih =>
    have hk : n + 1 ≤ n + 1 + k := by omega
    have hnk : n ≤ n + 1 + k := by omega
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega,
      discreteTraj_succ _ _ _ _ _ _ hnk, discreteTraj_succ _ _ _ _ _ _ hk, ih hk]

theorem discreteTraj_congr {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}
    {t₀ T : ℝ} {N n : ℕ} {x : Euc[d]} {u₁ u₂ : ℕ → Euc[d] → Euc[m]} {m_end : ℕ}
    (hcongr : ∀ j, n ≤ j → j < m_end → ∀ P ∈ meshVertices mesh, u₁ j P = u₂ j P) :
    ∀ j ≤ m_end, discreteTraj f hmesh htri t₀ T N n x u₁ j =
      discreteTraj f hmesh htri t₀ T N n x u₂ j := by
  intro j hj
  by_cases hnj : n ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnj
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : n + k ≤ m_end := by omega
      have hnk_le : n ≤ n + k := by omega
      have hnk_lt : n + k < m_end := by omega
      rw [show n + (k + 1) = (n + k) + 1 by omega,
        discreteTraj_succ _ _ _ _ _ _ hnk_le, discreteTraj_succ _ _ _ _ _ _ hnk_le,
        ih hk_le hnk_le]
      congr 2
      simp only [interpDyn_def]
      exact p1NodalInterp_congr (fun P hP ↦ by rw [hcongr (n + k) hnk_le hnk_lt P hP]) _
  · have h1 : j - n = 0 := by omega
    simp only [discreteTraj, h1, discreteStep]

/-- Repaired discrete cost functional `\widehat{J}_{h,k}^n` with geometrically consistent terminal
weight `\delta_h^{N - n}` (Erratum 1). -/
def discreteCost (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) : ℝ :=
  hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
      interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
        (discreteTraj f hmesh htri t₀ T N n x uArr j) +
    (deltaH t₀ T N lam) ^ (N - n) *
      interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N)

theorem discreteCost_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCost f L g hmesh htri t₀ T lam N n x uArr =
      hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
            (discreteTraj f hmesh htri t₀ T N n x uArr j) +
        (deltaH t₀ T N lam) ^ (N - n) *
          interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N) := by
  rfl

/-- Literal paper discrete cost functional `\eqref{eq:funcional_fd}` with exponential terminal
weight `e^{-λ (T - t_n)}`. -/
def discreteCostPaper (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) : ℝ :=
  hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
      interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
        (discreteTraj f hmesh htri t₀ T N n x uArr j) +
    Real.exp (-lam * (T - gridTime t₀ T N n)) *
      interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N)

theorem discreteCostPaper_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) (N n : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCostPaper f L g hmesh htri t₀ T lam N n x uArr =
      hstep t₀ T N * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
            (discreteTraj f hmesh htri t₀ T N n x uArr j) +
        Real.exp (-lam * (T - gridTime t₀ T N n)) *
          interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N) := by
  rfl

theorem discreteCost_congr {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ}
    {g : Euc[d] → ℝ} {hmesh : IsConformingMesh Ω mesh σ Q}
    {htri : IsTriangulationSimplicialComplex Ω mesh} {t₀ T lam : ℝ} {N n : ℕ} {x : Euc[d]}
    {u₁ u₂ : ℕ → Euc[d] → Euc[m]}
    (hcongr : ∀ j, n ≤ j → j < N → ∀ P ∈ meshVertices mesh, u₁ j P = u₂ j P) :
    discreteCost f L g hmesh htri t₀ T lam N n x u₁ =
      discreteCost f L g hmesh htri t₀ T lam N n x u₂ := by
  have htraj := discreteTraj_congr (f := f) (hmesh := hmesh) (htri := htri)
    (t₀ := t₀) (T := T) (N := N) (n := n) (x := x) hcongr
  rw [discreteCost_def, discreteCost_def, htraj N le_rfl]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp hj
  rw [htraj j hjN.le]
  congr 1
  exact p1NodalInterp_congr (fun P hP ↦ by rw [hcongr j hnj hjN P hP]) _

/-- Repaired characterization value function `w_{h,k}^n(x)` (`\eqref{eq:cha}`) minimizing
`discreteCost` over discrete control arrays `IsDiscreteCtrl mesh U n N`. At `n = N`,
`discreteCost` reduces to `I_k g(x)`. -/
def discreteValueW (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N n : ℕ) (x : Euc[d]) : ℝ :=
  sInf (discreteCost f L g hmesh htri t₀ T lam N n x ''
    {uArr | IsDiscreteCtrl mesh U n N uArr})

theorem discreteValueW_def (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N n : ℕ) (x : Euc[d]) :
    discreteValueW f L g hmesh htri U t₀ T lam N n x =
      sInf (discreteCost f L g hmesh htri t₀ T lam N n x ''
        {uArr | IsDiscreteCtrl mesh U n N uArr}) := by
  rfl

/-- Literal paper characterization value function using `discreteCostPaper`. -/
def discreteValueWPaper (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N n : ℕ) (x : Euc[d]) : ℝ :=
  sInf (discreteCostPaper f L g hmesh htri t₀ T lam N n x ''
    {uArr | IsDiscreteCtrl mesh U n N uArr})

theorem discreteValueWPaper_def (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N n : ℕ) (x : Euc[d]) :
    discreteValueWPaper f L g hmesh htri U t₀ T lam N n x =
      sInf (discreteCostPaper f L g hmesh htri t₀ T lam N n x ''
        {uArr | IsDiscreteCtrl mesh U n N uArr}) := by
  rfl

/-- Backward recursion helper for the fully discrete $P_1$ finite element scheme
`\eqref{fully_discrete}` indexed by `k = N - n` steps remaining. -/
def fullyDiscreteVFromEnd (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N : ℕ) : ℕ → Euc[d] → ℝ
  | 0 => fun x ↦ interpFinal g hmesh htri x
  | k + 1 => fun x ↦
      let vNext := fullyDiscreteVFromEnd f L g hmesh htri U t₀ T lam N k
      let n := N - (k + 1)
      interpFinal (fun P ↦ sInf ((fun u ↦ hstep t₀ T N * L P u (gridTime t₀ T N n) +
        deltaH t₀ T N lam * vNext (P + hstep t₀ T N • f P u (gridTime t₀ T N n))) '' U))
        hmesh htri x

/-- Fully discrete piecewise-affine HJB solution `v_{h,k}^n ∈ V^k` defined by nodal backward
dynamic programming `\eqref{fully_discrete}`. -/
def fullyDiscreteV (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N n : ℕ) : ConformingScalarFE hmesh 1 :=
  p1NodalScalarInterp hmesh htri (fullyDiscreteVFromEnd f L g hmesh htri U t₀ T lam N (N - n))

@[simp]
theorem fullyDiscreteV_apply_N (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    (N : ℕ) (x : Euc[d]) :
    fullyDiscreteV f L g hmesh htri U t₀ T lam N N x = interpFinal g hmesh htri x := by
  rw [fullyDiscreteV, p1NodalScalarInterp_apply, Nat.sub_self]
  simp only [fullyDiscreteVFromEnd, interpFinal_def]
  have hconc : ∀ P ∈ meshVertices mesh, p1NodalInterp hmesh htri g P = g P := fun P hP ↦
    p1NodalInterp_apply_vertex g hP
  exact p1NodalInterp_congr hconc x

theorem fullyDiscreteV_step_vertex (f : Euc[d] → Euc[m] → ℝ → Euc[d])
    (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (t₀ T lam : ℝ)
    {N n : ℕ} (hn : n < N) {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    fullyDiscreteV f L g hmesh htri U t₀ T lam N n P =
      sInf ((fun u ↦ hstep t₀ T N * L P u (gridTime t₀ T N n) +
        deltaH t₀ T N lam * fullyDiscreteV f L g hmesh htri U t₀ T lam N (n + 1)
          (P + hstep t₀ T N • f P u (gridTime t₀ T N n))) '' U) := by
  have hk : N - n = (N - (n + 1)) + 1 := by omega
  have hNn : N - (N - (n + 1) + 1) = n := by omega
  rw [fullyDiscreteV, p1NodalScalarInterp_apply, hk, fullyDiscreteVFromEnd, hNn]
  dsimp only
  rw [p1NodalInterp_apply_vertex _ hP, interpFinal_def, p1NodalInterp_apply_vertex _ hP]
  congr 1
  ext y
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hnext : ∀ z : Euc[d],
      fullyDiscreteVFromEnd f L g hmesh htri U t₀ T lam N (N - (n + 1)) z =
        fullyDiscreteV f L g hmesh htri U t₀ T lam N (n + 1) z := fun z ↦ by
    cases hsub : N - (n + 1) with
    | zero =>
      have hn1 : n + 1 = N := by omega
      rw [hn1, fullyDiscreteV_apply_N, fullyDiscreteVFromEnd.eq_1, interpFinal_def]
      rfl
    | succ m =>
      rw [fullyDiscreteV, p1NodalScalarInterp_apply, hsub, fullyDiscreteVFromEnd.eq_2]
      dsimp only
      rw [interpFinal_def]
      refine p1NodalInterp_congr (fun Q hQ ↦ ?_) z
      rw [interpFinal_def, p1NodalInterp_apply_vertex _ hQ]
  dsimp only
  rw [hnext]

/-- Stepwise `closure Ω`-invariance of the interpolated forward Euler step under `Convex ℝ
(closure Ω)` and `IsInwardDyn`. -/
theorem step_interpDyn_mem_closure {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}
    {t₀ T : ℝ} {h : ℝ} (hconv : Convex ℝ (closure Ω))
    (hinw : IsInwardDyn f Ω U t₀ T h) {uNode : Euc[d] → Euc[m]}
    (hu : ∀ P ∈ meshVertices mesh, uNode P ∈ U) {s : ℝ} (hs : s ∈ Set.Icc t₀ T)
    {y : Euc[d]} (hy : y ∈ closure Ω) :
    y + h • interpDyn f hmesh htri uNode s y ∈ closure Ω := by
  have hid := p1NodalInterp_id hmesh htri hy
  have hsum : y + h • interpDyn f hmesh htri uNode s y =
      p1NodalInterp hmesh htri (fun P ↦ P + h • f P (uNode P) s) y := by
    have hfun : (fun P ↦ P + h • f P (uNode P) s) =
        (id : Euc[d] → Euc[d]) + h • (fun P ↦ f P (uNode P) s) := rfl
    rw [hfun, p1NodalInterp_add, p1NodalInterp_smul, hid, interpDyn_def]
  rw [hsum]
  exact p1NodalInterp_mem_convex hconv
    (fun P hP ↦ (isInwardDyn_iff.mp hinw) P (meshVertices_subset_closure hmesh hP)
      (uNode P) (hu P hP) s hs) hy

/-- Discrete Euler trajectory `discreteTraj` remains inside `closure Ω` at every step
`n ≤ j ≤ N`. -/
theorem discreteTraj_mem_closure {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {t₀ T : ℝ} (ht : t₀ ≤ T) {N n : ℕ} (hN : 0 < N)
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    {x : Euc[d]} (hx : x ∈ closure Ω) {uArr : ℕ → Euc[d] → Euc[m]}
    (hu : IsDiscreteCtrl mesh U n N uArr) :
    ∀ j, n ≤ j → j ≤ N → discreteTraj f hmesh htri t₀ T N n x uArr j ∈ closure Ω := by
  intro j hnj hjN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnj
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hk_le : n + k ≤ N := by omega
    have hnk_le : n ≤ n + k := by omega
    have hnk_lt : n + k < N := by omega
    rw [show n + (k + 1) = (n + k) + 1 by omega, discreteTraj_succ _ _ _ _ _ _ hnk_le]
    exact step_interpDyn_mem_closure hconv hinw
      (fun P hP ↦ hu (n + k) hnk_le hnk_lt P hP)
      (gridTime_mem_Icc ht hN hnk_lt.le) (ih hnk_le hk_le)

@[simp]
theorem discreteCost_N (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) (N : ℕ) (x : Euc[d])
    (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCost f L g hmesh htri t₀ T lam N N x uArr = interpFinal g hmesh htri x := by
  simp [discreteCost_def]

@[simp]
theorem discreteValueW_N (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (U : Set Euc[m]) (hU : U.Nonempty)
    (t₀ T lam : ℝ) (N : ℕ) (x : Euc[d]) :
    discreteValueW f L g hmesh htri U t₀ T lam N N x = interpFinal g hmesh htri x := by
  obtain ⟨u₀, hu₀⟩ := hU
  rw [discreteValueW_def]
  have himg : discreteCost f L g hmesh htri t₀ T lam N N x ''
      {uArr | IsDiscreteCtrl mesh U N N uArr} = {interpFinal g hmesh htri x} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, discreteCost_N, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨fun _ _ ↦ u₀, fun j hNj hjN ↦ ?_, hy.symm⟩⟩
    omega
  rw [himg, csInf_singleton]

/-- One-step Markov / dynamic programming decomposition of `discreteCost` for `n < N`. -/
theorem discreteCost_step (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ)
    (g : Euc[d] → ℝ) (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (t₀ T lam : ℝ) {N n : ℕ} (hn : n < N)
    (x : Euc[d]) (uArr : ℕ → Euc[d] → Euc[m]) :
    discreteCost f L g hmesh htri t₀ T lam N n x uArr =
      hstep t₀ T N * interpCost L hmesh htri (uArr n) (gridTime t₀ T N n) x +
        deltaH t₀ T N lam * discreteCost f L g hmesh htri t₀ T lam N (n + 1)
          (x + hstep t₀ T N • interpDyn f hmesh htri (uArr n) (gridTime t₀ T N n) x) uArr := by
  let x' := x + hstep t₀ T N • interpDyn f hmesh htri (uArr n) (gridTime t₀ T N n) x
  have hsum : ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
        interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
          (discreteTraj f hmesh htri t₀ T N n x uArr j) =
      interpCost L hmesh htri (uArr n) (gridTime t₀ T N n) x +
        deltaH t₀ T N lam * ∑ j ∈ Finset.Ico (n + 1) N,
          (deltaH t₀ T N lam) ^ (j - (n + 1)) *
            interpCost L hmesh htri (uArr j) (gridTime t₀ T N j)
              (discreteTraj f hmesh htri t₀ T N (n + 1) x' uArr j) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hn, Nat.sub_self, pow_zero, one_mul,
      discreteTraj_self, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : n + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [discreteTraj_succ_start f hmesh htri t₀ T N n x uArr hj1,
      show j - n = (j - (n + 1)) + 1 by omega, pow_succ']
    ring
  have hterm : (deltaH t₀ T N lam) ^ (N - n) *
        interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N n x uArr N) =
      deltaH t₀ T N lam * ((deltaH t₀ T N lam) ^ (N - (n + 1)) *
        interpFinal g hmesh htri (discreteTraj f hmesh htri t₀ T N (n + 1) x' uArr N)) := by
    rw [discreteTraj_succ_start f hmesh htri t₀ T N n x uArr hn,
      show N - n = (N - (n + 1)) + 1 by omega, pow_succ']
    ring
  rw [discreteCost_def, hsum, hterm, discreteCost_def]
  ring

end MeshDiscreteObjects

end DiscreteDefinitions

end Papers.arxiv_2602_16574

end
