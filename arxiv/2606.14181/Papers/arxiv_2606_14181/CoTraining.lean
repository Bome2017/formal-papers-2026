module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikel Landajuela, "Robin-Neumann Coupling
   of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure
   Interaction with Contact", arXiv:2606.14181 (v1), https://arxiv.org/abs/2606.14181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14181.SteklovIteration

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Robin–Neumann Co-Training Energy Analysis and Target-Shift Discrepancy

This module formalizes under standard Lean axioms the coupled Robin–Neumann (RN) co-training
dynamics, Dirichlet-to-Steklov quadratic form identity, asymptotic equilibrium convergence,
uniform boundedness and homogeneous decay of the composite co-training energy, one-step weighted
Lyapunov decrease, stationary-PINN trace energy monotonicity, and the sharp 2D counterexample to
unweighted one-step monotonicity from `arXiv:2606.14181v1`.

## Main declarations

* `cotrainingStep`, `cotrainingStep_def`, `cotrainingStep_fst`, `cotrainingStep_snd_fst`,
  `cotrainingStep_snd_snd`, `cotrainingEnergy`, `weightedCotrainingEnergy`: coupled FEM–PINN
  outer RN co-training step on canonical triples `(u_F, u_P, lam) : V × V × V`, coordinate
  projections, unweighted composite energy, and fixed-target weighted Lyapunov energy.
* `dirichletEnergy_eq_weighted_sq_sum`: exact Steklov diagonalization of the FEM Dirichlet
  energy `(1/2) ⟪u_F, S_F u_F⟫_ℝ = (1/2) ∑ k, σ_F k * ⟪b k, u_F⟫_ℝ ^ 2`.
* `cotraining_tendsto_equilibrium`, `cotrainingEnergy_bounded`,
  `cotrainingEnergy_tendsto_zero_homogeneous`: convergence of `(u_F^m, u_P^m, lam^m)` to
  `(lamStar, uPStar, lamStar)`, uniform boundedness of `cotrainingEnergy`, and convergence to
  `0` in the homogeneous case.
* `weightedCotrainingEnergy_step_le`, `unweighted_stationary_pinn_trace_energy_le`: corrected
  weighted one-step Lyapunov decrease and stationary-PINN (`u_P = lam`, `lamStar = 0`)
  unweighted energy decrease.
* `exists_cotrainingEnergy_step_increase_for_all_lr`: sharp 2D spectrally aligned witness
  showing that unweighted `cotrainingEnergy` increases on step `0` (`E⁰ = 27`, `E¹ = 35`) for
  every learning rate `η : ℝ`.

## Source correspondence

* RN co-training:
  `dirichletEnergy_eq_weighted_sq_sum`, `cotrainingStep`, `cotrainingEnergy`,
  `weightedCotrainingEnergy`, `cotraining_tendsto_equilibrium`, `cotrainingEnergy_bounded`,
  `weightedCotrainingEnergy_step_le`, `unweighted_stationary_pinn_trace_energy_le`.

## Formalization Notes

* Proof of co-training monotonicity in `arXiv:2606.14181v1`, `main.tex` lines 1494–1522: the
  unweighted energy
  `(1/2) ⟪u_F^k, S_F u_F^k⟫ + (1/2) ⟪u_P^k - lam^k, S_P (u_P^k - lam^k)⟫ +`
  `(α/2) ‖lam^k - lam⋆‖²` uses the shifting target `lam^k` inside the PINN mismatch term.
  When `lam^k` jumps to `lam^{k+1}`, the target shift changes `u_P - lam` even when `u_P^k = lam^k`
  (where the gradient step vanishes and leaves `u_P^{k+1} = u_P^k` for every learning rate `η`).
  For homogeneous forcing (`χ_F = χ_P = 0`, `lam⋆ = 0`), aligned spectra `σ_F = σ_P = (1, 4)` on
  `EuclideanSpace ℝ (Fin 2)`, and optimal `α = α⋆ = 2` (`ρ(T_RN) = 1/3 < 1`), starting at
  `u_F^0 = u_P^0 = lam^0 = 3 e_1 ≠ 0` gives `E^0 = 27` and `E^1 = 35 > 27` for every `η : ℝ`
  (`exists_cotrainingEnergy_step_increase_for_all_lr`). Replacing `lam^k` in the PINN term by
  `lam⋆` with interface weight `γ` yields one-step Lyapunov decrease
  (`weightedCotrainingEnergy_step_le`), while `cotrainingEnergy` stays uniformly bounded
  (`cotrainingEnergy_bounded`).
-/

public section
noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2606_14181

section CoTrainingDefs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One outer co-training step on canonical interface triples `(u_F, u_P, lam) : V × V × V`
under exact Robin FEM trace solve and gradient descent step size `η` on the quadratic PINN
Dirichlet–Neumann mismatch loss `(1/2) ‖u_P - lam + S_P⁻¹ χ_P‖_{S_P}²`. -/
def cotrainingStep [CompleteSpace V] (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α)
    (η : ℝ) (s : V × V × V) : V × V × V :=
  let lamNext := rnStep S_F hSF S_P χ_F χ_P α hα s.2.2
  (lamNext, s.2.1 - η • (S_P (s.2.1 - s.2.2) + χ_P), lamNext)

theorem cotrainingStep_def [CompleteSpace V] (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α)
    (η : ℝ) (s : V × V × V) :
    cotrainingStep S_F hSF S_P χ_F χ_P α hα η s =
      (rnStep S_F hSF S_P χ_F χ_P α hα s.2.2,
       s.2.1 - η • (S_P (s.2.1 - s.2.2) + χ_P),
       rnStep S_F hSF S_P χ_F χ_P α hα s.2.2) := by rfl

@[simp, grind =]
theorem cotrainingStep_fst [CompleteSpace V] (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α)
    (η : ℝ) (s : V × V × V) :
    (cotrainingStep S_F hSF S_P χ_F χ_P α hα η s).1 =
      rnStep S_F hSF S_P χ_F χ_P α hα s.2.2 := by rfl

@[simp, grind =]
theorem cotrainingStep_snd_fst [CompleteSpace V] (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α)
    (η : ℝ) (s : V × V × V) :
    (cotrainingStep S_F hSF S_P χ_F χ_P α hα η s).2.1 =
      s.2.1 - η • (S_P (s.2.1 - s.2.2) + χ_P) := by rfl

@[simp, grind =]
theorem cotrainingStep_snd_snd [CompleteSpace V] (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (χ_F χ_P : V) (α : ℝ) (hα : 0 ≤ α)
    (η : ℝ) (s : V × V × V) :
    (cotrainingStep S_F hSF S_P χ_F χ_P α hα η s).2.2 =
      rnStep S_F hSF S_P χ_F χ_P α hα s.2.2 := by rfl

/-- Unweighted composite co-training energy
`E(u_F, u_P, lam) = (1/2) ⟪u_F, S_F u_F⟫ + (1/2) ⟪u_P - lam, S_P (u_P - lam)⟫ +`
`(α/2) ‖lam - lamStar‖²`. -/
def cotrainingEnergy (S_F S_P : V →L[ℝ] V) (α : ℝ) (u_F u_P lam lamStar : V) : ℝ :=
  (1 / 2 : ℝ) * ⟪u_F, S_F u_F⟫_ℝ +
    (1 / 2 : ℝ) * ⟪u_P - lam, S_P (u_P - lam)⟫_ℝ +
    (α / 2 : ℝ) * ‖lam - lamStar‖ ^ 2

theorem cotrainingEnergy_def (S_F S_P : V →L[ℝ] V) (α : ℝ) (u_F u_P lam lamStar : V) :
    cotrainingEnergy S_F S_P α u_F u_P lam lamStar =
      (1 / 2 : ℝ) * ⟪u_F, S_F u_F⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u_P - lam, S_P (u_P - lam)⟫_ℝ +
        (α / 2 : ℝ) * ‖lam - lamStar‖ ^ 2 := by rfl

/-- Weighted fixed-target co-training Lyapunov energy
`E_γ(u_P, lam) = (1/2) ⟪u_P - uPStar, S_P (u_P - uPStar)⟫ + (γ/2) ‖lam - lamStar‖²`
centered at the true PINN equilibrium `uPStar = lamStar - S_P⁻¹ χ_P`. -/
def weightedCotrainingEnergy (γ : ℝ) (S_P : V →L[ℝ] V) (u_P lam uPStar lamStar : V) : ℝ :=
  (1 / 2 : ℝ) * ⟪u_P - uPStar, S_P (u_P - uPStar)⟫_ℝ + (γ / 2 : ℝ) * ‖lam - lamStar‖ ^ 2

theorem weightedCotrainingEnergy_def (γ : ℝ) (S_P : V →L[ℝ] V) (u_P lam uPStar lamStar : V) :
    weightedCotrainingEnergy γ S_P u_P lam uPStar lamStar =
      (1 / 2 : ℝ) * ⟪u_P - uPStar, S_P (u_P - uPStar)⟫_ℝ +
        (γ / 2 : ℝ) * ‖lam - lamStar‖ ^ 2 := by rfl

end CoTrainingDefs

variable {ι V : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [Nonempty ι] [CompleteSpace V] in
private lemma inner_basis_diag {b : OrthonormalBasis ι ℝ V} {T : V →L[ℝ] V} {σ : ι → ℝ}
    (hT : ∀ k, T (b k) = σ k • b k) (k : ι) (v : V) :
    ⟪b k, T v⟫_ℝ = σ k * ⟪b k, v⟫_ℝ := by
  classical
  have hv : T v = ∑ j : ι, (⟪b j, v⟫_ℝ * σ j) • b j := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hT j, smul_smul]
  rw [hv, inner_sum]
  have hterm : ∀ j : ι, ⟪b k, (⟪b j, v⟫_ℝ * σ j) • b j⟫_ℝ =
      if k = j then σ k * ⟪b k, v⟫_ℝ else 0 := fun j ↦ by
    rw [real_inner_smul_right, b.inner_eq_ite]
    split_ifs with hkj <;> [subst hkj; skip] <;> ring
  simp_rw [hterm]
  simp

omit [Nonempty ι] [CompleteSpace V] in
private lemma inner_diag_quad {b : OrthonormalBasis ι ℝ V} {T : V →L[ℝ] V} {σ : ι → ℝ}
    (hT : ∀ k, T (b k) = σ k • b k) (u v : V) :
    ⟪u, T v⟫_ℝ = ∑ k : ι, σ k * ⟪b k, u⟫_ℝ * ⟪b k, v⟫_ℝ := by
  rw [← b.sum_inner_mul_inner u (T v)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [inner_basis_diag hT k v, real_inner_comm (b k) u]; ring

omit [Nonempty ι] [CompleteSpace V] in
/-- Dirichlet-to-Steklov quadratic form identity: on an orthonormal eigenbasis of `S_F`,
`(1 / 2) * ⟪u_F, S_F u_F⟫_ℝ = (1 / 2) * ∑ k, σ_F k * ⟪b k, u_F⟫_ℝ ^ 2`. -/
theorem dirichletEnergy_eq_weighted_sq_sum {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P) (u_F : V) :
    (1 / 2 : ℝ) * ⟪u_F, S_F u_F⟫_ℝ = (1 / 2 : ℝ) * ∑ k : ι, σ_F k * ⟪b k, u_F⟫_ℝ ^ 2 := by
  rw [inner_diag_quad h.apply_F u_F u_F]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [CompleteSpace V] in
private lemma norm_sub_eq_sup_diag {b : OrthonormalBasis ι ℝ V} {T : V →L[ℝ] V} {μ : ι → ℝ}
    (hT : ∀ k, T (b k) = μ k • b k) :
    ‖T‖ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |μ k|)
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hM0 : 0 ≤ M := (abs_nonneg (μ k₀)).trans
    (Finset.le_sup' (f := fun k ↦ |μ k|) (Finset.mem_univ k₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM0 fun v ↦ ?_) ?_
  · have hsq : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [← b.sum_sq_inner_right (T v), mul_pow, ← b.sum_sq_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [inner_basis_diag hT k v, mul_pow, ← sq_abs (μ k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (f := fun j ↦ |μ j|) (Finset.mem_univ k)) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (T v), mul_nonneg hM0 (norm_nonneg v)]
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    calc |μ k| = ‖T (b k)‖ := by rw [hT k, norm_smul, b.norm_eq_one k, mul_one, Real.norm_eq_abs]
      _ ≤ ‖T‖ * ‖b k‖ := T.le_opNorm (b k)
      _ = ‖T‖ := by rw [b.norm_eq_one k, mul_one]

/-- Exact equilibrium convergence of the coupled RN co-training trajectory `(u_F^m, u_P^m, lam^m)`:
for `α` in `(alphaMin σ_F σ_P, ∞)` and `0 < η < 2 / sigmaMax σ_P`, `lam^m → lamStar`,
`u_F^m → lamStar`, and `u_P^m → lamStar - S_P⁻¹ χ_P`. -/
theorem cotraining_tendsto_equilibrium {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {χ_F χ_P lamStar : V} (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar)
    {α η : ℝ} (hband : alphaMin σ_F σ_P < α) (hη0 : 0 < η) (hηmax : η < 2 / sigmaMax σ_P)
    (s₀ : V × V × V) :
    let uPStar := lamStar - (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P
    let hα : 0 ≤ α := (alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le
    let step := cotrainingStep S_F h.isCoerciveOp_F S_P χ_F χ_P α hα η
    Filter.Tendsto (fun m ↦ (step^[m] s₀).2.2) Filter.atTop (nhds lamStar) ∧
      Filter.Tendsto (fun m ↦ (step^[m] s₀).1) Filter.atTop (nhds lamStar) ∧
      Filter.Tendsto (fun m ↦ (step^[m] s₀).2.1) Filter.atTop (nhds uPStar) := by
  intro uPStar hα step
  have hlam_iter : ∀ m : ℕ,
      (step^[m] s₀).2.2 = (rnStep S_F h.isCoerciveOp_F S_P χ_F χ_P α hα)^[m] s₀.2.2 :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        dsimp [step]; rw [cotrainingStep_snd_snd, ih]
  have hlam_err : ∀ m : ℕ,
      (step^[m] s₀).2.2 - lamStar =
        ((rnErrorOp S_F h.isCoerciveOp_F S_P α hα) ^ m) (s₀.2.2 - lamStar) := fun m ↦ by
    rw [hlam_iter m, iterate_rnStep_sub_eq S_F h.isCoerciveOp_F S_P hStar α hα m s₀.2.2,
      h.rnLeftErrorOp_eq_rnErrorOp hα]
  have hlam_tend : Filter.Tendsto (fun m ↦ (step^[m] s₀).2.2) Filter.atTop (nhds lamStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := h.tendsto_rnErrorOp_pow_zero hband (s₀.2.2 - lamStar)
    simpa only [← hlam_err] using ht
  have huF_tend : Filter.Tendsto (fun m ↦ (step^[m] s₀).1) Filter.atTop (nhds lamStar) := by
    rw [Metric.tendsto_atTop] at hlam_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlam_tend ε hε
    refine ⟨N + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hsucc : (step^[k + 1] s₀).1 = (step^[k + 1] s₀).2.2 := by
      rw [Function.iterate_succ_apply']
      dsimp [step]; rw [cotrainingStep_fst, cotrainingStep_snd_snd]
    rw [hsucc]
    exact hN (k + 1) (by omega)
  let G : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - η • S_P
  have hG_diag : ∀ k : ι, G (b k) = (1 - η * σ_P k) • b k := fun k ↦ by
    simp only [G, sub_apply, ContinuousLinearMap.id_apply, smul_apply, h.apply_P k, smul_smul,
      sub_smul, one_smul]
  have hG_norm : ‖G‖ < 1 := by
    rw [norm_sub_eq_sup_diag hG_diag, Finset.sup'_lt_iff]
    intro k _
    have hk_pos : 0 < σ_P k := h.sigma_P_pos k
    have hk_le : σ_P k ≤ sigmaMax σ_P := le_sigmaMax σ_P k
    have hprod_lt : η * σ_P k < 2 := by
      calc η * σ_P k ≤ η * sigmaMax σ_P := mul_le_mul_of_nonneg_left hk_le hη0.le
        _ < (2 / sigmaMax σ_P) * sigmaMax σ_P :=
            mul_lt_mul_of_pos_right hηmax (sigmaMax_pos h.sigma_P_pos)
        _ = 2 := div_mul_cancel₀ _ (sigmaMax_pos h.sigma_P_pos).ne'
    have hprod_pos : 0 < η * σ_P k := mul_pos hη0 hk_pos
    rw [abs_lt]; constructor <;> linarith
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg G
  have hSP_uPStar : S_P uPStar = S_P lamStar - χ_P := by
    dsimp [uPStar]
    rw [map_sub, apply_coerciveEquiv_symm]
  let d : ℕ → V := fun m ↦ (step^[m] s₀).2.1 - uPStar
  let r : ℕ → V := fun m ↦ η • S_P ((step^[m] s₀).2.2 - lamStar)
  have hd_rec : ∀ m : ℕ, d (m + 1) = G (d m) + r m := fun m ↦ by
    have huP_next : (step^[m + 1] s₀).2.1 =
        (step^[m] s₀).2.1 - η • (S_P ((step^[m] s₀).2.1 - (step^[m] s₀).2.2) + χ_P) := by
      rw [Function.iterate_succ_apply']
      dsimp [step]; rw [cotrainingStep_snd_fst]
    change (step^[m + 1] s₀).2.1 - uPStar =
      G ((step^[m] s₀).2.1 - uPStar) + η • S_P ((step^[m] s₀).2.2 - lamStar)
    rw [huP_next]
    simp only [G, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, hSP_uPStar]
    rw [smul_add, smul_sub, smul_sub, smul_sub]
    abel
  have h_r_tend : Filter.Tendsto (fun m ↦ ‖r m‖) Filter.atTop (nhds 0) := by
    have h_rhs : Filter.Tendsto (fun m ↦ η * ‖S_P‖ * ‖(step^[m] s₀).2.2 - lamStar‖)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hlam_tend).const_mul (η * ‖S_P‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h_rhs
    calc ‖r m‖ = η * ‖S_P ((step^[m] s₀).2.2 - lamStar)‖ := by
          dsimp [r]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      _ ≤ η * (‖S_P‖ * ‖(step^[m] s₀).2.2 - lamStar‖) :=
          mul_le_mul_of_nonneg_left (S_P.le_opNorm _) hη0.le
      _ = η * ‖S_P‖ * ‖(step^[m] s₀).2.2 - lamStar‖ := by ring
  have hd_tend : Filter.Tendsto (fun m ↦ ‖d m‖) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at h_r_tend ⊢
    intro ε hε
    have h1G : 0 < 1 - ‖G‖ := sub_pos.mpr hG_norm
    let δ := (ε * (1 - ‖G‖)) / 4
    have hδ : 0 < δ := by positivity
    obtain ⟨N₁, hN₁⟩ := h_r_tend δ hδ
    have hpowG : Filter.Tendsto (fun k : ℕ ↦ ‖G‖ ^ k * ‖d N₁‖) Filter.atTop (nhds 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hG0 hG_norm).mul_const ‖d N₁‖
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpowG) (ε / 2) (by linarith)
    refine ⟨N₁ + N₂, fun m hm ↦ ?_⟩
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le (by omega : N₁ ≤ m)
    have h_shift : ∀ j : ℕ, ‖d (N₁ + j)‖ ≤ ‖G‖ ^ j * ‖d N₁‖ + ε / 4 := fun j ↦ by
      induction j with
      | zero => simp; linarith
      | succ j ih =>
        have hrj : ‖r (N₁ + j)‖ < δ := by
          have := hN₁ (N₁ + j) (by omega)
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
        have hstep : ‖d (N₁ + (j + 1))‖ ≤ ‖G‖ * ‖d (N₁ + j)‖ + δ := by
          rw [show N₁ + (j + 1) = (N₁ + j) + 1 by omega, hd_rec]
          exact (norm_add_le _ _).trans (add_le_add (G.le_opNorm _) hrj.le)
        calc ‖d (N₁ + (j + 1))‖
            ≤ ‖G‖ * (‖G‖ ^ j * ‖d N₁‖ + ε / 4) + δ := by
                have hmul := mul_le_mul_of_nonneg_left ih hG0
                linarith [hstep]
          _ = ‖G‖ ^ (j + 1) * ‖d N₁‖ + (‖G‖ * (ε / 4) + δ) := by
                rw [pow_succ']; ring
          _ ≤ ‖G‖ ^ (j + 1) * ‖d N₁‖ + ε / 4 := by
                have : ‖G‖ * (ε / 4) + δ = ε / 4 * ‖G‖ + ε * (1 - ‖G‖) / 4 := by ring
                linarith
    have hk_ge : N₂ ≤ k := by omega
    have hpow_lt : ‖G‖ ^ k * ‖d N₁‖ < ε / 2 := by
      have := hN₂ k hk_ge
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (pow_nonneg hG0 k) (norm_nonneg _))] using this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hk_eq]
    linarith [h_shift k]
  refine ⟨hlam_tend, huF_tend, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hd_tend

/-- Global uniform boundedness of the unweighted `cotrainingEnergy` along every co-training
trajectory in the contractive band. -/
theorem cotrainingEnergy_bounded {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {χ_F χ_P lamStar : V} (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar)
    {α η : ℝ} (hband : alphaMin σ_F σ_P < α) (hη0 : 0 < η) (hηmax : η < 2 / sigmaMax σ_P)
    (s₀ : V × V × V) :
    let hα : 0 ≤ α := (alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le
    let step := cotrainingStep S_F h.isCoerciveOp_F S_P χ_F χ_P α hα η
    ∃ C : ℝ, ∀ m : ℕ,
      cotrainingEnergy S_F S_P α (step^[m] s₀).1 (step^[m] s₀).2.1
        (step^[m] s₀).2.2 lamStar ≤ C := by
  intro hα step
  obtain ⟨hlam, huF, huP⟩ := cotraining_tendsto_equilibrium h hStar hband hη0 hηmax s₀
  let uPStar := lamStar - (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P
  have hcont : Continuous (fun p : V × V × V ↦
      cotrainingEnergy S_F S_P α p.1 p.2.1 p.2.2 lamStar) := by
    unfold cotrainingEnergy
    fun_prop
  have hprod_tend : Filter.Tendsto
      (fun m ↦ step^[m] s₀)
      Filter.atTop (nhds (lamStar, uPStar, lamStar)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact huF.prodMk (huP.prodMk hlam)
  have h_tend : Filter.Tendsto (fun m ↦
      cotrainingEnergy S_F S_P α (step^[m] s₀).1 (step^[m] s₀).2.1 (step^[m] s₀).2.2 lamStar)
      Filter.atTop (nhds (cotrainingEnergy S_F S_P α lamStar uPStar lamStar lamStar)) :=
    (hcont.tendsto (lamStar, uPStar, lamStar)).comp hprod_tend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_tend) 1 one_pos
  let E := fun m : ℕ ↦
    cotrainingEnergy S_F S_P α (step^[m] s₀).1 (step^[m] s₀).2.1 (step^[m] s₀).2.2 lamStar
  let L := cotrainingEnergy S_F S_P α lamStar uPStar lamStar lamStar
  let M0 := (Finset.range (N + 1)).sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩) E
  refine ⟨max M0 (L + 1), fun m ↦ ?_⟩
  rcases le_or_gt m N with hm | hm
  · exact (Finset.le_sup' E (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
  · have hm_dist := hN m hm.le
    rw [Real.dist_eq, abs_lt] at hm_dist
    exact (by linarith : E m ≤ L + 1).trans (le_max_right _ _)

/-- Homogeneous geometric decay of `cotrainingEnergy` to `0` when `χ_F = χ_P = 0` and
`lamStar = 0`. -/
theorem cotrainingEnergy_tendsto_zero_homogeneous {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α η : ℝ} (hband : alphaMin σ_F σ_P < α) (hη0 : 0 < η) (hηmax : η < 2 / sigmaMax σ_P)
    (s₀ : V × V × V) :
    let hα : 0 ≤ α := (alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le
    let step := cotrainingStep S_F h.isCoerciveOp_F S_P 0 0 α hα η
    Filter.Tendsto (fun m ↦
      cotrainingEnergy S_F S_P α (step^[m] s₀).1 (step^[m] s₀).2.1 (step^[m] s₀).2.2 0)
      Filter.atTop (nhds 0) := by
  intro hα step
  have hStar : IsInterfaceSolution S_F S_P (0 : V) 0 0 := by
    rw [isInterfaceSolution_iff, map_zero, map_zero]
  obtain ⟨hlam, huF, huP⟩ := cotraining_tendsto_equilibrium h hStar hband hη0 hηmax s₀
  have h_uPStar : (0 : V) - (coerciveEquiv S_P h.isCoerciveOp_P).symm 0 = 0 := by simp
  rw [h_uPStar] at huP
  have hcont : Continuous (fun p : V × V × V ↦
      cotrainingEnergy S_F S_P α p.1 p.2.1 p.2.2 0) := by
    unfold cotrainingEnergy
    fun_prop
  have hprod_tend : Filter.Tendsto (fun m ↦ step^[m] s₀)
      Filter.atTop (nhds ((0 : V), (0 : V), (0 : V))) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact huF.prodMk (huP.prodMk hlam)
  have h0 : cotrainingEnergy S_F S_P α (0 : V) 0 0 0 = 0 := by simp [cotrainingEnergy]
  have hcomp : Filter.Tendsto
      ((fun p : V × V × V ↦ cotrainingEnergy S_F S_P α p.1 p.2.1 p.2.2 0) ∘
        fun m ↦ step^[m] s₀)
      Filter.atTop (nhds 0) := by
    simpa only [h0] using (hcont.tendsto ((0 : V), (0 : V), (0 : V))).comp hprod_tend
  exact hcomp

private lemma single_mode_weighted_step {σ_P μ γ η : ℝ}
    (hσP : 0 < σ_P) (hμ : |μ| < 1)
    (hη_pos : 0 < η) (hη_small : η ≤ 1 / σ_P)
    (hγ_large : (4 * η * σ_P ^ 2) / (1 - μ ^ 2) ≤ γ)
    (d e : ℝ) :
    let d' := (1 - η * σ_P) * d + η * σ_P * e
    let e' := μ * e
    (1 / 2 : ℝ) * σ_P * d' ^ 2 + (γ / 2) * e' ^ 2 ≤
      (1 / 2 : ℝ) * σ_P * d ^ 2 + (γ / 2) * e ^ 2 -
        ((1 / 4) * γ * (1 - μ ^ 2) * e ^ 2 + (1 / 4) * η * σ_P ^ 2 * (d - e) ^ 2) := by
  intro d' e'
  have h1μ : 0 < 1 - μ ^ 2 := by nlinarith [sq_abs μ, abs_nonneg μ]
  have hησ_le : η * σ_P ≤ 1 := by
    calc η * σ_P ≤ (1 / σ_P) * σ_P := mul_le_mul_of_nonneg_right hη_small hσP.le
      _ = 1 := one_div_mul_cancel hσP.ne'
  have h_exact :
      ((1 / 2 : ℝ) * σ_P * d' ^ 2 + (γ / 2) * e' ^ 2) -
        ((1 / 2 : ℝ) * σ_P * d ^ 2 + (γ / 2) * e ^ 2) =
        -(1 / 2) * γ * (1 - μ ^ 2) * e ^ 2 -
          η * σ_P ^ 2 * (1 - (1 / 2) * η * σ_P) * (d - e) ^ 2 -
          η * σ_P ^ 2 * e * (d - e) := by
    dsimp only [d', e']; ring
  have h_amgm :
      -(η * σ_P ^ 2 * e * (d - e)) ≤
        (1 / 4) * η * σ_P ^ 2 * (d - e) ^ 2 + η * σ_P ^ 2 * e ^ 2 := by
    have hsq : 0 ≤ η * σ_P ^ 2 * ((1 / 2) * (d - e) + e) ^ 2 :=
      mul_nonneg (mul_nonneg hη_pos.le (sq_nonneg σ_P)) (sq_nonneg _)
    linarith
  have h_coeff : (1 / 2 : ℝ) * η * σ_P ^ 2 ≤ η * σ_P ^ 2 * (1 - (1 / 2) * η * σ_P) := by
    nlinarith [mul_nonneg hη_pos.le (sq_nonneg σ_P)]
  have h_gam : η * σ_P ^ 2 ≤ (1 / 4) * γ * (1 - μ ^ 2) := by
    rw [div_le_iff₀ h1μ] at hγ_large
    linarith
  have h_gam' : η * σ_P ^ 2 * e ^ 2 ≤ (1 / 4) * γ * (1 - μ ^ 2) * e ^ 2 := by
    nlinarith [sq_nonneg e]
  have h_drop1 : -(1 / 2 : ℝ) * γ * (1 - μ ^ 2) * e ^ 2 -
      η * σ_P ^ 2 * (1 - (1 / 2) * η * σ_P) * (d - e) ^ 2 -
      η * σ_P ^ 2 * e * (d - e) ≤
      -(1 / 2) * γ * (1 - μ ^ 2) * e ^ 2 -
      (1 / 2) * η * σ_P ^ 2 * (d - e) ^ 2 +
      ((1 / 4) * η * σ_P ^ 2 * (d - e) ^ 2 + η * σ_P ^ 2 * e ^ 2) := by
    nlinarith [sq_nonneg (d - e)]
  linarith

/-- Corrected one-step Lyapunov decrease for `weightedCotrainingEnergy`: replacing the shifting
target `lam^k` in the PINN term by the true PINN equilibrium `uPStar = lamStar - S_P⁻¹ χ_P` and
weighting the interface term by `γ ≥ (4 * η * sigmaMax σ_P ^ 2) / (1 - ρ²)` yields a strict
one-step decrease at **every** iteration whenever `0 < η ≤ 1 / sigmaMax σ_P` and `α` lies in the
contractive band. -/
theorem weightedCotrainingEnergy_step_le {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {χ_F χ_P lamStar : V} (hStar : IsInterfaceSolution S_F S_P χ_F χ_P lamStar)
    {α η γ : ℝ} (hband : alphaMin σ_F σ_P < α)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / sigmaMax σ_P)
    (hγ_ge : (4 * η * sigmaMax σ_P ^ 2) /
      (1 - ‖rnErrorOp S_F h.isCoerciveOp_F S_P α
        ((alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le)‖ ^ 2) ≤ γ)
    (s : V × V × V) :
    let hα : 0 ≤ α := (alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le
    let uPStar := lamStar - (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P
    let s' := cotrainingStep S_F h.isCoerciveOp_F S_P χ_F χ_P α hα η s
    let ρ := ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα‖
    weightedCotrainingEnergy γ S_P s'.2.1 s'.2.2 uPStar lamStar ≤
      weightedCotrainingEnergy γ S_P s.2.1 s.2.2 uPStar lamStar -
        ((1 / 4) * γ * (1 - ρ ^ 2) * ‖s.2.2 - lamStar‖ ^ 2 +
          (1 / 4) * η * (sigmaMin σ_P) ^ 2 * ‖s.2.1 - s.2.2 +
            (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P‖ ^ 2) := by
  intro hα uPStar s' ρ
  have hα_pos : 0 < α := (alphaMin_nonneg σ_F σ_P).trans_lt hband
  have hρ_lt : ρ < 1 := (h.norm_rnErrorOp_lt_one_iff hα_pos).mpr hband
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [norm_nonneg (rnErrorOp S_F h.isCoerciveOp_F S_P α hα)]
  have hσMax_pos : 0 < sigmaMax σ_P := sigmaMax_pos h.sigma_P_pos
  have hγ_pos : 0 < γ := lt_of_lt_of_le (div_pos (by positivity) h1ρ2) hγ_ge
  let e : V := s.2.2 - lamStar
  let e' : V := s'.2.2 - lamStar
  let d : V := s.2.1 - uPStar
  let d' : V := s'.2.1 - uPStar
  have he' : e' = rnErrorOp S_F h.isCoerciveOp_F S_P α hα e := by
    dsimp [e', e, s']
    rw [cotrainingStep_snd_snd, rnStep_sub_eq S_F h.isCoerciveOp_F S_P hStar α hα,
      h.rnLeftErrorOp_eq_rnErrorOp hα]
  have hd' : d' = d - η • S_P (d - e) := by
    dsimp [d', d, s']
    rw [cotrainingStep_snd_fst]
    have hdiff : s.2.1 - s.2.2 = (d - e) - (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P := by
      dsimp [d, e, uPStar]; abel
    rw [hdiff, map_sub, apply_coerciveEquiv_symm, sub_add_cancel]
    dsimp [d, uPStar]
    abel
  have hd_sub_e : d - e = s.2.1 - s.2.2 + (coerciveEquiv S_P h.isCoerciveOp_P).symm χ_P := by
    dsimp [d, e, uPStar]; abel
  let μ : ι → ℝ := fun k ↦ (α - σ_P k) / (α + σ_F k)
  have hμ_abs_le : ∀ k, |μ k| ≤ ρ := fun k ↦ by
    dsimp [ρ, μ]
    rw [h.norm_rnErrorOp hα]
    have hk := Finset.le_sup' (f := fun j ↦ |α - σ_P j| / (α + σ_F j)) (Finset.mem_univ k)
    have hden : 0 < α + σ_F k := by linarith [h.sigma_F_pos k]
    rwa [abs_div, abs_of_pos hden]
  have hμ_lt : ∀ k, |μ k| < 1 := fun k ↦ (hμ_abs_le k).trans_lt hρ_lt
  have he'_mode : ∀ k, ⟪b k, e'⟫_ℝ = μ k * ⟪b k, e⟫_ℝ := fun k ↦ by
    rw [he', inner_basis_diag (h.rnErrorOp_apply_basis hα) k e]
  have hd'_mode : ∀ k, ⟪b k, d'⟫_ℝ = (1 - η * σ_P k) * ⟪b k, d⟫_ℝ + η * σ_P k * ⟪b k, e⟫_ℝ :=
    fun k ↦ by
      have hde_in : ⟪b k, d - e⟫_ℝ = ⟪b k, d⟫_ℝ - ⟪b k, e⟫_ℝ := inner_sub_right _ _ _
      rw [hd', inner_sub_right, real_inner_smul_right, inner_basis_diag h.apply_P k (d - e),
        hde_in]
      ring
  have hE' : weightedCotrainingEnergy γ S_P s'.2.1 s'.2.2 uPStar lamStar =
      ∑ k : ι, ((1 / 2 : ℝ) * σ_P k * ⟪b k, d'⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e'⟫_ℝ ^ 2) := by
    rw [weightedCotrainingEnergy_def, inner_diag_quad h.apply_P d' d', ← b.sum_sq_inner_right e',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hE : weightedCotrainingEnergy γ S_P s.2.1 s.2.2 uPStar lamStar =
      ∑ k : ι, ((1 / 2 : ℝ) * σ_P k * ⟪b k, d⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e⟫_ℝ ^ 2) := by
    rw [weightedCotrainingEnergy_def, inner_diag_quad h.apply_P d d, ← b.sum_sq_inner_right e,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hmode_le : ∀ k : ι,
      (1 / 2 : ℝ) * σ_P k * ⟪b k, d'⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e'⟫_ℝ ^ 2 ≤
        (1 / 2 : ℝ) * σ_P k * ⟪b k, d⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e⟫_ℝ ^ 2 -
          ((1 / 4) * γ * (1 - μ k ^ 2) * ⟪b k, e⟫_ℝ ^ 2 +
            (1 / 4) * η * σ_P k ^ 2 * (⟪b k, d⟫_ℝ - ⟪b k, e⟫_ℝ) ^ 2) := fun k ↦ by
    have hk_pos : 0 < σ_P k := h.sigma_P_pos k
    have hk_le : σ_P k ≤ sigmaMax σ_P := le_sigmaMax σ_P k
    have hη_k : η ≤ 1 / σ_P k :=
      hη_le.trans (one_div_le_one_div_of_le hk_pos hk_le)
    have h1μ_k : 0 < 1 - μ k ^ 2 := by nlinarith [hμ_lt k, sq_abs (μ k), abs_nonneg (μ k)]
    have h1μ_le : 1 - ρ ^ 2 ≤ 1 - μ k ^ 2 := by
      have hsq : μ k ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs (μ k), ← sq_abs ρ]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hμ_abs_le k).trans (le_abs_self ρ)) 2
      linarith
    have hγ_k : (4 * η * σ_P k ^ 2) / (1 - μ k ^ 2) ≤ γ := by
      calc (4 * η * σ_P k ^ 2) / (1 - μ k ^ 2)
          ≤ (4 * η * sigmaMax σ_P ^ 2) / (1 - ρ ^ 2) := by
              refine div_le_div₀ (by positivity) ?_ h1ρ2 h1μ_le
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hk_pos.le hk_le 2) (by linarith)
        _ ≤ γ := hγ_ge
    rw [hd'_mode k, he'_mode k]
    exact single_mode_weighted_step hk_pos (hμ_lt k) hη_pos hη_k hγ_k
      ⟪b k, d⟫_ℝ ⟪b k, e⟫_ℝ
  have hsum_step :
      ∑ k : ι, ((1 / 2 : ℝ) * σ_P k * ⟪b k, d'⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e'⟫_ℝ ^ 2) ≤
        ∑ k : ι, ((1 / 2 : ℝ) * σ_P k * ⟪b k, d⟫_ℝ ^ 2 + (γ / 2) * ⟪b k, e⟫_ℝ ^ 2) -
          ∑ k : ι, ((1 / 4) * γ * (1 - μ k ^ 2) * ⟪b k, e⟫_ℝ ^ 2 +
            (1 / 4) * η * σ_P k ^ 2 * (⟪b k, d⟫_ℝ - ⟪b k, e⟫_ℝ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hmode_le k
  have hsum_drop :
      (1 / 4 : ℝ) * γ * (1 - ρ ^ 2) * ‖e‖ ^ 2 +
        (1 / 4) * η * (sigmaMin σ_P) ^ 2 * ‖d - e‖ ^ 2 ≤
      ∑ k : ι, ((1 / 4) * γ * (1 - μ k ^ 2) * ⟪b k, e⟫_ℝ ^ 2 +
        (1 / 4) * η * σ_P k ^ 2 * (⟪b k, d⟫_ℝ - ⟪b k, e⟫_ℝ) ^ 2) := by
    rw [← b.sum_sq_inner_right e, ← b.sum_sq_inner_right (d - e),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1μ_le : 1 - ρ ^ 2 ≤ 1 - μ k ^ 2 := by
      have hsq : μ k ^ 2 ≤ ρ ^ 2 := by
        rw [← sq_abs (μ k), ← sq_abs ρ]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hμ_abs_le k).trans (le_abs_self ρ)) 2
      linarith
    have hσ_min_le : sigmaMin σ_P ^ 2 ≤ σ_P k ^ 2 :=
      pow_le_pow_left₀ (sigmaMin_pos h.sigma_P_pos).le (sigmaMin_le σ_P k) 2
    have hterm1 : (1 / 4 : ℝ) * γ * (1 - ρ ^ 2) * ⟪b k, e⟫_ℝ ^ 2 ≤
        (1 / 4) * γ * (1 - μ k ^ 2) * ⟪b k, e⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1μ_le (by positivity)) (sq_nonneg _)
    have hterm2 : (1 / 4 : ℝ) * η * sigmaMin σ_P ^ 2 * ⟪b k, d - e⟫_ℝ ^ 2 ≤
        (1 / 4) * η * σ_P k ^ 2 * (⟪b k, d⟫_ℝ - ⟪b k, e⟫_ℝ) ^ 2 := by
      rw [inner_sub_right]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσ_min_le (by positivity)) (sq_nonneg _)
    exact add_le_add hterm1 hterm2
  rw [hE', hE, ← hd_sub_e]
  linarith

/-- Homogeneous stationary-PINN trace energy decrease: when `lamStar = 0` and `u_P = lam`, the
unweighted FEM + interface energy decreases in one RN step iff
`∀ k, (σ_F k + α) * ((α - σ_P k) / (α + σ_F k)) ^ 2 ≤ σ_F k + α`, which holds unconditionally
in the contractive band `alphaMin σ_F σ_P < α`. -/
theorem unweighted_stationary_pinn_trace_energy_le {b : OrthonormalBasis ι ℝ V}
    {S_F S_P : V →L[ℝ] V} {σ_F σ_P : ι → ℝ}
    (h : HasSharedPosEigenbasis b S_F S_P σ_F σ_P)
    {α : ℝ} (hband : alphaMin σ_F σ_P < α) (lam : V) :
    let hα : 0 ≤ α := (alphaMin_nonneg σ_F σ_P).trans_lt hband |>.le
    let lam' := rnStep S_F h.isCoerciveOp_F S_P 0 0 α hα lam
    ((1 / 2 : ℝ) * ⟪lam', S_F lam'⟫_ℝ + (α / 2) * ‖lam'‖ ^ 2 ≤
      (1 / 2 : ℝ) * ⟪lam, S_F lam⟫_ℝ + (α / 2) * ‖lam‖ ^ 2) ∧
    (∀ k : ι,
      (σ_F k + α) * ((α - σ_P k) / (α + σ_F k)) ^ 2 ≤ σ_F k + α) := by
  intro hα lam'
  have hα_pos : 0 < α := (alphaMin_nonneg σ_F σ_P).trans_lt hband
  have hρ_lt : ‖rnErrorOp S_F h.isCoerciveOp_F S_P α hα‖ < 1 :=
    (h.norm_rnErrorOp_lt_one_iff hα_pos).mpr hband
  have hμ_sq_le : ∀ k : ι, ((α - σ_P k) / (α + σ_F k)) ^ 2 ≤ 1 := fun k ↦ by
    have hmode : |α - σ_P k| / (α + σ_F k) < 1 := by
      have hsup := Finset.le_sup' (f := fun j ↦ |α - σ_P j| / (α + σ_F j)) (Finset.mem_univ k)
      rw [← h.norm_rnErrorOp hα] at hsup
      exact hsup.trans_lt hρ_lt
    have hden : 0 < α + σ_F k := by linarith [h.sigma_F_pos k]
    have habs : |(α - σ_P k) / (α + σ_F k)| < 1 := by
      rwa [abs_div, abs_of_pos hden]
    have hsq1 : |(α - σ_P k) / (α + σ_F k)| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs.le 2
    rwa [sq_abs, one_pow] at hsq1
  have hmode_ineq : ∀ k : ι,
      (σ_F k + α) * ((α - σ_P k) / (α + σ_F k)) ^ 2 ≤ σ_F k + α := fun k ↦ by
    have hk_pos : 0 < σ_F k + α := by linarith [h.sigma_F_pos k]
    nlinarith [hμ_sq_le k]
  refine ⟨?_, hmode_ineq⟩
  have hStar : IsInterfaceSolution S_F S_P (0 : V) 0 0 := by
    rw [isInterfaceSolution_iff, map_zero, map_zero]
  have hlam'_eq : lam' = rnErrorOp S_F h.isCoerciveOp_F S_P α hα lam := by
    dsimp [lam']
    have hsub := rnStep_sub_eq S_F h.isCoerciveOp_F S_P hStar α hα lam
    rwa [sub_zero, sub_zero, h.rnLeftErrorOp_eq_rnErrorOp hα] at hsub
  have h_lhs : (1 / 2 : ℝ) * ⟪lam', S_F lam'⟫_ℝ + (α / 2) * ‖lam'‖ ^ 2 =
      ∑ k : ι, ((1 / 2 : ℝ) * (σ_F k + α) *
        ((α - σ_P k) / (α + σ_F k)) ^ 2 * ⟪b k, lam⟫_ℝ ^ 2) := by
    rw [dirichletEnergy_eq_weighted_sq_sum h lam', ← b.sum_sq_inner_right lam',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hlam'_eq, inner_basis_diag (h.rnErrorOp_apply_basis hα) k lam]
    ring
  have h_rhs : (1 / 2 : ℝ) * ⟪lam, S_F lam⟫_ℝ + (α / 2) * ‖lam‖ ^ 2 =
      ∑ k : ι, ((1 / 2 : ℝ) * (σ_F k + α) * ⟪b k, lam⟫_ℝ ^ 2) := by
    rw [dirichletEnergy_eq_weighted_sq_sum h lam, ← b.sum_sq_inner_right lam,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [h_lhs, h_rhs]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  nlinarith [hmode_ineq k, sq_nonneg ⟪b k, lam⟫_ℝ]

/-- Sharp counterexample to unweighted one-step monotonicity of `cotrainingEnergy`:
on `EuclideanSpace ℝ (Fin 2)` with aligned spectra `σ_F = σ_P = ![1, 4]`, optimal impedance
`α = α⋆ = 2` (`ρ(T_RN) = 1/3 < 1`), and homogeneous forcing `χ_F = χ_P = 0` (`lamStar = 0`),
starting at the nonzero state `u_F⁰ = u_P⁰ = lam⁰ = 3 • b 1 ≠ 0` yields `E⁰ = 27` and, for
**every** learning rate `η : ℝ`, `E¹ = 35 > 27` (the target shift `lam⁰ ↦ lam¹ = -b 1` introduces a
PINN mismatch `(1/2) σ₁ ‖u_P¹ - lam¹‖² = 32` absent from an unweighted telescoping argument). -/
theorem exists_cotrainingEnergy_step_increase_for_all_lr :
    ∃ (S_F S_P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ : Fin 2 → ℝ)
      (h : HasSharedPosEigenbasis (EuclideanSpace.basisFun (Fin 2) ℝ) S_F S_P σ σ)
      (α : ℝ) (hband : alphaMin σ σ < α)
      (s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      s₀.2.2 ≠ 0 ∧ s₀.1 = s₀.2.2 ∧ s₀.2.1 = s₀.2.2 ∧
      cotrainingEnergy S_F S_P α s₀.1 s₀.2.1 s₀.2.2 0 = 27 ∧
      ∀ η : ℝ,
        let hα : 0 ≤ α := (alphaMin_nonneg σ σ).trans_lt hband |>.le
        let s₁ := cotrainingStep S_F h.isCoerciveOp_F S_P 0 0 α hα η s₀
        cotrainingEnergy S_F S_P α s₁.1 s₁.2.1 s₁.2.2 0 = 35 ∧
          cotrainingEnergy S_F S_P α s₀.1 s₀.2.1 s₀.2.2 0 <
            cotrainingEnergy S_F S_P α s₁.1 s₁.2.1 s₁.2.2 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let σ : Fin 2 → ℝ := ![1, 4]
  have hσ_pos : ∀ k, 0 < σ k := by rw [Fin.forall_fin_two]; norm_num [σ]
  let S_F := diagOp b σ
  let S_P := diagOp b σ
  let h := hasSharedPosEigenbasis_diagOp b hσ_pos hσ_pos
  have haMin : alphaMin σ σ = 0 := by
    rw [alphaMin_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max 0 (σ k - σ k)) = 0 := by
      simp [sub_self]
    rw [hsup, mul_zero]
  have hband : alphaMin σ σ < (2 : ℝ) := by rw [haMin]; norm_num
  let lam₀ : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • b 1
  let s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (lam₀, lam₀, lam₀)
  have hlam₀_ne : s₀.2.2 ≠ 0 := by
    dsimp [s₀, lam₀]
    exact smul_ne_zero (by norm_num) (b.orthonormal.ne_zero 1)
  have hSF_lam₀ : S_F lam₀ = (12 : ℝ) • b 1 := by
    dsimp [lam₀]; rw [map_smul, h.apply_F 1, smul_smul]; norm_num [σ]
  have hlam₀_norm_sq : ‖lam₀‖ ^ 2 = 9 := by
    dsimp [lam₀]; rw [norm_smul, b.norm_eq_one 1, mul_one, Real.norm_eq_abs]; norm_num
  have hE0 : cotrainingEnergy S_F S_P 2 s₀.1 s₀.2.1 s₀.2.2 0 = 27 := by
    rw [cotrainingEnergy_def]
    dsimp [s₀]
    rw [sub_self, map_zero, inner_zero_right, mul_zero, add_zero, sub_zero, hlam₀_norm_sq]
    have hinner0 : ⟪lam₀, S_F lam₀⟫_ℝ = 36 := by
      rw [hSF_lam₀, real_inner_smul_right]
      dsimp [lam₀]
      rw [real_inner_smul_left, b.inner_eq_one 1]
      norm_num
    rw [hinner0]
    norm_num
  refine ⟨S_F, S_P, σ, h, 2, hband, s₀, hlam₀_ne, rfl, rfl, hE0, fun η ↦ ?_⟩
  intro hα s₁
  have hStar : IsInterfaceSolution S_F S_P (0 : EuclideanSpace ℝ (Fin 2)) 0 0 := by
    rw [isInterfaceSolution_iff]
    simp
  have hlam₁ : s₁.2.2 = -b 1 := by
    dsimp [s₁]
    rw [cotrainingStep_snd_snd]
    have hsub := rnStep_sub_eq S_F h.isCoerciveOp_F S_P hStar 2 hα s₀.2.2
    rw [sub_zero, sub_zero, h.rnLeftErrorOp_eq_rnErrorOp hα] at hsub
    change rnStep S_F h.isCoerciveOp_F S_P 0 0 2 hα lam₀ = _
    rw [hsub]
    change (rnErrorOp S_F h.isCoerciveOp_F S_P 2 hα) ((3 : ℝ) • b 1) = -b 1
    rw [map_smul, h.rnErrorOp_apply_basis hα 1, smul_smul]
    norm_num [σ]
  have huF₁ : s₁.1 = -b 1 := hlam₁
  have huP₁ : s₁.2.1 = (3 : ℝ) • b 1 := by
    change (cotrainingStep S_F h.isCoerciveOp_F S_P 0 0 2 hα η s₀).2.1 = (3 : ℝ) • b 1
    rw [cotrainingStep_snd_fst]
    dsimp [s₀, lam₀]
    simp [sub_self, map_zero, smul_zero, sub_zero]
  have hdiff₁ : s₁.2.1 - s₁.2.2 = (4 : ℝ) • b 1 := by
    rw [huP₁, hlam₁, sub_neg_eq_add, show (3 : ℝ) • b 1 + b 1 = (3 : ℝ) • b 1 + (1 : ℝ) • b 1 by
      rw [one_smul], ← add_smul]
    norm_num
  have hSF_uF₁ : S_F s₁.1 = (-4 : ℝ) • b 1 := by
    rw [huF₁, map_neg, h.apply_F 1, neg_smul]; norm_num [σ]
  have hSP_diff₁ : S_P (s₁.2.1 - s₁.2.2) = (16 : ℝ) • b 1 := by
    rw [hdiff₁, map_smul, h.apply_P 1, smul_smul]; norm_num [σ]
  have hinner_F : ⟪s₁.1, S_F s₁.1⟫_ℝ = 4 := by
    rw [hSF_uF₁, huF₁, real_inner_smul_right, inner_neg_left, b.inner_eq_one 1]; norm_num
  have hinner_P : ⟪s₁.2.1 - s₁.2.2, S_P (s₁.2.1 - s₁.2.2)⟫_ℝ = 64 := by
    rw [hSP_diff₁, hdiff₁, real_inner_smul_left, real_inner_smul_right, b.inner_eq_one 1]
    norm_num
  have hnorm_lam₁ : ‖s₁.2.2 - 0‖ ^ 2 = 1 := by
    rw [sub_zero, hlam₁, norm_neg, b.norm_eq_one 1, one_pow]
  have hE1 : cotrainingEnergy S_F S_P 2 s₁.1 s₁.2.1 s₁.2.2 0 = 35 := by
    rw [cotrainingEnergy_def, hinner_F, hinner_P, hnorm_lam₁]
    norm_num
  exact ⟨hE1, by linarith⟩

end Papers.arxiv_2606_14181

end
end
