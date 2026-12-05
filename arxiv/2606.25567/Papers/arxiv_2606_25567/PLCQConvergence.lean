module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25567.SALMConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Polyak–Łojasiewicz Constraint Qualification, Dual Boundedness, and CAM-Stationarity

Formalization of Section 3.2 and Appendix A of Kanzow and Krüger (`arXiv:2606.25567v1`):
the infeasibility measure `Φ(x)`, the Polyak–Łojasiewicz constraint qualification (`HasPLCQ`),
the Error Bound constraint qualification (`HasErrorBoundCQ`), boundedness of SALM Lagrange
multiplier subsequences under PŁCQ (`dual_bdd_of_plcq`, `dual_bdd_of_isRegular_plcq`),
Complementarity Approximate M-stationarity (`IsCAMStationary`), CAM-stationarity of SALM limit
points under PŁCQ (`camStationary_of_plcq_salm`), and necessary CAM-stationarity for local
minimizers (`camStationary_of_isLocalMinOn`).

## Main declarations

- `Papers.arxiv_2606_25567.CompositeProgram.infeasMeasure`,
  `Papers.arxiv_2606_25567.CompositeProgram.HasPLCQ`,
  `Papers.arxiv_2606_25567.CompositeProgram.HasErrorBoundCQ`,
  `Papers.arxiv_2606_25567.CompositeProgram.contDiff_and_hasGradientAt_infeasMeasure`:
  infeasibility measure $\Phi$, PŁCQ, EB condition, and exact $C^1$ gradient formula.
- `Papers.arxiv_2606_25567.CompositeProgram.dual_bdd_of_plcq`,
  `Papers.arxiv_2606_25567.CompositeProgram.dual_bdd_of_isRegular_plcq`:
  boundedness of SALM dual subsequences under PŁCQ and local Lipschitzness of $\varphi$.
- `Papers.arxiv_2606_25567.CompositeProgram.IsCAMStationary`,
  `Papers.arxiv_2606_25567.CompositeProgram.camStationary_of_plcq_salm`,
  `Papers.arxiv_2606_25567.CompositeProgram.camStationary_of_isLocalMinOn`:
  CAM-stationarity for SALM limits under PŁCQ and for constrained local minimizers.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Section 3 and
Appendix A):
- Infeasibility measure `\eqref{eq:infeasMeasure}`, PŁCQ, and EB definitions: `infeasMeasure`,
  `HasPLCQ`, `HasErrorBoundCQ`.
- Theorem `\ref{thm:lagrangeBounded}`: `dual_bdd_of_plcq`, `dual_bdd_of_isRegular_plcq`.
- CAM-stationarity and Corollary 3.10: `IsCAMStationary`, `camStationary_of_plcq_salm`.
- Appendix A Theorem `\ref{thm:CAMnecessary}`: `camStationary_of_isLocalMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient

namespace Papers.arxiv_2606_25567

private lemma continuous_gradient_of_contDiff' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ H).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma tendsto_finset_sum'' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 0))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

namespace CompositeProgram

variable {n m p : ℕ}

/-! ### Infeasibility Measure, PŁCQ, Error Bound CQ, and Dual Boundedness -/

/-- Infeasibility measure `Φ(x) = (1 / 2) * (‖g(x)_+‖^2 + ‖h(x)‖^2)`
(`\eqref{eq:infeasMeasure}`). -/
noncomputable def infeasMeasure (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (‖posPart (P.g x)‖ ^ 2 + ‖P.h x‖ ^ 2)

/-- Definitional unfolding of `CompositeProgram.infeasMeasure`. -/
theorem infeasMeasure_def (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.infeasMeasure x = (1 / 2 : ℝ) * (‖posPart (P.g x)‖ ^ 2 + ‖P.h x‖ ^ 2) := rfl

/-- Evaluation formula for `CompositeProgram.infeasMeasure`. -/
@[simp, grind =]
theorem infeasMeasure_apply (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.infeasMeasure x = (1 / 2 : ℝ) * (‖posPart (P.g x)‖ ^ 2 + ‖P.h x‖ ^ 2) := rfl

theorem infeasMeasure_nonneg (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.infeasMeasure x := by
  rw [infeasMeasure_apply]
  positivity

theorem infeasMeasure_eq_zero_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)} :
    P.infeasMeasure x = 0 ↔ P.IsFeasible x := by
  rw [infeasMeasure_apply, isFeasible_iff]
  constructor
  · intro h
    have hsum : ‖posPart (P.g x)‖ ^ 2 + ‖P.h x‖ ^ 2 = 0 := by linarith
    have h1 : ‖posPart (P.g x)‖ = 0 := by
      nlinarith [sq_nonneg ‖posPart (P.g x)‖, sq_nonneg ‖P.h x‖]
    have h2 : ‖P.h x‖ = 0 := by
      nlinarith [sq_nonneg ‖posPart (P.g x)‖, sq_nonneg ‖P.h x‖]
    rw [norm_eq_zero] at h1 h2
    refine ⟨fun i ↦ ?_, h2⟩
    have hi : posPart (P.g x) i = 0 := by rw [h1]; rfl
    rw [posPart_apply] at hi
    exact hi ▸ le_max_right 0 (P.g x i)
  · rintro ⟨hg, hh⟩
    have hg0 : posPart (P.g x) = 0 := by
      ext i
      rw [posPart_apply]
      exact max_eq_left (hg i)
    simp [hg0, hh]

/-- Smoothness and exact gradient formula for `P.infeasMeasure` when `g, h` are `C^1`. -/
theorem contDiff_and_hasGradientAt_infeasMeasure {P : CompositeProgram n m p}
    (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 P.infeasMeasure ∧
      HasGradientAt P.infeasMeasure
        ((∑ i : Fin m, max 0 (P.g x i) • gradient (fun y ↦ P.g y i) x) +
          (∑ j : Fin p, P.h x j • gradient (fun y ↦ P.h y j) x)) x := by
  obtain ⟨hcd1, hg1⟩ := contDiff_and_hasGradientAt_augIneq hg zero_lt_one 0 x
  obtain ⟨hcd2, hg2⟩ := contDiff_and_hasGradientAt_augEq hh zero_lt_one 0 x
  have heq : P.infeasMeasure =
      fun y ↦ ((1 : ℝ) / 2) * ‖posPart (P.g y + (1 : ℝ)⁻¹ • 0)‖ ^ 2 +
        ((1 : ℝ) / 2) * ‖P.h y + (1 : ℝ)⁻¹ • 0‖ ^ 2 := by
    ext y
    simp only [infeasMeasure_apply, smul_zero, add_zero]
    ring
  rw [heq]
  refine ⟨hcd1.add hcd2, ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have hsum := hg1.hasFDerivAt.add hg2.hasFDerivAt
  simp only [PiLp.zero_apply, zero_add, one_mul] at hsum
  exact hsum

/-- The Polyak–Łojasiewicz Constraint Qualification (PŁCQ) at `x* ∈ Ω` (`Definition 3.6`):
there exist `ν > 0` and `δ > 0` such that `√(Φ(x)) ≤ ν ‖∇Φ(x)‖` for all `x ∈ B_δ(x*)`. -/
def HasPLCQ (P : CompositeProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ nu > 0, ∃ delta > 0,
      ∀ x ∈ Metric.ball xStar delta,
        Real.sqrt (P.infeasMeasure x) ≤ nu * ‖gradient P.infeasMeasure x‖

/-- Definitional unfolding of `CompositeProgram.HasPLCQ`. -/
theorem hasPLCQ_def (P : CompositeProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasPLCQ xStar =
      (P.IsFeasible xStar ∧
        ∃ nu > 0, ∃ delta > 0,
          ∀ x ∈ Metric.ball xStar delta,
            Real.sqrt (P.infeasMeasure x) ≤ nu * ‖gradient P.infeasMeasure x‖) := rfl

/-- Characterization of `CompositeProgram.HasPLCQ`. -/
@[simp, grind =]
theorem hasPLCQ_iff {P : CompositeProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)} :
    P.HasPLCQ xStar ↔
      P.IsFeasible xStar ∧
        ∃ nu > 0, ∃ delta > 0,
          ∀ x ∈ Metric.ball xStar delta,
            Real.sqrt (P.infeasMeasure x) ≤ nu * ‖gradient P.infeasMeasure x‖ := Iff.rfl

/-- The Error Bound (EB) Constraint Qualification at `x* ∈ Ω` (`Definition 3.7`):
there exist `κ > 0` and `δ > 0` such that `dist(x, Ω) ≤ κ √(Φ(x))` for all `x ∈ B_δ(x*)`. -/
def HasErrorBoundCQ (P : CompositeProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ kappa > 0, ∃ delta > 0,
      ∀ x ∈ Metric.ball xStar delta,
        Metric.infDist x P.feasibleSet ≤ kappa * Real.sqrt (P.infeasMeasure x)

/-- Definitional unfolding of `CompositeProgram.HasErrorBoundCQ`. -/
theorem hasErrorBoundCQ_def (P : CompositeProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasErrorBoundCQ xStar =
      (P.IsFeasible xStar ∧
        ∃ kappa > 0, ∃ delta > 0,
          ∀ x ∈ Metric.ball xStar delta,
            Metric.infDist x P.feasibleSet ≤ kappa * Real.sqrt (P.infeasMeasure x)) := rfl

/-- Characterization of `CompositeProgram.HasErrorBoundCQ`. -/
@[simp, grind =]
theorem hasErrorBoundCQ_iff {P : CompositeProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)} :
    P.HasErrorBoundCQ xStar ↔
      P.IsFeasible xStar ∧
        ∃ kappa > 0, ∃ delta > 0,
          ∀ x ∈ Metric.ball xStar delta,
            Metric.infDist x P.feasibleSet ≤ kappa * Real.sqrt (P.infeasMeasure x) := Iff.rfl

private lemma posPart_smul_of_nonneg {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v : EuclideanSpace ℝ (Fin k)) :
    posPart (ρ • v) = ρ • posPart v := by
  ext i
  simp only [posPart_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hρ, mul_zero]

private lemma norm_le_sqrt_card_mul {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ i : Fin k, |w i| ≤ M) :
    ‖w‖ ≤ Real.sqrt k * M := by
  rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.real_norm_sq_eq,
    ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg k)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin k, w i ^ 2
      ≤ ∑ _ : Fin k, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (w i)]
        exact sq_le_sq' (by linarith [abs_nonneg (w i), hw i]) (hw i)
    _ = (k : ℝ) * M ^ 2 := by simp

private lemma coord_tendsto_of_tendsto' {k : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin k)} (hu : Tendsto u atTop (𝓝 x)) (i : Fin k) :
    Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
  (EuclideanSpace.proj i).continuous.tendsto x |>.comp hu

private lemma salm_eventually_compl_zero' {P : CompositeProgram n m p}
    (hg : ContDiff ℝ 1 P.g)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar))
    {i : Fin m} (hi_neg : P.g xStar i < 0) :
    ∀ᶠ k in atTop, lam (σ k) i = 0 := by
  have hg_cont : Continuous (fun y ↦ P.g y i) :=
    (contDiff_euclideanSpace_iff.1 hg i).continuous
  have hgi_lim : Tendsto (fun k ↦ P.g (x (σ k)) i) atTop (𝓝 (P.g xStar i)) :=
    (hg_cont.tendsto xStar).comp hx
  rcases hsalm.rho_tendsto_or_eventually_const with hrho_inf | ⟨N, _, hN⟩
  · have hpred_lim : Tendsto (fun k ↦ σ k - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun k hk ↦ by
        have h1 : b + 1 ≤ σ k := (b + 1).le_trans hk (hσ.id_le k)
        omega⟩
    have hrho_pred : Tendsto (fun k ↦ rho (σ k - 1)) atTop atTop :=
      hrho_inf.comp hpred_lim
    have hprod_bot : Tendsto (fun k ↦ rho (σ k - 1) * P.g (x (σ k)) i) atTop atBot :=
      Filter.Tendsto.atTop_mul_neg hi_neg hrho_pred hgi_lim
    have hle_neg : ∀ᶠ k in atTop,
        u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 := by
      filter_upwards [hprod_bot.eventually (Iic_mem_atBot (-uMax))] with k hk
      have hu_le : u (σ k - 1) i ≤ uMax := (hsalm.u_mem_Icc (σ k - 1) i).2
      linarith
    filter_upwards [hle_neg, eventually_ge_atTop 1] with k hk hk1
    have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one (hk1.trans (hσ.id_le k))
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
    rw [Nat.succ_eq_add_one] at hm₀
    have hk' : u m₀ i + rho m₀ * P.g (x (m₀ + 1)) i ≤ 0 := by
      change u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 at hk
      rwa [hm₀, Nat.add_sub_cancel] at hk
    rw [hm₀, hsalm.lam_update m₀ i]
    exact max_eq_left hk'
  · have hgeom : ∀ t : ℕ,
        ‖vecMin (-P.g (x (N + t + 1))) ((rho (N + t))⁻¹ • u (N + t))‖ ≤
          tau ^ t * ‖vecMin (-P.g (x (N + 1))) ((rho N)⁻¹ • u N)‖ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← add_assoc]
        calc ‖vecMin (-P.g (x (N + t + 1 + 1))) ((rho (N + t + 1))⁻¹ • u (N + t + 1))‖
            ≤ tau * ‖vecMin (-P.g (x (N + t + 1))) ((rho (N + t))⁻¹ • u (N + t))‖ :=
              (hN (N + t + 1) (by omega)).2.2
          _ ≤ tau * (tau ^ t * ‖vecMin (-P.g (x (N + 1))) ((rho N)⁻¹ • u N)‖) :=
              mul_le_mul_of_nonneg_left ih hsalm.tau_mem_Ioo.1.le
          _ = tau ^ (t + 1) * ‖vecMin (-P.g (x (N + 1))) ((rho N)⁻¹ • u N)‖ := by ring
    have hmin_zero : Tendsto
        (fun k ↦ ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖) atTop (𝓝 0) := by
      have hpow : Tendsto
          (fun t : ℕ ↦ tau ^ t * ‖vecMin (-P.g (x (N + 1))) ((rho N)⁻¹ • u N)‖)
          atTop (𝓝 (0 * ‖vecMin (-P.g (x (N + 1))) ((rho N)⁻¹ • u N)‖)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hsalm.tau_mem_Ioo.1.le
          hsalm.tau_mem_Ioo.2).mul_const _
      rw [zero_mul] at hpow
      have hshift : Tendsto
          (fun t : ℕ ↦ ‖vecMin (-P.g (x (N + t + 1))) ((rho (N + t))⁻¹ • u (N + t))‖)
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
          (fun _ ↦ norm_nonneg _) hgeom
      exact (tendsto_add_atTop_iff_nat N).1 (by simpa [Nat.add_comm] using hshift)
    have hmin_sub : Tendsto
        (fun k ↦ vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1))‖)
          atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have hpred : Tendsto (fun k ↦ σ (k + 1) - 1) atTop atTop :=
          tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by
            have hle : k + 1 ≤ σ (k + 1) := hσ.id_le (k + 1)
            omega⟩
        have hcomp := hmin_zero.comp hpred
        refine hcomp.congr' ?_
        filter_upwards with k
        have h1 : 1 ≤ σ (k + 1) := Nat.one_le_of_lt (hσ.id_le (k + 1))
        have heq : σ (k + 1) - 1 + 1 = σ (k + 1) := Nat.sub_add_cancel h1
        dsimp only [Function.comp_def]
        rw [heq]
      refine squeeze_zero_norm (fun k ↦ ?_) h1
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1))) i
    have hu_div_zero : Tendsto (fun k ↦ (rho (σ k - 1))⁻¹ * u (σ k - 1) i) atTop (𝓝 0) := by
      have hneg_pos : 0 < -P.g xStar i := neg_pos.2 hi_neg
      have hev_eq : ∀ᶠ k in atTop,
          vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i =
            (rho (σ k - 1))⁻¹ * u (σ k - 1) i := by
        have h1 : ∀ᶠ k in atTop, (-P.g xStar i) / 2 < -P.g (x (σ k)) i :=
          hgi_lim.neg (Ioi_mem_nhds (half_lt_self hneg_pos))
        have h2 : ∀ᶠ k in atTop,
            vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i <
              (-P.g xStar i) / 2 :=
          hmin_sub (Iio_mem_nhds (half_pos hneg_pos))
        filter_upwards [h1, h2] with k hk1 hk2
        simp only [vecMin_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hk2 ⊢
        rcases le_total (-P.g (x (σ k)) i) ((rho (σ k - 1))⁻¹ * u (σ k - 1) i) with hle | hle
        · rw [min_eq_left hle] at hk2
          linarith
        · exact min_eq_right hle
      exact hmin_sub.congr' hev_eq
    have hu_zero : Tendsto (fun k ↦ u (σ k - 1) i) atTop (𝓝 0) := by
      have hev_eq : ∀ᶠ k in atTop,
          u (σ k - 1) i = rho N * ((rho (σ k - 1))⁻¹ * u (σ k - 1) i) := by
        filter_upwards [eventually_ge_atTop (N + 1)] with k hk
        have hle : k ≤ σ k := hσ.id_le k
        have hkN : N ≤ σ k - 1 := by omega
        rw [(hN (σ k - 1) hkN).1, mul_inv_cancel_left₀ (hsalm.rho_pos N).ne']
      have hmul := (tendsto_const_nhds (x := rho N)).mul hu_div_zero
      rw [mul_zero] at hmul
      exact hmul.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hsum_neg : Tendsto (fun k ↦ u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i)
        atTop (𝓝 (rho N * P.g xStar i)) := by
      have hrho_sub : Tendsto (fun k ↦ rho (σ k - 1)) atTop (𝓝 (rho N)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (N + 1)] with k hk
        have hle : k ≤ σ k := hσ.id_le k
        have hkN : N ≤ σ k - 1 := by omega
        exact (hN (σ k - 1) hkN).1.symm
      simpa [zero_add] using hu_zero.add (hrho_sub.mul hgi_lim)
    have hprod_neg : rho N * P.g xStar i < 0 :=
      mul_neg_of_pos_of_neg (hsalm.rho_pos N) hi_neg
    filter_upwards [hsum_neg (Iic_mem_nhds hprod_neg), eventually_ge_atTop 1] with k hk hk1
    have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one (hk1.trans (hσ.id_le k))
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
    rw [Nat.succ_eq_add_one] at hm₀
    have hk' : u m₀ i + rho m₀ * P.g (x (m₀ + 1)) i ≤ 0 := by
      change u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 at hk
      rwa [hm₀, Nat.add_sub_cancel] at hk
    rw [hm₀, hsalm.lam_update m₀ i]
    exact max_eq_left hk'

/-- **Boundedness of Lagrange multiplier subsequences under PŁCQ** (`Theorem 3.8` /
`thm:lagrangeBounded`): if `f, g, h` are `C^1`, `φ` is locally Lipschitz at `x*`, PŁCQ holds at
`x*`, and `x^{σ(k)} → x*` along a SALM sequence, then `{λ^{σ(k)}}` and `{μ^{σ(k)}}` are
bounded. -/
theorem dual_bdd_of_plcq {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    {xStar : EuclideanSpace ℝ (Fin n)} (hφ : IsLocallyLipschitzAt P.φ xStar)
    (hplcq : P.HasPLCQ xStar)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖lam (σ k)‖ ≤ C ∧ ‖mu (σ k)‖ ≤ C := by
  rcases hplcq with ⟨_, nu, hnu_pos, delta, hdelta_pos, hpl⟩
  obtain ⟨L_nn, U_lip, hU_lip, hLip⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hφ
  let L : ℝ := L_nn
  have hL_nonneg : 0 ≤ L := L_nn.coe_nonneg
  have hex_z : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
      z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x (k + 1)) ∧
      ‖gradient P.f (x (k + 1)) + z +
        (∑ i : Fin m, lam (k + 1) i • gradient (fun y ↦ P.g y i) (x (k + 1))) +
        (∑ j : Fin p, mu (k + 1) j • gradient (fun y ↦ P.h y j) (x (k + 1)))‖ ≤ eps k := by
    intro k
    obtain ⟨eta, heta_mem, heta_norm⟩ := hsalm.eps_stationary k
    rw [innerLimitingSubdiff_augLagrangian_eq hf hg hh (hsalm.rho_pos k)] at heta_mem
    rcases heta_mem with ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    simpa only [hsalm.lam_update k, hsalm.mu_update k] using heta_norm
  choose z hz_mem hz_norm using hex_z
  have hf_cont : Continuous (gradient P.f) := continuous_gradient_of_contDiff' hf
  have hg_cont : ∀ i : Fin m, Continuous (fun y ↦ gradient (fun w ↦ P.g w i) y) := fun i ↦
    continuous_gradient_of_contDiff' (contDiff_euclideanSpace_iff.1 hg i)
  have hh_cont : ∀ j : Fin p, Continuous (fun y ↦ gradient (fun w ↦ P.h w j) y) := fun j ↦
    continuous_gradient_of_contDiff' (contDiff_euclideanSpace_iff.1 hh j)
  obtain ⟨r₁, hr₁, hball_f⟩ := Metric.mem_nhds_iff.1
    ((hf_cont.continuousAt (x := xStar)) (Metric.ball_mem_nhds (gradient P.f xStar) zero_lt_one))
  have hex_rg : ∀ i : Fin m, ∃ r > 0, ∀ y ∈ Metric.ball xStar r,
      ‖gradient (fun w ↦ P.g w i) y‖ ≤ ‖gradient (fun w ↦ P.g w i) xStar‖ + 1 := by
    intro i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (((hg_cont i).continuousAt (x := xStar))
        (Metric.ball_mem_nhds (gradient (fun w ↦ P.g w i) xStar) zero_lt_one))
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hd : dist (gradient (fun w ↦ P.g w i) y) (gradient (fun w ↦ P.g w i) xStar) < 1 :=
      hball hy
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (gradient (fun w ↦ P.g w i) y) (gradient (fun w ↦ P.g w i) xStar)]
  choose rg hrg hball_g using hex_rg
  have hex_rh : ∀ j : Fin p, ∃ r > 0, ∀ y ∈ Metric.ball xStar r,
      ‖gradient (fun w ↦ P.h w j) y‖ ≤ ‖gradient (fun w ↦ P.h w j) xStar‖ + 1 := by
    intro j
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (((hh_cont j).continuousAt (x := xStar))
        (Metric.ball_mem_nhds (gradient (fun w ↦ P.h w j) xStar) zero_lt_one))
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hd : dist (gradient (fun w ↦ P.h w j) y) (gradient (fun w ↦ P.h w j) xStar) < 1 :=
      hball hy
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (gradient (fun w ↦ P.h w j) y) (gradient (fun w ↦ P.h w j) xStar)]
  choose rh hrh hball_h using hex_rh
  have hex_M_g : ∃ M_g : ℝ, 0 ≤ M_g ∧
      M_g = ∑ i : Fin m, (‖gradient (fun w ↦ P.g w i) xStar‖ + 1) :=
    ⟨_, Finset.sum_nonneg fun i _ ↦ add_nonneg (norm_nonneg _) zero_le_one, rfl⟩
  obtain ⟨M_g, hM_g_nonneg, hM_g_eq⟩ := hex_M_g
  have hex_M_h : ∃ M_h : ℝ, 0 ≤ M_h ∧
      M_h = ∑ j : Fin p, (‖gradient (fun w ↦ P.h w j) xStar‖ + 1) :=
    ⟨_, Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) zero_le_one, rfl⟩
  obtain ⟨M_h, hM_h_nonneg, hM_h_eq⟩ := hex_M_h
  obtain ⟨r₂, hr₂, hball_lip⟩ := Metric.mem_nhds_iff.1 hU_lip
  have hU_nhds : ∀ y ∈ Metric.ball xStar (r₂ / 2), U_lip ∈ 𝓝 y := fun y hy ↦
    mem_of_superset (Metric.ball_mem_nhds y (half_pos hr₂)) fun w hw ↦ hball_lip (by
      rw [Metric.mem_ball] at hy hw ⊢
      linarith [dist_triangle w y xStar])
  have hmem_ball : ∀ᶠ k in atTop,
      x (σ k) ∈ Metric.ball xStar delta ∧
      x (σ k) ∈ Metric.ball xStar r₁ ∧
      x (σ k) ∈ Metric.ball xStar (r₂ / 2) ∧
      (∀ i : Fin m, x (σ k) ∈ Metric.ball xStar (rg i)) ∧
      (∀ j : Fin p, x (σ k) ∈ Metric.ball xStar (rh j)) := by
    have h1 := hx (Metric.ball_mem_nhds xStar hdelta_pos)
    have h2 := hx (Metric.ball_mem_nhds xStar hr₁)
    have h3 := hx (Metric.ball_mem_nhds xStar (half_pos hr₂))
    have h4 : ∀ᶠ k in atTop, ∀ i : Fin m, x (σ k) ∈ Metric.ball xStar (rg i) :=
      eventually_all.2 fun i ↦ hx (Metric.ball_mem_nhds xStar (hrg i))
    have h5 : ∀ᶠ k in atTop, ∀ j : Fin p, x (σ k) ∈ Metric.ball xStar (rh j) :=
      eventually_all.2 fun j ↦ hx (Metric.ball_mem_nhds xStar (hrh j))
    filter_upwards [h1, h2, h3, h4, h5] with k a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  have heps_le : ∀ᶠ k in atTop, eps (σ k - 1) ≤ 1 := by
    have hpred : Tendsto (fun k ↦ σ k - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun k hk ↦ by
        have h1 : b + 1 ≤ σ k := (b + 1).le_trans hk (hσ.id_le k)
        omega⟩
    exact (hsalm.eps_tendsto.comp hpred) (Iic_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmem_ball.and (heps_le.and (eventually_ge_atTop 1)))
  obtain ⟨M₁, hM₁_eq⟩ : ∃ M₁ : ℝ, M₁ = max uMax (max |vMin| |vMax|) := ⟨_, rfl⟩
  have hM₁_nonneg : 0 ≤ M₁ := by
    rw [hM₁_eq]
    exact le_trans hsalm.uMax_pos.le (le_max_left _ _)
  obtain ⟨S, hS_eq⟩ :
      ∃ S : ℝ, S = M₁ * (M_g + M_h) + (‖gradient P.f xStar‖ + 1) + L + 1 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁_eq⟩ :
      ∃ B₁ : ℝ, B₁ = max (Real.sqrt m * M₁ + Real.sqrt 2 * nu * S)
        (Real.sqrt p * M₁ + Real.sqrt 2 * nu * S) := ⟨_, rfl⟩
  have htail_bound : ∀ k ≥ N, ‖lam (σ k)‖ ≤ B₁ ∧ ‖mu (σ k)‖ ≤ B₁ := by
    intro k hk
    rcases hN k hk with ⟨⟨hk_delta, hk_r₁, hk_r₂, hk_rg, hk_rh⟩, hk_eps, hk_ge1⟩
    have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one (hk_ge1.trans (hσ.id_le k))
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
    have hm₀_eq : m₀ = σ k - 1 := by omega
    have hrho_pos : 0 < rho m₀ := hsalm.rho_pos m₀
    have hz_lip : ‖z m₀‖ ≤ L := by
      have hloc : IsLocallyLipschitzWithAt L P.φ (x (σ k)) :=
        ⟨hL_nonneg, U_lip, hU_nhds (x (σ k)) hk_r₂, fun y hy w hw ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul y hy w hw⟩
      have hmem_z : z m₀ ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x (σ k)) := by
        rw [hm₀]
        exact hz_mem m₀
      exact norm_le_of_mem_innerLimitingSubdiff_real hloc hmem_z
    have hf_b : ‖gradient P.f (x (σ k))‖ ≤ ‖gradient P.f xStar‖ + 1 := by
      have hd : dist (gradient P.f (x (σ k))) (gradient P.f xStar) < 1 := hball_f hk_r₁
      rw [dist_eq_norm] at hd
      linarith [norm_sub_norm_le (gradient P.f (x (σ k))) (gradient P.f xStar)]
    obtain ⟨E_k, hE_k_eq⟩ : ∃ E_k : EuclideanSpace ℝ (Fin n), E_k =
        gradient P.f (x (σ k)) + z m₀ +
          (∑ i : Fin m, lam (σ k) i • gradient (fun y ↦ P.g y i) (x (σ k))) +
          (∑ j : Fin p, mu (σ k) j • gradient (fun y ↦ P.h y j) (x (σ k))) := ⟨_, rfl⟩
    have hE_b : ‖E_k‖ ≤ 1 := by
      have h1 : ‖E_k‖ ≤ eps m₀ := by
        rw [hE_k_eq, hm₀]
        exact hz_norm m₀
      exact h1.trans (hm₀_eq ▸ hk_eps)
    obtain ⟨_, hgrad_phi⟩ := contDiff_and_hasGradientAt_infeasMeasure hg hh (x (σ k))
    have hphi_eq : rho m₀ • gradient P.infeasMeasure (x (σ k)) =
        (∑ i : Fin m, (rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i) •
          gradient (fun y ↦ P.g y i) (x (σ k))) +
        (∑ j : Fin p, (rho m₀ * P.h (x (σ k)) j - mu (σ k) j) •
          gradient (fun y ↦ P.h y j) (x (σ k))) +
        (E_k - gradient P.f (x (σ k)) - z m₀) := by
      rw [hgrad_phi.gradient, hE_k_eq]
      simp only [smul_add, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib]
      abel
    have hgrad_phi_bound : rho m₀ * ‖gradient P.infeasMeasure (x (σ k))‖ ≤ S := by
      have hnorm_smul : rho m₀ * ‖gradient P.infeasMeasure (x (σ k))‖ =
          ‖rho m₀ • gradient P.infeasMeasure (x (σ k))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hrho_pos.le]
      rw [hnorm_smul, hphi_eq]
      have hterm1 :
          ‖∑ i : Fin m, (rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i) •
            gradient (fun y ↦ P.g y i) (x (σ k))‖ ≤ M₁ * M_g := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin m, ‖(rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i) •
              gradient (fun y ↦ P.g y i) (x (σ k))‖
            ≤ ∑ i : Fin m, M₁ * (‖gradient (fun w ↦ P.g w i) xStar‖ + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hdiff_le : |rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i| ≤ M₁ := by
                have hlam_eq : lam (σ k) i = max 0 (u m₀ i + rho m₀ * P.g (x (σ k)) i) := by
                  rw [hm₀, hsalm.lam_update m₀ i]
                rw [hlam_eq]
                have hmax_eq : rho m₀ * max 0 (P.g (x (σ k)) i) =
                    max 0 (rho m₀ * P.g (x (σ k)) i) := by
                  rw [mul_max_of_nonneg _ _ hrho_pos.le, mul_zero]
                rw [hmax_eq]
                have h_abs : |max 0 (rho m₀ * P.g (x (σ k)) i) -
                    max 0 (u m₀ i + rho m₀ * P.g (x (σ k)) i)| ≤ |u m₀ i| := by
                  rcases le_total 0 (rho m₀ * P.g (x (σ k)) i) with h1 | h1 <;>
                  rcases le_total 0 (u m₀ i + rho m₀ * P.g (x (σ k)) i) with h2 | h2
                  · rw [max_eq_right h1, max_eq_right h2, sub_add_cancel_right, abs_neg]
                  · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
                    have hu_nn : 0 ≤ u m₀ i := (hsalm.u_mem_Icc m₀ i).1
                    linarith [le_abs_self (u m₀ i)]
                  · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
                    have hu_nn : 0 ≤ u m₀ i := (hsalm.u_mem_Icc m₀ i).1
                    linarith [le_abs_self (u m₀ i)]
                  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
                    exact abs_nonneg _
                have hu_le : |u m₀ i| ≤ M₁ := by
                  have hu := hsalm.u_mem_Icc m₀ i
                  rw [abs_of_nonneg hu.1, hM₁_eq]
                  exact hu.2.trans (le_max_left _ _)
                exact h_abs.trans hu_le
              exact mul_le_mul hdiff_le (hball_g i (x (σ k)) (hk_rg i))
                (norm_nonneg _) hM₁_nonneg
          _ = M₁ * M_g := by rw [← Finset.mul_sum, ← hM_g_eq]
      have hterm2 :
          ‖∑ j : Fin p, (rho m₀ * P.h (x (σ k)) j - mu (σ k) j) •
            gradient (fun y ↦ P.h y j) (x (σ k))‖ ≤ M₁ * M_h := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin p, ‖(rho m₀ * P.h (x (σ k)) j - mu (σ k) j) •
              gradient (fun y ↦ P.h y j) (x (σ k))‖
            ≤ ∑ j : Fin p, M₁ * (‖gradient (fun w ↦ P.h w j) xStar‖ + 1) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hdiff_le : |rho m₀ * P.h (x (σ k)) j - mu (σ k) j| ≤ M₁ := by
                have hmu_eq : mu (σ k) j = v m₀ j + rho m₀ * P.h (x (σ k)) j := by
                  rw [hm₀, hsalm.mu_update m₀ j]
                rw [hmu_eq, show rho m₀ * P.h (x (σ k)) j - (v m₀ j + rho m₀ * P.h (x (σ k)) j) =
                  -v m₀ j by ring, abs_neg]
                have hv := hsalm.v_mem_Icc m₀ j
                have hv_abs : |v m₀ j| ≤ max |vMin| |vMax| := by
                  rw [abs_le]
                  exact ⟨by linarith [hv.1, neg_abs_le vMin, le_max_left |vMin| |vMax|],
                    by linarith [hv.2, le_abs_self vMax, le_max_right |vMin| |vMax|]⟩
                rw [hM₁_eq]
                exact hv_abs.trans (le_max_right _ _)
              exact mul_le_mul hdiff_le (hball_h j (x (σ k)) (hk_rh j))
                (norm_nonneg _) hM₁_nonneg
          _ = M₁ * M_h := by rw [← Finset.mul_sum, ← hM_h_eq]
      have hterm3 : ‖E_k - gradient P.f (x (σ k)) - z m₀‖ ≤ (‖gradient P.f xStar‖ + 1) + L + 1 := by
        calc ‖E_k - gradient P.f (x (σ k)) - z m₀‖
            ≤ ‖E_k - gradient P.f (x (σ k))‖ + ‖z m₀‖ := norm_sub_le _ _
          _ ≤ (‖E_k‖ + ‖gradient P.f (x (σ k))‖) + ‖z m₀‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ (1 + (‖gradient P.f xStar‖ + 1)) + L := by linarith
          _ = (‖gradient P.f xStar‖ + 1) + L + 1 := by ring
      calc ‖(∑ i : Fin m, (rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i) •
              gradient (fun y ↦ P.g y i) (x (σ k))) +
            (∑ j : Fin p, (rho m₀ * P.h (x (σ k)) j - mu (σ k) j) •
              gradient (fun y ↦ P.h y j) (x (σ k))) +
            (E_k - gradient P.f (x (σ k)) - z m₀)‖
          ≤ ‖(∑ i : Fin m, (rho m₀ * max 0 (P.g (x (σ k)) i) - lam (σ k) i) •
              gradient (fun y ↦ P.g y i) (x (σ k))) +
            (∑ j : Fin p, (rho m₀ * P.h (x (σ k)) j - mu (σ k) j) •
              gradient (fun y ↦ P.h y j) (x (σ k)))‖ +
            ‖E_k - gradient P.f (x (σ k)) - z m₀‖ := norm_add_le _ _
        _ ≤ (M₁ * M_g + M₁ * M_h) + ((‖gradient P.f xStar‖ + 1) + L + 1) :=
            add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3
        _ = S := by rw [hS_eq]; ring
    have hphi_sqrt : rho m₀ * Real.sqrt (P.infeasMeasure (x (σ k))) ≤ nu * S := by
      have h1 : Real.sqrt (P.infeasMeasure (x (σ k))) ≤
          nu * ‖gradient P.infeasMeasure (x (σ k))‖ := hpl (x (σ k)) hk_delta
      calc rho m₀ * Real.sqrt (P.infeasMeasure (x (σ k)))
          ≤ rho m₀ * (nu * ‖gradient P.infeasMeasure (x (σ k))‖) :=
            mul_le_mul_of_nonneg_left h1 hrho_pos.le
        _ = nu * (rho m₀ * ‖gradient P.infeasMeasure (x (σ k))‖) := by ring
        _ ≤ nu * S := mul_le_mul_of_nonneg_left hgrad_phi_bound hnu_pos.le
    have hpos_g_le :
        ‖posPart (P.g (x (σ k)))‖ ≤ Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k))) := by
      have hsq : ‖posPart (P.g (x (σ k)))‖ ^ 2 ≤ 2 * P.infeasMeasure (x (σ k)) := by
        rw [infeasMeasure_apply]
        linarith [sq_nonneg ‖P.h (x (σ k))‖]
      calc ‖posPart (P.g (x (σ k)))‖
          = Real.sqrt (‖posPart (P.g (x (σ k)))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * P.infeasMeasure (x (σ k))) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k))) :=
            Real.sqrt_mul (by norm_num) _
    have hh_le : ‖P.h (x (σ k))‖ ≤ Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k))) := by
      have hsq : ‖P.h (x (σ k))‖ ^ 2 ≤ 2 * P.infeasMeasure (x (σ k)) := by
        rw [infeasMeasure_apply]
        linarith [sq_nonneg ‖posPart (P.g (x (σ k)))‖]
      calc ‖P.h (x (σ k))‖
          = Real.sqrt (‖P.h (x (σ k))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * P.infeasMeasure (x (σ k))) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k))) :=
            Real.sqrt_mul (by norm_num) _
    have hlam_norm : ‖lam (σ k)‖ ≤ B₁ := by
      have hlam_vec : lam (σ k) = posPart (u m₀ + rho m₀ • P.g (x (σ k))) := by
        ext i
        rw [posPart_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm₀, hsalm.lam_update m₀ i]
      have hu_norm : ‖u m₀‖ ≤ Real.sqrt m * M₁ :=
        norm_le_sqrt_card_mul (u m₀) hM₁_nonneg fun i ↦ by
          have hu := hsalm.u_mem_Icc m₀ i
          rw [abs_of_nonneg hu.1, hM₁_eq]
          exact hu.2.trans (le_max_left _ _)
      have htri : ‖posPart (u m₀ + rho m₀ • P.g (x (σ k)))‖ ≤
          ‖posPart (u m₀ + rho m₀ • P.g (x (σ k))) - posPart (rho m₀ • P.g (x (σ k)))‖ +
            ‖posPart (rho m₀ • P.g (x (σ k)))‖ := by
        calc ‖posPart (u m₀ + rho m₀ • P.g (x (σ k)))‖
            = ‖(posPart (u m₀ + rho m₀ • P.g (x (σ k))) - posPart (rho m₀ • P.g (x (σ k)))) +
                posPart (rho m₀ • P.g (x (σ k)))‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hdiff_u :
          ‖posPart (u m₀ + rho m₀ • P.g (x (σ k))) - posPart (rho m₀ • P.g (x (σ k)))‖ ≤
            ‖u m₀‖ := by
        have h1 := norm_posPart_sub_le (u m₀ + rho m₀ • P.g (x (σ k))) (rho m₀ • P.g (x (σ k)))
        rwa [add_sub_cancel_right] at h1
      have hscaled : ‖posPart (rho m₀ • P.g (x (σ k)))‖ ≤ Real.sqrt 2 * (nu * S) := by
        rw [posPart_smul_of_nonneg hrho_pos.le, norm_smul, Real.norm_of_nonneg hrho_pos.le]
        calc rho m₀ * ‖posPart (P.g (x (σ k)))‖
            ≤ rho m₀ * (Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k)))) :=
              mul_le_mul_of_nonneg_left hpos_g_le hrho_pos.le
          _ = Real.sqrt 2 * (rho m₀ * Real.sqrt (P.infeasMeasure (x (σ k)))) := by ring
          _ ≤ Real.sqrt 2 * (nu * S) :=
              mul_le_mul_of_nonneg_left hphi_sqrt (Real.sqrt_nonneg 2)
      rw [hlam_vec, hB₁_eq]
      have hle_max : Real.sqrt m * M₁ + Real.sqrt 2 * (nu * S) ≤
          max (Real.sqrt m * M₁ + Real.sqrt 2 * nu * S)
            (Real.sqrt p * M₁ + Real.sqrt 2 * nu * S) := by
        rw [mul_assoc]
        exact le_max_left _ _
      linarith
    have hmu_norm : ‖mu (σ k)‖ ≤ B₁ := by
      have hmu_vec : mu (σ k) = v m₀ + rho m₀ • P.h (x (σ k)) := by
        ext j
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm₀, hsalm.mu_update m₀ j]
      have hv_norm : ‖v m₀‖ ≤ Real.sqrt p * M₁ :=
        norm_le_sqrt_card_mul (v m₀) hM₁_nonneg fun j ↦ by
          have hv := hsalm.v_mem_Icc m₀ j
          have hv_abs : |v m₀ j| ≤ max |vMin| |vMax| := by
            rw [abs_le]
            exact ⟨by linarith [hv.1, neg_abs_le vMin, le_max_left |vMin| |vMax|],
              by linarith [hv.2, le_abs_self vMax, le_max_right |vMin| |vMax|]⟩
          rw [hM₁_eq]
          exact hv_abs.trans (le_max_right _ _)
      have hscaled : ‖rho m₀ • P.h (x (σ k))‖ ≤ Real.sqrt 2 * (nu * S) := by
        rw [norm_smul, Real.norm_of_nonneg hrho_pos.le]
        calc rho m₀ * ‖P.h (x (σ k))‖
            ≤ rho m₀ * (Real.sqrt 2 * Real.sqrt (P.infeasMeasure (x (σ k)))) :=
              mul_le_mul_of_nonneg_left hh_le hrho_pos.le
          _ = Real.sqrt 2 * (rho m₀ * Real.sqrt (P.infeasMeasure (x (σ k)))) := by ring
          _ ≤ Real.sqrt 2 * (nu * S) :=
              mul_le_mul_of_nonneg_left hphi_sqrt (Real.sqrt_nonneg 2)
      rw [hmu_vec, hB₁_eq]
      have htri := norm_add_le (v m₀) (rho m₀ • P.h (x (σ k)))
      have hle_max : Real.sqrt p * M₁ + Real.sqrt 2 * (nu * S) ≤
          max (Real.sqrt m * M₁ + Real.sqrt 2 * nu * S)
            (Real.sqrt p * M₁ + Real.sqrt 2 * nu * S) := by
        rw [mul_assoc]
        exact le_max_right _ _
      linarith
    exact ⟨hlam_norm, hmu_norm⟩
  let B₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
    fun k ↦ max ‖lam (σ k)‖ ‖mu (σ k)‖
  refine ⟨max B₀ B₁, fun k ↦ ?_⟩
  rcases lt_or_ge k (N + 1) with hk | hk
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 hk
    have hsup := Finset.le_sup' (fun j ↦ max ‖lam (σ j)‖ ‖mu (σ j)‖) hmem
    exact ⟨(le_max_left _ _).trans (hsup.trans (le_max_left _ _)),
      (le_max_right _ _).trans (hsup.trans (le_max_left _ _))⟩
  · have hkN : N ≤ k := Nat.le_of_succ_le hk
    exact ⟨(htail_bound k hkN).1.trans (le_max_right _ _),
      (htail_bound k hkN).2.trans (le_max_right _ _)⟩

/-- Standing-regularity version of `Theorem 3.8` (`thm:lagrangeBounded`). -/
theorem dual_bdd_of_isRegular_plcq {P : CompositeProgram n m p} (hP : P.IsRegular)
    {xStar : EuclideanSpace ℝ (Fin n)} (hplcq : P.HasPLCQ xStar)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖lam (σ k)‖ ≤ C ∧ ‖mu (σ k)‖ ≤ C :=
  dual_bdd_of_plcq hP.contDiff_f hP.contDiff_g hP.contDiff_h
    (locallyLipschitzAt_iff_isLocallyLipschitzAt.1 (hP.locallyLipschitz_φ.locallyLipschitzAt xStar))
    hplcq hsalm hσ hx

/-! ### CAM-Stationarity for SALM Limit Points and Local Minimizers -/

/-- Complementarity Approximate M-stationarity (CAM-stationarity) of `x*` for `P`
(`Definition 3.9`). -/
def IsCAMStationary (P : CompositeProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (x eta : ℕ → EuclideanSpace ℝ (Fin n))
      (lam : ℕ → EuclideanSpace ℝ (Fin m))
      (mu : ℕ → EuclideanSpace ℝ (Fin p)),
      (∀ k i, 0 ≤ lam k i) ∧
      (∀ k, ∀ i ∉ P.activeSet xStar, lam k i = 0) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ k, ∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x k),
        eta k = gradient P.f (x k) + z +
          (∑ i : Fin m, lam k i • gradient (fun y ↦ P.g y i) (x k)) +
          (∑ j : Fin p, mu k j • gradient (fun y ↦ P.h y j) (x k))) ∧
      Tendsto (fun k ↦ ‖eta k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (∑ i ∈ P.activeSet xStar, |lam k i * P.g (x k) i|) +
        (∑ j : Fin p, |mu k j * P.h (x k) j|)) atTop (𝓝 0)

/-- Definitional unfolding of `CompositeProgram.IsCAMStationary`. -/
theorem isCAMStationary_def (P : CompositeProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCAMStationary xStar =
      (P.IsFeasible xStar ∧
        ∃ (x eta : ℕ → EuclideanSpace ℝ (Fin n))
          (lam : ℕ → EuclideanSpace ℝ (Fin m))
          (mu : ℕ → EuclideanSpace ℝ (Fin p)),
          (∀ k i, 0 ≤ lam k i) ∧
          (∀ k, ∀ i ∉ P.activeSet xStar, lam k i = 0) ∧
          Tendsto x atTop (𝓝 xStar) ∧
          (∀ k, ∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x k),
            eta k = gradient P.f (x k) + z +
              (∑ i : Fin m, lam k i • gradient (fun y ↦ P.g y i) (x k)) +
              (∑ j : Fin p, mu k j • gradient (fun y ↦ P.h y j) (x k))) ∧
          Tendsto (fun k ↦ ‖eta k‖) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ (∑ i ∈ P.activeSet xStar, |lam k i * P.g (x k) i|) +
            (∑ j : Fin p, |mu k j * P.h (x k) j|)) atTop (𝓝 0)) := rfl

/-- Characterization of `CompositeProgram.IsCAMStationary`. -/
@[simp, grind =]
theorem isCAMStationary_iff {P : CompositeProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    P.IsCAMStationary xStar ↔
      P.IsFeasible xStar ∧
        ∃ (x eta : ℕ → EuclideanSpace ℝ (Fin n))
          (lam : ℕ → EuclideanSpace ℝ (Fin m))
          (mu : ℕ → EuclideanSpace ℝ (Fin p)),
          (∀ k i, 0 ≤ lam k i) ∧
          (∀ k, ∀ i ∉ P.activeSet xStar, lam k i = 0) ∧
          Tendsto x atTop (𝓝 xStar) ∧
          (∀ k, ∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x k),
            eta k = gradient P.f (x k) + z +
              (∑ i : Fin m, lam k i • gradient (fun y ↦ P.g y i) (x k)) +
              (∑ j : Fin p, mu k j • gradient (fun y ↦ P.h y j) (x k))) ∧
          Tendsto (fun k ↦ ‖eta k‖) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ (∑ i ∈ P.activeSet xStar, |lam k i * P.g (x k) i|) +
            (∑ j : Fin p, |mu k j * P.h (x k) j|)) atTop (𝓝 0) := Iff.rfl

/-- **CAM-stationarity of SALM limit points under PŁCQ** (`Corollary 3.10`): if `P` is regular,
`x*` satisfies PŁCQ, and a subsequence `{x^{σ(k)}}` of a SALM sequence converges to `x*`, then `x*`
is CAM-stationary. -/
theorem camStationary_of_plcq_salm {P : CompositeProgram n m p} (hP : P.IsRegular)
    {xStar : EuclideanSpace ℝ (Fin n)} (hplcq : P.HasPLCQ xStar)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar)) :
    P.IsCAMStationary xStar := by
  have hx_feas : P.IsFeasible xStar := hplcq.1
  obtain ⟨C, hC⟩ := dual_bdd_of_isRegular_plcq hP hplcq hsalm hσ hx
  have hex_eta : ∀ k : ℕ, ∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x (k + 1)),
      ‖gradient P.f (x (k + 1)) + z +
        (∑ i : Fin m, lam (k + 1) i • gradient (fun y ↦ P.g y i) (x (k + 1))) +
        (∑ j : Fin p, mu (k + 1) j • gradient (fun y ↦ P.h y j) (x (k + 1)))‖ ≤ eps k := by
    intro k
    obtain ⟨eta, heta_mem, heta_norm⟩ := hsalm.eps_stationary k
    rw [innerLimitingSubdiff_augLagrangian_eq hP.contDiff_f hP.contDiff_g hP.contDiff_h
      (hsalm.rho_pos k)] at heta_mem
    rcases heta_mem with ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    simpa only [hsalm.lam_update k, hsalm.mu_update k] using heta_norm
  choose z hz_mem hz_norm using hex_eta
  have hcompl_ev : ∀ᶠ k in atTop, ∀ i ∉ P.activeSet xStar, lam (σ k) i = 0 := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ P.activeSet xStar
    · exact Eventually.of_forall fun _ hnot ↦ False.elim (hnot hi)
    · have hi_neg : P.g xStar i < 0 := by
        rw [mem_activeSet_iff] at hi
        exact lt_of_le_of_ne (hx_feas.1 i) hi
      filter_upwards [salm_eventually_compl_zero' hP.contDiff_g hsalm hσ hx hi_neg] with k hk _
      exact hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hcompl_ev
  let N : ℕ := max N₀ 1
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x (σ (k + N))
  let lam' : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ lam (σ (k + N))
  let mu' : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ mu (σ (k + N))
  let eta' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    gradient P.f (x' k) + z (σ (k + N) - 1) +
      (∑ i : Fin m, lam' k i • gradient (fun y ↦ P.g y i) (x' k)) +
      (∑ j : Fin p, mu' k j • gradient (fun y ↦ P.h y j) (x' k))
  refine ⟨hx_feas, x', eta', lam', mu',
    fun k i ↦ hsalm.lam_nonneg (σ (k + N)) i,
    fun k i hi ↦ hN₀ (k + N) (le_trans (le_max_left N₀ 1) (Nat.le_add_left N k)) i hi,
    hx.comp (tendsto_add_atTop_nat N), ?_, ?_, ?_⟩
  · intro k
    have hpos_k : 0 < σ (k + N) :=
      lt_of_lt_of_le zero_lt_one ((le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)).trans
        (hσ.id_le (k + N)))
    have heq : σ (k + N) - 1 + 1 = σ (k + N) := Nat.sub_add_cancel hpos_k
    refine ⟨z (σ (k + N) - 1), ?_, rfl⟩
    dsimp only [x']
    simpa only [heq] using hz_mem (σ (k + N) - 1)
  · have hpred_lim : Tendsto (fun k ↦ σ (k + N) - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun k hk ↦ by
        have h1 : b + 1 ≤ σ (k + N) := (b + 1).le_trans (hk.trans (Nat.le_add_right k N))
          (hσ.id_le (k + N))
        omega⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsalm.eps_tendsto.comp hpred_lim)
    have hpos_k : 0 < σ (k + N) :=
      lt_of_lt_of_le zero_lt_one ((le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)).trans
        (hσ.id_le (k + N)))
    have heq : σ (k + N) - 1 + 1 = σ (k + N) := Nat.sub_add_cancel hpos_k
    dsimp only [eta', x', lam', mu', Function.comp_def]
    simpa only [heq] using hz_norm (σ (k + N) - 1)
  · have hx'_lim : Tendsto x' atTop (𝓝 xStar) := hx.comp (tendsto_add_atTop_nat N)
    have hsum1 : Tendsto (fun k ↦ ∑ i ∈ P.activeSet xStar, |lam' k i * P.g (x' k) i|)
        atTop (𝓝 0) := by
      have hterm : ∀ i ∈ P.activeSet xStar,
          Tendsto (fun k ↦ |lam' k i * P.g (x' k) i|) atTop (𝓝 0) := by
        intro i hi
        rw [mem_activeSet_iff] at hi
        have hgi_zero : Tendsto (fun k ↦ |P.g (x' k) i|) atTop (𝓝 0) := by
          have hg_c : Continuous (fun y ↦ P.g y i) :=
            (contDiff_euclideanSpace_iff.1 hP.contDiff_g i).continuous
          have h1 := ((hg_c.tendsto xStar).comp hx'_lim).abs
          simpa [hi] using h1
        have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hC 0).1
        have hbound : Tendsto (fun k ↦ C * |P.g (x' k) i|) atTop (𝓝 0) := by
          simpa using hgi_zero.const_mul C
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hbound
        rw [abs_mul]
        have hlam_le : |lam' k i| ≤ C :=
          (PiLp.norm_apply_le (lam (σ (k + N))) i).trans (hC (k + N)).1
        exact mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
      simpa using tendsto_finset_sum'' (P.activeSet xStar) hterm
    have hsum2 : Tendsto (fun k ↦ ∑ j : Fin p, |mu' k j * P.h (x' k) j|) atTop (𝓝 0) := by
      have hterm : ∀ j : Fin p, Tendsto (fun k ↦ |mu' k j * P.h (x' k) j|) atTop (𝓝 0) := by
        intro j
        have hhj_zero : Tendsto (fun k ↦ |P.h (x' k) j|) atTop (𝓝 0) := by
          have hh_c : Continuous (fun y ↦ P.h y j) :=
            (contDiff_euclideanSpace_iff.1 hP.contDiff_h j).continuous
          have h1 := ((hh_c.tendsto xStar).comp hx'_lim).abs
          have hj0 : P.h xStar j = 0 := by rw [hx_feas.2]; rfl
          simpa [hj0] using h1
        have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hC 0).2
        have hbound : Tendsto (fun k ↦ C * |P.h (x' k) j|) atTop (𝓝 0) := by
          simpa using hhj_zero.const_mul C
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hbound
        rw [abs_mul]
        have hmu_le : |mu' k j| ≤ C :=
          (PiLp.norm_apply_le (mu (σ (k + N))) j).trans (hC (k + N)).2
        exact mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
      simpa using tendsto_finset_sum'' Finset.univ (fun j _ ↦ hterm j)
    simpa using hsum1.add hsum2

private lemma contDiff_and_hasGradientAt_half_norm_sq_sub {n : ℕ}
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2) ∧
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2)
        (x - xStar) x := by
  have hsub_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xStar) :=
    contDiff_id.sub contDiff_const
  refine ⟨contDiff_const.mul (hsub_cd.norm_sq ℝ), ?_⟩
  have hsub_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - xStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const xStar
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsub_fd.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext v
  have h1 : ((toDual ℝ (EuclideanSpace ℝ (Fin n))) (x - xStar)) v = ⟪x - xStar, v⟫_ℝ := rfl
  have h2 : ((innerSL ℝ) (x - xStar)) v = ⟪x - xStar, v⟫_ℝ := rfl
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, h1, h2, smul_eq_mul]
  ring

/-- **Necessary optimality condition via CAM-stationarity** (`Appendix A, Theorem A.1` /
`thm:CAMnecessary`): every local minimizer `x*` of a regular composite program `P` is
CAM-stationary. -/
theorem camStationary_of_isLocalMinOn {P : CompositeProgram n m p} (hP : P.IsRegular)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_feas : P.IsFeasible xStar)
    (hmin : IsLocalMinOn (fun y ↦ P.f y + P.φ y) P.feasibleSet xStar) :
    P.IsCAMStationary xStar := by
  have hobj_cont : Continuous (fun y ↦ P.f y + P.φ y) :=
    hP.contDiff_f.continuous.add hP.locallyLipschitz_φ.continuous
  have hphi_cont : Continuous P.infeasMeasure :=
    (contDiff_and_hasGradientAt_infeasMeasure hP.contDiff_g hP.contDiff_h xStar).1.continuous
  rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff] at hmin
  obtain ⟨r_ball, hr_ball, hball_min⟩ := hmin
  let delta : ℝ := r_ball / 2
  have hdelta_pos : 0 < delta := half_pos hr_ball
  let auxObj : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
    P.f y + P.φ y + (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2 + ((k : ℝ) + 1) * P.infeasMeasure y
  have haux_cont : ∀ k : ℕ, Continuous (auxObj k) := fun k ↦
    ((hobj_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).add
      (continuous_const.mul hphi_cont))
  have hex_min : ∀ k : ℕ, ∃ y ∈ Metric.closedBall xStar delta,
      IsMinOn (auxObj k) (Metric.closedBall xStar delta) y := fun k ↦
    (isCompact_closedBall xStar delta).exists_isMinOn
      ⟨xStar, Metric.mem_closedBall_self hdelta_pos.le⟩ (haux_cont k).continuousOn
  choose x hx_ball hx_min using hex_min
  have hx_opt : ∀ k : ℕ,
      P.f (x k) + P.φ (x k) + (1 / 2 : ℝ) * ‖x k - xStar‖ ^ 2 +
        ((k : ℝ) + 1) * P.infeasMeasure (x k) ≤ P.f xStar + P.φ xStar := by
    intro k
    have h1 := hx_min k (Metric.mem_closedBall_self hdelta_pos.le)
    have hphi0 : P.infeasMeasure xStar = 0 := infeasMeasure_eq_zero_iff.2 hx_feas
    have hstar : auxObj k xStar = P.f xStar + P.φ xStar := by
      dsimp only [auxObj]
      rw [hphi0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_zero, add_zero]
    exact hstar ▸ h1
  obtain ⟨zStar, hzStar_ball, σ, hσ, hx_sub⟩ :=
    (isCompact_closedBall xStar delta).tendsto_subseq hx_ball
  have hphi_sub_zero : Tendsto (fun k ↦ P.infeasMeasure (x (σ k))) atTop (𝓝 0) := by
    have hobj_sub : Tendsto (fun k ↦ P.f (x (σ k)) + P.φ (x (σ k))) atTop
        (𝓝 (P.f zStar + P.φ zStar)) :=
      (hobj_cont.tendsto zStar).comp hx_sub
    let M : ℝ := -(P.f zStar + P.φ zStar) + 1
    have hM_ev : ∀ᶠ k in atTop, -(P.f (x (σ k)) + P.φ (x (σ k))) ≤ M :=
      hobj_sub.neg (Iic_mem_nhds (lt_add_one (-(P.f zStar + P.φ zStar))))
    have hle : ∀ᶠ k in atTop, P.infeasMeasure (x (σ k)) ≤
        (P.f xStar + P.φ xStar + M) / ((σ k : ℝ) + 1) := by
      filter_upwards [hM_ev] with k h2
      have hk_pos : (0 : ℝ) < (σ k : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hk_pos]
      have h1 := hx_opt (σ k)
      have h3 : 0 ≤ (1 / 2 : ℝ) * ‖x (σ k) - xStar‖ ^ 2 := by positivity
      linarith
    have hdiv_zero : Tendsto (fun k : ℕ ↦ (P.f xStar + P.φ xStar + M) / ((σ k : ℝ) + 1))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ (σ k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop hden
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
      (Eventually.of_forall fun k ↦ P.infeasMeasure_nonneg (x (σ k))) hle
  have hzStar_feas : P.IsFeasible zStar := by
    rw [← infeasMeasure_eq_zero_iff]
    exact tendsto_nhds_unique ((hphi_cont.tendsto zStar).comp hx_sub) hphi_sub_zero
  have hzStar_eq : zStar = xStar := by
    have hmin_z : P.f xStar + P.φ xStar ≤ P.f zStar + P.φ zStar :=
      hball_min ⟨Metric.closedBall_subset_ball (half_lt_self hr_ball) hzStar_ball, hzStar_feas⟩
    have hle_sub : ∀ k : ℕ,
        P.f (x (σ k)) + P.φ (x (σ k)) + (1 / 2 : ℝ) * ‖x (σ k) - xStar‖ ^ 2 ≤
          P.f xStar + P.φ xStar := by
      intro k
      have hk_nonneg : 0 ≤ ((σ k : ℝ) + 1) * P.infeasMeasure (x (σ k)) :=
        mul_nonneg (by positivity) (P.infeasMeasure_nonneg (x (σ k)))
      linarith [hx_opt (σ k)]
    have hlim_sub : Tendsto
        (fun k ↦ P.f (x (σ k)) + P.φ (x (σ k)) + (1 / 2 : ℝ) * ‖x (σ k) - xStar‖ ^ 2)
        atTop (𝓝 (P.f zStar + P.φ zStar + (1 / 2 : ℝ) * ‖zStar - xStar‖ ^ 2)) :=
      ((hobj_cont.tendsto zStar).comp hx_sub).add
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).tendsto
          zStar |>.comp hx_sub)
    have hle_lim : P.f zStar + P.φ zStar + (1 / 2 : ℝ) * ‖zStar - xStar‖ ^ 2 ≤
        P.f xStar + P.φ xStar :=
      le_of_tendsto hlim_sub (Eventually.of_forall hle_sub)
    have hnorm0 : ‖zStar - xStar‖ = 0 := by
      nlinarith [sq_nonneg ‖zStar - xStar‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  rw [hzStar_eq] at hx_sub
  have hev_interior : ∀ᶠ k in atTop, x (σ k) ∈ Metric.ball xStar delta :=
    hx_sub (Metric.ball_mem_nhds xStar hdelta_pos)
  have hev_nonactive : ∀ᶠ k in atTop, ∀ i ∉ P.activeSet xStar, P.g (x (σ k)) i ≤ 0 := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ P.activeSet xStar
    · exact Eventually.of_forall fun _ hnot ↦ False.elim (hnot hi)
    · have hi_neg : P.g xStar i < 0 := by
        rw [mem_activeSet_iff] at hi
        exact lt_of_le_of_ne (hx_feas.1 i) hi
      have hgi_c : Continuous (fun y ↦ P.g y i) :=
        (contDiff_euclideanSpace_iff.1 hP.contDiff_g i).continuous
      filter_upwards [((hgi_c.tendsto xStar).comp hx_sub)
        (Iic_mem_nhds (by linarith : P.g xStar i < P.g xStar i / 2))] with k hk _
      exact hk.trans (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_interior.and hev_nonactive)
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x (σ (k + N))
  let c : ℕ → ℝ := fun k ↦ (σ (k + N) : ℝ) + 1
  let lam' : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ c k • posPart (P.g (y k))
  let mu' : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ c k • P.h (y k)
  let eta' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xStar - y k
  have hy_lim : Tendsto y atTop (𝓝 xStar) := hx_sub.comp (tendsto_add_atTop_nat N)
  refine ⟨hx_feas, y, eta', lam', mu', ?_, ?_, hy_lim, ?_, ?_, ?_⟩
  · intro k i
    simp only [lam', PiLp.smul_apply, smul_eq_mul, posPart_apply]
    exact mul_nonneg (by positivity) (le_max_left 0 _)
  · intro k i hi
    simp only [lam', PiLp.smul_apply, smul_eq_mul, posPart_apply]
    rw [max_eq_left ((hN (k + N) (Nat.le_add_left N k)).2 i hi), mul_zero]
  · intro k
    have hc_pos : 0 < c k := by positivity
    let smoothPart : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
      P.f w + (1 / 2 : ℝ) * ‖w - xStar‖ ^ 2 +
        (c k / 2) * ‖posPart (P.g w + (c k)⁻¹ • 0)‖ ^ 2 +
        (c k / 2) * ‖P.h w + (c k)⁻¹ • 0‖ ^ 2
    obtain ⟨hball_cd, hball_grad⟩ := contDiff_and_hasGradientAt_half_norm_sq_sub xStar (y k)
    obtain ⟨haug1_cd, haug1_grad⟩ :=
      contDiff_and_hasGradientAt_augIneq hP.contDiff_g hc_pos 0 (y k)
    obtain ⟨haug2_cd, haug2_grad⟩ :=
      contDiff_and_hasGradientAt_augEq hP.contDiff_h hc_pos 0 (y k)
    have hsmooth_cd : ContDiff ℝ 1 smoothPart :=
      ((hP.contDiff_f.add hball_cd).add haug1_cd).add haug2_cd
    have hf_grad : HasGradientAt P.f (gradient P.f (y k)) (y k) :=
      (hP.contDiff_f.contDiffAt.differentiableAt one_ne_zero).hasGradientAt
    have hsmooth_grad : HasGradientAt smoothPart
        (gradient P.f (y k) + (y k - xStar) +
          (∑ i : Fin m, max 0 ((0 : EuclideanSpace ℝ (Fin m)) i + c k * P.g (y k) i) •
            gradient (fun w ↦ P.g w i) (y k)) +
          (∑ j : Fin p, ((0 : EuclideanSpace ℝ (Fin p)) j + c k * P.h (y k) j) •
            gradient (fun w ↦ P.h w j) (y k))) (y k) := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_add]
      exact ((hf_grad.hasFDerivAt.add hball_grad.hasFDerivAt).add haug1_grad.hasFDerivAt).add
        haug2_grad.hasFDerivAt
    have haux_eq : (fun w ↦ (auxObj (σ (k + N)) w : EReal)) =
        fun w ↦ (smoothPart w : EReal) + (P.φ w : EReal) := by
      ext w
      simp only [auxObj, smoothPart, infeasMeasure_apply, smul_zero, add_zero, ← EReal.coe_add]
      congr 1
      ring
    have hy_local : IsLocalMin (fun w ↦ (auxObj (σ (k + N)) w : EReal)) (y k) := by
      have hmin_real : IsLocalMin (auxObj (σ (k + N))) (y k) := by
        refine (hx_min (σ (k + N))).isLocalMin ?_
        exact mem_of_superset (Metric.isOpen_ball.mem_nhds (hN (k + N) (Nat.le_add_left N k)).1)
          Metric.ball_subset_closedBall
      exact hmin_real.mono fun w hw ↦ EReal.coe_le_coe_iff.2 hw
    have hprop : IsProper (fun w ↦ (auxObj (σ (k + N)) w : EReal)) :=
      ⟨⟨y k, mem_effectiveDom_iff.2 (EReal.coe_lt_top _)⟩, fun _ ↦ EReal.coe_ne_bot _⟩
    have hfermat := fermat_rule_limiting hprop
      (mem_effectiveDom_iff.2 (EReal.coe_lt_top _)) hy_local
    rw [haux_eq, innerLimitingSubdiff_add_coe_of_contDiffAt hsmooth_cd.contDiffAt,
      hsmooth_grad.gradient] at hfermat
    rcases hfermat with ⟨z, hz, hz_eq⟩
    refine ⟨z, hz, ?_⟩
    have hsum_i :
        (∑ i : Fin m, max 0 ((0 : EuclideanSpace ℝ (Fin m)) i + c k * P.g (y k) i) •
          gradient (fun w ↦ P.g w i) (y k)) =
        ∑ i : Fin m, lam' k i • gradient (fun w ↦ P.g w i) (y k) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [lam', PiLp.zero_apply, zero_add, PiLp.smul_apply, smul_eq_mul, posPart_apply]
      rw [mul_max_of_nonneg _ _ hc_pos.le, mul_zero]
    have hsum_j :
        (∑ j : Fin p, ((0 : EuclideanSpace ℝ (Fin p)) j + c k * P.h (y k) j) •
          gradient (fun w ↦ P.h w j) (y k)) =
        ∑ j : Fin p, mu' k j • gradient (fun w ↦ P.h w j) (y k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mu']
    rw [hsum_i, hsum_j] at hz_eq
    have heq_eta : gradient P.f (y k) + z +
        (∑ i : Fin m, lam' k i • gradient (fun w ↦ P.g w i) (y k)) +
        (∑ j : Fin p, mu' k j • gradient (fun w ↦ P.h w j) (y k)) = xStar - y k := by
      calc gradient P.f (y k) + z +
            (∑ i : Fin m, lam' k i • gradient (fun w ↦ P.g w i) (y k)) +
            (∑ j : Fin p, mu' k j • gradient (fun w ↦ P.h w j) (y k))
          = (gradient P.f (y k) + (y k - xStar) +
              (∑ i : Fin m, lam' k i • gradient (fun w ↦ P.g w i) (y k)) +
              (∑ j : Fin p, mu' k j • gradient (fun w ↦ P.h w j) (y k)) + z) +
              (xStar - y k) := by abel
        _ = 0 + (xStar - y k) := by rw [hz_eq]
        _ = xStar - y k := zero_add _
    exact heq_eta.symm
  · have hsub_zero : Tendsto (fun k : ℕ ↦ y k - xStar) atTop (𝓝 0) := by
      simpa using hy_lim.sub (tendsto_const_nhds (x := xStar))
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖y k - xStar‖) atTop (𝓝 (0 : ℝ)) := by
      have h1 := (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))).comp hsub_zero
      rw [norm_zero] at h1
      exact h1
    exact hnorm_lim.congr fun k ↦ norm_sub_rev (y k) xStar
  · have hupper : Tendsto
        (fun k ↦ (P.f xStar + P.φ xStar) - (P.f (y k) + P.φ (y k)) -
          (1 / 2 : ℝ) * ‖y k - xStar‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ P.f (y k) + P.φ (y k) + (1 / 2 : ℝ) * ‖y k - xStar‖ ^ 2)
          atTop (𝓝 (P.f xStar + P.φ xStar)) := by
        have h_quad_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * ‖w - xStar‖ ^ 2) :=
          continuous_const.mul ((continuous_id.sub (continuous_const (y := xStar))).norm.pow 2)
        have h_lim := ((hobj_cont.tendsto xStar).comp hy_lim).add
          (h_quad_cont.tendsto xStar |>.comp hy_lim)
        simpa using h_lim
      have h2 := tendsto_const_nhds (x := P.f xStar + P.φ xStar) |>.sub h1
      rw [sub_self] at h2
      exact h2.congr fun k ↦ by ring
    have hcomp_bound : ∀ k : ℕ,
        0 ≤ (∑ i ∈ P.activeSet xStar, |lam' k i * P.g (y k) i|) +
          (∑ j : Fin p, |mu' k j * P.h (y k) j|) ∧
        (∑ i ∈ P.activeSet xStar, |lam' k i * P.g (y k) i|) +
          (∑ j : Fin p, |mu' k j * P.h (y k) j|) ≤
        2 * ((P.f xStar + P.φ xStar) - (P.f (y k) + P.φ (y k)) -
          (1 / 2 : ℝ) * ‖y k - xStar‖ ^ 2) := by
      intro k
      have hnonneg : 0 ≤ (∑ i ∈ P.activeSet xStar, |lam' k i * P.g (y k) i|) +
          (∑ j : Fin p, |mu' k j * P.h (y k) j|) :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine ⟨hnonneg, ?_⟩
      have hc_nonneg : 0 ≤ c k := by positivity
      have hi_le : ∀ i : Fin m, |lam' k i * P.g (y k) i| = c k * (max 0 (P.g (y k) i)) ^ 2 := by
        intro i
        simp only [lam', PiLp.smul_apply, smul_eq_mul, posPart_apply]
        rcases le_total 0 (P.g (y k) i) with hg_pos | hg_neg
        · rw [max_eq_right hg_pos, abs_of_nonneg (mul_nonneg (mul_nonneg hc_nonneg hg_pos) hg_pos)]
          ring
        · rw [max_eq_left hg_neg]
          simp
      have hj_le : ∀ j : Fin p, |mu' k j * P.h (y k) j| = c k * (P.h (y k) j) ^ 2 := by
        intro j
        simp only [mu', PiLp.smul_apply, smul_eq_mul]
        rw [show c k * P.h (y k) j * P.h (y k) j = c k * (P.h (y k) j) ^ 2 by ring,
          abs_of_nonneg (mul_nonneg hc_nonneg (sq_nonneg _))]
      have hsum_active : (∑ i ∈ P.activeSet xStar, |lam' k i * P.g (y k) i|) ≤
          ∑ i : Fin m, c k * (max 0 (P.g (y k) i)) ^ 2 := by
        calc (∑ i ∈ P.activeSet xStar, |lam' k i * P.g (y k) i|)
            = ∑ i ∈ P.activeSet xStar, c k * (max 0 (P.g (y k) i)) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ hi_le i
          _ ≤ ∑ i : Fin m, c k * (max 0 (P.g (y k) i)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg hc_nonneg (sq_nonneg _)
      have hsum_eq : (∑ j : Fin p, |mu' k j * P.h (y k) j|) =
          ∑ j : Fin p, c k * (P.h (y k) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hj_le j
      have htotal_eq :
          (∑ i : Fin m, c k * (max 0 (P.g (y k) i)) ^ 2) +
            (∑ j : Fin p, c k * (P.h (y k) j) ^ 2) =
          2 * (c k * P.infeasMeasure (y k)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, infeasMeasure_apply,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [posPart_apply]
        ring
      have hopt := hx_opt (σ (k + N))
      dsimp only [y, c] at hsum_active hsum_eq htotal_eq ⊢
      linarith
    have hupper2 : Tendsto
        (fun k ↦ 2 * ((P.f xStar + P.φ xStar) - (P.f (y k) + P.φ (y k)) -
          (1 / 2 : ℝ) * ‖y k - xStar‖ ^ 2)) atTop (𝓝 0) := by
      simpa using hupper.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper2
      (fun k ↦ (hcomp_bound k).1) (fun k ↦ (hcomp_bound k).2)

end CompositeProgram

end Papers.arxiv_2606_25567
