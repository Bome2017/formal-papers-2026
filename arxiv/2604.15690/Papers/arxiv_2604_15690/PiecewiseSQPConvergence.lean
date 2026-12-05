module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2604_15690.PiecewiseSQP

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Piecewise SQP Finite-Piece Uniformization, Local Convergence, and Piecewise LICQ Witness

Continuation of `Papers.arxiv_2604_15690.PiecewiseSQP`, formalizing Subsection 6.4 and Practice
True/False (viii) of Jiguang Yu's MPEC workshop notes
(`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **Finite-piece persistence (`Subsection 6.4 (ii)`)**:
   near a KKT-feasible reference point `w* = (x*, y*, λ*)` with continuous lower-level inequality
   constraints, any nearby KKT-feasible point `w` admits only partitions `(J₁, J₁ᶜ)` satisfying
   `I₊(w*) ⊆ J₁ᶜ` and `I₋(w*) ⊆ J₁` (`KKTMPECProblem.eventually_isAdmissiblePartition_subset`),
   so at most `2 ^ |I₀(w*)|` NLP pieces arise near `w*` without strict complementarity.
2. **Uniformized Q-quadratic and Q-superlinear convergence (`Subsection 6.4 (iii)`)**:
   `KKTMPECProblem.psqp_uniform_local_quadratic_step` uniformizes per-piece quadratic error bounds
   across all admissible pieces at `w*`, yielding local Q-quadratic convergence
   (`KKTMPECProblem.psqp_seq_qQuadratic_convergence`) and local Q-superlinear convergence
   (`KKTMPECProblem.psqp_seq_qSuperlinear_convergence`,
   `KKTMPECProblem.psqp_seq_convergesQSuperlinearlyTo`).
3. **Intended-domain piecewise LICQ witness without strict complementarity
   (`Practice T/F (viii)`)**: `kktLICQWitnessProblem` and `kktPiecewiseWitness_psqp_and_licq`
   exhibit a degenerate `KKTMPECProblem 1 2 3 1` at `(x*, y*, λ*) = (![1], ![0, 0], ![0, 2, 0])`
   where `0 ∈ I₀`, naive single-NLP MFCQ fails, yet *both* admissible NLP pieces satisfy full
   `Optimization.NonlinearProgram.HasLICQ`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- Subsection 6.4 (finite-piece uniformization): `eventually_isAdmissiblePartition_subset`,
  `eventually_isAdmissiblePartition_at_ref`, `psqp_uniform_local_quadratic_step`,
  `psqp_seq_qQuadratic_convergence`, `psqp_seq_qSuperlinear_convergence`,
  `psqp_seq_convergesQSuperlinearlyTo`.
- Practice T/F (viii) & Subsection 6.2: `kktLICQWitnessProblem`,
  `kktPiecewiseWitness_psqp_and_licq`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2604_15690

namespace KKTMPECProblem

section FinitePieceUniformization

variable {n m p q : ℕ} (P : KKTMPECProblem n m p q)

/-- Subsection 6.4 (ii): near a reference point `w* = (x*, y*, lam*)` with continuous
`lowerIneq`, any KKT-feasible point `w` admits only partitions `(J₁, J₁ᶜ)` satisfying
`I₊(w*) ⊆ J₁ᶜ` and `I₋(w*) ⊆ J₁` (at most `2 ^ |I₀(w*)|` pieces). -/
theorem eventually_isAdmissiblePartition_subset
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    (hg_cont : ∀ i, ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq i z.1 z.2) (wStar.1, wStar.2.1)) :
    ∀ᶠ w in 𝓝 wStar, P.IsFeasible w.1 w.2.1 w.2.2 → ∀ J₁ : Finset (Fin p),
      P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        P.activePosSet wStar.1 wStar.2.1 wStar.2.2 ⊆ J₁ᶜ ∧
          P.inactiveSet wStar.1 wStar.2.1 wStar.2.2 ⊆ J₁ := by
  have hpos_ev : ∀ i ∈ P.activePosSet wStar.1 wStar.2.1 wStar.2.2,
      ∀ᶠ w in 𝓝 wStar, 0 < w.2.2 i := by
    intro i hi
    have hlt : 0 < wStar.2.2 i := (P.mem_activePosSet_iff.mp hi).2
    have hcont_i :
        Continuous (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
          u.2.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact hcont_i.continuousAt.eventually (Ioi_mem_nhds hlt)
  have hin_ev : ∀ i ∈ P.inactiveSet wStar.1 wStar.2.1 wStar.2.2,
      ∀ᶠ w in 𝓝 wStar, P.lowerIneq i w.1 w.2.1 < 0 := by
    intro i hi
    have hlt : P.lowerIneq i wStar.1 wStar.2.1 < 0 := (P.mem_inactiveSet_iff.mp hi).1
    have hcont : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
          P.lowerIneq i u.1 u.2.1) wStar :=
      ContinuousAt.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          P.lowerIneq i z.1 z.2)
        (f := fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
          (u.1, u.2.1))
        (x := wStar) (hg_cont i)
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    exact hcont.eventually (Iio_mem_nhds hlt)
  have hpos_all : ∀ᶠ w in 𝓝 wStar,
      ∀ i ∈ P.activePosSet wStar.1 wStar.2.1 wStar.2.2, 0 < w.2.2 i :=
    (Filter.eventually_all_finset _).2 hpos_ev
  have hin_all : ∀ᶠ w in 𝓝 wStar,
      ∀ i ∈ P.inactiveSet wStar.1 wStar.2.1 wStar.2.2, P.lowerIneq i w.1 w.2.1 < 0 :=
    (Filter.eventually_all_finset _).2 hin_ev
  filter_upwards [hpos_all, hin_all] with w hw_pos hw_in hf J₁ hadm
  refine ⟨fun i hi ↦ hadm.2.2.1 (P.mem_activePosSet_iff.mpr ⟨?_, hw_pos i hi⟩),
    fun i hi ↦ hadm.2.2.2 (P.mem_inactiveSet_iff.mpr ⟨hw_in i hi, ?_⟩)⟩
  · exact (mul_eq_zero.mp (hf.mul_eq_zero i)).resolve_left (hw_pos i hi).ne'
  · exact (mul_eq_zero.mp (hf.mul_eq_zero i)).resolve_right (hw_in i hi).ne

/-- Near a KKT-feasible reference point `w*` with continuous `lowerIneq`, every partition
`(J₁, J₁ᶜ)` admissible at a nearby KKT-feasible point `w` is also admissible at `w*` (hence at most
`2 ^ |I₀(w*)|` pieces can arise). -/
theorem eventually_isAdmissiblePartition_at_ref
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    (hg_cont : ∀ i, ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq i z.1 z.2) (wStar.1, wStar.2.1)) :
    ∀ᶠ w in 𝓝 wStar, P.IsFeasible w.1 w.2.1 w.2.2 → ∀ J₁ : Finset (Fin p),
      P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ := by
  filter_upwards [P.eventually_isAdmissiblePartition_subset hg_cont] with w hw hf J₁ hadm
  obtain ⟨hpos, hin⟩ := hw hf J₁ hadm
  exact ⟨disjoint_compl_right, Finset.union_compl J₁, hpos, hin⟩

/-- Subsection 6.4 (iii): uniformization of local Q-quadratic contraction estimates across the
finitely many admissible NLP pieces near a reference point `w*` (without strict complementarity). -/
theorem psqp_uniform_local_quadratic_step
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    (hg_cont : ∀ i, ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq i z.1 z.2) (wStar.1, wStar.2.1))
    (step : Finset (Fin p) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
    (hpiece_quad : ∀ J₁ : Finset (Fin p),
      P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ →
      ∃ C ≥ 0, ∀ᶠ w in 𝓝 wStar,
        P.IsFeasible w.1 w.2.1 w.2.2 →
        P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        ‖w + step J₁ w - wStar‖ ≤ C * ‖w - wStar‖ ^ 2) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
        (J₁ : Finset (Fin p)),
        ‖w - wStar‖ < δ →
        P.IsFeasible w.1 w.2.1 w.2.2 →
        P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        ‖w + step J₁ w - wStar‖ ≤ C * ‖w - wStar‖ ^ 2 := by
  classical
  let admFinset : Finset (Finset (Fin p)) :=
    Finset.univ.filter fun J₁ ↦ P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ
  choose C_piece hC_nonneg hC_ev using hpiece_quad
  let C : ℝ := ∑ J₁ ∈ admFinset,
    if h : P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ then C_piece J₁ h else 0
  have hC_term_nonneg : ∀ J₁ ∈ admFinset, 0 ≤
      (if h : P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ then
        C_piece J₁ h else 0) := by
    intro J₁ _
    split_ifs with h
    · exact hC_nonneg J₁ h
    · exact le_rfl
  have hC0 : 0 ≤ C := Finset.sum_nonneg hC_term_nonneg
  have hall_ev : ∀ᶠ w in 𝓝 wStar,
      ∀ J₁ ∈ admFinset,
        P.IsFeasible w.1 w.2.1 w.2.2 →
        P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        ‖w + step J₁ w - wStar‖ ≤ C * ‖w - wStar‖ ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro J₁ hJ₁
    have hadm : P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ :=
      (Finset.mem_filter.mp hJ₁).2
    filter_upwards [hC_ev J₁ hadm] with w hw hf hadm_w
    have hleC : C_piece J₁ hadm ≤ C := by
      have hterm : (if h : P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ then
          C_piece J₁ h else 0) = C_piece J₁ hadm := by split_ifs; rfl
      rw [← hterm]
      exact Finset.single_le_sum hC_term_nonneg hJ₁
    exact (hw hf hadm_w).trans (mul_le_mul_of_nonneg_right hleC (sq_nonneg _))
  have hcomb : ∀ᶠ w in 𝓝 wStar,
      P.IsFeasible w.1 w.2.1 w.2.2 → ∀ J₁ : Finset (Fin p),
        P.IsAdmissiblePartition w.1 w.2.1 w.2.2 J₁ J₁ᶜ →
        ‖w + step J₁ w - wStar‖ ≤ C * ‖w - wStar‖ ^ 2 := by
    filter_upwards [P.eventually_isAdmissiblePartition_at_ref hg_cont, hall_ev] with
      w href hall hf J₁ hadm_w
    have hadm_star : P.IsAdmissiblePartition wStar.1 wStar.2.1 wStar.2.2 J₁ J₁ᶜ :=
      href hf J₁ hadm_w
    exact hall J₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ J₁, hadm_star⟩) hf hadm_w
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ_pos, hball⟩ := hcomb
  exact ⟨δ, C, hδ_pos, hC0, fun w J₁ hdist hf hadm ↦
    hball (y := w) (by simpa [dist_eq_norm] using hdist) hf J₁ hadm⟩

/-- Local Q-quadratic convergence of PSQP iterates under uniformized local quadratic
contraction near `w*`. -/
theorem psqp_seq_qQuadratic_convergence
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    {δ C : ℝ} (_hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
    (hstep : ∀ k,
      ‖w k - wStar‖ < δ →
      ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2)
    (hinit : ‖w 0 - wStar‖ < min δ (1 / (2 * (C + 1)))) :
    (∀ k, ‖w k - wStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖w 0 - wStar‖) ∧
      (∀ k, ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2) ∧
      Tendsto w atTop (𝓝 wStar) := by
  have hC1 : 0 < C + 1 := by linarith
  have hinit_δ : ‖w 0 - wStar‖ < δ := lt_of_lt_of_le hinit (min_le_left _ _)
  have hinit_C : ‖w 0 - wStar‖ < 1 / (2 * (C + 1)) := lt_of_lt_of_le hinit (min_le_right _ _)
  have hC_mul0 : C * ‖w 0 - wStar‖ ≤ 1 / 2 := by
    have h1 : (C + 1) * ‖w 0 - wStar‖ < 1 / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))] at hinit_C
      linarith
    nlinarith [norm_nonneg (w 0 - wStar)]
  have hdecay : ∀ k, ‖w k - wStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖w 0 - wStar‖ ∧ ‖w k - wStar‖ < δ := by
    intro k
    induction k with
    | zero =>
      simp [hinit_δ]
    | succ k ih =>
      have hk_le : ‖w k - wStar‖ ≤ ‖w 0 - wStar‖ := by
        calc ‖w k - wStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖w 0 - wStar‖ := ih.1
          _ ≤ 1 * ‖w 0 - wStar‖ := mul_le_mul_of_nonneg_right
              (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _)
          _ = ‖w 0 - wStar‖ := one_mul _
      have hquad := hstep k ih.2
      have hstep_half : ‖w (k + 1) - wStar‖ ≤ (1 / 2 : ℝ) * ‖w k - wStar‖ := by
        calc ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2 := hquad
          _ = (C * ‖w k - wStar‖) * ‖w k - wStar‖ := by ring
          _ ≤ (C * ‖w 0 - wStar‖) * ‖w k - wStar‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hC) (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖w k - wStar‖ :=
              mul_le_mul_of_nonneg_right hC_mul0 (norm_nonneg _)
      have hpow : ‖w (k + 1) - wStar‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖w 0 - wStar‖ := by
        calc ‖w (k + 1) - wStar‖ ≤ (1 / 2 : ℝ) * ‖w k - wStar‖ := hstep_half
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖w 0 - wStar‖) :=
              mul_le_mul_of_nonneg_left ih.1 (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖w 0 - wStar‖ := by ring
      have hlt_δ : ‖w (k + 1) - wStar‖ < δ := by
        calc ‖w (k + 1) - wStar‖ ≤ (1 / 2 : ℝ) * ‖w k - wStar‖ := hstep_half
          _ ≤ 1 * ‖w k - wStar‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
          _ = ‖w k - wStar‖ := one_mul _
          _ < δ := ih.2
      exact ⟨hpow, hlt_δ⟩
  refine ⟨fun k ↦ (hdecay k).1, fun k ↦ hstep k (hdecay k).2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hdecay k).1) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖w 0 - wStar‖

/-- Local Q-superlinear convergence corollary: any sequence satisfying uniformized local Q-quadratic
contraction satisfies `‖w (k + 1) - w*‖ ≤ ε * ‖w k - w*‖` eventually for every `ε > 0`. -/
theorem psqp_seq_qSuperlinear_convergence
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
    (hstep : ∀ k,
      ‖w k - wStar‖ < δ →
      ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2)
    (hinit : ‖w 0 - wStar‖ < min δ (1 / (2 * (C + 1)))) :
    Tendsto w atTop (𝓝 wStar) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖w (k + 1) - wStar‖ ≤ ε * ‖w k - wStar‖ := by
  obtain ⟨_, hquad, htend⟩ := psqp_seq_qQuadratic_convergence hδ hC w hstep hinit
  refine ⟨htend, fun ε hε ↦ ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  have hball : ∀ᶠ k in atTop, ‖w k - wStar‖ < ε / (C + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp htend).eventually (Iio_mem_nhds (div_pos hε hC1))
  filter_upwards [hball] with k hk
  calc ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2 := hquad k
    _ = (C * ‖w k - wStar‖) * ‖w k - wStar‖ := by ring
    _ ≤ ((C + 1) * (ε / (C + 1))) * ‖w k - wStar‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : C * ‖w k - wStar‖ ≤ (C + 1) * ‖w k - wStar‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left hk.le hC1.le)
    _ = ε * ‖w k - wStar‖ := by field_simp [hC1.ne']

/-- Canonical `Optimization.ConvergesQSuperlinearlyTo` formulation of local Q-superlinear
convergence under uniformized local Q-quadratic contraction near `w*`. -/
theorem psqp_seq_convergesQSuperlinearlyTo
    {wStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
    (hstep : ∀ k,
      ‖w k - wStar‖ < δ →
      ‖w (k + 1) - wStar‖ ≤ C * ‖w k - wStar‖ ^ 2)
    (hinit : ‖w 0 - wStar‖ < min δ (1 / (2 * (C + 1)))) :
    Optimization.ConvergesQSuperlinearlyTo w wStar := by
  obtain ⟨_, hquad, htend⟩ := psqp_seq_qQuadratic_convergence hδ hC w hstep hinit
  exact Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq htend
    (Eventually.of_forall fun k ↦ by simpa only [dist_eq_norm] using hquad k)

end FinitePieceUniformization
end KKTMPECProblem

/-! ### Intended-Domain Witness for Piecewise LICQ Without Strict Complementarity -/

/-- Degenerate `KKTMPECProblem` witness (`n = 1`, `m = 2`, `p = 3`, `q = 1`) with nonlinear
inequality `g₁(x, y) = y₀^2 - y₁ + x₀ - 1`, where at `(x*, y*, λ*) = (![1], ![0, 0], ![0, 2, 0])`
we have `0 ∈ I₀`, `1 ∈ I₊`, and `2 ∈ I₋`, naive single-NLP MFCQ fails, yet *both* admissible NLP
pieces satisfy full `Optimization.NonlinearProgram.HasLICQ`. -/
def kktLICQWitnessProblem : KKTMPECProblem 1 2 3 1 where
  obj x y := (x 0) ^ 2 + (y 0 - 1) ^ 2 + (y 1) ^ 2
  upperXMat := Matrix.of ![![1]]
  upperYMat := Matrix.of ![![1, 1]]
  upperRhs := ![-2]
  lowerEq x y := WithLp.toLp 2 ![x 0 + y 0 - 1, 2 * x 0 + y 1]
  lowerIneq i x y :=
    match i with
    | ⟨0, _⟩ => -y 0
    | ⟨1, _⟩ => (y 0) ^ 2 - y 1 + x 0 - 1
    | ⟨2, _⟩ => y 0 + y 1 - 1

private lemma hasFDerivAt_proj_es {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma proj_es_eq_toDual_single {m : ℕ} (i : Fin m) :
    EuclideanSpace.proj (𝕜 := ℝ) i =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace.single i (1 : ℝ)) := by
  ext z
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.single,
    PiLp.single_apply]

private lemma hasGradientAt_proj_es {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w i)
      (EuclideanSpace.single i (1 : ℝ)) y := by
  rw [hasGradientAt_iff_hasFDerivAt, ← proj_es_eq_toDual_single]
  exact hasFDerivAt_proj_es i y

/-- Verification on `kktLICQWitnessProblem` at the degenerate KKT-feasible point
`(![1], ![0, 0], ![0, 2, 0])`: `0 ∈ degenerateSet` (`I₀ ≠ ∅`), naive single-NLP MFCQ fails,
and both admissible pieces `({2}, {0, 1})` and `({0, 2}, {1})` satisfy full `HasLICQ`. -/
theorem kktPiecewiseWitness_psqp_and_licq :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let lam : Fin 3 → ℝ := ![0, 2, 0]
    let w := (x, y, lam)
    kktLICQWitnessProblem.IsFeasible x y lam ∧
      0 ∈ kktLICQWitnessProblem.degenerateSet x y lam ∧
      ¬ kktLICQWitnessProblem.HasNaiveMFCQ w ∧
      kktLICQWitnessProblem.IsAdmissiblePartition x y lam {2} {2}ᶜ ∧
      kktLICQWitnessProblem.IsAdmissiblePartition x y lam {0, 2} {0, 2}ᶜ ∧
      (kktLICQWitnessProblem.pieceNonlinearProgram {2} {2}ᶜ).HasLICQ w ∧
      (kktLICQWitnessProblem.pieceNonlinearProgram {0, 2} {0, 2}ᶜ).HasLICQ w := by
  intro x y lam w
  have hgrad1 :
      gradient (kktLICQWitnessProblem.lowerIneq 1 x) y = -EuclideanSpace.single 1 (1 : ℝ) := by
    have hp0 := hasFDerivAt_proj_es (0 : Fin 2) y
    have hp1 := hasFDerivAt_proj_es (1 : Fin 2) y
    have hf0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) y := by
      have hy0 : (y 0 : ℝ) = 0 := rfl; simpa [hy0] using hp0.pow 2
    have hfd : HasFDerivAt (kktLICQWitnessProblem.lowerIneq 1 x)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (-EuclideanSpace.single 1 (1 : ℝ))) y := by
      change HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + x 0 - 1) _ y
      rw [map_neg, ← proj_es_eq_toDual_single]
      simpa only [zero_sub] using ((hf0.fun_sub hp1).add_const (x 0)).sub_const 1
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hkkt : kktLICQWitnessProblem.kktEqResidual x y lam = 0 := by
    ext j; rw [KKTMPECProblem.kktEqResidual_apply, Fin.sum_univ_three]
    have hlam0 : lam 0 = 0 := rfl; have hlam1 : lam 1 = 2 := rfl; have hlam2 : lam 2 = 0 := rfl
    rw [hlam0, hlam1, hlam2, hgrad1]
    fin_cases j <;> simp [kktLICQWitnessProblem, x, y, EuclideanSpace.single]
  have hfeas : kktLICQWitnessProblem.IsFeasible x y lam := by
    rw [KKTMPECProblem.isFeasible_iff]
    refine ⟨fun j ↦ by
        fin_cases j; simp only [kktLICQWitnessProblem, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Pi.add_apply, x, y]
        norm_num,
      fun i ↦ by fin_cases i <;> norm_num [lam],
      fun i ↦ by fin_cases i <;> norm_num [kktLICQWitnessProblem, x, y],
      hkkt, by simp [Fin.sum_univ_three, dotProduct, kktLICQWitnessProblem, x, y, lam]⟩
  have hdeg : (0 : Fin 3) ∈ kktLICQWitnessProblem.degenerateSet x y lam := by
    simp [kktLICQWitnessProblem, y, lam]
  have hadm1 : kktLICQWitnessProblem.IsAdmissiblePartition x y lam {2} {2}ᶜ := by
    refine ⟨disjoint_compl_right, Finset.union_compl _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [KKTMPECProblem.mem_activePosSet_iff] at hi
      fin_cases i <;> simp [kktLICQWitnessProblem, x, y, lam] at hi ⊢
    · simp only [KKTMPECProblem.mem_inactiveSet_iff] at hi
      fin_cases i <;> simp [kktLICQWitnessProblem, x, y, lam] at hi ⊢
  have hadm2 : kktLICQWitnessProblem.IsAdmissiblePartition x y lam {0, 2} {0, 2}ᶜ := by
    refine ⟨disjoint_compl_right, Finset.union_compl _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [KKTMPECProblem.mem_activePosSet_iff] at hi
      fin_cases i <;> simp [kktLICQWitnessProblem, x, y, lam] at hi ⊢
    · simp only [KKTMPECProblem.mem_inactiveSet_iff] at hi
      fin_cases i <;> simp [kktLICQWitnessProblem, x, y, lam] at hi ⊢
  let projX : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)))
  let projY0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))))
  let projY1 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))))
  let projL (i : Fin 3) :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))))
  have hprojX : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ),
      projX u = u.1 0 := fun _ ↦ rfl
  have hprojY0 : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ),
      projY0 u = u.2.1 0 := fun _ ↦ rfl
  have hprojY1 : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ),
      projY1 u = u.2.1 1 := fun _ ↦ rfl
  have hprojL : ∀ (i : Fin 3)
      (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)),
      projL i u = u.2.2 i := fun _ _ ↦ rfl
  have hfL0 :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
        kktLICQWitnessProblem.kktEqResidual u.1 u.2.1 u.2.2 0) w =
      projX + (5 : ℝ) • projY0 - projL 0 + projL 2 := by
    have hfun :
        (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
          kktLICQWitnessProblem.kktEqResidual u.1 u.2.1 u.2.2 0) =
        fun u ↦ projX u + projY0 u - 1 - projL 0 u + 2 * projY0 u * projL 1 u + projL 2 u := by
      ext u
      simp only [KKTMPECProblem.kktEqResidual_apply, Fin.sum_univ_three, kktLICQWitnessProblem,
        hprojX, hprojY0, hprojL]
      have hgrad1_u : gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
          u.2.1 0 = 2 * u.2.1 0 := by
        have hp0 := hasFDerivAt_proj_es (0 : Fin 2) u.2.1
        have hp1 := hasFDerivAt_proj_es (1 : Fin 2) u.2.1
        have hfd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
            ((2 * u.2.1 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u.2.1 := by
          have hpow := hp0.pow 2
          simpa using ((hpow.fun_sub hp1).add_const (u.1 0)).sub_const 1
        have hfd_dual :
            HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
                ((2 * u.2.1 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
                  EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_sub, map_smul, ← proj_es_eq_toDual_single, ← proj_es_eq_toDual_single]
          exact hfd
        have hg := (hasGradientAt_iff_hasFDerivAt.mpr hfd_dual).gradient
        rw [hg]; simp [EuclideanSpace.single]
      rw [hgrad1_u]
      simp only [Matrix.cons_val_zero]
      have hg0 : (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y.ofLp 0) u.2.1).ofLp 0 = -1 := by
        have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y.ofLp 0)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_neg, ← proj_es_eq_toDual_single]; exact (hasFDerivAt_proj_es 0 u.2.1).neg
        rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; simp [EuclideanSpace.single]
      have hg2 :
          (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + y.ofLp 1 - 1) u.2.1).ofLp 0 =
            1 := by
        have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + y.ofLp 1 - 1)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_add, ← proj_es_eq_toDual_single, ← proj_es_eq_toDual_single]
          exact ((hasFDerivAt_proj_es 0 u.2.1).add (hasFDerivAt_proj_es 1 u.2.1)).sub_const 1
        rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; simp [EuclideanSpace.single]
      rw [hg0, hg2]; ring
    rw [hfun]
    have hprod : HasFDerivAt (fun u ↦ 2 * projY0 u * projL 1 u) ((4 : ℝ) • projY0) w := by
      have hp := ((projY0.hasFDerivAt (x := w)).const_mul (2 : ℝ)).mul
        ((projL 1).hasFDerivAt (x := w))
      have hy0 : projY0 w = 0 := rfl
      have hl1 : projL 1 w = 2 := rfl
      rw [hy0, hl1] at hp
      convert hp using 1; ext v <;> simp <;> ring
    have h1 := (((((projX.hasFDerivAt.add projY0.hasFDerivAt).sub_const (1 : ℝ)).sub
      (projL 0).hasFDerivAt).add hprod).add (projL 2).hasFDerivAt)
    exact h1.fderiv.trans (by ext v <;> simp <;> ring)
  have hfL1 :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
        kktLICQWitnessProblem.kktEqResidual u.1 u.2.1 u.2.2 1) w =
      (2 : ℝ) • projX + projY1 - projL 1 + projL 2 := by
    have hfun :
        (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
          kktLICQWitnessProblem.kktEqResidual u.1 u.2.1 u.2.2 1) =
        fun u ↦ 2 * projX u + projY1 u - projL 1 u + projL 2 u := by
      ext u
      simp only [KKTMPECProblem.kktEqResidual_apply, Fin.sum_univ_three, kktLICQWitnessProblem,
        hprojX, hprojY1, hprojL]
      have hgrad1_u : gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
          u.2.1 1 = -1 := by
        have hp0 := hasFDerivAt_proj_es (0 : Fin 2) u.2.1
        have hp1 := hasFDerivAt_proj_es (1 : Fin 2) u.2.1
        have hfd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
            ((2 * u.2.1 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u.2.1 := by
          have hpow := hp0.pow 2
          simpa using ((hpow.fun_sub hp1).add_const (u.1 0)).sub_const 1
        have hfd_dual :
            HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 - v 1 + u.1 0 - 1)
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
                ((2 * u.2.1 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
                  EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_sub, map_smul, ← proj_es_eq_toDual_single, ← proj_es_eq_toDual_single]
          exact hfd
        have hg := (hasGradientAt_iff_hasFDerivAt.mpr hfd_dual).gradient
        rw [hg]; simp [EuclideanSpace.single]
      rw [hgrad1_u]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hg0 : (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y.ofLp 0) u.2.1).ofLp 1 = 0 := by
        have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y.ofLp 0)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_neg, ← proj_es_eq_toDual_single]; exact (hasFDerivAt_proj_es 0 u.2.1).neg
        rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; simp [EuclideanSpace.single]
      have hg2 :
          (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + y.ofLp 1 - 1) u.2.1).ofLp 1 =
            1 := by
        have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + y.ofLp 1 - 1)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u.2.1 := by
          rw [map_add, ← proj_es_eq_toDual_single, ← proj_es_eq_toDual_single]
          exact ((hasFDerivAt_proj_es 0 u.2.1).add (hasFDerivAt_proj_es 1 u.2.1)).sub_const 1
        rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; simp [EuclideanSpace.single]
      rw [hg0, hg2]; ring
    rw [hfun]
    have h1 :=
      (((projX.hasFDerivAt (x := w)).const_mul (2 : ℝ)).add (projY1.hasFDerivAt (x := w))).sub
        ((projL 1).hasFDerivAt (x := w)) |>.add ((projL 2).hasFDerivAt (x := w))
    exact h1.fderiv
  have hfg0 :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
        kktLICQWitnessProblem.lowerIneq 0 u.1 u.2.1) w = -projY0 := by
    have hfun :
        (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
          kktLICQWitnessProblem.lowerIneq 0 u.1 u.2.1) = fun u ↦ -projY0 u := by
      ext u; simp [kktLICQWitnessProblem, hprojY0]
    rw [hfun]; exact projY0.hasFDerivAt.neg.fderiv
  have hfg1 :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
        kktLICQWitnessProblem.lowerIneq 1 u.1 u.2.1) w = projX - projY1 := by
    have hfun :
        (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
          kktLICQWitnessProblem.lowerIneq 1 u.1 u.2.1) =
        fun u ↦ (projY0 u) ^ 2 - projY1 u + projX u - 1 := by
      ext u; simp [kktLICQWitnessProblem, hprojX, hprojY0, hprojY1]
    rw [hfun]
    have hy0 : projY0 w = 0 := rfl
    have hpow : HasFDerivAt (fun u ↦ (projY0 u) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)))
        w := by
      have hp := (projY0.hasFDerivAt (x := w)).pow 2
      rw [hy0] at hp
      simpa using hp
    have h1 : HasFDerivAt (fun u ↦ (projY0 u) ^ 2 - projY1 u + projX u - 1)
        ((0 - projY1) + projX) w :=
      ((hpow.sub projY1.hasFDerivAt).add projX.hasFDerivAt).sub_const (1 : ℝ)
    have hfd_eq : ((0 - projY1) + projX :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))) =
        projX - projY1 := by abel
    exact h1.fderiv.trans hfd_eq
  let eX : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (EuclideanSpace.single 0 1, 0, 0)
  let eY0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (0, EuclideanSpace.single 0 1, 0)
  let eY1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (0, EuclideanSpace.single 1 1, 0)
  let eL0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (0, 0, Pi.single 0 1)
  let eL1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (0, 0, Pi.single 1 1)
  let eL2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) :=
    (0, 0, Pi.single 2 1)
  have hsum_single : ∀ {α : Type} [Fintype α] (a : α)
      (h : Finset.univ = ({a} : Finset α))
      (f : α →
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))),
      (∑ i, f i) = f a := fun a h f ↦ by
    change Finset.univ.sum f = f a; rw [h, Finset.sum_singleton]
  have hsum_pair2 : ∀ {α : Type} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
      (h : Finset.univ = ({a, b} : Finset α))
      (f : α →
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))),
      (∑ i, f i) = f a + f b := fun a b hab h f ↦ by
    change Finset.univ.sum f = f a + f b; rw [h, Finset.sum_pair hab]
  have hlicq1 : (kktLICQWitnessProblem.pieceNonlinearProgram {2} {2}ᶜ).HasLICQ w := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ nu hnu hsum
    have hnu_inl : nu (Sum.inl 0) = 0 := by
      refine hnu (Sum.inl 0) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [kktLICQWitnessProblem, w, x, y] at hmem
      norm_num at hmem
    have hnu_j1 : nu (Sum.inr (Sum.inl ⟨2, by simp⟩)) = 0 := by
      refine hnu (Sum.inr (Sum.inl ⟨2, by simp⟩)) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [kktLICQWitnessProblem, w, y] at hmem
    have hnu_j2_1 : nu (Sum.inr (Sum.inr ⟨1, by simp⟩)) = 0 := by
      refine hnu (Sum.inr (Sum.inr ⟨1, by simp⟩)) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [w, lam] at hmem
    have hsum' : μ (Sum.inl 0) • (projX + (5 : ℝ) • projY0 - projL 0 + projL 2) +
        μ (Sum.inl 1) • ((2 : ℝ) • projX + projY1 - projL 1 + projL 2) +
        μ (Sum.inr (Sum.inl ⟨2, by simp⟩)) • projL 2 +
        μ (Sum.inr (Sum.inr ⟨0, by simp⟩)) • (-projY0) +
        μ (Sum.inr (Sum.inr ⟨1, by simp⟩)) • (projX - projY1) +
        nu (Sum.inr (Sum.inr ⟨0, by simp⟩)) • projL 0 = 0 := by
      have h0 := hsum
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] at h0
      have huniv1 : (Finset.univ : Finset ↥({2} : Finset (Fin 3))) =
          {(⟨2, by simp⟩ : ↥({2} : Finset (Fin 3)))} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
        fin_cases i <;> simp at hi ⊢
      have huniv2 : (Finset.univ : Finset ↥({2} : Finset (Fin 3))ᶜ) =
          {(⟨0, by simp⟩ : ↥({2} : Finset (Fin 3))ᶜ),
           (⟨1, by simp⟩ : ↥({2} : Finset (Fin 3))ᶜ)} := by
        ext ⟨i, hi⟩
        fin_cases i <;> simp at hi ⊢
      have hs1 := hsum_single (⟨2, by simp⟩ : ↥({2} : Finset (Fin 3))) huniv1
      have hs2 := hsum_pair2 (⟨0, by simp⟩ : ↥({2} : Finset (Fin 3))ᶜ)
        (⟨1, by simp⟩ : ↥({2} : Finset (Fin 3))ᶜ) (by decide) huniv2
      simp only [hs1, hs2] at h0
      rw [KKTMPECProblem.pieceNonlinearProgram_eqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inr,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inr,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inr,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inr] at h0
      simp only [hfL0, hfL1, hfg0, hfg1,
        hnu_inl, hnu_j1, hnu_j2_1, zero_smul, add_zero, zero_add] at h0
      have hL0_f : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          (Fin 3 → ℝ) ↦ u.2.2 0) w = projL 0 := (projL 0).hasFDerivAt.fderiv
      have hL2_f : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          (Fin 3 → ℝ) ↦ u.2.2 2) w = projL 2 := (projL 2).hasFDerivAt.fderiv
      rw [hL0_f, hL2_f] at h0
      simpa only [add_assoc] using h0
    have c_l1 : μ (Sum.inl 1) = 0 := by
      have h := congrArg (fun L ↦ L eL1) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL1] using h
    have c_y1 : μ (Sum.inr (Sum.inr ⟨1, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eY1) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eY1, c_l1, EuclideanSpace.single] using h
    have c_x : μ (Sum.inl 0) = 0 := by
      have h := congrArg (fun L ↦ L eX) hsum'
      simpa [hprojX, hprojY0, hprojL, eX, c_l1, c_y1, EuclideanSpace.single] using h
    have c_y0 : μ (Sum.inr (Sum.inr ⟨0, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eY0) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eY0, c_x, EuclideanSpace.single] using h
    have c_l0 : nu (Sum.inr (Sum.inr ⟨0, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eL0) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL0, c_x] using h
    have c_l2 : μ (Sum.inr (Sum.inl ⟨2, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eL2) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL2, c_x, c_l1] using h
    refine ⟨?_, ?_⟩
    · ext (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases j <;> simp [c_x, c_l1]
      · have hi2 : i = 2 := by simpa using Finset.mem_singleton.mp hi
        subst hi2; exact c_l2
      · fin_cases i
        · exact c_y0
        · exact c_y1
        · simp at hi
    · ext (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases j; exact hnu_inl
      · have hi2 : i = 2 := by simpa using Finset.mem_singleton.mp hi
        subst hi2; exact hnu_j1
      · fin_cases i
        · exact c_l0
        · exact hnu_j2_1
        · simp at hi
  have hlicq2 : (kktLICQWitnessProblem.pieceNonlinearProgram {0, 2} {0, 2}ᶜ).HasLICQ w := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ nu hnu hsum
    have hnu_inl : nu (Sum.inl 0) = 0 := by
      refine hnu (Sum.inl 0) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [kktLICQWitnessProblem, w, x, y] at hmem
      norm_num at hmem
    have hnu_j1_2 : nu (Sum.inr (Sum.inl ⟨2, by simp⟩)) = 0 := by
      refine hnu (Sum.inr (Sum.inl ⟨2, by simp⟩)) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [kktLICQWitnessProblem, w, y] at hmem
    have hnu_j2 : nu (Sum.inr (Sum.inr ⟨1, by simp⟩)) = 0 := by
      refine hnu (Sum.inr (Sum.inr ⟨1, by simp⟩)) fun hmem ↦ ?_
      rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hmem
      simp [w, lam] at hmem
    have hsum' : μ (Sum.inl 0) • (projX + (5 : ℝ) • projY0 - projL 0 + projL 2) +
        μ (Sum.inl 1) • ((2 : ℝ) • projX + projY1 - projL 1 + projL 2) +
        μ (Sum.inr (Sum.inl ⟨0, by simp⟩)) • projL 0 +
        μ (Sum.inr (Sum.inl ⟨2, by simp⟩)) • projL 2 +
        μ (Sum.inr (Sum.inr ⟨1, by simp⟩)) • (projX - projY1) +
        nu (Sum.inr (Sum.inl ⟨0, by simp⟩)) • projY0 = 0 := by
      have h0 := hsum
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] at h0
      have huniv1 : (Finset.univ : Finset ↥({0, 2} : Finset (Fin 3))) =
          {(⟨0, by simp⟩ : ↥({0, 2} : Finset (Fin 3))),
           (⟨2, by simp⟩ : ↥({0, 2} : Finset (Fin 3)))} := by
        ext ⟨i, hi⟩
        fin_cases i <;> simp at hi ⊢
      have huniv2 : (Finset.univ : Finset ↥({0, 2} : Finset (Fin 3))ᶜ) =
          {(⟨1, by simp⟩ : ↥({0, 2} : Finset (Fin 3))ᶜ)} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
        fin_cases i <;> simp at hi ⊢
      have hs1 := hsum_pair2 (⟨0, by simp⟩ : ↥({0, 2} : Finset (Fin 3)))
        (⟨2, by simp⟩ : ↥({0, 2} : Finset (Fin 3))) (by decide) huniv1
      have hs2 := hsum_single (⟨1, by simp⟩ : ↥({0, 2} : Finset (Fin 3))ᶜ) huniv2
      simp only [hs1, hs2] at h0
      rw [KKTMPECProblem.pieceNonlinearProgram_eqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_eqCon_inr_inr,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inl,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inl,
        KKTMPECProblem.pieceNonlinearProgram_ineqCon_inr_inr] at h0
      simp only [hfL0, hfL1, hfg1,
        hnu_inl, hnu_j1_2, hnu_j2, zero_smul, add_zero, zero_add] at h0
      have hL0_f : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          (Fin 3 → ℝ) ↦ u.2.2 0) w = projL 0 := (projL 0).hasFDerivAt.fderiv
      have hL2_f : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          (Fin 3 → ℝ) ↦ u.2.2 2) w = projL 2 := (projL 2).hasFDerivAt.fderiv
      have hneg_g0 : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          (Fin 3 → ℝ) ↦ -kktLICQWitnessProblem.lowerIneq 0 u.1 u.2.1) w = projY0 := by
        have hfun : (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ) ↦
            -kktLICQWitnessProblem.lowerIneq 0 u.1 u.2.1) = fun u ↦ projY0 u := by
          ext u; simp [kktLICQWitnessProblem, hprojY0]
        rw [hfun]; exact (projY0.hasFDerivAt (x := w)).fderiv
      rw [hL0_f, hL2_f, hneg_g0] at h0
      simpa only [add_assoc] using h0
    have c_l1 : μ (Sum.inl 1) = 0 := by
      have h := congrArg (fun L ↦ L eL1) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL1] using h
    have c_y1 : μ (Sum.inr (Sum.inr ⟨1, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eY1) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eY1, c_l1, EuclideanSpace.single] using h
    have c_x : μ (Sum.inl 0) = 0 := by
      have h := congrArg (fun L ↦ L eX) hsum'
      simpa [hprojX, hprojY0, hprojL, eX, c_l1, c_y1, EuclideanSpace.single] using h
    have c_y0 : nu (Sum.inr (Sum.inl ⟨0, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eY0) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eY0, c_x, EuclideanSpace.single] using h
    have c_l0 : μ (Sum.inr (Sum.inl ⟨0, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eL0) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL0, c_x] using h
    have c_l2 : μ (Sum.inr (Sum.inl ⟨2, by simp⟩)) = 0 := by
      have h := congrArg (fun L ↦ L eL2) hsum'
      simpa [hprojX, hprojY0, hprojY1, hprojL, eL2, c_x, c_l1] using h
    refine ⟨?_, ?_⟩
    · ext (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases j <;> simp [c_x, c_l1]
      · fin_cases i
        · exact c_l0
        · simp at hi
        · exact c_l2
      · fin_cases i
        · simp at hi
        · exact c_y1
        · simp at hi
    · ext (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · fin_cases j; exact hnu_inl
      · fin_cases i
        · exact c_y0
        · simp at hi
        · exact hnu_j1_2
      · fin_cases i
        · simp at hi
        · exact hnu_j2
        · simp at hi
  exact ⟨hfeas, hdeg, kktLICQWitnessProblem.not_hasNaiveMFCQ hfeas, hadm1, hadm2, hlicq1, hlicq2⟩

end Papers.arxiv_2604_15690
