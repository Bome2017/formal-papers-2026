module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29523.ErrorAnalysis
public import Papers.arxiv_2606_29523.StepLipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2606_29523.QuadratureAndEquilibria

/-!
# Repaired `C¹(Ω)` Invariant-Set Containment and High-Order Global Convergence of SPIDeC

This module formalizes the global convergence theory of Section 4
(`\label{lem:SPIDeC_invariant_set}` and `\label{thm:Convergence_SPIDeC}`) of `arXiv:2606.29523v1`
under standard Lean axioms (with the disproof of the original `C⁰(Ω)` invariant-set lemma isolated
in `Papers.arxiv_2606_29523.InvariantSetCounterexample`):

1. **Sharp `C¹(Ω)` invariant-set repair (`spidec_invariant_set_of_contDiffOn`,
   `spidec_invariant_set_grid_of_contDiffOn`,
   `spidec_invariant_set_grid_of_isPositiveInvariant`)**: coupled induction using nested safety
   coordinate boxes `K₁ ⊆ K₂ ⊆ interior Ω` maintaining `‖globalGridError‖ ≤ B * h < δ₁` and
   uniform stage containment in `K₂ ⊆ interior Ω` under `ContDiffOn ℝ 1 f Ω`.
2. **High-order global convergence (`spidec_convergence`, `spidec_convergence_grid`,
   `spidec_convergence_of_isPositiveInvariant`,
   `spidec_convergence_grid_of_isPositiveInvariant`)**: order `p = min (M + 1) (N_k + 1)` global
   grid error `O(h^p)` under `ContDiffOn ℝ q f Ω` with `q = max (M + 1) (N_k + 1)`.

## Main declarations

* `Papers.arxiv_2606_29523.spidec_invariant_set_of_contDiffOn`,
  `Papers.arxiv_2606_29523.spidec_invariant_set_grid_of_contDiffOn`,
  `Papers.arxiv_2606_29523.spidec_invariant_set_grid_of_isPositiveInvariant`: sharp `C¹(Ω)`
  invariant-set containment theorems.
* `Papers.arxiv_2606_29523.spidec_convergence`,
  `Papers.arxiv_2606_29523.spidec_convergence_grid`,
  `Papers.arxiv_2606_29523.spidec_convergence_of_isPositiveInvariant`,
  `Papers.arxiv_2606_29523.spidec_convergence_grid_of_isPositiveInvariant`: `O(h^p)` global
  convergence theorems.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Section 4:
  - `\label{lem:SPIDeC_invariant_set}`: repaired under `ContDiffOn ℝ 1 f Ω` in
    `spidec_invariant_set_of_contDiffOn`, `spidec_invariant_set_grid_of_contDiffOn`, and
    `spidec_invariant_set_grid_of_isPositiveInvariant`.
  - `\label{thm:Convergence_SPIDeC}`: `spidec_convergence`, `spidec_convergence_grid`,
    `spidec_convergence_of_isPositiveInvariant`, `spidec_convergence_grid_of_isPositiveInvariant`.

## Formalization Notes

* In `arXiv:2606.29523v1`, Lemma `\label{lem:SPIDeC_invariant_set}` (`Preprint.tex:650-682`)
  assumes only `f ∈ C⁰(Ω)` and attempts induction on `n` deriving `y^{n+1} ∈ Ω_{2δ}` from
  `y^n ∈ Ω_δ`, which does not re-establish `y^{n+1} ∈ Ω_δ` for step `n + 1` (disproved in
  `Papers.arxiv_2606_29523.InvariantSetCounterexample`). Strengthening regularity to
  `ContDiffOn ℝ 1 f Ω` enables a coupled grid-error and box-containment induction proving
  `spidec_invariant_set_of_contDiffOn`.
* In the proof of Theorem `\label{thm:Convergence_SPIDeC}` (`Preprint.tex:765-775`), un-weighted
  iteration of the stage-error inequality `(3.22)` introduces `‖δ_{(0)}^{n,m}‖ = O(h^2)` without
  compensating `h^{k - j}` sweep factors. Decomposing the global step error directly via
  `localTruncationError f τ h N_k y (n * h)` (`O(h^{p+1})`) and the `(1 + C h)` Lipschitz bound
  on `spidecStep f τ h N_k` from `Papers.arxiv_2606_29523.StepLipschitz` avoids this gap and
  establishes the stated `O(h^p)` convergence theorem.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Filter Set
open scoped NNReal Topology

/-! ### Shared Box, Exponential, and Discrete Gronwall Helpers -/

private def safetyCoordBox {N : ℕ} (a b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ i : Fin N, a ≤ z i ∧ z i ≤ b}

private lemma isCompact_safetyCoordBox {N : ℕ} (a b : ℝ) :
    IsCompact (safetyCoordBox (N := N) a b) := by
  have heq : safetyCoordBox (N := N) a b =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ''
        (Set.univ.pi fun _ : Fin N ↦ Set.Icc a b) := by
    ext z
    constructor
    · intro hz
      exact ⟨EuclideanSpace.equiv (Fin N) ℝ z, fun i _ ↦ hz i, by simp⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous

private lemma exists_safety_coordBox_pair {N : ℕ} [NeZero N]
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) :
    ∃ δ > 0, δ < trajMin y T / 2 ∧
      safetyCoordBox (trajMin y T - δ) (trajMax y T + δ) ⊆ interior Ω := by
  have hα : 0 < trajMin y T := trajMin_pos hT hy_cont hy_pos
  have hαβ : trajMin y T ≤ trajMax y T := trajMin_le_trajMax hT hy_cont
  obtain ⟨r, hr_pos, hr_thick⟩ :=
    (isCompact_trajCoordBox y T).exists_thickening_subset_open isOpen_interior hBox_sub
  let δ : ℝ := min (trajMin y T / 3) (r / (2 * ((N : ℝ) + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ < trajMin y T / 2 := by
    have h1 : δ ≤ trajMin y T / 3 := min_le_left _ _
    linarith
  refine ⟨δ, hδ_pos, hδ_half, fun z hz ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i ↦ max (trajMin y T) (min (z i) (trajMax y T)))
  have hw_mem : w ∈ trajCoordBox y T := by
    rw [mem_trajCoordBox_iff]
    intro i
    exact ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
  have hcoord : ∀ i : Fin N, |z i - w i| ≤ δ := fun i ↦ by
    have hzi1 : trajMin y T - δ ≤ z i := (hz i).1
    have hzi2 : z i ≤ trajMax y T + δ := (hz i).2
    have hw_lo : min (z i) (trajMax y T) ≤ w i := le_max_right _ _
    have hw_hi : w i ≤ max (trajMin y T) (z i) := max_le_max_left _ (min_le_left _ _)
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hmin : z i - δ ≤ min (z i) (trajMax y T) := le_min (by linarith) (by linarith)
      linarith
    · have hmax : max (trajMin y T) (z i) ≤ z i + δ := max_le (by linarith) (by linarith)
      linarith
  have hdist_sq : dist z w ^ 2 ≤ (N : ℝ) * δ ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖(z - w).ofLp i‖ ^ 2
        = ∑ i : Fin N, |z i - w i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin N, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [abs_nonneg (z i - w i), hcoord i]) (hcoord i)
      _ = (N : ℝ) * δ ^ 2 := by simp
  have hδ_r : δ ≤ r / (2 * ((N : ℝ) + 1)) := min_le_right _ _
  have hr_sq : (N : ℝ) * δ ^ 2 < r ^ 2 := by
    have hN_le : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have hsq : δ ^ 2 ≤ (r / (2 * ((N : ℝ) + 1))) ^ 2 := by
      have hden_nn : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1) := by positivity
      exact sq_le_sq' (by linarith [hδ_pos, div_nonneg hr_pos.le hden_nn]) hδ_r
    calc (N : ℝ) * δ ^ 2
        ≤ ((N : ℝ) + 1) ^ 2 * (r / (2 * ((N : ℝ) + 1))) ^ 2 := by
          exact mul_le_mul hN_le hsq (sq_nonneg δ) (by positivity)
      _ = r ^ 2 / 4 := by
          have hNp : ((N : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hNp]
          ring
      _ < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
  have hdist : dist z w < r := by
    nlinarith [dist_nonneg (x := z) (y := w), hdist_sq, hr_sq]
  exact hr_thick (Metric.mem_thickening_iff.mpr ⟨w, hw_mem, hdist⟩)

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have ha' : a ∈ Set.Icc (-B) B := abs_le.mp ha
  have hb' : b ∈ Set.Icc (-B) B := abs_le.mp hb
  have hderiv : ∀ z ∈ Set.Icc (-B) B, ‖deriv Real.exp z‖ ≤ Real.exp B := fun z hz ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_exp.mpr hz.2
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) hderiv hb' ha'

private lemma norm_le_sqrt_card_mul_of_forall_abs_le {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N)} {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ i : Fin N, |v i| ≤ A) :
    ‖v‖ ≤ Real.sqrt N * A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hA, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ‖v.ofLp i‖ ^ 2
      = ∑ i : Fin N, |v i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin N, A ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq' (by linarith [abs_nonneg (v i), hv i]) (hv i)
    _ = (N : ℝ) * A ^ 2 := by simp

private lemma quadRowNorm_nonneg {M : ℕ} (τ : Fin (M + 1) → ℝ) : 0 ≤ quadRowNorm τ := by
  rw [quadRowNorm_def]
  exact (ButcherTableau.collocation τ).rowSumNorm_nonneg

private lemma exists_compact_growthRate_bounds {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ Φ ≥ 0, ∃ L : ℝ≥0,
      (∀ z ∈ K, ∀ i : Fin N, |growthRate f z i| ≤ Φ) ∧
      (∀ i : Fin N, LipschitzOnWith L (fun z ↦ growthRate f z i) K) := by
  have hgr_cd : ∀ i : Fin N, ∀ x ∈ K, ContDiffAt ℝ 1 (fun z ↦ growthRate f z i) x := by
    intro i x hx
    have hfi : ContDiffAt ℝ 1 (fun z ↦ f z i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp x
        (hf x hx)
    have hzi : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt
    have hne : x i ≠ 0 := (mem_strictPosOrthant_iff.mp (hK_sub hx) i).ne'
    simpa only [growthRate_apply] using hfi.fun_div hzi hne
  have hΦ_i : ∀ i : Fin N, ∃ B_i : ℝ, ∀ z ∈ K, |growthRate f z i| ≤ B_i := fun i ↦ by
    have hcont : ContinuousOn (fun z ↦ growthRate f z i) K := fun x hx ↦
      (hgr_cd i x hx).continuousAt.continuousWithinAt
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hcont
  choose B_i hB_i using hΦ_i
  have hL_i : ∀ i : Fin N, ∃ L_i : ℝ≥0,
      LipschitzOnWith L_i (fun z ↦ growthRate f z i) K := fun i ↦ by
    have hloc : LocallyLipschitzOn K (fun z ↦ growthRate f z i) := fun x hx ↦ by
      rcases (hgr_cd i x hx).exists_lipschitzOnWith with ⟨L, t, ht, hKt⟩
      exact ⟨L, K ∩ t, inter_mem_nhdsWithin K ht, hKt.mono Set.inter_subset_right⟩
    exact hloc.exists_lipschitzOnWith_of_compact hK
  choose L_i hL_i using hL_i
  refine ⟨∑ i : Fin N, max (B_i i) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    Finset.univ.sup L_i,
    fun z hz i ↦ (hB_i i z hz).trans ((le_max_left (B_i i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (B_i j) 0) (Finset.mem_univ i))),
    fun i ↦ (hL_i i).weaken (Finset.le_sup (Finset.mem_univ i))⟩

private lemma one_add_mul_geom_sum_eq (r : ℝ) (n : ℕ) :
    1 + r * ∑ j ∈ Finset.range n, (1 + r) ^ j = (1 + r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ']
    ring

private lemma geom_sum_le_exp_div {C h T stepErr : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hstep : 0 ≤ stepErr) {n : ℕ} (hnh : (n : ℝ) * h ≤ T) :
    (∑ j ∈ Finset.range n, (1 + C * h) ^ j) * (stepErr * h) ≤
      ((Real.exp (C * T) - 1) / C) * stepErr := by
  have hCh_pos : 0 < C * h := mul_pos hC hh
  have hsum_mul : C * h * ∑ j ∈ Finset.range n, (1 + C * h) ^ j = (1 + C * h) ^ n - 1 := by
    linarith [one_add_mul_geom_sum_eq (C * h) n]
  have hpow : (1 + C * h) ^ n ≤ Real.exp (C * T) := by
    calc (1 + C * h) ^ n
        ≤ (Real.exp (C * h)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (C * h)]) n
      _ = Real.exp ((n : ℝ) * (C * h)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (C * T) := Real.exp_le_exp.mpr (by nlinarith)
  have hsum_le : (∑ j ∈ Finset.range n, (1 + C * h) ^ j) * h ≤
      (Real.exp (C * T) - 1) / C := by
    have hmul : C * ((∑ j ∈ Finset.range n, (1 + C * h) ^ j) * h) =
        C * h * ∑ j ∈ Finset.range n, (1 + C * h) ^ j := by ring
    rw [le_div_iff₀' hC, hmul, hsum_mul]
    linarith
  calc (∑ j ∈ Finset.range n, (1 + C * h) ^ j) * (stepErr * h)
      = ((∑ j ∈ Finset.range n, (1 + C * h) ^ j) * h) * stepErr := by ring
    _ ≤ ((Real.exp (C * T) - 1) / C) * stepErr :=
        mul_le_mul_of_nonneg_right hsum_le hstep

private lemma discrete_gronwall_bound {e : ℕ → ℝ} {C h T stepErr : ℝ}
    (hC : 0 < C) (hh : 0 < h) (he0 : e 0 = 0)
    (hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * h ≤ T →
      e (n + 1) ≤ (1 + C * h) * e n + stepErr * h) :
    ∀ n : ℕ, (n : ℝ) * h ≤ T →
      e n ≤ (∑ j ∈ Finset.range n, (1 + C * h) ^ j) * (stepErr * h) := by
  intro n hnh
  induction n with
  | zero => simp [he0]
  | succ n ih =>
    have hn_le : (n : ℝ) * h ≤ T := by
      have : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by
        push_cast
        nlinarith [hh.le]
      exact this.trans hnh
    have ihn := ih hn_le
    have hstep_n := hrec n hnh
    have hC_nn : 0 ≤ 1 + C * h := add_nonneg zero_le_one (mul_nonneg hC.le hh.le)
    calc e (n + 1)
        ≤ (1 + C * h) * e n + stepErr * h := hstep_n
      _ ≤ (1 + C * h) * ((∑ j ∈ Finset.range n, (1 + C * h) ^ j) * (stepErr * h)) +
            stepErr * h :=
          add_le_add (mul_le_mul_of_nonneg_left ihn hC_nn) le_rfl
      _ = (1 + (1 + C * h) * ∑ j ∈ Finset.range n, (1 + C * h) ^ j) * (stepErr * h) := by ring
      _ = (∑ j ∈ Finset.range (n + 1), (1 + C * h) ^ j) * (stepErr * h) := by
          congr 1
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
          simp only [pow_succ']

/-! ### Coupled `C¹(Ω)` Stage Containment and Local Error Bounds -/

private lemma localStageError_zero_c1_bound {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Φ D_comp β h₁ E_bd : ℝ}
    (hτ : IsSPIDeCNodes τ) (hD_comp_nonneg : 0 ≤ D_comp)
    (hβ_nonneg : 0 ≤ β) (hh₁_pos : 0 < h₁) (hE_pos : 0 < E_bd)
    (hgr_cont : ∀ i : Fin N, ContinuousOn (fun s ↦ growthRate f (y s) i) (Set.Icc 0 T))
    (hy_le_β : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, |y t i| ≤ β)
    (hΦ_y : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, |growthRate f (y t) i| ≤ Φ)
    (hD_comp_bound : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |growthRate f (y s) i - growthRate f (y t) i| ≤ D_comp * |s - t|)
    (hvolterra : ∀ {h tn : ℝ}, 0 < h → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      y (tn + h * τ m) i =
        y tn i * Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i))
    (hint_abs_le : ∀ {h tn : ℝ}, h ∈ Set.Ioc 0 h₁ → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ)
    (hexp_bd : ∀ {a b : ℝ}, |a| ≤ h₁ * quadRowNorm τ * Φ → |b| ≤ h₁ * quadRowNorm τ * Φ →
      |Real.exp a - Real.exp b| ≤ E_bd * |a - b|) :
    ∀ h ∈ Set.Ioc 0 h₁, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
      ∀ m : Fin (M + 1),
      ‖localStageError f τ h y tn 0 m‖ ≤ Real.sqrt N * (β * E_bd * D_comp) * h ^ 2 := by
  have hCQ : 1 ≤ quadRowNorm τ := one_le_quadRowNorm hτ
  intro h hh tn htn0 htnh m
  have htn_mem : tn ∈ Set.Icc 0 T := ⟨htn0, by linarith [hh.1]⟩
  have hτm := hτ.mem_Icc m
  have hcomp : ∀ i : Fin N, |localStageError f τ h y tn 0 m i| ≤ β * E_bd * D_comp * h ^ 2 :=
    fun i ↦ by
      rw [localStageError_apply, spidecStage_zero, spidecPredictor_apply,
        hvolterra hh.1 htn0 htnh m i, ← mul_sub]
      have ha_le := hint_abs_le hh htn0 htnh m i
      have hb_le : |h * τ m * growthRate f (y tn) i| ≤ h₁ * quadRowNorm τ * Φ := by
        rw [abs_mul, abs_mul, abs_of_pos hh.1, abs_of_nonneg hτm.1]
        exact mul_le_mul (mul_le_mul hh.2 (hτm.2.trans hCQ) hτm.1 hh₁_pos.le)
          (hΦ_y tn htn_mem i) (abs_nonneg _) (by positivity)
      have hexp := hexp_bd ha_le hb_le
      have h_rect : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * τ m * growthRate f (y tn) i| ≤ D_comp * h ^ 2 := by
        have hconst : h * τ m * growthRate f (y tn) i =
            ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i := by
          rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
        have hsub_icc : Set.Icc tn (tn + h * τ m) ⊆ Set.Icc 0 T :=
          Set.Icc_subset_Icc htn0 (by nlinarith [hτm.2, hh.1])
        have hint1 : IntervalIntegrable (fun s ↦ growthRate f (y s) i)
            MeasureTheory.volume tn (tn + h * τ m) :=
          ((hgr_cont i).mono hsub_icc).intervalIntegrable_of_Icc (by nlinarith [hτm.1, hh.1])
        rw [hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
        have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1, hh.1]
        have hbd : ∀ s ∈ Set.uIoc tn (tn + h * τ m),
            ‖growthRate f (y s) i - growthRate f (y tn) i‖ ≤ D_comp * h := fun s hs ↦ by
          rw [Set.uIoc_of_le hle] at hs
          rw [Real.norm_eq_abs]
          have hs_mem : s ∈ Set.Icc 0 T :=
            ⟨by linarith [hs.1], by nlinarith [hs.2, hτm.2, hh.1]⟩
          have hdiff_le : |s - tn| ≤ h := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            nlinarith [hs.2, hτm.2, hh.1]
          exact (hD_comp_bound i s hs_mem tn htn_mem).trans
            (mul_le_mul_of_nonneg_left hdiff_le hD_comp_nonneg)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, add_sub_cancel_left,
          abs_of_nonneg (mul_nonneg hh.1.le hτm.1)] at hnorm
        calc |∫ s in tn..(tn + h * τ m), (growthRate f (y s) i - growthRate f (y tn) i)|
            ≤ D_comp * h * (h * τ m) := hnorm
          _ ≤ D_comp * h * (h * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτm.2 hh.1.le) (mul_nonneg hD_comp_nonneg hh.1.le)
          _ = D_comp * h ^ 2 := by ring
      calc |y tn i * (Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
              Real.exp (h * τ m * growthRate f (y tn) i))|
          = |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
              Real.exp (h * τ m * growthRate f (y tn) i)| := abs_mul _ _
        _ ≤ β * (E_bd * (D_comp * h ^ 2)) :=
            mul_le_mul (hy_le_β tn htn_mem i)
              (hexp.trans (mul_le_mul_of_nonneg_left h_rect hE_pos.le))
              (abs_nonneg _) hβ_nonneg
        _ = β * E_bd * D_comp * h ^ 2 := by ring
  exact (norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hcomp).trans_eq (by ring)

private lemma localStageError_succ_c1_bound {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Φ D_comp β h₁ E_bd : ℝ} {L : ℝ≥0} {k : ℕ} {Dk : ℝ}
    (hτ : IsSPIDeCNodes τ)
    (hΦ_nonneg : 0 ≤ Φ) (hD_comp_nonneg : 0 ≤ D_comp)
    (hβ_nonneg : 0 ≤ β) (hh₁_pos : 0 < h₁) (hh₁_le1 : h₁ ≤ 1)
    (hE_pos : 0 < E_bd) (hDk : 0 ≤ Dk)
    (hgr_cont : ∀ i : Fin N, ContinuousOn (fun s ↦ growthRate f (y s) i) (Set.Icc 0 T))
    (hy_le_β : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, |y t i| ≤ β)
    (hD_comp_bound : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |growthRate f (y s) i - growthRate f (y t) i| ≤ D_comp * |s - t|)
    (hvolterra : ∀ {h tn : ℝ}, 0 < h → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      y (tn + h * τ m) i =
        y tn i * Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i))
    (hint_abs_le : ∀ {h tn : ℝ}, h ∈ Set.Ioc 0 h₁ → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ)
    (hexp_bd : ∀ {a b : ℝ}, |a| ≤ h₁ * quadRowNorm τ * Φ → |b| ≤ h₁ * quadRowNorm τ * Φ →
      |Real.exp a - Real.exp b| ≤ E_bd * |a - b|)
    (hstage_Φ : ∀ tn ∈ Set.Icc 0 T, ∀ h ∈ Set.Ioc 0 h₁, ∀ j : Fin (M + 1), ∀ i : Fin N,
      |growthRate f (spidecStage f τ h k (y tn) j) i| ≤ Φ)
    (hstage_lip : ∀ tn ∈ Set.Icc 0 T, ∀ h ∈ Set.Ioc 0 h₁, 0 ≤ tn → tn + h ≤ T →
      ∀ j : Fin (M + 1), ∀ i : Fin N,
      |growthRate f (y (tn + h * τ j)) i -
        growthRate f (spidecStage f τ h k (y tn) j) i| ≤
        (L : ℝ) * ‖localStageError f τ h y tn k j‖)
    (ih_bd : ∀ h ∈ Set.Ioc 0 h₁, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
      ∀ m : Fin (M + 1), ‖localStageError f τ h y tn k m‖ ≤ Dk * h ^ 2) :
    ∀ h ∈ Set.Ioc 0 h₁, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
      ∀ m : Fin (M + 1),
      ‖localStageError f τ h y tn (k + 1) m‖ ≤
        Real.sqrt N *
          (β * E_bd * ((1 + quadRowNorm τ) * D_comp + quadRowNorm τ * (L : ℝ) * Dk)) * h ^ 2 := by
  have hQ_nn : 0 ≤ quadRowNorm τ := quadRowNorm_nonneg τ
  intro h hh tn htn0 htnh m
  have htn_mem : tn ∈ Set.Icc 0 T := ⟨htn0, by linarith [hh.1]⟩
  have hh_le1 : h ≤ 1 := hh.2.trans hh₁_le1
  have hτm := hτ.mem_Icc m
  have hcomp : ∀ i : Fin N, |localStageError f τ h y tn (k + 1) m i| ≤
      β * E_bd * ((1 + quadRowNorm τ) * D_comp + quadRowNorm τ * (L : ℝ) * Dk) * h ^ 2 :=
    fun i ↦ by
      rw [localStageError_apply, spidecStage_succ, spidecSweepStep_apply,
        hvolterra hh.1 htn0 htnh m i, ← mul_sub]
      have ha_le := hint_abs_le hh htn0 htnh m i
      have hb_le : |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
          growthRate f (spidecStage f τ h k (y tn) j) i| ≤ h₁ * quadRowNorm τ * Φ := by
        rw [abs_mul, abs_of_pos hh.1]
        have hsum_le : |∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i| ≤ quadRowNorm τ * Φ := by
          calc |∑ j : Fin (M + 1), quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i|
              ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  |growthRate f (spidecStage f τ h k (y tn) j) i| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * Φ :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hstage_Φ tn htn_mem h hh j i) (abs_nonneg _)
            _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * Φ := (Finset.sum_mul _ _ _).symm
            _ ≤ quadRowNorm τ * Φ :=
                mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) hΦ_nonneg
        calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
                growthRate f (spidecStage f τ h k (y tn) j) i|
            ≤ h₁ * (quadRowNorm τ * Φ) := mul_le_mul hh.2 hsum_le (abs_nonneg _) hh₁_pos.le
          _ = h₁ * quadRowNorm τ * Φ := by ring
      have hexp := hexp_bd ha_le hb_le
      have hq_err : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i| ≤
          (1 + quadRowNorm τ) * D_comp * h ^ 2 := by
        have hconst_int : ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i =
            h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y tn) i := by
          calc ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i
              = (h * τ m) * growthRate f (y tn) i := by
                rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
            _ = h * ((∑ j : Fin (M + 1), quadMatrix τ m j) * growthRate f (y tn) i) := by
                rw [sum_quadMatrix_eq_node hτ.injective m, mul_assoc]
            _ = h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y tn) i := by
                rw [Finset.sum_mul]
        have hsplit_q : (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i =
            ((∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
              ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i) -
            h * ∑ j : Fin (M + 1), quadMatrix τ m j *
              (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i) := by
          rw [hconst_int]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1, hh.1]
        have hsub_icc : Set.Icc tn (tn + h * τ m) ⊆ Set.Icc 0 T :=
          Set.Icc_subset_Icc htn0 (by nlinarith [hτm.2, hh.1])
        have hint1 : IntervalIntegrable (fun s ↦ growthRate f (y s) i)
            MeasureTheory.volume tn (tn + h * τ m) :=
          ((hgr_cont i).mono hsub_icc).intervalIntegrable_of_Icc hle
        have hbd1 : ∀ s ∈ Set.uIoc tn (tn + h * τ m),
            ‖growthRate f (y s) i - growthRate f (y tn) i‖ ≤ D_comp * h := fun s hs ↦ by
          rw [Set.uIoc_of_le hle] at hs
          rw [Real.norm_eq_abs]
          have hs_mem : s ∈ Set.Icc 0 T :=
            ⟨by linarith [hs.1], by nlinarith [hs.2, hτm.2, hh.1]⟩
          have hdiff_le : |s - tn| ≤ h := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            nlinarith [hs.2, hτm.2, hh.1]
          exact (hD_comp_bound i s hs_mem tn htn_mem).trans
            (mul_le_mul_of_nonneg_left hdiff_le hD_comp_nonneg)
        have hnorm1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
        rw [Real.norm_eq_abs, add_sub_cancel_left,
          abs_of_nonneg (mul_nonneg hh.1.le hτm.1)] at hnorm1
        have hterm1 : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i| ≤ D_comp * h ^ 2 := by
          rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
          calc |∫ s in tn..(tn + h * τ m), (growthRate f (y s) i - growthRate f (y tn) i)|
              ≤ D_comp * h * (h * τ m) := hnorm1
            _ ≤ D_comp * h * (h * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hτm.2 hh.1.le) (mul_nonneg hD_comp_nonneg hh.1.le)
            _ = D_comp * h ^ 2 := by ring
        have hterm2 : |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)| ≤
            quadRowNorm τ * D_comp * h ^ 2 := by
          rw [abs_mul, abs_of_pos hh.1]
          have hsum2 : |∑ j : Fin (M + 1), quadMatrix τ m j *
              (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)| ≤
              quadRowNorm τ * (D_comp * h) := by
            calc |∑ j : Fin (M + 1), quadMatrix τ m j *
                    (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)|
                ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                    (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                    |growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i| := by
                  simp_rw [abs_mul]
              _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * (D_comp * h) := by
                  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have hτj := hτ.mem_Icc j
                  have htj : tn + h * τ j ∈ Set.Icc 0 T :=
                    ⟨by nlinarith [hτj.1, hh.1], by nlinarith [hτj.2, hh.1]⟩
                  have hd := hD_comp_bound i (tn + h * τ j) htj tn htn_mem
                  have hdiff_j : |tn + h * τ j - tn| ≤ h := by
                    rw [add_sub_cancel_left, abs_mul, abs_of_pos hh.1, abs_of_nonneg hτj.1]
                    exact mul_le_of_le_one_right hh.1.le hτj.2
                  exact hd.trans (mul_le_mul_of_nonneg_left hdiff_j hD_comp_nonneg)
              _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * (D_comp * h) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ quadRowNorm τ * (D_comp * h) :=
                  mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m)
                    (mul_nonneg hD_comp_nonneg hh.1.le)
          calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)|
              ≤ h * (quadRowNorm τ * (D_comp * h)) := mul_le_mul_of_nonneg_left hsum2 hh.1.le
            _ = quadRowNorm τ * D_comp * h ^ 2 := by ring
        rw [hsplit_q]
        calc |_ - _|
            ≤ |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                  ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i| +
                |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i - growthRate f (y tn) i)| := abs_sub _ _
          _ ≤ D_comp * h ^ 2 + quadRowNorm τ * D_comp * h ^ 2 := add_le_add hterm1 hterm2
          _ = (1 + quadRowNorm τ) * D_comp * h ^ 2 := by ring
      have h_lip_err : |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
          (growthRate f (y (tn + h * τ j)) i -
            growthRate f (spidecStage f τ h k (y tn) j) i)| ≤
          quadRowNorm τ * (L : ℝ) * Dk * h ^ 2 := by
        rw [abs_mul, abs_of_pos hh.1]
        have hsum_lip : |∑ j : Fin (M + 1), quadMatrix τ m j *
            (growthRate f (y (tn + h * τ j)) i -
              growthRate f (spidecStage f τ h k (y tn) j) i)| ≤
            quadRowNorm τ * ((L : ℝ) * (Dk * h ^ 2)) := by
          calc |∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)|
              ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  |growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * ((L : ℝ) * (Dk * h ^ 2)) := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact (hstage_lip tn htn_mem h hh htn0 htnh j i).trans
                  (mul_le_mul_of_nonneg_left (ih_bd h hh tn htn0 htnh j) (NNReal.coe_nonneg L))
            _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * ((L : ℝ) * (Dk * h ^ 2)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ quadRowNorm τ * ((L : ℝ) * (Dk * h ^ 2)) :=
                mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m)
                  (mul_nonneg (NNReal.coe_nonneg L) (mul_nonneg hDk (sq_nonneg h)))
        calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
                (growthRate f (y (tn + h * τ j)) i -
                  growthRate f (spidecStage f τ h k (y tn) j) i)|
            ≤ h * (quadRowNorm τ * ((L : ℝ) * (Dk * h ^ 2))) :=
              mul_le_mul_of_nonneg_left hsum_lip hh.1.le
          _ ≤ 1 * (quadRowNorm τ * ((L : ℝ) * (Dk * h ^ 2))) :=
              mul_le_mul_of_nonneg_right hh_le1
                (mul_nonneg hQ_nn (mul_nonneg (NNReal.coe_nonneg L) (mul_nonneg hDk (sq_nonneg h))))
          _ = quadRowNorm τ * (L : ℝ) * Dk * h ^ 2 := by ring
      have hsplit_tot : (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i =
          ((∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i) +
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            (growthRate f (y (tn + h * τ j)) i -
              growthRate f (spidecStage f τ h k (y tn) j) i) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have h_tot : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i| ≤
          ((1 + quadRowNorm τ) * D_comp + quadRowNorm τ * (L : ℝ) * Dk) * h ^ 2 := by
        rw [hsplit_tot]
        calc |_ + _|
            ≤ |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                  h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                    growthRate f (y (tn + h * τ j)) i| +
                |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)| := abs_add_le _ _
          _ ≤ (1 + quadRowNorm τ) * D_comp * h ^ 2 +
                quadRowNorm τ * (L : ℝ) * Dk * h ^ 2 := add_le_add hq_err h_lip_err
          _ = ((1 + quadRowNorm τ) * D_comp + quadRowNorm τ * (L : ℝ) * Dk) * h ^ 2 := by ring
      calc |y tn i * (Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
              Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                growthRate f (spidecStage f τ h k (y tn) j) i))|
          = |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
              Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                growthRate f (spidecStage f τ h k (y tn) j) i)| := abs_mul _ _
        _ ≤ β * (E_bd * (((1 + quadRowNorm τ) * D_comp +
              quadRowNorm τ * (L : ℝ) * Dk) * h ^ 2)) :=
            mul_le_mul (hy_le_β tn htn_mem i)
              (hexp.trans (mul_le_mul_of_nonneg_left h_tot hE_pos.le))
              (abs_nonneg _) hβ_nonneg
        _ = β * E_bd * ((1 + quadRowNorm τ) * D_comp +
              quadRowNorm τ * (L : ℝ) * Dk) * h ^ 2 := by ring
  exact (norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hcomp).trans_eq (by ring)

private lemma exists_box_stage_containment_and_c1_local_error {N M : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ δ₁ > 0, ∃ δ > 0, ∃ h₁ > 0,
      safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁) ⊆
        safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ∧
      safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ⊆ interior Ω ∧
      safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ⊆ strictPosOrthant N ∧
      (∀ z ∈ safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁),
        ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ, ∀ m : Fin (M + 1),
          spidecStage f τ h k z m ∈ safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ)) ∧
      (∀ k : ℕ, ∃ D_k ≥ 0, ∀ h ∈ Set.Ioc 0 h₁, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
        ∀ m : Fin (M + 1), ‖localStageError f τ h y tn k m‖ ≤ D_k * h ^ 2) := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  obtain ⟨δ, hδ_pos, hδ_half, hK₂_sub⟩ :=
    exists_safety_coordBox_pair hT.le hy_cont hy_pos hBox_sub
  let δ₁ : ℝ := δ / 2
  have hδ₁_eq : δ₁ = δ / 2 := rfl
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  let α : ℝ := trajMin y T
  let β : ℝ := trajMax y T
  have hα_eq : α = trajMin y T := rfl
  have hβ_eq : β = trajMax y T := rfl
  have hα : 0 < α := trajMin_pos hT.le hy_cont hy_pos
  have hαβ : α ≤ β := trajMin_le_trajMax hT.le hy_cont
  have hβ : 0 < β := hα.trans_le hαβ
  have hαδ_pos : 0 < α - δ := by rw [hα_eq]; linarith
  have hαδ₁_pos : 0 < α - δ₁ := by rw [hδ₁_eq]; linarith
  let K₁ : Set (EuclideanSpace ℝ (Fin N)) := safetyCoordBox (α - δ₁) (β + δ₁)
  let K₂ : Set (EuclideanSpace ℝ (Fin N)) := safetyCoordBox (α - δ) (β + δ)
  have hK₁_sub_K₂ : K₁ ⊆ K₂ := fun _ hz i ↦ by
    have h1 := (hz i).1
    have h2 := (hz i).2
    rw [hδ₁_eq] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hK₂_orth : K₂ ⊆ strictPosOrthant N := fun _ hz ↦
    mem_strictPosOrthant_iff.mpr fun i ↦ hαδ_pos.trans_le (hz i).1
  have hK₂_cpt : IsCompact K₂ := isCompact_safetyCoordBox (α - δ) (β + δ)
  have hf_at_K₂ : ∀ x ∈ K₂, ContDiffAt ℝ 1 f x := fun x hx ↦
    hf1.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds (hK₂_sub hx)) interior_subset)
  obtain ⟨Φ, hΦ_nonneg, L, hΦ_bd, hLip⟩ :=
    exists_compact_growthRate_bounds hK₂_cpt hK₂_orth hf_at_K₂
  have hCQ : 1 ≤ quadRowNorm τ := one_le_quadRowNorm hτ
  let M_log : ℝ := min (Real.log ((α - δ₁) / (α - δ))) (Real.log ((β + δ) / (β + δ₁)))
  have hM_log_pos : 0 < M_log := by
    refine lt_min (Real.log_pos ?_) (Real.log_pos ?_)
    · rw [one_lt_div hαδ_pos, hδ₁_eq]; linarith
    · rw [one_lt_div (by positivity), hδ₁_eq]; linarith
  let h₁ : ℝ := min (M_log / (quadRowNorm τ * (Φ + 1))) 1
  have hh₁_pos : 0 < h₁ := lt_min (by positivity) zero_lt_one
  have hh₁_le1 : h₁ ≤ 1 := min_le_right _ _
  have hstage_mem : ∀ z ∈ K₁, ∀ h ∈ Set.Ioc 0 h₁, ∀ k : ℕ, ∀ m : Fin (M + 1),
      spidecStage f τ h k z m ∈ K₂ := by
    intro z hz h hh k
    have hh_pos : 0 < h := hh.1
    have hh_le_log : h ≤ M_log / (quadRowNorm τ * (Φ + 1)) := hh.2.trans (min_le_left _ _)
    have h_coord_box : ∀ {g : Fin N → ℝ},
        (∀ i, |g i| ≤ M_log) →
        ∀ m_vec : EuclideanSpace ℝ (Fin N), (∀ i, m_vec i = z i * Real.exp (g i)) →
          m_vec ∈ K₂ := by
      intro g hg m_vec hm_eq i
      rw [hm_eq i]
      rcases hz i with ⟨hz_lo, hz_hi⟩
      have hexp_upper : Real.exp (g i) ≤ (β + δ) / (β + δ₁) := by
        have h1 : g i ≤ Real.log ((β + δ) / (β + δ₁)) :=
          (le_abs_self _).trans ((hg i).trans (min_le_right _ _))
        calc Real.exp (g i) ≤ Real.exp (Real.log ((β + δ) / (β + δ₁))) := Real.exp_le_exp.mpr h1
          _ = (β + δ) / (β + δ₁) := Real.exp_log (by positivity)
      have hexp_lower : (α - δ) / (α - δ₁) ≤ Real.exp (g i) := by
        have h1 : -Real.log ((α - δ₁) / (α - δ)) ≤ g i := by
          have h2 : |g i| ≤ Real.log ((α - δ₁) / (α - δ)) := (hg i).trans (min_le_left _ _)
          linarith [neg_abs_le (g i)]
        have hdiv : (α - δ) / (α - δ₁) = ((α - δ₁) / (α - δ))⁻¹ := by
          field_simp [hαδ₁_pos.ne', hαδ_pos.ne']
        calc (α - δ) / (α - δ₁)
            = ((α - δ₁) / (α - δ))⁻¹ := hdiv
          _ = (Real.exp (Real.log ((α - δ₁) / (α - δ))))⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = Real.exp (-Real.log ((α - δ₁) / (α - δ))) := (Real.exp_neg _).symm
          _ ≤ Real.exp (g i) := Real.exp_le_exp.mpr h1
      constructor
      · calc α - δ = (α - δ₁) * ((α - δ) / (α - δ₁)) :=
            (mul_div_cancel₀ (α - δ) hαδ₁_pos.ne').symm
          _ ≤ z i * Real.exp (g i) :=
            mul_le_mul hz_lo hexp_lower (by positivity) (hαδ₁_pos.le.trans hz_lo)
      · calc z i * Real.exp (g i)
            ≤ (β + δ₁) * ((β + δ) / (β + δ₁)) :=
              mul_le_mul hz_hi hexp_upper (Real.exp_pos _).le (by positivity)
          _ = β + δ := mul_div_cancel₀ (β + δ) (by positivity)
    have hM_prod : h * quadRowNorm τ * Φ ≤ M_log := by
      have h1 : h * (quadRowNorm τ * (Φ + 1)) ≤ M_log :=
        (mul_le_mul_of_nonneg_right hh_le_log (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))
      calc h * quadRowNorm τ * Φ = h * (quadRowNorm τ * Φ) := mul_assoc _ _ _
        _ ≤ h * (quadRowNorm τ * (Φ + 1)) := by gcongr; linarith
        _ ≤ M_log := h1
    induction k with
    | zero =>
      intro m
      refine h_coord_box (g := fun i ↦ h * τ m * growthRate f z i) (fun i ↦ ?_) _
        (fun i ↦ by rw [spidecStage_zero, spidecPredictor_apply])
      have hτm : |τ m| ≤ 1 := abs_le.mpr ⟨by linarith [(hτ.mem_Icc m).1], (hτ.mem_Icc m).2⟩
      rw [abs_mul, abs_mul, abs_of_pos hh_pos]
      calc h * |τ m| * |growthRate f z i|
          ≤ h * quadRowNorm τ * Φ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hτm.trans hCQ) hh_pos.le)
              (hΦ_bd z (hK₁_sub_K₂ hz) i) (abs_nonneg _) (by positivity)
        _ ≤ M_log := hM_prod
    | succ k ih =>
      intro m
      refine h_coord_box (g := fun i ↦
        h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (spidecStage f τ h k z j) i)
        (fun i ↦ ?_) _ (fun i ↦ by rw [spidecStage_succ, spidecSweepStep_apply])
      rw [abs_mul, abs_of_pos hh_pos]
      have hsum_le : |∑ j : Fin (M + 1), quadMatrix τ m j *
          growthRate f (spidecStage f τ h k z j) i| ≤ quadRowNorm τ * Φ := by
        calc |∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (spidecStage f τ h k z j) i|
            ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j * growthRate f (spidecStage f τ h k z j) i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| * |growthRate f (spidecStage f τ h k z j) i| :=
              by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * Φ :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hΦ_bd _ (ih j) i) (abs_nonneg _)
          _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * Φ := (Finset.sum_mul _ _ _).symm
          _ ≤ quadRowNorm τ * Φ :=
              mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) hΦ_nonneg
      calc h * |∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (spidecStage f τ h k z j) i|
          ≤ h * (quadRowNorm τ * Φ) := mul_le_mul_of_nonneg_left hsum_le hh_pos.le
        _ ≤ M_log := by simpa [mul_assoc] using hM_prod
  have hy_mem_Ω : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω := fun t ht ↦
    interior_subset (hBox_sub (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos ht))
  have hy_mem_K₁ : ∀ t ∈ Set.Icc 0 T, y t ∈ K₁ := fun t ht i ↦ by
    rcases mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos ht) i with
      ⟨h1, h2⟩
    exact ⟨by rw [hα_eq]; linarith, by rw [hβ_eq]; linarith⟩
  have hgr_cd : ∀ i : Fin N, ContDiffOn ℝ (1 : ℕ) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
    fun i ↦ contDiffOn_growthRate_comp (q := 1) hT hy_ode hy_mem_Ω hΩ_sub (by simpa using hf1) i
  have hgr_cont : ∀ i : Fin N, ContinuousOn (fun s ↦ growthRate f (y s) i) (Set.Icc 0 T) :=
    fun i ↦ (hgr_cd i).continuousOn
  have hdi : ∀ i : Fin N, ∃ D_i : ℝ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) t| ≤ D_i := fun i ↦ by
    have hcont : ContinuousOn
        (derivWithin (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T)) (Set.Icc 0 T) :=
      (hgr_cd i).continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hcont
  choose D_i hD_i using hdi
  let D_comp : ℝ := ∑ i : Fin N, max (D_i i) 0
  have hD_comp_nonneg : 0 ≤ D_comp := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hD_comp_bound : ∀ i : Fin N, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |growthRate f (y s) i - growthRate f (y t) i| ≤ D_comp * |s - t| := fun i s hs t ht ↦ by
    have hdiff : DifferentiableOn ℝ (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
      (hgr_cd i).differentiableOn (by simp)
    have hbound : ∀ u ∈ Set.Icc 0 T,
        ‖derivWithin (fun v ↦ growthRate f (y v) i) (Set.Icc 0 T) u‖ ≤ D_comp := fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact (hD_i i u hu).trans ((le_max_left (D_i i) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (D_i j) 0) (Finset.mem_univ i)))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 T).norm_image_sub_le_of_norm_derivWithin_le hdiff hbound ht hs
  have hβ_nonneg : 0 ≤ β := hα.le.trans hαβ
  let E_bd : ℝ := Real.exp (h₁ * quadRowNorm τ * Φ)
  have hE_bd_pos : 0 < E_bd := Real.exp_pos _
  have hf_comp_cont : ContinuousOn (fun s ↦ f (y s)) (Set.Icc 0 T) :=
    hf1.continuousOn.comp hy_cont hy_mem_Ω
  have hvolterra : ∀ {h tn : ℝ}, 0 < h → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      y (tn + h * τ m) i =
        y tn i * Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) := by
    intro h tn _ htn0 htnh m i
    have hτm := hτ.mem_Icc m
    exact odeSolution_eq_volterra_exp hy_ode hf_comp_cont hy_pos
      ⟨htn0, by linarith [hT.le]⟩ ⟨by nlinarith [hτm.1], by nlinarith [hτm.2]⟩
      (by nlinarith [hτm.1]) i
  have hint_abs_le : ∀ {h tn : ℝ}, h ∈ Set.Ioc 0 h₁ → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ := by
    intro h tn hh htn0 htnh m i
    have hτm := hτ.mem_Icc m
    have hle : tn ≤ tn + h * τ m := by nlinarith [hh.1, hτm.1]
    have hbound_s : ∀ s ∈ Set.uIoc tn (tn + h * τ m), ‖growthRate f (y s) i‖ ≤ Φ := fun s hs ↦ by
      rw [Set.uIoc_of_le hle] at hs
      rw [Real.norm_eq_abs]
      have hs_mem : s ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by nlinarith [hs.2, hτm.2, hh.1]⟩
      exact hΦ_bd (y s) (hK₁_sub_K₂ (hy_mem_K₁ s hs_mem)) i
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hh.1.le hτm.1)] at hnorm
    calc |∫ s in tn..(tn + h * τ m), growthRate f (y s) i|
        ≤ Φ * (h * τ m) := hnorm
      _ ≤ Φ * (h₁ * quadRowNorm τ) := by
          refine mul_le_mul_of_nonneg_left ?_ hΦ_nonneg
          calc h * τ m ≤ h₁ * 1 := mul_le_mul hh.2 hτm.2 hτm.1 hh₁_pos.le
            _ ≤ h₁ * quadRowNorm τ := mul_le_mul_of_nonneg_left hCQ hh₁_pos.le
      _ = h₁ * quadRowNorm τ * Φ := by ring
  have hexp_bd : ∀ {a b : ℝ}, |a| ≤ h₁ * quadRowNorm τ * Φ → |b| ≤ h₁ * quadRowNorm τ * Φ →
      |Real.exp a - Real.exp b| ≤ E_bd * |a - b| := fun ha hb ↦
    abs_exp_sub_exp_le ha hb
  have hy_le_β : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, |y t i| ≤ β := fun t ht i ↦ by
    rw [abs_of_pos (mem_strictPosOrthant_iff.mp (hy_pos t ht) i), hβ_eq]
    exact ((mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos ht)) i).2
  have hΦ_y : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, |growthRate f (y t) i| ≤ Φ := fun t ht i ↦
    hΦ_bd (y t) (hK₁_sub_K₂ (hy_mem_K₁ t ht)) i
  have hlocal : ∀ k : ℕ, ∃ D_k ≥ 0, ∀ h ∈ Set.Ioc 0 h₁, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
      ∀ m : Fin (M + 1), ‖localStageError f τ h y tn k m‖ ≤ D_k * h ^ 2 := by
    intro k
    induction k with
    | zero =>
      exact ⟨Real.sqrt N * (β * E_bd * D_comp), by positivity,
        localStageError_zero_c1_bound hτ hD_comp_nonneg hβ_nonneg hh₁_pos hE_bd_pos
          hgr_cont hy_le_β hΦ_y hD_comp_bound hvolterra hint_abs_le hexp_bd⟩
    | succ k ih =>
      rcases ih with ⟨Dk, hDk, ih_bd⟩
      refine ⟨Real.sqrt N *
          (β * E_bd * ((1 + quadRowNorm τ) * D_comp + quadRowNorm τ * (L : ℝ) * Dk)),
        by positivity, ?_⟩
      refine localStageError_succ_c1_bound hτ hΦ_nonneg hD_comp_nonneg hβ_nonneg hh₁_pos hh₁_le1
        hE_bd_pos hDk hgr_cont hy_le_β hD_comp_bound hvolterra hint_abs_le hexp_bd
        (fun tn htn h hh j i ↦ hΦ_bd _ (hstage_mem (y tn) (hy_mem_K₁ tn htn) h hh k j) i)
        (fun tn htn h hh htn0 htnh j i ↦ ?_) ih_bd
      have hτj := hτ.mem_Icc j
      have htj : tn + h * τ j ∈ Set.Icc 0 T :=
        ⟨by nlinarith [hτj.1, hh.1], by nlinarith [hτj.2, hh.1]⟩
      have hLip_j := (hLip i).dist_le_mul (y (tn + h * τ j))
        (hK₁_sub_K₂ (hy_mem_K₁ _ htj)) (spidecStage f τ h k (y tn) j)
        (hstage_mem (y tn) (hy_mem_K₁ tn htn) h hh k j)
      rw [Real.dist_eq, dist_eq_norm, ← localStageError_def] at hLip_j
      exact hLip_j
  exact ⟨δ₁, hδ₁_pos, δ, hδ_pos, h₁, hh₁_pos, hK₁_sub_K₂, hK₂_sub, hK₂_orth, hstage_mem, hlocal⟩

private lemma spidec_invariant_set_pos {N M : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ)
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ δ₁ > 0, ∃ δ > 0, ∃ hStar > 0, ∃ C_lip > 0,
      safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁) ⊆
        safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ∧
      safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ⊆ interior Ω ∧
      safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) ⊆ strictPosOrthant N ∧
      (∀ h ∈ Set.Ioc 0 hStar,
        ∀ x ∈ safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁),
        ∀ z ∈ safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁),
          ‖spidecStep f τ h Nk x - spidecStep f τ h Nk z‖ ≤ (1 + C_lip * h) * ‖x - z‖) ∧
      ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
        spidecTrajectory f τ h Nk (y 0) n ∈
          safetyCoordBox (N := N) (trajMin y T - δ₁) (trajMax y T + δ₁) ∧
        ∀ k : ℕ, ∀ m : Fin (M + 1),
          spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m ∈
            safetyCoordBox (N := N) (trajMin y T - δ) (trajMax y T + δ) := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  obtain ⟨δ₁, hδ₁_pos, δ, hδ_pos, h₁, hh₁_pos, hK₁_sub_K₂, hK₂_sub, hK₂_orth, hstage_mem, hlocal⟩ :=
    exists_box_stage_containment_and_c1_local_error hT hy_ode hy_pos hτ hΩ_sub hBox_sub hf1
  let K₁ : Set (EuclideanSpace ℝ (Fin N)) := safetyCoordBox (trajMin y T - δ₁) (trajMax y T + δ₁)
  let K₂ : Set (EuclideanSpace ℝ (Fin N)) := safetyCoordBox (trajMin y T - δ) (trajMax y T + δ)
  have hK₂_cpt : IsCompact K₂ := isCompact_safetyCoordBox _ _
  have hf_at_K₂ : ∀ x ∈ K₂, ContDiffAt ℝ 1 f x := fun x hx ↦
    hf1.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds (hK₂_sub hx)) interior_subset)
  obtain ⟨C_raw, _, hstep_lip⟩ :=
    exists_lipschitz_one_add_spidecStep hτ hK₂_cpt hK₂_orth hf_at_K₂ hh₁_pos Nk
  let C_lip : ℝ := max C_raw 1
  have hC_lip_pos : 0 < C_lip := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨D_Nk, hD_Nk, hloc_Nk⟩ := hlocal Nk
  let B_err : ℝ := ((Real.exp (C_lip * T) - 1) / C_lip) * D_Nk + 1
  have hB_err_pos : 0 < B_err := by
    have hexp_ge : 1 ≤ Real.exp (C_lip * T) := Real.one_le_exp (by positivity)
    positivity
  let hStar : ℝ := min h₁ (δ₁ / (2 * B_err))
  have hhStar_pos : 0 < hStar := lt_min hh₁_pos (by positivity)
  have hτM : τ (Fin.last M) = 1 := (isSPIDeCNodes_iff.mp hτ).2.2
  have hy_K₁ : ∀ t ∈ Set.Icc 0 T, y t ∈ K₁ := fun t ht i ↦ by
    rcases mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos ht) i with
      ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hstep_lip_K₁ : ∀ h ∈ Set.Ioc 0 hStar, ∀ x ∈ K₁, ∀ z ∈ K₁,
      ‖spidecStep f τ h Nk x - spidecStep f τ h Nk z‖ ≤ (1 + C_lip * h) * ‖x - z‖ := by
    intro h hh x hx z hz
    have hh1 : h ∈ Set.Ioc 0 h₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    have h1 := hstep_lip h ⟨hh1.1.le, hh1.2⟩ x (hK₁_sub_K₂ hx) z (hK₁_sub_K₂ hz)
      fun j _ m ↦ ⟨hstage_mem x hx h hh1 j m, hstage_mem z hz h hh1 j m⟩
    have hC_le : C_raw ≤ C_lip := le_max_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hh.1.le]) (norm_nonneg _))
  have hcoupled : ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
      spidecTrajectory f τ h Nk (y 0) n ∈ K₁ ∧
      ‖globalGridError f τ h Nk y n‖ ≤
        (∑ j ∈ Finset.range n, (1 + C_lip * h) ^ j) * (D_Nk * h ^ 2) := by
    intro h hh n
    have hh1 : h ∈ Set.Ioc 0 h₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    have hh_B : h ≤ δ₁ / (2 * B_err) := hh.2.trans (min_le_right _ _)
    induction n with
    | zero =>
      intro _
      refine ⟨?_, by simp⟩
      rw [spidecTrajectory_zero]
      exact hy_K₁ 0 ⟨le_rfl, hT.le⟩
    | succ n ih =>
      intro hnh_succ
      have hnh : (n : ℝ) * h ≤ T := by
        have hle : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by
          push_cast
          nlinarith [hh.1.le]
        exact hle.trans hnh_succ
      rcases ih hnh with ⟨hy_n_K₁, herr_n⟩
      have hsplit : globalGridError f τ h Nk y (n + 1) =
          localTruncationError f τ h Nk y ((n : ℝ) * h) +
          (spidecStep f τ h Nk (y ((n : ℝ) * h)) -
            spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) n)) := by
        have ht : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
        rw [globalGridError_def, localTruncationError_def, spidecTrajectory_succ, ht]
        abel
      have hloc_bd : ‖localTruncationError f τ h Nk y ((n : ℝ) * h)‖ ≤ D_Nk * h ^ 2 := by
        rw [localTruncationError_eq_localStageError_last f hτM h Nk y ((n : ℝ) * h)]
        exact hloc_Nk h hh1 ((n : ℝ) * h) (mul_nonneg (Nat.cast_nonneg n) hh.1.le)
          (by push_cast at hnh_succ; linarith) (Fin.last M)
      have hlip_bd : ‖spidecStep f τ h Nk (y ((n : ℝ) * h)) -
          spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) n)‖ ≤
          (1 + C_lip * h) * ‖globalGridError f τ h Nk y n‖ := by
        have hyn_ex : y ((n : ℝ) * h) ∈ K₁ :=
          hy_K₁ ((n : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh.1.le, hnh⟩
        simpa only [← globalGridError_def] using
          hstep_lip_K₁ h hh (y ((n : ℝ) * h)) hyn_ex (spidecTrajectory f τ h Nk (y 0) n) hy_n_K₁
      have herr_succ : ‖globalGridError f τ h Nk y (n + 1)‖ ≤
          (∑ j ∈ Finset.range (n + 1), (1 + C_lip * h) ^ j) * (D_Nk * h ^ 2) := by
        calc ‖globalGridError f τ h Nk y (n + 1)‖
            ≤ ‖localTruncationError f τ h Nk y ((n : ℝ) * h)‖ +
                ‖spidecStep f τ h Nk (y ((n : ℝ) * h)) -
                  spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) n)‖ := by
              rw [hsplit]
              exact norm_add_le _ _
          _ ≤ D_Nk * h ^ 2 + (1 + C_lip * h) * ‖globalGridError f τ h Nk y n‖ :=
              add_le_add hloc_bd hlip_bd
          _ ≤ D_Nk * h ^ 2 + (1 + C_lip * h) *
                ((∑ j ∈ Finset.range n, (1 + C_lip * h) ^ j) * (D_Nk * h ^ 2)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_n
                (add_nonneg zero_le_one (mul_nonneg hC_lip_pos.le hh.1.le)))
          _ = (1 + (1 + C_lip * h) * ∑ j ∈ Finset.range n, (1 + C_lip * h) ^ j) *
                (D_Nk * h ^ 2) := by ring
          _ = (∑ j ∈ Finset.range (n + 1), (1 + C_lip * h) ^ j) * (D_Nk * h ^ 2) := by
              congr 1
              rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
              simp only [pow_succ']
      have hgron : (∑ j ∈ Finset.range (n + 1), (1 + C_lip * h) ^ j) * ((D_Nk * h) * h) ≤
          ((Real.exp (C_lip * T) - 1) / C_lip) * (D_Nk * h) :=
        geom_sum_le_exp_div hC_lip_pos hh.1 (mul_nonneg hD_Nk hh.1.le) hnh_succ
      have herr_le_half : ‖globalGridError f τ h Nk y (n + 1)‖ ≤ δ₁ := by
        have hpow : D_Nk * h ^ 2 = (D_Nk * h) * h := by ring
        have hB_le : ((Real.exp (C_lip * T) - 1) / C_lip) * D_Nk ≤ B_err := by
          dsimp only [B_err]; linarith
        calc ‖globalGridError f τ h Nk y (n + 1)‖
            ≤ ((Real.exp (C_lip * T) - 1) / C_lip) * (D_Nk * h) := by
              rw [hpow] at herr_succ
              exact herr_succ.trans hgron
          _ = (((Real.exp (C_lip * T) - 1) / C_lip) * D_Nk) * h := by ring
          _ ≤ B_err * h := mul_le_mul_of_nonneg_right hB_le hh.1.le
          _ ≤ B_err * (δ₁ / (2 * B_err)) := mul_le_mul_of_nonneg_left hh_B hB_err_pos.le
          _ = δ₁ / 2 := by field_simp [hB_err_pos.ne']
          _ ≤ δ₁ := by linarith
      refine ⟨fun i ↦ ?_, herr_succ⟩
      have hsucc_mem : ((n + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hh.1.le, hnh_succ⟩
      rcases mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos hsucc_mem) i with
        ⟨hy_lo, hy_hi⟩
      have hcoord_err : |y (((n + 1 : ℕ) : ℝ) * h) i -
          spidecTrajectory f τ h Nk (y 0) (n + 1) i| ≤ δ₁ := by
        have hle := (PiLp.norm_apply_le (globalGridError f τ h Nk y (n + 1)) i).trans herr_le_half
        rw [Real.norm_eq_abs, globalGridError_def, PiLp.sub_apply] at hle
        exact hle
      rcases abs_sub_le_iff.mp hcoord_err with ⟨h_up, h_lo⟩
      exact ⟨by linarith, by linarith⟩
  refine ⟨δ₁, hδ₁_pos, δ, hδ_pos, hStar, hhStar_pos, C_lip, hC_lip_pos,
    hK₁_sub_K₂, hK₂_sub, hK₂_orth, hstep_lip_K₁, fun h hh n hnh ↦ ?_⟩
  have hn_mem := (hcoupled h hh n hnh).1
  have hh1 : h ∈ Set.Ioc 0 h₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  exact ⟨hn_mem, fun k m ↦ hstage_mem _ hn_mem h hh1 k m⟩

/-! ### Sharp `C¹(Ω)` Invariant-Set Theorems -/

/-- **Repaired Invariant-Set Lemma**: under
`ContDiffOn ℝ 1 f Ω` on a compact subset `Ω ⊆ strictPosOrthant N` enclosing
`trajCoordBox y T ⊆ interior Ω`, there exists `hStar > 0` such that for all `h ∈ (0, hStar]` and
all `n : ℕ` with `(n : ℝ) * h ≤ T`, the SPIDeC grid iterate and all intermediate stages across every
sweep `k : ℕ` remain inside `Ω`. -/
theorem spidec_invariant_set_of_contDiffOn {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ)
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (_ : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ hStar > 0, ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
      spidecTrajectory f τ h Nk (y 0) n ∈ Ω ∧
        ∀ k : ℕ, ∀ m : Fin (M + 1),
          spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m ∈ Ω := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, fun h _ n _ ↦ ?_⟩
    have hbox : ∀ z : EuclideanSpace ℝ (Fin 0), z ∈ Ω := fun z ↦ by
      have hy0 : y 0 ∈ trajCoordBox y T := mem_trajCoordBox_iff.mpr fun i ↦ Fin.elim0 i
      exact interior_subset (Subsingleton.elim z (y 0) ▸ hBox_sub hy0)
    exact ⟨hbox _, fun k m ↦ hbox _⟩
  · let _ : NeZero N := ⟨hN.ne'⟩
    obtain ⟨_, _, _, _, hStar, hhStar, _, _, hK₁_sub_K₂, hK₂_sub, _, _, hinv⟩ :=
      spidec_invariant_set_pos Nk hT hy_ode hy_pos hτ hΩ_sub hBox_sub hf1
    refine ⟨hStar, hhStar, fun h hh n hnh ↦ ?_⟩
    rcases hinv h hh n hnh with ⟨hn_mem, hst_mem⟩
    exact ⟨interior_subset (hK₂_sub (hK₁_sub_K₂ hn_mem)),
      fun k m ↦ interior_subset (hK₂_sub (hst_mem k m))⟩

/-- Uniform-grid `h = T / N_t` invariant-set theorem under `ContDiffOn ℝ 1 f Ω`. -/
theorem spidec_invariant_set_grid_of_contDiffOn {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ)
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ Nt : ℕ, N₀ ≤ Nt → ∀ n ≤ Nt,
      spidecTrajectory f τ (T / Nt) Nk (y 0) n ∈ Ω ∧
        ∀ k ≤ Nk, ∀ m : Fin (M + 1),
          spidecStage f τ (T / Nt) k (spidecTrajectory f τ (T / Nt) Nk (y 0) n) m ∈ Ω := by
  obtain ⟨hStar, hhStar, hinv⟩ :=
    spidec_invariant_set_of_contDiffOn Nk hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf1
  let N₀ : ℕ := Nat.floor (T / hStar) + 1
  refine ⟨N₀, Nat.succ_pos _, fun Nt hNt n hn ↦ ?_⟩
  have hNt_pos : (0 : ℝ) < Nt := by
    have : (0 : ℝ) < N₀ := by positivity
    exact this.trans_le (by exact_mod_cast hNt)
  have hNt_gt : T / hStar < (Nt : ℝ) := by
    have h1 : T / hStar < ((N₀ : ℕ) : ℝ) := by
      simpa [N₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T / hStar)
    exact h1.trans_le (by exact_mod_cast hNt)
  have hh_mem : T / (Nt : ℝ) ∈ Set.Ioc 0 hStar := by
    refine ⟨div_pos hT hNt_pos, ?_⟩
    rw [div_le_iff₀ hNt_pos]
    exact ((div_lt_iff₀' hhStar).mp hNt_gt).le
  have hnh : (n : ℝ) * (T / (Nt : ℝ)) ≤ T := by
    have hn_le : (n : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hn
    calc (n : ℝ) * (T / (Nt : ℝ))
        ≤ (Nt : ℝ) * (T / (Nt : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le (div_nonneg hT.le hNt_pos.le)
      _ = T := mul_div_cancel₀ T hNt_pos.ne'
  rcases hinv (T / (Nt : ℝ)) hh_mem n hnh with ⟨hn_mem, hst_mem⟩
  exact ⟨hn_mem, fun k _ m ↦ hst_mem k m⟩

/-- Uniform-grid `h = T / N_t` invariant-set theorem under standing Assumption
`\ref{ass:Positivity}` (`IsPositiveInvariant f T`) and `ContDiffOn ℝ 1 f Ω`. -/
theorem spidec_invariant_set_grid_of_isPositiveInvariant {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (Nk : ℕ)
    (hT : 0 < T) (hInv : IsPositiveInvariant f T)
    (hy_ode : IsODESolutionOn f y T) (hy₀ : y 0 ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ Nt : ℕ, N₀ ≤ Nt → ∀ n ≤ Nt,
      spidecTrajectory f τ (T / Nt) Nk (y 0) n ∈ Ω ∧
        ∀ k ≤ Nk, ∀ m : Fin (M + 1),
          spidecStage f τ (T / Nt) k (spidecTrajectory f τ (T / Nt) Nk (y 0) n) m ∈ Ω :=
  spidec_invariant_set_grid_of_contDiffOn Nk hT hy_ode
    ((isPositiveInvariant_def f T).mp hInv (y 0) hy₀ y rfl hy_ode)
    hτ hΩ_cpt hΩ_sub hBox_sub hf1

/-! ### High-Order Global Convergence -/

/-- **SPIDeC Global Convergence**: under `ContDiffOn ℝ q f Ω`
with `q = max (M + 1) (N_k + 1)` on a compact set `Ω ⊆ strictPosOrthant N` enclosing
`trajCoordBox y T ⊆ interior Ω`, the SPIDeC global grid error satisfies
`‖globalGridError f τ h N_k y n‖ ≤ C * h ^ min (M + 1) (N_k + 1)` uniformly for all
`h ∈ (0, hStar]` and all `n : ℕ` with `(n : ℝ) * h ≤ T`. -/
theorem spidec_convergence {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ hStar > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖globalGridError f τ h Nk y n‖ ≤ C * h ^ (min (M + 1) (Nk + 1)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun h _ n _ ↦ ?_⟩
    have h0 : globalGridError f τ h Nk y n = 0 := Subsingleton.elim _ _
    simp [h0]
  · let _ : NeZero N := ⟨hN.ne'⟩
    have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      hf_smooth.of_le (by exact_mod_cast (by omega : 1 ≤ max (M + 1) (Nk + 1)))
    obtain ⟨δ₁, _, _, _, hStar₁, hhStar₁, C_lip, hC_lip_pos,
        _, _, _, hstep_lip_K₁, hinv⟩ :=
      spidec_invariant_set_pos Nk hT hy_ode hy_pos hτ hΩ_sub hBox_sub hf1
    obtain ⟨h₀, hh₀_pos, C_cons, hC_cons, hcons⟩ :=
      spidec_consistency hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth
    let p : ℕ := min (M + 1) (Nk + 1)
    let hStar : ℝ := min hStar₁ h₀
    let C : ℝ := ((Real.exp (C_lip * T) - 1) / C_lip) * C_cons
    have hC_nonneg : 0 ≤ C := by
      have hexp_ge : 1 ≤ Real.exp (C_lip * T) := Real.one_le_exp (by positivity)
      positivity
    refine ⟨hStar, lt_min hhStar₁ hh₀_pos, C, hC_nonneg, fun h hh n hnh ↦ ?_⟩
    have hh1 : h ∈ Set.Ioc 0 hStar₁ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    have hh0 : h ∈ Set.Ioc 0 h₀ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    let e : ℕ → ℝ := fun k ↦ ‖globalGridError f τ h Nk y k‖
    have he0 : e 0 = 0 := by simp [e]
    have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ T →
        e (k + 1) ≤ (1 + C_lip * h) * e k + (C_cons * h ^ p) * h := by
      intro k hkh_succ
      have hkh : (k : ℝ) * h ≤ T := by
        have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
          push_cast
          nlinarith [hh.1.le]
        exact hle.trans hkh_succ
      have hsplit : globalGridError f τ h Nk y (k + 1) =
          localTruncationError f τ h Nk y ((k : ℝ) * h) +
          (spidecStep f τ h Nk (y ((k : ℝ) * h)) -
            spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) k)) := by
        have ht : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
        rw [globalGridError_def, localTruncationError_def, spidecTrajectory_succ, ht]
        abel
      have hloc_bd : ‖localTruncationError f τ h Nk y ((k : ℝ) * h)‖ ≤ (C_cons * h ^ p) * h := by
        have h1 := hcons h hh0 ((k : ℝ) * h) (mul_nonneg (Nat.cast_nonneg k) hh.1.le)
          (by push_cast at hkh_succ; linarith)
        rw [pow_succ, ← mul_assoc] at h1
        exact h1
      have hlip_bd : ‖spidecStep f τ h Nk (y ((k : ℝ) * h)) -
          spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) k)‖ ≤
          (1 + C_lip * h) * e k := by
        have hkh_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
          ⟨mul_nonneg (Nat.cast_nonneg k) hh.1.le, hkh⟩
        have hy_ex_K₁ : y ((k : ℝ) * h) ∈
            safetyCoordBox (trajMin y T - δ₁) (trajMax y T + δ₁) := fun i ↦ by
          rcases mem_trajCoordBox_iff.mp
            (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos hkh_mem) i with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        have hy_traj_K₁ := (hinv h hh1 k hkh).1
        simpa only [e, ← globalGridError_def] using
          hstep_lip_K₁ h hh1 (y ((k : ℝ) * h)) hy_ex_K₁
            (spidecTrajectory f τ h Nk (y 0) k) hy_traj_K₁
      calc e (k + 1)
          ≤ ‖localTruncationError f τ h Nk y ((k : ℝ) * h)‖ +
              ‖spidecStep f τ h Nk (y ((k : ℝ) * h)) -
                spidecStep f τ h Nk (spidecTrajectory f τ h Nk (y 0) k)‖ := by
            dsimp only [e]
            rw [hsplit]
            exact norm_add_le _ _
        _ ≤ (C_cons * h ^ p) * h + (1 + C_lip * h) * e k := add_le_add hloc_bd hlip_bd
        _ = (1 + C_lip * h) * e k + (C_cons * h ^ p) * h := add_comm _ _
    have hgron := discrete_gronwall_bound hC_lip_pos hh.1 he0 hrec n hnh
    have hexp_div := geom_sum_le_exp_div hC_lip_pos hh.1
      (mul_nonneg hC_cons (pow_nonneg hh.1.le p)) hnh
    exact (hgron.trans hexp_div).trans_eq (by dsimp only [C]; ring)

/-- Uniform-grid `h = T / N_t` global convergence theorem. -/
theorem spidec_convergence_grid {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ Nt : ℕ, N₀ ≤ Nt → ∀ n ≤ Nt,
      ‖globalGridError f τ (T / Nt) Nk y n‖ ≤ C * (T / Nt) ^ (min (M + 1) (Nk + 1)) := by
  obtain ⟨hStar, hhStar, C, hC, hconv⟩ :=
    spidec_convergence hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth
  let N₀ : ℕ := Nat.floor (T / hStar) + 1
  refine ⟨N₀, Nat.succ_pos _, C, hC, fun Nt hNt n hn ↦ ?_⟩
  have hNt_pos : (0 : ℝ) < Nt := by
    have : (0 : ℝ) < N₀ := by positivity
    exact this.trans_le (by exact_mod_cast hNt)
  have hNt_gt : T / hStar < (Nt : ℝ) := by
    have h1 : T / hStar < ((N₀ : ℕ) : ℝ) := by
      simpa [N₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T / hStar)
    exact h1.trans_le (by exact_mod_cast hNt)
  have hh_mem : T / (Nt : ℝ) ∈ Set.Ioc 0 hStar := by
    refine ⟨div_pos hT hNt_pos, ?_⟩
    rw [div_le_iff₀ hNt_pos]
    exact ((div_lt_iff₀' hhStar).mp hNt_gt).le
  have hnh : (n : ℝ) * (T / (Nt : ℝ)) ≤ T := by
    have hn_le : (n : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hn
    calc (n : ℝ) * (T / (Nt : ℝ))
        ≤ (Nt : ℝ) * (T / (Nt : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le (div_nonneg hT.le hNt_pos.le)
      _ = T := mul_div_cancel₀ T hNt_pos.ne'
  exact hconv (T / (Nt : ℝ)) hh_mem n hnh

/-- Global convergence under standing Assumption `\ref{ass:Positivity}`
(`IsPositiveInvariant f T`) and continuous step size `h ∈ (0, hStar]`. -/
theorem spidec_convergence_of_isPositiveInvariant {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hInv : IsPositiveInvariant f T)
    (hy_ode : IsODESolutionOn f y T) (hy₀ : y 0 ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ hStar > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 hStar, ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖globalGridError f τ h Nk y n‖ ≤ C * h ^ (min (M + 1) (Nk + 1)) :=
  spidec_convergence hT hy_ode ((isPositiveInvariant_def f T).mp hInv (y 0) hy₀ y rfl hy_ode)
    hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth

/-- Uniform-grid global convergence under standing Assumption `\ref{ass:Positivity}`
(`IsPositiveInvariant f T`, `Preprint.tex:725-732`). -/
theorem spidec_convergence_grid_of_isPositiveInvariant {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hInv : IsPositiveInvariant f T)
    (hy_ode : IsODESolutionOn f y T) (hy₀ : y 0 ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ C ≥ 0, ∀ Nt : ℕ, N₀ ≤ Nt → ∀ n ≤ Nt,
      ‖globalGridError f τ (T / Nt) Nk y n‖ ≤ C * (T / Nt) ^ (min (M + 1) (Nk + 1)) :=
  spidec_convergence_grid hT hy_ode ((isPositiveInvariant_def f T).mp hInv (y 0) hy₀ y rfl hy_ode)
    hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth

end Papers.arxiv_2606_29523
