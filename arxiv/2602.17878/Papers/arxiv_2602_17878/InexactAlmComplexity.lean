module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.InexactAlm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Total Complexity of Inexact Augmented Lagrangian Method (I-ALM)

Formalization of Theorem 2 (`\label{thm:al_baseline_complexity}`, `\eqref{cmplx:total_alm}`) and
Corollary 1 (`\label{cor:alm_complexity_pd}`, `\eqref{cmplx:alm_pd_total}`) for Algorithm 3
(I-ALM), proved under standard Lean axioms.

## Main declarations

- `almOuterBound`, `almOuterBound_def`, `exists_almPrefix_of_innerBound`.
- `inexactAlm_total_complexity_of_prefix`, `inexactAlm_total_complexity`.
- `inexactAlm_primal_complexity_of_prefix`, `inexactAlm_primal_complexity`.
- `exists_nontrivial_alm_complexity_witness`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsection 3.1, Subsection 5.2
(proof of Theorem 2),
and Appendix E.1 (proof of Corollary 1).

## Formalization Notes

- Minor constant refinement in the proof of `\label{cor:alm_complexity_pd}` (Appendix E.1):
  `abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol` at the
  terminating iterate `(x (k + 1), lam (k + 1))` bounds `|φ(x (k + 1)) - φ̂_*|` in terms of
  `‖lam (k + 1)‖ + D`, whereas the LOrA distance bound controls `‖lam k - lamStar‖` at the start
  of step `k`. Since `lam (k + 1) - lam k = ε'⁻¹ • (A (x (k + 1)) - b)` has norm at most
  `1 ≤ D` on the stopping step `k`, we obtain `‖lam (k + 1)‖ ≤ 2 * R_Λ + (1 + ζ) * D` and
  therefore `‖lam (k + 1)‖ + D ≤ 2 * R_Λ + (2 + ζ) * D` instead of the paper's
  `2 * R_Λ + (1 + ζ) * D`. Running Algorithm 3 with `ε' = ε / (2 * R_Λ + (2 + ζ) * D)` preserves
  the exact asymptotic bound `\eqref{cmplx:alm_pd_total}`.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Outer iteration bound and constructive I-ALM sequence -/

section AlmOuterBoundDefs

/-- Outer iteration bound `1 + ⌈4 * R_Λ ^ 2 + 8 / (1 - α)⌉₊` for Algorithm `\ref{alg:al}`
(`\label{thm:al_baseline_complexity}`, `\eqref{cmplx:outer_alm}`). -/
def almOuterBound (R_Λ α : ℝ) : ℕ := 1 + Nat.ceil (4 * R_Λ ^ 2 + 8 / (1 - α))

/-- Definitional formula for `almOuterBound`. -/
theorem almOuterBound_def (R_Λ α : ℝ) :
    almOuterBound R_Λ α = 1 + Nat.ceil (4 * R_Λ ^ 2 + 8 / (1 - α)) := by rfl

end AlmOuterBoundDefs

section AlmConstruction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def almSeq (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (f : E → ℝ) (L_f ρ ε₀ α ε σ D : ℝ) (x₀ : E) : ℕ → E × F
  | 0 => (x₀, 0)
  | k + 1 =>
      let prev := almSeq grad_f h A b f L_f ρ ε₀ α ε σ D x₀ k
      let ε_k := almTol ε₀ α ε σ ρ k
      let η_k := almStepSize L_f ρ A ε_k D
      let L := almSmoothLip L_f ρ A
      let μ := almSubMu ε_k D
      let j := almInnerBound L_f ρ D A ε_k
      let tx_k := acgTildeX (almSubSmooth f A b prev.1 prev.2 ρ ε_k D)
        (almSubGrad grad_f A b prev.1 prev.2 ρ ε_k D) h L μ prev.1 (j - 1)
      let x_next := TauCeti.proxGradStep
        (fun z : E ↦ grad_f z + A.adjoint prev.2 + ρ • A.adjoint (A z - b)) h η_k tx_k
      (x_next, prev.2 + ρ • (A x_next - b))

/-- Constructive realization of Algorithm `\ref{alg:al}`: starting from `x₀ ∈ dom h` and
`lam 0 = 0`, executing `almInnerBound L_f ρ D A (almTol ε₀ α ε σ ρ k)` ACG iterations at each
outer step `k` produces sequences `x`, `tx`, `lam` forming a valid `IsAlmPrefix` for every
horizon `K : ℕ`. -/
theorem exists_almPrefix_of_innerBound {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f ρ ε₀ α ε σ D : ℝ} {x₀ : E}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 < ρ)
    (hM_pos : 0 < almSmoothLip L_f ρ A) (hD_pos : 0 < D)
    (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hε₀ : 0 ≤ ε₀) (hα : 0 ≤ α) (hσ : 0 < σ) (hx₀ : h x₀ ≠ ⊤) :
    ∃ (x tx : ℕ → E) (lam : ℕ → F),
      x 0 = x₀ ∧ lam 0 = 0 ∧
      (∀ k : ℕ,
        let ε_k := almTol ε₀ α ε σ ρ k
        let L := almSmoothLip L_f ρ A
        let μ := almSubMu ε_k D
        let j := almInnerBound L_f ρ D A ε_k
        tx k = acgTildeX (almSubSmooth f A b (x k) (lam k) ρ ε_k D)
          (almSubGrad grad_f A b (x k) (lam k) ρ ε_k D) h L μ (x k) (j - 1) ∧
        IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k (tx k) (x (k + 1)) (lam k) (lam (k + 1))) ∧
      ∀ K : ℕ, IsAlmPrefix grad_f h A b L_f ρ ε₀ α ε σ D x tx lam K := by
  let seq := almSeq grad_f h A b f L_f ρ ε₀ α ε σ D x₀
  let x : ℕ → E := fun k ↦ (seq k).1
  let lam : ℕ → F := fun k ↦ (seq k).2
  let tx : ℕ → E := fun k ↦
    let ε_k := almTol ε₀ α ε σ ρ k
    acgTildeX (almSubSmooth f A b (x k) (lam k) ρ ε_k D)
      (almSubGrad grad_f A b (x k) (lam k) ρ ε_k D) h
      (almSmoothLip L_f ρ A) (almSubMu ε_k D) (x k) (almInnerBound L_f ρ D A ε_k - 1)
  have hx_dom : ∀ k : ℕ, h (x k) ≠ ⊤ := fun k ↦ by
    rcases k with _ | k
    · exact hx₀
    · dsimp only [x, seq, almSeq]
      exact TauCeti.apply_proxGradStep_ne_top _ hh.isProper hh.lowerSemicontinuous
        hh.convex_epigraph
        (almStepSize_pos hf_lip.nonneg hρ.le (almTol_pos hε₀ hα hσ hρ hε k) hD_pos A) (tx k)
  have hstep : ∀ k : ℕ,
      IsAlmStep grad_f h A b L_f ρ ε₀ α ε σ D k (tx k) (x (k + 1)) (lam k) (lam (k + 1)) := by
    intro k
    dsimp only [x, lam, tx, seq, almSeq]
    exact isAlmStep_of_acg_ge_almInnerBound hh hf_conv hf_lip hρ hM_pos hD_pos hD hε hε₀
      hα hσ (hx_dom k) le_rfl
  exact ⟨x, tx, lam, rfl, rfl, fun k ↦ ⟨rfl, hstep k⟩,
    fun K ↦ isAlmPrefix_iff.2 ⟨hx₀, rfl, fun k _ ↦ hstep k⟩⟩

end AlmConstruction

/-! ### 2. Private arithmetic, stopping, and inner-iteration summation helpers -/

section ComplexityHelpers

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, α ^ i ≤ 1 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hid : (1 - α) * ∑ i ∈ Finset.range k, α ^ i = 1 - α ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle : (1 - α) * ∑ i ∈ Finset.range k, α ^ i ≤ 1 := by
    rw [hid]; linarith [pow_nonneg hα0 k]
  exact (le_div_iff₀ h1α).2 (by linarith)

private lemma exists_first_nat (P : ℕ → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  classical
  obtain ⟨k, hk⟩ := h
  revert hk
  refine Nat.strongRecOn (motive := fun k ↦ P k → ∃ m, P m ∧ ∀ j < m, ¬ P j) k ?_
  intro n ih hn
  by_cases hlt : ∃ j < n, P j
  · obtain ⟨j, hj_lt, hj⟩ := hlt
    exact ih j hj_lt hj
  · exact ⟨n, hn, fun j hj hP ↦ hlt ⟨j, hj, hP⟩⟩

private lemma almOuterBound_gt {R_Λ α : ℝ} :
    4 * R_Λ ^ 2 + 8 / (1 - α) < (almOuterBound R_Λ α : ℝ) := by
  rw [almOuterBound_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil (4 * R_Λ ^ 2 + 8 / (1 - α))]

private lemma almOuterBound_le {R_Λ α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (almOuterBound R_Λ α : ℝ) ≤ (10 / (1 - α)) * (1 + R_Λ ^ 2) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hnn : 0 ≤ 4 * R_Λ ^ 2 + 8 / (1 - α) := by positivity
  have hceil : (Nat.ceil (4 * R_Λ ^ 2 + 8 / (1 - α)) : ℝ) < 4 * R_Λ ^ 2 + 8 / (1 - α) + 1 :=
    Nat.ceil_lt_add_one hnn
  have hlt : (almOuterBound R_Λ α : ℝ) < 2 + 4 * R_Λ ^ 2 + 8 / (1 - α) := by
    rw [almOuterBound_def, Nat.cast_add, Nat.cast_one]; linarith
  have hmul : (almOuterBound R_Λ α : ℝ) * (1 - α) ≤ 10 * (1 + R_Λ ^ 2) := by
    have h1 : (2 + 4 * R_Λ ^ 2 + 8 / (1 - α)) * (1 - α) =
        2 * (1 - α) + 4 * R_Λ ^ 2 * (1 - α) + 8 := by
      field_simp [h1α.ne']
    have h2 : (almOuterBound R_Λ α : ℝ) * (1 - α) ≤
        (2 + 4 * R_Λ ^ 2 + 8 / (1 - α)) * (1 - α) :=
      mul_le_mul_of_nonneg_right hlt.le h1α.le
    nlinarith [sq_nonneg R_Λ]
  exact (le_div_iff₀ h1α).2 hmul |>.trans_eq (by ring)

private lemma sum_almInnerBound_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : E →L[ℝ] F} {L_f D ε α R_Λ : ℝ} {k : ℕ}
    (hLf_pos : 0 < L_f) (hD1 : 1 ≤ D) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hk : k < almOuterBound R_Λ α) :
    ((∑ i ∈ Finset.range (k + 1),
        almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℕ) : ℝ) ≤
      (60 / (1 - α)) *
        (2 + Real.log (2 * (64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)) *
        (1 + R_Λ ^ 2) * (1 + D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / ε)) := by
  have hρ : 0 < ε⁻¹ := inv_pos.2 hε
  have hM_pos : 0 < almSmoothLip L_f ε⁻¹ A := by rw [almSmoothLip_def]; positivity
  have hD_pos : 0 < D := by linarith
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  set Λ : ℝ := Real.log (2 * (64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)
  set S : ℝ := D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / ε)
  have hΛ_nn : 0 ≤ Λ := by
    refine Real.log_nonneg ?_
    have hpos_term : 0 ≤ 64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) := by positivity
    nlinarith
  have hS_nn : 0 ≤ S := by positivity
  have hrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hterm : ∀ i : ℕ,
      (almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℝ) ≤ 6 * (2 + Λ) * (1 + S) := by
    intro i
    have hb := almInnerBound_le (A := A) hLf_pos.le hρ hM_pos hD_pos (by norm_num : (0 : ℝ) < 1 / 2)
      hε (half_mul_sigma_rho_eps_sq_le_almTol hε.le hα0 i)
    have hlog_eq :
        32 * D ^ 2 * almSmoothLip L_f ε⁻¹ A / ((1 / 2) * ε⁻¹ * ε ^ 2) + 2 =
          64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) + 2 := by
      rw [almSmoothLip_def]; field_simp [hε.ne']; ring
    have hsqrt_eps : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    have hsqrt_coeff :
        4 * D * (Real.sqrt L_f + Real.sqrt ε⁻¹ * ‖A‖) /
            (Real.sqrt ((1 / 2) * ε⁻¹) * ε) =
          4 * Real.sqrt 2 * S := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_inv]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      dsimp only [S]
      calc 4 * D * (Real.sqrt L_f + (Real.sqrt ε)⁻¹ * ‖A‖) /
              (1 / Real.sqrt 2 * (Real.sqrt ε)⁻¹ * ε)
          = 4 * D * (Real.sqrt L_f + (Real.sqrt ε)⁻¹ * ‖A‖) /
              (1 / Real.sqrt 2 * (Real.sqrt ε)⁻¹ * (Real.sqrt ε * Real.sqrt ε)) := by rw [hsq]
        _ = 4 * Real.sqrt 2 *
              (D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / (Real.sqrt ε * Real.sqrt ε))) := by
            field_simp [hsqrt_eps.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
        _ = 4 * Real.sqrt 2 * (D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / ε)) := by rw [hsq]
    rw [hlog_eq, hsqrt_coeff] at hb
    have h4rt2 : 4 * Real.sqrt 2 * S ≤ 6 * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS_nn
    have hle1 : (almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℝ) ≤
        2 + (1 / 2 + 6 * S) * Λ :=
      hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl h4rt2) hΛ_nn))
    have hdiff : 6 * (2 + Λ) * (1 + S) - (2 + (1 / 2 + 6 * S) * Λ) =
        10 + 12 * S + (11 / 2) * Λ := by ring
    linarith
  have hsum :
      ((∑ i ∈ Finset.range (k + 1),
          almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (6 * (2 + Λ) * (1 + S)) := by
    rw [Nat.cast_sum]
    calc ∑ i ∈ Finset.range (k + 1),
            (almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℝ)
        ≤ ∑ _i ∈ Finset.range (k + 1), (6 * (2 + Λ) * (1 + S)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((k + 1 : ℕ) : ℝ) * (6 * (2 + Λ) * (1 + S)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (10 / (1 - α)) * (1 + R_Λ ^ 2) :=
    (Nat.cast_le.2 (Nat.succ_le_of_lt hk)).trans (almOuterBound_le hα0 hα1)
  have hmul_le := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 6 * (2 + Λ) * (1 + S))
  exact hsum.trans (hmul_le.trans_eq (by ring))

private lemma alm_step_gradMapping_le_half {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F]
    {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {L_f ε α D : ℝ} {i : ℕ}
    {tx_i x_next : E} {lam_i lam_next : F}
    (hD1 : 1 ≤ D) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hstep : IsAlmStep grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D i tx_i x_next lam_i lam_next) :
    ‖TauCeti.gradMapping
        (fun x : E ↦ grad_f x + A.adjoint lam_i + ε⁻¹ • A.adjoint (A x - b))
        h (almStepSize L_f ε⁻¹ A (almTol ε α ε (1 / 2) ε⁻¹ i) D) tx_i‖ ≤ ε / 2 := by
  obtain ⟨hgrad, _, _⟩ := isAlmStep_iff.1 hstep
  have hαi : α ^ i ≤ 1 := pow_le_one₀ hα0 hα1.le
  have htol : almTol ε α ε (1 / 2) ε⁻¹ i ≤ (3 / 4) * ε := by
    rw [almTol_def]
    have hpow : ε * α ^ i ≤ ε := by nlinarith
    have hid : (1 / 2) * ε⁻¹ * ε ^ 2 = (1 / 2) * ε := by field_simp [hε.ne']
    linarith
  have hdiv1 : almTol ε α ε (1 / 2) ε⁻¹ i / (2 * D) ≤ ((3 / 4) * ε) / (2 * D) :=
    div_le_div_of_nonneg_right htol (by linarith)
  have hdiv2 : ((3 / 4) * ε) / (2 * D) ≤ ((3 / 4) * ε) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  linarith

private lemma not_isEpsPrimalDualSol_of_not_isAlmStop {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F]
    {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {L_f ε α D : ℝ} {i : ℕ}
    {tx_i x_next : E} {lam_i lam_next : F}
    (hD1 : 1 ≤ D) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hstep : IsAlmStep grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D i tx_i x_next lam_i lam_next)
    (hnot : ¬ IsAlmStop grad_f h A b L_f ε⁻¹ ε (almTol ε α ε (1 / 2) ε⁻¹ i) D
      tx_i x_next lam_i) :
    ε < ‖A x_next - b‖ ∧ ¬ IsEpsPrimalDualSol grad_f h A b ε x_next lam_next := by
  have hgrad := alm_step_gradMapping_le_half hD1 hε hα0 hα1 hstep
  have hfeas : ε < ‖A x_next - b‖ := by
    by_contra! hle
    exact hnot (isAlmStop_iff.2 ⟨hgrad, hle⟩)
  refine ⟨hfeas, fun hsol ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hsol_feas⟩ := isEpsPrimalDualSol_iff.1 hsol
  linarith

end ComplexityHelpers

/-! ### 3. Main complexity theorems -/

section Theorem2AndCorollary1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Total ACG iteration complexity of Algorithm `\ref{alg:al}` along any valid `K`-step I-ALM
prefix with `K = almOuterBound ‖lamStar‖ α` (`\label{thm:al_baseline_complexity}`,
`\eqref{cmplx:total_alm}`): with `ε₀ = ε`, `σ = 1 / 2`, and `ρ = ε⁻¹`, some iterate
`k < almOuterBound ‖lamStar‖ α` satisfies the stopping test `IsAlmStop` and produces an
`ε`-primal-dual solution within the stated ACG iteration bound. -/
theorem inexactAlm_total_complexity_of_prefix {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f D ε α : ℝ} {lamStar : F} {x tx : ℕ → E} {lam : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b)
    (hpref : IsAlmPrefix grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D x tx lam
      (almOuterBound ‖lamStar‖ α)) :
    ∃ k < almOuterBound ‖lamStar‖ α,
      IsAlmStop grad_f h A b L_f ε⁻¹ ε (almTol ε α ε (1 / 2) ε⁻¹ k) D
        (tx k) (x (k + 1)) (lam k) ∧
      IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
      ((∑ i ∈ Finset.range (k + 1),
          almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℕ) : ℝ) ≤
        (60 / (1 - α)) *
          (2 + Real.log (2 * (64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)) *
          (1 + ‖lamStar‖ ^ 2) * (1 + D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / ε)) := by
  set K : ℕ := almOuterBound ‖lamStar‖ α
  have hK1 : 1 ≤ K := by dsimp only [K]; rw [almOuterBound_def]; exact Nat.le_add_right 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hstop_ex : ∃ k < K,
      IsAlmStop grad_f h A b L_f ε⁻¹ ε (almTol ε α ε (1 / 2) ε⁻¹ k) D
        (tx k) (x (k + 1)) (lam k) := by
    by_contra! hno_stop
    have hnot_sol : ∀ k < K,
        ¬ IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) := fun k hk ↦
      (not_isEpsPrimalDualSol_of_not_isAlmStop hD1 hε hα0 hα1
        ((isAlmPrefix_iff.1 hpref).2.2 k hk) (hno_stop k hk)).2
    have hσρ : 2 * (1 / 2 : ℝ) * ε⁻¹ ≤ D / ε := by
      have hdiv := div_le_div_of_nonneg_right hD1 hε.le
      linarith [show 2 * (1 / 2 : ℝ) * ε⁻¹ = 1 / ε by ring]
    have hlora := isLoraPrefix_of_isAlmPrefix_not_stop hh hf_conv hf_lip (inv_pos.2 hε)
      (by linarith) hD hdom_bdd hε hε.le hα0 (by norm_num) (by norm_num) hσρ hpref hnot_sol
    have hweak := (exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous
      hdom_bdd hsl).2
    have hxStar : ∀ z : F,
        ((-linearCompositeDualObj f h A b lamStar : ℝ) : EReal) ≤
          ((-linearCompositeDualObj f h A b z : ℝ) : EReal) := fun z ↦
      EReal.coe_le_coe_iff.2 (neg_le_neg (hlamStar ▸ hweak z))
    have hmin := lora_min_step_norm_le_of_prefix hlora hxStar hK1
    rw [(isAlmPrefix_iff.1 hpref).2.1, zero_sub, norm_neg] at hmin
    set T₁ : ℝ := ‖lamStar‖ / (Real.sqrt (1 - 1 / 2) * Real.sqrt (K : ℝ))
    set T₂ : ℝ := Real.sqrt (2 * ε⁻¹ * loraAvgDelta (fun j ↦ ε * α ^ j) K / (1 - 1 / 2))
    have havg_nn : 0 ≤ loraAvgDelta (fun j ↦ ε * α ^ j) K :=
      loraAvgDelta_nonneg fun _ _ ↦ mul_nonneg hε.le (pow_nonneg hα0 _)
    have havg_le : loraAvgDelta (fun j ↦ ε * α ^ j) K ≤ ε / ((1 - α) * (K : ℝ)) := by
      rw [loraAvgDelta_def, ← Finset.mul_sum]
      have hmul : ε * ∑ j ∈ Finset.range K, α ^ j ≤ ε * (1 / (1 - α)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα0 hα1 K) hε.le
      exact (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg K)).trans_eq
        (by field_simp [h1α.ne', hK_pos.ne'])
    have hT1_sq : T₁ ^ 2 = 2 * ‖lamStar‖ ^ 2 / (K : ℝ) := by
      dsimp only [T₁]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg K)]
      ring
    have hT2_sq : T₂ ^ 2 ≤ 4 / ((1 - α) * (K : ℝ)) := by
      dsimp only [T₂]
      rw [Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left havg_le (by positivity : 0 ≤ 2 * ε⁻¹)
      have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
      exact hdiv.trans_eq (by field_simp [hε.ne', h1α.ne', hK_pos.ne']; ring)
    have hsum_sq_lt : (T₁ + T₂) ^ 2 < 1 := by
      have hsq : (T₁ + T₂) ^ 2 ≤ 2 * (T₁ ^ 2 + T₂ ^ 2) := by nlinarith [sq_nonneg (T₁ - T₂)]
      have hcomb : 2 * (T₁ ^ 2 + T₂ ^ 2) ≤ (4 * ‖lamStar‖ ^ 2 + 8 / (1 - α)) / (K : ℝ) := by
        calc 2 * (T₁ ^ 2 + T₂ ^ 2)
            ≤ 2 * (2 * ‖lamStar‖ ^ 2 / (K : ℝ) + 4 / ((1 - α) * (K : ℝ))) := by linarith
          _ = (4 * ‖lamStar‖ ^ 2 + 8 / (1 - α)) / (K : ℝ) := by
              field_simp [h1α.ne', hK_pos.ne']; ring
      have hlt_one : (4 * ‖lamStar‖ ^ 2 + 8 / (1 - α)) / (K : ℝ) < 1 :=
        (div_lt_one hK_pos).2 almOuterBound_gt
      linarith
    have hT_nn : 0 ≤ T₁ + T₂ := add_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hT_lt : T₁ + T₂ < 1 := by by_contra! hge; nlinarith
    have hstep_ge : 1 ≤ (Finset.Icc 1 K).inf' (Finset.nonempty_Icc.2 hK1)
        (fun i ↦ ‖lam i - lam (i - 1)‖) := by
      refine Finset.le_inf' _ _ fun i hi ↦ ?_
      obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.1 hi
      have hi_sub : i - 1 < K := by omega
      have hi_eq : (i - 1) + 1 = i := by omega
      have hstep := (isAlmPrefix_iff.1 hpref).2.2 (i - 1) hi_sub
      have hfeas := (not_isEpsPrimalDualSol_of_not_isAlmStop hD1 hε hα0 hα1 hstep
        (hno_stop (i - 1) hi_sub)).1
      obtain ⟨_, _, hlam_eq⟩ := isAlmStep_iff.1 hstep
      rw [hi_eq] at hfeas hlam_eq
      have hdiff : lam i - lam (i - 1) = ε⁻¹ • (A (x i) - b) := by rw [hlam_eq]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
      have hmul := mul_le_mul_of_nonneg_left hfeas.le (inv_nonneg.2 hε.le)
      rwa [inv_mul_cancel₀ hε.ne'] at hmul
    linarith
  obtain ⟨k, hk_lt, hk_stop⟩ := hstop_ex
  have hsol := isEpsPrimalDualSol_of_isAlmStep_of_isAlmStop hh hf_conv hf_lip (inv_pos.2 hε)
    (by linarith) hε hε.le hα0 (by norm_num) ((isAlmPrefix_iff.1 hpref).2.2 k hk_lt) hk_stop
  exact ⟨k, hk_lt, hk_stop, hsol, sum_almInnerBound_le hLf_pos hD1 hε hα0 hα1 hk_lt⟩

/-- Full constructive Theorem 2 (`\label{thm:al_baseline_complexity}`, `\eqref{cmplx:total_alm}`):
under Slater's condition and bounded effective domain, there exists a minimum-norm dual
maximizer `lamStar`, and running Algorithm `\ref{alg:al}` from any `x₀ ∈ dom h` (`lam 0 = 0`)
with `ε₀ = ε`, `σ = 1 / 2`, `ρ = ε⁻¹`, and `almInnerBound` inner ACG steps finds an
`ε`-primal-dual solution in at most `almOuterBound ‖lamStar‖ α` outer steps and within the
`\eqref{cmplx:total_alm}` total ACG iteration bound. -/
theorem inexactAlm_total_complexity {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f D ε α : ℝ} {x₀ : E}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1) (hx₀ : h x₀ ≠ ⊤) :
    ∃ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ lam : F, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖lam‖) ∧
      ∃ (x tx : ℕ → E) (lam : ℕ → F) (k : ℕ),
        x 0 = x₀ ∧ lam 0 = 0 ∧
        (∀ i : ℕ,
          let ε_i := almTol ε α ε (1 / 2) ε⁻¹ i
          let L := almSmoothLip L_f ε⁻¹ A
          let μ := almSubMu ε_i D
          let j := almInnerBound L_f ε⁻¹ D A ε_i
          tx i = acgTildeX (almSubSmooth f A b (x i) (lam i) ε⁻¹ ε_i D)
            (almSubGrad grad_f A b (x i) (lam i) ε⁻¹ ε_i D) h L μ (x i) (j - 1) ∧
          IsAlmStep grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D i
            (tx i) (x (i + 1)) (lam i) (lam (i + 1))) ∧
        IsAlmPrefix grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D x tx lam
          (almOuterBound ‖lamStar‖ α) ∧
        k < almOuterBound ‖lamStar‖ α ∧
        IsAlmStop grad_f h A b L_f ε⁻¹ ε (almTol ε α ε (1 / 2) ε⁻¹ k) D
          (tx k) (x (k + 1)) (lam k) ∧
        IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
        ((∑ i ∈ Finset.range (k + 1),
            almInnerBound L_f ε⁻¹ D A (almTol ε α ε (1 / 2) ε⁻¹ i) : ℕ) : ℝ) ≤
          (60 / (1 - α)) *
            (2 + Real.log (2 * (64 * D ^ 2 * (L_f / ε + ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)) *
            (1 + ‖lamStar‖ ^ 2) * (1 + D * (Real.sqrt L_f / Real.sqrt ε + ‖A‖ / ε)) := by
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hmin : ∀ lam : F,
      linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖lam‖ := fun lam hlam ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min lam hlam
  have hM_pos : 0 < almSmoothLip L_f ε⁻¹ A := by rw [almSmoothLip_def]; positivity
  obtain ⟨x, tx, lam, hx0, hlam0, hsteps, hprefs⟩ :=
    exists_almPrefix_of_innerBound hh hf_conv hf_lip (inv_pos.2 hε) hM_pos
      (zero_lt_one.trans_le hD1) hD hε hε.le hα0 (by norm_num : (0 : ℝ) < 1 / 2) hx₀
  have hpref := hprefs (almOuterBound ‖lamStar‖ α)
  obtain ⟨k, hk_lt, hk_stop, hsol, hsum⟩ :=
    inexactAlm_total_complexity_of_prefix hh hf_conv hf_lip hLf_pos hdom_bdd hsl hD1 hD hε hα0
      hα1 hlamStar_eq hpref
  exact ⟨lamStar, ⟨hlamStar_eq, hmin⟩, x, tx, lam, k, hx0, hlam0, hsteps, hpref, hk_lt,
    hk_stop, hsol, hsum⟩

private lemma inexactAlm_primal_sum_le {L_f A_norm D ε α R_lam : ℝ}
    (hLf_pos : 0 < L_f) (hA_nn : 0 ≤ A_norm) (hD1 : 1 ≤ D) (hε : 0 < ε)
    (hα1 : α < 1) (hR_nn : 0 ≤ R_lam) :
    let ζ := Real.sqrt (2 / (1 - α))
    let M := 2 * R_lam + (2 + ζ) * D
    let ε' := ε / M
    (60 / (1 - α)) *
        (2 + Real.log (2 * (64 * D ^ 2 * (L_f / ε' + A_norm ^ 2 / ε' ^ 2) + 2) ^ 2)) *
        (1 + R_lam ^ 2) * (1 + D * (Real.sqrt L_f / Real.sqrt ε' + A_norm / ε')) ≤
      (60 * (2 + ζ) / (1 - α)) *
        (2 + Real.log (2 * (64 * D ^ 2 * ((2 + ζ) * (R_lam + D) * L_f / ε +
          ((2 + ζ) * (R_lam + D)) ^ 2 * A_norm ^ 2 / ε ^ 2) + 2) ^ 2)) *
        (1 + R_lam ^ 2) *
        (1 + D * (Real.sqrt ((R_lam + D) * L_f) / Real.sqrt ε +
          (R_lam + D) * A_norm / ε)) := by
  dsimp only
  set ζ : ℝ := Real.sqrt (2 / (1 - α))
  set M : ℝ := 2 * R_lam + (2 + ζ) * D
  set ε' : ℝ := ε / M
  set M_hi : ℝ := (2 + ζ) * (R_lam + D)
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hζ_pos : 0 < ζ := Real.sqrt_pos.2 (by positivity)
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  have hM_ge2 : 2 ≤ M := by
    have h1 : 0 ≤ 2 * R_lam := by positivity
    have h2 : 2 ≤ (2 + ζ) * D := by nlinarith
    linarith
  have hM_pos : 0 < M := by linarith
  have hε' : 0 < ε' := div_pos hε hM_pos
  have hM_le_hi : M ≤ M_hi := by
    have h1 : 0 ≤ ζ * R_lam := by positivity
    dsimp only [M, M_hi]; linarith
  have h1_le_2ζ : 1 ≤ 2 + ζ := by linarith
  have hlog_le :
      Real.log (2 * (64 * D ^ 2 * (L_f / ε' + A_norm ^ 2 / ε' ^ 2) + 2) ^ 2) ≤
        Real.log (2 * (64 * D ^ 2 * (M_hi * L_f / ε +
          M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) + 2) ^ 2) := by
    have hL_eq : L_f / ε' = M * L_f / ε := by
      dsimp only [ε']; field_simp [hε.ne', hM_pos.ne']
    have hA_eq : A_norm ^ 2 / ε' ^ 2 = M ^ 2 * A_norm ^ 2 / ε ^ 2 := by
      dsimp only [ε']; field_simp [hε.ne', hM_pos.ne']
    have hL_le : M * L_f / ε ≤ M_hi * L_f / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le_hi hLf_pos.le) hε.le
    have hA_le : M ^ 2 * A_norm ^ 2 / ε ^ 2 ≤ M_hi ^ 2 * A_norm ^ 2 / ε ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM_pos.le hM_le_hi 2) (sq_nonneg A_norm))
        (sq_nonneg ε)
    have hbase_le : 64 * D ^ 2 * (L_f / ε' + A_norm ^ 2 / ε' ^ 2) + 2 ≤
        64 * D ^ 2 * (M_hi * L_f / ε + M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) + 2 := by
      rw [hL_eq, hA_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hL_le hA_le) (by positivity)) le_rfl
    have harg_pos : 0 < 2 * (64 * D ^ 2 * (L_f / ε' + A_norm ^ 2 / ε' ^ 2) + 2) ^ 2 := by positivity
    have harg_le : 2 * (64 * D ^ 2 * (L_f / ε' + A_norm ^ 2 / ε' ^ 2) + 2) ^ 2 ≤
        2 * (64 * D ^ 2 * (M_hi * L_f / ε + M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) + 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le 2) (by norm_num)
    exact Real.log_le_log harg_pos harg_le
  have hsqrt_le : Real.sqrt L_f / Real.sqrt ε' ≤
      (2 + ζ) * (Real.sqrt ((R_lam + D) * L_f) / Real.sqrt ε) := by
    have hsqrt_eps' : Real.sqrt ε' = Real.sqrt ε / Real.sqrt M := by
      dsimp only [ε']; exact Real.sqrt_div hε.le M
    have hsqrt_eq : Real.sqrt L_f / Real.sqrt ε' = Real.sqrt (M * L_f) / Real.sqrt ε := by
      rw [hsqrt_eps', Real.sqrt_mul hM_pos.le]
      field_simp [(Real.sqrt_pos.2 hε).ne', (Real.sqrt_pos.2 hM_pos).ne']
    have hrad_le : M * L_f ≤ (2 + ζ) ^ 2 * ((R_lam + D) * L_f) := by
      have hM_sq : M ≤ (2 + ζ) ^ 2 * (R_lam + D) := by
        calc M ≤ (2 + ζ) * (R_lam + D) := hM_le_hi
          _ ≤ (2 + ζ) ^ 2 * (R_lam + D) :=
              mul_le_mul_of_nonneg_right (le_self_pow₀ h1_le_2ζ two_ne_zero) (by positivity)
      exact (mul_le_mul_of_nonneg_right hM_sq hLf_pos.le).trans_eq (by ring)
    have hrt_le : Real.sqrt (M * L_f) ≤ (2 + ζ) * Real.sqrt ((R_lam + D) * L_f) := by
      calc Real.sqrt (M * L_f)
          ≤ Real.sqrt ((2 + ζ) ^ 2 * ((R_lam + D) * L_f)) := Real.sqrt_le_sqrt hrad_le
        _ = (2 + ζ) * Real.sqrt ((R_lam + D) * L_f) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [hsqrt_eq]
    exact (div_le_div_of_nonneg_right hrt_le (Real.sqrt_nonneg ε)).trans_eq (by ring)
  have hnorm_le : A_norm / ε' ≤ (2 + ζ) * ((R_lam + D) * A_norm / ε) := by
    have hA_eq : A_norm / ε' = M * A_norm / ε := by
      dsimp only [ε']; field_simp [hε.ne', hM_pos.ne']
    rw [hA_eq]
    have hmul := mul_le_mul_of_nonneg_right hM_le_hi hA_nn
    exact (div_le_div_of_nonneg_right hmul hε.le).trans_eq (by ring)
  have hS_le : 1 + D * (Real.sqrt L_f / Real.sqrt ε' + A_norm / ε') ≤
      (2 + ζ) * (1 + D * (Real.sqrt ((R_lam + D) * L_f) / Real.sqrt ε +
        (R_lam + D) * A_norm / ε)) := by
    set B : ℝ :=
      Real.sqrt ((R_lam + D) * L_f) / Real.sqrt ε + (R_lam + D) * A_norm / ε
    have hsum_le : Real.sqrt L_f / Real.sqrt ε' + A_norm / ε' ≤ (2 + ζ) * B := by
      have h := add_le_add hsqrt_le hnorm_le
      exact h.trans_eq (by dsimp only [B]; ring)
    have hD_term : D * (Real.sqrt L_f / Real.sqrt ε' + A_norm / ε') ≤ (2 + ζ) * (D * B) :=
      (mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans_eq (by ring)
    have h1_le : 1 ≤ 2 + ζ := h1_le_2ζ
    linarith [mul_add (2 + ζ) 1 (D * B)]
  have h2log_hi_nn : 0 ≤
      2 + Real.log (2 * (64 * D ^ 2 * (M_hi * L_f / ε +
        M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) + 2) ^ 2) := by
    have hpos_t : 0 ≤ 64 * D ^ 2 * (M_hi * L_f / ε + M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) := by
      positivity
    have hge1 : 1 ≤ 2 * (64 * D ^ 2 * (M_hi * L_f / ε +
        M_hi ^ 2 * A_norm ^ 2 / ε ^ 2) + 2) ^ 2 := by
      nlinarith [hpos_t]
    linarith [Real.log_nonneg hge1]
  have hstep1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (2 : ℝ)) hlog_le)
    (by positivity : 0 ≤ 60 / (1 - α))
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 (by positivity : 0 ≤ 1 + R_lam ^ 2)
  have hstep3 := mul_le_mul hstep2 hS_le (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) h2log_hi_nn) (by positivity))
  exact hstep3.trans_eq (by ring)

/-- Primal-solution complexity of Algorithm `\ref{alg:al}` along any valid prefix run at tighter
tolerance `ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)` (`ζ = √(2 / (1 - α))`)
(`\label{cor:alm_complexity_pd}`, `\eqref{cmplx:alm_pd_total}`). Note that `(2 + ζ)` (rather than
the paper's `(1 + ζ)`) accounts for the single final dual update
`‖lam (k + 1) - lam k‖ = ε'⁻¹ * ‖A (x (k + 1)) - b‖ ≤ 1 ≤ D` on the terminating step `k`. -/
theorem inexactAlm_primal_complexity_of_prefix {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f D ε α : ℝ} {lamStar : F} {x tx : ℕ → E} {lam : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b)
    (hpref :
      let ζ := Real.sqrt (2 / (1 - α))
      let ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)
      IsAlmPrefix grad_f h A b L_f ε'⁻¹ ε' α ε' (1 / 2) D x tx lam
        (almOuterBound ‖lamStar‖ α)) :
    let ζ := Real.sqrt (2 / (1 - α))
    let ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)
    ∃ k < almOuterBound ‖lamStar‖ α,
      IsAlmStop grad_f h A b L_f ε'⁻¹ ε' (almTol ε' α ε' (1 / 2) ε'⁻¹ k) D
        (tx k) (x (k + 1)) (lam k) ∧
      IsEpsPrimalDualSol grad_f h A b ε' (x (k + 1)) (lam (k + 1)) ∧
      IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε (x (k + 1)) ∧
      ((∑ i ∈ Finset.range (k + 1),
          almInnerBound L_f ε'⁻¹ D A (almTol ε' α ε' (1 / 2) ε'⁻¹ i) : ℕ) : ℝ) ≤
        (60 * (2 + ζ) / (1 - α)) *
          (2 + Real.log (2 * (64 * D ^ 2 * ((2 + ζ) * (‖lamStar‖ + D) * L_f / ε +
            ((2 + ζ) * (‖lamStar‖ + D)) ^ 2 * ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)) *
          (1 + ‖lamStar‖ ^ 2) *
          (1 + D * (Real.sqrt ((‖lamStar‖ + D) * L_f) / Real.sqrt ε +
            (‖lamStar‖ + D) * ‖A‖ / ε)) := by
  dsimp only at hpref ⊢
  set ζ : ℝ := Real.sqrt (2 / (1 - α))
  set M : ℝ := 2 * ‖lamStar‖ + (2 + ζ) * D
  set ε' : ℝ := ε / M
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hζ_pos : 0 < ζ := Real.sqrt_pos.2 (by positivity)
  have hM_ge2 : 2 ≤ M := by
    have h1 : 0 ≤ 2 * ‖lamStar‖ := by positivity
    have h2 : 2 ≤ (2 + ζ) * D := by nlinarith [hD1, hζ_pos]
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hε' : 0 < ε' := div_pos hε hM_pos
  have hε'_le : ε' ≤ ε := div_le_self hε.le (by linarith)
  obtain ⟨k0, hk0_lt, hk0_stop, _, _⟩ := inexactAlm_total_complexity_of_prefix hh hf_conv hf_lip
    hLf_pos hdom_bdd hsl hD1 hD hε' hα0 hα1 hlamStar hpref
  obtain ⟨k, hk_stop, hk_first⟩ := exists_first_nat
    (fun j ↦ IsAlmStop grad_f h A b L_f ε'⁻¹ ε' (almTol ε' α ε' (1 / 2) ε'⁻¹ j) D
      (tx j) (x (j + 1)) (lam j)) ⟨k0, hk0_stop⟩
  have hk_lt : k < almOuterBound ‖lamStar‖ α := by
    by_contra! hle
    exact hk_first k0 (hk0_lt.trans_le hle) hk0_stop
  have hk_step := (isAlmPrefix_iff.1 hpref).2.2 k hk_lt
  have hsol := isEpsPrimalDualSol_of_isAlmStep_of_isAlmStop hh hf_conv hf_lip (inv_pos.2 hε')
    (by linarith) hε' hε'.le hα0 (by norm_num) hk_step hk_stop
  have hpref_k : IsAlmPrefix grad_f h A b L_f ε'⁻¹ ε' α ε' (1 / 2) D x tx lam k :=
    isAlmPrefix_iff.2 ⟨(isAlmPrefix_iff.1 hpref).1, (isAlmPrefix_iff.1 hpref).2.1,
      fun j hj ↦ (isAlmPrefix_iff.1 hpref).2.2 j (hj.trans hk_lt)⟩
  have hnot_sol : ∀ j < k, ¬ IsEpsPrimalDualSol grad_f h A b ε' (x (j + 1)) (lam (j + 1)) :=
    fun j hj ↦ (not_isEpsPrimalDualSol_of_not_isAlmStop hD1 hε' hα0 hα1
      ((isAlmPrefix_iff.1 hpref).2.2 j (hj.trans hk_lt)) (hk_first j hj)).2
  have hσρ : 2 * (1 / 2 : ℝ) * ε'⁻¹ ≤ D / ε' := by
    have hdiv := div_le_div_of_nonneg_right hD1 hε'.le
    linarith [show 2 * (1 / 2 : ℝ) * ε'⁻¹ = 1 / ε' by ring]
  have hlora_k := isLoraPrefix_of_isAlmPrefix_not_stop hh hf_conv hf_lip (inv_pos.2 hε')
    (by linarith) hD hdom_bdd hε' hε'.le hα0 (by norm_num) (by norm_num) hσρ hpref_k hnot_sol
  have hweak := (exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous
    hdom_bdd hsl).2
  have hxStar : ∀ z : F,
      ((-linearCompositeDualObj f h A b lamStar : ℝ) : EReal) ≤
        ((-linearCompositeDualObj f h A b z : ℝ) : EReal) := fun z ↦
    EReal.coe_le_coe_iff.2 (neg_le_neg (hlamStar ▸ hweak z))
  have hC : ∑ i ∈ Finset.range k, ε' * α ^ i ≤ ε' / (1 - α) := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα0 hα1 k) hε'.le).trans_eq
      (by ring)
  have hdist_k := lora_norm_sub_le_of_prefix hlora_k hxStar le_rfl hC
  rw [(isAlmPrefix_iff.1 hpref).2.1, zero_sub, norm_neg] at hdist_k
  have hrad_eq : 2 * ε'⁻¹ * (ε' / (1 - α)) = 2 / (1 - α) := by field_simp [hε'.ne']
  rw [hrad_eq] at hdist_k
  have hlamk_norm : ‖lam k‖ ≤ 2 * ‖lamStar‖ + ζ * D := by
    have htri : ‖lam k‖ ≤ ‖lam k - lamStar‖ + ‖lamStar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (lam k - lamStar) lamStar
    have hζD : ζ ≤ ζ * D := le_mul_of_one_le_right hζ_pos.le hD1
    linarith
  have hlam_next_norm : ‖lam (k + 1)‖ ≤ 2 * ‖lamStar‖ + (1 + ζ) * D := by
    obtain ⟨_, _, hlam_eq⟩ := isAlmStep_iff.1 hk_step
    obtain ⟨_, hfeas⟩ := isAlmStop_iff.1 hk_stop
    have hstep_norm : ‖lam (k + 1) - lam k‖ ≤ D := by
      have hdiff : lam (k + 1) - lam k = ε'⁻¹ • (A (x (k + 1)) - b) := by rw [hlam_eq]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε'.le)]
      have h1 : ε'⁻¹ * ‖A (x (k + 1)) - b‖ ≤ 1 := by
        calc ε'⁻¹ * ‖A (x (k + 1)) - b‖ ≤ ε'⁻¹ * ε' :=
              mul_le_mul_of_nonneg_left hfeas (inv_nonneg.2 hε'.le)
          _ = 1 := inv_mul_cancel₀ hε'.ne'
      linarith
    have htri : ‖lam (k + 1)‖ ≤ ‖lam (k + 1) - lam k‖ + ‖lam k‖ := by
      simpa only [sub_add_cancel] using norm_add_le (lam (k + 1) - lam k) (lam k)
    linarith
  have hgap := (abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol hh hf_conv hf_lip
    hdom_bdd hD hsl hlamStar hsol).2
  have hmax_le : max ‖lamStar‖ (‖lam (k + 1)‖ + D) ≤ M := by
    refine max_le ?_ (by dsimp only [M]; linarith)
    have h1 : 0 ≤ ‖lamStar‖ := norm_nonneg _
    have h2 : 0 ≤ (2 + ζ) * D := by positivity
    dsimp only [M]; linarith
  have hobj_le : |TauCeti.compositeObj f h (x (k + 1)) - linearCompositePrimalVal f h A b| ≤ ε :=
    hgap.trans ((mul_le_mul_of_nonneg_left hmax_le hε'.le).trans_eq
      (div_mul_cancel₀ ε hM_pos.ne'))
  obtain ⟨_, hx_dom, _, _, _, hfeas'⟩ := isEpsPrimalDualSol_iff.1 hsol
  have hprimal_sol : IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε (x (k + 1)) :=
    isEpsPrimalSol_iff.2 ⟨hε, hx_dom, hobj_le, hfeas'.trans hε'_le⟩
  have hsum_raw := sum_almInnerBound_le (A := A) hLf_pos hD1 hε' hα0 hα1 hk_lt
  have hprod_le := inexactAlm_primal_sum_le hLf_pos (norm_nonneg A) hD1 hε hα1
    (norm_nonneg lamStar)
  dsimp only at hprod_le
  exact ⟨k, hk_lt, hk_stop, hsol, hprimal_sol, hsum_raw.trans hprod_le⟩

/-- Full constructive Corollary 1 (`\label{cor:alm_complexity_pd}`, `\eqref{cmplx:alm_pd_total}`):
running Algorithm `\ref{alg:al}` from any `x₀ ∈ dom h` (`lam 0 = 0`) at tightened tolerance
`ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)` (`ζ = √(2 / (1 - α))`), `ε₀ = ε'`, `σ = 1 / 2`,
`ρ = ε'⁻¹` produces an `ε`-primal solution (and `ε'`-primal-dual solution) within
`almOuterBound ‖lamStar‖ α` outer steps and within the `\eqref{cmplx:alm_pd_total}` total ACG
iteration bound. -/
theorem inexactAlm_primal_complexity {f : E → ℝ} {grad_f : E → E} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {L_f D ε α : ℝ} {x₀ : E}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤})
    (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hε : 0 < ε) (hα0 : 0 ≤ α) (hα1 : α < 1) (hx₀ : h x₀ ≠ ⊤) :
    ∃ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ lam : F, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖lam‖) ∧
      let ζ := Real.sqrt (2 / (1 - α))
      let ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)
      ∃ (x tx : ℕ → E) (lam : ℕ → F) (k : ℕ),
        x 0 = x₀ ∧ lam 0 = 0 ∧
        (∀ i : ℕ,
          let ε_i := almTol ε' α ε' (1 / 2) ε'⁻¹ i
          let L := almSmoothLip L_f ε'⁻¹ A
          let μ := almSubMu ε_i D
          let j := almInnerBound L_f ε'⁻¹ D A ε_i
          tx i = acgTildeX (almSubSmooth f A b (x i) (lam i) ε'⁻¹ ε_i D)
            (almSubGrad grad_f A b (x i) (lam i) ε'⁻¹ ε_i D) h L μ (x i) (j - 1) ∧
          IsAlmStep grad_f h A b L_f ε'⁻¹ ε' α ε' (1 / 2) D i
            (tx i) (x (i + 1)) (lam i) (lam (i + 1))) ∧
        IsAlmPrefix grad_f h A b L_f ε'⁻¹ ε' α ε' (1 / 2) D x tx lam
          (almOuterBound ‖lamStar‖ α) ∧
        k < almOuterBound ‖lamStar‖ α ∧
        IsAlmStop grad_f h A b L_f ε'⁻¹ ε' (almTol ε' α ε' (1 / 2) ε'⁻¹ k) D
          (tx k) (x (k + 1)) (lam k) ∧
        IsEpsPrimalDualSol grad_f h A b ε' (x (k + 1)) (lam (k + 1)) ∧
        IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε (x (k + 1)) ∧
        ((∑ i ∈ Finset.range (k + 1),
            almInnerBound L_f ε'⁻¹ D A (almTol ε' α ε' (1 / 2) ε'⁻¹ i) : ℕ) : ℝ) ≤
          (60 * (2 + ζ) / (1 - α)) *
            (2 + Real.log (2 * (64 * D ^ 2 * ((2 + ζ) * (‖lamStar‖ + D) * L_f / ε +
              ((2 + ζ) * (‖lamStar‖ + D)) ^ 2 * ‖A‖ ^ 2 / ε ^ 2) + 2) ^ 2)) *
            (1 + ‖lamStar‖ ^ 2) *
            (1 + D * (Real.sqrt ((‖lamStar‖ + D) * L_f) / Real.sqrt ε +
              (‖lamStar‖ + D) * ‖A‖ / ε)) := by
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hmin : ∀ lam : F,
      linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖lam‖ := fun lam hlam ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min lam hlam
  set ζ : ℝ := Real.sqrt (2 / (1 - α))
  set M : ℝ := 2 * ‖lamStar‖ + (2 + ζ) * D
  set ε' : ℝ := ε / M
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hζ_pos : 0 < ζ := Real.sqrt_pos.2 (by positivity)
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith [norm_nonneg lamStar]
  have hε' : 0 < ε' := div_pos hε hM_pos
  have hM_lip_pos : 0 < almSmoothLip L_f ε'⁻¹ A := by rw [almSmoothLip_def]; positivity
  obtain ⟨x, tx, lam, hx0, hlam0, hsteps, hprefs⟩ :=
    exists_almPrefix_of_innerBound hh hf_conv hf_lip (inv_pos.2 hε') hM_lip_pos
      (zero_lt_one.trans_le hD1) hD hε' hε'.le hα0 (by norm_num : (0 : ℝ) < 1 / 2) hx₀
  have hpref := hprefs (almOuterBound ‖lamStar‖ α)
  obtain ⟨k, hk_lt, hk_stop, hsol, hprimal_sol, hsum⟩ :=
    inexactAlm_primal_complexity_of_prefix hh hf_conv hf_lip hLf_pos hdom_bdd hsl hD1 hD hε hα0
      hα1 hlamStar_eq hpref
  exact ⟨lamStar, ⟨hlamStar_eq, hmin⟩, x, tx, lam, k, hx0, hlam0, hsteps, hpref, hk_lt,
    hk_stop, hsol, hprimal_sol, hsum⟩

end Theorem2AndCorollary1

/-! ### 4. Nontrivial LCQP witness -/

section AlmComplexityNonVacuity

/-- Nontrivial linearly constrained quadratic program witness on `EuclideanSpace ℝ (Fin 2)` with
unit-ball domain indicator, constraint `x₀ = 1 / 2`, and `b ≠ 0`, jointly instantiating
`inexactAlm_total_complexity` and `inexactAlm_primal_complexity` with strictly positive dual
optimal multiplier `0 < ‖lamStar‖`. -/
theorem exists_nontrivial_alm_complexity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] ℝ) (b : ℝ)
      (L_f D ε α : ℝ) (x₀ : E) (lamStar : ℝ),
      IsClosedProperConvex h ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      0 < L_f ∧ Bornology.IsBounded {x : E | h x ≠ ⊤} ∧ HasLinearCompositeSlater h A b ∧
      1 ≤ D ∧ (∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) ∧
      0 < ε ∧ 0 ≤ α ∧ α < 1 ∧ h x₀ ≠ ⊤ ∧ x₀ ≠ 0 ∧ 0 < ‖lamStar‖ ∧
      linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
      (∃ (x₁ tx₁ : ℕ → E) (lam₁ : ℕ → ℝ) (k₁ : ℕ),
        x₁ 0 = x₀ ∧ lam₁ 0 = 0 ∧
        IsAlmPrefix grad_f h A b L_f ε⁻¹ ε α ε (1 / 2) D x₁ tx₁ lam₁
          (almOuterBound ‖lamStar‖ α) ∧
        k₁ < almOuterBound ‖lamStar‖ α ∧
        IsAlmStop grad_f h A b L_f ε⁻¹ ε (almTol ε α ε (1 / 2) ε⁻¹ k₁) D
          (tx₁ k₁) (x₁ (k₁ + 1)) (lam₁ k₁) ∧
        IsEpsPrimalDualSol grad_f h A b ε (x₁ (k₁ + 1)) (lam₁ (k₁ + 1))) ∧
      (let ζ := Real.sqrt (2 / (1 - α))
      let ε' := ε / (2 * ‖lamStar‖ + (2 + ζ) * D)
      ∃ (x₂ tx₂ : ℕ → E) (lam₂ : ℕ → ℝ) (k₂ : ℕ),
        x₂ 0 = x₀ ∧ lam₂ 0 = 0 ∧
        IsAlmPrefix grad_f h A b L_f ε'⁻¹ ε' α ε' (1 / 2) D x₂ tx₂ lam₂
          (almOuterBound ‖lamStar‖ α) ∧
        k₂ < almOuterBound ‖lamStar‖ α ∧
        IsAlmStop grad_f h A b L_f ε'⁻¹ ε' (almTol ε' α ε' (1 / 2) ε'⁻¹ k₂) D
          (tx₂ k₂) (x₂ (k₂ + 1)) (lam₂ k₂) ∧
        IsEpsPrimalDualSol grad_f h A b ε' (x₂ (k₂ + 1)) (lam₂ (k₂ + 1)) ∧
        IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε (x₂ (k₂ + 1))) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let h : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then 0 else ⊤
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let b : ℝ := 1 / 2
  obtain ⟨hh, hbdd, _, _, _⟩ := hasLinearCompositeSlater_zero_id (E := E)
  have hf_lip : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_conv : ConvexOn ℝ univ f := by
    have h0 : (fun x : E ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; dsimp only [f]; ring
    exact strongConvexOn_zero.1 ((strongConvexOn_iff_convex.2
      (h0 ▸ convexOn_const (0 : ℝ) convex_univ)).mono zero_le_one)
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ ‖x‖ ≤ 1 := by dsimp only [h]; split_ifs with hx <;> simp [hx]
  have hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ (2 : ℝ) := fun x y hx hy ↦
    (norm_sub_le x y).trans (by linarith [(hdom_iff x).1 hx, (hdom_iff y).1 hy])
  let x_sl : E := WithLp.toLp 2 ![1 / 2, 0]
  have hx_sl_norm : ‖x_sl‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : x_sl 0 = 1 / 2 := by simp [x_sl]
    have h1 : x_sl 1 = 0 := by simp [x_sl]
    rw [h0, h1, Real.norm_of_nonneg (by norm_num), norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
  have hx_sl_A : A x_sl = b := by change x_sl 0 = b; simp [x_sl, b]
  have hsl : HasLinearCompositeSlater h A b := by
    refine hasLinearCompositeSlater_iff.2 ⟨x_sl, interior_subset_intrinsicInterior ?_, hx_sl_A⟩
    rw [mem_interior]
    refine ⟨Metric.ball (0 : E) 1, fun z hz ↦ (hdom_iff z).2 ?_, Metric.isOpen_ball, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    · rw [Metric.mem_ball, dist_zero_right, hx_sl_norm]; norm_num
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
  have hx₀_dom : h x₀ ≠ ⊤ := (hdom_iff x₀).2 hx₀_norm.le
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
  obtain ⟨lamStar₁, ⟨hlamStar₁_eq, hlamStar₁_min⟩,
      x₁, tx₁, lam₁, k₁, hx₁_0, hlam₁_0, _, hpref₁, hk₁_lt, hk₁_stop, hsol₁, _⟩ :=
    inexactAlm_total_complexity (b := b) (ε := 1 / 2) (α := 1 / 2) hh hf_conv hf_lip one_pos hbdd
      hsl (by norm_num) hD (by norm_num) (by norm_num) (by norm_num) hx₀_dom
  obtain ⟨lamStar₂, ⟨hlamStar₂_eq, hlamStar₂_min⟩,
      x₂, tx₂, lam₂, k₂, hx₂_0, hlam₂_0, _, hpref₂, hk₂_lt, hk₂_stop, hsol₂, hprimal₂, _⟩ :=
    inexactAlm_primal_complexity (b := b) (ε := 1 / 2) (α := 1 / 2) hh hf_conv hf_lip one_pos
      hbdd hsl (by norm_num) hD (by norm_num) (by norm_num) (by norm_num) hx₀_dom
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hbdd hsl (0 : ℝ)
  have hlamStar_eq_12 : lamStar₁ = lamStar₂ :=
    (huniq lamStar₁ ⟨hlamStar₁_eq, fun lam hlam ↦ by
      simpa only [zero_sub, norm_neg] using hlamStar₁_min lam hlam⟩).trans
      (huniq lamStar₂ ⟨hlamStar₂_eq, fun lam hlam ↦ by
        simpa only [zero_sub, norm_neg] using hlamStar₂_min lam hlam⟩).symm
  rw [← hlamStar_eq_12] at hpref₂ hk₂_lt hk₂_stop hsol₂
  have h0_dom : h (0 : E) ≠ ⊤ := (hdom_iff 0).2 (by simp)
  have hdual0 : linearCompositeDualObj f h A b 0 ≤ 0 :=
    (linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A b 0 h0_dom).trans_eq
      (by simp [linearLagrangian_def, TauCeti.compositeObj_def, f])
  have hprimal_ge : (1 / 8 : ℝ) ≤ linearCompositePrimalVal f h A b := by
    rw [linearCompositePrimalVal_def]
    refine le_csInf ⟨TauCeti.compositeObj f h x_sl, x_sl,
      (hdom_iff x_sl).2 (by rw [hx_sl_norm]; norm_num), hx_sl_A, rfl⟩ ?_
    rintro r ⟨z, hz_dom, hz_A, rfl⟩
    have hz_le : ‖z‖ ≤ 1 := (hdom_iff z).1 hz_dom
    have hz0 : h z = 0 := by simp only [h, hz_le, ↓reduceIte]
    have hz_sq : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 1)]
    have hz_val : z 0 = 1 / 2 := hz_A
    rw [hz_val] at hz_sq
    simp only [TauCeti.compositeObj_def, hz0, EReal.toReal_zero, add_zero, f]
    linarith
  have hlamStar_ne : lamStar₁ ≠ 0 := fun h0 ↦ by
    rw [h0] at hlamStar₁_eq
    linarith
  exact ⟨f, id, h, A, b, 1, 2, 1 / 2, 1 / 2, x₀, lamStar₁, hh, hf_conv, hf_lip, one_pos, hbdd,
    hsl, by norm_num, hD, by norm_num, by norm_num, by norm_num, hx₀_dom, hx₀_ne,
    norm_pos_iff.2 hlamStar_ne, hlamStar₁_eq,
    ⟨x₁, tx₁, lam₁, k₁, hx₁_0, hlam₁_0, hpref₁, hk₁_lt, hk₁_stop, hsol₁⟩,
    ⟨x₂, tx₂, lam₂, k₂, hx₂_0, hlam₂_0, hpref₂, hk₂_lt, hk₂_stop, hsol₂, hprimal₂⟩⟩

end AlmComplexityNonVacuity

end Papers.arxiv_2602_17878

end
