module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Ivanov Ivanov, "Optimality
   conditions via exact penalty functions", arXiv:2602.17795, https://arxiv.org/abs/2602.17795v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17795.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Degenerate Witnesses and Statement-Necessity Counterexamples

Joint-satisfiability witnesses and counterexample disproofs for Vsevolod Ivanov Ivanov,
*Optimality conditions via exact penalty functions* (`arXiv:2602.17795v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_17795.exists_exactPenalty_fritzJohn_witness_fin2`: non-degenerate 2D
  joint-satisfiability witness (`l = 2, m = 2, q = 2`) with proper closed constraint set, strict
  inclusion $S \subsetneq G$, both active and inactive inequality constraints, non-identically-zero
  $C^1$ equality constraints, penalty CQ, Abadie CQ, and the strict Fritz John condition.
- `Papers.arxiv_2602_17795.exists_strictFritzJohn_abadie_witness_fin2`: boundary-cone Abadie CQ
  witness in $\mathbf{R}^2$ (`l = 2, m = 3, q = 0`) with $T(G, 0) = C(0) = \{u \mid u_0 \ge 0,\
  u_1 = 0\}$ and strict Fritz John multipliers for all nonzero directions.
- `Papers.arxiv_2602_17795.exists_uniformStrictFritzJohn_witness_fin2`: non-degenerate 2D
  witness (`l = 2, m = 1, q = 0`) on the nonnegative quadrant with a single uniform multiplier
  vector $(\lambda_0, \lambda_1) = (2, 1)$ for all nonzero directions.
- `Papers.arxiv_2602_17795.counterexample_theorem4_1_without_nonneg`: uniform-multiplier disproof
  showing that omitting multiplier nonnegativity invalidates the sufficiency of the strict
  Fritz John condition for isolated local minimality.
- `Papers.arxiv_2602_17795.counterexample_theorem4_3_at_zero_dir`: disproof showing that the
  strict Fritz John inequality cannot hold at the zero direction $u = 0$.
- `Papers.arxiv_2602_17795.counterexample_theorem4_3_without_penaltyCQ`: disproof showing that
  the strict Fritz John condition fails for every direction and penalty parameter when the
  penalty constraint qualification is omitted.

## Source correspondence

Anchored to `PENALTY_NEW.tex` (Sections 2–4) and
`Papers/arxiv_2602_17795/README.md` (`## Formalization Notes`).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2602_17795

/-! ### 1. Calculus and Hadamard-Derivative Helpers -/

private lemma mem_posTangentConeAt_iff_exists_seq_pos_eventually {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 u) ∧ ∀ᶠ n in atTop, x + t n • w n ∈ S := by
  constructor
  · intro hu
    have : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
    have h0 : lowerHadamardDeriv (fun _ : E ↦ (0 : ℝ)) S x u < ⊤ := by
      rw [lowerHadamardDeriv_def]
      have hq : hadamardQuotient (fun _ : E ↦ (0 : ℝ)) x = fun _ ↦ (0 : EReal) := by
        ext p
        simp [hadamardQuotient_apply]
      rw [hq, (tendsto_const_nhds (x := (0 : EReal))).liminf_eq]
      exact EReal.zero_lt_top
    obtain ⟨t, w, ht_pos, ht0, hw, hS, _⟩ := exists_seq_tendsto_of_lowerHadamardDeriv_lt h0
    exact ⟨t, w, ht_pos, ht0, hw, Eventually.of_forall hS⟩
  · rintro ⟨t, w, ht_pos, ht0, hw, hS⟩
    have hle := lowerHadamardDeriv_le_of_tendsto (fun _ : E ↦ (0 : ℝ)) ht_pos ht0 hw hS
      (L := 0) (by simp)
    exact mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hle.trans_lt EReal.zero_lt_top)

private lemma mem_posTangentConeAt_iff_exists_seq_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 u) ∧ ∀ n, x + t n • w n ∈ S := by
  constructor
  · intro hu
    have : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
    have h0 : lowerHadamardDeriv (fun _ : E ↦ (0 : ℝ)) S x u < ⊤ := by
      rw [lowerHadamardDeriv_def]
      have hq : hadamardQuotient (fun _ : E ↦ (0 : ℝ)) x = fun _ ↦ (0 : EReal) := by
        ext p
        simp [hadamardQuotient_apply]
      rw [hq, (tendsto_const_nhds (x := (0 : EReal))).liminf_eq]
      exact EReal.zero_lt_top
    obtain ⟨t, w, ht_pos, ht0, hw, hS, _⟩ := exists_seq_tendsto_of_lowerHadamardDeriv_lt h0
    exact ⟨t, w, ht_pos, ht0, hw, hS⟩
  · rintro ⟨t, w, ht_pos, ht0, hw, hS⟩
    have hle := lowerHadamardDeriv_le_of_tendsto (fun _ : E ↦ (0 : ℝ)) ht_pos ht0 hw
      (Eventually.of_forall hS) (L := 0) (by simp)
    exact mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hle.trans_lt EReal.zero_lt_top)

private lemma mem_posTangentConeAt_of_mem_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {x : E} (hS : S ∈ 𝓝 x) (u : E) :
    u ∈ posTangentConeAt S x := by
  have htend : Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • u) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • u) atTop (𝓝 ((0 : ℝ) • u)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const u
    simpa only [zero_smul, add_zero] using h0.const_add x
  exact mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
    ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ u, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, htend.eventually hS⟩

private lemma mem_posTangentConeAt_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x u : E) : u ∈ posTangentConeAt (Set.univ : Set E) x :=
  mem_posTangentConeAt_of_mem_nhds Filter.univ_mem u

private lemma hasHadamardDerivWithinAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {S : Set E} {x u : E} {L : E →L[ℝ] ℝ}
    (hL : HasFDerivAt φ L x) :
    HasHadamardDerivWithinAt φ S x u (L u) := by
  rw [hasHadamardDerivWithinAt_def]
  refine Tendsto.mono_left ?_ inf_le_left
  have hlin : Tendsto (fun p : ℝ × E ↦ L p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 (L u)) :=
    (L.continuous.tendsto u).comp tendsto_snd
  have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, 0 < p.1 := tendsto_fst self_mem_nhdsWithin
  have hrem : Tendsto (fun p : ℝ × E ↦ p.1⁻¹ * (φ (x + p.1 • p.2) - φ x - L (p.1 • p.2)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := ‖u‖ + 1
    have hM : 0 < M := by positivity
    have ho := (Asymptotics.isLittleO_iff.mp hL.isLittleO) (div_pos hε hM)
    have hmap : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 x) := by
      have h0 : Tendsto (fun p : ℝ × E ↦ p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 ((0 : ℝ) • u)) :=
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst).smul tendsto_snd
      simpa only [zero_smul, add_zero] using h0.const_add x
    have hnorm_lt : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, ‖p.2‖ < M :=
      ((continuous_norm.tendsto u).comp tendsto_snd).eventually (Iio_mem_nhds (lt_add_one ‖u‖))
    filter_upwards [hmap.eventually ho, hpos, hnorm_lt] with p hp hpt hpn
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hpt]
    simp only [add_sub_cancel_left] at hp
    have hbound : p.1⁻¹ * |φ (x + p.1 • p.2) - φ x - L (p.1 • p.2)| ≤
        p.1⁻¹ * (ε / M * ‖p.1 • p.2‖) :=
      mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hpt.le)
    rw [norm_smul, Real.norm_of_nonneg hpt.le] at hbound
    have hsimp : p.1⁻¹ * (ε / M * (p.1 * ‖p.2‖)) = ε / M * ‖p.2‖ := by field_simp [hpt.ne']
    rw [hsimp] at hbound
    have hlt : ε / M * ‖p.2‖ < ε / M * M := mul_lt_mul_of_pos_left hpn (div_pos hε hM)
    have hmul : ε / M * M = ε := div_mul_cancel₀ ε hM.ne'
    linarith
  have heq : (fun p : ℝ × E ↦ p.1⁻¹ * (φ (x + p.1 • p.2) - φ x)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 u]
      fun p : ℝ × E ↦ L p.2 + p.1⁻¹ * (φ (x + p.1 • p.2) - φ x - L (p.1 • p.2)) := by
    filter_upwards [hpos] with p hpt
    rw [map_smul, smul_eq_mul]
    field_simp [hpt.ne']
    ring
  simpa only [add_zero] using (hlin.add hrem).congr' heq.symm

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (max 0 r) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun r : ℝ ↦ (max 0 r) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      simp [max_eq_left hr.le]
    simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    have hmax : max 0 r ≤ |r| := max_le (abs_nonneg r) (le_abs_self r)
    have h1 : (max 0 r) ^ 2 ≤ |r| * |r| := by
      rw [sq]
      exact mul_le_mul hmax hmax (le_max_left 0 r) (abs_nonneg r)
    have hnorm : ‖(max 0 r) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - (r - 0) • (0 : ℝ)‖ = (max 0 r) ^ 2 := by
      simp
    rw [hnorm, Real.norm_eq_abs, sub_zero]
    nlinarith [abs_nonneg r]
  · have hev : (fun r : ℝ ↦ (max 0 r) ^ 2) =ᶠ[𝓝 t] fun r : ℝ ↦ r ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      simp [max_eq_right hr.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hev

private lemma hadamardDeriv_coord_univ {l : ℕ} (k : Fin l) (x u : EuclideanSpace ℝ (Fin l)) :
    HasHadamardDerivWithinAt (fun y : EuclideanSpace ℝ (Fin l) ↦ y k) Set.univ x u (u k) := by
  simpa using hasHadamardDerivWithinAt_of_hasFDerivAt (S := Set.univ) (u := u)
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma hadamardDeriv_neg_coord_univ {l : ℕ} (k : Fin l) (x u : EuclideanSpace ℝ (Fin l)) :
    HasHadamardDerivWithinAt (fun y : EuclideanSpace ℝ (Fin l) ↦ -y k) Set.univ x u (-u k) := by
  simpa using (hadamardDeriv_coord_univ k x u).const_mul (-1)

private lemma hasHadamardDerivWithinAt_norm_zero {l : ℕ} (S : Set (EuclideanSpace ℝ (Fin l)))
    (u : EuclideanSpace ℝ (Fin l)) :
    HasHadamardDerivWithinAt (fun y : EuclideanSpace ℝ (Fin l) ↦ ‖y‖) S 0 u ‖u‖ := by
  rw [hasHadamardDerivWithinAt_def]
  refine Tendsto.mono_left ?_ inf_le_left
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin l) ↦ p.1⁻¹ * (‖0 + p.1 • p.2‖ - ‖(0 :
      EuclideanSpace ℝ (Fin l))‖)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 u] fun p ↦ ‖p.2‖ := by
    filter_upwards [tendsto_fst self_mem_nhdsWithin] with p hpt
    rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg hpt.le, ← mul_assoc,
      inv_mul_cancel₀ hpt.ne', one_mul]
  exact ((continuous_norm.tendsto u).comp tendsto_snd).congr' heq.symm

private lemma hasFDerivAt_norm_of_ne_zero {l : ℕ} {x : EuclideanSpace ℝ (Fin l)} (hx : x ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin l) →L[ℝ] ℝ,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin l) ↦ ‖y‖) L x := by
  have hsq := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y : EuclideanSpace ℝ (Fin l) ↦
      (real_inner_self_eq_norm_sq y).symm)
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  exact ⟨_, (hsqrt.comp_hasFDerivAt x hsq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y : EuclideanSpace ℝ (Fin l) ↦
      (Real.sqrt_sq (norm_nonneg y)).symm)⟩

private lemma hadamardDifferentiableOn_norm {l : ℕ} (S : Set (EuclideanSpace ℝ (Fin l))) :
    HadamardDifferentiableOn (fun y : EuclideanSpace ℝ (Fin l) ↦ ‖y‖) S := by
  intro x _ u _
  by_cases hx : x = 0
  · subst hx; exact ⟨‖u‖, hasHadamardDerivWithinAt_norm_zero S u⟩
  · obtain ⟨L, hL⟩ := hasFDerivAt_norm_of_ne_zero hx
    exact ⟨L u, hasHadamardDerivWithinAt_of_hasFDerivAt hL⟩

private lemma hasHadamardDerivWithinAt_neg_abs_coord_zero (u : EuclideanSpace ℝ (Fin 1)) :
    HasHadamardDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) Set.univ 0 u (-|u 0|) := by
  rw [hasHadamardDerivWithinAt_def]
  refine Tendsto.mono_left ?_ inf_le_left
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      p.1⁻¹ * (-|((0 : EuclideanSpace ℝ (Fin 1)) + p.1 • p.2) 0| - -|(0 :
        EuclideanSpace ℝ (Fin 1)) 0|)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 u] fun p ↦ -|p.2 0| := by
    filter_upwards [tendsto_fst self_mem_nhdsWithin] with p hpt
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, abs_zero, neg_zero,
      sub_zero, abs_mul, abs_of_pos hpt]
    field_simp [hpt.ne']
  exact (((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).neg.tendsto u).comp
    tendsto_snd).congr' heq.symm

private lemma hadamardDifferentiableOn_neg_abs_coord :
    HadamardDifferentiableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) Set.univ := by
  intro x _ u _
  rcases lt_trichotomy (x 0) 0 with hx | hx | hx
  · have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) =ᶠ[𝓝 x] fun y ↦ y 0 := by
      filter_upwards [(PiLp.continuous_apply 2 _ 0).tendsto x (Iio_mem_nhds hx)] with y hy
      simp [abs_of_neg hy]
    exact ⟨u 0, hasHadamardDerivWithinAt_of_hasFDerivAt
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_of_eventuallyEq hev)⟩
  · have hx0 : x = 0 := by ext j; fin_cases j; exact hx
    subst hx0
    exact ⟨-|u 0|, hasHadamardDerivWithinAt_neg_abs_coord_zero u⟩
  · have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) =ᶠ[𝓝 x] fun y ↦ -y 0 := by
      filter_upwards [(PiLp.continuous_apply 2 _ 0).tendsto x (Ioi_mem_nhds hx)] with y hy
      simp [abs_of_pos hy]
    exact ⟨-u 0, hasHadamardDerivWithinAt_of_hasFDerivAt
      ((-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).hasFDerivAt.congr_of_eventuallyEq hev)⟩

/-! ### 2. Non-Degenerate Joint-Satisfiability Witnesses -/

/-- Non-degenerate 2D joint-satisfiability witness (`l = 2, m = 2, q = 2`): on the proper closed
ball $X = \overline{B}(0, 3) \subset \mathbf{R}^2$, minimizing the nonsmooth $1$-Lipschitz
objective $f(x) = \|x\|$ with active inequality $g_0(x) = -\|x\|^2$, inactive inequality
$g_1(x) = \|x\|^2 - 16$, and $C^1$ equality constraints $h_0(x) = \max(0, \|x\| - 2)^2$,
$h_1(x) = \max(0, x_0 - 2)^2$ at $\bar x = 0$ satisfies $X \neq \mathbf{R}^2$, $S \subsetneq G$,
isolated local minimality, Hadamard differentiability, both penalty and Abadie constraint
qualifications, and the strict Fritz John condition for every nonzero direction. -/
theorem exists_exactPenalty_fritzJohn_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (L : NNReal),
      0 < δ ∧
      IsClosed X ∧
      X ≠ Set.univ ∧
      feasibleSet X g h ⊂ ineqSet X g ∧
      IsIsolatedLocalMinimizer f X g h xBar ∧
      LipschitzOnWith L f (normBall xBar δ ∩ X) ∧
      HadamardDifferentiableOn f X ∧
      (0 : Fin 2) ∈ activeSet g xBar ∧
      (1 : Fin 2) ∉ activeSet g xBar ∧
      (∀ i : Fin 2, HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i) ∧
        Continuous (g i)) ∧
      (∀ j : Fin 2, HadamardDifferentiableOn (h j) X ∧ LowerSemicontinuous (h j) ∧
        Continuous (h j)) ∧
      SatisfiesPenaltyCQ X g h xBar δ ∧
      SatisfiesAbadieCQ X g xBar ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
        ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
              ∑ i : activeSet g xBar,
                erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    match i with | 0 => -‖x‖ ^ 2 | 1 => ‖x‖ ^ 2 - 16
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦
    match j with | 0 => (max 0 (‖x‖ - 2)) ^ 2 | 1 => (max 0 (x 0 - 2)) ^ 2
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  have hX_ne_univ : X ≠ Set.univ := by
    intro huniv
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 : ℝ), 0]
    have hp : p ∈ X := by rw [huniv]; trivial
    have hnorm : ‖p‖ = 4 := by rw [EuclideanSpace.norm_eq]; simp [p, Fin.sum_univ_two]
    simp only [X, Metric.mem_closedBall, dist_zero_right, hnorm] at hp
    linarith
  have hssub : feasibleSet X g h ⊂ ineqSet X g := by
    refine ssubset_iff_subset_ne.mpr ⟨feasibleSet_subset_ineqSet X g h, fun heq ↦ ?_⟩
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
    have hnorm : ‖p‖ = 3 := by rw [EuclideanSpace.norm_eq]; simp [p, Fin.sum_univ_two]
    have hpG : p ∈ ineqSet X g := by
      refine ⟨by simp [X, hnorm], fun i ↦ ?_⟩
      fin_cases i
      · exact neg_nonpos.mpr (sq_nonneg _)
      · change ‖p‖ ^ 2 - 16 ≤ 0; rw [hnorm]; norm_num
    have hh0 : h 0 p = 0 := (mem_feasibleSet_iff.mp (by rwa [heq] : p ∈ feasibleSet X g h)).2.2 0
    change (max 0 (‖p‖ - 2)) ^ 2 = 0 at hh0
    rw [hnorm] at hh0
    norm_num at hh0
  have hball_sub : normBall xBar 1 ⊆ feasibleSet X g h := by
    intro x hx
    rw [mem_normBall_iff, sub_zero] at hx
    rw [mem_feasibleSet_iff]
    refine ⟨by simp only [X, Metric.mem_closedBall, dist_zero_right]; linarith, fun i ↦ ?_,
      fun j ↦ ?_⟩
    · fin_cases i
      · exact neg_nonpos.mpr (sq_nonneg _)
      · change ‖x‖ ^ 2 - 16 ≤ 0; nlinarith [norm_nonneg x]
    · fin_cases j
      · change (max 0 (‖x‖ - 2)) ^ 2 = 0
        rw [max_eq_left (by linarith)]; norm_num
      · change (max 0 (x 0 - 2)) ^ 2 = 0
        have hx0 : x 0 ≤ ‖x‖ := (le_abs_self (x 0)).trans (by simpa using PiLp.norm_apply_le x 0)
        rw [max_eq_left (by linarith)]; norm_num
  have hiso : IsIsolatedLocalMinimizer f X g h xBar :=
    ⟨hball_sub (by simp [xBar]), 1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ by simp [f, xBar]⟩
  have hfLip : LipschitzOnWith (1 : NNReal) f (normBall xBar 1 ∩ X) :=
    lipschitzWith_one_norm.lipschitzOnWith (s := normBall xBar 1 ∩ X)
  have hact0 : (0 : Fin 2) ∈ activeSet g xBar := by simp [mem_activeSet_iff, g, xBar]
  have hact1 : (1 : Fin 2) ∉ activeSet g xBar := by norm_num [mem_activeSet_iff, g, xBar]
  have hgProps : ∀ i : Fin 2,
      HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i) ∧ Continuous (g i) := by
    intro i; fin_cases i
    · have hcont : Continuous (g 0) := (continuous_norm.pow 2).neg
      exact ⟨fun x _ u _ ↦ ⟨-(2 * ⟪x - 0, u⟫_ℝ), by
        simpa [g] using (hasHadamardDerivWithinAt_norm_sub_sq 0 X x u).const_mul (-1)⟩,
        hcont.lowerSemicontinuous, hcont⟩
    · have hcont : Continuous (g 1) := (continuous_norm.pow 2).sub continuous_const
      exact ⟨fun x _ u _ ↦ ⟨2 * ⟪x - 0, u⟫_ℝ + 0, by
        simpa [g, sub_eq_add_neg] using (hasHadamardDerivWithinAt_norm_sub_sq 0 X x u).add
          (hasHadamardDerivWithinAt_const (-16) X x u)⟩,
        hcont.lowerSemicontinuous, hcont⟩
  have hhProps : ∀ j : Fin 2,
      HadamardDifferentiableOn (h j) X ∧ LowerSemicontinuous (h j) ∧ Continuous (h j) := by
    intro j; fin_cases j
    · have hcont : Continuous (h 0) :=
        (continuous_const.max (continuous_norm.sub continuous_const)).pow 2
      refine ⟨fun x _ u _ ↦ ?_, hcont.lowerSemicontinuous, hcont⟩
      by_cases hx : ‖x‖ < 2
      · have hev : h 0 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(continuous_norm.tendsto x) (Iio_mem_nhds hx)] with y hy
          simp only [mem_preimage, mem_Iio] at hy
          change (max 0 (‖y‖ - 2)) ^ 2 = 0
          rw [max_eq_left (by linarith)]; norm_num
        exact ⟨0, hasHadamardDerivWithinAt_of_hasFDerivAt
          ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev)⟩
      · have hxne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; linarith
        obtain ⟨L, hL⟩ := hasFDerivAt_norm_of_ne_zero hxne
        have hcomp := (hasDerivAt_max_zero_sq (‖x‖ - 2)).comp_hasFDerivAt x (hL.sub_const 2)
        exact ⟨_, by simpa [h, Function.comp_def] using
          hasHadamardDerivWithinAt_of_hasFDerivAt (S := X) (u := u) hcomp⟩
    · have hcont : Continuous (h 1) :=
        (continuous_const.max ((PiLp.continuous_apply 2 _ 0).sub continuous_const)).pow 2
      refine ⟨fun x _ u _ ↦ ?_, hcont.lowerSemicontinuous, hcont⟩
      have hsub := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x) |>.sub_const
        (2 : ℝ)
      have hcomp := (hasDerivAt_max_zero_sq (x 0 - 2)).comp_hasFDerivAt x hsub
      exact ⟨_, by simpa [h, Function.comp_def] using
        hasHadamardDerivWithinAt_of_hasFDerivAt (S := X) (u := u) hcomp⟩
  have hpenCQ : SatisfiesPenaltyCQ X g h xBar 1 :=
    ⟨1, zero_lt_one, fun x ⟨hxB, hxnotS⟩ ↦ False.elim (hxnotS (hball_sub hxB))⟩
  have hineq_eq : ineqSet X g = X := by
    ext x
    simp only [mem_ineqSet_iff, and_iff_left_iff_imp]
    intro hx i
    simp only [X, Metric.mem_closedBall, dist_zero_right] at hx
    fin_cases i
    · exact neg_nonpos.mpr (sq_nonneg _)
    · change ‖x‖ ^ 2 - 16 ≤ 0; nlinarith [norm_nonneg x]
  have habadie : SatisfiesAbadieCQ X g xBar := by
    rw [satisfiesAbadieCQ_iff, hineq_eq]
    ext u
    simp only [mem_linearizedCone_iff, iff_self_and]
    intro hu i hi
    fin_cases i
    · have hd : HasHadamardDerivWithinAt (g 0) X xBar u 0 := by
        simpa [g, xBar] using (hasHadamardDerivWithinAt_norm_sub_sq 0 X xBar u).const_mul (-1)
      rw [hd.hadamardDeriv_eq hu]; simp
    · exact False.elim (hact1 hi)
  have hfj : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
          0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
            ∑ i : activeSet g xBar,
              erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
    intro u hu
    refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, ?_⟩
    have htan : u ∈ posTangentConeAt X xBar :=
      mem_posTangentConeAt_of_mem_nhds (Metric.closedBall_mem_nhds 0 (by norm_num)) u
    rw [(hasHadamardDerivWithinAt_norm_zero X u).lowerHadamardDeriv_eq htan]
    simp only [erealScalarMul_zero_left, Finset.sum_const_zero, add_zero, erealScalarMul_coe,
      one_mul, EReal.coe_pos]
    exact norm_pos_iff.mpr hu
  exact ⟨f, X, g, h, xBar, 1, 1, zero_lt_one, Metric.isClosed_closedBall, hX_ne_univ, hssub,
    hiso, hfLip, hadamardDifferentiableOn_norm X, hact0, hact1, hgProps, hhProps, hpenCQ,
    habadie, hfj⟩

/-- Boundary-cone Abadie CQ witness in `EuclideanSpace ℝ (Fin 2)` (`l = 2, m = 3, q = 0`):
minimizing $f(x) = x_0$ on $X = \mathbf{R}^2$ subject to $g_0(x) = -x_0 \le 0$,
$g_1(x) = x_1 \le 0$, and $g_2(x) = -x_1 \le 0$ at $\bar x = 0$ satisfies isolated local
minimality, Lipschitz continuity, Hadamard differentiability, Abadie CQ with boundary cone
$T(G, 0) = C(0) = \{u \in \mathbf{R}^2 \mid u_0 \ge 0,\ u_1 = 0\}$, and the strict Fritz John
condition for every nonzero direction. -/
theorem exists_strictFritzJohn_abadie_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (L : NNReal),
      0 < δ ∧
      IsClosed X ∧
      IsIsolatedLocalMinimizer f X g h xBar ∧
      LipschitzOnWith L f (normBall xBar δ ∩ X) ∧
      HadamardDifferentiableOn f X ∧
      (∀ i : Fin 3, HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i)) ∧
      (∀ j : Fin 0, HadamardDifferentiableOn (h j) X) ∧
      SatisfiesAbadieCQ X g xBar ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
        ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
              ∑ i : activeSet g xBar,
                erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    match i with | 0 => -x 0 | 1 => x 1 | 2 => -x 1
  let h : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  have hfeas : xBar ∈ feasibleSet X g h := by
    rw [mem_feasibleSet_iff]
    refine ⟨trivial, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    fin_cases i <;> simp [g, xBar]
  have hiso : IsIsolatedLocalMinimizer f X g h xBar := by
    refine ⟨hfeas, 1, zero_lt_one, 1, zero_lt_one, fun x ⟨hxS, _⟩ ↦ ?_⟩
    have hx_mem := mem_feasibleSet_iff.mp hxS
    have hx0 : 0 ≤ x 0 := by simpa [g] using hx_mem.2.1 0
    have hx1 : x 1 = 0 :=
      le_antisymm (by simpa [g] using hx_mem.2.1 1) (by simpa [g] using hx_mem.2.1 2)
    have hnorm : ‖x - 0‖ = |x 0| := by
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, hx1, Real.sqrt_sq_eq_abs]
    simp only [f, xBar, PiLp.zero_apply, one_mul, hnorm, abs_of_nonneg hx0]
    linarith
  have hfLip : LipschitzOnWith (1 : NNReal) f (normBall xBar 1 ∩ X) := by
    intro x _ y _
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [f, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin 2))
  have hfDiff : HadamardDifferentiableOn f X :=
    fun x _ u _ ↦ ⟨u 0, hadamardDeriv_coord_univ 0 x u⟩
  have hgDiff : ∀ i : Fin 3, HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i) := by
    intro i; fin_cases i
    · exact ⟨fun x _ u _ ↦ ⟨-u 0, hadamardDeriv_neg_coord_univ 0 x u⟩,
        (continuous_neg.comp (PiLp.continuous_apply 2 _ 0)).lowerSemicontinuous⟩
    · exact ⟨fun x _ u _ ↦ ⟨u 1, hadamardDeriv_coord_univ 1 x u⟩,
        (PiLp.continuous_apply 2 _ 1).lowerSemicontinuous⟩
    · exact ⟨fun x _ u _ ↦ ⟨-u 1, hadamardDeriv_neg_coord_univ 1 x u⟩,
        (continuous_neg.comp (PiLp.continuous_apply 2 _ 1)).lowerSemicontinuous⟩
  have habadie : SatisfiesAbadieCQ X g xBar := by
    ext u
    simp only [mem_linearizedCone_iff]
    constructor
    · intro hu
      refine ⟨mem_posTangentConeAt_univ xBar u, fun i _ ↦ ?_⟩
      obtain ⟨t, w, ht_pos, _, hw, hG⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu
      have htan := mem_posTangentConeAt_univ xBar u
      fin_cases i
      · rw [(hadamardDeriv_neg_coord_univ 0 xBar u).hadamardDeriv_eq htan,
          EReal.coe_nonpos, neg_nonpos]
        exact ge_of_tendsto' (((PiLp.continuous_apply 2 _ 0).tendsto u).comp hw) fun n ↦
          nonneg_of_mul_nonneg_right (by simpa [g, xBar] using (hG n).2 0) (ht_pos n)
      · rw [(hadamardDeriv_coord_univ 1 xBar u).hadamardDeriv_eq htan, EReal.coe_nonpos]
        exact le_of_tendsto' (((PiLp.continuous_apply 2 _ 1).tendsto u).comp hw) fun n ↦
          nonpos_of_mul_nonpos_right (by simpa [g, xBar] using (hG n).2 1) (ht_pos n)
      · rw [(hadamardDeriv_neg_coord_univ 1 xBar u).hadamardDeriv_eq htan,
          EReal.coe_nonpos, neg_nonpos]
        exact ge_of_tendsto' (((PiLp.continuous_apply 2 _ 1).tendsto u).comp hw) fun n ↦
          nonneg_of_mul_nonneg_right (by simpa [g, xBar] using (hG n).2 2) (ht_pos n)
    · rintro ⟨_, hact⟩
      have hu0 : 0 ≤ u 0 := by
        have hd := hact 0 (by simp [mem_activeSet_iff, g, xBar])
        rwa [(hadamardDeriv_neg_coord_univ 0 xBar u).hadamardDeriv_eq
          (mem_posTangentConeAt_univ xBar u), EReal.coe_nonpos, neg_nonpos] at hd
      have hu1_le : u 1 ≤ 0 := by
        have hd := hact 1 (by simp [mem_activeSet_iff, g, xBar])
        rwa [(hadamardDeriv_coord_univ 1 xBar u).hadamardDeriv_eq
          (mem_posTangentConeAt_univ xBar u), EReal.coe_nonpos] at hd
      have hu1_ge : 0 ≤ u 1 := by
        have hd := hact 2 (by simp [mem_activeSet_iff, g, xBar])
        rwa [(hadamardDeriv_neg_coord_univ 1 xBar u).hadamardDeriv_eq
          (mem_posTangentConeAt_univ xBar u), EReal.coe_nonpos, neg_nonpos] at hd
      have hu1 : u 1 = 0 := le_antisymm hu1_le hu1_ge
      refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ u, fun _ ↦ by positivity,
          tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
          fun n ↦ ⟨trivial, fun i ↦ ?_⟩⟩
      fin_cases i
      · simp only [g, xBar, zero_add, PiLp.smul_apply, smul_eq_mul, neg_nonpos]
        exact mul_nonneg (by positivity) hu0
      · simp [g, xBar, hu1]
      · simp [g, xBar, hu1]
  have hfj : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
          0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
            ∑ i : activeSet g xBar,
              erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
    classical
    intro u hu
    have htan : u ∈ posTangentConeAt X xBar := mem_posTangentConeAt_univ xBar u
    have hact_mem : ∀ k : Fin 3, k ∈ activeSet g xBar := fun k ↦ by
      fin_cases k <;> simp [mem_activeSet_iff, g, xBar]
    have hpick : ∀ (k : Fin 3) {r : ℝ}, hadamardDeriv (g k) X xBar u = (r : EReal) → 0 < r →
        ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
              ∑ i : activeSet g xBar,
                erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
      intro k r hdk hr
      refine ⟨0, fun i ↦ if i.1 = k then 1 else 0, le_rfl,
        fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp only [erealScalarMul_zero_left, zero_add]
      rw [Fintype.sum_eq_single (⟨k, hact_mem k⟩ : activeSet g xBar) fun i hi ↦ by
        have hne : i.1 ≠ k := fun hk ↦ hi (Subtype.ext hk)
        simp [hne]]
      simp only [↓reduceIte, hdk, erealScalarMul_coe, one_mul, EReal.coe_pos]
      exact hr
    by_cases hu0_pos : 0 < u 0
    · refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, ?_⟩
      rw [(hadamardDeriv_coord_univ 0 xBar u).lowerHadamardDeriv_eq htan]
      simp [EReal.coe_pos, hu0_pos]
    · by_cases hu0_neg : u 0 < 0
      · exact hpick 0 ((hadamardDeriv_neg_coord_univ 0 xBar u).hadamardDeriv_eq htan) (by linarith)
      · have hu0_eq : u 0 = 0 := le_antisymm (not_lt.mp hu0_pos) (not_lt.mp hu0_neg)
        have hu1_ne : u 1 ≠ 0 := fun hu1_eq ↦ hu (by ext j; fin_cases j <;> assumption)
        rcases lt_or_gt_of_ne hu1_ne with hu1_neg | hu1_pos
        · exact hpick 2 ((hadamardDeriv_neg_coord_univ 1 xBar u).hadamardDeriv_eq htan)
            (by linarith)
        · exact hpick 1 ((hadamardDeriv_coord_univ 1 xBar u).hadamardDeriv_eq htan) hu1_pos
  exact ⟨f, X, g, h, xBar, 1, 1, zero_lt_one, isClosed_univ, hiso, hfLip, hfDiff, hgDiff,
    fun j ↦ Fin.elim0 j, habadie, hfj⟩

/-- Non-degenerate 2D witness for the uniform-multiplier form of Theorem 4.1 (`l = 2, m = 1,
q = 0`): on the closed nonnegative quadrant $X = \{x \in \mathbf{R}^2 \mid x_0 \ge 0,\ x_1 \ge 0\}$
with $f(x) = x_0 + x_1$ and active inequality $g_0(x) = -x_0$, the single uniform multiplier
vector $(\lambda_0, \lambda_1) = (2, 1) \ge 0$ satisfies the strict Fritz John inequality for
every nonzero direction $u \ne 0$, and $\bar x = 0$ is an isolated local minimizer. -/
theorem exists_uniformStrictFritzJohn_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)),
      IsClosed X ∧
      X ≠ Set.univ ∧
      xBar ∈ feasibleSet X g h ∧
      (0 : Fin 1) ∈ activeSet g xBar ∧
      (∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
        HadamardDifferentiableWithinAt (g i) X xBar u) ∧
      (∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
        ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
          0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
            ∑ i : activeSet g xBar,
              erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) ∧
      IsIsolatedLocalMinimizer f X g h xBar := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + x 1
  let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -x 0
  let h : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  have hX_closed : IsClosed X :=
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 1))
  have hX_ne_univ : X ≠ Set.univ := by
    intro huniv
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    have hp : p ∈ X := by rw [huniv]; trivial
    have hp0 : (0 : ℝ) ≤ -1 := hp.1
    linarith
  have hfeas : xBar ∈ feasibleSet X g h := by
    rw [mem_feasibleSet_iff]
    refine ⟨⟨le_rfl, le_rfl⟩, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    fin_cases i
    simp [g, xBar]
  have hact0 : (0 : Fin 1) ∈ activeSet g xBar := by simp [mem_activeSet_iff, g, xBar]
  have hgDiff : ∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
      HadamardDifferentiableWithinAt (g i) X xBar u := by
    intro i _ u _
    fin_cases i
    exact ⟨-u 0, (hadamardDeriv_neg_coord_univ 0 xBar u).mono_set (Set.subset_univ X)⟩
  have hstrict : ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
        0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
          ∑ i : activeSet g xBar,
            erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
    classical
    refine ⟨2, fun _ ↦ 1, by norm_num, fun _ ↦ zero_le_one, fun u hu ↦ ?_⟩
    rw [Fintype.sum_eq_single (⟨0, hact0⟩ : activeSet g xBar) fun i hi ↦
      absurd (Subtype.ext (Fin.eq_zero i.1)) hi]
    by_cases hu_tan : u ∈ posTangentConeAt X xBar
    · obtain ⟨t, w, ht_pos, _, hw, hX_seq⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu_tan
      have hu0 : 0 ≤ u 0 :=
        ge_of_tendsto' (((PiLp.continuous_apply 2 _ 0).tendsto u).comp hw) fun n ↦ by
          have hxn : 0 ≤ (xBar + t n • w n) 0 := (hX_seq n).1
          simp only [xBar, zero_add, PiLp.smul_apply, smul_eq_mul] at hxn
          exact nonneg_of_mul_nonneg_right hxn (ht_pos n)
      have hu1 : 0 ≤ u 1 :=
        ge_of_tendsto' (((PiLp.continuous_apply 2 _ 1).tendsto u).comp hw) fun n ↦ by
          have hxn : 0 ≤ (xBar + t n • w n) 1 := (hX_seq n).2
          simp only [xBar, zero_add, PiLp.smul_apply, smul_eq_mul] at hxn
          exact nonneg_of_mul_nonneg_right hxn (ht_pos n)
      have hcomb_pos : 0 < u 0 + 2 * u 1 := by
        rcases eq_or_lt_of_le hu0 with h0 | h0
        · have hu1_ne : u 1 ≠ 0 := fun h1 ↦ hu (by ext j; fin_cases j <;> simp [← h0, h1])
          have hu1_pos : 0 < u 1 := lt_of_le_of_ne hu1 hu1_ne.symm
          linarith
        · linarith
      have hf_deriv : HasHadamardDerivWithinAt f X xBar u (u 0 + u 1) :=
        ((hadamardDeriv_coord_univ 0 xBar u).add
          (hadamardDeriv_coord_univ 1 xBar u)).mono_set (Set.subset_univ X)
      have hg_deriv : HasHadamardDerivWithinAt (g 0) X xBar u (-u 0) :=
        (hadamardDeriv_neg_coord_univ 0 xBar u).mono_set (Set.subset_univ X)
      rw [hf_deriv.lowerHadamardDeriv_eq hu_tan, hg_deriv.hadamardDeriv_eq hu_tan,
        erealScalarMul_coe, erealScalarMul_coe, ← EReal.coe_add, EReal.coe_pos]
      linarith
    · rw [lowerHadamardDeriv_eq_top_of_notMem f hu_tan,
        hadamardDeriv_eq_top_of_notMem (g 0) hu_tan,
        erealScalarMul_top_of_pos (by norm_num), erealScalarMul_top_of_pos zero_lt_one]
      exact EReal.zero_lt_top
  have hiso : IsIsolatedLocalMinimizer f X g h xBar := by
    refine ⟨hfeas, 1, zero_lt_one, 1, zero_lt_one, fun x ⟨hxS, _⟩ ↦ ?_⟩
    have hxX := (mem_feasibleSet_iff.mp hxS).1
    have hx0_norm : x 0 ≤ ‖x‖ :=
      (le_abs_self (x 0)).trans (by simpa using PiLp.norm_apply_le x 0)
    have hx1_norm : x 1 ≤ ‖x‖ :=
      (le_abs_self (x 1)).trans (by simpa using PiLp.norm_apply_le x 1)
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hnorm_le : ‖x‖ ≤ x 0 + x 1 := by nlinarith [norm_nonneg x, hxX.1, hxX.2]
    simpa [f, xBar] using hnorm_le
  exact ⟨f, X, g, h, xBar, hX_closed, hX_ne_univ, hfeas, hact0, hgDiff, hstrict, hiso⟩

/-! ### 3. Counterexample Disproofs for Statement Refinements -/

/-- Disproof showing that omitting multiplier nonnegativity $\lambda_i \ge 0$ invalidates
sufficiency for isolated local minimality: on $X = \mathbf{R}$ with $f \equiv 0$,
$g_0(x) = -|x_0|$, $q = 0$, and $\bar x = 0$, the single uniform multiplier choice
$(\lambda_0, \lambda_1) = (0, -1)$ yields strict positivity for every nonzero direction $u \ne 0$
and every penalty parameter $\gamma \in \mathbf{R}$, yet $\bar x = 0$ is not an isolated local
minimizer. -/
theorem counterexample_theorem4_1_without_nonneg :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (h : Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧
      xBar ∈ feasibleSet X g h ∧
      HadamardDifferentiableOn f X ∧
      (∀ i : Fin 1, HadamardDifferentiableOn (g i) X ∧ Continuous (g i)) ∧
      (∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        ∀ u : EuclideanSpace ℝ (Fin 1), u ≠ 0 → ∀ γ : ℝ,
          0 < erealScalarMul lam0
                (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
              ∑ i : activeSet g xBar,
                erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) ∧
      ¬ IsIsolatedLocalMinimizer f X g h xBar := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -|x 0|
  let h : Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ := Fin.elim0
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  have hfeas : xBar ∈ feasibleSet X g h := by
    rw [mem_feasibleSet_iff]
    exact ⟨trivial, fun i ↦ by fin_cases i; simp [g, xBar], fun j ↦ Fin.elim0 j⟩
  have hfDiff : HadamardDifferentiableOn f X :=
    fun x _ u _ ↦ ⟨0, hasHadamardDerivWithinAt_const 0 X x u⟩
  have hgProps : ∀ i : Fin 1, HadamardDifferentiableOn (g i) X ∧ Continuous (g i) := by
    intro i; fin_cases i
    exact ⟨hadamardDifferentiableOn_neg_abs_coord,
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).neg⟩
  have hact0 : (0 : Fin 1) ∈ activeSet g xBar := by simp [mem_activeSet_iff, g, xBar]
  refine ⟨f, X, g, h, xBar, isClosed_univ, hfeas, hfDiff, hgProps, ?_, ?_⟩
  · refine ⟨0, fun _ ↦ -1, fun u hu _ ↦ ?_⟩
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext j; fin_cases j; exact h0)
    have hd : hadamardDeriv (g 0) X xBar u = ((-|u 0| : ℝ) : EReal) :=
      (hasHadamardDerivWithinAt_neg_abs_coord_zero u).hadamardDeriv_eq
        (mem_posTangentConeAt_univ xBar u)
    simp only [erealScalarMul_zero_left, zero_add]
    rw [Fintype.sum_eq_single (⟨0, hact0⟩ : activeSet g xBar) fun i hi ↦
      absurd (Subtype.ext (Fin.eq_zero i.1)) hi]
    rw [hd, erealScalarMul_coe, EReal.coe_pos]
    linarith [abs_pos.mpr hu0]
  · rintro ⟨_, A, hA, δ, hδ, hbound⟩
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ δ / 2)
    have hnorm : ‖x - xBar‖ = δ / 2 := by
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp [x, abs_of_pos hδ, Real.sqrt_sq (half_pos hδ).le]
    have hx_mem : x ∈ feasibleSet X g h ∩ normBall xBar δ := by
      refine ⟨?_, by rw [mem_normBall_iff, hnorm]; linarith⟩
      rw [mem_feasibleSet_iff]
      refine ⟨trivial, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
      fin_cases i
      change -|δ / 2| ≤ 0
      linarith [abs_nonneg (δ / 2)]
    have hle := hbound x hx_mem
    simp only [f, xBar, zero_add, hnorm] at hle
    nlinarith

/-- Disproof showing that the strict Fritz John inequality cannot hold at the zero direction
$u = 0$: even under all hypotheses of the necessary optimality theorem (including both penalty
and Abadie constraint qualifications), every nonnegative multiplier choice gives a nonpositive
extended-real linear combination at $u = 0$. -/
theorem counterexample_theorem4_3_at_zero_dir :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (L : NNReal),
      0 < δ ∧
      IsClosed X ∧
      IsIsolatedLocalMinimizer f X g h xBar ∧
      LipschitzOnWith L f (normBall xBar δ ∩ X) ∧
      HadamardDifferentiableOn f X ∧
      (∀ i : Fin 2, HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i)) ∧
      (∀ j : Fin 2, HadamardDifferentiableOn (h j) X) ∧
      SatisfiesPenaltyCQ X g h xBar δ ∧
      SatisfiesAbadieCQ X g xBar ∧
      ¬ ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
          0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar 0) +
            ∑ i : activeSet g xBar,
              erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar 0) := by
  obtain ⟨f, X, g, h, xBar, δ, L, hδ, hX, _, _, hiso, hfLip, hfDiff, _, _, hgProps, hhProps,
    hpenCQ, habadie, _⟩ := exists_exactPenalty_fritzJohn_witness_fin2
  refine ⟨f, X, g, h, xBar, δ, L, hδ, hX, hiso, hfLip, hfDiff,
    fun i ↦ ⟨(hgProps i).1, (hgProps i).2.1⟩, fun j ↦ (hhProps j).1, hpenCQ, habadie, ?_⟩
  rintro ⟨lam0, lam, hlam0, hlam, hpos⟩
  have hxBar : xBar ∈ X := feasibleSet_subset_set X g h hiso.1
  have h0_tan : (0 : EuclideanSpace ℝ (Fin 2)) ∈ posTangentConeAt X xBar :=
    mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top
      ((lowerHadamardDeriv_zero_dir_nonpos f hxBar).trans_lt EReal.zero_lt_top)
  have hf0 : erealScalarMul lam0 (lowerHadamardDeriv f X xBar 0) ≤ 0 :=
    erealScalarMul_nonpos_of_nonneg_of_nonpos hlam0 (lowerHadamardDeriv_zero_dir_nonpos f hxBar)
  have hg0 :
      ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar 0) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [((hgProps i.1).1 xBar hxBar 0 h0_tan).hadamardDeriv_eq_lowerHadamardDeriv]
    exact erealScalarMul_nonpos_of_nonneg_of_nonpos (hlam i)
      (lowerHadamardDeriv_zero_dir_nonpos (g i.1) hxBar)
  exact not_lt_of_ge (add_nonpos hf0 hg0) hpos

/-- Disproof showing that omitting the penalty constraint qualification invalidates the
necessary strict Fritz John condition: on $X = \mathbf{R}$ with $f \equiv 0$, $g_0 \equiv -1$,
$h_0(x) = x_0$, and $\bar x = 0$, every other hypothesis (including Abadie CQ and isolated local
minimality) holds, yet no nonnegative multipliers achieve strict positivity for any direction
$u \in \mathbf{R}$ or any penalty parameter $\gamma \in \mathbf{R}$. -/
theorem counterexample_theorem4_3_without_penaltyCQ :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) (L : NNReal),
      0 < δ ∧
      IsClosed X ∧
      IsIsolatedLocalMinimizer f X g h xBar ∧
      LipschitzOnWith L f (normBall xBar δ ∩ X) ∧
      HadamardDifferentiableOn f X ∧
      (∀ i : Fin 1, HadamardDifferentiableOn (g i) X ∧ Continuous (g i)) ∧
      (∀ j : Fin 1, HadamardDifferentiableOn (h j) X ∧ Continuous (h j)) ∧
      SatisfiesAbadieCQ X g xBar ∧
      ∀ (u : EuclideanSpace ℝ (Fin 1)) (γ : ℝ),
        ¬ ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            0 < erealScalarMul lam0
                  (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
                ∑ i : activeSet g xBar,
                  erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ -1
  let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  have hfeas : xBar ∈ feasibleSet X g h := by
    rw [mem_feasibleSet_iff]
    exact ⟨trivial, fun i ↦ by fin_cases i; norm_num [g], fun j ↦ by fin_cases j; simp [h, xBar]⟩
  have hiso : IsIsolatedLocalMinimizer f X g h xBar := by
    refine ⟨hfeas, 1, zero_lt_one, 1, zero_lt_one, fun x ⟨hxS, _⟩ ↦ ?_⟩
    have hxeq : x = 0 := by ext j; fin_cases j; exact (mem_feasibleSet_iff.mp hxS).2.2 0
    simp [hxeq, f, xBar]
  have hfLip : LipschitzOnWith (0 : NNReal) f (normBall xBar 1 ∩ X) :=
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  have hfDiff : HadamardDifferentiableOn f X :=
    fun x _ u _ ↦ ⟨0, hasHadamardDerivWithinAt_const 0 X x u⟩
  have hgProps : ∀ i : Fin 1, HadamardDifferentiableOn (g i) X ∧ Continuous (g i) := by
    intro i; fin_cases i
    exact ⟨fun x _ u _ ↦ ⟨0, hasHadamardDerivWithinAt_const (-1) X x u⟩, continuous_const⟩
  have hhProps : ∀ j : Fin 1, HadamardDifferentiableOn (h j) X ∧ Continuous (h j) := by
    intro j; fin_cases j
    exact ⟨fun x _ u _ ↦ ⟨u 0, hadamardDeriv_coord_univ 0 x u⟩, PiLp.continuous_apply 2 _ 0⟩
  have hact_empty : activeSet g xBar = ∅ := by
    ext i; fin_cases i; norm_num [mem_activeSet_iff, g]
  have hineq_univ : ineqSet X g = Set.univ := by
    ext x
    simp only [mem_ineqSet_iff, X, mem_univ, true_and, iff_true]
    intro i; fin_cases i; norm_num [g]
  have habadie : SatisfiesAbadieCQ X g xBar := by
    rw [satisfiesAbadieCQ_iff, hineq_univ]
    ext u
    simp [mem_linearizedCone_iff, hact_empty, X]
  refine ⟨f, X, g, h, xBar, 1, 0, zero_lt_one, isClosed_univ, hiso, hfLip, hfDiff, hgProps,
    hhProps, habadie, fun u γ ↦ ?_⟩
  rintro ⟨lam0, lam, _, _, hpos⟩
  have hhDiff : ∀ j : Fin 1, HadamardDifferentiableOn (h j) X := fun j ↦ (hhProps j).1
  have hh0 : ∀ j : Fin 1, h j xBar = 0 := fun j ↦ by fin_cases j; simp [h, xBar]
  rw [lowerHadamardDeriv_penaltyObj_eq f trivial hhDiff hh0 γ u] at hpos
  have hf0 : lowerHadamardDeriv f X xBar u = 0 := by
    simpa using (hasHadamardDerivWithinAt_const 0 X xBar u).lowerHadamardDeriv_eq
      (mem_posTangentConeAt_univ xBar u)
  have hsum0 : (∑ i : activeSet g xBar,
      erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ False.elim (by simpa [hact_empty] using i.2)
  rw [hf0, hsum0, erealScalarMul_zero_right, add_zero] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2602_17795
