module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

/-!
# Flipped-Measure S-SEG Gap Bound: Planar Expectations and Errata Counterexamples

Formalizes the complex-plane expectation recurrences and errata counterexamples for the
flipped-measure gap bound for Same-Sample Stochastic Extragradient (`S-SEG`) corresponding to
`\label{proposition:S-SEG-flipped-measure}` in `arxiv.tex`
(`arXiv:2608.06182v1`, lines 636–645):

1. **Exact planar expectation identities**: complex-plane recurrences `zExp` and `zHatExp` for
   `𝔼[x_k]` and `𝔼[xHat_k]` on unconstrained `planarSampleOp 2 0`, plus
   `integral_inner_rotJ_ergodicAvg_planar_sseg`.
2. **Errata counterexamples**:
   - `sseg_flipped_measure_noncentered_counterexample`: 1D constrained (`Set.Ici 0`) counterexample
     (`y ≠ x_0`, `HasBoundedVariance` with `σ = 1 / 10`, `N = 1`).
   - `sseg_flipped_measure_diminishing_counterexample`: 2D unconstrained `planarSampleOp 2 0`
     counterexample (`N = 49`, `γ_k = 1 / (L √(k + 1))`, `y = x_0`, `σ_* = 0`).
   - `sseg_flipped_measure_constant_counterexample`: 2D unconstrained `planarSampleOp 2 0`
     counterexample (`N = 179`, `γ_c = 1 / (L √(N + 1)) = 1 / 30`, `y = x_0`, `σ_* = 0`).

The repaired positive flipped-measure bounds `sseg_flipped_measure_constant_step` and
`sseg_flipped_measure_repaired` live in
`Papers.arxiv_2608_06182.PriorGapBoundsFlippedRepaired`.

## Source correspondence & errata

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`), lines 636–645.
`\label{proposition:S-SEG-flipped-measure}` omits the centering requirement `y = x_0` (or
`‖y - x_0‖ ≤ D`), bounded-variance/step-size constant control, and `‖x_0 - x_*‖` dependence; all
failure modes are witnessed explicitly below for `N ≥ 1`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Part 1: Exact Expectation Identity for Unconstrained Planar S-SEG -/

section PlanarExpectation

/-- Exact complex expected iterate `𝔼[z_k]` for unconstrained planar `S-SEG` on
`planarSampleOp 2 0` starting from real `(x0_r : ℂ)`. -/
def zExp (γ : ℕ → ℝ) (x0_r : ℝ) : ℕ → ℂ
  | 0 => (x0_r : ℂ)
  | k + 1 => ⟨1 + 3 * (γ k) ^ 2, -(γ k)⟩ * zExp γ x0_r k

/-- Pattern-matching definitional equality for `Papers.arxiv_2608_06182.zExp`. -/
lemma zExp_def (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) :
    zExp γ x0_r k = match k with
      | 0 => (x0_r : ℂ)
      | m + 1 => ⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩ * zExp γ x0_r m := by
  cases k <;> rfl

/-- Initial value of `Papers.arxiv_2608_06182.zExp`. -/
@[simp, grind =]
lemma zExp_zero (γ : ℕ → ℝ) (x0_r : ℝ) : zExp γ x0_r 0 = (x0_r : ℂ) := by rfl

/-- Recurrence step for `Papers.arxiv_2608_06182.zExp`. -/
@[simp, grind =]
lemma zExp_succ (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) :
    zExp γ x0_r (k + 1) = ⟨1 + 3 * (γ k) ^ 2, -(γ k)⟩ * zExp γ x0_r k := by rfl

/-- Exact complex expected extrapolated iterate `𝔼[ẑ_k]` for unconstrained planar `S-SEG` on
`planarSampleOp 2 0`. -/
def zHatExp (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) : ℂ :=
  ⟨1, -(γ k)⟩ * zExp γ x0_r k

/-- Function-level definitional equality for `Papers.arxiv_2608_06182.zHatExp`. -/
lemma zHatExp_def (γ : ℕ → ℝ) (x0_r : ℝ) :
    zHatExp γ x0_r = fun k ↦ ⟨1, -(γ k)⟩ * zExp γ x0_r k := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2608_06182.zHatExp`. -/
@[simp, grind =]
lemma zHatExp_apply (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) :
    zHatExp γ x0_r k = ⟨1, -(γ k)⟩ * zExp γ x0_r k := by rfl

/-- The mean operator of `planarSampleOp 2 0` is the skew rotation `rotJ`. -/
theorem meanOperator_planarSampleOp_two_zero :
    meanOperator (planarSampleOp 2 0) = rotJ := by
  funext x; rw [meanOperator_apply, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, ← one_div]; exact mean_planarSampleOp 2 0 x

/-- `planarSampleOp 2 0` is uniformly `Real.sqrt 5`-Lipschitz on `Set.univ`. -/
theorem isUniformLipschitzOn_planarSampleOp_two_zero :
    IsUniformLipschitzOn Set.univ (Real.sqrt 5) (planarSampleOp 2 0) :=
  ⟨Real.sqrt_pos.mpr (by norm_num), fun i x _ y _ ↦
    (lipschitz_planarSampleOp 2 0 i x y).trans_eq (by norm_num)⟩

private lemma segExtrap_univ_eq' (γ : ℕ → ℝ) (iSeq : ℕ → (ℕ → Fin 2) → Fin 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2) :
    segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω =
      segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω -
        γ k • planarSampleOp 2 0 (iSeq k ω)
          (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω) := by
  rw [segExtrap_eq]; exact GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)

private lemma segIter_univ_succ' (γ : ℕ → ℝ) (iSeq : ℕ → (ℕ → Fin 2) → Fin 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2) :
    segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) (k + 1) ω =
      segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω -
        γ k • planarSampleOp 2 0 (iSeq k ω)
          (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
            (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω) := by
  rw [segIter_succ]; exact GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)

private lemma norm_planarSampleOp_two_zero_le (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSampleOp 2 0 i y‖ ≤ Real.sqrt 5 * ‖y‖ := by
  have h := lipschitz_planarSampleOp 2 0 i y 0
  rw [planarSampleOp_zero_vec, sub_zero, sub_zero] at h
  exact h.trans_eq (by norm_num)

private lemma seg_univ_bounds' (γ : ℕ → ℝ) (iSeq : ℕ → (ℕ → Fin 2) → Fin 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∃ R : ℝ, 0 ≤ R ∧ ∀ ω,
      ‖segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω‖ ≤ R) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ ω,
      ‖segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k ω‖ ≤ R) := by
  have hstep : ∀ (g : ℝ) (i : Fin 2) (a z : EuclideanSpace ℝ (Fin 2)) {Ra Rz : ℝ},
      ‖a‖ ≤ Ra → ‖z‖ ≤ Rz → ‖a - g • planarSampleOp 2 0 i z‖ ≤ Ra + |g| * Real.sqrt 5 * Rz :=
    fun g i a z {Ra Rz} ha hz ↦ by
      have hs := (norm_planarSampleOp_two_zero_le i z).trans
        (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg 5))
      have hsm : ‖g • planarSampleOp 2 0 i z‖ ≤ |g| * (Real.sqrt 5 * Rz) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg g)
      linarith [norm_sub_le a (g • planarSampleOp 2 0 i z)]
  have hx : ∀ m : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω,
      ‖segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) m ω‖ ≤ R := fun m ↦ by
    induction m with
    | zero => exact ⟨‖x0‖, norm_nonneg _, fun _ ↦ by simp⟩
    | succ j ih =>
      obtain ⟨R, hR, hRj⟩ := ih
      refine ⟨(1 + |γ j| * Real.sqrt 5) ^ 2 * R, by positivity, fun ω ↦ ?_⟩
      have hxhat : ‖segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) j ω‖ ≤
          (1 + |γ j| * Real.sqrt 5) * R := by
        rw [segExtrap_univ_eq']; exact (hstep _ _ _ _ (hRj ω) (hRj ω)).trans_eq (by ring)
      rw [segIter_univ_succ']
      have hbd := hstep (γ j) (iSeq j ω) _ _ (hRj ω) hxhat
      have hnn : 0 ≤ |γ j| * Real.sqrt 5 * R := by positivity
      linarith [show (1 + |γ j| * Real.sqrt 5) ^ 2 * R =
        R + |γ j| * Real.sqrt 5 * ((1 + |γ j| * Real.sqrt 5) * R) + |γ j| * Real.sqrt 5 * R by
          ring]
  obtain ⟨R, hR, hRk⟩ := hx k
  exact ⟨⟨R, hR, hRk⟩, ⟨(1 + |γ k| * Real.sqrt 5) * R, by positivity, fun ω ↦ by
    rw [segExtrap_univ_eq']; exact (hstep _ _ _ _ (hRk ω) (hRk ω)).trans_eq (by ring)⟩⟩

private lemma measurable_sampleEval_fin2 {m : MeasurableSpace (ℕ → Fin 2)}
    {z : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2)} (hz : Measurable[m] z)
    {idx : (ℕ → Fin 2) → Fin 2} (hidx : Measurable[m] idx) :
    Measurable[m] (fun ω ↦ planarSampleOp 2 0 (idx ω) (z ω)) := by
  rw [show (fun ω ↦ planarSampleOp 2 0 (idx ω) (z ω)) =
      fun ω ↦ if idx ω = 0 then planarSampleOp 2 0 0 (z ω) else planarSampleOp 2 0 1 (z ω) from by
    ext ω; generalize idx ω = i; fin_cases i <;> rfl]
  exact Measurable.ite (hidx (measurableSet_singleton 0))
    ((lipschitzWith_planarSampleOp 2 0 0).continuous.measurable.comp hz)
    ((lipschitzWith_planarSampleOp 2 0 1).continuous.measurable.comp hz)

private lemma measurable_sseg_planar (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    (∀ k, Measurable[iidBitFiltration k] (x k)) ∧
      (∀ k, Measurable[iidBitFiltration (k + 1)] (xHat k)) := by
  intro iSeq x xHat
  have hex : ∀ m, Measurable[iidBitFiltration m] (x m) →
      Measurable[iidBitFiltration (m + 1)] (xHat m) := fun m hm ↦ by
    have hxm := hm.mono (iidBitFiltration.mono m.le_succ) le_rfl
    rw [show xHat m = fun ω ↦ x m ω - γ m • planarSampleOp 2 0 (iSeq m ω) (x m ω) from
      funext (segExtrap_univ_eq' γ iSeq x0 m)]
    exact hxm.sub ((measurable_sampleEval_fin2 hxm
      (measurable_iidBitFiltration_of_lt (Nat.lt_succ_self m))).const_smul (γ m))
  have hx : ∀ k, Measurable[iidBitFiltration k] (x k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ m ih =>
      have hxm := ih.mono (iidBitFiltration.mono m.le_succ) le_rfl
      rw [show x (m + 1) = fun ω ↦ x m ω - γ m • planarSampleOp 2 0 (iSeq m ω) (xHat m ω) from
        funext (segIter_univ_succ' γ iSeq x0 m)]
      exact hxm.sub ((measurable_sampleEval_fin2 (hex m ih)
        (measurable_iidBitFiltration_of_lt (Nat.lt_succ_self m))).const_smul (γ m))
  exact ⟨hx, fun k ↦ hex k (hx k)⟩

private lemma integrable_bdd_planar {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : (ℕ → Fin 2) → E} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ ω, ‖f ω‖ ≤ C) : Integrable f iidBitMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbd)

private lemma integrable_sseg_planar (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    Integrable (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k) iidBitMeasure ∧
    Integrable (segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0) k) iidBitMeasure := by
  have hm := measurable_sseg_planar γ x0
  obtain ⟨⟨Rx, _, hRx⟩, ⟨Rh, _, hRh⟩⟩ := seg_univ_bounds' γ (fun k ω ↦ ω k) x0 k
  exact ⟨integrable_bdd_planar ((hm.1 k).mono (iidBitFiltration.le k) le_rfl) hRx,
    integrable_bdd_planar ((hm.2 k).mono (iidBitFiltration.le (k + 1)) le_rfl) hRh⟩

private lemma isUnbiasedOracle_planar_sseg (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    IsUnbiasedOracle iidBitMeasure iidBitFiltration rotJ (planarSampleOp 2 0) x iSeq := by
  intro iSeq x; have hxm := (measurable_sseg_planar γ x0).1
  have hcont_rotJ : Continuous rotJ := by
    rw [← meanOperator_planarSampleOp_two_zero]
    exact continuousOn_univ.mp
      isUniformLipschitzOn_planarSampleOp_two_zero.isLipschitzOn_meanOperator.continuousOn
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ condExp_planarSampleOp_iidBitFiltration (hxm k)
      (integrable_sseg_planar γ x0 k).1⟩
  · obtain ⟨R, _, hR⟩ := (seg_univ_bounds' γ iSeq x0 k).1
    exact integrable_bdd_planar (measurable_sampleEval_fin2
        ((hxm k).mono (iidBitFiltration.le k) le_rfl) (measurable_pi_apply k))
      fun ω ↦ (norm_planarSampleOp_two_zero_le (iSeq k ω) _).trans
        (mul_le_mul_of_nonneg_left (hR ω) (Real.sqrt_nonneg 5))
  · obtain ⟨R, _, hR⟩ := (seg_univ_bounds' γ iSeq x0 k).1
    exact integrable_bdd_planar
      (hcont_rotJ.measurable.comp ((hxm k).mono (iidBitFiltration.le k) le_rfl))
      fun ω ↦ (norm_rotJ _).symm ▸ hR ω

private lemma integrable_ergodicAvg_planar (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    Integrable (fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) N) iidBitMeasure := by
  intro iSeq xHat
  change Integrable (fun ω ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), xHat k ω) iidBitMeasure
  exact (integrable_finsetSum _ fun k _ ↦ (integrable_sseg_planar γ x0 k).2).smul
    ((N + 1 : ℝ)⁻¹)

private lemma integral_iidBit_fin2_mul (k : ℕ) {z : (ℕ → Fin 2) → ℂ}
    (hz : Measurable[iidBitFiltration k] z) (c : Fin 2 → ℂ) (avg : ℂ)
    (havg : (1 / 2 : ℂ) * (c 0 + c 1) = avg)
    (hint : Integrable (fun ω ↦ c (ω k) * z ω) iidBitMeasure) :
    ∫ ω, c (ω k) * z ω ∂iidBitMeasure = avg * ∫ ω, z ω ∂iidBitMeasure := by
  let f : ℂ → Fin 2 → ℂ := fun w i ↦ c i * w
  have hf_sm : StronglyMeasurable (Function.uncurry f) := by
    rw [show Function.uncurry f = fun p : ℂ × Fin 2 ↦
        if p.2 = 0 then c 0 * p.1 else c 1 * p.1 from by ext ⟨w, i⟩; fin_cases i <;> rfl]
    exact StronglyMeasurable.ite (measurable_snd (measurableSet_singleton 0))
      (continuous_const.mul continuous_fst).stronglyMeasurable
      (continuous_const.mul continuous_fst).stronglyMeasurable
  have hce : iidBitMeasure[fun ω ↦ c (ω k) * z ω | iidBitFiltration k] =ᵐ[iidBitMeasure]
      fun ω ↦ avg * z ω := by
    filter_upwards [condExp_comp_iidBitFiltration hz hf_sm hint] with ω hω
    have heq : (1 / 2 : ℝ) • (f (z ω) 0 + f (z ω) 1) = avg * z ω := by
      dsimp only [f]; rw [Complex.real_smul, ← havg]; push_cast; ring
    change iidBitMeasure[fun ω' ↦ f (z ω') (ω' k) | iidBitFiltration k] ω = _; rw [hω, heq]
  rw [← integral_condExp (iidBitFiltration.le k), integral_congr_ae hce, integral_const_mul]

/-- Exact expected complex iterate `∫ ω, planarToComplex (x_k ω) ∂iidBitMeasure = zExp γ x0_r k`
for unconstrained planar `S-SEG` on `planarSampleOp 2 0`. -/
theorem integral_planarToComplex_ssegIter (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) :
    let x0 : EuclideanSpace ℝ (Fin 2) := planarToComplex.symm (x0_r : ℂ)
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    ∫ ω, planarToComplex (x k ω) ∂iidBitMeasure = zExp γ x0_r k := by
  intro x0 iSeq x; have hxm := (measurable_sseg_planar γ x0).1
  induction k with
  | zero =>
    simp only [x, segIter_zero, x0, LinearIsometryEquiv.apply_symm_apply, zExp_zero]
    rw [integral_const, probReal_univ, one_smul]
  | succ m ih =>
    let c : Fin 2 → ℂ := fun i ↦ ssegFactor 2 0 (signOfIdx i) (γ m) (γ m)
    have hx_eq : (fun ω ↦ planarToComplex (x (m + 1) ω)) =
        fun ω ↦ c (ω m) * planarToComplex (x m ω) := funext fun ω ↦ by
      dsimp only [x, c]; rw [segIter_univ_succ', segExtrap_univ_eq']
      exact planarToComplex_ssegStep 2 0 (ω m) (γ m) (γ m) (x m ω)
    have havg : (1 / 2 : ℂ) * (c 0 + c 1) = ⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩ := by
      apply Complex.ext <;> simp [c] <;> ring
    have hint : Integrable (fun ω ↦ c (ω m) * planarToComplex (x m ω)) iidBitMeasure :=
      hx_eq ▸ planarToComplex.toContinuousLinearMap.integrable_comp
        (integrable_sseg_planar γ x0 (m + 1)).1
    have hzm : Measurable[iidBitFiltration m] (fun ω ↦ planarToComplex (x m ω)) :=
      planarToComplex.continuous.measurable.comp (hxm m)
    rw [hx_eq, integral_iidBit_fin2_mul m hzm c ⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩ havg hint,
      ih, zExp_succ]

/-- Exact expected complex extrapolated iterate
`∫ ω, planarToComplex (xHat_k ω) ∂iidBitMeasure = zHatExp γ x0_r k`. -/
theorem integral_planarToComplex_ssegExtrap (γ : ℕ → ℝ) (x0_r : ℝ) (k : ℕ) :
    let x0 : EuclideanSpace ℝ (Fin 2) := planarToComplex.symm (x0_r : ℂ)
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    ∫ ω, planarToComplex (xHat k ω) ∂iidBitMeasure = zHatExp γ x0_r k := by
  intro x0 iSeq xHat
  let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
    (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
  let c : Fin 2 → ℂ := fun i ↦ 1 - ↑(γ k) * (↑(signOfIdx i * 2) + Complex.I)
  have hxHat_eq : (fun ω ↦ planarToComplex (xHat k ω)) =
      fun ω ↦ c (ω k) * planarToComplex (x k ω) := funext fun ω ↦ by
    dsimp only [xHat, x, c]; rw [segExtrap_univ_eq']
    simpa using planarToComplex_extrapStep 2 0 (ω k) (γ k) (x k ω)
  have havg : (1 / 2 : ℂ) * (c 0 + c 1) = ⟨1, -(γ k)⟩ := by
    apply Complex.ext <;> simp [c] <;> ring
  have hint : Integrable (fun ω ↦ c (ω k) * planarToComplex (x k ω)) iidBitMeasure :=
    hxHat_eq ▸ planarToComplex.toContinuousLinearMap.integrable_comp
      (integrable_sseg_planar γ x0 k).2
  have hzk : Measurable[iidBitFiltration k] (fun ω ↦ planarToComplex (x k ω)) :=
    planarToComplex.continuous.measurable.comp ((measurable_sseg_planar γ x0).1 k)
  rw [hxHat_eq, integral_iidBit_fin2_mul k hzk c ⟨1, -(γ k)⟩ havg hint,
    integral_planarToComplex_ssegIter, zHatExp_apply]

/-- Exact expectation of `inner ℝ (rotJ x0) (ergodicAvg xHat N - x0)` at `x0 = (x0_r, 0)` for
unconstrained planar `S-SEG` on `planarSampleOp 2 0`. -/
theorem integral_inner_rotJ_ergodicAvg_planar_sseg (γ : ℕ → ℝ) (x0_r : ℝ) (N : ℕ) :
    let x0 : EuclideanSpace ℝ (Fin 2) := planarToComplex.symm (x0_r : ℂ)
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ iSeq iSeq (fun _ ↦ x0)
    ∫ ω, inner ℝ (rotJ x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) ∂iidBitMeasure =
      x0_r * (((N + 1 : ℝ)⁻¹) * (∑ k ∈ Finset.range (N + 1), zHatExp γ x0_r k).im) := by
  intro x0 iSeq xHat
  have hpt : ∀ ω, inner ℝ (rotJ x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) =
      x0_r * (((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        (planarToComplex (xHat k ω)).im) := fun ω ↦ by
    rw [inner_sub_right, inner_rotJ_self x0, sub_zero]
    have hrot : ∀ y : EuclideanSpace ℝ (Fin 2),
        inner ℝ (rotJ x0) y = x0_r * (planarToComplex y).im := fun y ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, rotJ_apply_zero, rotJ_apply_one, planarToComplex_im,
        x0, planarToComplex_symm_apply_zero, planarToComplex_symm_apply_one,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hrot, ergodicAvg_def, map_smul, map_sum, Complex.smul_im, smul_eq_mul, Complex.im_sum]
  let imCLM : ℂ →L[ℝ] ℝ := ⟨⟨⟨Complex.im, Complex.add_im⟩, Complex.smul_im⟩, Complex.continuous_im⟩
  have hpc_int : ∀ k, Integrable (fun ω ↦ planarToComplex (xHat k ω)) iidBitMeasure := fun k ↦
    planarToComplex.toContinuousLinearMap.integrable_comp (integrable_sseg_planar γ x0 k).2
  have him_int : ∀ k, Integrable (fun ω ↦ (planarToComplex (xHat k ω)).im) iidBitMeasure :=
    fun k ↦ imCLM.integrable_comp (hpc_int k)
  have him_eq : ∀ k, ∫ ω, (planarToComplex (xHat k ω)).im ∂iidBitMeasure =
      (zHatExp γ x0_r k).im := fun k ↦ by
    change ∫ ω, imCLM (planarToComplex (xHat k ω)) ∂iidBitMeasure = imCLM (zHatExp γ x0_r k)
    rw [imCLM.integral_comp_comm (hpc_int k), integral_planarToComplex_ssegExtrap]
  simp_rw [hpt, integral_const_mul]
  rw [integral_finsetSum _ fun k _ ↦ him_int k]
  simp_rw [him_eq, Complex.im_sum]

end PlanarExpectation

/-! ### Part 2: Errata Counterexamples to `proposition:S-SEG-flipped-measure` -/

section FlippedMeasureCounterexamples

/-- Boundedness above of the flipped-measure gap image `u ↦ 𝔼[⟨F u, g - u⟩]` over
`X ∩ Metric.closedBall y D` whenever `F` is `L`-Lipschitz on `X` and `g` is integrable. -/
theorem bddAbove_expected_gap_image {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Set E} {F : E → E} {L : ℝ} (hlip : IsLipschitzOn X L F) {x0 : E} (hx0 : x0 ∈ X)
    {g : Ω → E} (hg : Integrable g μ) (y : E) (D : ℝ) :
    BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (g ω - u) ∂μ) '' (X ∩ Metric.closedBall y D)) := by
  have hL : 0 ≤ L := hlip.pos.le
  let D0 : ℝ := max D 0; let B : ℝ := L * (D0 + ‖y - x0‖) + ‖F x0‖; let R : ℝ := D0 + ‖y‖
  have hB : 0 ≤ B := by positivity
  refine ⟨∫ ω, B * (‖g ω‖ + R) ∂μ, ?_⟩
  rintro _ ⟨u, ⟨huX, huB⟩, rfl⟩
  have hu_y : ‖u - y‖ ≤ D0 :=
    (dist_eq_norm u y ▸ Metric.mem_closedBall.mp huB).trans (le_max_left D 0)
  have hFu : ‖F u‖ ≤ B := by
    have h1 := hlip.norm_sub_le huX hx0
    have h2 : ‖u - x0‖ ≤ D0 + ‖y - x0‖ :=
      (norm_sub_le_norm_sub_add_norm_sub u y x0).trans (by linarith)
    linarith [norm_le_norm_sub_add (F u) (F x0), mul_le_mul_of_nonneg_left h2 hL]
  have hu_norm : ‖u‖ ≤ R := by linarith [norm_le_norm_sub_add u y]
  refine integral_mono ((innerSL ℝ (F u)).integrable_comp (hg.sub (integrable_const u)))
    ((hg.norm.add (integrable_const R)).const_mul B) fun ω ↦ (real_inner_le_norm _ _).trans
      (mul_le_mul hFu ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hB)

/-- Non-centered 1D counterexample to the literal flipped-measure `S-SEG` gap bound on
`X = Set.Ici (0 : ℝ)` with bounded variance `σ = 1 / 10`, `σ_*^2 = 2 * (11 / 10)^2`, `y = 0`,
`D = 1`, `x_0 = 10`, at `N = 1`. -/
theorem sseg_flipped_measure_noncentered_counterexample :
    let X : Set ℝ := Set.Ici 0
    let hne : X.Nonempty := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    let hcomp : IsComplete X := isClosed_Ici.isComplete
    let hconv : Convex ℝ X := convex_Ici 0
    let F_samp : Fin 2 → ℝ → ℝ := fun i _ ↦ 1 + signOfIdx i * (1 / 10 : ℝ)
    let F : ℝ → ℝ := meanOperator F_samp
    let L : ℝ := 1
    let σ : ℝ := 1 / 10
    let σ_star_sq : ℝ :=
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ‖F_samp j 0‖ ^ 2)
    let x0 : ℝ := 10
    let y : ℝ := 0
    let D : ℝ := 1
    let γ : ℕ → ℝ := fun k ↦ 1 / (L * Real.sqrt ((k : ℝ) + 1))
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    IsClosed X ∧ Convex ℝ X ∧ X.Nonempty ∧ GameTheory.IsMonotoneOperatorOn X F ∧
      IsUniformLipschitzOn X L F_samp ∧ IsMintyVIPSol X F 0 ∧
      x0 ∈ X ∧ (0 : ℝ) ∈ X ∩ Metric.closedBall y D ∧
      σ_star_sq = 2 * (11 / 10 : ℝ) ^ 2 ∧
      IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq ∧
      HasBoundedVariance iidBitMeasure iidBitFiltration F F_samp x iSeq σ ∧
      BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) 1 - u)
        ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) ∧
      (1 / (Real.sqrt ((1 : ℕ) : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + σ_star_sq) <
        sSup ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) 1 - u)
          ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) := by
  intro X hne hcomp hconv F_samp F L σ σ_star_sq x0 y D γ iSeq x xHat
  have hF_eq : ∀ z, F z = 1 := fun z ↦ by
    simp only [F, meanOperator_apply, Fin.sum_univ_two, F_samp, signOfIdx_zero, signOfIdx_one]
    norm_num
  have hF_lip : IsLipschitzOn X L F := ⟨by norm_num, fun a _ b _ ↦ by simp [hF_eq, L]⟩
  have hσ_star_eq : σ_star_sq = 2 * (11 / 10 : ℝ) ^ 2 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ‖F_samp j 0‖ ^ 2) =
        (11 / 10 : ℝ) ^ 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> simp [F_samp, Real.norm_eq_abs] <;> norm_num
      · exact (by simp [F_samp, Real.norm_eq_abs]; norm_num : (11 / 10 : ℝ) ^ 2 ≤
          ‖F_samp 0 0‖ ^ 2).trans
          (Finset.le_sup' (fun j : Fin 2 ↦ ‖F_samp j 0‖ ^ 2) (Finset.mem_univ (0 : Fin 2)))
    dsimp only [σ_star_sq]; rw [hsup]
  have hs_int := integrable_signOfIdx_iidBitMeasure
  have hunb : IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq := by
    refine ⟨fun k ↦ (integrable_const (μ := iidBitMeasure) (1 : ℝ)).add
        ((hs_int k).mul_const (1 / 10 : ℝ)),
      fun k ↦ by simp only [hF_eq, integrable_const], fun k ↦ ?_⟩
    rw [show (fun ω ↦ F_samp (iSeq k ω) (x k ω)) =
        (fun _ ↦ (1 : ℝ)) + (1 / 10 : ℝ) • fun ω ↦ signOfIdx (iSeq k ω) from by
      ext ω; simp [F_samp, smul_eq_mul, mul_comm]]
    filter_upwards [condExp_add (integrable_const (μ := iidBitMeasure) (1 : ℝ))
        ((hs_int k).smul (1 / 10 : ℝ)) (iidBitFiltration k),
      condExp_smul (1 / 10 : ℝ) (fun ω ↦ signOfIdx (iSeq k ω)) (iidBitFiltration k),
      condExp_signOfIdx_iidBitFiltration k] with ω h1 h2 h3
    have h3' : iidBitMeasure[fun ω' ↦ signOfIdx (ω' k) | iidBitFiltration k] ω = 0 := h3
    have hcs := condExp_const (μ := iidBitMeasure) (iidBitFiltration.le k) (1 : ℝ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcs] at h1 h2
    rw [h1, h2, h3', mul_zero, add_zero, hF_eq]
  have hvar : HasBoundedVariance iidBitMeasure iidBitFiltration F F_samp x iSeq σ :=
    ⟨by norm_num [σ], fun k ↦ by simp only [hF_eq, F_samp, sub_add_cancel_left, norm_neg,
        Real.norm_eq_abs, mul_pow, sq_abs, signOfIdx_sq, one_mul, integrable_const],
      fun k ↦ by simp only [hF_eq, F_samp, sub_add_cancel_left, norm_neg, Real.norm_eq_abs,
        mul_pow, sq_abs, signOfIdx_sq, one_mul, σ]; rw [condExp_const (iidBitFiltration.le k)]⟩
  have hproj : ∀ z : ℝ, GameTheory.hilbertProjection X hne hcomp hconv z = max 0 z := fun z ↦ by
    symm; rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
    refine ⟨le_max_left 0 z, fun w hw ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_left hz, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hw hz
    · rw [max_eq_right hz, sub_self, mul_zero]
  have hγ0 : γ 0 = 1 := by simp [γ, L]
  have hγ1 : γ 1 = 1 / Real.sqrt 2 := by simp [γ, L]; norm_num
  have hxHat0_eq : xHat 0 = fun ω ↦ 9 + signOfIdx (ω 0) * (-1 / 10) := funext fun ω ↦ by
    dsimp only [xHat]; rw [segExtrap_eq, segIter_zero, hγ0, one_smul, hproj]
    have hle : 0 ≤ x0 - F_samp (iSeq 0 ω) x0 := by
      generalize iSeq 0 ω = j; fin_cases j <;> simp [F_samp, x0] <;> norm_num
    rw [max_eq_right hle]; simp [iSeq, F_samp, x0]; ring
  have hx1_eq : ∀ ω, x 1 ω = 9 - signOfIdx (ω 0) * (1 / 10) := fun ω ↦ by
    dsimp only [x]; rw [segIter_succ, segIter_zero, hγ0, one_smul, hproj]
    have hle : 0 ≤ x0 - F_samp (iSeq 0 ω) (xHat 0 ω) := by
      generalize iSeq 0 ω = j; fin_cases j <;> simp [F_samp, x0] <;> norm_num
    rw [max_eq_right hle]; simp [iSeq, F_samp, x0]; ring
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hxHat1_eq : xHat 1 = fun ω ↦ (9 + signOfIdx (ω 0) * (-1 / 10)) -
      ((1 / Real.sqrt 2) + signOfIdx (ω 1) * (1 / (10 * Real.sqrt 2))) := funext fun ω ↦ by
    dsimp only [xHat]; rw [segExtrap_eq]
    change GameTheory.hilbertProjection X hne hcomp hconv
      (x 1 ω - γ 1 • F_samp (iSeq 1 ω) (x 1 ω)) = _
    rw [hx1_eq, hγ1, hproj]
    have h0b := abs_le.mp (abs_signOfIdx (ω 0)).le
    have h1b := abs_le.mp (abs_signOfIdx (ω 1)).le
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsqrt2_gt1.le (Real.sqrt_nonneg 2)
    have hbd : 0 ≤ 9 - signOfIdx (ω 0) * (1 / 10) -
        (1 / Real.sqrt 2) • F_samp (iSeq 1 ω) (9 - signOfIdx (ω 0) * (1 / 10)) := by
      simp only [smul_eq_mul, iSeq, F_samp]; nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 2)]
    rw [max_eq_right hbd]; simp only [smul_eq_mul, iSeq, F_samp]; ring
  have haff : ∀ (a b : ℝ) (k : ℕ),
      Integrable (fun ω : ℕ → Fin 2 ↦ a + signOfIdx (ω k) * b) iidBitMeasure ∧
        ∫ ω, (a + signOfIdx (ω k) * b) ∂iidBitMeasure = a := fun a b k ↦ by
    have hsk := (hs_int k).mul_const b
    refine ⟨(integrable_const (μ := iidBitMeasure) a).add hsk, ?_⟩
    rw [integral_add (integrable_const (μ := iidBitMeasure) a) hsk, integral_const,
      probReal_univ, one_smul, integral_mul_const, integral_signOfIdx_iidBitMeasure, zero_mul,
      add_zero]
  have hxHat0_int : Integrable (xHat 0) iidBitMeasure := hxHat0_eq ▸ (haff 9 (-1 / 10) 0).1
  have hxHat1_int : Integrable (xHat 1) iidBitMeasure :=
    hxHat1_eq ▸ (haff 9 (-1 / 10) 0).1.sub (haff (1 / Real.sqrt 2) (1 / (10 * Real.sqrt 2)) 1).1
  have hint0 : ∫ ω, xHat 0 ω ∂iidBitMeasure = 9 := hxHat0_eq ▸ (haff 9 (-1 / 10) 0).2
  have hint1 : ∫ ω, xHat 1 ω ∂iidBitMeasure = 9 - 1 / Real.sqrt 2 := by
    rw [hxHat1_eq, integral_sub (haff 9 (-1 / 10) 0).1
        (haff (1 / Real.sqrt 2) (1 / (10 * Real.sqrt 2)) 1).1,
      (haff 9 (-1 / 10) 0).2, (haff (1 / Real.sqrt 2) (1 / (10 * Real.sqrt 2)) 1).2]
  have havg1_int : Integrable (fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) 1) iidBitMeasure := by
    rw [show (fun ω ↦ ergodicAvg (fun k ↦ xHat k ω) 1) =
        fun ω ↦ (1 / 2 : ℝ) • (xHat 0 ω + xHat 1 ω) from funext fun ω ↦ by
      simp only [ergodicAvg_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        smul_eq_mul]; norm_num]
    exact (hxHat0_int.add hxHat1_int).smul (1 / 2 : ℝ)
  have hbdd1 := bddAbove_expected_gap_image hF_lip (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ x0))
    havg1_int y D
  have h0_mem : (0 : ℝ) ∈ X ∩ Metric.closedBall y D :=
    ⟨Set.mem_Ici.mpr le_rfl, Metric.mem_closedBall_self (by norm_num [D])⟩
  have h1_gap : ∫ ω, inner ℝ (F 0) (ergodicAvg (fun k ↦ xHat k ω) 1 - 0) ∂iidBitMeasure =
      9 - 1 / (2 * Real.sqrt 2) := by
    simp_rw [hF_eq, sub_zero, RCLike.inner_apply, conj_trivial, mul_one, ergodicAvg_def,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul]
    rw [integral_const_mul, integral_add hxHat0_int hxHat1_int, hint0, hint1]; push_cast; ring
  refine ⟨isClosed_Ici, hconv, hne, fun a _ b _ ↦ by simp [hF_eq],
    ⟨by norm_num [L], fun i a _ b _ ↦ by dsimp only [F_samp, L]; simp⟩,
    ⟨Set.mem_Ici.mpr le_rfl, fun u hu ↦ by
      simp only [hF_eq, RCLike.inner_apply, conj_trivial, mul_one, zero_sub, neg_nonpos]; exact hu⟩,
    Set.mem_Ici.mpr (by norm_num), h0_mem, hσ_star_eq, hunb, hvar, hbdd1, ?_⟩
  have hrhs1 : (1 / (Real.sqrt ((1 : ℕ) : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + σ_star_sq) =
      292 / 100 := by rw [hσ_star_eq]; simp [L, D]; norm_num
  have hdiv2 : 1 / (2 * Real.sqrt 2) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  rw [hrhs1]; linarith [le_csSup hbdd1 ⟨0, h0_mem, h1_gap⟩]

/-! #### Verified Integer-Scaled Interval Arithmetic for Planar Counterexamples -/

private structure ZBox where
  xLo : ℤ
  xHi : ℤ
  yLo : ℤ
  yHi : ℤ
  deriving DecidableEq

private def boxScale : ℤ := 1000000

private def inBox (b : ZBox) (z : ℂ) : Prop :=
  (b.xLo : ℝ) / boxScale ≤ z.re ∧ z.re ≤ (b.xHi : ℝ) / boxScale ∧
  (b.yLo : ℝ) / boxScale ≤ z.im ∧ z.im ≤ (b.yHi : ℝ) / boxScale

private def prodIntBounds (p q r s : ℤ) : ℤ × ℤ :=
  (min (min (p * r) (p * s)) (min (q * r) (q * s)),
   max (max (p * r) (p * s)) (max (q * r) (q * s)))

private lemma mul_const_bounds (a r s v : ℝ) (hr : r ≤ v) (hs : v ≤ s) :
    min (a * r) (a * s) ≤ a * v ∧ a * v ≤ max (a * r) (a * s) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hr ha),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hs ha)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hs ha),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hr ha)⟩

private lemma prodIntBounds_spec {p q r s : ℤ} {u v : ℝ}
    (hu : (p : ℝ) / boxScale ≤ u ∧ u ≤ (q : ℝ) / boxScale)
    (hv : (r : ℝ) / boxScale ≤ v ∧ v ≤ (s : ℝ) / boxScale) :
    ((prodIntBounds p q r s).1 : ℝ) / (boxScale : ℝ) ^ 2 ≤ u * v ∧
      u * v ≤ ((prodIntBounds p q r s).2 : ℝ) / (boxScale : ℝ) ^ 2 := by
  have h1 := mul_const_bounds v ((p : ℝ) / boxScale) ((q : ℝ) / boxScale) u hu.1 hu.2
  rw [mul_comm v, mul_comm v, mul_comm v] at h1
  have hp := mul_const_bounds ((p : ℝ) / boxScale) ((r : ℝ) / boxScale)
    ((s : ℝ) / boxScale) v hv.1 hv.2
  have hq := mul_const_bounds ((q : ℝ) / boxScale) ((r : ℝ) / boxScale)
    ((s : ℝ) / boxScale) v hv.1 hv.2
  have hS2 : (0 : ℝ) ≤ (boxScale : ℝ) ^ 2 := by positivity
  have hlo : ∀ {a b : ℤ}, (prodIntBounds p q r s).1 ≤ a * b →
      ((prodIntBounds p q r s).1 : ℝ) / (boxScale : ℝ) ^ 2 ≤
        ((a : ℝ) / boxScale) * ((b : ℝ) / boxScale) := fun {a b} hab ↦
    (div_le_div_of_nonneg_right
      (by exact_mod_cast hab : ((prodIntBounds p q r s).1 : ℝ) ≤ ((a * b : ℤ) : ℝ)) hS2).trans_eq
      (by push_cast; ring)
  have hhi : ∀ {a b : ℤ}, a * b ≤ (prodIntBounds p q r s).2 →
      ((a : ℝ) / boxScale) * ((b : ℝ) / boxScale) ≤
        ((prodIntBounds p q r s).2 : ℝ) / (boxScale : ℝ) ^ 2 := fun {a b} hab ↦
    le_of_eq_of_le (by push_cast; ring) (div_le_div_of_nonneg_right
      (by exact_mod_cast hab : ((a * b : ℤ) : ℝ) ≤ ((prodIntBounds p q r s).2 : ℝ)) hS2)
  refine ⟨(le_min (le_min (hlo (min_le_of_left_le (min_le_left _ _)))
      (hlo (min_le_of_left_le (min_le_right _ _))))
    (le_min (hlo (min_le_of_right_le (min_le_left _ _)))
      (hlo (min_le_of_right_le (min_le_right _ _))))).trans
    ((min_le_min hp.1 hq.1).trans h1.1), (h1.2.trans (max_le_max hp.2 hq.2)).trans
    (max_le (max_le (hhi (le_max_of_le_left (le_max_left _ _)))
      (hhi (le_max_of_le_left (le_max_right _ _))))
    (max_le (hhi (le_max_of_le_right (le_max_left _ _)))
      (hhi (le_max_of_le_right (le_max_right _ _)))))⟩

private lemma ediv_int_le_div (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b :=
  (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by
    exact_mod_cast (by have := Int.ediv_mul_add_emod a b; have := Int.emod_nonneg a hb.ne'; omega :
      a / b * b ≤ a))

private lemma div_le_ceil_ediv_int (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a + b - 1) / b : ℤ) : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by
    exact_mod_cast (by
      have := Int.ediv_mul_add_emod (a + b - 1) b
      have := Int.emod_lt_of_pos (a + b - 1) hb; omega : a ≤ (a + b - 1) / b * b))

private def stepBox (b : ZBox) (aLo aHi bLo bHi : ℤ) : ZBox :=
  let ax := prodIntBounds aLo aHi b.xLo b.xHi; let by_ := prodIntBounds bLo bHi b.yLo b.yHi
  let ay := prodIntBounds aLo aHi b.yLo b.yHi; let bx := prodIntBounds bLo bHi b.xLo b.xHi
  ⟨(ax.1 - by_.2) / boxScale, (ax.2 - by_.1 + boxScale - 1) / boxScale,
   (ay.1 + bx.1) / boxScale, (ay.2 + bx.2 + boxScale - 1) / boxScale⟩

private lemma inBox_stepBox {b : ZBox} {w z : ℂ} {aLo aHi bLo bHi : ℤ} (hb : inBox b z)
    (hwa : (aLo : ℝ) / boxScale ≤ w.re ∧ w.re ≤ (aHi : ℝ) / boxScale)
    (hwb : (bLo : ℝ) / boxScale ≤ w.im ∧ w.im ≤ (bHi : ℝ) / boxScale) :
    inBox (stepBox b aLo aHi bLo bHi) (w * z) := by
  rcases prodIntBounds_spec hwa ⟨hb.1, hb.2.1⟩ with ⟨hax1, hax2⟩
  rcases prodIntBounds_spec hwb ⟨hb.2.2.1, hb.2.2.2⟩ with ⟨hby1, hby2⟩
  rcases prodIntBounds_spec hwa ⟨hb.2.2.1, hb.2.2.2⟩ with ⟨hay1, hay2⟩
  rcases prodIntBounds_spec hwb ⟨hb.1, hb.2.1⟩ with ⟨hbx1, hbx2⟩
  have hS : (0 : ℤ) < boxScale := by norm_num [boxScale]
  have hSr : (0 : ℝ) < boxScale := by norm_num [boxScale]
  have hfl : ∀ m : ℤ, ((m / boxScale : ℤ) : ℝ) / boxScale ≤ (m : ℝ) / (boxScale : ℝ) ^ 2 :=
    fun m ↦ (div_le_div_of_nonneg_right (ediv_int_le_div m boxScale hS) hSr.le).trans_eq (by ring)
  have hcl : ∀ m : ℤ, (m : ℝ) / (boxScale : ℝ) ^ 2 ≤
      (((m + boxScale - 1) / boxScale : ℤ) : ℝ) / boxScale := fun m ↦ le_of_eq_of_le (by ring)
    (div_le_div_of_nonneg_right (div_le_ceil_ediv_int m boxScale hS) hSr.le)
  dsimp only [inBox, stepBox]; simp only [Complex.mul_re, Complex.mul_im]
  refine ⟨(hfl _).trans (by push_cast; rw [sub_div]; linarith),
    (by push_cast; rw [sub_div]; linarith : _ ≤ _).trans (hcl _),
    (hfl _).trans (by push_cast; rw [add_div]; linarith),
    (by push_cast; rw [add_div]; linarith : _ ≤ _).trans (hcl _)⟩

private def diminishingSqrtCert : List ℕ :=
  [2236, 3162, 3872, 4472, 5000, 5477, 5916, 6324, 6708, 7071, 7416, 7745, 8062, 8366, 8660,
   8944, 9219, 9486, 9746, 10000, 10246, 10488, 10723, 10954, 11180, 11401, 11618, 11832, 12041,
   12247, 12449, 12649, 12845, 13038, 13228, 13416, 13601, 13784, 13964, 14142, 14317, 14491,
   14662, 14832, 15000, 15165, 15329, 15491, 15652, 15811]

private lemma diminishingSqrtCert_ok : ∀ k < 50,
    let c := diminishingSqrtCert[k]?.getD 1
    0 < c ∧ c ^ 2 ≤ 5000000 * (k + 1) ∧ 5000000 * (k + 1) < (c + 1) ^ 2 := by
  have h : ((List.range 50).all fun k ↦ let c := diminishingSqrtCert[k]?.getD 1
      0 < c && c ^ 2 ≤ 5000000 * (k + 1) && 5000000 * (k + 1) < (c + 1) ^ 2) = true := by decide
  intro k hk; have hall := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall; exact ⟨hall.1.1, hall.1.2, hall.2⟩

private def stepDimBox (k : ℕ) (st : ZBox × ℤ) : ZBox × ℤ :=
  let c : ℤ := (diminishingSqrtCert[k]?.getD 1 : ℤ)
  let gLo : ℤ := (1000 * boxScale) / (c + 1); let gHi : ℤ := (1000 * boxScale + c - 1) / c
  let hat := stepBox st.1 boxScale boxScale (-gHi) (-gLo)
  let aLo : ℤ := boxScale + (3 * gLo * gLo) / boxScale
  let aHi : ℤ := boxScale + (3 * gHi * gHi + boxScale - 1) / boxScale
  (stepBox st.1 aLo aHi (-gHi) (-gLo), st.2 + hat.yLo)

private def runDimBox : ℕ → ZBox × ℤ
  | 0 => (⟨boxScale, boxScale, 0, 0⟩, 0)
  | k + 1 => stepDimBox k (runDimBox k)

private lemma runDimBox_sum_ge : 209699201 ≤ (runDimBox 50).2 := by decide

private def stepConstBox (st : ZBox × ℤ) : ZBox × ℤ :=
  let hat := stepBox st.1 boxScale boxScale (-33334) (-33333)
  (stepBox st.1 1003333 1003334 (-33334) (-33333), st.2 + hat.yLo)

private def iterConstBox : ℕ → ZBox × ℤ → ZBox × ℤ
  | 0, st => st
  | k + 1, st => stepConstBox (iterConstBox k st)

private def constBox0 : ZBox × ℤ := (⟨10 * boxScale, 10 * boxScale, 0, 0⟩, 0)

private lemma runConstBox_sum_ge : 291798535 ≤ (iterConstBox 180 constBox0).2 := by
  decide +kernel

private lemma runDimBox_spec (k : ℕ) (hk : k ≤ 50) :
    let γ : ℕ → ℝ := fun j ↦ 1 / (Real.sqrt 5 * Real.sqrt ((j : ℝ) + 1))
    inBox (runDimBox k).1 (zExp γ 1 k) ∧
      ((runDimBox k).2 : ℝ) / boxScale ≤ ∑ j ∈ Finset.range k, (zHatExp γ 1 j).im := by
  intro γ; induction k with
  | zero => simp [runDimBox, inBox]; norm_num [boxScale]
  | succ m ih =>
    obtain ⟨hb, hacc⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hc_pos, hc_lo, hc_hi⟩ := diminishingSqrtCert_ok m hk
    set cn : ℕ := diminishingSqrtCert[m]?.getD 1; set c : ℤ := (cn : ℤ)
    set gLo : ℤ := (1000 * boxScale) / (c + 1); set gHi : ℤ := (1000 * boxScale + c - 1) / c
    have hc_pos_r : (0 : ℝ) < cn := by exact_mod_cast hc_pos
    have hS : (0 : ℤ) < boxScale := by norm_num [boxScale]
    have hSr : (0 : ℝ) < boxScale := by norm_num [boxScale]
    have hγ_eq : γ m = 1000 / Real.sqrt (5000000 * ((m : ℝ) + 1)) := by
      have hrad : (Real.sqrt 5 * Real.sqrt ((m : ℝ) + 1)) * 1000 =
          Real.sqrt (5000000 * ((m : ℝ) + 1)) := by
        rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      dsimp only [γ]; rw [← hrad]; field_simp
    have hγ_lo : (1000 : ℝ) / ((cn : ℝ) + 1) ≤ γ m := hγ_eq ▸ div_le_div_of_nonneg_left
      (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      ((Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hc_hi)).le
    have hγ_hi : γ m ≤ 1000 / (cn : ℝ) := hγ_eq ▸ div_le_div_of_nonneg_left (by norm_num)
      hc_pos_r (Real.le_sqrt_of_sq_le (by exact_mod_cast hc_lo))
    have hgLo_le : (gLo : ℝ) / boxScale ≤ γ m := by
      have h := ediv_int_le_div (1000 * boxScale) (c + 1) (by omega); push_cast [c] at h ⊢
      exact ((div_le_div_of_nonneg_right h hSr.le).trans_eq (by field_simp [hSr.ne'])).trans hγ_lo
    have hle_gHi : γ m ≤ (gHi : ℝ) / boxScale := by
      have h := div_le_ceil_ediv_int (1000 * boxScale) c (by omega); push_cast [c] at h ⊢
      exact hγ_hi.trans (le_of_eq_of_le (by field_simp [hSr.ne'])
        (div_le_div_of_nonneg_right h hSr.le))
    have hgLo_nn : 0 ≤ (gLo : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (by norm_num [boxScale]) (by omega)
    have hgLo_sq := pow_le_pow_left₀ (div_nonneg hgLo_nn hSr.le) hgLo_le 2
    have hgHi_sq := pow_le_pow_left₀ (by dsimp only [γ]; positivity) hle_gHi 2
    let aLo : ℤ := boxScale + (3 * gLo * gLo) / boxScale
    let aHi : ℤ := boxScale + (3 * gHi * gHi + boxScale - 1) / boxScale
    have haLo_le : (aLo : ℝ) / boxScale ≤ 1 + 3 * (γ m) ^ 2 := by
      have h1 := (div_le_div_of_nonneg_right (ediv_int_le_div (3 * gLo * gLo) boxScale hS)
        hSr.le).trans_eq (by push_cast; ring : ((3 * gLo * gLo : ℤ) : ℝ) / boxScale / boxScale =
          3 * ((gLo : ℝ) / boxScale) ^ 2)
      have h2 : (aLo : ℝ) / boxScale = 1 + (((3 * gLo * gLo) / boxScale : ℤ) : ℝ) / boxScale := by
        dsimp only [aLo]; push_cast; rw [add_div, div_self hSr.ne']
      linarith
    have hle_aHi : 1 + 3 * (γ m) ^ 2 ≤ (aHi : ℝ) / boxScale := by
      have h1 := le_of_eq_of_le (by push_cast; ring : 3 * ((gHi : ℝ) / boxScale) ^ 2 =
          ((3 * gHi * gHi : ℤ) : ℝ) / boxScale / boxScale)
        (div_le_div_of_nonneg_right (div_le_ceil_ediv_int (3 * gHi * gHi) boxScale hS) hSr.le)
      have h2 : (aHi : ℝ) / boxScale =
          1 + (((3 * gHi * gHi + boxScale - 1) / boxScale : ℤ) : ℝ) / boxScale := by
        dsimp only [aHi]; push_cast; rw [add_div, div_self hSr.ne']
      linarith
    have hwb : ((-gHi : ℤ) : ℝ) / boxScale ≤ (⟨1, -(γ m)⟩ : ℂ).im ∧
        (⟨1, -(γ m)⟩ : ℂ).im ≤ ((-gLo : ℤ) : ℝ) / boxScale := by
      simp only [Int.cast_neg, neg_div]; exact ⟨neg_le_neg hle_gHi, neg_le_neg hgLo_le⟩
    have hhat := inBox_stepBox hb (w := ⟨1, -(γ m)⟩)
      ⟨by rw [div_self hSr.ne'], by rw [div_self hSr.ne']⟩ hwb
    have hstep := inBox_stepBox hb (w := ⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩) ⟨haLo_le, hle_aHi⟩ hwb
    change inBox (stepDimBox m (runDimBox m)).1 (zExp γ 1 (m + 1)) ∧
      ((stepDimBox m (runDimBox m)).2 : ℝ) / boxScale ≤ _
    refine ⟨by simpa [stepDimBox, zExp_succ] using hstep, ?_⟩
    rw [Finset.sum_range_succ, show (stepDimBox m (runDimBox m)).2 =
        (runDimBox m).2 + (stepBox (runDimBox m).1 boxScale boxScale (-gHi) (-gLo)).yLo from rfl,
      Int.cast_add, add_div]
    exact add_le_add hacc (by simpa [zHatExp_apply] using hhat.2.2.1)

private lemma iterConstBox_spec (k : ℕ) :
    let γ : ℕ → ℝ := fun _ ↦ 1 / 30
    inBox (iterConstBox k constBox0).1 (zExp γ 10 k) ∧
      ((iterConstBox k constBox0).2 : ℝ) / boxScale ≤
        ∑ j ∈ Finset.range k, (zHatExp γ 10 j).im := by
  intro γ; induction k with
  | zero => simp [iterConstBox, constBox0, inBox]; norm_num [boxScale]
  | succ m ih =>
    obtain ⟨hb, hacc⟩ := ih
    have hSr : (0 : ℝ) < boxScale := by norm_num [boxScale]
    have ha : ((1003333 : ℤ) : ℝ) / boxScale ≤ (⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩ : ℂ).re ∧
        (⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩ : ℂ).re ≤ ((1003334 : ℤ) : ℝ) / boxScale := by
      dsimp only [γ]; norm_num [boxScale]
    have hb_im : ((-33334 : ℤ) : ℝ) / boxScale ≤ (⟨1, -(γ m)⟩ : ℂ).im ∧
        (⟨1, -(γ m)⟩ : ℂ).im ≤ ((-33333 : ℤ) : ℝ) / boxScale := by
      dsimp only [γ]; norm_num [boxScale]
    have hhat := inBox_stepBox hb (w := ⟨1, -(γ m)⟩)
      ⟨by rw [div_self hSr.ne'], by rw [div_self hSr.ne']⟩ hb_im
    have hstep := inBox_stepBox hb (w := ⟨1 + 3 * (γ m) ^ 2, -(γ m)⟩) ha hb_im
    change inBox (stepConstBox (iterConstBox m constBox0)).1 (zExp γ 10 (m + 1)) ∧
      ((stepConstBox (iterConstBox m constBox0)).2 : ℝ) / boxScale ≤ _
    refine ⟨by simpa [stepConstBox, zExp_succ] using hstep, ?_⟩
    rw [Finset.sum_range_succ, show (stepConstBox (iterConstBox m constBox0)).2 =
        (iterConstBox m constBox0).2 +
          (stepBox (iterConstBox m constBox0).1 boxScale boxScale (-33334) (-33333)).yLo from
        rfl, Int.cast_add, add_div]
    exact add_le_add hacc (by simpa [zHatExp_apply] using hhat.2.2.1)

/-- Planar diminishing-step counterexample to the literal flipped-measure `S-SEG` gap bound on
`X = Set.univ` with `F_samp = planarSampleOp 2 0`, `L = √5`, `σ_* = 0`, `x_0 = y = (1, 0)`,
`D = 1`, `N = 49`, and `γ_k = 1 / (L √(k + 1))`. -/
theorem sseg_flipped_measure_diminishing_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let hne : X.Nonempty := Set.univ_nonempty
    let hcomp : IsComplete X := isClosed_univ.isComplete
    let hconv : Convex ℝ X := convex_univ
    let F_samp := planarSampleOp 2 0
    let F := meanOperator F_samp
    let L : ℝ := Real.sqrt 5
    let x0 : EuclideanSpace ℝ (Fin 2) := planarToComplex.symm 1
    let y := x0
    let D : ℝ := 1
    let N : ℕ := 49
    let γ : ℕ → ℝ := fun k ↦ 1 / (L * Real.sqrt ((k : ℝ) + 1))
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    IsClosed X ∧ Convex ℝ X ∧ X.Nonempty ∧ GameTheory.IsMonotoneOperatorOn X F ∧
      IsUniformLipschitzOn X L F_samp ∧
      IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq ∧
      IsMintyVIPSol X F 0 ∧ (∀ i : Fin 2, F_samp i 0 = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ X ∩ Metric.closedBall y D ∧
      BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
        ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) ∧
      (1 / (Real.sqrt (N : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + 2 * L ^ 2 * D ^ 2) <
        sSup ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
          ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) := by
  intro X hne hcomp hconv F_samp F L x0 y D N γ iSeq x xHat
  have hmono : GameTheory.IsMonotoneOperatorOn X F := by
    dsimp only [F, F_samp]; rw [meanOperator_planarSampleOp_two_zero]
    exact isMonotoneOperatorOn_rotJ
  have hunb : IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq := by
    dsimp only [F, F_samp, iSeq, x]; rw [meanOperator_planarSampleOp_two_zero]
    exact isUnbiasedOracle_planar_sseg γ x0
  have hsol : IsMintyVIPSol X F 0 := ⟨Set.mem_univ _, fun u _ ↦ by
    dsimp only [F, F_samp]; rw [meanOperator_planarSampleOp_two_zero]
    exact (rotJ_unique_minty_sol 0).mpr rfl u⟩
  have hzero : ∀ i : Fin 2, F_samp i 0 = 0 := planarSampleOp_zero_vec 2 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X ∩ Metric.closedBall y D := by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_left, ← norm_planarToComplex]; simp [y, x0, D]
  have hx0_mem : x0 ∈ X ∩ Metric.closedBall y D :=
    ⟨Set.mem_univ _, Metric.mem_closedBall_self (by norm_num [D])⟩
  have hxHat_eq : xHat = segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0) := rfl
  have hbdd : BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
      ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) := by
    rw [hxHat_eq]; dsimp only [X, F, F_samp]
    exact bddAbove_expected_gap_image
      isUniformLipschitzOn_planarSampleOp_two_zero.isLipschitzOn_meanOperator
      (x0 := (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ _)
      (integrable_ergodicAvg_planar γ x0 N) y D
  have hx0_gap : ∫ ω, inner ℝ (F x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) ∂iidBitMeasure =
      (((N : ℝ) + 1)⁻¹) * (∑ k ∈ Finset.range (N + 1), zHatExp γ 1 k).im := by
    rw [hxHat_eq]; dsimp only [F, F_samp, x0]
    rw [meanOperator_planarSampleOp_two_zero, ← Complex.ofReal_one]
    exact (integral_inner_rotJ_ergodicAvg_planar_sseg γ 1 N).trans (by norm_cast; rw [one_mul])
  have hsum_lb : (209699201 : ℝ) / 1000000 ≤ ∑ k ∈ Finset.range (N + 1), (zHatExp γ 1 k).im := by
    have hSr : (0 : ℝ) < boxScale := by norm_num [boxScale]
    have hcert : (209699201 : ℝ) / boxScale ≤ ((runDimBox 50).2 : ℝ) / boxScale :=
      div_le_div_of_nonneg_right (by exact_mod_cast runDimBox_sum_ge) hSr.le
    have hspec : ((runDimBox 50).2 : ℝ) / boxScale ≤
        ∑ j ∈ Finset.range (N + 1), (zHatExp γ 1 j).im := by
      rw [show N + 1 = 50 from rfl]; dsimp only [γ, L]; exact (runDimBox_spec 50 le_rfl).2
    rw [show (1000000 : ℝ) = boxScale by norm_num [boxScale]]; exact hcert.trans hspec
  have hlhs_lb : (4 : ℝ) <
      ∫ ω, inner ℝ (F x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) ∂iidBitMeasure := by
    rw [hx0_gap, Complex.im_sum, show ((N : ℝ) + 1) = 50 by norm_num [N]]; linarith
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrhs_lt : (1 / (Real.sqrt (N : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + 2 * L ^ 2 * D ^ 2) < 1 := by
    rw [show Real.sqrt (N : ℝ) = 7 by
      rw [show (N : ℝ) = 7 ^ 2 by norm_num [N], Real.sqrt_sq (by norm_num)],
      Real.sq_sqrt (by norm_num)]; dsimp only [D]
    have hinv : 1 / (7 * L) < 1 / 14 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    nlinarith
  refine ⟨isClosed_univ, convex_univ, Set.univ_nonempty, hmono,
    isUniformLipschitzOn_planarSampleOp_two_zero, hunb, hsol, hzero, h0_mem, hbdd, ?_⟩
  exact (hrhs_lt.trans (by norm_num : (1 : ℝ) < 4)).trans
    (hlhs_lb.trans_le (le_csSup hbdd ⟨x0, hx0_mem, rfl⟩))

/-- Planar constant-step counterexample to the literal flipped-measure `S-SEG` gap bound on
`X = Set.univ` with `F_samp = planarSampleOp 2 0`, `L = √5`, `σ_* = 0`, `x_0 = y = (10, 0)`,
`D = 1`, `N = 179`, and `γ_c = 1 / (L √(N + 1)) = 1 / 30`. -/
theorem sseg_flipped_measure_constant_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let hne : X.Nonempty := Set.univ_nonempty
    let hcomp : IsComplete X := isClosed_univ.isComplete
    let hconv : Convex ℝ X := convex_univ
    let F_samp := planarSampleOp 2 0
    let F := meanOperator F_samp
    let L : ℝ := Real.sqrt 5
    let x0 : EuclideanSpace ℝ (Fin 2) := planarToComplex.symm 10
    let y := x0
    let D : ℝ := 1
    let N : ℕ := 179
    let γ_c : ℝ := 1 / (L * Real.sqrt ((N : ℝ) + 1))
    let γ : ℕ → ℝ := fun _ ↦ γ_c
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap X hne hcomp hconv F_samp γ γ iSeq iSeq (fun _ ↦ x0)
    IsClosed X ∧ Convex ℝ X ∧ X.Nonempty ∧ GameTheory.IsMonotoneOperatorOn X F ∧
      IsUniformLipschitzOn X L F_samp ∧
      IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq ∧
      IsMintyVIPSol X F 0 ∧ (∀ i : Fin 2, F_samp i 0 = 0) ∧
      γ_c = 1 / 30 ∧
      BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
        ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) ∧
      (1 / (Real.sqrt (N : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + 2 * L ^ 2 * D ^ 2) <
        sSup ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
          ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) := by
  intro X hne hcomp hconv F_samp F L x0 y D N γ_c γ iSeq x xHat
  have hγc : γ_c = 1 / 30 := by
    have hmul : L * Real.sqrt ((N : ℝ) + 1) = 30 := by
      dsimp only [L, N]
      rw [← Real.sqrt_mul (by norm_num),
        show (5 : ℝ) * ((179 : ℕ) + 1) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [γ_c]; rw [hmul]
  have hγ_fun : γ = fun _ ↦ 1 / 30 := funext fun _ ↦ hγc
  have hmono : GameTheory.IsMonotoneOperatorOn X F := by
    dsimp only [F, F_samp]; rw [meanOperator_planarSampleOp_two_zero]
    exact isMonotoneOperatorOn_rotJ
  have hunb : IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq := by
    dsimp only [F, F_samp, iSeq, x]; rw [meanOperator_planarSampleOp_two_zero]
    exact isUnbiasedOracle_planar_sseg γ x0
  have hsol : IsMintyVIPSol X F 0 := ⟨Set.mem_univ _, fun u _ ↦ by
    dsimp only [F, F_samp]; rw [meanOperator_planarSampleOp_two_zero]
    exact (rotJ_unique_minty_sol 0).mpr rfl u⟩
  have hzero : ∀ i : Fin 2, F_samp i 0 = 0 := planarSampleOp_zero_vec 2 0
  have hx0_mem : x0 ∈ X ∩ Metric.closedBall y D :=
    ⟨Set.mem_univ _, Metric.mem_closedBall_self (by norm_num [D])⟩
  have hxHat_eq : xHat = segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      (planarSampleOp 2 0) γ γ (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0) := rfl
  have hbdd : BddAbove ((fun u ↦ ∫ ω, inner ℝ (F u) (ergodicAvg (fun k ↦ xHat k ω) N - u)
      ∂iidBitMeasure) '' (X ∩ Metric.closedBall y D)) := by
    rw [hxHat_eq]; dsimp only [X, F, F_samp]
    exact bddAbove_expected_gap_image
      isUniformLipschitzOn_planarSampleOp_two_zero.isLipschitzOn_meanOperator
      (x0 := (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ _)
      (integrable_ergodicAvg_planar γ x0 N) y D
  have hx0_gap : ∫ ω, inner ℝ (F x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) ∂iidBitMeasure =
      10 * (((N : ℝ) + 1)⁻¹ * (∑ k ∈ Finset.range (N + 1), zHatExp γ 10 k).im) := by
    rw [hxHat_eq]; dsimp only [F, F_samp, x0]
    rw [meanOperator_planarSampleOp_two_zero, show (10 : ℂ) = ((10 : ℝ) : ℂ) from by norm_num]
    exact (integral_inner_rotJ_ergodicAvg_planar_sseg γ 10 N).trans (by norm_cast)
  have hsum_lb : (291798535 : ℝ) / 1000000 ≤
      ∑ k ∈ Finset.range (N + 1), (zHatExp γ 10 k).im := by
    rw [hγ_fun]
    have hSr : (0 : ℝ) < boxScale := by norm_num [boxScale]
    have hcert : (291798535 : ℝ) / boxScale ≤ ((iterConstBox 180 constBox0).2 : ℝ) / boxScale :=
      div_le_div_of_nonneg_right (by exact_mod_cast runConstBox_sum_ge) hSr.le
    have hspec : ((iterConstBox 180 constBox0).2 : ℝ) / boxScale ≤
        ∑ j ∈ Finset.range (N + 1), (zHatExp (fun _ ↦ 1 / 30) 10 j).im := by
      rw [show N + 1 = 180 from rfl]; exact (iterConstBox_spec 180).2
    rw [show (1000000 : ℝ) = boxScale by norm_num [boxScale]]; exact hcert.trans hspec
  have hlhs_lb : (16 : ℝ) <
      ∫ ω, inner ℝ (F x0) (ergodicAvg (fun k ↦ xHat k ω) N - x0) ∂iidBitMeasure := by
    rw [hx0_gap, Complex.im_sum, show ((N : ℝ) + 1) = 180 by norm_num [N]]; linarith
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt179_gt13 : (13 : ℝ) < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [N]
  have hrhs_lt : (1 / (Real.sqrt (N : ℝ) * L)) * (L ^ 2 * D ^ 2 / 2 + 2 * L ^ 2 * D ^ 2) < 1 := by
    rw [Real.sq_sqrt (by norm_num)]; dsimp only [D]
    have hinv : 1 / (Real.sqrt (N : ℝ) * L) < 1 / 26 :=
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    nlinarith
  refine ⟨isClosed_univ, convex_univ, Set.univ_nonempty, hmono,
    isUniformLipschitzOn_planarSampleOp_two_zero, hunb, hsol, hzero, hγc, hbdd, ?_⟩
  exact (hrhs_lt.trans (by norm_num : (1 : ℝ) < 16)).trans
    (hlhs_lb.trans_le (le_csSup hbdd ⟨x0, hx0_mem, rfl⟩))

end FlippedMeasureCounterexamples

end Papers.arxiv_2608_06182
