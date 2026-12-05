module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2606_18433.RefutedMarkov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Refutation of Section 5 Neumann Integral-PDE Representation (`arXiv:2606.18433`)

Formalizes standard-Lean-axiom refutations of Section 5 Proposition 2 (`\label{ipde}`,
`\label{representation}`, lines 399–443) of Mohammed Elhachemy, *On a class of Reflected
Mean-Field Stochastic Differential Equations with jumps* (`arXiv:2606.18433`), together with joint
non-vacuity witnesses:

* `Papers.«arxiv-2606.18433».not_sec5_prop2_cadlag_A`: refutes Section 5 Proposition 2 for
  deterministic coefficients and càdlàg `A` via non-uniqueness of exterior values in `\eqref{ipde}`.
* `Papers.«arxiv-2606.18433».not_sec5_prop2_omega_dependent_continuous_A`: refutes Section 5
  Proposition 2 even for continuous `A` (`A ≡ 0`) when drift depends on `ω` as permitted by
  $(\mathcal{H}.1)$–$(\mathcal{H}.4)$.
* `Papers.«arxiv-2606.18433».exists_nonempty_sec5_witnesses`: joint non-vacuity witness for the
  Section 5 counterexample objects.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 5 (`\label{sec5}`, Proposition 2
  `\label{ipde}` and `\label{representation}` at lines 399–443).

## Formalization notes

See `README.md#formalization-notes` for full documentation of the refuted claims.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Refutation of Section 5 Proposition 2 (Neumann IPDE Representation) -/

section Sec5Prop2

private lemma eventually_eqOn_fderiv_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ y ∈ U, f y = c) :
    ∀ y ∈ U, fderiv ℝ f y = 0 := fun y hy ↦
  ((hasFDerivAt_const c y).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hf z hz)).fderiv

private lemma eventually_eqOn_fderiv2_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ} {U : Set E} (hU : IsOpen U) (hf : ∀ y ∈ U, f y = c) :
    ∀ y ∈ U, fderiv ℝ (fderiv ℝ f) y = 0 :=
  eventually_eqOn_fderiv_zero hU (eventually_eqOn_fderiv_zero hU hf)

private def smoothBump (R : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (R - ‖x - c‖ ^ 2)

private lemma contDiff_smoothBump (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (smoothBump R c) := by
  have heq : smoothBump R c = fun x ↦ Real.smoothTransition (R - ‖x - c‖ ^ 2) := rfl
  rw [heq]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private lemma smoothBump_eq_one {R : ℝ} {c x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - c‖ ^ 2 ≤ R - 1) :
    smoothBump R c x = 1 := by
  dsimp [smoothBump]
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma smoothBump_eq_zero {R : ℝ} {c x : EuclideanSpace ℝ (Fin 2)}
    (hx : R ≤ ‖x - c‖ ^ 2) :
    smoothBump R c x = 0 := by
  dsimp [smoothBump]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma smoothBump_fderiv_bdd {R : ℝ} (hR : 0 ≤ R) (c : EuclideanSpace ℝ (Fin 2)) :
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ (smoothBump R c) x‖) := by
  let r₀ : ℝ := R + ‖c‖ + 1
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | r₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hout : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | r₀ < ‖x‖}, smoothBump R c x = 0 := by
    intro x hx
    have hx' : r₀ < ‖x‖ := hx
    apply smoothBump_eq_zero
    have htri : r₀ - ‖c‖ < ‖x - c‖ := by
      have := norm_sub_norm_le x c
      linarith [hx']
    have h1 : 1 + R < ‖x - c‖ := by dsimp [r₀] at htri; linarith
    have hsq1 : (1 + R) ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
    nlinarith [sq_nonneg R]
  have hf_cont : Continuous (fun x ↦ ‖fderiv ℝ (smoothBump R c) x‖) :=
    continuous_norm.comp ((contDiff_smoothBump R c).continuous_fderiv (by norm_num))
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hf_cont.continuousOn
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hx : ‖x‖ ≤ r₀ + 1
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ + 1) :=
      mem_closedBall_zero_iff.mpr hx
    exact (hM (Set.mem_image_of_mem _ hmem)).trans (le_max_right _ _)
  · have hxgt : r₀ < ‖x‖ := by linarith
    rw [eventually_eqOn_fderiv_zero hopen hout x hxgt, norm_zero]
    exact le_max_left _ _

private lemma smoothBump_fderiv2_bdd {R : ℝ} (hR : 0 ≤ R) (c : EuclideanSpace ℝ (Fin 2)) :
    BddAbove (Set.range fun x ↦ ‖fderiv ℝ (fderiv ℝ (smoothBump R c)) x‖) := by
  let r₀ : ℝ := R + ‖c‖ + 1
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | r₀ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hout : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | r₀ < ‖x‖}, smoothBump R c x = 0 := by
    intro x hx
    have hx' : r₀ < ‖x‖ := hx
    apply smoothBump_eq_zero
    have htri : r₀ - ‖c‖ < ‖x - c‖ := by
      have := norm_sub_norm_le x c
      linarith [hx']
    have h1 : 1 + R < ‖x - c‖ := by dsimp [r₀] at htri; linarith
    have hsq1 : (1 + R) ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
    nlinarith [sq_nonneg R]
  have hf_cont : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ (smoothBump R c)) x‖) :=
    continuous_norm.comp
      (((contDiff_smoothBump R c).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hf_cont.continuousOn
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hx : ‖x‖ ≤ r₀ + 1
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₀ + 1) :=
      mem_closedBall_zero_iff.mpr hx
    exact (hM (Set.mem_image_of_mem _ hmem)).trans (le_max_right _ _)
  · have hxgt : r₀ < ‖x‖ := by linarith
    rw [eventually_eqOn_fderiv2_zero hopen hout x hxgt, norm_zero]
    exact le_max_left _ _

/-- **Refutation of Section 5 Proposition 2 (`\label{ipde}`, `\label{representation}`) for
deterministic coefficients and càdlàg `A`**:
because `\eqref{ipde}` prescribes terminal data `v(T, x) = f(x)` only on `closure G` while the
nonlocal jump operator $\mathcal{S}v(t, x)$ evaluates `v(t, x + E[γ])` outside `closure G`,
adding a smooth bump supported near `3 e₁` produces a $C_b^{1,2}$ solution `v` of `\eqref{ipde}`
with `f = 0` and `v(0, e₁) = 1 ≠ 0 = E[f(X_1^{0, e₁}) | ℱ₀]`. -/
theorem not_sec5_prop2_cadlag_A :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        {μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T (fun (_ : Ω × Ω) ↦ μ) (fun _ ↦ σ) (fun _ ↦ γ))
        (_ : SatisfiesCoeffH2 T C (fun (_ : Ω × Ω) ↦ μ) (fun _ ↦ σ))
        (_ : SatisfiesCoeffH3 T lam ρ (fun (_ : Ω × Ω) ↦ γ))
        (_ : SatisfiesCoeffH4 T C (fun (_ : Ω × Ω) ↦ μ) (fun _ ↦ σ) (fun _ ↦ γ))
        {x₀ : EuclideanSpace ℝ (Fin d)} (_ : x₀ ∈ closure G)
        {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A₀ : ℝ≥0 → Ω → ℝ}
        (_ : IsCadlagReflectedMFSDEJumpSolution hF G φ
          (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ γ) 0 (fun _ ↦ x₀) X₀ A₀)
        {t : ℝ≥0} (_ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)} (_ : x ∈ closure G)
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsCadlagReflectedMFSDEJumpSolution hF G φ
          (fun ωp r _ y ↦ μ r (X₀ r.toNNReal ωp.1) y)
          (fun ωp r _ y ↦ σ r (X₀ r.toNNReal ωp.1) y)
          (fun ωp r _ y e ↦ γ r (X₀ r.toNNReal ωp.1) y e)
          t (fun _ ↦ x) X A)
        {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
        (_ : Measurable f) (_ : ∃ M : ℝ, ∀ y, |f y| ≤ M)
        (_ : SolvesNeumannIPDE T P lam G φ
          (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ γ) X₀ f v),
        (fun _ ↦ v (t : ℝ) x) =ᵐ[P] P[fun ω ↦ f (X T ω) | ℱ t]) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  let v3 : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • unitVecE1
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ v3
  let σ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ 0
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 →
      EuclideanSpace ℝ (Fin 2) := fun _ _ _ _ ↦ v3
  have hH1 : SatisfiesCoeffH1 1 (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) ↦ μ)
      (fun _ ↦ σ) (fun _ ↦ γ) :=
    measurable_const_H1 1 v3 0 (fun _ ↦ v3) measurable_const
  have hH2 : SatisfiesCoeffH2 1 3 (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) ↦ μ)
      (fun _ ↦ σ) := satisfiesCoeffH2_iff.mpr
    ⟨by norm_num, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0)
      (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) ↦ γ) :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hv3_norm : ‖v3‖ = 3 := by
    dsimp [v3]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
  have hH4 : SatisfiesCoeffH4 1 3 (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) ↦ μ)
      (fun _ ↦ σ) (fun _ ↦ γ) := satisfiesCoeffH4_iff.mpr
    ⟨by norm_num, fun _ _ _ x x' e ↦ by
      dsimp only [μ, σ, γ]
      rw [norm_zero, add_zero, hv3_norm]
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      have hx' : 0 ≤ ‖x'‖ := norm_nonneg x'
      have he : 0 ≤ ‖e.1‖ := norm_nonneg e.1
      constructor <;> linarith⟩
  let b₀ := smoothBump 3 0
  let b₃ := smoothBump 3 v3
  let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ (1 - t) * b₀ x + (2 - t) * b₃ x
  have hb₀_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4), b₀ x = 1 := fun x hx ↦ by
    apply smoothBump_eq_one
    rw [mem_ball_zero_iff] at hx
    rw [sub_zero]
    nlinarith [norm_nonneg x]
  have hb₃_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4), b₃ x = 0 := fun x hx ↦ by
    apply smoothBump_eq_zero
    rw [mem_ball_zero_iff] at hx
    have htri : 7 / 4 < ‖x - v3‖ := by
      have := norm_sub_norm_le v3 x
      rw [norm_sub_rev, hv3_norm] at this
      linarith
    nlinarith
  have hv_in : ∀ s : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4),
      v s x = 1 - s := fun s x hx ↦ by
    simp [v, hb₀_in x hx, hb₃_in x hx]
  have hv_jump : ∀ t : ℝ, ∀ x ∈ G, v t (x + v3) = 2 - t := fun t x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    have h0 : b₀ (x + v3) = 0 := by
      apply smoothBump_eq_zero
      rw [sub_zero]
      have htri : 2 < ‖x + v3‖ := by
        have := norm_sub_norm_le v3 (-x)
        rw [sub_neg_eq_add, add_comm, hv3_norm, norm_neg] at this
        linarith
      nlinarith
    have h3 : b₃ (x + v3) = 1 := by
      apply smoothBump_eq_one
      rw [add_sub_cancel_right]
      nlinarith [norm_nonneg x]
    simp [v, h0, h3]
  obtain ⟨M₁₀, hM₁₀⟩ := smoothBump_fderiv_bdd (by norm_num : (0 : ℝ) ≤ 3) 0
  obtain ⟨M₁₃, hM₁₃⟩ := smoothBump_fderiv_bdd (by norm_num : (0 : ℝ) ≤ 3) v3
  obtain ⟨M₂₀, hM₂₀⟩ := smoothBump_fderiv2_bdd (by norm_num : (0 : ℝ) ≤ 3) 0
  obtain ⟨M₂₃, hM₂₃⟩ := smoothBump_fderiv2_bdd (by norm_num : (0 : ℝ) ≤ 3) v3
  let M₁ : ℝ := max 0 M₁₀ + 2 * max 0 M₁₃
  let M₂ : ℝ := max 0 M₂₀ + 2 * max 0 M₂₃
  have hM₁₀' : ∀ x, ‖fderiv ℝ b₀ x‖ ≤ max 0 M₁₀ := fun x ↦
    (hM₁₀ (Set.mem_range_self x)).trans (le_max_right _ _)
  have hM₁₃' : ∀ x, ‖fderiv ℝ b₃ x‖ ≤ max 0 M₁₃ := fun x ↦
    (hM₁₃ (Set.mem_range_self x)).trans (le_max_right _ _)
  have hM₂₀' : ∀ x, ‖fderiv ℝ (fderiv ℝ b₀) x‖ ≤ max 0 M₂₀ := fun x ↦
    (hM₂₀ (Set.mem_range_self x)).trans (le_max_right _ _)
  have hM₂₃' : ∀ x, ‖fderiv ℝ (fderiv ℝ b₃) x‖ ≤ max 0 M₂₃ := fun x ↦
    (hM₂₃ (Set.mem_range_self x)).trans (le_max_right _ _)
  have hv_fderiv_eq : ∀ t x,
      fderiv ℝ (v t) x = (1 - t) • fderiv ℝ b₀ x + (2 - t) • fderiv ℝ b₃ x := fun t x ↦ by
    have hd₀ := (contDiff_smoothBump 3 0).differentiable (by norm_num) x
    have hd₃ := (contDiff_smoothBump 3 v3).differentiable (by norm_num) x
    exact (((hd₀.hasFDerivAt.const_smul (1 - t)).add
      (hd₃.hasFDerivAt.const_smul (2 - t)))).fderiv
  have hv_fderiv2_eq : ∀ t x,
      fderiv ℝ (fderiv ℝ (v t)) x =
        (1 - t) • fderiv ℝ (fderiv ℝ b₀) x + (2 - t) • fderiv ℝ (fderiv ℝ b₃) x := fun t x ↦ by
    have hfun : fderiv ℝ (v t) = fun y ↦ (1 - t) • fderiv ℝ b₀ y + (2 - t) • fderiv ℝ b₃ y :=
      funext (hv_fderiv_eq t)
    have hd₀ :=
      ((contDiff_smoothBump 3 0).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
    have hd₃ :=
      ((contDiff_smoothBump 3 v3).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
    rw [hfun]
    exact ((hd₀.hasFDerivAt.const_smul (1 - t)).add
      (hd₃.hasFDerivAt.const_smul (2 - t))).fderiv
  have hv_sol : SolvesNeumannIPDE 1 P diracLevyMeasure G φ
      (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ γ) (fun _ _ ↦ unitVecE1) (fun _ ↦ 0) v := by
    refine (solvesNeumannIPDE_iff).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ((differentiable_const 1 |>.sub differentiable_id).mul_const (b₀ x)).add
        ((differentiable_const 2 |>.sub differentiable_id).mul_const (b₃ x))
    · intro t
      exact (contDiff_const.mul (contDiff_smoothBump 3 0)).add
        (contDiff_const.mul (contDiff_smoothBump 3 v3))
    · have hun : Function.uncurry v = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (1 - p.1) * b₀ p.2 + (2 - p.1) * b₃ p.2 := rfl
      rw [hun]
      exact ((continuous_const.sub continuous_fst).mul
        ((contDiff_smoothBump 3 0).continuous.comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).mul
          ((contDiff_smoothBump 3 v3).continuous.comp continuous_snd))
    · refine ⟨3, ?_⟩
      rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
      dsimp only
      have ht1 : t ≤ (1 : ℝ) := by simpa using ht.2
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      have h2t : |2 - t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      have hb₀_abs : |b₀ x| ≤ 1 := by
        dsimp only [b₀, smoothBump]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hb₃_abs : |b₃ x| ≤ 1 := by
        dsimp only [b₃, smoothBump]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc |(1 - t) * b₀ x + (2 - t) * b₃ x|
          ≤ |(1 - t) * b₀ x| + |(2 - t) * b₃ x| := abs_add_le _ _
        _ = |1 - t| * |b₀ x| + |2 - t| * |b₃ x| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 2 * 1 := by gcongr
        _ = 3 := by norm_num
    · refine ⟨2, ?_⟩
      rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
      dsimp only
      have hd : HasDerivAt (fun s : ℝ ↦ v s x) (-b₀ x - b₃ x) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * b₀ x) (-b₀ x) t := by
          simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (b₀ x))
        have h2 : HasDerivAt (fun s : ℝ ↦ (2 - s) * b₃ x) (-b₃ x) t := by
          simpa using (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).mul_const (b₃ x))
        have h3 := h1.add h2
        refine h3.congr_deriv ?_
        ring
      rw [hd.deriv]
      have hb₀_abs : |b₀ x| ≤ 1 := by
        dsimp only [b₀, smoothBump]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hb₃_abs : |b₃ x| ≤ 1 := by
        dsimp only [b₃, smoothBump]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc |-b₀ x - b₃ x| ≤ |-b₀ x| + |b₃ x| := abs_sub _ _
        _ = |b₀ x| + |b₃ x| := by rw [abs_neg]
        _ ≤ 1 + 1 := add_le_add hb₀_abs hb₃_abs
        _ = 2 := by norm_num
    · refine ⟨M₁, ?_⟩
      rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
      dsimp only [M₁]
      rw [hv_fderiv_eq]
      have ht1 : t ≤ (1 : ℝ) := by simpa using ht.2
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      have h2t : |2 - t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      calc ‖(1 - t) • fderiv ℝ b₀ x + (2 - t) • fderiv ℝ b₃ x‖
          ≤ ‖(1 - t) • fderiv ℝ b₀ x‖ + ‖(2 - t) • fderiv ℝ b₃ x‖ := norm_add_le _ _
        _ = |1 - t| * ‖fderiv ℝ b₀ x‖ + |2 - t| * ‖fderiv ℝ b₃ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * max 0 M₁₀ + 2 * max 0 M₁₃ := by
          gcongr
          · exact hM₁₀' x
          · exact hM₁₃' x
        _ = max 0 M₁₀ + 2 * max 0 M₁₃ := by ring
    · refine ⟨M₂, ?_⟩
      rintro _ ⟨⟨⟨t, ht⟩, x⟩, rfl⟩
      dsimp only [M₂]
      rw [hv_fderiv2_eq]
      have ht1 : t ≤ (1 : ℝ) := by simpa using ht.2
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      have h2t : |2 - t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
      calc ‖(1 - t) • fderiv ℝ (fderiv ℝ b₀) x + (2 - t) • fderiv ℝ (fderiv ℝ b₃) x‖
          ≤ ‖(1 - t) • fderiv ℝ (fderiv ℝ b₀) x‖ + ‖(2 - t) • fderiv ℝ (fderiv ℝ b₃) x‖ :=
            norm_add_le _ _
        _ = |1 - t| * ‖fderiv ℝ (fderiv ℝ b₀) x‖ + |2 - t| * ‖fderiv ℝ (fderiv ℝ b₃) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * max 0 M₂₀ + 2 * max 0 M₂₃ := by
          gcongr
          · exact hM₂₀' x
          · exact hM₂₃' x
        _ = max 0 M₂₀ + 2 * max 0 M₂₃ := by ring
    · intro t _ x hx
      have hgam : ∀ e : NonZeroEuclidean 1,
          ∫ _ : CanonicalOmega 2 1 × CanonicalOmega 2 1, γ t unitVecE1 x e ∂(P.prod P) = v3 :=
        fun e ↦ by simp [γ, P]
      refine ⟨integrable_const v3, fun _ _ ↦ integrable_zero _ _ _,
        fun _ ↦ integrable_const v3, ?_, ?_⟩
      · simp_rw [hgam]
        exact integrable_const _
      · have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) :=
          Metric.ball_subset_ball (by norm_num) hx
        have hdt : deriv (fun s ↦ v s x) t = -1 := by
          have h1 : (fun s ↦ v s x) = fun s ↦ 1 - s := funext fun s ↦ hv_in s x hx_in
          rw [h1, deriv_const_sub]
          change -deriv id t = -1
          rw [(hasDerivAt_id t).deriv]
        have hf1 : fderiv ℝ (v t) x = 0 :=
          eventually_eqOn_fderiv_zero isOpen_ball (hv_in t) x hx_in
        have hf2 : fderiv ℝ (fderiv ℝ (v t)) x = 0 :=
          eventually_eqOn_fderiv2_zero isOpen_ball (hv_in t) x hx_in
        have hgrad : gradient (v t) x = 0 := by
          rw [gradient, hf1, map_zero]
        have hipdeR : ipdeR P (fun _ ↦ μ) (fun _ ↦ σ) (fun _ _ ↦ unitVecE1) v t x = 0 := by
          rw [ipdeR_def]
          have hf_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4),
              ∀ j : Fin 2, fderiv ℝ (v t) y (EuclideanSpace.single j 1) = 0 := fun y hy j ↦ by
            rw [eventually_eqOn_fderiv_zero isOpen_ball (hv_in t) y hy]
            rfl
          have hdf2 : ∀ j : Fin 2,
              fderiv ℝ (fun y ↦ fderiv ℝ (v t) y (EuclideanSpace.single j 1)) x = 0 := fun j ↦
            eventually_eqOn_fderiv_zero isOpen_ball (fun y hy ↦ hf_ball y hy j) x hx_in
          simp [σ, hdf2, hgrad]
        have hipdeS : ipdeS P diracLevyMeasure (fun _ ↦ γ) (fun _ _ ↦ unitVecE1) v t x = 1 := by
          rw [ipdeS_def]
          simp_rw [hgam, hgrad, inner_zero_left, sub_zero, hv_jump t x hx, hv_in t x hx_in]
          rw [show (2 - t) - (1 - t) = 1 by ring, integral_const, smul_eq_mul, mul_one,
            Measure.real, diracLevyMeasure_univ_toReal]
        rw [hdt, ipdeL_def, hipdeR, hipdeS]
        norm_num
    · intro x hx
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hx
      have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) := by
        rw [mem_ball_zero_iff]; linarith
      rw [hv_in (↑(1 : ℝ≥0)) x hx_in, NNReal.coe_one, sub_self]
    · intro t _ x hx
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
      have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) := by
        rw [mem_ball_zero_iff]; linarith
      have hf1 : fderiv ℝ (v t) x = 0 :=
        eventually_eqOn_fderiv_zero isOpen_ball (hv_in t) x hx_in
      have hgrad : gradient (v t) x = 0 := by rw [gradient, hf1, map_zero]
      rw [hgrad, inner_zero_left]
  have hrep := hall hF hG hc₀ hH1 hH2 hH3 hH4 unitVecE1_mem_closure_ball1
    cadlag_ball1_drift3_jump3 (zero_le_one : (0 : ℝ≥0) ≤ 1) unitVecE1_mem_closure_ball1
    cadlag_ball1_drift3_jump3 measurable_const ⟨0, fun _ ↦ by norm_num⟩ hv_sol
  have hv0 : v (0 : ℝ) unitVecE1 = 1 := by
    have hx_in : unitVecE1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 4) := by
      rw [mem_ball_zero_iff, norm_unitVecE1]; norm_num
    rw [hv_in 0 unitVecE1 hx_in, sub_zero]
  have hce : P[fun _ : CanonicalOmega 2 1 ↦ (0 : ℝ) | ℱ 0] =ᵐ[P] 0 :=
    Filter.EventuallyEq.of_eq condExp_zero
  have h10 : (fun _ : CanonicalOmega 2 1 ↦ (1 : ℝ)) =ᵐ[P] (0 : CanonicalOmega 2 1 → ℝ) := by
    filter_upwards [hrep, hce] with ω h1 h2
    change v 0 unitVecE1 = P[fun _ ↦ (0 : ℝ) | ℱ 0] ω at h1
    rw [hv0] at h1
    exact h1.trans h2
  have hbot : (1 : ℝ) = 0 := by
    by_contra hne
    have h1 : P Set.univ = 0 := by
      simpa [hne] using ae_iff.mp h10
    have hP0 : P Set.univ ≠ 0 := by simp [P]
    exact hP0 h1
  norm_num at hbot

private lemma sec5_omega_witness_bundle :
    let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
      one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
    let P := canonicalMeasure 2 1 diracLevyMeasure
    let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
    let φ := ballDefiningFn 2 2
    let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ωp _ _ _ ↦ (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) ωp.2
    let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
    let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ _ _ ↦ 0
    let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
      (canonicalHalfEventᶜ).indicator (fun _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) ω
    let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.smoothTransition (1 - ‖x - 0‖ ^ 2)
    let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • unitVecE1
    let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ f (x + (1 - t) • c)
    ∃ (c₀ : ℝ),
      IsSmoothDefiningDomain G φ ∧
      SatisfiesBoundaryCond G φ c₀ ∧
      SatisfiesConvexBoundaryCond G φ ∧
      SatisfiesCoeffH1 1 μ σ γ ∧
      SatisfiesCoeffH2 1 1 μ σ ∧
      SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ ∧
      SatisfiesCoeffH4 1 1 μ σ γ ∧
      IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 (fun _ ↦ 0) X A ∧
      IsDecoupledReflectedSDESolution hF G φ μ σ γ X 0 (fun _ ↦ 0) X A ∧
      Measurable f ∧ (∃ M : ℝ, ∀ y, |f y| ≤ M) ∧
      SolvesNeumannIPDE 1 P diracLevyMeasure G φ μ σ γ X f v := by
  classical
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
  let φ := ballDefiningFn 2 2
  have hG : IsSmoothDefiningDomain G φ :=
    isSmoothDefiningDomain_ball (d := 2) (by decide) (by norm_num)
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 2) (by decide) (by norm_num)
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ωp _ _ _ ↦ (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) ωp.2
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ _ ↦ 0
  have hμ_meas : Measurable (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ μ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have heq : (fun p : (CanonicalOmega 2 1 × CanonicalOmega 2 1) × ℝ ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          μ p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p ↦ (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) p.1.2 := rfl
    rw [heq]
    exact (measurable_const.indicator measurableSet_ambient_canonicalHalfEvent.compl).comp
      (measurable_snd.comp measurable_fst)
  have hH1 : SatisfiesCoeffH1 1 μ σ γ := satisfiesCoeffH1_iff.mpr
    ⟨hμ_meas, measurable_const, measurable_const,
      fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
  have hH2 : SatisfiesCoeffH2 1 1 μ σ := satisfiesCoeffH2_iff.mpr
    ⟨one_pos, fun ωp _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ := satisfiesCoeffH4_iff.mpr
    ⟨one_pos, fun ωp _ _ x x' e ↦ by
      dsimp [μ, σ, γ]
      simp only [norm_zero, add_zero, one_mul]
      refine ⟨?_, by positivity⟩
      by_cases h : ωp.2 ∈ canonicalHalfEvent
      · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), norm_zero]; positivity
      · simp only [Set.indicator_of_mem (Set.mem_compl h), norm_unitVecE1]
        linarith [norm_nonneg x, norm_nonneg x']⟩
  let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    (canonicalHalfEventᶜ).indicator (fun _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) ω
  let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
  have hX_eq_ind : ∀ s : ℝ≥0,
      X s = (canonicalHalfEventᶜ).indicator
        (fun _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) := fun _ ↦ rfl
  have hadapt_X : StronglyAdapted ℱ X := fun s ↦ by
    rw [hX_eq_ind s]
    exact stronglyMeasurable_const.indicator
      (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF s).compl
  have hX_cad : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ X s ω) := ae_of_all P fun ω ↦ by
    by_cases hω : ω ∈ canonicalHalfEvent
    · simp only [X, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
      exact Continuous.isCadlag continuous_const
    · have hcont : Continuous (fun s : ℝ≥0 ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) :=
        (NNReal.continuous_coe.comp
          (continuous_const.min (continuous_id : Continuous fun s : ℝ≥0 ↦ s))).smul continuous_const
      simpa only [X, Set.indicator_of_mem (Set.mem_compl hω)] using hcont.isCadlag
  have hX_G : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G :=
    ae_of_all P fun ω s hs ↦ by
      rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
      by_cases hω : ω ∈ canonicalHalfEvent
      · simp [X, hω]
      · simp only [X, Set.indicator_of_mem (Set.mem_compl hω), min_eq_right hs.2, norm_smul,
          Real.norm_of_nonneg (NNReal.coe_nonneg s), norm_unitVecE1, mul_one]
        exact (NNReal.coe_le_coe.mpr hs.2).trans (by norm_num)
  have hX_L4 : MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
    have heq : (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) =
        fun ω ↦ if ω ∈ canonicalHalfEvent then (0 : ℝ) else 1 := by
      ext ω
      by_cases hω : ω ∈ canonicalHalfEvent
      · have hset : ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1) = {0} := by
          ext y
          simp only [X, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), norm_zero,
            Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
        rw [hset, csSup_singleton]
        simp [hω]
      · have hne : ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
          ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        have hle1 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖X s ω‖ ≤ 1 := fun s hs ↦ by
          simp only [X, Set.indicator_of_mem (Set.mem_compl hω), min_eq_right hs.2, norm_smul,
            Real.norm_of_nonneg (NNReal.coe_nonneg s), norm_unitVecE1, mul_one]
          exact NNReal.coe_le_coe.mpr hs.2
        have hbdd : BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          exact hle1 s hs
        have hsup : sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1) = 1 := by
          refine le_antisymm (csSup_le hne ?_) ?_
          · rintro _ ⟨s, hs, rfl⟩
            exact hle1 s hs
          · refine le_trans ?_ (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            simp [X, hω]
        rw [hsup]
        simp [hω]
    rw [heq]
    refine (((memLp_const (0 : ℝ)).indicator
      measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet).add
      ((memLp_const (1 : ℝ)).indicator
        measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet)).ae_eq
      (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [Set.indicator, hω]
  have hsol : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 (fun _ ↦ 0) X A := by
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, stronglyMeasurable_const, MemLp.zero',
        ae_of_all P fun _ ↦ ball2_zero_mem_closure 2 (by norm_num),
        hadapt_X, fun _ ↦ stronglyMeasurable_const, hX_cad, hX_G, hX_L4,
        ae_of_all P fun _ ↦ ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ by
          dsimp only [A]
          exact (setIntegral_measure_zero _ (hμA0 s hs)).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hpe : ∀ r : ℝ,
          partialExpectation (canonicalMeasure 2 1 diracLevyMeasure)
            (fun ω' ω₀ ↦ μ (ω', ω₀) r (X r.toNNReal ω') (X r.toNNReal ω₀)) ω =
            (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) ω := fun r ↦ by
        rw [partialExpectation_def]
        by_cases hω : ω ∈ canonicalHalfEvent <;> simp [μ, hω]
      have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure.restrict
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 :=
        Measure.restrict_eq_zero.mpr (hμA0 s hs)
      simp_rw [hpe]
      refine ⟨integrableOn_const (by simp), ?_, ?_⟩
      · rw [IntegrableOn, hmr]
        exact integrable_zero_measure
      · rw [show (∫ r in Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ),
            gradient φ (X r.toNNReal ω) ∂(stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure) = 0
            from setIntegral_measure_zero _ (by dsimp only [A]; exact hμA0 s hs),
          setIntegral_const, Measure.real, Real.volume_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg s)]
        by_cases hω : ω ∈ canonicalHalfEvent
        · simp [X, hω]
        · have hs1 : (s : ℝ) ≤ 1 := hs.2
          simp [X, hω, min_eq_right hs1]
  have hdecoupled : IsDecoupledReflectedSDESolution hF G φ μ σ γ X 0 (fun _ ↦ 0) X A := by
    rw [isDecoupledReflectedSDESolution_iff]
    exact hsol
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • unitVecE1
  have hc_norm : ‖c‖ = 1 / 2 := by
    dsimp [c]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
  have hμ_prod_eq : ∀ (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      (fun ωp : CanonicalOmega 2 1 × CanonicalOmega 2 1 ↦ μ ωp r (X r.toNNReal ωp.1) y) =
        (Set.univ ×ˢ canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) := by
    intro r _ _
    ext ⟨ω₁, ω₂⟩
    by_cases h : ω₂ ∈ canonicalHalfEvent <;> simp [μ, h]
  have hμ_prod_int : ∀ (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      Integrable (fun ωp : CanonicalOmega 2 1 × CanonicalOmega 2 1 ↦
        μ ωp r (X r.toNNReal ωp.1) y) (P.prod P) := fun r x y ↦ by
    rw [hμ_prod_eq r x y]
    exact (integrable_const unitVecE1).indicator
      (MeasurableSet.univ.prod measurableSet_ambient_canonicalHalfEvent.compl)
  have hμ_avg : ∀ (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      (∫ ωp : CanonicalOmega 2 1 × CanonicalOmega 2 1,
        μ ωp r (X r.toNNReal ωp.1) y ∂(P.prod P)) = c := fun r x y ↦ by
    rw [hμ_prod_eq r x y, integral_indicator
        (MeasurableSet.univ.prod measurableSet_ambient_canonicalHalfEvent.compl),
      setIntegral_const, Measure.real, Measure.prod_prod,
      measure_univ, one_mul, canonicalMeasure_canonicalHalfEvent_compl,
      ENNReal.toReal_ofReal (by norm_num)]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ Real.smoothTransition (1 - ‖x - 0‖ ^ 2)
  let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ f (x + (1 - t) • c)
  have hf_eq : f = smoothBump 1 0 := rfl
  have hf_c2 : ContDiff ℝ 2 f := hf_eq ▸ contDiff_smoothBump 1 0
  have hf_meas : Measurable f := hf_c2.continuous.measurable
  have hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M := ⟨1, fun y ↦ by
    dsimp only [f]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _⟩
  obtain ⟨M₁, hM₁⟩ := smoothBump_fderiv_bdd (by norm_num : (0 : ℝ) ≤ 1) 0
  obtain ⟨M₂, hM₂⟩ := smoothBump_fderiv2_bdd (by norm_num : (0 : ℝ) ≤ 1) 0
  have hv_fderiv : ∀ t x, fderiv ℝ (v t) x = fderiv ℝ f (x + (1 - t) • c) := fun t x ↦ by
    change fderiv ℝ (fun y ↦ f (y + (1 - t) • c)) x = fderiv ℝ f (x + (1 - t) • c)
    exact fderiv_comp_add_right ((1 - t) • c)
  have hv_fderiv2 : ∀ t x,
      fderiv ℝ (fderiv ℝ (v t)) x = fderiv ℝ (fderiv ℝ f) (x + (1 - t) • c) := fun t x ↦ by
    have hfun : fderiv ℝ (v t) = fun y ↦ fderiv ℝ f (y + (1 - t) • c) := funext (hv_fderiv t)
    rw [hfun]
    exact fderiv_comp_add_right ((1 - t) • c)
  have hv_hasDeriv : ∀ t x,
      HasDerivAt (fun s ↦ v s x) (fderiv ℝ f (x + (1 - t) • c) (-c)) t := fun t x ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + (1 - s) • c) (-c) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • c) (-c) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const c
      exact h1.const_add x
    exact ((hf_c2.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t hline
  have hv_sol : SolvesNeumannIPDE 1 P diracLevyMeasure G φ μ σ γ X f v := by
    refine (solvesNeumannIPDE_iff).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact (hv_hasDeriv · x |>.differentiableAt)
    · intro t
      exact hf_c2.comp (contDiff_id.add contDiff_const)
    · have hun : Function.uncurry v = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          f (p.2 + (1 - p.1) • c) := rfl
      rw [hun]
      exact hf_c2.continuous.comp (continuous_snd.add
        ((continuous_const.sub continuous_fst).smul continuous_const))
    · refine ⟨1, ?_⟩
      rintro _ ⟨⟨⟨t, _⟩, x⟩, rfl⟩
      dsimp only [v, f, smoothBump]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · refine ⟨‖c‖ * max 0 M₁, ?_⟩
      rintro _ ⟨⟨⟨t, _⟩, x⟩, rfl⟩
      dsimp only
      rw [(hv_hasDeriv t x).deriv, map_neg, abs_neg, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ f (x + (1 - t) • c) c‖
          ≤ ‖fderiv ℝ f (x + (1 - t) • c)‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max 0 M₁ * ‖c‖ := by
          gcongr
          exact (hM₁ (Set.mem_range_self _)).trans (le_max_right _ _)
        _ = ‖c‖ * max 0 M₁ := mul_comm _ _
    · refine ⟨max 0 M₁, ?_⟩
      rintro _ ⟨⟨⟨t, _⟩, x⟩, rfl⟩
      dsimp only
      rw [hv_fderiv]
      exact (hM₁ (Set.mem_range_self _)).trans (le_max_right _ _)
    · refine ⟨max 0 M₂, ?_⟩
      rintro _ ⟨⟨⟨t, _⟩, x⟩, rfl⟩
      dsimp only
      rw [hv_fderiv2]
      exact (hM₂ (Set.mem_range_self _)).trans (le_max_right _ _)
    · intro t _ x _
      refine ⟨hμ_prod_int t x x, fun _ _ ↦ integrable_zero _ _ _,
        fun _ ↦ integrable_zero _ _ _, by simp [γ], ?_⟩
      have hipdeR : ipdeR P μ σ X v t x = ⟪c, gradient (v t) x⟫_ℝ := by
        rw [ipdeR_def, hμ_avg t x x]
        have hσ_int : (∫ ωp : CanonicalOmega 2 1 × CanonicalOmega 2 1,
            σ ωp t (X t.toNNReal ωp.1) x ∂(P.prod P)) = 0 := by
          simp [σ]
        rw [hσ_int]
        simp
      have hipdeS : ipdeS P diracLevyMeasure γ X v t x = 0 := by
        rw [ipdeS_def]
        simp [γ]
      have hgrad_eq : ⟪c, gradient (v t) x⟫_ℝ = fderiv ℝ f (x + (1 - t) • c) c := by
        rw [real_inner_comm, inner_gradient_left]
        exact congr_arg (fun L ↦ L c) (hv_fderiv t x)
      rw [ipdeL_def, hipdeR, hipdeS, add_zero, (hv_hasDeriv t x).deriv, map_neg, hgrad_eq]
      ring
    · intro x _
      simp [v]
    · intro t ht x hx
      rw [frontier_ball 0 (by norm_num), mem_sphere_zero_iff_norm] at hx
      have hopen : IsOpen (Metric.ball x (1 / 4 : ℝ)) := isOpen_ball
      have hzero : ∀ y ∈ Metric.ball x (1 / 4 : ℝ), v t y = 0 := fun y hy ↦ by
        apply smoothBump_eq_zero
        rw [sub_zero]
        have hy_norm : 7 / 4 < ‖y‖ := by
          have hdist : dist y x < 1 / 4 := Metric.mem_ball.mp hy
          rw [dist_eq_norm] at hdist
          have h1 := norm_sub_norm_le x y
          rw [norm_sub_rev] at h1
          linarith [hx, hdist]
        have h1t : |1 - t| ≤ 1 := by
          have ht2 : t ≤ (1 : ℝ) := by simpa using ht.2.le
          exact abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩
        have hyc : 5 / 4 < ‖y + (1 - t) • c‖ := by
          have htri := norm_sub_norm_le y (-((1 - t) • c))
          rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, hc_norm] at htri
          nlinarith
        nlinarith
      have hf1 : fderiv ℝ (v t) x = 0 :=
        eventually_eqOn_fderiv_zero hopen hzero x (mem_ball_self (by norm_num))
      have hgrad : gradient (v t) x = 0 := by rw [gradient, hf1, map_zero]
      rw [hgrad, inner_zero_left]
  exact ⟨c₀, hG, hc₀, hConv, hH1, hH2, hH3, hH4, hsol, hdecoupled, hf_meas, hf_bdd, hv_sol⟩

/-- **Refutation of Section 5 Proposition 2 (`\label{ipde}`, `\label{representation}`) even with
continuous `A` (`A ≡ 0`) under $\omega$-dependent drift**:
when $\mu$ depends on $\omega$ as allowed by $(\mathcal{H}.1)$–$(\mathcal{H}.4)$, the decoupled
equation `\eqref{008}` has a continuous-`A` solution `X_s^{0,0}(ω) = 1_{E^c}(ω) \min(1, s) e_1`
(`A ≡ 0`), while the Neumann IPDE `\eqref{ipde}` directly integrating `(ω', ω)` jointly over
`P.prod P` has a bounded $C^{1,2}$ solution `v` satisfying `v(0, 0) = E[f(X_1)]`, yet
`P[f(X_1^{0,0}) | ℱ₀]` is non-constant (`1` on `E`, `0` on `Eᶜ`). -/
theorem not_sec5_prop2_omega_dependent_continuous_A :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C μ σ γ)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_ : x₀ ∈ closure G)
        {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A₀ : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 (fun _ ↦ x₀) X₀ A₀)
        {t : ℝ≥0} (_ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)} (_ : x ∈ closure G)
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsDecoupledReflectedSDESolution hF G φ μ σ γ X₀ t (fun _ ↦ x) X A)
        {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
        (_ : Measurable f) (_ : ∃ M : ℝ, ∀ y, |f y| ≤ M)
        (_ : SolvesNeumannIPDE T P lam G φ μ σ γ X₀ f v),
        (fun _ ↦ v (t : ℝ) x) =ᵐ[P] P[fun ω ↦ f (X T ω) | ℱ t]) := by
  classical
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    (canonicalHalfEventᶜ).indicator (fun _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) ω
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ Real.smoothTransition (1 - ‖x - 0‖ ^ 2)
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • unitVecE1
  let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ f (x + (1 - t) • c)
  obtain ⟨c₀, hG, hc₀, _, hH1, hH2, hH3, hH4, hsol, hdecoupled, hf_meas, hf_bdd, hv_sol⟩ :=
    sec5_omega_witness_bundle
  have hrep := hall hF hG hc₀ hH1 hH2 hH3 hH4 (ball2_zero_mem_closure 2 (by norm_num)) hsol
    (zero_le_one : (0 : ℝ≥0) ≤ 1) (ball2_zero_mem_closure 2 (by norm_num)) hdecoupled
    hf_meas hf_bdd hv_sol
  have hfX : (fun ω ↦ f (X 1 ω)) = canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ canonicalHalfEvent
    · have h1 : f 0 = 1 := by
        change smoothBump 1 0 0 = 1
        apply smoothBump_eq_one
        simp
      simp [X, hω, h1]
    · have h0 : f unitVecE1 = 0 := by
        change smoothBump 1 0 unitVecE1 = 0
        apply smoothBump_eq_zero
        simp
      simp [X, hω, h0]
  have hint_fX : Integrable (fun ω ↦ f (X 1 ω)) P := by
    rw [hfX]
    exact ((memLp_const (1 : ℝ)).indicator
      measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet).integrable one_le_two
  have hint_in : ∫ ω in canonicalHalfEvent, v (0 : ℝ) 0 ∂P =
      ∫ ω in canonicalHalfEvent, P[fun ω ↦ f (X 1 ω) | ℱ 0] ω ∂P :=
    setIntegral_congr_ae measurableSet_ambient_canonicalHalfEvent (hrep.mono fun _ h _ ↦ h)
  have hint_out : ∫ ω in canonicalHalfEventᶜ, v (0 : ℝ) 0 ∂P =
      ∫ ω in canonicalHalfEventᶜ, P[fun ω ↦ f (X 1 ω) | ℱ 0] ω ∂P :=
    setIntegral_congr_ae measurableSet_ambient_canonicalHalfEvent.compl (hrep.mono fun _ h _ ↦ h)
  rw [setIntegral_condExp (ℱ.le 0) hint_fX
    (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0)] at hint_in
  rw [setIntegral_condExp (ℱ.le 0) hint_fX
    (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0).compl] at hint_out
  have hv_in_val : (1 / 2 : ℝ) * v (0 : ℝ) 0 = 1 / 2 := by
    have hl : ∫ _ in canonicalHalfEvent, v (0 : ℝ) 0 ∂P = (1 / 2 : ℝ) * v (0 : ℝ) 0 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, canonicalMeasure_canonicalHalfEvent,
        ENNReal.toReal_ofReal (by norm_num)]
    have hr : ∫ ω in canonicalHalfEvent, f (X 1 ω) ∂P = 1 / 2 := by
      rw [hfX]
      have hc : Set.EqOn (canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 1)
          canonicalHalfEvent := fun _ hω ↦ Set.indicator_of_mem hω _
      rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent hc,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        canonicalMeasure_canonicalHalfEvent, ENNReal.toReal_ofReal (by norm_num)]
    linarith [hint_in]
  have hv_out_val : (1 / 2 : ℝ) * v (0 : ℝ) 0 = 0 := by
    have hl : ∫ _ in canonicalHalfEventᶜ, v (0 : ℝ) 0 ∂P = (1 / 2 : ℝ) * v (0 : ℝ) 0 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, canonicalMeasure_canonicalHalfEvent_compl,
        ENNReal.toReal_ofReal (by norm_num)]
    have hr : ∫ ω in canonicalHalfEventᶜ, f (X 1 ω) ∂P = 0 := by
      rw [hfX]
      have hc : Set.EqOn (canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 0)
          canonicalHalfEventᶜ := fun _ hω ↦ Set.indicator_of_notMem hω _
      rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent.compl hc, integral_zero]
    linarith [hint_out]
  linarith

end Sec5Prop2

/-! ### 2. Joint Non-Vacuity for Section 5 Counterexample Hypotheses -/

section NonVacuity

/-- Joint non-vacuity witness showing that all standing and local hypotheses of the Section 5
claims (`IsReflectedMFSDEFrame`, `IsSmoothDefiningDomain`, `SatisfiesBoundaryCond`,
`SatisfiesConvexBoundaryCond`, `SatisfiesCoeffH1`–`H4`, `IsContReflectedMFSDEJumpSolution`,
`IsDecoupledReflectedSDESolution`, and `SolvesNeumannIPDE`) are simultaneously realized by
nontrivial continuous-`A` Section 5 data. -/
theorem exists_nonempty_sec5_witnesses :
    let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
      one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
    let P := canonicalMeasure 2 1 diracLevyMeasure
    let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
    let φ := ballDefiningFn 2 2
    let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ωp _ _ _ ↦ (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) ωp.2
    let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
    let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ _ _ ↦ 0
    let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
      (canonicalHalfEventᶜ).indicator (fun _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) • unitVecE1) ω
    let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.smoothTransition (1 - ‖x - 0‖ ^ 2)
    let c : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • unitVecE1
    let v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ f (x + (1 - t) • c)
    ∃ (c₀ : ℝ),
      IsReflectedMFSDEFrame 2 1 1 (canonicalInitSigma 2 1 diracLevyMeasure)
        (canonicalFiltration 2 1 diracLevyMeasure) (canonicalMeasure 2 1 diracLevyMeasure)
        (canonicalBrownian 2 1) (canonicalPoisson 2 1) diracLevyMeasure ∧
      IsSmoothDefiningDomain G φ ∧
      SatisfiesBoundaryCond G φ c₀ ∧
      SatisfiesConvexBoundaryCond G φ ∧
      SatisfiesCoeffH1 1 μ σ γ ∧
      SatisfiesCoeffH2 1 1 μ σ ∧
      SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ ∧
      SatisfiesCoeffH4 1 1 μ σ γ ∧
      IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 (fun _ ↦ 0) X A ∧
      IsDecoupledReflectedSDESolution hF G φ μ σ γ X 0 (fun _ ↦ 0) X A ∧
      SolvesNeumannIPDE 1 P diracLevyMeasure G φ μ σ γ X f v := by
  obtain ⟨c₀, hG, hc₀, hConv, hH1, hH2, hH3, hH4, hsol, hdecoupled, _, _, hv_sol⟩ :=
    sec5_omega_witness_bundle
  exact ⟨c₀,
    isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide) one_pos
      diracLevyMeasure diracLevyMeasure_isLevyIntensity,
    hG, hc₀, hConv, hH1, hH2, hH3, hH4, hsol, hdecoupled, hv_sol⟩

end NonVacuity

end Papers.arxiv_2606_18433
