module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Papers.arxiv_2607_23577.LocalMinimizer
public import Papers.arxiv_2607_23577.PrimalDualWitness
public import Papers.arxiv_2607_23577.MainResult
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Normed

/-!
# Theorem 3, Factored `(1)` Local Optimality, Corollary 1.1, and Remarks `(86)`–`(88)`

Unconditional support-recovery union bound (`Theorem 3`), Hadamard factor reconstruction and
local optimality for the factored `(1)` objective, sub-Gaussian sample covariance specialization
(`Corollary 1.1`), and Remarks `(86)`–`(88)` for `arXiv:2607.23577v1`, proved under standard Lean
axioms.

## Main declarations

- **Theorem 3 & factored `(1)`**: `theorem_3_union_bound`, `theorem_3_glasso_init`,
  `theorem_3_glasso_init_repaired_rpow`, `theorem_3_glasso_init_of_boundedHeterogeneity`,
  `mglasso_hadamard_reconstruction_and_factored_isMinOn`, `theorem_3_factored_recovery`.
- **Corollary 1.1 & Remarks `(86)`–`(88)`**: `subGaussianNFormula_le_explicit_48_sqrt2`,
  `corollary_1_1`, `corollary_1_1_explicit`, `corollary_1_1_uniform_n`,
  `corollary_1_1_of_boundedHeterogeneity`, `remark_86_heterogeneity_rate`, `remark_87_bound`,
  `remark_88_degree_and_signal`.

## Source correspondence (`main2.tex`)

- Theorem 3 & Hadamard reconstruction (`main2.tex:396-408`): `theorem_3_union_bound`,
  `theorem_3_glasso_init`, `theorem_3_glasso_init_repaired_rpow`,
  `theorem_3_glasso_init_of_boundedHeterogeneity`,
  `mglasso_hadamard_reconstruction_and_factored_isMinOn`, `theorem_3_factored_recovery`.
- `\label{Corollary 1.1}`, `\label{(84)}`–`\label{(88)}` (`main2.tex:424-460`):
  `corollary_1_1`, `corollary_1_1_explicit`, `corollary_1_1_uniform_n`,
  `corollary_1_1_of_boundedHeterogeneity`, `remark_86_heterogeneity_rate`, `remark_87_bound`,
  `remark_88_degree_and_signal`.

## Formalization notes

Corollary 1.1 `(84)` inherits `(1 + 8/α)^4` from `(31)` and uniform `κ_sup`, `M_max`, Remark `(87)`
inherits `(1 + 8/α)^2`, Theorem 3 takes the union bound `1 - 2 L p^{2 - γ}` over glasso init and
multi-population tails, and `theorem_3_glasso_init_repaired_rpow` /
`theorem_3_glasso_init_of_boundedHeterogeneity` / `theorem_3_factored_recovery` /
`corollary_1_1_of_boundedHeterogeneity` inherit the repaired `r_max^(1/4)` criterion `(77)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23577

open Filter MeasureTheory Topology
open scoped BigOperators Matrix

/-! ### 3. Theorem 3 (Unconditional Recovery) and Factored `(1)` Local Optimality -/

section Theorem3AndReconstruction

private lemma delta_le_glasso_l {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {α delta : ℝ}
    (hpd : ArePosDef Ω₀) (hE : E.Nonempty) (hsupp : HasCommonSupport Ω₀ E) (hα : 0 < α)
    (hdelta_le : delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ) *
      (1 + 8 / α) ^ 2 * Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E))
    (l : ι) :
    delta ≤ min (1 / (3 * kappaSigma (Ω₀ l)⁻¹))
      (1 / (3 * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * kappaEta (Ω₀ l)⁻¹ E) := by
  have hC1_le := constC1_le (fun l' ↦ (Ω₀ l')⁻¹) E l
  have hκη_pos := kappaEta_pos ((arePosDef_iff Ω₀).mp hpd l).inv hE
  have hks_pos := kappaSigma_pos ((arePosDef_iff Ω₀).mp hpd l).inv
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
  have hκ_le : kappaEta (Ω₀ l)⁻¹ E ≤
      Finset.univ.sup' Finset.univ_nonempty fun l' ↦ kappaEta (Ω₀ l')⁻¹ E :=
    Finset.le_sup' (fun l' ↦ kappaEta (Ω₀ l')⁻¹ E) (Finset.mem_univ l)
  exact hdelta_le.trans (div_le_div₀ (le_min (by positivity) (by positivity))
    hC1_le (by positivity) (by gcongr))

private lemma delta_threshold_of_tail {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    0 < delta ∧ delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
        (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
          Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) ∧
      ∀ l l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹ := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  exact delta_pos_and_le_threshold hpd hsupp
    ((hasTailCondition_iff _ _ _ _ _ _).mp htail).1 hα_pos hmono hδ_pos hbdd_n hn

private lemma prob_compl_tail_union_ge {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {gamma q : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hδ_le : ∀ l l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹)
    {B_init : Set Ω} (hq : ℙ.real B_init ≤ q) :
    let B_S : Set Ω := {ω | ∃ l : ι,
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)}
    1 - ((Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) + q) ≤
      ℙ.real (B_S ∪ B_init)ᶜ := by
  intro B_S
  have hpt := measureReal_exists_entryMaxNorm_sub_ge_le htail hS_meas hcont hmono hδ_pos hδ_bdd
    hδ_le
  have huniv : 1 ≤ ℙ.real (B_S ∪ B_init) + ℙ.real (B_S ∪ B_init)ᶜ := by
    rw [← probReal_univ (μ := ℙ), ← Set.union_compl_self (B_S ∪ B_init)]
    exact measureReal_union_le _ _
  have hunion : ℙ.real (B_S ∪ B_init) ≤
      (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) + q :=
    (measureReal_union_le B_S B_init).trans (add_le_add hpt hq)
  linarith

private lemma quad_bound_of_delta_repaired_rpow {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α delta : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hdelta_pos : 0 < delta)
    (hdelta_le : delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E))
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
        (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2) :
    let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
      (arePosDef_of_hasEigenvalueBounds heig)
    let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) * delta
    let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
    let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
    let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
    2 * u_max * (1 + u_max) ≤ m₀ - r_max := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  have hinv_pd : ArePosDef (fun l ↦ (Ω₀ l)⁻¹) := fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv
  let κsup := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
  let r_max := 2 * κsup * (1 + 8 / α) * delta
  let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
  have hκsup_pos : 0 < κsup := (kappaEta_pos (hinv_pd (Classical.arbitrary ι)) hE).trans_le
    (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ _))
  have hr_pos : 0 < r_max := by dsimp only [r_max]; positivity
  have hC₁_pos : 0 < constC1 (fun l ↦ (Ω₀ l)⁻¹) E := constC1_pos hinv_pd hE
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have h18_pos : 0 < 1 + 8 / α := by positivity
  have hr_le : r_max ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left hdelta_le
      (by positivity : 0 ≤ 2 * κsup * (1 + 8 / α))
    have hsimp : 2 * κsup * (1 + 8 / α) * (constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
        (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * κsup)) =
        constC1 (fun l ↦ (Ω₀ l)⁻¹) E / ((maxRowCard E : ℝ) * (1 + 8 / α)) := by
      field_simp [hd_pos.ne', h18_pos.ne', hκsup_pos.ne']
    have hden : (maxRowCard E : ℝ) ≤ (maxRowCard E : ℝ) * (1 + 8 / α) :=
      le_mul_of_one_le_right hd_pos.le (by linarith [show 0 < 8 / α by positivity])
    exact hmul.trans (hsimp.le.trans (div_le_div_of_nonneg_left hC₁_pos.le hd_pos hden))
  have hr_sig : r_max + r_max ^ ((1 : ℝ) / 4) < E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2| := by
    have hrpow : r_max ^ ((1 : ℝ) / 4) ≤ ε ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hr_pos.le hr_le (by norm_num)
    exact (add_le_add hr_le hrpow).trans_lt
      ((Finset.lt_inf'_iff hE).mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).2)
  have ⟨l₀⟩ := ‹Nonempty ι›; have ⟨p₀, hp₀⟩ := hE
  have hm₁_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| :=
    (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((Finset.le_sup' (fun p : V × V ↦
        |Ω₀ l₀ p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hp₀).trans
        (Finset.le_sup' (fun l : ι ↦ E.sup' hE fun p ↦
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) (Finset.mem_univ l₀)))
  exact quad_bound_of_repaired_rpow hr_pos hm₁_nn hr_sig hrep

private lemma glasso_init_event_prob {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α)
    (Ωg : ι → Ω → Matrix V V ℝ)
    (hmin_sig :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      ∀ l, ∀ p ∈ E, 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l p.1 p.2|)
    (hΩg :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta →
        (Ωg l ω).PosDef ∧
          IsMinOn (glassoObj (S l ω) ((8 / α) * delta)) {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)) :
    let E_init : Ω → Finset (V × V) := fun ω ↦
      Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
    (∀ ω : Ω, (∀ l i j, (i, j) ∈ E ↔ Ωg l ω i j ≠ 0) → E_init ω = E) ∧
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | E_init ω = E} ∧
    ℙ.real {ω | E_init ω ≠ E} ≤
      (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) := by
  intro E_init
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  obtain ⟨hα_pos, hα_le, hIrrep_l⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ := delta_threshold_of_tail htail hn hmono hδ_pos hbdd_n
    hsupp heig hIrrep
  have hE_eq : ∀ ω : Ω, (∀ l i j, (i, j) ∈ E ↔ Ωg l ω i j ≠ 0) → E_init ω = E :=
    fun ω hω ↦ by
      ext p; simp only [E_init, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨l, hl⟩ ↦ (hω l p.1 p.2).mpr hl, fun hp ↦
        ⟨Classical.arbitrary ι, (hω (Classical.arbitrary ι) p.1 p.2).mp hp⟩⟩
  have hexact := lemma_0_1_1_exact_support hpd hsupp hIrrep htail hS_sym hS_meas hcont hmono
    hδ_pos hδ_bdd hbdd_n hn hmin_sig hΩg
  have hge : 1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | E_init ω = E} :=
    hexact.trans (measureReal_mono fun ω hω ↦ hE_eq ω hω)
  set B_S : Set Ω := {ω | ∃ l : ι,
    tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
      Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹)}
  have hpt := measureReal_exists_entryMaxNorm_sub_ge_le htail hS_meas hcont hmono hδ_pos hδ_bdd
    hδ_le
  have hne : ℙ.real {ω | E_init ω ≠ E} ≤
      (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans hpt
    by_contra hnot_B
    have hW : ∀ l : ι, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma) := fun l ↦
      (lt_of_not_ge fun hle ↦ hnot_B (by simpa [B_S] using ⟨l, hle⟩)).le.trans
        (Finset.le_sup' (fun l' : ι ↦
          tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l))
    refine hω (hE_eq ω fun l i j ↦ ?_)
    have hrec := (glasso_support_recovery_deterministic (hS_sym l ω) ((arePosDef_iff Ω₀).mp hpd l)
      ((hasCommonSupport_iff Ω₀ E).mp hsupp l) hα_pos hα_le (hIrrep_l l) hdelta_pos.le rfl
      (hW l) (delta_le_glasso_l hpd hE hsupp hα_pos hdelta_le l)).2
      (Ωg l ω) (hΩg l ω (hW l)).1 (hΩg l ω (hW l)).2
    refine ⟨fun hij h0 ↦ ?_, fun hne ↦ by_contra fun hnot ↦ hne (hrec.1 i j hnot)⟩
    have hdiff := (Matrix.abs_entry_le_entryMaxNorm (Ωg l ω - Ω₀ l) i j).trans hrec.2
    rw [Matrix.sub_apply, h0, zero_sub, abs_neg] at hdiff
    exact (hmin_sig l (i, j) hij).not_ge hdiff
  exact ⟨hE_eq, hge, hne⟩

/-- **Theorem 3** (general edge-estimator union bound, `main2.tex:396-402`). -/
theorem theorem_3_union_bound {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu q : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max)
    (E_init : Ω → Finset (V × V)) (hq : ℙ.real {ω | E_init ω ≠ E} ≤ q)
    (Ωhat : Ω → ι → Matrix V V ℝ)
    (hΩhat :
      let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E; let d := (maxRowCard E : ℝ)
      ∀ ω : Ω, E_init ω = E → Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
          (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω)) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    1 - q ≤ ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} ∧
    1 - ((Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) + q) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta)} := by
  intro delta
  obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ := delta_threshold_of_tail htail hn hmono hδ_pos hbdd_n
    hsupp heig hIrrep
  set B_init : Set Ω := {ω | E_init ω ≠ E}
  have huniv_init : 1 ≤ ℙ.real B_init + ℙ.real B_initᶜ := by
    rw [← probReal_univ (μ := ℙ), ← Set.union_compl_self B_init]; exact measureReal_union_le _ _
  refine ⟨le_trans (by linarith) (measureReal_mono fun ω hω ↦ ?_), ?_⟩
  · have hEq : E_init ω = E := not_not.mp hω
    have hmem := (hΩhat ω hEq).1; rw [hEq] at hmem
    exact ((mem_supNormSupportPosDefBall_iff).mp hmem).2.1
  · refine (prob_compl_tail_union_ge htail hS_meas hcont hmono hδ_pos hδ_bdd hδ_le hq).trans
      (measureReal_mono fun ω hω ↦ ?_)
    have hEq : E_init ω = E := by_contra fun hne ↦ hω (Or.inr hne)
    have hW : ∀ l : ι, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta := fun l ↦
      (lt_of_not_ge fun hle ↦ hω (Or.inl ⟨l, hle⟩)).le.trans
        (Finset.le_sup' (fun l' : ι ↦
          tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l))
    obtain ⟨_, hpdw⟩ := mglasso_pdw_deterministic (fun l ↦ hS_sym l ω) hsupp heig hIrrep hsig
      hdelta_pos hdelta_le hlam_pos hmu_pos hmu_lt hpen_eq hW hquad
    have hω_sol := hΩhat ω hEq; rw [hEq] at hω_sol
    obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hpdw (Ωhat ω) hω_sol.1 hω_sol.2
    rw [Set.mem_ofPred_eq, isMglassoRecovery_iff]
    exact fun l ↦ ⟨h6 l, h7 l, h1 l, fun p hp ↦ ⟨h2 l p hp, h5 l p hp⟩, h3 l⟩

/-- **Theorem 3** specialized to single-population graphical lasso initialization
(`main2.tex:396-402`). -/
theorem theorem_3_glasso_init {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max)
    (Ωg : ι → Ω → Matrix V V ℝ)
    (hmin_sig :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      ∀ l, ∀ p ∈ E, 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l p.1 p.2|)
    (hΩg :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
      ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta →
        (Ωg l ω).PosDef ∧
          IsMinOn (glassoObj (S l ω) ((8 / α) * delta)) {M : Matrix V V ℝ | M.PosDef} (Ωg l ω))
    (Ωhat : Ω → ι → Matrix V V ℝ)
    (hΩhat :
      let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E; let d := (maxRowCard E : ℝ)
      let E_init : Ω → Finset (V × V) := fun ω ↦
        Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
      ∀ ω : Ω, E_init ω = E → Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
          (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω)) :
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} ∧
    1 - 2 * (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta)} := by
  let E_init : Ω → Finset (V × V) := fun ω ↦
    Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
  obtain ⟨_, hinit_ge, hinit_le⟩ := glasso_init_event_prob htail hn hS_sym hS_meas hcont hmono
    hδ_pos hδ_bdd hbdd_n hsupp heig hIrrep Ωg hmin_sig hΩg
  have hsup_prob : 1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} := by
    refine hinit_ge.trans (measureReal_mono fun ω hEq ↦ ?_)
    have hmem := (hΩhat ω hEq).1
    change Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) _ at hmem
    rw [show E_init ω = E from hEq] at hmem
    exact ((mem_supNormSupportPosDefBall_iff).mp hmem).2.1
  have hU := (theorem_3_union_bound htail hn hS_sym hS_meas hcont hmono hδ_pos hδ_bdd hbdd_n hsupp
    heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq hquad E_init hinit_le Ωhat hΩhat).2
  exact ⟨hsup_prob, le_trans (by linarith) hU⟩

/-- Hadamard factor reconstruction and local optimality for the factored `(1)` problem
(`main2.tex:403-408`). -/
theorem mglasso_hadamard_reconstruction_and_factored_isMinOn {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ Ωhat : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hsig : HasMinSignalStrength Ω₀ E)
    (hΩhat_mem : Ωhat ∈ supNormSupportPosDefBall Ω₀ E
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)))
    (hΩhat_min : IsMinOn (mglassoObj S lam mu)
      (supNormSupportPosDefBall Ω₀ E
        (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))) Ωhat) :
    let Θhat := meanMat Ωhat
    let Γhat : ι → Matrix V V ℝ := fun l ↦
      Matrix.of fun i j ↦ if Θhat i j = 0 then 0 else Ωhat l i j / Θhat i j
    (∀ i j : V, Θhat i j = 0 → ∀ l : ι, Ωhat l i j = 0) ∧
    (∀ l : ι, Ωhat l = Θhat ⊙ Γhat l) ∧ IdentifiableHadamard Θhat Γhat ∧
    (∀ i j : V, Θhat i j ≠ 0 → meanMat Γhat i j = 1) ∧
    IsMinOn (fun p : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦ mglassoPenObj S lam mu p.1 p.2)
      {p : Matrix V V ℝ × (ι → Matrix V V ℝ) | IdentifiableHadamard p.1 p.2 ∧
        (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E
          (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))} (Θhat, Γhat) := by
  intro Θhat Γhat
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hC₁ := constC1_pos ((arePosDef_iff _).mpr fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hd : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have hmin : ∀ p ∈ E, constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ) <
      |meanMat Ω₀ p.1 p.2| := fun p hp ↦ by
    linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 p hp,
      Real.rpow_pos_of_pos (div_pos hC₁ hd) (1 / 4)]
  have hmask : ∀ i j : V, Θhat i j = 0 → ∀ l : ι, Ωhat l i j = 0 := fun i j h0 l ↦ by
    by_cases hij : (i, j) ∈ E
    · exact False.elim ((meanSignSubgrad_eq_on_ball hmin
        ((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).2.2 hij).1 h0)
    · exact (hasSupportIn_iff (Ωhat l) E).mp
        (((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).2.1 l) i j hij
  obtain ⟨hprod, hid, _⟩ := glassoInitDecomp_of_zero_mask Ωhat hmask
  rw [glassoInitTheta_def, glassoInitGamma_def] at hprod hid
  have hmean1 : ∀ i j : V, Θhat i j ≠ 0 → meanMat Γhat i j = 1 :=
    ((identifiableHadamard_iff Θhat Γhat).mp hid).2
  have heq_hat := mglassoPenObj_eq_mglassoObj S lam mu Ωhat Θhat Γhat hprod hid
  refine ⟨hmask, hprod, hid, hmean1, fun ⟨Θ', Γ'⟩ ⟨hid', hball'⟩ ↦ ?_⟩
  have heq' := mglassoPenObj_eq_mglassoObj S lam mu (fun l ↦ Θ' ⊙ Γ' l) Θ' Γ' (fun _ ↦ rfl) hid'
  change mglassoPenObj S lam mu Θhat Γhat ≤ mglassoPenObj S lam mu Θ' Γ'
  rw [heq_hat, heq']; exact isMinOn_iff.mp hΩhat_min _ hball'

private lemma isHermitian_glassoInitGamma {V ι : Type*} [Fintype ι] {Ω : ι → Matrix V V ℝ}
    (hΩ : ∀ l : ι, (Ω l).IsHermitian) (l : ι) :
    (Matrix.of fun i j ↦ if meanMat Ω i j = 0 then 0 else Ω l i j / meanMat Ω i j).IsHermitian := by
  have hΘ := isHermitian_meanMat hΩ
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have h1 : meanMat Ω j i = meanMat Ω i j := by simpa using hΘ.apply i j
  have h2 : Ω l j i = Ω l i j := by simpa using (hΩ l).apply i j
  rw [h1, h2]

private lemma factored_isMinOn_unique {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ Ωhat : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ α lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hsig : HasMinSignalStrength Ω₀ E) (hlam : 0 ≤ lam) (hmu_nn : 0 ≤ mu)
    (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hΩhat_mem : Ωhat ∈ supNormSupportPosDefBall Ω₀ E
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)))
    (hΩhat_min : IsMinOn (mglassoObj S lam mu)
      (supNormSupportPosDefBall Ω₀ E
        (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))) Ωhat)
    {Θhat : Matrix V V ℝ} {Γhat : ι → Matrix V V ℝ}
    (hprod : ∀ l : ι, Ωhat l = Θhat ⊙ Γhat l) (hid : IdentifiableHadamard Θhat Γhat)
    {p : Matrix V V ℝ × (ι → Matrix V V ℝ)}
    (hp_id : IdentifiableHadamard p.1 p.2)
    (hp_ball : (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)))
    (hp_min : IsMinOn
      (fun q : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦ mglassoPenObj S lam mu q.1 q.2)
      {q : Matrix V V ℝ × (ι → Matrix V V ℝ) | IdentifiableHadamard q.1 q.2 ∧
        (fun l ↦ q.1 ⊙ q.2 l) ∈ supNormSupportPosDefBall Ω₀ E
          (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))} p) :
    p = (Θhat, Γhat) := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hC₁ := constC1_pos ((arePosDef_iff _).mpr fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hd : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  set ε : ℝ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
  have hmin : ∀ q ∈ E, ε < |meanMat Ω₀ q.1 q.2| := fun q hq ↦ by
    linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 q hq,
      Real.rpow_pos_of_pos (div_pos hC₁ hd) (1 / 4)]
  let Ω' : ι → Matrix V V ℝ := fun l ↦ p.1 ⊙ p.2 l
  have hΩ'_min : IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ω' := by
    intro Ω'' hΩ''_mem
    have hmask'' : ∀ i j : V, meanMat Ω'' i j = 0 → ∀ l : ι, Ω'' l i j = 0 := fun i j h0 l ↦ by
      by_cases hij : (i, j) ∈ E
      · exact False.elim ((meanSignSubgrad_eq_on_ball hmin
          ((mem_supNormSupportPosDefBall_iff).mp hΩ''_mem).2.2 hij).1 h0)
      · exact (hasSupportIn_iff (Ω'' l) E).mp
          (((mem_supNormSupportPosDefBall_iff).mp hΩ''_mem).2.1 l) i j hij
    obtain ⟨Θ'', Γ'', hprod'', hid'', _, heq''⟩ :=
      exists_hadamard_decomp_mglassoPenObj_eq S lam mu Ω'' hmask''
    have hball'' : (fun l ↦ Θ'' ⊙ Γ'' l) ∈ supNormSupportPosDefBall Ω₀ E ε := by
      have hfun : (fun l ↦ Θ'' ⊙ Γ'' l) = Ω'' := funext fun l ↦ (hprod'' l).symm
      rwa [hfun]
    have hle_pen := isMinOn_iff.mp hp_min (Θ'', Γ'') ⟨hid'', hball''⟩
    have heq' := mglassoPenObj_eq_mglassoObj S lam mu Ω' p.1 p.2 (fun _ ↦ rfl) hp_id
    change mglassoObj S lam mu Ω' ≤ mglassoObj S lam mu Ω''
    rw [← heq', ← heq'']
    exact hle_pen
  have hmu_sc := hmu_lt.trans (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  have hΩ_eq := eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall S hsupp heig hmin hlam hmu_nn
    hmu_sc hp_ball hΩhat_mem hΩ'_min hΩhat_min
  obtain ⟨hΘ, hΓ⟩ := eq_of_identifiableHadamard hp_id hid fun l ↦ by
    calc p.1 ⊙ p.2 l = Ω' l := rfl
      _ = Ωhat l := congrFun hΩ_eq l
      _ = Θhat ⊙ Γhat l := hprod l
  exact Prod.ext hΘ hΓ

/-- Worst-case inverse tail deviation $\delta = \max_l \delta_f(n_l, p^\gamma)$ across
populations. -/
def tailMaxDelta {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (f : ℕ → ℝ → ℝ) (n : ι → ℕ) (gamma : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
    tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma)

lemma tailMaxDelta_def {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (f : ℕ → ℝ → ℝ) (n : ι → ℕ) (gamma : ℝ) :
    tailMaxDelta (V := V) f n gamma = Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) := by rfl

/-- Single-population graphical lasso initialization family $\Omega^g$ at penalty
$(8/\alpha)\delta$ with minimum nonzero signal separation on $E$. -/
def IsGlassoInitFamily {Ω V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (n : ι → ℕ) (f : ℕ → ℝ → ℝ) (α gamma : ℝ) (Ωg : ι → Ω → Matrix V V ℝ) : Prop :=
  let delta := tailMaxDelta (V := V) f n gamma
  (∀ l, ∀ p ∈ E, 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l p.1 p.2|) ∧
    ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta →
      (Ωg l ω).PosDef ∧
        IsMinOn (glassoObj (S l ω) ((8 / α) * delta)) {M : Matrix V V ℝ | M.PosDef} (Ωg l ω)

@[simp, grind =]
lemma isGlassoInitFamily_iff {Ω V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (n : ι → ℕ) (f : ℕ → ℝ → ℝ) (α gamma : ℝ) (Ωg : ι → Ω → Matrix V V ℝ) :
    IsGlassoInitFamily S Ω₀ E n f α gamma Ωg ↔
      let delta := tailMaxDelta (V := V) f n gamma
      (∀ l, ∀ p ∈ E, 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l p.1 p.2|) ∧
        ∀ l ω, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤ delta →
          (Ωg l ω).PosDef ∧
            IsMinOn (glassoObj (S l ω) ((8 / α) * delta)) {M : Matrix V V ℝ | M.PosDef} (Ωg l ω) :=
  Iff.rfl

/-- Local Mglasso solver $\hat{\Omega}$ on the initial support neighborhood
$\mathcal{B}_{\infty, \hat{E}_{\mathrm{init}}}^+(C_1 / d)$. -/
def IsMglassoInitSolver {Ω V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (lam mu : ℝ) (Ωg : ι → Ω → Matrix V V ℝ) (Ωhat : Ω → ι → Matrix V V ℝ) : Prop :=
  let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
  let d := (maxRowCard E : ℝ)
  let E_init : Ω → Finset (V × V) := fun ω ↦
    Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
  ∀ ω : Ω, E_init ω = E → Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
    IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
      (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω)

@[simp, grind =]
lemma isMglassoInitSolver_iff {Ω V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι]
    (S : ι → Ω → Matrix V V ℝ) (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (lam mu : ℝ) (Ωg : ι → Ω → Matrix V V ℝ) (Ωhat : Ω → ι → Matrix V V ℝ) :
    IsMglassoInitSolver S Ω₀ E lam mu Ωg Ωhat ↔
      let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
      let d := (maxRowCard E : ℝ)
      let E_init : Ω → Finset (V × V) := fun ω ↦
        Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
      ∀ ω : Ω, E_init ω = E → Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
          (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω) := Iff.rfl

/-- **Theorem 3** specialized to graphical lasso initialization under the repaired `r_max^(1/4)`
heterogeneity condition `(77)` (`main2.tex:396-402`). -/
theorem theorem_3_glasso_init_repaired_rpow {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq : mu + lam / (Fintype.card ι : ℝ) = (8 / α) * tailMaxDelta (V := V) f n gamma)
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * tailMaxDelta (V := V) f n gamma
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
        (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2)
    (Ωg : ι → Ω → Matrix V V ℝ) (hinit : IsGlassoInitFamily S Ω₀ E n f α gamma Ωg)
    (Ωhat : Ω → ι → Matrix V V ℝ) (hΩhat : IsMglassoInitSolver S Ω₀ E lam mu Ωg Ωhat) :
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} ∧
    1 - 2 * (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * tailMaxDelta (V := V) f n gamma)} := by
  obtain ⟨hdelta_pos, hdelta_le, _⟩ := delta_threshold_of_tail htail hn hmono hδ_pos hbdd_n
    hsupp heig hIrrep
  exact theorem_3_glasso_init htail hn hS_sym hS_meas hcont hmono hδ_pos hδ_bdd hbdd_n hsupp
    heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq
    (quad_bound_of_delta_repaired_rpow hsupp heig hIrrep hsig hdelta_pos hdelta_le hrep)
    Ωg hinit.1 hinit.2 Ωhat hΩhat

/-- **Theorem 3** specialized to graphical lasso initialization under Assumption 6.2
(`HasBoundedHeterogeneity`), `c^4 ≤ κsup * (1 + 8/α) / 8`, and `r_max ≤ 1 / 256`
(`main2.tex:396-402`). -/
theorem theorem_3_glasso_init_of_boundedHeterogeneity {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ}
    {E : Finset (V × V)} {n : ι → ℕ} {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ}
    {L₁ α gamma lam mu c : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq : mu + lam / (Fintype.card ι : ℝ) = (8 / α) * tailMaxDelta (V := V) f n gamma)
    (hhet : HasBoundedHeterogeneity Ω₀ E (tailMaxDelta (V := V) f n gamma) c)
    (hc : c ^ 4 ≤ (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) / 8)
    (hr_small : 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) * tailMaxDelta (V := V) f n gamma ≤ 1 / 256)
    (Ωg : ι → Ω → Matrix V V ℝ) (hinit : IsGlassoInitFamily S Ω₀ E n f α gamma Ωg)
    (Ωhat : Ω → ι → Matrix V V ℝ) (hΩhat : IsMglassoInitSolver S Ω₀ E lam mu Ωg Ωhat) :
    1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} ∧
    1 - 2 * (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
      ℙ.real {ω | IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (Ωhat ω) E lam mu (fun l ↦
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * tailMaxDelta (V := V) f n gamma)} := by
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, _, _⟩ := delta_threshold_of_tail htail hn hmono hδ_pos hbdd_n
    hsupp heig hIrrep
  exact theorem_3_glasso_init_repaired_rpow htail hn hS_sym hS_meas hcont hmono hδ_pos hδ_bdd
    hbdd_n hsupp heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq
    (repaired_rpow_of_boundedHeterogeneity hE hα_pos hdelta_pos hhet hc hr_small)
    Ωg hinit Ωhat hΩhat

/-- **Theorem 3** factored `(1)` reconstruction, symmetry, and local optimality under the
repaired `r_max^(1/4)` heterogeneity condition. -/
theorem theorem_3_factored_recovery {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S : ι → Ω → Matrix V V ℝ} {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} {L₁ α gamma lam mu : ℝ}
    (htail : HasTailCondition ℙ S (fun l ↦ (Ω₀ l)⁻¹) n f v₀)
    (hn : ∀ l, sampleThresholdN f (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < n l)
    (hS_sym : ∀ l ω, (S l ω).IsHermitian) (hS_meas : ∀ l, AEMeasurable (S l) ℙ)
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hbdd_n : BddAbove {m : ℕ | f m (glassoSampleThreshold Ω₀ E v₀ α) ≤
      (Fintype.card V : ℝ) ^ gamma})
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq : mu + lam / (Fintype.card ι : ℝ) = (8 / α) * tailMaxDelta (V := V) f n gamma)
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * tailMaxDelta (V := V) f n gamma
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
        (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2)
    (Ωg : ι → Ω → Matrix V V ℝ) (hinit : IsGlassoInitFamily S Ω₀ E n f α gamma Ωg)
    (Ωhat : Ω → ι → Matrix V V ℝ) (hΩhat : IsMglassoInitSolver S Ω₀ E lam mu Ωg Ωhat) :
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    ∃ (Θhat : Ω → Matrix V V ℝ) (Γhat : Ω → ι → Matrix V V ℝ),
      (1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
        ℙ.real {ω |
          (Θhat ω).IsHermitian ∧ (∀ l : ι, (Γhat ω l).IsHermitian) ∧
          (∀ i j : V, Θhat ω i j = 0 → ∀ l : ι, Ωhat ω l i j = 0) ∧
          (∀ l : ι, Ωhat ω l = Θhat ω ⊙ Γhat ω l) ∧
          IdentifiableHadamard (Θhat ω) (Γhat ω) ∧
          (∀ i j : V, Θhat ω i j ≠ 0 → meanMat (Γhat ω) i j = 1) ∧
          IsMinOn (fun p : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦
              mglassoPenObj (fun l ↦ S l ω) lam mu p.1 p.2)
            {p : Matrix V V ℝ × (ι → Matrix V V ℝ) | IdentifiableHadamard p.1 p.2 ∧
              (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d)}
            (Θhat ω, Γhat ω) ∧
          (∀ p : Matrix V V ℝ × (ι → Matrix V V ℝ),
            IdentifiableHadamard p.1 p.2 →
            (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) →
            IsMinOn (fun q : Matrix V V ℝ × (ι → Matrix V V ℝ) ↦
                mglassoPenObj (fun l ↦ S l ω) lam mu q.1 q.2)
              {q : Matrix V V ℝ × (ι → Matrix V V ℝ) | IdentifiableHadamard q.1 q.2 ∧
                (fun l ↦ q.1 ⊙ q.2 l) ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d)} p →
            p = (Θhat ω, Γhat ω))}) ∧
      (1 - 2 * (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
        ℙ.real {ω |
          IsMglassoRecovery (fun l ↦ S l ω) Ω₀ (fun l ↦ Θhat ω ⊙ Γhat ω l) E lam mu
            (fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) *
              tailMaxDelta (V := V) f n gamma)}) := by
  intro C₁ d
  let Θhat : Ω → Matrix V V ℝ := fun ω ↦ meanMat (Ωhat ω)
  let Γhat : Ω → ι → Matrix V V ℝ := fun ω l ↦
    Matrix.of fun i j ↦ if Θhat ω i j = 0 then 0 else Ωhat ω l i j / Θhat ω i j
  refine ⟨Θhat, Γhat, ?_, ?_⟩
  · let E_init : Ω → Finset (V × V) := fun ω ↦
      Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
    obtain ⟨_, hinit_ge, _⟩ := glasso_init_event_prob htail hn hS_sym hS_meas hcont hmono
      hδ_pos hδ_bdd hbdd_n hsupp heig hIrrep Ωg hinit.1 hinit.2
    refine hinit_ge.trans (measureReal_mono fun ω hEq ↦ ?_)
    have hsol := hΩhat ω hEq
    change Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
      IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
        (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω) at hsol
    rw [show E_init ω = E from hEq] at hsol
    have hΩ_sym : ∀ l : ι, (Ωhat ω l).IsHermitian := fun l ↦
      (((mem_supNormSupportPosDefBall_iff).mp hsol.1).1 l).isHermitian
    obtain ⟨hmask, hprod, hid, hmean1, hpen_min⟩ :=
      mglasso_hadamard_reconstruction_and_factored_isMinOn (fun l ↦ S l ω)
        hsupp heig hsig hsol.1 hsol.2
    refine ⟨isHermitian_meanMat hΩ_sym, isHermitian_glassoInitGamma hΩ_sym,
      hmask, hprod, hid, hmean1, hpen_min, fun p hp_id hp_ball hp_min ↦ ?_⟩
    exact factored_isMinOn_unique (fun l ↦ S l ω) hsupp heig hsig hlam_pos.le hmu_pos.le
      hmu_lt hsol.1 hsol.2 hprod hid hp_id hp_ball hp_min
  · obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ := delta_threshold_of_tail htail hn hmono hδ_pos hbdd_n
      hsupp heig hIrrep
    let E_init : Ω → Finset (V × V) := fun ω ↦
      Finset.univ.filter fun p : V × V ↦ ∃ l : ι, Ωg l ω p.1 p.2 ≠ 0
    obtain ⟨_, _, hinit_le⟩ := glasso_init_event_prob htail hn hS_sym hS_meas hcont hmono
      hδ_pos hδ_bdd hbdd_n hsupp heig hIrrep Ωg hinit.1 hinit.2
    have hquad := quad_bound_of_delta_repaired_rpow hsupp heig hIrrep hsig hdelta_pos hdelta_le hrep
    have hunion := prob_compl_tail_union_ge htail hS_meas hcont hmono hδ_pos hδ_bdd hδ_le hinit_le
    refine le_trans (by linarith) (hunion.trans (measureReal_mono fun ω hω ↦ ?_))
    have hEq : E_init ω = E := by_contra fun hne ↦ hω (Or.inr hne)
    have hW : ∀ l : ι, Matrix.entryMaxNorm (S l ω - (Ω₀ l)⁻¹) ≤
        tailMaxDelta (V := V) f n gamma := fun l ↦
      (lt_of_not_ge fun hle ↦ hω (Or.inl ⟨l, hle⟩)).le.trans
        (Finset.le_sup' (fun l' : ι ↦
          tailDeviationDelta f (n l') ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l))
    obtain ⟨_, hpdw⟩ := mglasso_pdw_deterministic (fun l ↦ hS_sym l ω) hsupp heig hIrrep hsig
      hdelta_pos hdelta_le hlam_pos hmu_pos hmu_lt hpen_eq hW hquad
    have hsol := hΩhat ω hEq
    change Ωhat ω ∈ supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d) ∧
      IsMinOn (mglassoObj (fun l ↦ S l ω) lam mu)
        (supNormSupportPosDefBall Ω₀ (E_init ω) (C₁ / d)) (Ωhat ω) at hsol
    rw [show E_init ω = E from hEq] at hsol
    obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hpdw (Ωhat ω) hsol.1 hsol.2
    obtain ⟨_, hprod, _, _, _⟩ := mglasso_hadamard_reconstruction_and_factored_isMinOn
      (fun l ↦ S l ω) hsupp heig hsig hsol.1 hsol.2
    have hΩ_eq : (fun l ↦ Θhat ω ⊙ Γhat ω l) = Ωhat ω := funext fun l ↦ (hprod l).symm
    rw [Set.mem_ofPred_eq, hΩ_eq, isMglassoRecovery_iff]
    exact fun l ↦ ⟨h6 l, h7 l, h1 l, fun p hp ↦ ⟨h2 l p hp, h5 l p hp⟩, h3 l⟩

end Theorem3AndReconstruction

/-! ### 4. Sub-Gaussian Corollary 1.1 and Remarks `(86)`–`(88)` -/

section Corollary11AndRemark87

private lemma mul_sup'_eq_sup'_mul {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    {a : ℝ} (ha : 0 ≤ a) : a * s.sup' hs f = s.sup' hs (fun x ↦ a * f x) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) ha)
  obtain ⟨x₀, hx₀, hmax⟩ := s.exists_mem_eq_sup' hs f
  rw [hmax]; exact Finset.le_sup' (fun x ↦ a * f x) hx₀

private lemma inv_edgeHessianBlock_diag_ge {V : Type*} [Finite V] [DecidableEq V]
    {S₀ : Matrix V V ℝ} (hS₀ : S₀.PosDef) {E : Finset (V × V)} (r : V) (hrr : (r, r) ∈ E) :
    (S₀ r r)⁻¹ ^ 2 ≤ kappaEta S₀ E := by
  let B := edgeHessianBlock S₀ E E; have hB : B.PosDef := posDef_edgeHessianBlock hS₀ E
  let idx : E := ⟨(r, r), hrr⟩; let e : E → ℝ := Pi.single idx 1
  have hB_diag : B idx idx = S₀ r r ^ 2 := by simp [B, edgeHessianBlock_apply, idx, sq]
  have hB_pos : 0 < B idx idx := by rw [hB_diag]; exact pow_pos hS₀.diag_pos 2
  let v : E → ℝ := B⁻¹ *ᵥ e
  have hBv : B *ᵥ v = e := by
    have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
  have hv_eq : ∀ i : E, v i = B⁻¹ i idx := fun i ↦ by
    simp [v, e]
  have hve : v ⬝ᵥ e = B⁻¹ idx idx := by simp [dotProduct, hv_eq, e, Pi.single_apply]
  have heBe : e ⬝ᵥ B *ᵥ e = B idx idx := by
    simp [dotProduct, Matrix.mulVec_apply, e, Pi.single_apply]
  have hee : e ⬝ᵥ e = 1 := by simp [dotProduct, e, Pi.single_apply]
  have hvBe : v ⬝ᵥ B *ᵥ e = 1 := by
    have hsym : Bᵀ = B := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hB.isHermitian
    calc v ⬝ᵥ B *ᵥ e = (v ᵥ* B) ⬝ᵥ e := Matrix.dotProduct_mulVec v B e
      _ = (Bᵀ *ᵥ v) ⬝ᵥ e := by rw [Matrix.mulVec_transpose]
      _ = e ⬝ᵥ e := by rw [hsym, hBv]
      _ = 1 := hee
  have hquad : (v - (B idx idx)⁻¹ • e) ⬝ᵥ B *ᵥ (v - (B idx idx)⁻¹ • e) =
      B⁻¹ idx idx - (B idx idx)⁻¹ := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      hBv, heBe, hve, hvBe, hee]
    simp only [smul_eq_mul]; field_simp [hB_pos.ne']; ring
  have hnonneg : 0 ≤ (v - (B idx idx)⁻¹ • e) ⬝ᵥ B *ᵥ (v - (B idx idx)⁻¹ • e) :=
    hB.posSemidef.dotProduct_mulVec_nonneg _
  rw [hquad] at hnonneg
  have hinv_le : (S₀ r r)⁻¹ ^ 2 ≤ B⁻¹ idx idx := by rw [inv_pow, ← hB_diag]; linarith
  exact hinv_le.trans ((le_abs_self _).trans (abs_entry_le_lInfOpNorm B⁻¹ idx idx))

/-- Explicit `48 * √2` upper bound on `subGaussianNFormula` at `glassoSampleThreshold`. -/
theorem subGaussianNFormula_le_explicit_48_sqrt2 {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ α K₁ gamma : ℝ} (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hα_pos : 0 < α) (hK₁ : 0 < K₁) (hγ : 2 < gamma) :
    let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
    let v₀ : ι → ℝ := fun l ↦
      (8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)⁻¹
    let κsup := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦ kappaEta (Ω₀ l)⁻¹ E
    let M_C1 := Finset.univ.sup' Finset.univ_nonempty fun l₁ : ι ↦
      max (kappaSigma (Ω₀ l₁)⁻¹) ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)
    let C_unif := (48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1) ^ 2
    subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card V : ℝ) ^ gamma) ≤
      C_unif * (maxRowCard E : ℝ) ^ 2 * (1 + 8 / α) ^ 4 *
        Real.log (4 * (Fintype.card V : ℝ) ^ gamma) := by
  intro M_max v₀ κsup M_C1 C_unif
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hinv_pd : ArePosDef (fun l ↦ (Ω₀ l)⁻¹) := fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv
  have hM_l_pos : ∀ l : ι, 0 < Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r :=
    fun l ↦ (hinv_pd l).diag_pos.trans_le (Finset.le_sup' (fun r : V ↦ (Ω₀ l)⁻¹ r r)
      (Finset.mem_univ (Classical.arbitrary V)))
  have hv₀_pos : ∀ l : ι, 0 < v₀ l := fun l ↦ by dsimp only [v₀]; have := hM_l_pos l; positivity
  have hthresh_pos := glassoSampleThreshold_pos hpd hsupp hv₀_pos hα_pos
  have hp_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hpg_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ gamma :=
    Real.one_le_rpow hp_ge (zero_lt_two.trans hγ).le
  have hlog_nn : 0 ≤ Real.log (4 * (Fintype.card V : ℝ) ^ gamma) := Real.log_nonneg (by linarith)
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
  have hd_ge1 : (1 : ℝ) ≤ maxRowCard E := by
    exact_mod_cast maxRowCard_pos_of_commonSupport hsupp hpd
  have hκsup_pos : 0 < κsup := (kappaEta_pos (hinv_pd (Classical.arbitrary ι)) hE).trans_le
    (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ _))
  have hMC1_pos : 0 < M_C1 :=
    (lt_max_of_lt_left (kappaSigma_pos (hinv_pd (Classical.arbitrary ι)))).trans_le
      (Finset.le_sup' (fun l₁ : ι ↦ max (kappaSigma (Ω₀ l₁)⁻¹)
        ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)) (Finset.mem_univ _))
  have hMmax_nn : 0 ≤ M_max := (hM_l_pos (Classical.arbitrary ι)).le.trans
    (Finset.le_sup' (fun l ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ (Ω₀ l)⁻¹ r r)
      (Finset.mem_univ _))
  have hMC1_eq : constC1 (fun l ↦ (Ω₀ l)⁻¹) E = (3 * M_C1)⁻¹ := by
    rw [constC1_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun l₁ _ ↦ ?_)
    · obtain ⟨l₁, _, hl₁⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
        (fun l₁ : ι ↦ max (kappaSigma (Ω₀ l₁)⁻¹)
          ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E))
      refine (Finset.inf'_le _ (Finset.mem_univ l₁)).trans_eq ?_
      have hks := kappaSigma_pos (hinv_pd l₁); have hke := kappaEta_pos (hinv_pd l₁) hE
      dsimp only [M_C1]
      rw [hl₁, one_div, one_div, min_eq_iff]
      rcases le_total (kappaSigma (Ω₀ l₁)⁻¹)
          ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E) with h | h
      · right; rw [max_eq_right h]
        exact ⟨by rw [mul_assoc], inv_anti₀ (by positivity) (by nlinarith)⟩
      · left; rw [max_eq_left h]
        exact ⟨rfl, inv_anti₀ (by positivity) (by nlinarith)⟩
    · have hle := Finset.le_sup' (fun k : ι ↦ max (kappaSigma (Ω₀ k)⁻¹)
        ((kappaSigma (Ω₀ k)⁻¹) ^ 3 * kappaEta (Ω₀ k)⁻¹ E)) (Finset.mem_univ l₁)
      have hks := kappaSigma_pos (hinv_pd l₁); have hke := kappaEta_pos (hinv_pd l₁) hE
      refine le_min ?_ ?_
      · rw [one_div]
        exact inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hle) (by norm_num))
      · rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        have hmul3 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hle)
          (by norm_num : (0 : ℝ) ≤ 3)
        linarith
  have h48 : (48 * Real.sqrt 2) ^ 2 = 4608 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hC_eq : C_unif = 4608 * κsup ^ 2 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 * M_C1 ^ 2 := by
    dsimp only [C_unif]
    rw [show (48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1) ^ 2 =
      (48 * Real.sqrt 2) ^ 2 * κsup ^ 2 * (1 + 12 * K₁ ^ 2) ^ 2 *
        M_max ^ 2 * M_C1 ^ 2 by ring, h48]
  rw [glassoSampleThreshold_def] at hthresh_pos ⊢
  rcases min_cases (constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * κsup))
      (Finset.univ.inf' Finset.univ_nonempty fun l ↦ (v₀ l)⁻¹) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · change min (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * κsup))
      (Finset.univ.inf' Finset.univ_nonempty fun l ↦ (v₀ l)⁻¹) =
      constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * κsup) at hmin
    rw [hmin, subGaussianNFormula_def, hMC1_eq, hC_eq]
    refine le_of_eq (by field_simp [hMC1_pos.ne', hd_pos.ne', hα_pos.ne', hκsup_pos.ne']; ring)
  · obtain ⟨l₁, _, hl₁⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty fun l ↦ (v₀ l)⁻¹
    rw [hmin, hl₁]
    obtain ⟨r₀, _, hr₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (fun r : V ↦ (Ω₀ l₁)⁻¹ r r)
    have hr₀_pos : 0 < (Ω₀ l₁)⁻¹ r₀ r₀ := (hinv_pd l₁).diag_pos
    have hdiag_mem : (r₀, r₀) ∈ E :=
      ((hasCommonSupport_iff Ω₀ E).mp hsupp l₁ r₀ r₀).mpr
        ((arePosDef_iff Ω₀).mp hpd l₁).diag_pos.ne'
    have hinv_eta : ((Ω₀ l₁)⁻¹ r₀ r₀)⁻¹ ^ 2 ≤ κsup :=
      (inv_edgeHessianBlock_diag_ge (hinv_pd l₁) r₀ hdiag_mem).trans
        (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ l₁))
    have hsig_le : (Ω₀ l₁)⁻¹ r₀ r₀ ≤ M_C1 :=
      ((le_abs_self _).trans (abs_entry_le_lInfOpNorm (Ω₀ l₁)⁻¹ r₀ r₀)).trans
        ((le_max_left _ _).trans (Finset.le_sup' (fun l : ι ↦ max (kappaSigma (Ω₀ l)⁻¹)
          ((kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) (Finset.mem_univ l₁)))
    have h1_le : 1 ≤ κsup * M_C1 ^ 2 := by
      have hstep := mul_le_mul hinv_eta (pow_le_pow_left₀ hr₀_pos.le hsig_le 2)
        (sq_nonneg _) hκsup_pos.le
      have hsq_eq : ((Ω₀ l₁)⁻¹ r₀ r₀)⁻¹ ^ 2 * ((Ω₀ l₁)⁻¹ r₀ r₀) ^ 2 = 1 := by
        field_simp [hr₀_pos.ne']
      linarith
    have hsq_ratio : M_max ^ 2 / ((Ω₀ l₁)⁻¹ r₀ r₀) ^ 2 ≤ κsup ^ 2 * M_max ^ 2 * M_C1 ^ 2 := by
      have h1 : (((Ω₀ l₁)⁻¹ r₀ r₀)⁻¹) ^ 2 ≤ κsup ^ 2 * M_C1 ^ 2 := by
        calc (((Ω₀ l₁)⁻¹ r₀ r₀)⁻¹) ^ 2 = (((Ω₀ l₁)⁻¹ r₀ r₀)⁻¹) ^ 2 * 1 := (mul_one _).symm
          _ ≤ κsup * (κsup * M_C1 ^ 2) := mul_le_mul hinv_eta h1_le zero_le_one hκsup_pos.le
          _ = κsup ^ 2 * M_C1 ^ 2 := by ring
      rw [div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
    have hv₀_inv : (v₀ l₁)⁻¹ = 8 * (1 + 12 * K₁ ^ 2) * (Ω₀ l₁)⁻¹ r₀ r₀ := by
      dsimp only [v₀]; rw [hr₀, inv_inv]
    rw [subGaussianNFormula_def, hv₀_inv]
    have hleft_eq : 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 *
          (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) /
            (8 * (1 + 12 * K₁ ^ 2) * (Ω₀ l₁)⁻¹ r₀ r₀) ^ 2) =
        2 * (M_max ^ 2 / ((Ω₀ l₁)⁻¹ r₀ r₀) ^ 2) *
          Real.log (4 * (Fintype.card V : ℝ) ^ gamma) := by
      have hB : 1 + 12 * K₁ ^ 2 ≠ 0 := by positivity
      field_simp [hB, hr₀_pos.ne']; ring
    rw [hleft_eq, hC_eq]; refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    have h1 : (1 : ℝ) ≤ (1 + 12 * K₁ ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg K₁])
    have h2 : (1 : ℝ) ≤ (maxRowCard E : ℝ) ^ 2 := one_le_pow₀ hd_ge1
    have h3 : (1 : ℝ) ≤ (1 + 8 / α) ^ 4 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hprod_ge : κsup ^ 2 * M_max ^ 2 * M_C1 ^ 2 ≤ κsup ^ 2 * (1 + 12 * K₁ ^ 2) ^ 2 *
        M_max ^ 2 * M_C1 ^ 2 * (maxRowCard E : ℝ) ^ 2 * (1 + 8 / α) ^ 4 := by
      calc κsup ^ 2 * M_max ^ 2 * M_C1 ^ 2
          = κsup ^ 2 * 1 * M_max ^ 2 * M_C1 ^ 2 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have hQ_nn : 0 ≤ κsup ^ 2 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 * M_C1 ^ 2 *
        (maxRowCard E : ℝ) ^ 2 * (1 + 8 / α) ^ 4 := by positivity
    linarith

private lemma subGaussianDelta_pos_and_le_threshold {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)}
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α K₁ gamma : ℝ}
    (hn : ∀ l, 0 < n l) (hpop : IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁) (hγ : 2 < gamma)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α)
    (hn_unif :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let v₀ : ι → ℝ := fun l ↦
        (8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)⁻¹
      ∀ l : ι, subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card V : ℝ) ^ gamma) < (n l : ℝ)) :
    let M_l : ι → ℝ := fun l ↦ Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma)
    0 < delta ∧
      delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) ∧
      ∀ l l₁ : ι, subGaussianDeltaFormula K₁ (M_l l) (n l)
        ((Fintype.card V : ℝ) ^ gamma) ≤ 8 * (1 + 12 * K₁ ^ 2) * M_l l₁ := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  have hK₁ := hpop.1
  let M_l : ι → ℝ := fun l ↦ Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
  let M_max := Finset.univ.sup' Finset.univ_nonempty M_l
  let v₀ : ι → ℝ := fun l ↦ (8 * (1 + 12 * K₁ ^ 2) * M_l l)⁻¹
  have hM_l_pos : ∀ l : ι, 0 < M_l l := fun l ↦ (hpop.2.1 l (Classical.arbitrary V)).trans_le
    (Finset.le_sup' (fun r : V ↦ (Ω₀ l)⁻¹ r r) (Finset.mem_univ _))
  have hMmax_nn : 0 ≤ M_max := (hM_l_pos (Classical.arbitrary ι)).le.trans
    (Finset.le_sup' M_l (Finset.mem_univ _))
  have hv₀_pos : ∀ l : ι, 0 < v₀ l := fun l ↦ by dsimp only [v₀]; have := hM_l_pos l; positivity
  have hthresh_pos := glassoSampleThreshold_pos hpd hsupp hv₀_pos hα_pos
  have hp_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hpg_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ gamma :=
    Real.one_le_rpow hp_ge (zero_lt_two.trans hγ).le
  have hlog_pos : 0 < Real.log (4 * (Fintype.card V : ℝ) ^ gamma) := Real.log_pos (by linarith)
  let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
    subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma)
  have hdelta_l_pos : ∀ l : ι,
      0 < subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma) := fun l ↦ by
    have := hM_l_pos l; have hn_pos : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn l)
    rw [subGaussianDeltaFormula_def]; positivity
  have hdelta_pos : 0 < delta := (hdelta_l_pos (Classical.arbitrary ι)).trans_le
    (Finset.le_sup' (fun l : ι ↦
      subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma))
      (Finset.mem_univ _))
  have hdelta_le_thresh : ∀ l : ι,
      subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        glassoSampleThreshold Ω₀ E v₀ α := fun l ↦ by
    have hn_pos : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn l)
    have hN_lt := hn_unif l
    change subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card V : ℝ) ^ gamma) < (n l : ℝ) at hN_lt
    rw [subGaussianNFormula_def] at hN_lt
    have hsq_lt : (subGaussianDeltaFormula K₁ M_max (n l) ((Fintype.card V : ℝ) ^ gamma)) ^ 2 <
        (glassoSampleThreshold Ω₀ E v₀ α) ^ 2 := by
      rw [subGaussianDeltaFormula_def, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le),
        show (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max) ^ 2 =
          128 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring]
      have hmul := mul_lt_mul_of_pos_right hN_lt (div_pos (pow_pos hthresh_pos 2) hn_pos)
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
      calc 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 *
            (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n l : ℝ))
          = 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M_max ^ 2 *
              (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) /
                (glassoSampleThreshold Ω₀ E v₀ α) ^ 2) *
              ((glassoSampleThreshold Ω₀ E v₀ α) ^ 2 / (n l : ℝ)) := by
            field_simp [hthresh_pos.ne', hn_pos.ne']
        _ < (glassoSampleThreshold Ω₀ E v₀ α) ^ 2 := hmul
    have hmax_lt : subGaussianDeltaFormula K₁ M_max (n l) ((Fintype.card V : ℝ) ^ gamma) <
        glassoSampleThreshold Ω₀ E v₀ α := by
      nlinarith [hsq_lt, show 0 ≤ subGaussianDeltaFormula K₁ M_max (n l)
        ((Fintype.card V : ℝ) ^ gamma) by rw [subGaussianDeltaFormula_def]; positivity]
    exact ((show subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        subGaussianDeltaFormula K₁ M_max (n l) ((Fintype.card V : ℝ) ^ gamma) by
      rw [subGaussianDeltaFormula_def, subGaussianDeltaFormula_def]
      gcongr; exact Finset.le_sup' M_l (Finset.mem_univ l))).trans hmax_lt.le
  refine ⟨hdelta_pos, (Finset.sup'_le _ _ fun l _ ↦ hdelta_le_thresh l).trans
      (by rw [glassoSampleThreshold_def]; exact min_le_left _ _), fun l l₁ ↦
    (hdelta_le_thresh l).trans (by
      rw [glassoSampleThreshold_def]
      simpa only [v₀, inv_inv] using
        (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ (v₀ k)⁻¹) (Finset.mem_univ l₁)))⟩

/-- **Corollary 1.1** (`\label{Corollary 1.1}`, `main2.tex:424-437`): sub-Gaussian sample
covariance specialization of Theorem 2 with explicit `16 √2` rate `(85)`. -/
theorem corollary_1_1 {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)}
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α K₁ gamma lam mu : ℝ}
    (hn : ∀ l, 0 < n l) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁) (hγ : 2 < gamma)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hn_unif :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let v₀ : ι → ℝ := fun l ↦
        (8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)⁻¹
      ∀ l : ι, subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card V : ℝ) ^ gamma) < (n l : ℝ))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max) :
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    let rate : ι → ℝ := fun l ↦
      16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l')⁻¹ r r) *
            Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n l' : ℝ))
    (∀ ω : Ω, ∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) Ωhat) ∧
    ∀ Ωhat : Ω → ι → Matrix V V ℝ,
      (∀ ω : Ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω)) →
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
      1 - (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) ≤
        ℙ.real {ω | ∀ l : ι,
          Matrix.entryMaxNorm (Ωhat ω l - Ω₀ l) ≤ rate l ∧
          (∀ i j : V, rate l < |Ω₀ l i j| → Ωhat ω l i j ≠ 0) ∧
          (∀ p ∈ E, (-(Ωhat ω l)⁻¹ + sampleCovMat (n l) (X l) ω) p.1 p.2 +
            (lam / (Fintype.card ι : ℝ)) *
              pdwDualZ (fun k ↦ sampleCovMat (n k) (X k) ω) (Ωhat ω) E lam l p.1 p.2 +
            mu * hetPenaltyGrad (Ωhat ω) l p.1 p.2 = 0) ∧
          (∀ p ∈ Eᶜ, (-(Ωhat ω l)⁻¹ + sampleCovMat (n l) (X l) ω) p.1 p.2 +
            (lam / (Fintype.card ι : ℝ)) *
              pdwDualZ (fun k ↦ sampleCovMat (n k) (X k) ω) (Ωhat ω) E lam l p.1 p.2 = 0 ∧
            |pdwDualZ (fun k ↦ sampleCovMat (n k) (X k) ω) (Ωhat ω) E lam l p.1 p.2| < 1) ∧
          (∀ p ∈ E, |hetPenaltyGrad (Ωhat ω) l p.1 p.2| ≤ 1)} := by
  intro C₁ d rate
  have hK₁ := hpop.1
  let M_l : ι → ℝ := fun l ↦ Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
  let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
    subGaussianDeltaFormula K₁ (M_l l) (n l) ((Fintype.card V : ℝ) ^ gamma)
  obtain ⟨hdelta_pos, hdelta_le, hδ_le⟩ :=
    subGaussianDelta_pos_and_le_threshold hn hpop hγ hsupp heig hIrrep hn_unif
  have hrate_eq : ∀ l : ι, rate l = 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta := fun l ↦ by
    have hfac : (0 : ℝ) ≤ 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) := by positivity
    have hdelta_eq : delta = 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          M_l l' * Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n l' : ℝ)) := by
      rw [mul_sup'_eq_sup'_mul Finset.univ Finset.univ_nonempty _ hfac]
      dsimp only [delta]; congr 1; ext l'; rw [subGaussianDeltaFormula_def]; ring
    rw [hdelta_eq]; dsimp only [rate, M_l]; ring
  have hmu_sc := hmu_lt.trans (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  refine ⟨fun ω ↦ existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall
      (fun l ↦ sampleCovMat (n l) (X l) ω) hsupp heig hsig hlam_pos.le hmu_pos.le hmu_sc,
    fun Ωhat hΩhat ↦ ⟨?_, ?_⟩⟩
  · have huniv : {ω : Ω | ∀ l : ι, HasSupportIn (Ωhat ω l) E} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ((mem_supNormSupportPosDefBall_iff).mp (hΩhat ω).1).2.1
    rw [huniv, probReal_univ]
  · set B : Set Ω := {ω | ∃ l : ι,
      delta < Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹)}
    have hB_eq : B = ⋃ l ∈ (Finset.univ : Finset ι),
        {ω | delta < Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹)} := by
      ext ω; simp [B]
    have hB : NullMeasurableSet B ℙ :=
      hB_eq ▸ NullMeasurableSet.biUnion (Finset.countable_toSet _)
        fun l _ ↦ nullMeasurableSet_lt aemeasurable_const ((Matrix.continuous_entryMaxNorm.comp
          (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
          (aemeasurable_sampleCovMat_of_isSubGaussianPop hpop l))
    have hB_le : ℙ.real B ≤ (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) := by
      rw [hB_eq]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ ↦
        measureReal_entryMaxNorm_sampleCovariance_sub_gt_le hn hindep hpop hγ l
          (hδ_le l)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    refine le_trans (by rw [probReal_compl_eq_one_sub₀ hB]; linarith)
      (measureReal_mono fun ω hω ↦ ?_)
    have hW : ∀ l : ι, Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹) ≤ delta :=
      fun l ↦ not_lt.mp fun hlt ↦ hω (by simpa [B] using ⟨l, hlt⟩)
    obtain ⟨_, hpdw⟩ := mglasso_pdw_deterministic (fun l ↦ isHermitian_sampleCovMat (n l) (X l) ω)
      hsupp heig hIrrep hsig hdelta_pos hdelta_le hlam_pos hmu_pos hmu_lt hpen_eq hW hquad
    obtain ⟨hKKT_E, hKKT_Ec, hhet, _, hdual, herr, hret⟩ :=
      hpdw (Ωhat ω) (hΩhat ω).1 (hΩhat ω).2
    intro l; rw [hrate_eq l]
    exact ⟨herr l, hret l, hKKT_E l, fun p hp ↦ ⟨hKKT_Ec l p hp, hdual l p hp⟩, hhet l⟩

/-- Explicit `48 * √2` sample-size form `(84)` (repaired with `(1 + 8/α)^4`) of Corollary 1.1. -/
theorem corollary_1_1_explicit {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)}
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α K₁ gamma lam mu : ℝ}
    (hn : ∀ l, 0 < n l) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁) (hγ : 2 < gamma)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hn_exp :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let κsup := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦ kappaEta (Ω₀ l)⁻¹ E
      let M_C1 := Finset.univ.sup' Finset.univ_nonempty fun l₁ : ι ↦
        max (kappaSigma (Ω₀ l₁)⁻¹) ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)
      let C_unif := (48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1) ^ 2
      ∀ l : ι, C_unif * (maxRowCard E : ℝ) ^ 2 * (1 + 8 / α) ^ 4 *
        Real.log (4 * (Fintype.card V : ℝ) ^ gamma) < (n l : ℝ))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max) :
    let rate : ι → ℝ := fun l ↦
      16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l')⁻¹ r r) *
            Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n l' : ℝ))
    MglassoProbRecovery ℙ (fun l ω ↦ sampleCovMat (n l) (X l) ω) Ω₀ E gamma lam mu rate := by
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  have hn_unif := fun l : ι ↦
    (subGaussianNFormula_le_explicit_48_sqrt2 hsupp heig hα_pos hpop.1 hγ).trans_lt (hn_exp l)
  simpa only [mglassoProbRecovery_iff, isMglassoRecovery_iff] using
    corollary_1_1 hn hindep hpop hγ hsupp heig hIrrep hsig hn_unif hlam_pos hmu_pos hmu_lt
      hpen_eq hquad

/-- Uniform sample-size specialization (`∀ l, n l = n₀`) of `corollary_1_1`. -/
theorem corollary_1_1_uniform_n {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n₀ : ℕ} {X : (l : ι) → Fin n₀ → Ω → (V → ℝ)}
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α K₁ gamma lam mu : ℝ}
    (hn₀ : 0 < n₀) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ (fun _ ↦ n₀) X (fun l ↦ (Ω₀ l)⁻¹) K₁) (hγ : 2 < gamma)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hn_unif :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let v₀ : ι → ℝ := fun l ↦
        (8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)⁻¹
      subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card V : ℝ) ^ gamma) < (n₀ : ℝ))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      mu + lam / (Fintype.card ι : ℝ) =
        (8 / α) * subGaussianDeltaFormula K₁ M_max n₀ ((Fintype.card V : ℝ) ^ gamma))
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp
        (arePosDef_of_hasEigenvalueBounds heig)
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let delta := subGaussianDeltaFormula K₁ M_max n₀ ((Fintype.card V : ℝ) ^ gamma)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max) :
    let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
    let rate : ι → ℝ := fun l ↦
      16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
        M_max * Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n₀ : ℝ))
    MglassoProbRecovery ℙ (fun l ω ↦ sampleCovMat n₀ (X l) ω) Ω₀ E gamma lam mu rate := by
  intro M_max rate
  let sq_fac := Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n₀ : ℝ))
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
      (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l')⁻¹ r r) * sq_fac) =
      M_max * sq_fac := by
    have hcomm := mul_sup'_eq_sup'_mul Finset.univ Finset.univ_nonempty
      (fun l' : ι ↦ Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l')⁻¹ r r)
      (a := sq_fac) (Real.sqrt_nonneg _)
    rw [mul_comm] at hcomm; simpa only [mul_comm sq_fac] using hcomm.symm
  have hdelta_eq : (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
        n₀ ((Fintype.card V : ℝ) ^ gamma)) =
      subGaussianDeltaFormula K₁ M_max n₀ ((Fintype.card V : ℝ) ^ gamma) := by
    have hc_nn : 0 ≤ 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) := by positivity
    rw [subGaussianDeltaFormula_def]
    calc (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
          subGaussianDeltaFormula K₁
            (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
            n₀ ((Fintype.card V : ℝ) ^ gamma))
        = (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
            (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2)) *
              ((Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r) * sq_fac)) := by
          congr 1; ext l; rw [subGaussianDeltaFormula_def]; ring
      _ = 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max * sq_fac := by
          rw [← mul_sup'_eq_sup'_mul _ _ _ hc_nn, hsup_eq]; ring
  have hcor := corollary_1_1 (fun _ ↦ hn₀) hindep hpop hγ hsupp heig hIrrep hsig
    (fun _ ↦ hn_unif) hlam_pos hmu_pos hmu_lt (by simpa only [hdelta_eq] using hpen_eq)
    (by simpa only [hdelta_eq] using hquad)
  dsimp only [rate]; dsimp only [sq_fac] at hsup_eq
  simpa only [mglassoProbRecovery_iff, isMglassoRecovery_iff, hsup_eq, mul_assoc] using hcor

/-- **Corollary 1.1** under Assumption 6.2 (`HasBoundedHeterogeneity`),
`c^4 ≤ κsup * (1 + 8/α) / 8`, and `r_max ≤ 1 / 256`. -/
theorem corollary_1_1_of_boundedHeterogeneity {Ω V ι : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)}
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α K₁ gamma lam mu c : ℝ}
    (hn : ∀ l, 0 < n l) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁) (hγ : 2 < gamma)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α) (hsig : HasMinSignalStrength Ω₀ E)
    (hn_unif :
      let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r
      let v₀ : ι → ℝ := fun l ↦
        (8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)⁻¹
      ∀ l : ι, subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
        ((Fintype.card V : ℝ) ^ gamma) < (n l : ℝ))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu) (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq :
      let delta := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hhet : HasBoundedHeterogeneity Ω₀ E
      (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)) c)
    (hc : c ^ 4 ≤ (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) / 8)
    (hr_small : 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
      (1 + 8 / α) * (Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l)⁻¹ r r)
          (n l) ((Fintype.card V : ℝ) ^ gamma)) ≤ 1 / 256) :
    let rate : ι → ℝ := fun l ↦
      16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty fun l' : ι ↦
          (Finset.univ.sup' Finset.univ_nonempty fun r : V ↦ (Ω₀ l')⁻¹ r r) *
            Real.sqrt (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n l' : ℝ))
    MglassoProbRecovery ℙ (fun l ω ↦ sampleCovMat (n l) (X l) ω) Ω₀ E gamma lam mu rate := by
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  obtain ⟨hdelta_pos, hdelta_le, _⟩ :=
    subGaussianDelta_pos_and_le_threshold hn hpop hγ hsupp heig hIrrep hn_unif
  simpa only [mglassoProbRecovery_iff, isMglassoRecovery_iff] using
    corollary_1_1 hn hindep hpop hγ hsupp heig hIrrep hsig hn_unif hlam_pos hmu_pos hmu_lt
      hpen_eq (quad_bound_of_delta_repaired_rpow hsupp heig hIrrep hsig hdelta_pos hdelta_le
        (repaired_rpow_of_boundedHeterogeneity hE hα_pos hdelta_pos hhet hc hr_small))

/-- Remark `(87)` (`main2.tex:445-451`): original `(87)` and repaired `(1 + 8/α)^2` bound. -/
theorem remark_87_bound {C₁ d α κ delta : ℝ} (hC₁ : 0 < C₁) (hd : 0 < d) (hα : 0 < α)
    (hκ : 0 < κ) :
    (delta ≤ C₁ / (6 * d * (1 + 8 / α) * κ) → (6 / C₁) * (1 + 8 / α) * delta ≤ 1 / (κ * d)) ∧
    (delta ≤ C₁ / (6 * d * (1 + 8 / α) ^ 2 * κ) →
      (6 / C₁) * (1 + 8 / α) ^ 2 * delta ≤ 1 / (κ * d)) := by
  have h18 : 0 < 1 + 8 / α := by positivity
  refine ⟨fun h ↦ (mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (6 / C₁) * (1 + 8 / α))).trans_eq
      (by field_simp [hC₁.ne', hd.ne', h18.ne', hκ.ne']),
    fun h ↦ (mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (6 / C₁) * (1 + 8 / α) ^ 2)).trans_eq
      (by field_simp [hC₁.ne', hd.ne', h18.ne', hκ.ne'])⟩

/-- Remark `(86)` (`main2.tex:441-444`): explicit $\delta^{1/4}$ and sub-Gaussian
$(\log(4 p^\gamma) / n)^{1/8}$ heterogeneity rate bounds from Assumption 6.2. -/
theorem remark_86_heterogeneity_rate {V ι : Type*} [Fintype V] [Fintype ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {delta c : ℝ}
    (hhet : HasBoundedHeterogeneity Ω₀ E delta c) :
    (∀ l : ι, ∀ p ∈ E,
      |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
        (c / 2) * delta ^ ((1 : ℝ) / 4)) ∧
    (∀ {K₁ M_max gamma : ℝ} {n : ℕ},
      0 < K₁ → 0 < M_max → 0 < n → 2 < gamma →
      delta = subGaussianDeltaFormula K₁ M_max n ((Fintype.card V : ℝ) ^ gamma) →
      (c / 2) * delta ^ ((1 : ℝ) / 4) =
        (c / 2) * (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max) ^ ((1 : ℝ) / 4) *
          (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n : ℝ)) ^ ((1 : ℝ) / 8) ∧
      ∀ l : ι, ∀ p ∈ E,
        |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
          (c / 2) * (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max) ^ ((1 : ℝ) / 4) *
            (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n : ℝ)) ^ ((1 : ℝ) / 8)) := by
  obtain ⟨hc_pos, hdelta_nn, hhet_le⟩ := (hasBoundedHeterogeneity_iff Ω₀ E delta c).mp hhet
  have hbase : ∀ l : ι, ∀ p ∈ E,
      |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
        (c / 2) * delta ^ ((1 : ℝ) / 4) := fun l p hp ↦ by
    set x : ℝ := c * delta ^ ((1 : ℝ) / 4)
    have hx_nn : 0 ≤ x := mul_nonneg hc_pos.le (Real.rpow_nonneg hdelta_nn _)
    have hsqrt : Real.sqrt (1 + 2 * x) ≤ 1 + x :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith [sq_nonneg x])
    have hlin : (-1 + Real.sqrt (1 + 2 * c * delta ^ ((1 : ℝ) / 4))) / 2 ≤
        (c / 2) * delta ^ ((1 : ℝ) / 4) := by
      dsimp only [x] at hsqrt; rw [← mul_assoc] at hsqrt; linarith
    exact (hhet_le l p hp).2.trans hlin
  refine ⟨hbase, fun {K₁ M_max gamma} {n} hK₁ hM hn hγ hdelta_eq ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA_nn : 0 ≤ 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max := by positivity
  have hB_nn : 0 ≤ Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n : ℝ) := by
    rcases eq_or_ne (Fintype.card V) 0 with hp0 | hpne
    · simp [hp0, Real.zero_rpow (zero_lt_two.trans hγ).ne']
    · have hp1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hpne)
      have hpg1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ gamma :=
        Real.one_le_rpow hp1 (zero_lt_two.trans hγ).le
      exact div_nonneg (Real.log_nonneg (by linarith)) hn_pos.le
  have hrhs : (c / 2) * delta ^ ((1 : ℝ) / 4) =
      (c / 2) * (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M_max) ^ ((1 : ℝ) / 4) *
        (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [hdelta_eq, subGaussianDeltaFormula_def,
      Real.mul_rpow hA_nn (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow (Real.log (4 * (Fintype.card V : ℝ) ^ gamma) / (n : ℝ)),
      ← Real.rpow_mul hB_nn, show ((1 : ℝ) / 2) * ((1 : ℝ) / 4) = 1 / 8 by norm_num]
    ring
  exact ⟨hrhs, fun l p hp ↦ (hbase l p hp).trans_eq hrhs⟩

/-- Remark `(88)` (`main2.tex:452-458`): inverse-degree lower bound $1/d = \Omega(\delta)$ and
simplified minimum average signal strength lower bound from Assumption 6.1 and `(87)`. -/
theorem remark_88_degree_and_signal {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {α κ delta : ℝ} (hsig : HasMinSignalStrength Ω₀ E) (hα : 0 < α) (hκ : 0 < κ)
    (hdelta : 0 < delta)
    (hdelta_le : delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
      (6 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * κ)) :
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    6 * (1 + 8 / α) ^ 2 * κ * delta ≤ C₁ / d ∧
    (6 * (1 + 8 / α) ^ 2 * κ / C₁) * delta ≤ 1 / d ∧
    ∀ p ∈ E, (6 * (1 + 8 / α) ^ 2 * κ * delta) ^ ((1 : ℝ) / 4) < |meanMat Ω₀ p.1 p.2| := by
  intro C₁ d
  obtain ⟨hd_pos_nat, hmin_sig⟩ := (hasMinSignalStrength_iff Ω₀ E).mp hsig
  have hd : 0 < d := Nat.cast_pos.mpr hd_pos_nat
  have h18 : 0 < 1 + 8 / α := by positivity
  have hden_pos : 0 < 6 * d * (1 + 8 / α) ^ 2 * κ := by positivity
  have hC₁_pos : 0 < C₁ := (div_pos_iff_of_pos_right hden_pos).mp (hdelta.trans_le hdelta_le)
  have hbound1 : 6 * (1 + 8 / α) ^ 2 * κ * delta ≤ C₁ / d :=
    (mul_le_mul_of_nonneg_left hdelta_le (by positivity)).trans_eq
      (by field_simp [hd.ne', h18.ne', hκ.ne']; dsimp only [C₁, d]; ring)
  have hbound2 : (6 * (1 + 8 / α) ^ 2 * κ / C₁) * delta ≤ 1 / d :=
    (mul_le_mul_of_nonneg_left hdelta_le (by positivity)).trans_eq
      (by field_simp [hC₁_pos.ne', hd.ne', h18.ne', hκ.ne']; dsimp only [C₁, d])
  refine ⟨hbound1, hbound2, fun p hp ↦ ?_⟩
  have hrpow : (6 * (1 + 8 / α) ^ 2 * κ * delta) ^ ((1 : ℝ) / 4) ≤ (C₁ / d) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hbound1 (by norm_num)
  have hC₁d_pos : 0 < C₁ / d := div_pos hC₁_pos hd
  linarith [hmin_sig p hp]

end Corollary11AndRemark87

end Papers.arxiv_2607_23577
