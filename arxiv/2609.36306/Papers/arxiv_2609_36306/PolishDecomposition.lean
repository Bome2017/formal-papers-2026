module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.Decomposition

/-!
# Polish Glicksberg–König–Seever Decomposition, Empty-Set Counterexamples, and Non-Vacuity

Formalizes Corollary `T-5` (`cor_T_5`), its $Z_\sigma$ refinement (`cor_T_5_zSigma`), the $N =
\emptyset$ counterexamples (`thm_T_4_not_of_empty`, `cor_T_5_not_of_empty`), and a joint
non-vacuity witness on $\mathbb{R}$ (`nonvacuity_witness_real`) from David Preiss's note
*"A note on Rainwater's Theorem"* (`arXiv:2609.36306`, lines 457–478), under standard Lean
axioms:

- On any separable metric space $X$ (in particular, any complete separable metric space), every
  nonempty analytic subset $N \subseteq \mathcal{M}(X)$ of nonnegative measures and every
  $\mu \in \mathcal{M}(X)$ admit a Borel function $g : X \to [0, \infty)$, a Borel (respectively
  $Z_\sigma$) set $B \subseteq X$, and a Baire probability measure $\xi \in \mathcal{P}(N)$ such
  that $g = 0$ on $B$, $\nu(B) = 0$ for all $\nu \in N$, and
  $$\mu(E) = \mu(E \cap B) + \int_N \left(\int_E g(x)\, d\nu(x)\right) d\xi(\nu)$$
  for every Borel set $E \subseteq X$ (`cor_T_5`, `cor_T_5_of_analyticSet`, `cor_T_5_zSigma`).
- Counterexamples on $\mathbb{R}$ showing that when $N = \emptyset$, all hypotheses of Theorem
  `T-4` and Corollary `T-5` other than `N.Nonempty` hold while $\mathcal{P}(\emptyset) = \emptyset$
  refutes their conclusions (`thm_T_4_not_of_empty`, `cor_T_5_not_of_empty`).
- Joint non-vacuity witness on $\mathbb{R}$ (`nonvacuity_witness_real`) instantiating both
  `thm_T_4` and `cor_T_5` with non-degenerate singular and absolutely continuous components.

## Main declarations

- `cor_T_5`, `cor_T_5_of_analyticSet`: Glicksberg–König–Seever decomposition for nonempty analytic
  subsets $N \subseteq \mathcal{M}(X)$ on separable metric spaces (under both usco analyticity
  and Mathlib's `MeasureTheory.AnalyticSet`).
- `cor_T_5_zSigma`: $Z_\sigma$ refinement of `cor_T_5`.
- `thm_T_4_not_of_empty`, `cor_T_5_not_of_empty`: $N = \emptyset$ counterexamples on $\mathbb{R}$.
- `nonvacuity_witness_real`, `nonvacuity_signed_noncompact_real`: joint non-vacuity and
  non-degeneracy witnesses on $\mathbb{R}$ (including a non-compact, genuinely signed line).

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:457-473`: `cor_T_5`, `cor_T_5_of_analyticSet`.
- `Remark_on_Rainwaters_Theorem.tex:475-478` (Remark on $Z_\sigma$ sets): `cor_T_5_zSigma`.

## Formalization Notes

Both Theorem `T-4` and Corollary `T-5` require `N.Nonempty` because $N = \emptyset$ is analytic and
satisfies $(\star)$ yet $\mathcal{P}(\emptyset) = \emptyset$; see `thm_T_4_not_of_empty`,
`cor_T_5_not_of_empty`, and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

/-! ### 1. Tonelli disassembly of nonnegative barycenters -/

section NonnegBarycenterTonelli

variable {X : Type*} [TopologicalSpace X]

private lemma baireMeasureBarycenter_mem_nonnegMeasures {N : Set (WeakSignedMeasure X)}
    (hN_sub : N ⊆ nonnegMeasures X) {ξ : WeakSignedMeasure N} (hξ : ξ ∈ probMeasures N)
    (hB : ∃ B : N → ℝ, @Integrable ℝ _ _ N (TauCeti.baire N) B (nonnegToMeasure hξ.1) ∧
      ∀ m : N, @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X m.1) ≤ B m) :
    baireMeasureBarycenter (nonnegToMeasure hξ.1) hB ∈ nonnegMeasures X := by
  intro E hE
  let _ : MeasurableSpace N := TauCeti.baire N
  rw [baireMeasureBarycenter_apply (nonnegToMeasure hξ.1) hB hE]
  exact integral_nonneg fun ν ↦ hN_sub ν.2 E hE

private lemma lintegral_baireMeasureBarycenter_nonneg {N : Set (WeakSignedMeasure X)}
    (hN_sub : N ⊆ nonnegMeasures X) {ξ : WeakSignedMeasure N} (hξ : ξ ∈ probMeasures N)
    (hInt : @Integrable ℝ _ _ N (TauCeti.baire N)
      (fun ν : N ↦ @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν.1))
      (nonnegToMeasure hξ.1))
    {F : X → ℝ≥0∞} (hF : Measurable[TauCeti.baire X] F) :
    let hlam_nn :=
      baireMeasureBarycenter_mem_nonnegMeasures hN_sub hξ ⟨_, hInt, fun _ ↦ le_rfl⟩
    Measurable[TauCeti.baire N]
        (fun ν : N ↦
          @MeasureTheory.lintegral X (TauCeti.baire X) (nonnegToMeasure (hN_sub ν.2)) F) ∧
      @MeasureTheory.lintegral X (TauCeti.baire X) (nonnegToMeasure hlam_nn) F =
        @MeasureTheory.lintegral N (TauCeti.baire N) (nonnegToMeasure hξ.1)
          (fun ν : N ↦
            @MeasureTheory.lintegral X (TauCeti.baire X) (nonnegToMeasure (hN_sub ν.2)) F) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let _ : MeasurableSpace N := TauCeti.baire N
  let hlam_nn := baireMeasureBarycenter_mem_nonnegMeasures hN_sub hξ ⟨_, hInt, fun _ ↦ le_rfl⟩
  let ρ_lam : Measure X := nonnegToMeasure hlam_nn
  let ρ_ξ : Measure N := nonnegToMeasure hξ.1
  let μ_of : N → Measure X := fun ν ↦ nonnegToMeasure (hN_sub ν.2)
  have h_apply_eq : ∀ {Y_μ : WeakSignedMeasure X} (hY : Y_μ ∈ nonnegMeasures X)
      {s : Set X} (hs : MeasurableSet s),
      (nonnegToMeasure hY) s = ENNReal.ofReal ((toSignedMeasureEquiv X Y_μ) s) :=
    fun {Y_μ} hY {s} hs ↦ by
      have _ : IsFiniteMeasure (nonnegToMeasure hY) := isFiniteMeasure_nonnegToMeasure hY
      rw [toSignedMeasure_eq_nonnegToMeasure hY, Measure.toSignedMeasure_apply_measurable hs,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine Measurable.ennreal_induction
    (motive := fun G ↦
      Measurable (fun ν : N ↦ ∫⁻ x, G x ∂(μ_of ν)) ∧
        (∫⁻ x, G x ∂ρ_lam) = ∫⁻ ν : N, (∫⁻ x, G x ∂(μ_of ν)) ∂ρ_ξ)
    ?_ ?_ ?_ hF
  · intro c s hs
    have hfn_ν : (fun ν : N ↦ ∫⁻ x, s.indicator (fun _ ↦ c) x ∂(μ_of ν)) =
        fun ν : N ↦ c * ENNReal.ofReal ((toSignedMeasureEquiv X ν.1) s) := by
      ext ν
      rw [lintegral_indicator_const hs c, h_apply_eq (hN_sub ν.2) hs]
    have hmeas_s : Measurable (fun ν : N ↦ ENNReal.ofReal ((toSignedMeasureEquiv X ν.1) s)) :=
      ((measurable_baire_signedMeasure_apply hs).comp
        continuous_subtype_val.measurable_baire).ennreal_ofReal
    rw [hfn_ν]
    refine ⟨measurable_const.mul hmeas_s, ?_⟩
    have hint_s : Integrable (fun ν : N ↦ (toSignedMeasureEquiv X ν.1) s) ρ_ξ :=
      hInt.mono'
        (((measurable_baire_signedMeasure_apply hs).comp
          continuous_subtype_val.measurable_baire).aestronglyMeasurable)
        (ae_of_all _ fun ν ↦ by
          rw [Real.norm_eq_abs]
          exact SignedMeasure.abs_apply_le_radonNorm _ _)
    rw [lintegral_indicator_const hs c, lintegral_const_mul c hmeas_s,
      ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun ν ↦ hN_sub ν.2 s hs),
      ← baireMeasureBarycenter_apply ρ_ξ ⟨_, hInt, fun _ ↦ le_rfl⟩ hs,
      ← h_apply_eq hlam_nn hs]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    have hfn_add : (fun ν : N ↦ ∫⁻ x, (f₁ + f₂) x ∂(μ_of ν)) =
        fun ν : N ↦ (∫⁻ x, f₁ x ∂(μ_of ν)) + (∫⁻ x, f₂ x ∂(μ_of ν)) := by
      ext ν; exact lintegral_add_left hf₁ _
    rw [hfn_add]
    refine ⟨ih₁.1.add ih₂.1, ?_⟩
    simp_rw [Pi.add_apply]
    rw [lintegral_add_left hf₁, ih₁.2, ih₂.2, ← lintegral_add_left ih₁.1]
  · intro f_seq hf_seq hmono ih
    have hfn_sup : (fun ν : N ↦ ∫⁻ x, (⨆ n, f_seq n x) ∂(μ_of ν)) =
        fun ν : N ↦ ⨆ n, ∫⁻ x, f_seq n x ∂(μ_of ν) := by
      ext ν; exact lintegral_iSup hf_seq hmono
    rw [hfn_sup]
    refine ⟨Measurable.iSup fun n ↦ (ih n).1, ?_⟩
    rw [lintegral_iSup hf_seq hmono]
    simp_rw [(ih _).2]
    exact (lintegral_iSup (fun n ↦ (ih n).1)
      (fun m n hmn ν ↦ lintegral_mono fun x ↦ hmono hmn x)).symm

private lemma setIntegral_eq_toReal_lintegral_nonneg {α : Type*} [MeasurableSpace α]
    (m : Measure α) {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {E : Set α} (hE : MeasurableSet E) :
    (∫ x in E, f x ∂m) = (∫⁻ x, ENNReal.ofReal ((E.indicator f) x) ∂m).toReal := by
  rw [← integral_indicator hE]
  have hind_meas : Measurable (E.indicator f) := hf_meas.indicator hE
  have hind_nn : ∀ x, 0 ≤ (E.indicator f) x := fun x ↦ indicator_nonneg (fun y _ ↦ hf_nn y) x
  have henorm_eq : (fun x ↦ ‖(E.indicator f) x‖ₑ) =
      fun x ↦ ENNReal.ofReal ((E.indicator f) x) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hind_nn x)]
  by_cases hlt : (∫⁻ x, ENNReal.ofReal ((E.indicator f) x) ∂m) < ⊤
  · have hint : Integrable (E.indicator f) m :=
      ⟨hind_meas.aestronglyMeasurable, by
        change (∫⁻ x, ‖(E.indicator f) x‖ₑ ∂m) < ⊤; rwa [henorm_eq]⟩
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hind_nn) hind_meas.aestronglyMeasurable
  · have htop : (∫⁻ x, ENNReal.ofReal ((E.indicator f) x) ∂m) = ⊤ := top_unique (not_lt.mp hlt)
    have hnint : ¬ Integrable (E.indicator f) m := fun hint ↦ by
      have hfin : (∫⁻ x, ‖(E.indicator f) x‖ₑ ∂m) < ⊤ := hint.2
      rw [henorm_eq, htop] at hfin
      exact lt_irrefl ⊤ hfin
    rw [htop, ENNReal.toReal_top, integral_undef hnint]

end NonnegBarycenterTonelli

/-! ### 2. Corollary `T-5` and its $Z_\sigma$ refinement -/

/-- Separable-metric Glicksberg–König–Seever decomposition (applicable to arbitrary separable
metric spaces, including complete separable metric spaces): if $X$ is a separable metric space and
$N \subseteq \mathcal{M}(X)$ is a nonempty analytic set of nonnegative measures, then for every
$\mu \in \mathcal{M}(X)$ there exist a Borel function $g : X \to [0, \infty)$, a Borel set
$B \subseteq X$, and $\xi \in \mathcal{P}(N)$ such that $g(x) = 0$ for all $x \in B$,
$\nu(B) = 0$ for every $\nu \in N$, $g$ is $\nu$-integrable for $\xi$-almost every $\nu \in N$,
and for every Borel set $E \subseteq X$ the map $\nu \mapsto \int_E g\, d\nu$ is $\xi$-integrable
with
$$\mu(E) = \mu(E \cap B) + \int_N \left(\int_E g(x)\, d\nu(x)\right) d\xi(\nu).$$ -/
theorem cor_T_5 {X : Type*} [MetricSpace X] [SeparableSpace X]
    {N : Set (WeakSignedMeasure X)} (hN_sub : N ⊆ nonnegMeasures X) (hN_ne : N.Nonempty)
    (hN_anal : IsAnalyticUsco N) {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    ∃ (g : X → ℝ) (B : Set X) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N),
      Measurable[borel X] g ∧
      (∀ x, 0 ≤ g x) ∧
      MeasurableSet[borel X] B ∧
      (∀ x ∈ B, g x = 0) ∧
      (∀ ν ∈ N, (toSignedMeasureEquiv X ν) B = 0) ∧
      (∀ᵐ ν : N ∂(nonnegToMeasure hξ.1),
        @Integrable ℝ _ _ X (TauCeti.baire X) g (nonnegToMeasure (hN_sub ν.2))) ∧
      ∀ E : Set X, MeasurableSet[borel X] E →
        @Integrable ℝ _ _ N (TauCeti.baire N)
          (fun ν : N ↦
            @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
              ((nonnegToMeasure (hN_sub ν.2)).restrict E) g)
          (nonnegToMeasure hξ.1) ∧
        (toSignedMeasureEquiv X μ) E =
          (toSignedMeasureEquiv X μ) (E ∩ B) +
            @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (nonnegToMeasure hξ.1)
              (fun ν : N ↦
                @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
                  ((nonnegToMeasure (hN_sub ν.2)).restrict E) g) := by
  have hbaire_borel : TauCeti.baire X = borel X := MeasureTheory.baire_eq_borel X
  have hN_star : SatisfiesStar N := satisfiesStar_of_separable_metric N
  obtain ⟨g₀, B, ξ, hξ, hInt, hg₀_meas, hB_meas, hg₀_B, hg₀_int, hN_B_tv, hEq₀⟩ :=
    thm_T_4 hN_ne hN_anal hN_star μ
  let _ : MeasurableSpace X := TauCeti.baire X
  let _ : MeasurableSpace N := TauCeti.baire N
  let hlam_nn := baireMeasureBarycenter_mem_nonnegMeasures hN_sub hξ ⟨_, hInt, fun _ ↦ le_rfl⟩
  let lamHat := baireMeasureBarycenter (nonnegToMeasure hξ.1) ⟨_, hInt, fun _ ↦ le_rfl⟩
  let ρ_lam : Measure X := nonnegToMeasure hlam_nn
  have htv_lam : (toSignedMeasureEquiv X lamHat).totalVariation = ρ_lam :=
    totalVariation_eq_nonnegToMeasure hlam_nn
  have hbsi_lam : ∀ f : X → ℝ,
      baireSignedIntegral (toSignedMeasureEquiv X lamHat) f = ∫ x, f x ∂ρ_lam := fun f ↦ by
    rw [baireSignedIntegral_def, mem_nonnegMeasures_iff_negPart_eq_zero.mp hlam_nn,
      integral_zero_measure, sub_zero, ← nonnegToMeasure_def hlam_nn]
  have hg₀_int_ρ : Integrable g₀ ρ_lam := htv_lam ▸ hg₀_int
  -- Replace g₀ by g(x) := max 0 (g₀ x) using the observation on D := {x | g₀ x < 0}.
  let D_neg : Set X := {x : X | g₀ x < 0}
  have hD_meas : MeasurableSet D_neg := hg₀_meas measurableSet_Iio
  have hD_disj_B : D_neg ∩ B = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxD, hxB⟩ ↦
      (lt_irrefl (0 : ℝ)) (by simp [D_neg, hg₀_B x hxB] at hxD)
  have hD_diff_B : D_neg \ B = D_neg :=
    sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hD_disj_B)
  have hint_D_zero : (∫ x, D_neg.indicator g₀ x ∂ρ_lam) = 0 := by
    have h1 := hEq₀ D_neg hD_meas
    rw [hD_disj_B, VectorMeasure.empty, zero_add, hD_diff_B, hbsi_lam] at h1
    have hμ_D_nn : 0 ≤ (toSignedMeasureEquiv X μ) D_neg := hμ D_neg hD_meas
    have hint_le : (∫ x, D_neg.indicator g₀ x ∂ρ_lam) ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ x, D_neg.indicator (fun y ↦ -g₀ y) x ∂ρ_lam :=
        integral_nonneg fun x ↦ by
          by_cases hx : x ∈ D_neg
          · have hx' : g₀ x < 0 := hx
            simp [hx, hx'.le]
          · simp [hx]
      have hneg_eq : D_neg.indicator (fun y ↦ -g₀ y) = fun x ↦ -(D_neg.indicator g₀ x) := by
        ext x; by_cases hx : x ∈ D_neg <;> simp [hx]
      rw [hneg_eq, integral_neg] at hneg_nn
      linarith
    linarith
  let g : X → ℝ := fun x ↦ max 0 (g₀ x)
  have hg_meas_baire : Measurable[TauCeti.baire X] g := measurable_const.max hg₀_meas
  have hg_meas_borel : Measurable[borel X] g := hbaire_borel ▸ hg_meas_baire
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ le_max_left _ _
  have hB_meas_borel : MeasurableSet[borel X] B := hbaire_borel ▸ hB_meas
  have hg_B : ∀ x ∈ B, g x = 0 := fun x hxB ↦ by simp [g, hg₀_B x hxB]
  have hN_B_zero : ∀ ν ∈ N, (toSignedMeasureEquiv X ν) B = 0 := fun ν hν ↦
    (toSignedMeasureEquiv X ν).null_of_totalVariation_zero (hN_B_tv ν hν)
  have hg_int_ρ : Integrable g ρ_lam := by
    refine hg₀_int_ρ.norm.mono' hg_meas_baire.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hg_ae_int : ∀ᵐ ν : N ∂(nonnegToMeasure hξ.1),
      Integrable g (nonnegToMeasure (hN_sub ν.2)) := by
    let F_u : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
    have hFu_meas : Measurable F_u := hg_meas_baire.ennreal_ofReal
    obtain ⟨hIu_meas, hIu_lint⟩ :=
      lintegral_baireMeasureBarycenter_nonneg hN_sub hξ hInt hFu_meas
    have henorm_g : (fun x ↦ ‖g x‖ₑ) = F_u := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
    have hFu_lt_top : (∫⁻ x, F_u x ∂ρ_lam) < ⊤ := by
      rw [← henorm_g]; exact hg_int_ρ.2
    refine (ae_lt_top hIu_meas (hIu_lint ▸ hFu_lt_top).ne).mono fun ν hν_lt ↦
      ⟨hg_meas_baire.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖g x‖ₑ ∂(nonnegToMeasure (hN_sub ν.2))) < ⊤
    rwa [henorm_g]
  refine ⟨g, B, ξ, hξ, hg_meas_borel, hg_nn, hB_meas_borel, hg_B, hN_B_zero, hg_ae_int,
    fun E hE_borel ↦ ?_⟩
  have hE : MeasurableSet[TauCeti.baire X] E := hbaire_borel.symm ▸ hE_borel
  -- Compare ∫ (E \ B).indicator g₀ ∂ρ_lam with ∫ E.indicator g ∂ρ_lam.
  have hint_ED_zero : (∫ x, (E ∩ D_neg).indicator g₀ x ∂ρ_lam) = 0 := by
    have hnn_ED : 0 ≤ ∫ x, (E ∩ D_neg).indicator (fun y ↦ -g₀ y) x ∂ρ_lam :=
      integral_nonneg fun x ↦ by
        by_cases hx : x ∈ E ∩ D_neg
        · have hx' : g₀ x < 0 := hx.2
          simp [hx, hx'.le]
        · simp [hx]
    have hle_D : (∫ x, (E ∩ D_neg).indicator (fun y ↦ -g₀ y) x ∂ρ_lam) ≤
        ∫ x, D_neg.indicator (fun y ↦ -g₀ y) x ∂ρ_lam := by
      refine integral_mono
        (hg₀_int_ρ.neg.indicator (hE.inter hD_meas))
        (hg₀_int_ρ.neg.indicator hD_meas) fun x ↦ ?_
      by_cases hxE : x ∈ E <;> by_cases hxD : x ∈ D_neg
      · simp [hxE, hxD]
      · simp [hxE, hxD]
      · have hxD' : g₀ x < 0 := hxD
        simp [hxE, hxD, hxD'.le]
      · simp [hxE, hxD]
    have hneg_D : (∫ x, D_neg.indicator (fun y ↦ -g₀ y) x ∂ρ_lam) = 0 := by
      have heq : D_neg.indicator (fun y ↦ -g₀ y) = fun x ↦ -(D_neg.indicator g₀ x) := by
        ext x; by_cases hx : x ∈ D_neg <;> simp [hx]
      rw [heq, integral_neg, hint_D_zero, neg_zero]
    have hzero_neg : (∫ x, (E ∩ D_neg).indicator (fun y ↦ -g₀ y) x ∂ρ_lam) = 0 :=
      le_antisymm (hle_D.trans_eq hneg_D) hnn_ED
    have heq_ED : (E ∩ D_neg).indicator (fun y ↦ -g₀ y) =
        fun x ↦ -((E ∩ D_neg).indicator g₀ x) := by
      ext x; by_cases hx : x ∈ E ∩ D_neg <;> simp [hx]
    rw [heq_ED, integral_neg, neg_eq_zero] at hzero_neg
    exact hzero_neg
  have hsplit_ind : (E \ B).indicator g₀ =
      fun x ↦ E.indicator g x + (E ∩ D_neg).indicator g₀ x := by
    ext x
    by_cases hxE : x ∈ E
    · by_cases hxB : x ∈ B
      · have hxEB : x ∉ E \ B := fun h ↦ h.2 hxB
        have hxD : x ∉ D_neg := fun h ↦ by
          have : g₀ x < 0 := h
          rw [hg₀_B x hxB] at this
          exact lt_irrefl 0 this
        have hxED : x ∉ E ∩ D_neg := fun h ↦ hxD h.2
        simp [hxE, hxEB, hxED, hg_B x hxB]
      · have hxEB : x ∈ E \ B := ⟨hxE, hxB⟩
        by_cases hxD : x ∈ D_neg
        · have hxED : x ∈ E ∩ D_neg := ⟨hxE, hxD⟩
          have hg0 : g x = 0 := max_eq_left (le_of_lt hxD)
          simp [hxE, hxEB, hxED, hg0]
        · have hxED : x ∉ E ∩ D_neg := fun h ↦ hxD h.2
          have hg_eq : g x = g₀ x := max_eq_right (not_lt.mp hxD)
          simp [hxE, hxEB, hxED, hg_eq]
    · have hxEB : x ∉ E \ B := fun h ↦ hxE h.1
      have hxED : x ∉ E ∩ D_neg := fun h ↦ hxE h.1
      simp [hxE, hxEB, hxED]
  have hint_g₀_eq_g :
      baireSignedIntegral (toSignedMeasureEquiv X lamHat) ((E \ B).indicator g₀) =
        ∫ x in E, g x ∂ρ_lam := by
    rw [hbsi_lam, hsplit_ind,
      integral_add (hg_int_ρ.indicator hE) (hg₀_int_ρ.indicator (hE.inter hD_meas)),
      hint_ED_zero, add_zero, integral_indicator hE]
  -- Unfold ∫ x in E, g x ∂ρ_lam via Tonelli on the barycenter.
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((E.indicator g) x)
  have hF_meas : Measurable F := (hg_meas_baire.indicator hE).ennreal_ofReal
  obtain ⟨hI_meas, hI_lint⟩ :=
    lintegral_baireMeasureBarycenter_nonneg hN_sub hξ hInt hF_meas
  have hF_lt_top : (∫⁻ x, F x ∂ρ_lam) < ⊤ := by
    have henorm : F = fun x ↦ ‖(E.indicator g) x‖ₑ := by
      ext x
      dsimp only [F]
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (indicator_nonneg (fun y _ ↦ hg_nn y) x)]
    rw [henorm]
    exact (hg_int_ρ.indicator hE).2
  have hI_ae_lt_top :
      ∀ᵐ ν : N ∂(nonnegToMeasure hξ.1),
        (∫⁻ x, F x ∂(nonnegToMeasure (hN_sub ν.2))) < ⊤ :=
    ae_lt_top hI_meas (hI_lint ▸ hF_lt_top).ne
  have hI_real_eq : (fun ν : N ↦ ∫ x in E, g x ∂(nonnegToMeasure (hN_sub ν.2))) =
      fun ν : N ↦ (∫⁻ x, F x ∂(nonnegToMeasure (hN_sub ν.2))).toReal := by
    ext ν
    exact setIntegral_eq_toReal_lintegral_nonneg (nonnegToMeasure (hN_sub ν.2))
      hg_meas_baire hg_nn hE
  have hI_int : Integrable (fun ν : N ↦ ∫ x in E, g x ∂(nonnegToMeasure (hN_sub ν.2)))
      (nonnegToMeasure hξ.1) := by
    rw [hI_real_eq]
    refine ⟨hI_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    change (∫⁻ ν : N, ‖(∫⁻ x, F x ∂(nonnegToMeasure (hN_sub ν.2))).toReal‖ₑ
      ∂(nonnegToMeasure hξ.1)) < ⊤
    calc (∫⁻ ν : N, ‖(∫⁻ x, F x ∂(nonnegToMeasure (hN_sub ν.2))).toReal‖ₑ
            ∂(nonnegToMeasure hξ.1))
        ≤ ∫⁻ ν : N, (∫⁻ x, F x ∂(nonnegToMeasure (hN_sub ν.2))) ∂(nonnegToMeasure hξ.1) := by
          refine lintegral_mono fun ν ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ = ∫⁻ x, F x ∂ρ_lam := hI_lint.symm
      _ < ⊤ := hF_lt_top
  have htonelli_E : (∫ x in E, g x ∂ρ_lam) =
      ∫ ν : N, (∫ x in E, g x ∂(nonnegToMeasure (hN_sub ν.2))) ∂(nonnegToMeasure hξ.1) := by
    rw [setIntegral_eq_toReal_lintegral_nonneg ρ_lam hg_meas_baire hg_nn hE, hI_lint,
      ← integral_toReal hI_meas.aemeasurable hI_ae_lt_top]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    exact (setIntegral_eq_toReal_lintegral_nonneg (nonnegToMeasure (hN_sub ν.2))
      hg_meas_baire hg_nn hE).symm
  refine ⟨hI_int, ?_⟩
  rw [hEq₀ E hE, hint_g₀_eq_g, htonelli_E]

/-- Version of `cor_T_5` assuming Mathlib's `MeasureTheory.AnalyticSet N`. -/
theorem cor_T_5_of_analyticSet {X : Type*} [MetricSpace X] [SeparableSpace X]
    {N : Set (WeakSignedMeasure X)} (hN_sub : N ⊆ nonnegMeasures X) (hN_ne : N.Nonempty)
    (hN_anal : MeasureTheory.AnalyticSet N) {μ : WeakSignedMeasure X}
    (hμ : μ ∈ nonnegMeasures X) :
    ∃ (g : X → ℝ) (B : Set X) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N),
      Measurable[borel X] g ∧
      (∀ x, 0 ≤ g x) ∧
      MeasurableSet[borel X] B ∧
      (∀ x ∈ B, g x = 0) ∧
      (∀ ν ∈ N, (toSignedMeasureEquiv X ν) B = 0) ∧
      (∀ᵐ ν : N ∂(nonnegToMeasure hξ.1),
        @Integrable ℝ _ _ X (TauCeti.baire X) g (nonnegToMeasure (hN_sub ν.2))) ∧
      ∀ E : Set X, MeasurableSet[borel X] E →
        @Integrable ℝ _ _ N (TauCeti.baire N)
          (fun ν : N ↦
            @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
              ((nonnegToMeasure (hN_sub ν.2)).restrict E) g)
          (nonnegToMeasure hξ.1) ∧
        (toSignedMeasureEquiv X μ) E =
          (toSignedMeasureEquiv X μ) (E ∩ B) +
            @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (nonnegToMeasure hξ.1)
              (fun ν : N ↦
                @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
                  ((nonnegToMeasure (hN_sub ν.2)).restrict E) g) :=
  cor_T_5 hN_sub hN_ne (IsAnalyticUsco.of_analyticSet hN_anal) hμ

/-- $Z_\sigma$ refinement of `cor_T_5`: the singular carrier $B \subseteq X$ in the separable-metric
Glicksberg–König–Seever decomposition can be chosen to be a $Z_\sigma$ set. -/
theorem cor_T_5_zSigma {X : Type*} [MetricSpace X] [SeparableSpace X]
    {N : Set (WeakSignedMeasure X)} (hN_sub : N ⊆ nonnegMeasures X) (hN_ne : N.Nonempty)
    (hN_anal : IsAnalyticUsco N) {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    ∃ (g : X → ℝ) (Z : Set X) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N),
      Measurable[borel X] g ∧
      (∀ x, 0 ≤ g x) ∧
      IsZSigma Z ∧
      (∀ x ∈ Z, g x = 0) ∧
      (∀ ν ∈ N, (toSignedMeasureEquiv X ν) Z = 0) ∧
      (∀ᵐ ν : N ∂(nonnegToMeasure hξ.1),
        @Integrable ℝ _ _ X (TauCeti.baire X) g (nonnegToMeasure (hN_sub ν.2))) ∧
      ∀ E : Set X, MeasurableSet[borel X] E →
        @Integrable ℝ _ _ N (TauCeti.baire N)
          (fun ν : N ↦
            @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
              ((nonnegToMeasure (hN_sub ν.2)).restrict E) g)
          (nonnegToMeasure hξ.1) ∧
        (toSignedMeasureEquiv X μ) E =
          (toSignedMeasureEquiv X μ) (E ∩ Z) +
            @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (nonnegToMeasure hξ.1)
              (fun ν : N ↦
                @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
                  ((nonnegToMeasure (hN_sub ν.2)).restrict E) g) := by
  have hbaire_borel : TauCeti.baire X = borel X := MeasureTheory.baire_eq_borel X
  obtain ⟨g, B, ξ, hξ, hg_meas, hg_nn, hB_borel, hg_B, hN_B, hg_ae_int, hEq⟩ :=
    cor_T_5 hN_sub hN_ne hN_anal hμ
  let _ : MeasurableSpace X := TauCeti.baire X
  have hB_baire : MeasurableSet[TauCeti.baire X] B := hbaire_borel.symm ▸ hB_borel
  obtain ⟨Z, hZB, hZ_zSigma, hμ_diff⟩ :=
    exists_zSigma_subset_null_diff (toSignedMeasureEquiv X μ).totalVariation hB_baire
  have hZ_baire : MeasurableSet[TauCeti.baire X] Z := hZ_zSigma.measurableSet_baire
  refine ⟨g, Z, ξ, hξ, hg_meas, hg_nn, hZ_zSigma, fun x hxZ ↦ hg_B x (hZB hxZ),
    fun ν hν ↦ ?_, hg_ae_int, fun E hE_borel ↦ ?_⟩
  · have h0 : 0 ≤ (toSignedMeasureEquiv X ν) Z := hN_sub hν Z hZ_baire
    have hdiff_nn : 0 ≤ (toSignedMeasureEquiv X ν) (B \ Z) :=
      hN_sub hν (B \ Z) (hB_baire.diff hZ_baire)
    have hsplit : (toSignedMeasureEquiv X ν) B =
        (toSignedMeasureEquiv X ν) Z + (toSignedMeasureEquiv X ν) (B \ Z) := by
      rw [← VectorMeasure.of_union disjoint_sdiff_right hZ_baire (hB_baire.diff hZ_baire),
        Set.union_sdiff_cancel hZB]
    linarith [hN_B ν hν]
  · have hE_baire : MeasurableSet[TauCeti.baire X] E := hbaire_borel.symm ▸ hE_borel
    obtain ⟨hInt_E, hEq_E⟩ := hEq E hE_borel
    refine ⟨hInt_E, ?_⟩
    have hEB_eq_EZ : (toSignedMeasureEquiv X μ) (E ∩ B) = (toSignedMeasureEquiv X μ) (E ∩ Z) := by
      have hsplit : E ∩ B = (E ∩ Z) ∪ (E ∩ (B \ Z)) := by
        ext x
        simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
        exact ⟨fun ⟨hxE, hxB⟩ ↦ by_cases (fun hxZ : x ∈ Z ↦ Or.inl ⟨hxE, hxZ⟩)
          fun hxZ ↦ Or.inr ⟨hxE, hxB, hxZ⟩,
          fun h ↦ h.elim (fun ⟨hxE, hxZ⟩ ↦ ⟨hxE, hZB hxZ⟩) fun ⟨hxE, hxB, _⟩ ↦ ⟨hxE, hxB⟩⟩
      have hdisj : Disjoint (E ∩ Z) (E ∩ (B \ Z)) :=
        disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2.2 hx1.2
      have hnull : (toSignedMeasureEquiv X μ) (E ∩ (B \ Z)) = 0 :=
        (toSignedMeasureEquiv X μ).null_of_totalVariation_zero
          (measure_mono_null inter_subset_right hμ_diff)
      rw [hsplit, VectorMeasure.of_union hdisj (hE_baire.inter hZ_baire)
        (hE_baire.inter (hB_baire.diff hZ_baire)), hnull, add_zero]
    rw [← hEB_eq_EZ]
    exact hEq_E

/-! ### 3. Empty-set counterexamples (`N = ∅`) and non-vacuity witnesses on `ℝ` -/

section CounterexamplesAndWitness

private lemma isAnalyticUsco_empty {T : Type*} [TopologicalSpace T] :
    IsAnalyticUsco (∅ : Set T) := by
  rw [isAnalyticUsco_iff]
  refine ⟨fun _ ↦ ∅, ?_, ?_⟩
  · rw [isUsco_iff]
    refine ⟨fun _ ↦ isCompact_empty, fun G _ ↦ ?_⟩
    have heq : {s : ℕ → ℕ | (∅ : Set T) ⊆ G} = Set.univ := by ext _; simp
    rw [heq]; exact isOpen_univ
  · simp [uscoImage_def]

private lemma not_mem_probMeasures_empty {T : Type*} [TopologicalSpace T]
    (ξ : WeakSignedMeasure (∅ : Set T)) :
    ξ ∉ probMeasures (∅ : Set T) := by
  intro hξ
  have huniv_emp : (Set.univ : Set (∅ : Set T)) = ∅ :=
    eq_empty_of_forall_notMem fun m _ ↦ m.2
  have h1 := hξ.2
  rw [huniv_emp, VectorMeasure.empty] at h1
  exact zero_ne_one h1

/-- Counterexample on $\mathbb{R}$ showing the necessity of `hN_ne : N.Nonempty` in `thm_T_4`:
for $N = \emptyset \subseteq \mathcal{M}_s(\mathbb{R})$ and $\mu = \delta_0$, `IsAnalyticUsco N`
and `SatisfiesStar N` hold, whereas $\mathcal{P}(\emptyset) = \emptyset$ makes the unguarded
decomposition conclusion false. -/
theorem thm_T_4_not_of_empty :
    let N : Set (WeakSignedMeasure ℝ) := ∅
    let μ : WeakSignedMeasure ℝ :=
      @ofFiniteBaireMeasure ℝ _ (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ)))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)
    IsAnalyticUsco N ∧ SatisfiesStar N ∧
      ¬ ∃ (g : ℝ → ℝ) (B : Set ℝ) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N)
        (hInt : @Integrable ℝ _ _ N (TauCeti.baire N)
          (fun ν : N ↦ @SignedMeasure.radonNorm ℝ (TauCeti.baire ℝ)
            (toSignedMeasureEquiv ℝ ν.1))
          (nonnegToMeasure hξ.1)),
        let lamHat := baireMeasureBarycenter (nonnegToMeasure hξ.1) ⟨_, hInt, fun _ ↦ le_rfl⟩
        Measurable[TauCeti.baire ℝ] g ∧
        MeasurableSet[TauCeti.baire ℝ] B ∧
        (∀ x ∈ B, g x = 0) ∧
        @Integrable ℝ _ _ ℝ (TauCeti.baire ℝ) g
          (@SignedMeasure.totalVariation ℝ (TauCeti.baire ℝ)
            (toSignedMeasureEquiv ℝ lamHat)) ∧
        (∀ ν ∈ N,
          (@SignedMeasure.totalVariation ℝ (TauCeti.baire ℝ)
            (toSignedMeasureEquiv ℝ ν)) B = 0) ∧
        ∀ E : Set ℝ, MeasurableSet[TauCeti.baire ℝ] E →
          (toSignedMeasureEquiv ℝ μ) E =
            (toSignedMeasureEquiv ℝ μ) (E ∩ B) +
              baireSignedIntegral (toSignedMeasureEquiv ℝ lamHat) ((E \ B).indicator g) := by
  refine ⟨isAnalyticUsco_empty, satisfiesStar_of_separable_metric ∅, ?_⟩
  rintro ⟨_, _, ξ, hξ, -⟩
  exact not_mem_probMeasures_empty ξ hξ

/-- Counterexample on $\mathbb{R}$ showing the necessity of `hN_ne : N.Nonempty` in `cor_T_5`:
for $N = \emptyset \subseteq \mathcal{M}(\mathbb{R})$ and $\mu = \delta_0 \in
\mathcal{M}(\mathbb{R})$, $N \subseteq \mathcal{M}(\mathbb{R})$ and `IsAnalyticUsco N` hold, whereas
$\mathcal{P}(\emptyset) = \emptyset$ makes the unguarded decomposition conclusion false. -/
theorem cor_T_5_not_of_empty :
    let N : Set (WeakSignedMeasure ℝ) := ∅
    let μ : WeakSignedMeasure ℝ :=
      @ofFiniteBaireMeasure ℝ _ (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ)))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)
    N ⊆ nonnegMeasures ℝ ∧ IsAnalyticUsco N ∧ μ ∈ nonnegMeasures ℝ ∧
      ¬ ∃ (g : ℝ → ℝ) (B : Set ℝ) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N),
        Measurable[borel ℝ] g ∧
        (∀ x, 0 ≤ g x) ∧
        MeasurableSet[borel ℝ] B ∧
        (∀ x ∈ B, g x = 0) ∧
        (∀ ν ∈ N, (toSignedMeasureEquiv ℝ ν) B = 0) ∧
        ∀ E : Set ℝ, MeasurableSet[borel ℝ] E →
          (toSignedMeasureEquiv ℝ μ) E =
            (toSignedMeasureEquiv ℝ μ) (E ∩ B) +
              @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (nonnegToMeasure hξ.1)
                (fun ν : N ↦
                  @MeasureTheory.integral ℝ ℝ _ _ (TauCeti.baire ℝ)
                    ((nonnegToMeasure (empty_subset (nonnegMeasures ℝ) ν.2)).restrict E) g) := by
  refine ⟨empty_subset _, isAnalyticUsco_empty,
    @ofFiniteBaireMeasure_mem_nonnegMeasures ℝ _ _
      (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _), ?_⟩
  rintro ⟨_, _, ξ, hξ, -⟩
  exact not_mem_probMeasures_empty ξ hξ

private lemma nonnegToMeasure_ofFiniteBaireMeasure {X : Type*} [TopologicalSpace X]
    (ρ : @Measure X (TauCeti.baire X)) [@IsFiniteMeasure X (TauCeti.baire X) ρ] :
    nonnegToMeasure (ofFiniteBaireMeasure_mem_nonnegMeasures ρ) = ρ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hjd : (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [nonnegToMeasure_def, ofFiniteBaireMeasure_def, hjd]

private lemma ofFiniteBaireMeasure_apply {X : Type*} [TopologicalSpace X]
    (ρ : @Measure X (TauCeti.baire X)) [@IsFiniteMeasure X (TauCeti.baire X) ρ]
    {E : Set X} (hE : MeasurableSet[TauCeti.baire X] E) :
    (toSignedMeasureEquiv X (ofFiniteBaireMeasure ρ)) E = ρ.real E := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [ofFiniteBaireMeasure_def, LinearEquiv.apply_symm_apply,
    Measure.toSignedMeasure_apply_measurable hE]

private lemma measureReal_baireMeasureRestrict {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) {E : Set X}
    (hE : MeasurableSet[TauCeti.baire X] E) :
    (MeasureTheory.baireMeasureRestrict ν).real E = ν.real E := by
  rw [measureReal_def, measureReal_def, MeasureTheory.baireMeasureRestrict_apply ν hE]

private lemma integral_restrict_singleton_dirac_self {X : Type*} [TopologicalSpace X]
    {a : X} {f : X → ℝ} (hf : Measurable[TauCeti.baire X] f)
    (ha : MeasurableSet[TauCeti.baire X] ({a} : Set X)) :
    @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        ((@Measure.dirac X (TauCeti.baire X) a).restrict {a}) f = f a := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [← integral_indicator ha, integral_dirac' _ a (hf.indicator ha).stronglyMeasurable]
  simp

private lemma integral_restrict_singleton_dirac_of_ne {X : Type*} [TopologicalSpace X]
    {a b : X} (hab : a ≠ b) {f : X → ℝ} (hf : Measurable[TauCeti.baire X] f)
    (hb : MeasurableSet[TauCeti.baire X] ({b} : Set X)) :
    @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        ((@Measure.dirac X (TauCeti.baire X) a).restrict {b}) f = 0 := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [← integral_indicator hb, integral_dirac' _ a (hf.indicator hb).stronglyMeasurable]
  simp [hab]

/-- Joint non-vacuity and non-degeneracy witness on $\mathbb{R}$: for
$N = \{\delta_0\} \subseteq \mathcal{M}(\mathbb{R})$ and $\mu = \delta_0 + \delta_1 \in
\mathcal{M}(\mathbb{R})$, all hypotheses of `thm_T_4` and `cor_T_5` hold jointly, and any `cor_T_5`
decomposition `(g, B, ξ)` has both a nontrivial singular carrier ($1 \in B$) and a positive density
at $0$ ($g(0) = 1$). -/
theorem nonvacuity_witness_real :
    let ν₀ : WeakSignedMeasure ℝ :=
      @ofFiniteBaireMeasure ℝ _ (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ)))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)
    let N : Set (WeakSignedMeasure ℝ) := {ν₀}
    let μ : WeakSignedMeasure ℝ :=
      @ofFiniteBaireMeasure ℝ _
        (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)
    N.Nonempty ∧
      N ⊆ nonnegMeasures ℝ ∧
      IsAnalyticUsco N ∧
      SatisfiesStar N ∧
      μ ∈ nonnegMeasures ℝ ∧
      ∃ (g : ℝ → ℝ) (B : Set ℝ) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N),
        Measurable[borel ℝ] g ∧
        (∀ x, 0 ≤ g x) ∧
        MeasurableSet[borel ℝ] B ∧
        (∀ x ∈ B, g x = 0) ∧
        (∀ ν ∈ N, (toSignedMeasureEquiv ℝ ν) B = 0) ∧
        (1 : ℝ) ∈ B ∧
        g 0 = 1 ∧
        ∀ E : Set ℝ, MeasurableSet[borel ℝ] E →
          (toSignedMeasureEquiv ℝ μ) E =
            (toSignedMeasureEquiv ℝ μ) (E ∩ B) +
              @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (nonnegToMeasure hξ.1)
                (fun ν : N ↦
                  @MeasureTheory.integral ℝ ℝ _ _ (TauCeti.baire ℝ)
                    ((nonnegToMeasure (singleton_subset_iff.mpr
                      (@ofFiniteBaireMeasure_mem_nonnegMeasures ℝ _ _
                        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)) ν.2)).restrict E)
                    g) := by
  intro ν₀ N μ
  have hN_ne : N.Nonempty := singleton_nonempty ν₀
  have hN_sub : N ⊆ nonnegMeasures ℝ :=
    singleton_subset_iff.mpr
      (@ofFiniteBaireMeasure_mem_nonnegMeasures ℝ _ _
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _))
  have hN_anal : IsAnalyticUsco N :=
    (IsConvexlyAnalytic.of_isCompact_convex isCompact_singleton
      (convex_singleton ν₀)).isAnalyticUsco
  have hN_star : SatisfiesStar N := satisfiesStar_of_separable_metric N
  have hμ_nn : μ ∈ nonnegMeasures ℝ :=
    @ofFiniteBaireMeasure_mem_nonnegMeasures ℝ _ _
      (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)
  obtain ⟨g, B, ξ, hξ, hg_meas, hg_nn, hB_meas, hg_B, hN_B, _, hEq⟩ :=
    cor_T_5 hN_sub hN_ne hN_anal hμ_nn
  have hbaire_eq : TauCeti.baire ℝ = borel ℝ := MeasureTheory.baire_eq_borel ℝ
  have hν₀_meas : nonnegToMeasure (hN_sub (mem_singleton ν₀)) =
      @Measure.dirac ℝ (TauCeti.baire ℝ) 0 := by
    change nonnegToMeasure
      (@ofFiniteBaireMeasure_mem_nonnegMeasures ℝ _
        (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ)))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)) = _
    rw [nonnegToMeasure_ofFiniteBaireMeasure, MeasureTheory.baireMeasureRestrict_dirac 0]
  have hg_baire : Measurable[TauCeti.baire ℝ] g := hbaire_eq.symm ▸ hg_meas
  refine ⟨hN_ne, hN_sub, hN_anal, hN_star, hμ_nn, g, B, ξ, hξ, hg_meas, hg_nn, hB_meas, hg_B,
    hN_B, ?_, ?_, fun E hE ↦ (hEq E hE).2⟩
  · -- Show 1 ∈ B by evaluating the decomposition at E = {1}.
    have h1_borel : MeasurableSet[borel ℝ] ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton 1
    have h1_baire : MeasurableSet[TauCeti.baire ℝ] ({(1 : ℝ)} : Set ℝ) :=
      hbaire_eq.symm ▸ h1_borel
    have hEq1 := (hEq {(1 : ℝ)} h1_borel).2
    have hinner0 : ∀ ν : N,
        @MeasureTheory.integral ℝ ℝ _ _ (TauCeti.baire ℝ)
          ((nonnegToMeasure (hN_sub ν.2)).restrict {(1 : ℝ)}) g = 0 := fun ν ↦ by
      have hν_eq : ν = ⟨ν₀, mem_singleton ν₀⟩ := Subtype.ext (mem_singleton_iff.mp ν.2)
      have hm_eq : nonnegToMeasure (hN_sub ν.2) = @Measure.dirac ℝ (TauCeti.baire ℝ) 0 := by
        rw [hν_eq]; exact hν₀_meas
      rw [hm_eq, integral_restrict_singleton_dirac_of_ne zero_ne_one hg_baire h1_baire]
    have hμ1 : (toSignedMeasureEquiv ℝ μ) {(1 : ℝ)} = 1 := by
      have hfin : @IsFiniteMeasure ℝ (TauCeti.baire ℝ)
          (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) :=
        MeasureTheory.isFiniteMeasure_baireMeasureRestrict _
      dsimp only [μ]
      rw [@ofFiniteBaireMeasure_apply ℝ _ _ hfin _ h1_baire,
        measureReal_baireMeasureRestrict _ h1_baire]
      simp [Measure.real]
    simp only [hinner0, integral_zero, add_zero, hμ1] at hEq1
    by_contra h1notB
    have hempty : ({(1 : ℝ)} ∩ B : Set ℝ) = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hx1, hxB⟩ ↦ h1notB ((mem_singleton_iff.mp hx1) ▸ hxB)
    rw [hempty, VectorMeasure.empty] at hEq1
    exact one_ne_zero hEq1
  · -- Show g 0 = 1 by evaluating the decomposition at E = {0}.
    have h0_borel : MeasurableSet[borel ℝ] ({(0 : ℝ)} : Set ℝ) := measurableSet_singleton 0
    have h0_baire : MeasurableSet[TauCeti.baire ℝ] ({(0 : ℝ)} : Set ℝ) :=
      hbaire_eq.symm ▸ h0_borel
    have hB_baire : MeasurableSet[TauCeti.baire ℝ] B := hbaire_eq.symm ▸ hB_meas
    have h0notB : (0 : ℝ) ∉ B := by
      intro h0B
      have hν₀B := hN_B ν₀ (mem_singleton ν₀)
      have hfin : @IsFiniteMeasure ℝ (TauCeti.baire ℝ)
          (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ))) :=
        MeasureTheory.isFiniteMeasure_baireMeasureRestrict _
      dsimp only [ν₀] at hν₀B
      rw [@ofFiniteBaireMeasure_apply ℝ _ _ hfin _ hB_baire,
        measureReal_baireMeasureRestrict _ hB_baire,
        Measure.real_def, Measure.dirac_apply' 0 hB_meas, indicator_of_mem h0B, Pi.one_apply,
        ENNReal.toReal_one] at hν₀B
      exact one_ne_zero hν₀B
    have h0_inter_B : ({(0 : ℝ)} ∩ B : Set ℝ) = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hx0, hxB⟩ ↦ h0notB ((mem_singleton_iff.mp hx0) ▸ hxB)
    have hEq0 := (hEq {(0 : ℝ)} h0_borel).2
    have hμ0 : (toSignedMeasureEquiv ℝ μ) {(0 : ℝ)} = 1 := by
      have hfin : @IsFiniteMeasure ℝ (TauCeti.baire ℝ)
          (MeasureTheory.baireMeasureRestrict (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) :=
        MeasureTheory.isFiniteMeasure_baireMeasureRestrict _
      dsimp only [μ]
      rw [@ofFiniteBaireMeasure_apply ℝ _ _ hfin _ h0_baire,
        measureReal_baireMeasureRestrict _ h0_baire]
      simp [Measure.real]
    have hinner_g0 : ∀ ν : N,
        @MeasureTheory.integral ℝ ℝ _ _ (TauCeti.baire ℝ)
          ((nonnegToMeasure (hN_sub ν.2)).restrict {(0 : ℝ)}) g = g 0 := fun ν ↦ by
      have hν_eq : ν = ⟨ν₀, mem_singleton ν₀⟩ := Subtype.ext (mem_singleton_iff.mp ν.2)
      have hm_eq : nonnegToMeasure (hN_sub ν.2) = @Measure.dirac ℝ (TauCeti.baire ℝ) 0 := by
        rw [hν_eq]; exact hν₀_meas
      rw [hm_eq, integral_restrict_singleton_dirac_self hg_baire h0_baire]
    have hξ_prob_meas : @IsProbabilityMeasure N (TauCeti.baire N) (nonnegToMeasure hξ.1) := by
      let _ : MeasurableSpace N := TauCeti.baire N
      have _ : IsFiniteMeasure (nonnegToMeasure hξ.1) := isFiniteMeasure_nonnegToMeasure hξ.1
      refine ⟨?_⟩
      have h1 := hξ.2
      rw [toSignedMeasure_eq_nonnegToMeasure hξ.1,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (nonnegToMeasure hξ.1) Set.univ),
        h1, ENNReal.ofReal_one]
    let _ : MeasurableSpace N := TauCeti.baire N
    have hξ_real_univ : (nonnegToMeasure hξ.1).real Set.univ = 1 := by
      rw [measureReal_def, @IsProbabilityMeasure.measure_univ N _ _ hξ_prob_meas,
        ENNReal.toReal_one]
    simp only [hμ0, h0_inter_B, VectorMeasure.empty, zero_add, hinner_g0,
      integral_const, hξ_real_univ, one_smul] at hEq0
    exact hEq0.symm

private lemma equiv_sub_apply {X : Type*} [TopologicalSpace X]
    (μ₁ μ₂ : WeakSignedMeasure X) (E : Set X) :
    (toSignedMeasureEquiv X (μ₁ - μ₂)) E =
      (toSignedMeasureEquiv X μ₁) E - (toSignedMeasureEquiv X μ₂) E := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [map_sub, sub_apply]

private lemma equiv_smul_apply {X : Type*} [TopologicalSpace X]
    (c : ℝ) (μ : WeakSignedMeasure X) (E : Set X) :
    (toSignedMeasureEquiv X (c • μ)) E = c * (toSignedMeasureEquiv X μ) E := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [map_smul, smul_apply, smul_eq_mul]

private lemma abs_equiv_apply_le_radonNorm {X : Type*} [TopologicalSpace X]
    (μ : WeakSignedMeasure X) (E : Set X) :
    |(toSignedMeasureEquiv X μ) E| ≤
      @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  exact SignedMeasure.abs_apply_le_radonNorm _ _

/-- Dirac point mass $\delta_a$ at $a \in \mathbb{R}$ viewed in `WeakSignedMeasure ℝ`. -/
noncomputable def realDiracBaire (a : ℝ) : WeakSignedMeasure ℝ :=
  @ofFiniteBaireMeasure ℝ _ (MeasureTheory.baireMeasureRestrict (Measure.dirac a))
    (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _)

theorem realDiracBaire_def (a : ℝ) :
    realDiracBaire a =
      @ofFiniteBaireMeasure ℝ _ (MeasureTheory.baireMeasureRestrict (Measure.dirac a))
        (MeasureTheory.isFiniteMeasure_baireMeasureRestrict _) := by
  rfl

/-- Evaluation of `realDiracBaire a` on a Baire measurable subset of $\mathbb{R}$. -/
@[simp]
theorem realDiracBaire_apply (a : ℝ) {E : Set ℝ} (hE : MeasurableSet[TauCeti.baire ℝ] E) :
    (toSignedMeasureEquiv ℝ (realDiracBaire a)) E = E.indicator (1 : ℝ → ℝ) a := by
  have hfin : @IsFiniteMeasure ℝ (TauCeti.baire ℝ)
      (MeasureTheory.baireMeasureRestrict (Measure.dirac a)) :=
    MeasureTheory.isFiniteMeasure_baireMeasureRestrict _
  have hE_borel : MeasurableSet[borel ℝ] E := MeasureTheory.baire_eq_borel ℝ ▸ hE
  rw [realDiracBaire, @ofFiniteBaireMeasure_apply ℝ _ _ hfin E hE,
    measureReal_baireMeasureRestrict _ hE, Measure.real_def, Measure.dirac_apply' a hE_borel]
  by_cases ha : a ∈ E <;> simp [ha]

private lemma sitsOn_realDiracBaire_of_mem {a : ℝ} {S : Set ℝ}
    (hS : MeasurableSet[TauCeti.baire ℝ] S) (ha : a ∈ S) :
    SitsOn (toSignedMeasureEquiv ℝ (realDiracBaire a)) S :=
  ⟨hS, fun E hESc hE ↦ by
    rw [realDiracBaire_apply a hE, indicator_of_notMem (fun haE ↦ hESc haE ha)]⟩

/-- Non-compact, genuinely signed intended-domain witness on $\mathbb{R}$: the unbounded line
$N = \{c(\delta_0 - \delta_2) \mid c \in \mathbb{R}\} \subseteq \mathcal{M}_s(\mathbb{R})$ and
signed measure $\mu = \delta_1 - \delta_3$ satisfy `N.Nonempty`, `¬ IsCompact N` (so compact
Rainwater theorems do not apply), `¬ (N ⊆ nonnegMeasures ℝ)`, `IsConvexlyAnalytic N`,
`SatisfiesStar N`, and $\mu \perp \nu$ for every $\nu \in N$, yielding a $Z_\sigma$ separation via
`thm_T1_zSigma`. -/
theorem nonvacuity_signed_noncompact_real :
    let ν_base : WeakSignedMeasure ℝ := realDiracBaire 0 - realDiracBaire 2
    let N : Set (WeakSignedMeasure ℝ) := Set.range (fun c : ℝ ↦ c • ν_base)
    let μ : WeakSignedMeasure ℝ := realDiracBaire 1 - realDiracBaire 3
    N.Nonempty ∧
      ¬ IsCompact N ∧
      ¬ (N ⊆ nonnegMeasures ℝ) ∧
      IsConvexlyAnalytic N ∧
      SatisfiesStar N ∧
      (∀ ν ∈ N, toSignedMeasureEquiv ℝ μ ⟂ᵥ toSignedMeasureEquiv ℝ ν) ∧
      ∃ Z : Set ℝ, IsZSigma Z ∧
        SitsOn (toSignedMeasureEquiv ℝ μ) Z ∧
        ∀ ν ∈ N, SitsOn (toSignedMeasureEquiv ℝ ν) Zᶜ := by
  dsimp only
  let ν_base : WeakSignedMeasure ℝ := realDiracBaire 0 - realDiracBaire 2
  let N : Set (WeakSignedMeasure ℝ) := Set.range (fun c : ℝ ↦ c • ν_base)
  let μ : WeakSignedMeasure ℝ := realDiracBaire 1 - realDiracBaire 3
  have hbaire_eq : TauCeti.baire ℝ = borel ℝ := MeasureTheory.baire_eq_borel ℝ
  have hN_ne : N.Nonempty := ⟨0, 0, zero_smul ℝ ν_base⟩
  have h0_meas : MeasurableSet[TauCeti.baire ℝ] ({(0 : ℝ)} : Set ℝ) :=
    hbaire_eq.symm ▸ measurableSet_singleton (0 : ℝ)
  have h2_meas : MeasurableSet[TauCeti.baire ℝ] ({(2 : ℝ)} : Set ℝ) :=
    hbaire_eq.symm ▸ measurableSet_singleton (2 : ℝ)
  have hN_not_comp : ¬ IsCompact N := by
    intro hcomp
    obtain ⟨C, hC_nn, hC⟩ := exists_radonNorm_le_of_isCompact hcomp
    let c : ℝ := C + 1
    have hc_mem : c • ν_base ∈ N := ⟨c, rfl⟩
    have hval : (toSignedMeasureEquiv ℝ (c • ν_base)) {(0 : ℝ)} = c := by
      rw [equiv_smul_apply, equiv_sub_apply, realDiracBaire_apply 0 h0_meas,
        realDiracBaire_apply 2 h0_meas, indicator_of_mem (mem_singleton (0 : ℝ)),
        indicator_of_notMem (by norm_num : (2 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ)), Pi.one_apply]
      ring
    have habs := abs_equiv_apply_le_radonNorm (c • ν_base) {(0 : ℝ)}
    have hle : c ≤ C := by
      have hc_pos : 0 < c := by dsimp [c]; linarith
      rw [hval, abs_of_pos hc_pos] at habs
      exact habs.trans (hC ⟨c • ν_base, hc_mem⟩)
    dsimp [c] at hle
    linarith
  have hN_not_nn : ¬ (N ⊆ nonnegMeasures ℝ) := by
    intro hsub
    have hmem : ν_base ∈ N := ⟨1, one_smul ℝ ν_base⟩
    have hnn := hsub hmem {(2 : ℝ)} h2_meas
    rw [equiv_sub_apply, realDiracBaire_apply 0 h2_meas, realDiracBaire_apply 2 h2_meas,
      indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ)),
      indicator_of_mem (mem_singleton (2 : ℝ)), Pi.one_apply] at hnn
    linarith
  have hN_conv_anal : IsConvexlyAnalytic N := by
    have hcont : Continuous (fun c : ℝ ↦ c • ν_base) := continuous_id.smul continuous_const
    let φ : ℝ → Set (WeakSignedMeasure ℝ) := fun c ↦ {c • ν_base}
    have hφ_usco : IsUsco φ := isUsco_iff.mpr ⟨fun _ ↦ isCompact_singleton, fun G hG ↦ by
      have heq : {c : ℝ | φ c ⊆ G} = (fun c : ℝ ↦ c • ν_base) ⁻¹' G := by ext c; simp [φ]
      rw [heq]; exact hG.preimage hcont⟩
    have huniv : uscoImage φ Set.univ = N := by
      ext y
      simp only [mem_uscoImage_iff, mem_univ, true_and, φ, N, mem_singleton_iff, mem_range, eq_comm]
    rw [← huniv]
    refine IsConvexlyAnalytic.of_polishSpace hφ_usco fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let M_R : Set (WeakSignedMeasure ℝ) :=
      (fun c : ℝ ↦ c • ν_base) '' Metric.closedBall (0 : ℝ) R
    have hMR_comp : IsCompact M_R := (ProperSpace.isCompact_closedBall (0 : ℝ) R).image hcont
    have hMR_conv : Convex ℝ M_R :=
      (convex_closedBall (0 : ℝ) R).linear_image
        (LinearMap.toSpanSingleton ℝ (WeakSignedMeasure ℝ) ν_base)
    have himg_sub : uscoImage φ K ⊆ M_R := by
      intro y hy
      obtain ⟨c, hcK, hyc⟩ := mem_uscoImage_iff.mp hy
      rw [mem_singleton_iff.mp hyc]
      exact ⟨c, hR hcK, rfl⟩
    have hMR_sub : M_R ⊆ uscoImage φ Set.univ := by
      rw [huniv]
      rintro _ ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
    exact (closure_minimal (convexHull_min himg_sub hMR_conv) hMR_comp.isClosed).trans hMR_sub
  have hN_star : SatisfiesStar N := satisfiesStar_of_separable_metric N
  have hperp : ∀ ν ∈ N, toSignedMeasureEquiv ℝ μ ⟂ᵥ toSignedMeasureEquiv ℝ ν := by
    let S₁ : Set ℝ := {(1 : ℝ), 3}
    let S₂ : Set ℝ := {(0 : ℝ), 2}
    have hS₁_meas : MeasurableSet[TauCeti.baire ℝ] S₁ :=
      hbaire_eq.symm ▸ ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton 3))
    have hS₂_meas : MeasurableSet[TauCeti.baire ℝ] S₂ :=
      hbaire_eq.symm ▸ ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 2))
    have hμ_sits : SitsOn (toSignedMeasureEquiv ℝ μ) S₁ := by
      have h1 := sitsOn_realDiracBaire_of_mem hS₁_meas (Or.inl rfl)
      have h3 := sitsOn_realDiracBaire_of_mem hS₁_meas (Or.inr rfl)
      refine ⟨hS₁_meas, fun E hES₁c hE ↦ ?_⟩
      rw [equiv_sub_apply, h1.2 E hES₁c hE, h3.2 E hES₁c hE, sub_self]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro x (rfl | rfl) (hx | hx) <;> norm_num at hx
    rintro _ ⟨c, rfl⟩
    have hν_sits : SitsOn (toSignedMeasureEquiv ℝ (c • ν_base)) S₂ := by
      have h0 := sitsOn_realDiracBaire_of_mem hS₂_meas (Or.inl rfl)
      have h2 := sitsOn_realDiracBaire_of_mem hS₂_meas (Or.inr rfl)
      refine ⟨hS₂_meas, fun E hES₂c hE ↦ ?_⟩
      rw [equiv_smul_apply, equiv_sub_apply, h0.2 E hES₂c hE, h2.2 E hES₂c hE, sub_self, mul_zero]
    exact mutuallySingular_of_sitsOn_disjoint hμ_sits hν_sits hdisj
  exact ⟨hN_ne, hN_not_comp, hN_not_nn, hN_conv_anal, hN_star, hperp,
    thm_T1_zSigma hN_conv_anal hN_star hperp⟩

end CounterexamplesAndWitness

end Papers.arxiv_2609_36306
