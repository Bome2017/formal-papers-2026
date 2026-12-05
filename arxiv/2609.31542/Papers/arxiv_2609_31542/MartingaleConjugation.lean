module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31542.WeightedProjection

/-!
# Conjugated Measure and Dyadic Martingale Transform Representation

This module formalizes the second half of Section 2 of Dilworth, Kutzarova, Ostrovskii, and
Speckhofer, *Quotients of $L_1$ by subsequences of the Haar system have cotype 2*
(`arXiv:2609.31542v1`):

1. The conjugated finite measure $d\nu = (b^2 / w)\,dt$ (`weightedConjMeasure`), where
   $b = P_w \mathbf{1}_{[0, 1)}$, together with change-of-measure integral formulas, mutual absolute
   continuity with `unitIntervalMeasure`, and strict positivity on all dyadic intervals.
2. Generalized $\nu$-Haar functions $h_I^\nu$ (`measureHaarFunc`), pairwise $L^2(\nu)$
   orthogonality, squared norms, and the proportionality $k_I / b = c_I h_I^\nu$ with $c_I > 0$.
3. The predictable $\{0, 1\}$-valued elimination multiplier (`haarElimMultiplier`) and the
   conjugation identity $P_w f = b \, T_\nu(f / b)$ expressing $P_w$ via a martingale transform
   under $\nu$.
4. The normalized probability measure $\mathbb{P} = \nu([0, 1))^{-1} \nu$
   (`weightedConjProbMeasure`), $\mathcal{F}_0$-triviality, $L^p$ bounds on quotients $f / b$, and
   exact change-of-measure integral identities for the $(2, 1/2)$ mixed-norm estimate.

## Main declarations

* `Papers.arxiv_2609_31542.weightedConjMeasure`,
  `Papers.arxiv_2609_31542.weightedConjProbMeasure`: conjugated measure $d\nu = (b^2 / w)\,dt$
  and its probability normalization.
* `Papers.arxiv_2609_31542.measureHaarFunc`: generalized $\nu$-Haar function $h_I^\nu$.
* `Papers.arxiv_2609_31542.haarElimMultiplier`: predictable $\{0, 1\}$ multiplier process
  eliminating $\mathcal{A}$.
* `Papers.arxiv_2609_31542.haarLevelRep_weightedHaarProj_ae_eq_martingaleTransform`,
  `Papers.arxiv_2609_31542.coeFn_weightedHaarProj_ae_eq_martingaleTransform`: conjugation identity
  $P_w f = b \, T_\nu(f / b)$.
* Change-of-measure identities in `Papers.arxiv_2609_31542`:
  `integral_weightedConjProbMeasure_martingaleTransform_rpow_half_pow_four`,
  `Papers.arxiv_2609_31542.integral_weightedConjProbMeasure_avg_abs_sq`.

## Source correspondence

* `main.tex` (Section 2, lines 217–246):
  - `\label{eq:conjugate}`:
    `Papers.arxiv_2609_31542.haarLevelRep_weightedHaarProj_ae_eq_martingaleTransform`,
    `Papers.arxiv_2609_31542.coeFn_weightedHaarProj_ae_eq_martingaleTransform`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Papers.arxiv_2609_31542

namespace Papers.arxiv_2609_31542

/-! ### 1. Conjugated Measure $d\nu = (b^2 / w)\,dt$ and $\nu$-Haar Functions -/

private noncomputable def conjDensity (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) (t : ℝ) : ℝ :=
  haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t ^ 2 / haarLevelRep N w t

@[fun_prop]
private lemma measurable_conjDensity (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure) :
    Measurable (conjDensity N 𝒜 w) :=
  ((measurable_haarLevelRep N _).pow_const 2).div (measurable_haarLevelRep N w)

private lemma exists_conjDensity_le (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, conjDensity N 𝒜 w t ≤ M := by
  let b := weightedHaarProj N 𝒜 w constOneLp
  let d : Fin (2 ^ (N + 1)) → ℝ := fun j ↦ atomAvgLM N b j * atomAvgLM N b j / atomAvgLM N w j
  refine ⟨∑ j : Fin (2 ^ (N + 1)), |d j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun t ↦ ?_⟩
  have hEq : conjDensity N 𝒜 w t =
      ∑ j : Fin (2 ^ (N + 1)), (dyadicAtom (N + 1) j).indicator (fun _ ↦ d j) t := by
    dsimp [conjDensity, b, d]; rw [sq]; exact stepQuotient_eq_sum_indicator N w b b t
  rw [hEq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : t ∈ dyadicAtom (N + 1) j
  · rw [Set.indicator_of_mem hj]; exact le_abs_self _
  · rw [Set.indicator_of_notMem hj]; exact abs_nonneg _

private lemma conjDensity_nonneg {N : ℕ} (𝒜 : Set (Set ℝ)) {w : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) (t : ℝ) :
    0 ≤ conjDensity N 𝒜 w t := by
  dsimp [conjDensity]
  by_cases ht : t ∈ unitIntervalIco
  · exact div_nonneg (sq_nonneg _) ((ae_pos_iff_forall_haarLevelRep_pos hw_mem).mp hw_pos t ht).le
  · rw [haarLevelRep_of_notMem_unitIntervalIco N _ ht, zero_pow two_ne_zero, zero_div]

private lemma conjDensity_pos {N : ℕ} {𝒜 : Set (Set ℝ)} {w : Lp ℝ 1 unitIntervalMeasure}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) {t : ℝ} (ht : t ∈ unitIntervalIco) :
    0 < conjDensity N 𝒜 w t :=
  div_pos (pow_pos (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos t ht) 2)
    ((ae_pos_iff_forall_haarLevelRep_pos hw_mem).mp hw_pos t ht)

/-- The conjugated finite measure $d\nu = (b^2 / w)\,dt$ on $[0, 1)$, where
$b = P_w \mathbf{1}_{[0, 1)}$ and both $b, w$ are evaluated via `haarLevelRep N`. -/
noncomputable def weightedConjMeasure (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) : Measure ℝ :=
  unitIntervalMeasure.withDensity fun t ↦ ENNReal.ofReal
    (haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t ^ 2 / haarLevelRep N w t)

/-- Definitional equation for `weightedConjMeasure`. -/
theorem weightedConjMeasure_def (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure) :
    weightedConjMeasure N 𝒜 w = unitIntervalMeasure.withDensity fun t ↦ ENNReal.ofReal
      (haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t ^ 2 / haarLevelRep N w t) := by
  rfl

/-- `weightedConjMeasure N 𝒜 w` is a finite measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureWeightedConjMeasure (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) : IsFiniteMeasure (weightedConjMeasure N 𝒜 w) := by
  refine ⟨?_⟩
  obtain ⟨M, _, hM⟩ := exists_conjDensity_le N 𝒜 w
  rw [weightedConjMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    ∫⁻ t, ENNReal.ofReal (conjDensity N 𝒜 w t) ∂unitIntervalMeasure
      ≤ ∫⁻ _, ENNReal.ofReal M ∂unitIntervalMeasure :=
        lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hM t)
    _ = ENNReal.ofReal M * unitIntervalMeasure Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

@[simp] theorem weightedConjMeasure_compl_unitIntervalIco (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) : weightedConjMeasure N 𝒜 w unitIntervalIcoᶜ = 0 :=
  withDensity_absolutelyContinuous unitIntervalMeasure _ unitIntervalMeasure_compl

/-- Change-of-measure formula $\int \varphi\,d\nu = \int \varphi \cdot (b^2 / w)\,dt$. -/
theorem integral_weightedConjMeasure {N : ℕ} (𝒜 : Set (Set ℝ)) {w : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (φ : ℝ → ℝ) :
    ∫ t, φ t ∂weightedConjMeasure N 𝒜 w =
      ∫ t, φ t * (haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t ^ 2 /
        haarLevelRep N w t) ∂unitIntervalMeasure := by
  change ∫ t, φ t ∂(unitIntervalMeasure.withDensity fun t ↦
    ENNReal.ofReal (conjDensity N 𝒜 w t)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_conjDensity N 𝒜 w).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (conjDensity_nonneg 𝒜 hw_mem hw_pos t), smul_eq_mul, mul_comm]; rfl

/-- Set-integral change-of-measure formula over any measurable set $s \subseteq \mathbb{R}$. -/
theorem setIntegral_weightedConjMeasure {N : ℕ} (𝒜 : Set (Set ℝ))
    {w : Lp ℝ 1 unitIntervalMeasure} (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) {s : Set ℝ} (hs : MeasurableSet s)
    (φ : ℝ → ℝ) :
    ∫ t in s, φ t ∂weightedConjMeasure N 𝒜 w =
      ∫ t in s, φ t * (haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t ^ 2 /
        haarLevelRep N w t) ∂unitIntervalMeasure := by
  change ∫ t in s, φ t ∂(unitIntervalMeasure.withDensity fun t ↦
    ENNReal.ofReal (conjDensity N 𝒜 w t)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_conjDensity N 𝒜 w).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) φ hs]
  refine setIntegral_congr_fun hs fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (conjDensity_nonneg 𝒜 hw_mem hw_pos t), smul_eq_mul, mul_comm]; rfl

/-- Mutual absolute continuity of `weightedConjMeasure N 𝒜 w` and `unitIntervalMeasure`. -/
theorem ae_weightedConjMeasure_iff {N : ℕ} {𝒜 : Set (Set ℝ)} {w : Lp ℝ 1 unitIntervalMeasure}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) {p : ℝ → Prop} :
    (∀ᵐ t ∂weightedConjMeasure N 𝒜 w, p t) ↔ ∀ᵐ t ∂unitIntervalMeasure, p t := by
  change (∀ᵐ t ∂(unitIntervalMeasure.withDensity fun t ↦
    ENNReal.ofReal (conjDensity N 𝒜 w t)), p t) ↔ _
  rw [ae_withDensity_iff (measurable_conjDensity N 𝒜 w).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ae_mem_unitIntervalIco] with t ht htI
    exact ht (ENNReal.ofReal_pos.mpr (conjDensity_pos h𝒜 hw_mem hw_pos htI)).ne'
  · filter_upwards [h] with t ht _ using ht

/-- Every dyadic interval $I \in \mathcal{D}$ has strictly positive `weightedConjMeasure`. -/
theorem weightedConjMeasure_real_pos_of_mem_dyadicIntervals {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervals) : 0 < (weightedConjMeasure N 𝒜 w).real I := by
  obtain ⟨mb, _, hmb_pos, hmb⟩ := exists_pos_bounds_haarLevelRep
    (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos)
  obtain ⟨mw, Mw, hmw_pos, hmw⟩ := exists_pos_bounds_haarLevelRep_of_ae_pos hw_mem hw_pos
  obtain ⟨x₀, hx₀⟩ := dyadicAtom_nonempty 0 0
  have hMw_pos : 0 < Mw := lt_of_lt_of_le hmw_pos
    ((hmw x₀ (dyadicAtom_subset_unitIntervalIco 0 0 hx₀)).1.trans
      (hmw x₀ (dyadicAtom_subset_unitIntervalIco 0 0 hx₀)).2)
  have hImeas := measurableSet_of_mem_dyadicIntervals hI
  have hIsub := subset_unitIntervalIco_of_mem_dyadicIntervals hI
  have hreal : (weightedConjMeasure N 𝒜 w).real I =
      ∫ t in I, conjDensity N 𝒜 w t ∂unitIntervalMeasure := by
    have h1 : (weightedConjMeasure N 𝒜 w).real I =
        ∫ _ in I, (1 : ℝ) ∂weightedConjMeasure N 𝒜 w := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, setIntegral_weightedConjMeasure 𝒜 hw_mem hw_pos hImeas]; simp [conjDensity]
  have hlow : ∀ t ∈ I, mb ^ 2 / Mw ≤ conjDensity N 𝒜 w t := fun t ht ↦ by
    have htI := hIsub ht
    exact (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hmb_pos.le (hmb t htI).1 2) hMw_pos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _)
        (lt_of_lt_of_le hmw_pos (hmw t htI).1) (hmw t htI).2)
  obtain ⟨M, _, hM⟩ := exists_conjDensity_le N 𝒜 w
  have hint : IntegrableOn (conjDensity N 𝒜 w) I unitIntervalMeasure :=
    (MemLp.of_bound (measurable_conjDensity N 𝒜 w).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (conjDensity_nonneg 𝒜 hw_mem hw_pos t)]
        exact (hM t).trans (le_max_left _ _)) (p := 1)).integrable le_rfl |>.integrableOn
  have hle : (mb ^ 2 / Mw) * volume.real I ≤ (weightedConjMeasure N 𝒜 w).real I := by
    rw [hreal, ← unitIntervalMeasure_real_of_subset hIsub]
    have hconst : (mb ^ 2 / Mw) * unitIntervalMeasure.real I =
        ∫ _ in I, (mb ^ 2 / Mw) ∂unitIntervalMeasure := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]; exact setIntegral_mono_on (integrable_const _).integrableOn hint hImeas hlow
  exact lt_of_lt_of_le (mul_pos (div_pos (pow_pos hmb_pos 2) hMw_pos)
    (volume_real_pos_of_mem_dyadicIntervals hI)) hle

/-- Strict positivity of the total mass `(weightedConjMeasure N 𝒜 w).real Set.univ`. -/
theorem weightedConjMeasure_real_univ_pos {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) :
    0 < (weightedConjMeasure N 𝒜 w).real Set.univ :=
  lt_of_lt_of_le
    (weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos
      unitIntervalIco_mem_dyadicIntervals)
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _))

/-- The generalized Haar function $h_I^\nu = \mathbf{1}_{I^+} / \nu(I^+) -
\mathbf{1}_{I^-} / \nu(I^-)$ adapted to a measure $\nu$ on $\mathbb{R}$. -/
noncomputable def measureHaarFunc (ν : Measure ℝ) (I : Set ℝ) (x : ℝ) : ℝ :=
  (leftHalfSet I).indicator (fun _ ↦ (ν.real (leftHalfSet I))⁻¹) x -
    (rightHalfSet I).indicator (fun _ ↦ (ν.real (rightHalfSet I))⁻¹) x

/-- Definitional equation for `measureHaarFunc`. -/
theorem measureHaarFunc_def (ν : Measure ℝ) (I : Set ℝ) :
    measureHaarFunc ν I = (leftHalfSet I).indicator (fun _ ↦ (ν.real (leftHalfSet I))⁻¹) -
      (rightHalfSet I).indicator (fun _ ↦ (ν.real (rightHalfSet I))⁻¹) := by rfl

@[simp, grind =] theorem measureHaarFunc_apply (ν : Measure ℝ) (I : Set ℝ) (x : ℝ) :
    measureHaarFunc ν I x = (leftHalfSet I).indicator (fun _ ↦ (ν.real (leftHalfSet I))⁻¹) x -
      (rightHalfSet I).indicator (fun _ ↦ (ν.real (rightHalfSet I))⁻¹) x := by rfl

/-- Pointwise value of `measureHaarFunc ν I` on the left half `leftHalfSet I`. -/
theorem measureHaarFunc_of_mem_leftHalfSet (ν : Measure ℝ) {I : Set ℝ} {x : ℝ}
    (hx : x ∈ leftHalfSet I) : measureHaarFunc ν I x = (ν.real (leftHalfSet I))⁻¹ := by
  simp [hx, Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet I) hx]

/-- Pointwise value of `measureHaarFunc ν I` on the right half `rightHalfSet I`. -/
theorem measureHaarFunc_of_mem_rightHalfSet (ν : Measure ℝ) {I : Set ℝ} {x : ℝ}
    (hx : x ∈ rightHalfSet I) : measureHaarFunc ν I x = -(ν.real (rightHalfSet I))⁻¹ := by
  simp [Set.disjoint_right.mp (disjoint_leftHalfSet_rightHalfSet I) hx, hx]

/-- `measureHaarFunc ν I` vanishes outside any dyadic interval $I \in \mathcal{D}$. -/
theorem measureHaarFunc_of_notMem (ν : Measure ℝ) {I : Set ℝ} (hI : I ∈ dyadicIntervals)
    {x : ℝ} (hx : x ∉ I) : measureHaarFunc ν I x = 0 := by
  rw [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI, Set.mem_union, not_or] at hx
  simp [hx.1, hx.2]

@[fun_prop] theorem measurable_measureHaarFunc (ν : Measure ℝ) (I : Set ℝ) :
    Measurable (measureHaarFunc ν I) :=
  (measurable_const.indicator (measurableSet_leftHalfSet I)).sub
    (measurable_const.indicator (measurableSet_rightHalfSet I))

private lemma integrable_measureHaarFunc (ν : Measure ℝ) [IsFiniteMeasure ν] (I : Set ℝ) :
    Integrable (measureHaarFunc ν I) ν :=
  ((integrable_const _).indicator (measurableSet_leftHalfSet I)).sub
    ((integrable_const _).indicator (measurableSet_rightHalfSet I))

private lemma setIntegral_measureHaarFunc_eq_zero_of_subset {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ J ∈ dyadicIntervals, 0 < ν.real J) {I E : Set ℝ}
    (hI : I ∈ dyadicIntervals) (hsub : I ⊆ E) : ∫ x in E, measureHaarFunc ν I x ∂ν = 0 := by
  have hLsub : leftHalfSet I ⊆ E := (leftHalfSet_subset_of_mem_dyadicIntervals hI).trans hsub
  have hRsub : rightHalfSet I ⊆ E := (rightHalfSet_subset_of_mem_dyadicIntervals hI).trans hsub
  simp_rw [measureHaarFunc_apply]
  rw [integral_sub (((integrable_const _).indicator (measurableSet_leftHalfSet I)).integrableOn)
      (((integrable_const _).indicator (measurableSet_rightHalfSet I)).integrableOn),
    setIntegral_indicator (measurableSet_leftHalfSet I), Set.inter_eq_right.mpr hLsub,
    setIntegral_const, smul_eq_mul, setIntegral_indicator (measurableSet_rightHalfSet I),
    Set.inter_eq_right.mpr hRsub, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ (hν_pos _ (leftHalfSet_mem_dyadicIntervals hI)).ne',
    mul_inv_cancel₀ (hν_pos _ (rightHalfSet_mem_dyadicIntervals hI)).ne', sub_self]

/-- Every generalized Haar function $h_I^\nu$ for $I \in \mathcal{D}$ has mean zero under $\nu$. -/
theorem integral_measureHaarFunc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ J ∈ dyadicIntervals, 0 < ν.real J) {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    ∫ x, measureHaarFunc ν I x ∂ν = 0 := by
  rw [← setIntegral_univ]
  exact setIntegral_measureHaarFunc_eq_zero_of_subset hν_pos hI (Set.subset_univ I)

/-- Pairwise $L^2(\nu)$-orthogonality of $(h_I^\nu)_{I \in \mathcal{D}}$. -/
theorem integral_measureHaarFunc_mul_eq_zero_of_ne {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K) {I J : Set ℝ}
    (hI : I ∈ dyadicIntervals) (hJ : J ∈ dyadicIntervals) (hne : I ≠ J) :
    ∫ x, measureHaarFunc ν I x * measureHaarFunc ν J x ∂ν = 0 := by
  have aux : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (i₁ : Fin (2 ^ m₁)) (i₂ : Fin (2 ^ m₂)),
      dyadicAtom m₁ i₁ ≠ dyadicAtom m₂ i₂ →
      ∫ x, measureHaarFunc ν (dyadicAtom m₁ i₁) x *
        measureHaarFunc ν (dyadicAtom m₂ i₂) x ∂ν = 0 := by
    intro m₁ m₂ hm i₁ i₂ hne'
    let A₁ := dyadicAtom m₁ i₁
    let A₂ := dyadicAtom m₂ i₂
    have hA₁ := dyadicAtom_mem_dyadicIntervals m₁ i₁
    have hA₂ := dyadicAtom_mem_dyadicIntervals m₂ i₂
    rcases dyadicAtom_subset_or_disjoint hm i₁ i₂ with hsub | hdisj
    · have hind : (fun x ↦ measureHaarFunc ν A₁ x * measureHaarFunc ν A₂ x) =
          A₂.indicator (fun x ↦ measureHaarFunc ν A₁ x * measureHaarFunc ν A₂ x) := by
        ext x; by_cases hx : x ∈ A₂
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, measureHaarFunc_of_notMem ν hA₂ hx, mul_zero]
      rw [hind, integral_indicator (measurableSet_dyadicAtom m₂ i₂)]
      rcases eq_or_subset_leftHalfSet_or_subset_rightHalfSet_of_subset hA₂ hA₁ hsub
        with hEq | hL | hR
      · exact (hne' hEq.symm).elim
      · have hcongr : EqOn (fun x ↦ measureHaarFunc ν A₁ x * measureHaarFunc ν A₂ x)
            (fun x ↦ (ν.real (leftHalfSet A₁))⁻¹ * measureHaarFunc ν A₂ x) A₂ := fun x hx ↦ by
          dsimp; rw [measureHaarFunc_of_mem_leftHalfSet ν (hL hx)]
        rw [setIntegral_congr_fun (measurableSet_dyadicAtom m₂ i₂) hcongr, integral_const_mul,
          setIntegral_measureHaarFunc_eq_zero_of_subset hν_pos hA₂ Subset.rfl, mul_zero]
      · have hcongr : EqOn (fun x ↦ measureHaarFunc ν A₁ x * measureHaarFunc ν A₂ x)
            (fun x ↦ -(ν.real (rightHalfSet A₁))⁻¹ * measureHaarFunc ν A₂ x) A₂ := fun x hx ↦ by
          dsimp; rw [measureHaarFunc_of_mem_rightHalfSet ν (hR hx)]
        rw [setIntegral_congr_fun (measurableSet_dyadicAtom m₂ i₂) hcongr, integral_const_mul,
          setIntegral_measureHaarFunc_eq_zero_of_subset hν_pos hA₂ Subset.rfl, mul_zero]
    · have hzero : (fun x ↦ measureHaarFunc ν A₁ x * measureHaarFunc ν A₂ x) = 0 := by
        ext x; by_cases hx : x ∈ A₂
        · rw [Pi.zero_apply, measureHaarFunc_of_notMem ν hA₁ (Set.disjoint_left.mp hdisj hx),
            zero_mul]
        · rw [Pi.zero_apply, measureHaarFunc_of_notMem ν hA₂ hx, mul_zero]
      rw [hzero, Pi.zero_def, integral_zero]
  obtain ⟨m₁, i₁, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hI
  obtain ⟨m₂, i₂, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp hJ
  rcases le_total m₁ m₂ with hm | hm
  · exact aux hm i₁ i₂ hne
  · simp_rw [mul_comm (measureHaarFunc ν (dyadicAtom m₁ i₁) _)]; exact aux hm i₂ i₁ hne.symm

/-- Squared $L^2(\nu)$-norm formula $\int (h_I^\nu)^2\,d\nu = \nu(I) / (\nu(I^+) \nu(I^-))$. -/
theorem integral_measureHaarFunc_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K) {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    ∫ x, measureHaarFunc ν I x ^ 2 ∂ν =
      ν.real I / (ν.real (leftHalfSet I) * ν.real (rightHalfSet I)) := by
  have hsq : (fun x ↦ measureHaarFunc ν I x ^ 2) =
      fun x ↦ (leftHalfSet I).indicator (fun _ ↦ (ν.real (leftHalfSet I))⁻¹ ^ 2) x +
        (rightHalfSet I).indicator (fun _ ↦ (ν.real (rightHalfSet I))⁻¹ ^ 2) x := by
    ext x
    by_cases hxL : x ∈ leftHalfSet I
    · rw [measureHaarFunc_of_mem_leftHalfSet ν hxL, Set.indicator_of_mem hxL,
        Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet I) hxL),
        add_zero]
    · by_cases hxR : x ∈ rightHalfSet I
      · rw [measureHaarFunc_of_mem_rightHalfSet ν hxR, Set.indicator_of_notMem hxL,
          Set.indicator_of_mem hxR, zero_add, neg_sq]
      · simp [measureHaarFunc_apply, hxL, hxR]
  have hpL := (hν_pos _ (leftHalfSet_mem_dyadicIntervals hI)).ne'
  have hpR := (hν_pos _ (rightHalfSet_mem_dyadicIntervals hI)).ne'
  have hunion : ν.real I = ν.real (leftHalfSet I) + ν.real (rightHalfSet I) := by
    nth_rw 1 [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI]
    exact measureReal_union (disjoint_leftHalfSet_rightHalfSet I) (measurableSet_rightHalfSet I)
  rw [hsq, integral_add ((integrable_const _).indicator (measurableSet_leftHalfSet I))
      ((integrable_const _).indicator (measurableSet_rightHalfSet I)),
    integral_indicator (measurableSet_leftHalfSet I), setIntegral_const, smul_eq_mul,
    integral_indicator (measurableSet_rightHalfSet I), setIntegral_const, smul_eq_mul, hunion]
  field_simp; ring

/-- For every $I \in \mathcal{A}$, $k_I / b$ is a strictly positive scalar multiple $c_I > 0$ of
$h_I^\nu$, where $b = P_w \mathbf{1}_{[0, 1)}$ and
$\nu = \mathrm{weightedConjMeasure}\,N\,\mathcal{A}\,w$. -/
theorem exists_pos_weightedOrthogHaar_div_eq_smul_measureHaarFunc {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI𝒜 : I ∈ 𝒜) :
    ∃ c > (0 : ℝ),
      (∀ x : ℝ, haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x /
          haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) x =
        c * measureHaarFunc (weightedConjMeasure N 𝒜 w) I x) ∧
      (∀ x : ℝ, haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x =
        c * (haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) x *
          measureHaarFunc (weightedConjMeasure N 𝒜 w) I x)) := by
  have hI : I ∈ dyadicIntervalsUpTo N := h𝒜 hI𝒜
  have hIdyad : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N hI
  let b := weightedHaarProj N 𝒜 w constOneLp
  let ν := weightedConjMeasure N 𝒜 w
  obtain ⟨tL, htL, hL⟩ := exists_pos_haarLevelRep_eq_mul_weightedTreeFunc h𝒜 hw_mem hw_pos
    (leftHalfSet_mem_dyadicIntervalsUpTo hI)
  obtain ⟨tR, htR, hR⟩ := exists_pos_haarLevelRep_eq_mul_weightedTreeFunc h𝒜 hw_mem hw_pos
    (rightHalfSet_mem_dyadicIntervalsUpTo hI)
  have hquot : ∀ x : ℝ, haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x / haarLevelRep N b x =
      (leftHalfSet I).indicator (fun _ ↦ tL⁻¹) x -
        (rightHalfSet I).indicator (fun _ ↦ tR⁻¹) x := fun x ↦ by
    by_cases hxI : x ∈ I
    · have hxI' : x ∈ leftHalfSet I ∪ rightHalfSet I := by
        rwa [leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad]
      rcases hxI' with hxL | hxR
      · have hxnotR := Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet I) hxL
        have hbL_pos := haarLevelRep_weightedTreeFunc_pos h𝒜 hw_mem hw_pos
          (leftHalfSet_mem_dyadicIntervalsUpTo hI) x hxL
        rw [weightedOrthogHaar_eq_sub_weightedTreeFunc h𝒜 hw_mem hw_pos hI, haarLevelRep_sub,
          Pi.sub_apply, haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
            (rightHalfSet_mem_dyadicIntervalsUpTo hI) hxnotR, sub_zero,
          hL x hxL, Set.indicator_of_mem hxL, Set.indicator_of_notMem hxnotR, sub_zero]
        have hbL_ne := hbL_pos.ne'; have htL_ne := htL.ne'; field_simp
      · have hxnotL := Set.disjoint_right.mp (disjoint_leftHalfSet_rightHalfSet I) hxR
        have hbR_pos := haarLevelRep_weightedTreeFunc_pos h𝒜 hw_mem hw_pos
          (rightHalfSet_mem_dyadicIntervalsUpTo hI) x hxR
        rw [weightedOrthogHaar_eq_sub_weightedTreeFunc h𝒜 hw_mem hw_pos hI, haarLevelRep_sub,
          Pi.sub_apply, haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
            (leftHalfSet_mem_dyadicIntervalsUpTo hI) hxnotL, zero_sub,
          hR x hxR, Set.indicator_of_notMem hxnotL, Set.indicator_of_mem hxR, zero_sub]
        have hbR_ne := hbR_pos.ne'; have htR_ne := htR.ne'; field_simp
    · have hxnot := (not_or.mp
        (mt (fun h ↦ leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad ▸ h) hxI))
      rw [haarLevelRep_weightedOrthogHaar_of_notMem h𝒜 hw_mem hw_pos hI hxI, zero_div,
        Set.indicator_of_notMem hxnot.1, Set.indicator_of_notMem hxnot.2, sub_self]
  have hint_zero : ∫ x, (haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x / haarLevelRep N b x) ∂ν =
      0 := by
    rw [integral_weightedConjMeasure 𝒜 hw_mem hw_pos]
    have hae : (fun x ↦ (haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x / haarLevelRep N b x) *
        (haarLevelRep N b x ^ 2 / haarLevelRep N w x)) =ᵐ[unitIntervalMeasure]
        fun x ↦ haarLevelRep N b x * haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x /
          haarLevelRep N w x := by
      filter_upwards [ae_mem_unitIntervalIco] with x hx
      have hb_ne := (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos x hx).ne'
      dsimp [b]; field_simp
    rw [integral_congr_ae hae, ← weightedHaarInner_def]
    exact weightedHaarInner_weightedHaarProj_eq_zero h𝒜 hw_mem hw_pos
      (constOneLp_mem_haarLevelSubspace N)
      (weightedOrthogHaar_mem_haarSpan (h𝒜.trans (dyadicIntervalsUpTo_subset_dyadicIntervals N))
        w hI𝒜)
  have hrel : tL⁻¹ * ν.real (leftHalfSet I) = tR⁻¹ * ν.real (rightHalfSet I) := by
    simp_rw [hquot] at hint_zero
    rw [integral_sub ((integrable_const _).indicator (measurableSet_leftHalfSet I))
        ((integrable_const _).indicator (measurableSet_rightHalfSet I)),
      integral_indicator (measurableSet_leftHalfSet I), setIntegral_const, smul_eq_mul,
      integral_indicator (measurableSet_rightHalfSet I), setIntegral_const, smul_eq_mul,
      sub_eq_zero] at hint_zero
    linarith
  have hνL_pos := weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos
    (leftHalfSet_mem_dyadicIntervals hIdyad)
  have hνR_pos := weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos
    (rightHalfSet_mem_dyadicIntervals hIdyad)
  let c := tL⁻¹ * ν.real (leftHalfSet I)
  have hcL : tL⁻¹ = c * (ν.real (leftHalfSet I))⁻¹ := by
    dsimp [c]; rw [mul_assoc, mul_inv_cancel₀ hνL_pos.ne', mul_one]
  have hcR : tR⁻¹ = c * (ν.real (rightHalfSet I))⁻¹ := by
    dsimp [c]; rw [hrel, mul_assoc, mul_inv_cancel₀ hνR_pos.ne', mul_one]
  have hdiv_fn : ∀ x : ℝ, haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x / haarLevelRep N b x =
      c * measureHaarFunc ν I x := fun x ↦ by
    rw [hquot x, measureHaarFunc_apply]
    by_cases hxL : x ∈ leftHalfSet I
    · simp [hxL, Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet I) hxL, hcL]
    · by_cases hxR : x ∈ rightHalfSet I
      · simp [hxL, hxR, hcR]
      · simp [hxL, hxR]
  refine ⟨c, mul_pos (inv_pos.mpr htL) hνL_pos, hdiv_fn, fun x ↦ ?_⟩
  by_cases hxI : x ∈ I
  · have hb_ne := (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos x
      (subset_unitIntervalIco_of_mem_dyadicIntervals hIdyad hxI)).ne'
    calc
      haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x
        = (haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x / haarLevelRep N b x) *
            haarLevelRep N b x := (div_mul_cancel₀ _ hb_ne).symm
      _ = c * (haarLevelRep N b x * measureHaarFunc ν I x) := by rw [hdiv_fn x]; ring
  · rw [haarLevelRep_weightedOrthogHaar_of_notMem h𝒜 hw_mem hw_pos hI hxI,
      measureHaarFunc_of_notMem ν hIdyad hxI, mul_zero, mul_zero]

/-! ### 2. Predictable $\{0, 1\}$-Multiplier and Conjugation $P_w f = b \, T_\nu(f / b)$ -/

/-- The predictable $\{0, 1\}$-valued multiplier process eliminating dyadic intervals in
$\mathcal{A}$: vanishes at $0$, and at time $k + 1$ equals $\mathbf{1}_{I \notin \mathcal{A}}$ on
each level-$k$ atom $I$. -/
noncomputable def haarElimMultiplier (𝒜 : Set (Set ℝ)) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => ∑ j : Fin (2 ^ k),
      (dyadicAtom k j).indicator (fun _ ↦ 1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) x

/-- Definitional equation for `haarElimMultiplier`. -/
theorem haarElimMultiplier_def (𝒜 : Set (Set ℝ)) (n : ℕ) (x : ℝ) :
    haarElimMultiplier 𝒜 n x =
      match n with
      | 0 => 0
      | k + 1 => ∑ j : Fin (2 ^ k), (dyadicAtom k j).indicator
          (fun _ ↦ 1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) x := by
  cases n <;> rfl

@[simp, grind =] theorem haarElimMultiplier_zero (𝒜 : Set (Set ℝ)) (x : ℝ) :
    haarElimMultiplier 𝒜 0 x = 0 := by rfl

@[simp, grind =] theorem haarElimMultiplier_succ (𝒜 : Set (Set ℝ)) (k : ℕ) (x : ℝ) :
    haarElimMultiplier 𝒜 (k + 1) x = ∑ j : Fin (2 ^ k), (dyadicAtom k j).indicator
      (fun _ ↦ 1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) x := by rfl

/-- Evaluation of `haarElimMultiplier 𝒜 (k + 1)` on `dyadicAtom k j`. -/
theorem haarElimMultiplier_succ_of_mem_dyadicAtom (𝒜 : Set (Set ℝ)) {k : ℕ}
    {j : Fin (2 ^ k)} {x : ℝ} (hx : x ∈ dyadicAtom k j) :
    haarElimMultiplier 𝒜 (k + 1) x = 1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j) := by
  rw [haarElimMultiplier_succ, Finset.sum_eq_single j
    (fun i _ hij ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hx) _)
    (fun h ↦ (h (Finset.mem_univ j)).elim), Set.indicator_of_mem hx]

/-- Each shifted multiplier `haarElimMultiplier 𝒜 (k + 1)` is `dyadicFiltration k`-strongly
measurable. -/
theorem stronglyMeasurable_haarElimMultiplier_succ (𝒜 : Set (Set ℝ)) (k : ℕ) :
    StronglyMeasurable[dyadicFiltration k] (haarElimMultiplier 𝒜 (k + 1)) := by
  have hfn : haarElimMultiplier 𝒜 (k + 1) = ∑ j ∈ (Finset.univ : Finset (Fin (2 ^ k))),
      (dyadicAtom k j).indicator (fun _ ↦ 1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) := by
    ext x; simp [haarElimMultiplier_succ]
  rw [hfn]
  exact Finset.stronglyMeasurable_sum _ fun j _ ↦
    stronglyMeasurable_const.indicator (measurableSet_dyadicFiltration_dyadicAtom k j)

/-- `haarElimMultiplier 𝒜` is strongly predictable with respect to `dyadicFiltration`. -/
theorem isStronglyPredictable_haarElimMultiplier (𝒜 : Set (Set ℝ)) :
    IsStronglyPredictable dyadicFiltration (haarElimMultiplier 𝒜) :=
  IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_zero
    (stronglyMeasurable_haarElimMultiplier_succ 𝒜)

/-- Every value of `haarElimMultiplier 𝒜` lies in $\{0, 1\}$. -/
theorem haarElimMultiplier_eq_zero_or_one (𝒜 : Set (Set ℝ)) (n : ℕ) (x : ℝ) :
    haarElimMultiplier 𝒜 n x = 0 ∨ haarElimMultiplier 𝒜 n x = 1 := by
  cases n with
  | zero => exact Or.inl (haarElimMultiplier_zero 𝒜 x)
  | succ k =>
    by_cases hx : x ∈ unitIntervalIco
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom k ▸ hx)
      rw [haarElimMultiplier_succ_of_mem_dyadicAtom 𝒜 hj]
      by_cases hA : dyadicAtom k j ∈ 𝒜 <;> simp [hA]
    · left; rw [haarElimMultiplier_succ]
      exact Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (fun hj ↦ hx (dyadicAtom_subset_unitIntervalIco k j hj)) _

/-- Pointwise nonnegativity of `haarElimMultiplier 𝒜`. -/
theorem haarElimMultiplier_nonneg (𝒜 : Set (Set ℝ)) (n : ℕ) (x : ℝ) :
    0 ≤ haarElimMultiplier 𝒜 n x := by
  rcases haarElimMultiplier_eq_zero_or_one 𝒜 n x with h | h <;> rw [h]; norm_num

/-- Pointwise upper bound `haarElimMultiplier 𝒜 n x ≤ 1`. -/
theorem haarElimMultiplier_le_one (𝒜 : Set (Set ℝ)) (n : ℕ) (x : ℝ) :
    haarElimMultiplier 𝒜 n x ≤ 1 := by
  rcases haarElimMultiplier_eq_zero_or_one 𝒜 n x with h | h <;> rw [h]; norm_num

/-- Pointwise absolute-value bound `|haarElimMultiplier 𝒜 n x| ≤ 1`. -/
theorem abs_haarElimMultiplier_le_one (𝒜 : Set (Set ℝ)) (n : ℕ) (x : ℝ) :
    |haarElimMultiplier 𝒜 n x| ≤ 1 := by
  rw [abs_of_nonneg (haarElimMultiplier_nonneg 𝒜 n x)]; exact haarElimMultiplier_le_one 𝒜 n x

private noncomputable def dyadicCondStep (ν : Measure ℝ) (g : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ k), (dyadicAtom k j).indicator
    (fun _ ↦ (ν.real (dyadicAtom k j))⁻¹ * ∫ t in dyadicAtom k j, g t ∂ν) x

private lemma dyadicCondStep_of_mem {ν : Measure ℝ} {g : ℝ → ℝ} {k : ℕ} {j : Fin (2 ^ k)}
    {x : ℝ} (hx : x ∈ dyadicAtom k j) :
    dyadicCondStep ν g k x = (ν.real (dyadicAtom k j))⁻¹ * ∫ t in dyadicAtom k j, g t ∂ν := by
  rw [dyadicCondStep, Finset.sum_eq_single j
    (fun i _ hij ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hx) _)
    (fun h ↦ (h (Finset.mem_univ j)).elim), Set.indicator_of_mem hx]

private lemma dyadicCondStep_of_notMem (ν : Measure ℝ) (g : ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∉ unitIntervalIco) : dyadicCondStep ν g k x = 0 :=
  Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (fun hj ↦ hx (dyadicAtom_subset_unitIntervalIco k j hj)) _

private noncomputable def measureHaarCoeff (ν : Measure ℝ) (g : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  (∫ t, g t * measureHaarFunc ν I t ∂ν) / (∫ t, measureHaarFunc ν I t ^ 2 ∂ν)

private lemma integral_mul_measureHaarFunc {ν : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g ν)
    (I : Set ℝ) :
    ∫ t, g t * measureHaarFunc ν I t ∂ν =
      (ν.real (leftHalfSet I))⁻¹ * (∫ t in leftHalfSet I, g t ∂ν) -
        (ν.real (rightHalfSet I))⁻¹ * (∫ t in rightHalfSet I, g t ∂ν) := by
  have hfn : (fun t ↦ g t * measureHaarFunc ν I t) =
      (leftHalfSet I).indicator (fun t ↦ (ν.real (leftHalfSet I))⁻¹ * g t) -
        (rightHalfSet I).indicator (fun t ↦ (ν.real (rightHalfSet I))⁻¹ * g t) := by
    ext t; simp only [measureHaarFunc_apply, Pi.sub_apply]
    by_cases hL : t ∈ leftHalfSet I <;> by_cases hR : t ∈ rightHalfSet I <;> simp [hL, hR] <;> ring
  rw [hfn, Pi.sub_def,
    integral_sub ((hg.const_mul _).indicator (measurableSet_leftHalfSet I))
      ((hg.const_mul _).indicator (measurableSet_rightHalfSet I)),
    integral_indicator (measurableSet_leftHalfSet I), integral_const_mul,
    integral_indicator (measurableSet_rightHalfSet I), integral_const_mul]

private lemma dyadicCondStep_sub {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K) {g : ℝ → ℝ} (hg : Integrable g ν)
    (k : ℕ) (x : ℝ) :
    dyadicCondStep ν g (k + 1) x - dyadicCondStep ν g k x =
      ∑ j : Fin (2 ^ k),
        measureHaarCoeff ν g (dyadicAtom k j) * measureHaarFunc ν (dyadicAtom k j) x := by
  by_cases hx : x ∈ unitIntervalIco
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom k ▸ hx)
    let I := dyadicAtom k j
    have hIdyad : I ∈ dyadicIntervals := dyadicAtom_mem_dyadicIntervals k j
    rw [Finset.sum_eq_single j
      (fun i _ hij ↦ by
        rw [measureHaarFunc_of_notMem ν (dyadicAtom_mem_dyadicIntervals k i)
          (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hj), mul_zero])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    have hcoeff : measureHaarCoeff ν g I =
        ((ν.real (leftHalfSet I))⁻¹ * (∫ t in leftHalfSet I, g t ∂ν) -
          (ν.real (rightHalfSet I))⁻¹ * (∫ t in rightHalfSet I, g t ∂ν)) *
          (ν.real (leftHalfSet I) * ν.real (rightHalfSet I)) / ν.real I := by
      rw [measureHaarCoeff, integral_mul_measureHaarFunc hg I,
        integral_measureHaarFunc_sq hν_pos hIdyad, div_div_eq_mul_div]
    have hmeas_add : ν.real I = ν.real (leftHalfSet I) + ν.real (rightHalfSet I) := by
      nth_rw 1 [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad]
      exact measureReal_union (disjoint_leftHalfSet_rightHalfSet I) (measurableSet_rightHalfSet I)
    have hint_add : ∫ t in I, g t ∂ν =
        (∫ t in leftHalfSet I, g t ∂ν) + ∫ t in rightHalfSet I, g t ∂ν := by
      nth_rw 1 [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad]
      exact setIntegral_union (disjoint_leftHalfSet_rightHalfSet I) (measurableSet_rightHalfSet I)
        hg.integrableOn hg.integrableOn
    have hpL := (hν_pos _ (leftHalfSet_mem_dyadicIntervals hIdyad)).ne'
    have hpR := (hν_pos _ (rightHalfSet_mem_dyadicIntervals hIdyad)).ne'
    have hpI := (hν_pos _ hIdyad).ne'
    have hj' : x ∈ leftHalfSet I ∪ rightHalfSet I := by
      rw [leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad]; exact hj
    rcases hj' with hxL | hxR
    · have hxL' : x ∈ dyadicAtom (k + 1)
          ⟨2 * j.val, by have := j.isLt; rw [pow_succ]; omega⟩ := by rwa [← leftHalfSet_dyadicAtom]
      rw [dyadicCondStep_of_mem hxL', ← leftHalfSet_dyadicAtom, dyadicCondStep_of_mem hj]
      change (ν.real (leftHalfSet I))⁻¹ * (∫ t in leftHalfSet I, g t ∂ν) -
          (ν.real I)⁻¹ * (∫ t in I, g t ∂ν) = measureHaarCoeff ν g I * measureHaarFunc ν I x
      rw [measureHaarFunc_of_mem_leftHalfSet ν hxL, hcoeff, hint_add, hmeas_add]
      rw [hmeas_add] at hpI; field_simp; ring
    · have hxR' : x ∈ dyadicAtom (k + 1)
          ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ]; omega⟩ := by
        rwa [← rightHalfSet_dyadicAtom]
      rw [dyadicCondStep_of_mem hxR', ← rightHalfSet_dyadicAtom, dyadicCondStep_of_mem hj]
      change (ν.real (rightHalfSet I))⁻¹ * (∫ t in rightHalfSet I, g t ∂ν) -
          (ν.real I)⁻¹ * (∫ t in I, g t ∂ν) = measureHaarCoeff ν g I * measureHaarFunc ν I x
      rw [measureHaarFunc_of_mem_rightHalfSet ν hxR, hcoeff, hint_add, hmeas_add]
      rw [hmeas_add] at hpI; field_simp; ring
  · rw [dyadicCondStep_of_notMem ν g (k + 1) hx, dyadicCondStep_of_notMem ν g k hx, sub_self]; symm
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [measureHaarFunc_of_notMem ν (dyadicAtom_mem_dyadicIntervals k j)
        (fun hj ↦ hx (dyadicAtom_subset_unitIntervalIco k j hj)), mul_zero]

private lemma elim_mul_dyadicCondStep_sub {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K) {g : ℝ → ℝ} (hg : Integrable g ν)
    (𝒜 : Set (Set ℝ)) (k : ℕ) (x : ℝ) :
    haarElimMultiplier 𝒜 (k + 1) x * (dyadicCondStep ν g (k + 1) x - dyadicCondStep ν g k x) =
      ∑ j : Fin (2 ^ k), (1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) *
        measureHaarCoeff ν g (dyadicAtom k j) * measureHaarFunc ν (dyadicAtom k j) x := by
  rw [dyadicCondStep_sub hν_pos hg k x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x ∈ dyadicAtom k j
  · rw [haarElimMultiplier_succ_of_mem_dyadicAtom 𝒜 hj]; ring
  · rw [measureHaarFunc_of_notMem ν (dyadicAtom_mem_dyadicIntervals k j) hj]; ring

private lemma stepQuotient_bounded {N : ℕ} {𝒜 : Set (Set ℝ)} {w : Lp ℝ 1 unitIntervalMeasure}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) (f : Lp ℝ 1 unitIntervalMeasure) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ,
      |haarLevelRep N f t / haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t| ≤ C := by
  obtain ⟨Mf, hMf0, hMf⟩ := exists_abs_haarLevelRep_le N f
  obtain ⟨mb, _, hmb_pos, hmb⟩ := exists_pos_bounds_haarLevelRep
    (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos)
  refine ⟨Mf / mb, div_nonneg hMf0 hmb_pos.le, fun t ↦ ?_⟩
  by_cases ht : t ∈ unitIntervalIco
  · have hb_pos := lt_of_lt_of_le hmb_pos (hmb t ht).1
    rw [abs_div, abs_of_pos hb_pos]
    exact (div_le_div_of_nonneg_right (hMf t) hb_pos.le).trans
      (div_le_div_of_nonneg_left hMf0 hmb_pos (hmb t ht).1)
  · rw [haarLevelRep_of_notMem_unitIntervalIco N f ht, zero_div, abs_zero]
    exact div_nonneg hMf0 hmb_pos.le

private lemma integral_dyadicCondStep_martingaleTransform_mul_measureHaarFunc_eq_zero
    {N : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K)
    {g : ℝ → ℝ} (hg_int : Integrable g ν) {K : Set ℝ} (hK𝒜 : K ∈ 𝒜) :
    ∫ x, (dyadicCondStep ν g 0 x +
        martingaleTransform (haarElimMultiplier 𝒜) (dyadicCondStep ν g) (N + 1) x) *
      measureHaarFunc ν K x ∂ν = 0 := by
  let Tstep : ℝ → ℝ := fun x ↦ dyadicCondStep ν g 0 x +
    martingaleTransform (haarElimMultiplier 𝒜) (dyadicCondStep ν g) (N + 1) x
  have hTstep_expand : ∀ x : ℝ, Tstep x = dyadicCondStep ν g 0 x +
      ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (2 ^ k),
        (1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) *
          measureHaarCoeff ν g (dyadicAtom k j) * measureHaarFunc ν (dyadicAtom k j) x := by
    intro x; dsimp [Tstep]; rw [martingaleTransform_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, elim_mul_dyadicCondStep_sub hν_pos hg_int 𝒜 k x]
  have hKdyad : K ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 hK𝒜)
  have h0_fn : (fun x ↦ dyadicCondStep ν g 0 x * measureHaarFunc ν K x) =
      fun x ↦ ((ν.real unitIntervalIco)⁻¹ * ∫ t in unitIntervalIco, g t ∂ν) *
        measureHaarFunc ν K x := by
    ext x; by_cases hx : x ∈ unitIntervalIco
    · have hx0 : x ∈ dyadicAtom 0 0 := by rwa [dyadicAtom_zero]
      rw [dyadicCondStep_of_mem hx0, dyadicAtom_zero]
    · rw [dyadicCondStep_of_notMem ν g 0 hx, zero_mul,
        measureHaarFunc_of_notMem ν hKdyad
          (fun hxK ↦ hx (subset_unitIntervalIco_of_mem_dyadicIntervals hKdyad hxK)), mul_zero]
  have h0_int : Integrable (fun x ↦ dyadicCondStep ν g 0 x * measureHaarFunc ν K x) ν := by
    rw [h0_fn]; exact (integrable_measureHaarFunc ν K).const_mul _
  have h0_eq : ∫ x, dyadicCondStep ν g 0 x * measureHaarFunc ν K x ∂ν = 0 := by
    rw [h0_fn, integral_const_mul, integral_measureHaarFunc_eq_zero hν_pos hKdyad, mul_zero]
  have hsum_fn : ∀ x : ℝ, Tstep x * measureHaarFunc ν K x =
      dyadicCondStep ν g 0 x * measureHaarFunc ν K x +
        ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (2 ^ k),
          ((1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) *
            measureHaarCoeff ν g (dyadicAtom k j)) *
              (measureHaarFunc ν (dyadicAtom k j) x * measureHaarFunc ν K x) := fun x ↦ by
    rw [hTstep_expand x, add_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpair_int : ∀ (k : ℕ) (j : Fin (2 ^ k)),
      Integrable (fun x ↦ measureHaarFunc ν (dyadicAtom k j) x * measureHaarFunc ν K x) ν := by
    intro k j
    let C₁ := max |(ν.real (leftHalfSet (dyadicAtom k j)))⁻¹|
      |(ν.real (rightHalfSet (dyadicAtom k j)))⁻¹|
    refine ((integrable_measureHaarFunc ν K).abs.const_mul C₁).mono'
      ((measurable_measureHaarFunc ν _).mul (measurable_measureHaarFunc ν K)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hb1 : |measureHaarFunc ν (dyadicAtom k j) x| ≤ C₁ := by
      by_cases hL : x ∈ leftHalfSet (dyadicAtom k j)
      · rw [measureHaarFunc_of_mem_leftHalfSet ν hL]; exact le_max_left _ _
      · by_cases hR : x ∈ rightHalfSet (dyadicAtom k j)
        · rw [measureHaarFunc_of_mem_rightHalfSet ν hR, abs_neg]; exact le_max_right _ _
        · rw [measureHaarFunc_apply, Set.indicator_of_notMem hL, Set.indicator_of_notMem hR,
            sub_self, abs_zero]
          exact le_trans (abs_nonneg _) (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
  change ∫ x, Tstep x * measureHaarFunc ν K x ∂ν = 0
  simp_rw [hsum_fn]
  rw [integral_add h0_int
    (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      (hpair_int k j).const_mul _), h0_eq, zero_add,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      (hpair_int k j).const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hpair_int k j).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul]
  by_cases hEq : dyadicAtom k j = K
  · rw [hEq, Set.indicator_of_mem hK𝒜, Pi.one_apply, sub_self, zero_mul, zero_mul]
  · rw [integral_measureHaarFunc_mul_eq_zero_of_ne hν_pos
      (dyadicAtom_mem_dyadicIntervals k j) hKdyad hEq, mul_zero]

/-- Pointwise step-function conjugation identity on $\mathbb{R}$, hence almost everywhere under
`unitIntervalMeasure`: for every $f \in L_1^N$ and $g = (\mathrm{haarLevelRep}\,N\,f) / b$,
`haarLevelRep N (P_w f)` agrees almost everywhere with
$b \cdot (\mathbb{E}_\nu[g \mid \mathcal{F}_0] +
(a \bullet \mathbb{E}_\nu[g \mid \mathcal{F}_\bullet])_{N+1})$. -/
theorem haarLevelRep_weightedHaarProj_ae_eq_martingaleTransform {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w f : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    let ν := weightedConjMeasure N 𝒜 w
    let g := fun t ↦ haarLevelRep N f t / bRep t
    haarLevelRep N (weightedHaarProj N 𝒜 w f) =ᵐ[unitIntervalMeasure] fun x ↦ bRep x *
      (ν[g | dyadicFiltration 0] x +
        martingaleTransform (haarElimMultiplier 𝒜)
          (fun k ↦ ν[g | dyadicFiltration k]) (N + 1) x) := by
  intro bRep ν g
  have hν_pos : ∀ K ∈ dyadicIntervals, 0 < ν.real K := fun K hK ↦
    weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos hK
  obtain ⟨Cg, _, hCg⟩ := stepQuotient_bounded h𝒜 hw_mem hw_pos f
  have hg_int : Integrable g ν :=
    (MemLp.of_bound
      ((measurable_haarLevelRep N f).div (measurable_haarLevelRep N _)).aestronglyMeasurable
      Cg (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hCg t) (p := 1)).integrable le_rfl
  let Tstep : ℝ → ℝ := fun x ↦ dyadicCondStep ν g 0 x +
    martingaleTransform (haarElimMultiplier 𝒜) (dyadicCondStep ν g) (N + 1) x
  have hTstep_expand : ∀ x : ℝ, Tstep x = dyadicCondStep ν g 0 x +
      ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (2 ^ k),
        (1 - 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j)) *
          measureHaarCoeff ν g (dyadicAtom k j) * measureHaarFunc ν (dyadicAtom k j) x := by
    intro x; dsimp [Tstep]; rw [martingaleTransform_def]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, elim_mul_dyadicCondStep_sub hν_pos hg_int 𝒜 k x]
  have hg_top : ∀ x : ℝ, dyadicCondStep ν g (N + 1) x = g x := fun x ↦ by
    by_cases hx : x ∈ unitIntervalIco
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ hx)
      have hcongr : EqOn g (fun _ ↦ g x) (dyadicAtom (N + 1) j) := fun y hy ↦ by
        dsimp [g, bRep]
        rw [haarLevelRep_of_mem_dyadicAtom N f hy, haarLevelRep_of_mem_dyadicAtom N f hj,
          haarLevelRep_of_mem_dyadicAtom N _ hy, haarLevelRep_of_mem_dyadicAtom N _ hj]
      rw [dyadicCondStep_of_mem hj,
        setIntegral_congr_fun (measurableSet_dyadicAtom (N + 1) j) hcongr,
        setIntegral_const, smul_eq_mul,
        inv_mul_cancel_left₀ (hν_pos _ (dyadicAtom_mem_dyadicIntervals (N + 1) j)).ne']
    · dsimp [g]; rw [dyadicCondStep_of_notMem ν g (N + 1) hx,
        haarLevelRep_of_notMem_unitIntervalIco N f hx, zero_div]
  have hdiff : ∀ x : ℝ, g x - Tstep x =
      ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (2 ^ k),
        𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j) *
          measureHaarCoeff ν g (dyadicAtom k j) * measureHaarFunc ν (dyadicAtom k j) x := fun x ↦ by
    have htele := (Finset.sum_range_sub (fun k ↦ dyadicCondStep ν g k x) (N + 1)).symm
    rw [← hg_top x, hTstep_expand x, sub_add_eq_sub_sub, htele, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dyadicCondStep_sub hν_pos hg_int k x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_mem : ∀ (k : ℕ) (j : Fin (2 ^ k)), ∃ u ∈ haarSpan 𝒜, ∀ x : ℝ,
      haarLevelRep N u x = 𝒜.indicator (1 : Set ℝ → ℝ) (dyadicAtom k j) *
        measureHaarCoeff ν g (dyadicAtom k j) *
          (bRep x * measureHaarFunc ν (dyadicAtom k j) x) := by
    intro k j; by_cases hA : dyadicAtom k j ∈ 𝒜
    · obtain ⟨c, hc_pos, _, hmul⟩ :=
        exists_pos_weightedOrthogHaar_div_eq_smul_measureHaarFunc h𝒜 hw_mem hw_pos hA
      let r := measureHaarCoeff ν g (dyadicAtom k j) * c⁻¹
      refine ⟨r • weightedOrthogHaar N 𝒜 w (dyadicAtom k j),
        (haarSpan 𝒜).smul_mem r (weightedOrthogHaar_mem_haarSpan
          (h𝒜.trans (dyadicIntervalsUpTo_subset_dyadicIntervals N)) w hA), fun x ↦ ?_⟩
      rw [Set.indicator_of_mem hA, Pi.one_apply, one_mul, haarLevelRep_smul, Pi.smul_apply,
        smul_eq_mul, hmul x]
      dsimp [r, bRep, ν]; have hc_ne := hc_pos.ne'; field_simp
    · exact ⟨0, (haarSpan 𝒜).zero_mem, fun x ↦ by
        rw [Set.indicator_of_notMem hA, zero_mul, zero_mul, haarLevelRep_zero, Pi.zero_apply]⟩
  choose uFn huFn_mem huFn_rep using hterm_mem
  let y : Lp ℝ 1 unitIntervalMeasure := ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (2 ^ k), uFn k j
  have hy_rep : ∀ x : ℝ, haarLevelRep N y x = bRep x * (g x - Tstep x) := fun x ↦ by
    dsimp [y]; rw [haarLevelRep_sum, Finset.sum_apply, hdiff x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [haarLevelRep_sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [huFn_rep k j x]; ring
  let z : Lp ℝ 1 unitIntervalMeasure := f - y
  have hz_rep : ∀ x : ℝ, haarLevelRep N z x = bRep x * Tstep x := fun x ↦ by
    dsimp [z]; rw [haarLevelRep_sub, Pi.sub_apply, hy_rep x]
    have hbg : bRep x * g x = haarLevelRep N f x := by
      dsimp [g, bRep]; by_cases hx : x ∈ unitIntervalIco
      · exact mul_div_cancel₀ _
          (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos x hx).ne'
      · rw [haarLevelRep_of_notMem_unitIntervalIco N f hx,
          haarLevelRep_of_notMem_unitIntervalIco N _ hx, zero_mul]
    linarith
  have hz_ortho_k : ∀ K ∈ 𝒜, weightedHaarInner N w z (weightedOrthogHaar N 𝒜 w K) = 0 := by
    intro K hK𝒜
    obtain ⟨c, _, _, hmul⟩ :=
      exists_pos_weightedOrthogHaar_div_eq_smul_measureHaarFunc h𝒜 hw_mem hw_pos hK𝒜
    rw [weightedHaarInner_def]
    have hfn : (fun t ↦ haarLevelRep N z t * haarLevelRep N (weightedOrthogHaar N 𝒜 w K) t /
        haarLevelRep N w t) =
        fun t ↦ c * ((Tstep t * measureHaarFunc ν K t) * (bRep t ^ 2 / haarLevelRep N w t)) := by
      ext t; rw [hz_rep t, hmul t]; dsimp [bRep]; ring
    rw [hfn, integral_const_mul, ← integral_weightedConjMeasure 𝒜 hw_mem hw_pos,
      integral_dyadicCondStep_martingaleTransform_mul_measureHaarFunc_eq_zero
        h𝒜 hν_pos hg_int hK𝒜, mul_zero]
  have hz_ortho : ∀ u ∈ haarSpan 𝒜, weightedHaarInner N w z u = 0 := by
    rw [← span_weightedOrthogHaar_eq_haarSpan h𝒜 w]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hv => obtain ⟨K, hK𝒜, rfl⟩ := hv; exact hz_ortho_k K hK𝒜
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [weightedHaarInner_add_right, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [weightedHaarInner_smul_right, ih, mul_zero]
  have hz_eq : weightedHaarProj N 𝒜 w f = z := by
    refine eq_weightedHaarProj_of_sub_mem_of_inner_eq_zero h𝒜 hw_mem hw_pos hf ?_ hz_ortho
    have hsub : z - f = -y := by dsimp [z]; abel
    rw [hsub]; exact (haarSpan 𝒜).neg_mem
      (Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun j _ ↦ huFn_mem k j)
  have hcond_ae : ∀ k : ℕ,
      dyadicCondStep ν g k =ᵐ[unitIntervalMeasure] ν[g | dyadicFiltration k] :=
    fun k ↦ (ae_weightedConjMeasure_iff h𝒜 hw_mem hw_pos).mp
      (condExp_dyadicFiltration_ae_eq
        (weightedConjMeasure_compl_unitIntervalIco N 𝒜 w) hg_int k).symm
  filter_upwards [ae_all_iff.mpr hcond_ae] with x hx
  rw [hz_eq, hz_rep x]; dsimp [Tstep]; rw [hx 0, martingaleTransform_def, martingaleTransform_def]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hx (k + 1), hx k]; rfl

/-- Almost-everywhere conjugation identity $P_w f = b \, T_\nu(f / b)$ directly on the $L_1([0, 1))$
function class `weightedHaarProj N 𝒜 w f`. -/
theorem coeFn_weightedHaarProj_ae_eq_martingaleTransform {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w f : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    let ν := weightedConjMeasure N 𝒜 w
    let g := fun t ↦ haarLevelRep N f t / bRep t
    (weightedHaarProj N 𝒜 w f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x ↦ bRep x *
      (ν[g | dyadicFiltration 0] x +
        martingaleTransform (haarElimMultiplier 𝒜)
          (fun k ↦ ν[g | dyadicFiltration k]) (N + 1) x) :=
  (haarLevelRep_ae_eq (weightedHaarProj_mem_haarLevelSubspace hf)).symm.trans
    (haarLevelRep_weightedHaarProj_ae_eq_martingaleTransform h𝒜 hw_mem hw_pos hf)

/-! ### 3. Probability Normalization and Change-of-Measure Integral Identities -/

/-- The normalized probability measure $\mathbb{P} = \nu([0, 1))^{-1} \nu$ associated with
`weightedConjMeasure N 𝒜 w`. -/
noncomputable def weightedConjProbMeasure (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) : Measure ℝ :=
  (weightedConjMeasure N 𝒜 w Set.univ)⁻¹ • weightedConjMeasure N 𝒜 w

/-- Definitional equation for `weightedConjProbMeasure`. -/
theorem weightedConjProbMeasure_def (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) :
    weightedConjProbMeasure N 𝒜 w =
      (weightedConjMeasure N 𝒜 w Set.univ)⁻¹ • weightedConjMeasure N 𝒜 w := by rfl

/-- When $\mathcal{A} \subseteq \mathcal{D}_N$ and $w \in L_1^N$ is almost everywhere strictly
positive, `weightedConjProbMeasure N 𝒜 w` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_weightedConjProbMeasure {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) :
    IsProbabilityMeasure (weightedConjProbMeasure N 𝒜 w) := by
  refine ⟨?_⟩
  rw [weightedConjProbMeasure_def, smul_apply, smul_eq_mul]
  have hpos := weightedConjMeasure_real_univ_pos h𝒜 hw_mem hw_pos
  have hne0 : weightedConjMeasure N 𝒜 w Set.univ ≠ 0 := by
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  exact ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)

@[simp] theorem weightedConjProbMeasure_compl_unitIntervalIco (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) : weightedConjProbMeasure N 𝒜 w unitIntervalIcoᶜ = 0 := by
  rw [weightedConjProbMeasure_def, smul_apply, weightedConjMeasure_compl_unitIntervalIco, smul_zero]

/-- Integral scaling identity between `weightedConjProbMeasure` and `weightedConjMeasure`. -/
theorem integral_weightedConjProbMeasure (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) (φ : ℝ → ℝ) :
    ∫ t, φ t ∂weightedConjProbMeasure N 𝒜 w =
      ((weightedConjMeasure N 𝒜 w).real Set.univ)⁻¹ * ∫ t, φ t ∂weightedConjMeasure N 𝒜 w := by
  rw [weightedConjProbMeasure_def, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
    smul_eq_mul]

/-- Every dyadic interval $I \in \mathcal{D}$ has strictly positive `weightedConjProbMeasure`. -/
theorem weightedConjProbMeasure_real_pos_of_mem_dyadicIntervals {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervals) : 0 < (weightedConjProbMeasure N 𝒜 w).real I := by
  have := isProbabilityMeasure_weightedConjProbMeasure h𝒜 hw_mem hw_pos
  rw [measureReal_def, weightedConjProbMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  exact mul_pos (inv_pos.mpr (weightedConjMeasure_real_univ_pos h𝒜 hw_mem hw_pos))
    (weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos hI)

/-- Under `weightedConjProbMeasure N 𝒜 w`, every `dyadicFiltration 0`-measurable set has measure
$0$ or $1$. -/
theorem weightedConjProbMeasure_dyadicFiltration_zero_eq_zero_or_one {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {B : Set ℝ} (hB : MeasurableSet[dyadicFiltration 0] B) :
    weightedConjProbMeasure N 𝒜 w B = 0 ∨ weightedConjProbMeasure N 𝒜 w B = 1 := by
  have := isProbabilityMeasure_weightedConjProbMeasure h𝒜 hw_mem hw_pos
  obtain ⟨S, b, rfl⟩ := (measurableSet_dyadicFiltration_iff 0 B).mp hB
  let P := weightedConjProbMeasure N 𝒜 w
  have hcompl : P (if b then unitIntervalIcoᶜ else ∅) = 0 := by cases b <;> simp [P]
  by_cases hS : S.Nonempty
  · right
    have hunion : (⋃ j ∈ S, dyadicAtom 0 j) = unitIntervalIco := by
      refine Subset.antisymm (Set.iUnion₂_subset fun j _ ↦ by rw [dyadicAtom_zero]) ?_
      obtain ⟨j₀, hj₀⟩ := hS
      intro x hx; exact Set.mem_iUnion₂.mpr ⟨j₀, hj₀, by rwa [dyadicAtom_zero]⟩
    have huniv : P unitIntervalIco = 1 := by
      have hu : P (unitIntervalIco ∪ unitIntervalIcoᶜ) = 1 := by
        rw [Set.union_compl_self]; exact measure_univ
      rwa [measure_union disjoint_compl_right measurableSet_unitIntervalIco.compl,
        weightedConjProbMeasure_compl_unitIntervalIco, add_zero] at hu
    rw [hunion]; exact le_antisymm prob_le_one (huniv ▸ measure_mono Set.subset_union_left)
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; simpa using hcompl

/-- Conditional expectations along `dyadicFiltration` coincide almost everywhere for
`weightedConjProbMeasure` and `weightedConjMeasure`. -/
theorem condExp_weightedConjProbMeasure_ae_eq {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {φ : ℝ → ℝ} (hφ : Integrable φ (weightedConjMeasure N 𝒜 w)) (k : ℕ) :
    (weightedConjProbMeasure N 𝒜 w)[φ | dyadicFiltration k] =ᵐ[unitIntervalMeasure]
      (weightedConjMeasure N 𝒜 w)[φ | dyadicFiltration k] := by
  have := isProbabilityMeasure_weightedConjProbMeasure h𝒜 hw_mem hw_pos
  let ν := weightedConjMeasure N 𝒜 w
  let P := weightedConjProbMeasure N 𝒜 w
  have hinv_ne_top : (ν Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by
    have hpos := weightedConjMeasure_real_univ_pos h𝒜 hw_mem hw_pos
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos)
  have hP_int : Integrable φ P := hφ.smul_measure hinv_ne_top
  have hc_pos := weightedConjMeasure_real_univ_pos h𝒜 hw_mem hw_pos
  have hP_ae_iff : ∀ {q : ℝ → Prop}, (∀ᵐ x ∂P, q x) ↔ ∀ᵐ x ∂unitIntervalMeasure, q x := by
    intro q
    have hne0 : (ν Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    dsimp [P, ν] at hne0 ⊢
    rw [weightedConjProbMeasure_def, Measure.ae_ennreal_smul_measure_iff hne0,
      ae_weightedConjMeasure_iff h𝒜 hw_mem hw_pos]
  have haeP := hP_ae_iff.mp
    (condExp_dyadicFiltration_ae_eq (weightedConjProbMeasure_compl_unitIntervalIco N 𝒜 w) hP_int k)
  have haeν := (ae_weightedConjMeasure_iff h𝒜 hw_mem hw_pos).mp
    (condExp_dyadicFiltration_ae_eq (weightedConjMeasure_compl_unitIntervalIco N 𝒜 w) hφ k)
  filter_upwards [haeP, haeν] with x hxP hxν
  rw [hxP, hxν]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x ∈ dyadicAtom k j
  · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]
    have hmeas : (weightedConjProbMeasure N 𝒜 w).real (dyadicAtom k j) =
        (ν.real Set.univ)⁻¹ * ν.real (dyadicAtom k j) := by
      dsimp [ν]
      rw [measureReal_def, weightedConjProbMeasure_def, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hint : ∫ t in dyadicAtom k j, φ t ∂weightedConjProbMeasure N 𝒜 w =
        (ν.real Set.univ)⁻¹ * ∫ t in dyadicAtom k j, φ t ∂ν := by
      dsimp [ν]
      rw [weightedConjProbMeasure_def, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    rw [hmeas, hint]
    have hc_ne : ν.real Set.univ ≠ 0 := hc_pos.ne'
    have hνj_ne : ν.real (dyadicAtom k j) ≠ 0 :=
      (weightedConjMeasure_real_pos_of_mem_dyadicIntervals h𝒜 hw_mem hw_pos
        (dyadicAtom_mem_dyadicIntervals k j)).ne'
    dsimp [ν] at hmeas hint hc_ne hνj_ne ⊢
    field_simp
  · simp [hj]

/-- Every step quotient `haarLevelRep N f / haarLevelRep N (P_w 1)` belongs to $L^p(\mu)$ for any
finite measure $\mu$ on $\mathbb{R}$. -/
theorem memLp_haarLevelRep_div_weightedHaarProj_constOneLp {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (f : Lp ℝ 1 unitIntervalMeasure) (p : ℝ≥0∞) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (fun t ↦ haarLevelRep N f t /
      haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t) p μ := by
  obtain ⟨C, _, hC⟩ := stepQuotient_bounded h𝒜 hw_mem hw_pos f
  exact MemLp.of_bound
    ((measurable_haarLevelRep N f).div (measurable_haarLevelRep N _)).aestronglyMeasurable
    C (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hC t)

/-- The averaged absolute quotient $n^{-1} \sum_i |f_i / b|$ belongs to $L^2(\mu)$ for any finite
measure $\mu$ on $\mathbb{R}$. -/
theorem memLp_avg_abs_haarLevelRep_div {N n : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (f : Fin n → Lp ℝ 1 unitIntervalMeasure) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      |haarLevelRep N (f i) t / haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t|) 2 μ := by
  have hsum : MemLp (fun t ↦ ∑ i : Fin n,
      |haarLevelRep N (f i) t / haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t|) 2 μ := by
    have h0 := memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦
      (memLp_haarLevelRep_div_weightedHaarProj_constOneLp h𝒜 hw_mem hw_pos (f i) 2 μ).abs
    convert h0 using 1; ext t; simp [Finset.sum_apply]
  exact hsum.const_mul (1 / (n : ℝ))

/-- Left-hand-side change-of-measure cancellation under `weightedConjMeasure`:
$\int \bigl(\frac{1}{n} \sum_i |T_\nu(f_i / b)|^{1/2}\bigr)^4\,d\nu =
\int \bigl(\frac{1}{n} \sum_i |P_w f_i|^{1/2}\bigr)^4 \frac{dt}{w}$. -/
theorem integral_weightedConjMeasure_martingaleTransform_rpow_half_pow_four {N n : ℕ}
    {𝒜 : Set (Set ℝ)} {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {f : Fin n → Lp ℝ 1 unitIntervalMeasure} (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    let ν := weightedConjMeasure N 𝒜 w
    let g := fun i t ↦ haarLevelRep N (f i) t / bRep t
    ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n,
      |ν[g i | dyadicFiltration 0] t +
        martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k])
          (N + 1) t| ^ (1 / 2 : ℝ)) ^ 4 ∂ν =
      ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n,
        |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) ^ 4 /
          w t ∂unitIntervalMeasure := by
  intro bRep ν g
  rw [integral_weightedConjMeasure 𝒜 hw_mem hw_pos]
  have hconj : ∀ i : Fin n, (weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun t ↦
      bRep t * (ν[g i | dyadicFiltration 0] t +
        martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k])
          (N + 1) t) := fun i ↦
    coeFn_weightedHaarProj_ae_eq_martingaleTransform h𝒜 hw_mem hw_pos (hf i)
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitIntervalIco, haarLevelRep_ae_eq hw_mem, ae_all_iff.mpr hconj]
    with t ht hwt hPi
  have hb_pos : 0 < bRep t := haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos t ht
  have hb_pow4 : (bRep t ^ (1 / 2 : ℝ)) ^ 4 = bRep t ^ 2 := by
    have hsq : (bRep t ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = bRep t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
    calc (bRep t ^ (1 / 2 : ℝ)) ^ 4 = ((bRep t ^ (1 / 2 : ℝ)) ^ (2 : ℕ)) ^ 2 := by ring
      _ = bRep t ^ 2 := by rw [hsq]
  have hsum_eq : ∑ i : Fin n, |ν[g i | dyadicFiltration 0] t +
      martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k])
        (N + 1) t| ^ (1 / 2 : ℝ) =
      (bRep t ^ (1 / 2 : ℝ))⁻¹ * ∑ i : Fin n,
        |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiv : ν[g i | dyadicFiltration 0] t +
        martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k])
          (N + 1) t = (weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t / bRep t := by
      rw [hPi i]; exact (mul_div_cancel_left₀ _ hb_pos.ne').symm
    rw [hdiv, abs_div, abs_of_pos hb_pos, Real.div_rpow (abs_nonneg _) hb_pos.le, div_eq_inv_mul]
  rw [hsum_eq, hwt]
  let S := (1 / (n : ℝ)) * ∑ i : Fin n, |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)
  have hmul : (1 / (n : ℝ)) * ((bRep t ^ (1 / 2 : ℝ))⁻¹ *
      ∑ i : Fin n, |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) =
      (bRep t ^ (1 / 2 : ℝ))⁻¹ * S := by dsimp [S]; ring
  rw [hmul, mul_pow, inv_pow, hb_pow4]
  have hb_ne : bRep t ≠ 0 := hb_pos.ne'
  dsimp [S, bRep] at hb_ne ⊢
  field_simp

/-- Right-hand-side change-of-measure cancellation under `weightedConjMeasure`:
$\int \bigl(\frac{1}{n} \sum_i |f_i / b|\bigr)^2\,d\nu =
\int \bigl(\frac{1}{n} \sum_i |f_i|\bigr)^2 \frac{dt}{w}$. -/
theorem integral_weightedConjMeasure_avg_abs_sq {N n : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {f : Fin n → Lp ℝ 1 unitIntervalMeasure} (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n, |haarLevelRep N (f i) t / bRep t|) ^ 2
        ∂weightedConjMeasure N 𝒜 w =
      ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n, |(f i : ℝ → ℝ) t|) ^ 2 / w t ∂unitIntervalMeasure := by
  intro bRep
  rw [integral_weightedConjMeasure 𝒜 hw_mem hw_pos]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_unitIntervalIco, haarLevelRep_ae_eq hw_mem,
    ae_all_iff.mpr fun i ↦ haarLevelRep_ae_eq (hf i)] with t ht hwt hfi
  have hb_pos : 0 < bRep t := haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos t ht
  have hsum_eq : ∑ i : Fin n, |haarLevelRep N (f i) t / bRep t| =
      (bRep t)⁻¹ * ∑ i : Fin n, |(f i : ℝ → ℝ) t| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfi i, abs_div, abs_of_pos hb_pos, div_eq_inv_mul]
  rw [hsum_eq, hwt]
  have hb_ne : bRep t ≠ 0 := hb_pos.ne'
  dsimp [bRep] at hb_ne ⊢
  field_simp

/-- Left-hand-side change-of-measure identity under the normalized probability measure
`weightedConjProbMeasure`. -/
theorem integral_weightedConjProbMeasure_martingaleTransform_rpow_half_pow_four {N n : ℕ}
    {𝒜 : Set (Set ℝ)} {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {f : Fin n → Lp ℝ 1 unitIntervalMeasure} (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    let P := weightedConjProbMeasure N 𝒜 w
    let g := fun i t ↦ haarLevelRep N (f i) t / bRep t
    ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n,
      |P[g i | dyadicFiltration 0] t +
        martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ P[g i | dyadicFiltration k])
          (N + 1) t| ^ (1 / 2 : ℝ)) ^ 4 ∂P =
      ((weightedConjMeasure N 𝒜 w).real Set.univ)⁻¹ *
        ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n,
          |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) ^ 4 /
            w t ∂unitIntervalMeasure := by
  intro bRep P g
  let ν := weightedConjMeasure N 𝒜 w
  rw [integral_weightedConjProbMeasure N 𝒜 w,
    ← integral_weightedConjMeasure_martingaleTransform_rpow_half_pow_four h𝒜 hw_mem hw_pos hf]
  congr 1
  have hce : ∀ (i : Fin n) (k : ℕ), P[g i | dyadicFiltration k] =ᵐ[ν] ν[g i | dyadicFiltration k] :=
    fun i k ↦ (ae_weightedConjMeasure_iff h𝒜 hw_mem hw_pos).mpr
      (condExp_weightedConjProbMeasure_ae_eq h𝒜 hw_mem hw_pos
        ((memLp_haarLevelRep_div_weightedHaarProj_constOneLp h𝒜 hw_mem hw_pos (f i) 1 ν).integrable
          le_rfl) k)
  have hae : ∀ᵐ t ∂ν, ∀ (i : Fin n) (k : ℕ),
      P[g i | dyadicFiltration k] t = ν[g i | dyadicFiltration k] t :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hce i k
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 := ht i 0
  have hmt : martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ P[g i | dyadicFiltration k])
      (N + 1) t =
      martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k])
        (N + 1) t := by
    rw [martingaleTransform_def, martingaleTransform_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ht i (k + 1), ht i k]
  change |P[g i | dyadicFiltration 0] t +
      martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ P[g i | dyadicFiltration k]) (N + 1) t| ^
      (1 / 2 : ℝ) =
    |ν[g i | dyadicFiltration 0] t +
      martingaleTransform (haarElimMultiplier 𝒜) (fun k ↦ ν[g i | dyadicFiltration k]) (N + 1) t| ^
      (1 / 2 : ℝ)
  rw [h0, hmt]

/-- Right-hand-side change-of-measure identity under the normalized probability measure
`weightedConjProbMeasure`. -/
theorem integral_weightedConjProbMeasure_avg_abs_sq {N n : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {f : Fin n → Lp ℝ 1 unitIntervalMeasure} (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    let bRep := haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)
    ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n, |haarLevelRep N (f i) t / bRep t|) ^ 2
        ∂weightedConjProbMeasure N 𝒜 w =
      ((weightedConjMeasure N 𝒜 w).real Set.univ)⁻¹ *
        ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n, |(f i : ℝ → ℝ) t|) ^ 2 / w t ∂unitIntervalMeasure := by
  intro bRep
  rw [integral_weightedConjProbMeasure N 𝒜 w,
    integral_weightedConjMeasure_avg_abs_sq h𝒜 hw_mem hw_pos hf]

end Papers.arxiv_2609_31542
