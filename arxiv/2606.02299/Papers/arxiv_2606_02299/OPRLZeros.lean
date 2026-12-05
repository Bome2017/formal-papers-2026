module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.OPRL

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparison of Zeros for Weighted Unit-Interval OPRL (`x dμ` and `(1 - x) dμ`)

This module formalizes the weighted unit-interval measures `μ₀ = x dμ` (`muMulX`) and
`μ₁ = (1 - x) dμ` (`muMulOneSubX`), establishes that both preserve finite support on `[0, 1]` and
infinite topological support, expresses their monic orthogonal polynomials via the
Christoffel–Darboux ratio function `R_n(x) = Ψ_{n+1}(x) / Ψ_n(x)`, and proves Proposition
`prop:comparison-of-zeros` (`ξ_{n, k} < x_{n, k} < ζ_{n, k}`) from Section 5.2 of Tolibjon Ismoilov,
*Sharp sign uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».muMulX`, `Papers.«arxiv-2606.02299».muMulOneSubX`: the weighted
  measures `x dμ` and `(1 - x) dμ`, with unit-interval and infinite-support preservation and
  integration formulas.
* `Papers.«arxiv-2606.02299».oprlRatio`: the ratio function `Ψ_{n+1}(x; dμ) / Ψ_n(x; dμ)` and
  its positive derivative off the zeros of `Ψ_n`.
* `Papers.«arxiv-2606.02299».X_sub_one_mul_oprlPsi_muMulOneSubX`,
  `Papers.«arxiv-2606.02299».X_mul_oprlPsi_muMulX`: Christoffel-type polynomial representations
  for `Ψ_n(x; dμ₁)` and `Ψ_n(x; dμ₀)`.
* `Papers.«arxiv-2606.02299».oprlZero_muMulOneSubX_between`,
  `Papers.«arxiv-2606.02299».oprlZero_muMulX_between`,
  `Papers.«arxiv-2606.02299».oprlZero_comparison`: strict comparison of zeros
  `ξ_{n, k} < x_{n, k} < ζ_{n, k}`.

## Source correspondence

* Section 5.2 (lines 1317–1376 of `arXiv:2606.02299v1`): `muMulX`, `muMulOneSubX`, and
  Proposition `prop:comparison-of-zeros` (`oprlZero_comparison`, together with the sharper bounds
  `oprlZero_muMulOneSubX_between` and `oprlZero_muMulX_between`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset MeasureTheory Polynomial
open scoped ENNReal

/-! ### Weighted measures `x dμ` and `(1 - x) dμ` -/

/-- The weighted measure `dμ₀(x) = x dμ(x)` on `[0, 1]`. -/
def muMulX (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal x)

theorem muMulX_def (μ : Measure ℝ) :
    muMulX μ = μ.withDensity (fun x ↦ ENNReal.ofReal x) := by
  rfl

/-- The weighted measure `dμ₁(x) = (1 - x) dμ(x)` on `[0, 1]`. -/
def muMulOneSubX (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (1 - x))

theorem muMulOneSubX_def (μ : Measure ℝ) :
    muMulOneSubX μ = μ.withDensity (fun x ↦ ENNReal.ofReal (1 - x)) := by
  rfl

/-- Integration formula for `muMulX μ`: `∫ x, f x ∂(muMulX μ) = ∫ x, x * f x ∂μ`. -/
theorem IsUnitIntervalMeasure.integral_muMulX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂(muMulX μ) = ∫ x, x * f x ∂μ := by
  rw [muMulX_def,
    integral_withDensity_eq_integral_toReal_smul (f := fun x : ℝ ↦ ENNReal.ofReal x)
      measurable_id.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_mem_Icc] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal hx.1]

/-- Integration formula for `muMulOneSubX μ`:
`∫ x, f x ∂(muMulOneSubX μ) = ∫ x, (1 - x) * f x ∂μ`. -/
theorem IsUnitIntervalMeasure.integral_muMulOneSubX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂(muMulOneSubX μ) = ∫ x, (1 - x) * f x ∂μ := by
  rw [muMulOneSubX_def,
    integral_withDensity_eq_integral_toReal_smul (f := fun x : ℝ ↦ ENNReal.ofReal (1 - x))
      (measurable_const.sub measurable_id).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_mem_Icc] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

/-- Inner product identity for `muMulX μ`:
`polyInner (muMulX μ) p q = polyInner μ (X * p) q`. -/
theorem IsUnitIntervalMeasure.polyInner_muMulX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (p q : ℝ[X]) :
    polyInner (muMulX μ) p q = polyInner μ (X * p) q := by
  rw [polyInner_def, hμ.integral_muMulX, polyInner_def]
  congr 1; ext x
  simp only [eval_mul, eval_X]
  ring

/-- Inner product identity for `muMulOneSubX μ`:
`polyInner (muMulOneSubX μ) p q = polyInner μ ((1 - X) * p) q`. -/
theorem IsUnitIntervalMeasure.polyInner_muMulOneSubX {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (p q : ℝ[X]) :
    polyInner (muMulOneSubX μ) p q = polyInner μ ((1 - X) * p) q := by
  rw [polyInner_def, hμ.integral_muMulOneSubX, polyInner_def]
  congr 1; ext x
  simp only [eval_mul, eval_sub, eval_one, eval_X]
  ring

private lemma infinite_support_inter_Ioo {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) :
    (μ.support ∩ Set.Ioo (0 : ℝ) 1).Infinite := by
  intro hfin
  have hsub : μ.support ⊆ (μ.support ∩ Set.Ioo (0 : ℝ) 1) ∪ ({0, 1} : Set ℝ) := by
    intro x hx
    have hxIcc := hμ.support_subset_Icc hx
    rcases lt_or_eq_of_le hxIcc.1 with h0 | rfl
    · rcases lt_or_eq_of_le hxIcc.2 with h1 | rfl
      · exact Or.inl ⟨hx, h0, h1⟩
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  exact hsupp ((hfin.union (Set.finite_singleton (1 : ℝ) |>.insert (0 : ℝ))).subset hsub)

private lemma support_infinite_withDensity_pos_on_Ioo {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {w : ℝ → ℝ}
    (hw_open : ∀ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ U : Set ℝ,
      IsOpen U ∧ x₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, c ≤ w x) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).support.Infinite := by
  refine (infinite_support_inter_Ioo hμ hsupp).mono ?_
  intro x₀ ⟨hx₀_supp, hx₀_Ioo⟩
  obtain ⟨W, hW_open, hx₀_W, c, hc_pos, hcw⟩ := hw_open x₀ hx₀_Ioo
  rw [Measure.mem_support_iff_forall]
  intro U hU_nhds
  obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := mem_nhds_iff.mp hU_nhds
  let V : Set ℝ := V₀ ∩ W
  have hV_open : IsOpen V := hV₀_open.inter hW_open
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hV_pos : 0 < μ V :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp V (hV_open.mem_nhds ⟨hx₀_V₀, hx₀_W⟩)
  have hle_U : μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) V ≤
      μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) U :=
    measure_mono (Set.inter_subset_left.trans hV₀_sub)
  have hc_pos_e : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc_pos
  have hle_V : ENNReal.ofReal c * μ V ≤
      μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) V := by
    rw [withDensity_apply _ hV_meas]
    calc
      ENNReal.ofReal c * μ V = ∫⁻ _ in V, ENNReal.ofReal c ∂μ := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ x in V, ENNReal.ofReal (w x) ∂μ := by
        refine setLIntegral_mono' hV_meas fun x hx ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hcw x hx.2)
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos_e.ne' hV_pos.ne') (hle_V.trans hle_U)

/-- Weighting a unit-interval measure of infinite support by `x` preserves infinite support. -/
theorem IsUnitIntervalMeasure.support_infinite_muMulX {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) :
    (muMulX μ).support.Infinite := by
  refine support_infinite_withDensity_pos_on_Ioo hμ hsupp fun x₀ hx₀ ↦ ?_
  refine ⟨Set.Ioi (x₀ / 2), isOpen_Ioi, ?_, x₀ / 2, by linarith [hx₀.1], fun x hx ↦ hx.le⟩
  simp only [Set.mem_Ioi]
  linarith [hx₀.1]

/-- Weighting a unit-interval measure of infinite support by `1 - x` preserves infinite support.
-/
theorem IsUnitIntervalMeasure.support_infinite_muMulOneSubX {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) :
    (muMulOneSubX μ).support.Infinite := by
  refine support_infinite_withDensity_pos_on_Ioo hμ hsupp fun x₀ hx₀ ↦ ?_
  refine ⟨Set.Iio ((x₀ + 1) / 2), isOpen_Iio, ?_, (1 - x₀) / 2, by linarith [hx₀.2], fun x hx ↦ ?_⟩
  · simp only [Set.mem_Iio]
    linarith [hx₀.2]
  · change x < (x₀ + 1) / 2 at hx
    linarith

/-- Weighting a unit-interval measure by `x` preserves `IsUnitIntervalMeasure`. -/
theorem IsUnitIntervalMeasure.muMulX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    IsUnitIntervalMeasure (Papers.arxiv_2606_02299.muMulX μ) := by
  have := hμ.isFiniteMeasure
  rw [isUnitIntervalMeasure_iff]
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous μ _ hμ.measure_compl_Icc_eq_zero⟩
  rw [muMulX_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ x, ENNReal.ofReal x ∂μ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hμ.ae_mem_Icc] with x hx
    exact ENNReal.ofReal_le_one.mpr hx.2
  refine lt_of_le_of_lt hle ?_
  simp

/-- Weighting a unit-interval measure by `1 - x` preserves `IsUnitIntervalMeasure`. -/
theorem IsUnitIntervalMeasure.muMulOneSubX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    IsUnitIntervalMeasure (Papers.arxiv_2606_02299.muMulOneSubX μ) := by
  have := hμ.isFiniteMeasure
  rw [isUnitIntervalMeasure_iff]
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous μ _ hμ.measure_compl_Icc_eq_zero⟩
  rw [muMulOneSubX_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ x, ENNReal.ofReal (1 - x) ∂μ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hμ.ae_mem_Icc] with x hx
    exact ENNReal.ofReal_le_one.mpr (by linarith [hx.1])
  refine lt_of_le_of_lt hle ?_
  simp

/-! ### Ratio function `R_n(x) = Ψ_{n+1}(x) / Ψ_n(x)` and weighted OPRL identities -/

/-- The ratio function `R_n(x) = Ψ_{n+1}(x; dμ) / Ψ_n(x; dμ)`. -/
def oprlRatio (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (oprlPsi μ (n + 1)).eval x / (oprlPsi μ n).eval x

theorem oprlRatio_def (μ : Measure ℝ) (n : ℕ) (x : ℝ) :
    oprlRatio μ n x = (oprlPsi μ (n + 1)).eval x / (oprlPsi μ n).eval x := by
  rfl

/-- `oprlPsi μ n` has no roots outside `(0, 1)`. -/
theorem eval_oprlPsi_ne_zero_of_notMem_Ioo {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    (oprlPsi μ n).eval x ≠ 0 := fun h0 ↦
  hx (mem_Ioo_of_mem_roots_oprlPsi hμ hsupp ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0))

/-- `(oprlPsi μ n).eval 0 ≠ 0`. -/
theorem eval_zero_oprlPsi_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).eval 0 ≠ 0 :=
  eval_oprlPsi_ne_zero_of_notMem_Ioo hμ hsupp n (by simp)

/-- `(oprlPsi μ n).eval 1 ≠ 0`. -/
theorem eval_one_oprlPsi_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlPsi μ n).eval 1 ≠ 0 :=
  eval_oprlPsi_ne_zero_of_notMem_Ioo hμ hsupp n (by simp)

/-- `oprlPsi μ n` does not vanish at any zero of `oprlPsi μ (n + 1)`. -/
theorem eval_oprlPsi_at_oprlZero_succ_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (j : Fin (n + 1)) :
    (oprlPsi μ n).eval (oprlZero μ (n + 1) j) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
    ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0)
  have hint := oprlZero_interlace hμ hsupp n i
  rcases lt_or_ge i.1 j.1 with hij | hji
  · have hle : oprlZero μ (n + 1) i.succ ≤ oprlZero μ (n + 1) j :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ j.1; omega)
    linarith [hint.2]
  · have hle : oprlZero μ (n + 1) j ≤ oprlZero μ (n + 1) i.castSucc :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone hji
    linarith [hint.1]

/-- `oprlPsi μ (n + 1)` does not vanish at any zero of `oprlPsi μ n`. -/
theorem eval_oprlPsi_succ_at_oprlZero_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (i : Fin n) :
    (oprlPsi μ (n + 1)).eval (oprlZero μ n i) ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
    ((mem_roots (oprlPsi_ne_zero μ (n + 1))).mpr h0)
  have hint := oprlZero_interlace hμ hsupp n i
  rcases lt_or_ge i.1 j.1 with hij | hji
  · have hle : oprlZero μ (n + 1) i.succ ≤ oprlZero μ (n + 1) j :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ j.1; omega)
    linarith [hint.2]
  · have hle : oprlZero μ (n + 1) j ≤ oprlZero μ (n + 1) i.castSucc :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone hji
    linarith [hint.1]

/-- Polynomial relation for `Ψ_n(x; dμ₁)` where `dμ₁ = (1 - x) dμ`:
`(X - 1) * oprlPsi (muMulOneSubX μ) n = oprlPsi μ (n + 1) - C (oprlRatio μ n 1) * oprlPsi μ n`.
-/
theorem X_sub_one_mul_oprlPsi_muMulOneSubX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (X - 1) * oprlPsi (muMulOneSubX μ) n =
      oprlPsi μ (n + 1) - C (oprlRatio μ n 1) * oprlPsi μ n := by
  let P : ℝ[X] := oprlPsi μ (n + 1) - C (oprlRatio μ n 1) * oprlPsi μ n
  have hP_eval : P.eval 1 = 0 := by
    simp only [P, eval_sub, eval_mul, eval_C, oprlRatio_def]
    rw [div_mul_cancel₀ _ (eval_one_oprlPsi_ne_zero hμ hsupp n), sub_self]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hP_eval
  have hQ_eq : (X - 1) * Q = P := by simpa [C_1] using hQ.symm
  have hdeg_lt : (C (oprlRatio μ n 1) * oprlPsi μ n).degree < (oprlPsi μ (n + 1)).degree := by
    refine (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_left degree_C_le).trans_lt ?_)
    rw [degree_oprlPsi, degree_oprlPsi]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hP_mon : P.Monic := (oprlPsi_monic μ (n + 1)).sub_of_left hdeg_lt
  have hP_deg : P.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    dsimp [P]
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_oprlPsi]
  have hQ_mon : Q.Monic := (monic_X_sub_C 1).of_mul_monic_left (by simpa [C_1, hQ_eq] using hP_mon)
  have hQ_deg : Q.degree = (n : WithBot ℕ) := by
    have hmul : ((X - 1) * Q).degree = ((n + 1 : ℕ) : WithBot ℕ) := hQ_eq ▸ hP_deg
    have hX1_deg : (X - (1 : ℝ[X])).degree = (1 : WithBot ℕ) := by
      simpa [C_1] using degree_X_sub_C (1 : ℝ)
    rw [degree_mul, hX1_deg, degree_eq_natDegree hQ_mon.ne_zero] at hmul
    norm_cast at hmul
    rw [degree_eq_natDegree hQ_mon.ne_zero]
    exact_mod_cast (by omega : Q.natDegree = n)
  have hQ_orth : ∀ k : ℝ[X], k.degree < (n : WithBot ℕ) →
      polyInner (muMulOneSubX μ) Q k = 0 := fun k hk ↦ by
    rw [hμ.polyInner_muMulOneSubX, show (1 - X) * Q = -P by rw [← hQ_eq]; ring,
      polyInner_neg_left]
    have h1 : polyInner μ (oprlPsi μ (n + 1)) k = 0 :=
      oprlPsi_orthog hμ hsupp (n + 1)
        (hk.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    have h2 : polyInner μ (oprlPsi μ n) k = 0 := oprlPsi_orthog hμ hsupp n hk
    simp only [P, polyInner_sub_left hμ.hasFiniteMoments, polyInner_C_mul_left, h1, h2, mul_zero,
      sub_self, neg_zero]
  have huniq := oprlPsi_unique hμ.muMulOneSubX (hμ.support_infinite_muMulOneSubX hsupp)
    hQ_mon hQ_deg hQ_orth
  rwa [← huniq]

/-- Polynomial relation for `Ψ_n(x; dμ₀)` where `dμ₀ = x dμ`:
`X * oprlPsi (muMulX μ) n = oprlPsi μ (n + 1) - C (oprlRatio μ n 0) * oprlPsi μ n`. -/
theorem X_mul_oprlPsi_muMulX {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    X * oprlPsi (muMulX μ) n =
      oprlPsi μ (n + 1) - C (oprlRatio μ n 0) * oprlPsi μ n := by
  let P : ℝ[X] := oprlPsi μ (n + 1) - C (oprlRatio μ n 0) * oprlPsi μ n
  have hP_eval : P.eval 0 = 0 := by
    simp only [P, eval_sub, eval_mul, eval_C, oprlRatio_def]
    rw [div_mul_cancel₀ _ (eval_zero_oprlPsi_ne_zero hμ hsupp n), sub_self]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hP_eval
  have hQ_eq : X * Q = P := by simpa [C_0, sub_zero] using hQ.symm
  have hdeg_lt : (C (oprlRatio μ n 0) * oprlPsi μ n).degree < (oprlPsi μ (n + 1)).degree := by
    refine (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_left degree_C_le).trans_lt ?_)
    rw [degree_oprlPsi, degree_oprlPsi]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hP_mon : P.Monic := (oprlPsi_monic μ (n + 1)).sub_of_left hdeg_lt
  have hP_deg : P.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    dsimp [P]
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_oprlPsi]
  have hQ_mon : Q.Monic := monic_X.of_mul_monic_left (hQ_eq ▸ hP_mon)
  have hQ_deg : Q.degree = (n : WithBot ℕ) := by
    have hmul : (X * Q).degree = ((n + 1 : ℕ) : WithBot ℕ) := hQ_eq ▸ hP_deg
    rw [degree_mul, degree_X, degree_eq_natDegree hQ_mon.ne_zero] at hmul
    norm_cast at hmul
    rw [degree_eq_natDegree hQ_mon.ne_zero]
    exact_mod_cast (by omega : Q.natDegree = n)
  have hQ_orth : ∀ k : ℝ[X], k.degree < (n : WithBot ℕ) → polyInner (muMulX μ) Q k = 0 :=
    fun k hk ↦ by
      rw [hμ.polyInner_muMulX, hQ_eq]
      have h1 : polyInner μ (oprlPsi μ (n + 1)) k = 0 :=
        oprlPsi_orthog hμ hsupp (n + 1)
          (hk.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
      have h2 : polyInner μ (oprlPsi μ n) k = 0 := oprlPsi_orthog hμ hsupp n hk
      simp only [P, polyInner_sub_left hμ.hasFiniteMoments, polyInner_C_mul_left, h1, h2, mul_zero,
        sub_self]
  have huniq := oprlPsi_unique hμ.muMulX (hμ.support_infinite_muMulX hsupp) hQ_mon hQ_deg hQ_orth
  rwa [← huniq]

private lemma hasDerivAt_oprlRatio_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) {x : ℝ} (hx : (oprlPsi μ n).eval x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (oprlRatio μ n) d x := by
  let d : ℝ :=
    (oprlNormSq μ n * ∑ k ∈ Finset.range (n + 1), (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k) /
      (oprlPsi μ n).eval x ^ 2
  have hcd := oprl_christoffelDarboux_confluent hμ hsupp (Nat.le_add_left 1 n) x
  simp only [Nat.add_sub_cancel] at hcd
  have hnum : (oprlPsi μ (n + 1)).derivative.eval x * (oprlPsi μ n).eval x -
      (oprlPsi μ (n + 1)).eval x * (oprlPsi μ n).derivative.eval x =
      oprlNormSq μ n * ∑ k ∈ Finset.range (n + 1), (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k := by
    rw [hcd]
    field_simp [oprlNormSq_ne_zero hμ hsupp n]
  have hd_pos : 0 < d := by
    have h0 : 0 < (oprlPsi μ 0).eval x ^ 2 / oprlNormSq μ 0 := by
      simp [oprlPsi_zero, oprlNormSq_pos hμ hsupp 0]
    have hle : (oprlPsi μ 0).eval x ^ 2 / oprlNormSq μ 0 ≤
        ∑ k ∈ Finset.range (n + 1), (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k :=
      Finset.single_le_sum (f := fun k ↦ (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k)
        (fun k _ ↦ div_nonneg (sq_nonneg _) (oprlNormSq_pos hμ hsupp k).le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k :=
      lt_of_lt_of_le h0 hle
    exact div_pos (mul_pos (oprlNormSq_pos hμ hsupp n) hsum_pos) (sq_pos_of_ne_zero hx)
  refine ⟨d, hd_pos, ?_⟩
  have hdiv := ((oprlPsi μ (n + 1)).hasDerivAt x).div ((oprlPsi μ n).hasDerivAt x) hx
  have hfun : ((fun t ↦ (oprlPsi μ (n + 1)).eval t) / fun t ↦ (oprlPsi μ n).eval t) =
      oprlRatio μ n := funext fun t ↦ (oprlRatio_def μ n t).symm
  rw [hfun] at hdiv
  dsimp only [d]
  rw [← hnum]
  convert hdiv

private lemma oprlRatio_strictMono_of_no_roots {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) {a b : ℝ} (hab : a < b)
    (hno : ∀ t ∈ Set.Icc a b, (oprlPsi μ n).eval t ≠ 0) :
    oprlRatio μ n a < oprlRatio μ n b := by
  have hcont : ContinuousOn (oprlRatio μ n) (Set.Icc a b) :=
    (oprlPsi μ (n + 1)).continuous.continuousOn.div (oprlPsi μ n).continuous.continuousOn hno
  have hdiff : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (oprlRatio μ n) (deriv (oprlRatio μ n) t) t := fun t ht ↦ by
    obtain ⟨d, _, hd⟩ := hasDerivAt_oprlRatio_pos hμ hsupp n (hno t ⟨ht.1.le, ht.2.le⟩)
    rwa [hd.deriv]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (oprlRatio μ n) (deriv (oprlRatio μ n))
    hab hcont hdiff
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_oprlRatio_pos hμ hsupp n (hno c ⟨hc.1.le, hc.2.le⟩)
  rw [hd.deriv] at hslope
  have hdiv_pos : 0 < (oprlRatio μ n b - oprlRatio μ n a) / (b - a) := hslope ▸ hd_pos
  have hsub_pos := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hdiv_pos
  linarith

private lemma prod_eval_at_endpoints_pos_of_no_roots_Ico {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) (n : ℕ) {a b : ℝ} (hab : a < b)
    (ha_root : (oprlPsi μ (n + 1)).eval a = 0)
    (hno : ∀ t ∈ Set.Ico a b, (oprlPsi μ n).eval t ≠ 0)
    (hb_ne : (oprlPsi μ (n + 1)).eval b ≠ 0) :
    0 < (oprlPsi μ (n + 1)).eval b * (oprlPsi μ n).eval a := by
  have hpsi_same : ∀ t ∈ Set.Ico a b, 0 < (oprlPsi μ n).eval t * (oprlPsi μ n).eval a := by
    intro t ht
    by_contra hle
    push Not at hle
    have hneg : (oprlPsi μ n).eval t * (oprlPsi μ n).eval a < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero (hno t ht) (hno a ⟨le_rfl, hab⟩))
    rcases mul_neg_iff.mp hneg with ⟨ht_pos, ha_neg⟩ | ⟨ht_neg, ha_pos⟩
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht.1
        (oprlPsi μ n).continuous.continuousOn ⟨ha_neg.le, ht_pos.le⟩
      exact hno c ⟨hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht.1
        (oprlPsi μ n).continuous.continuousOn ⟨ht_neg.le, ha_pos.le⟩
      exact hno c ⟨hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hce
  have hprod_pos : ∀ t ∈ Set.Ioo a b, 0 < (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval a := by
    intro t ht
    have hlt := oprlRatio_strictMono_of_no_roots hμ hsupp n ht.1 fun s hs ↦
      hno s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have ha0 : oprlRatio μ n a = 0 := by simp [oprlRatio_def, ha_root]
    rw [ha0, oprlRatio_def] at hlt
    have hsign := hpsi_same t ⟨ht.1.le, ht.2⟩
    have heq : (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval a =
        ((oprlPsi μ (n + 1)).eval t / (oprlPsi μ n).eval t) *
          ((oprlPsi μ n).eval t * (oprlPsi μ n).eval a) := by
      field_simp [hno t ⟨ht.1.le, ht.2⟩]
    rw [heq]
    exact mul_pos hlt hsign
  have hnonneg : 0 ≤ (oprlPsi μ (n + 1)).eval b * (oprlPsi μ n).eval a := by
    by_contra hneg
    push Not at hneg
    have hcont : Continuous (fun t : ℝ ↦ (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval a) :=
      (oprlPsi μ (n + 1)).continuous.mul continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (-((oprlPsi μ (n + 1)).eval b * (oprlPsi μ n).eval a)) (by linarith)
    let t : ℝ := max ((a + b) / 2) (b - δ / 2)
    have ht_Ioo : t ∈ Set.Ioo a b := by
      refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hdist : dist t b < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ioo.2)]
      have : b - δ / 2 ≤ t := le_max_right _ _
      linarith
    have hval := hδ hdist
    rw [Real.dist_eq] at hval
    have hlt0 : (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval a < 0 := by
      linarith [le_abs_self ((oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval a -
        (oprlPsi μ (n + 1)).eval b * (oprlPsi μ n).eval a)]
    exact absurd (hprod_pos t ht_Ioo) (not_lt.mpr hlt0.le)
  exact lt_of_le_of_ne hnonneg (mul_ne_zero hb_ne (hno a ⟨le_rfl, hab⟩)).symm

private lemma prod_eval_at_endpoints_neg_of_no_roots_Ioc {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) (n : ℕ) {a b : ℝ} (hab : a < b)
    (hb_root : (oprlPsi μ (n + 1)).eval b = 0)
    (hno : ∀ t ∈ Set.Ioc a b, (oprlPsi μ n).eval t ≠ 0)
    (ha_ne : (oprlPsi μ (n + 1)).eval a ≠ 0) :
    (oprlPsi μ (n + 1)).eval a * (oprlPsi μ n).eval b < 0 := by
  have hpsi_same : ∀ t ∈ Set.Ioc a b, 0 < (oprlPsi μ n).eval t * (oprlPsi μ n).eval b := by
    intro t ht
    by_contra hle
    push Not at hle
    have hneg : (oprlPsi μ n).eval t * (oprlPsi μ n).eval b < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero (hno t ht) (hno b ⟨hab, le_rfl⟩))
    rcases mul_neg_iff.mp hneg with ⟨ht_pos, hb_neg⟩ | ⟨ht_neg, hb_pos⟩
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' ht.2
        (oprlPsi μ n).continuous.continuousOn ⟨hb_neg.le, ht_pos.le⟩
      exact hno c ⟨lt_of_lt_of_le ht.1 hc.1, hc.2⟩ hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc ht.2
        (oprlPsi μ n).continuous.continuousOn ⟨ht_neg.le, hb_pos.le⟩
      exact hno c ⟨lt_of_lt_of_le ht.1 hc.1, hc.2⟩ hce
  have hprod_neg : ∀ t ∈ Set.Ioo a b, (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval b < 0 := by
    intro t ht
    have hlt := oprlRatio_strictMono_of_no_roots hμ hsupp n ht.2 fun s hs ↦
      hno s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
    have hb0 : oprlRatio μ n b = 0 := by simp [oprlRatio_def, hb_root]
    rw [hb0, oprlRatio_def] at hlt
    have hsign := hpsi_same t ⟨ht.1, ht.2.le⟩
    have heq : (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval b =
        ((oprlPsi μ (n + 1)).eval t / (oprlPsi μ n).eval t) *
          ((oprlPsi μ n).eval t * (oprlPsi μ n).eval b) := by
      field_simp [hno t ⟨ht.1, ht.2.le⟩]
    rw [heq]
    exact mul_neg_of_neg_of_pos hlt hsign
  have hnonpos : (oprlPsi μ (n + 1)).eval a * (oprlPsi μ n).eval b ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hcont : Continuous (fun t : ℝ ↦ (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval b) :=
      (oprlPsi μ (n + 1)).continuous.mul continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      ((oprlPsi μ (n + 1)).eval a * (oprlPsi μ n).eval b) hpos
    let t : ℝ := min ((a + b) / 2) (a + δ / 2)
    have ht_Ioo : t ∈ Set.Ioo a b := by
      refine ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_Ioo.1)]
      have : t ≤ a + δ / 2 := min_le_right _ _
      linarith
    have hval := hδ hdist
    rw [Real.dist_eq] at hval
    have hgt0 : 0 < (oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval b := by
      linarith [neg_le_abs ((oprlPsi μ (n + 1)).eval t * (oprlPsi μ n).eval b -
        (oprlPsi μ (n + 1)).eval a * (oprlPsi μ n).eval b)]
    exact absurd (hprod_neg t ht_Ioo) (not_lt.mpr hgt0.le)
  exact lt_of_le_of_ne hnonpos (mul_ne_zero ha_ne (hno b ⟨hab, le_rfl⟩))

/-! ### Proposition `prop:comparison-of-zeros` -/

/-- For `n ≥ 1`, `oprlRatio μ n 1 > 0`. -/
theorem oprlRatio_one_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < oprlRatio μ n 1 := by
  let a : ℝ := oprlZero μ (n + 1) (Fin.last n)
  have ha_Ioo := oprlZero_mem_Ioo hμ hsupp (n + 1) (Fin.last n)
  have hno : ∀ t ∈ Set.Icc a 1, (oprlPsi μ n).eval t ≠ 0 := fun t ht h0 ↦ by
    obtain ⟨i, rfl⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
      ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0)
    have hlt := (oprlZero_interlace hμ hsupp n i).2
    have hle : oprlZero μ (n + 1) i.succ ≤ a :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ n; omega)
    linarith [ht.1]
  have hmono := oprlRatio_strictMono_of_no_roots hμ hsupp n ha_Ioo.2 hno
  have ha0 : oprlRatio μ n a = 0 := by simp [oprlRatio_def, a, eval_oprlZero hμ hsupp]
  rwa [ha0] at hmono

/-- For `n ≥ 1`, `oprlRatio μ n 0 < 0`. -/
theorem oprlRatio_zero_neg {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    oprlRatio μ n 0 < 0 := by
  let b : ℝ := oprlZero μ (n + 1) 0
  have hb_Ioo := oprlZero_mem_Ioo hμ hsupp (n + 1) 0
  have hno : ∀ t ∈ Set.Icc 0 b, (oprlPsi μ n).eval t ≠ 0 := fun t ht h0 ↦ by
    obtain ⟨i, rfl⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
      ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0)
    have hlt := (oprlZero_interlace hμ hsupp n i).1
    have hle : b ≤ oprlZero μ (n + 1) i.castSucc :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (Nat.zero_le i.1)
    linarith [ht.2]
  have hmono := oprlRatio_strictMono_of_no_roots hμ hsupp n hb_Ioo.1 hno
  have hb0 : oprlRatio μ n b = 0 := by simp [oprlRatio_def, b, eval_oprlZero hμ hsupp]
  rwa [hb0] at hmono

/-- Sharp localization of zeros of `Ψ_n(x; dμ₁)` (`dμ₁ = (1 - x) dμ`):
`x_{n+1, k} < ξ_{n, k} < x_{n, k}` for every `k : Fin n`. -/
theorem oprlZero_muMulOneSubX_between {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero μ (n + 1) k.castSucc < oprlZero (muMulOneSubX μ) n k ∧
      oprlZero (muMulOneSubX μ) n k < oprlZero μ n k := by
  have hμ₁ := hμ.muMulOneSubX
  have hsupp₁ := hμ.support_infinite_muMulOneSubX hsupp
  let P : ℝ[X] := oprlPsi μ (n + 1) - C (oprlRatio μ n 1) * oprlPsi μ n
  have hPQ : (X - 1) * oprlPsi (muMulOneSubX μ) n = P :=
    X_sub_one_mul_oprlPsi_muMulOneSubX hμ hsupp n
  have hroots : ∀ j : Fin n, ∃ c ∈ Set.Ioo (oprlZero μ (n + 1) j.castSucc) (oprlZero μ n j),
      (oprlPsi (muMulOneSubX μ) n).eval c = 0 := by
    intro j
    let a : ℝ := oprlZero μ (n + 1) j.castSucc
    let b : ℝ := oprlZero μ n j
    have hab : a < b := (oprlZero_interlace hμ hsupp n j).1
    have hno : ∀ t ∈ Set.Ico a b, (oprlPsi μ n).eval t ≠ 0 := fun t ht h0 ↦ by
      obtain ⟨i, rfl⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
        ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0)
      rcases lt_or_ge i.1 j.1 with hij | hji
      · have hlt := (oprlZero_interlace hμ hsupp n i).2
        have hle : oprlZero μ (n + 1) i.succ ≤ a :=
          (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ j.1; omega)
        linarith [ht.1]
      · have hle : b ≤ oprlZero μ n i := (strictMono_oprlZero hμ hsupp n).monotone hji
        linarith [ht.2]
    have hprod := prod_eval_at_endpoints_pos_of_no_roots_Ico hμ hsupp n hab
      (eval_oprlZero hμ hsupp (n + 1) j.castSucc) hno
      (eval_oprlPsi_succ_at_oprlZero_ne_zero hμ hsupp n j)
    have hPa : P.eval a = -(oprlRatio μ n 1 * (oprlPsi μ n).eval a) := by
      simp [P, a, eval_oprlZero hμ hsupp]
    have hPb : P.eval b = (oprlPsi μ (n + 1)).eval b := by
      simp [P, b, eval_oprlZero hμ hsupp]
    have hP_neg : P.eval a * P.eval b < 0 := by
      rw [hPa, hPb]
      have hrew : -(oprlRatio μ n 1 * (oprlPsi μ n).eval a) * (oprlPsi μ (n + 1)).eval b =
          -(oprlRatio μ n 1 * ((oprlPsi μ (n + 1)).eval b * (oprlPsi μ n).eval a)) := by ring
      rw [hrew]
      exact neg_lt_zero.mpr (mul_pos (oprlRatio_one_pos hμ hsupp n) hprod)
    obtain ⟨c, hc_Ioo, hc_P⟩ : ∃ c ∈ Set.Ioo a b, P.eval c = 0 := by
      rcases mul_neg_iff.mp hP_neg with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab.le P.continuous.continuousOn
          ⟨hb_neg.le, ha_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce],
          lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]⟩, hce⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn
          ⟨ha_neg.le, hb_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce],
          lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]⟩, hce⟩
    have hc_ne_one : c - 1 ≠ 0 := by linarith [hc_Ioo.2, (oprlZero_mem_Ioo hμ hsupp n j).2]
    have hc_mul : (c - 1) * (oprlPsi (muMulOneSubX μ) n).eval c = 0 := by
      have hev := congrArg (eval c) hPQ
      simpa [hc_P] using hev
    exact ⟨c, hc_Ioo, (mul_eq_zero.mp hc_mul).resolve_left hc_ne_one⟩
  choose c hc_Ioo hc_root using hroots
  have hc_mono : StrictMono c := fun i j hij ↦ by
    have h1 : c i < oprlZero μ n i := (hc_Ioo i).2
    have h2 : oprlZero μ n i < oprlZero μ (n + 1) i.succ := (oprlZero_interlace hμ hsupp n i).2
    have h3 : oprlZero μ (n + 1) i.succ ≤ oprlZero μ (n + 1) j.castSucc :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ j.1; omega)
    have h4 : oprlZero μ (n + 1) j.castSucc < c j := (hc_Ioo j).1
    linarith
  have hc_mem : ∀ j : Fin n, c j ∈ (oprlPsi (muMulOneSubX μ) n).roots.toFinset := fun j ↦
    Multiset.mem_toFinset.mpr
      ((mem_roots (oprlPsi_ne_zero (muMulOneSubX μ) n)).mpr (hc_root j))
  have hc_eq : c = oprlZero (muMulOneSubX μ) n := by
    ext j
    simp only [oprlZero_def, card_roots_toFinset_oprlPsi hμ₁ hsupp₁ n, ↓reduceDIte]
    exact congrFun
      (Finset.orderEmbOfFin_unique (card_roots_toFinset_oprlPsi hμ₁ hsupp₁ n) hc_mem hc_mono) j
  have hck := hc_Ioo k
  rwa [hc_eq] at hck

/-- Sharp localization of zeros of `Ψ_n(x; dμ₀)` (`dμ₀ = x dμ`):
`x_{n, k} < ζ_{n, k} < x_{n+1, k+1}` for every `k : Fin n`. -/
theorem oprlZero_muMulX_between {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero μ n k < oprlZero (muMulX μ) n k ∧
      oprlZero (muMulX μ) n k < oprlZero μ (n + 1) k.succ := by
  have hμ₀ := hμ.muMulX
  have hsupp₀ := hμ.support_infinite_muMulX hsupp
  let P : ℝ[X] := oprlPsi μ (n + 1) - C (oprlRatio μ n 0) * oprlPsi μ n
  have hPQ : X * oprlPsi (muMulX μ) n = P := X_mul_oprlPsi_muMulX hμ hsupp n
  have hroots : ∀ j : Fin n, ∃ c ∈ Set.Ioo (oprlZero μ n j) (oprlZero μ (n + 1) j.succ),
      (oprlPsi (muMulX μ) n).eval c = 0 := by
    intro j
    let a : ℝ := oprlZero μ n j
    let b : ℝ := oprlZero μ (n + 1) j.succ
    have hab : a < b := (oprlZero_interlace hμ hsupp n j).2
    have hno : ∀ t ∈ Set.Ioc a b, (oprlPsi μ n).eval t ≠ 0 := fun t ht h0 ↦ by
      obtain ⟨i, rfl⟩ := (mem_roots_oprlPsi_iff_exists_oprlZero hμ hsupp).mp
        ((mem_roots (oprlPsi_ne_zero μ n)).mpr h0)
      rcases le_or_gt i.1 j.1 with hij | hji
      · have hle : oprlZero μ n i ≤ a := (strictMono_oprlZero hμ hsupp n).monotone hij
        linarith [ht.1]
      · have hlt := (oprlZero_interlace hμ hsupp n i).1
        have hle : b ≤ oprlZero μ (n + 1) i.castSucc :=
          (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change j.1 + 1 ≤ i.1; omega)
        linarith [ht.2]
    have hprod := prod_eval_at_endpoints_neg_of_no_roots_Ioc hμ hsupp n hab
      (eval_oprlZero hμ hsupp (n + 1) j.succ) hno
      (eval_oprlPsi_succ_at_oprlZero_ne_zero hμ hsupp n j)
    have hPa : P.eval a = (oprlPsi μ (n + 1)).eval a := by
      simp [P, a, eval_oprlZero hμ hsupp]
    have hPb : P.eval b = -(oprlRatio μ n 0 * (oprlPsi μ n).eval b) := by
      simp [P, b, eval_oprlZero hμ hsupp]
    have hP_neg : P.eval a * P.eval b < 0 := by
      rw [hPa, hPb]
      have hrew : (oprlPsi μ (n + 1)).eval a * -(oprlRatio μ n 0 * (oprlPsi μ n).eval b) =
          (-oprlRatio μ n 0) * ((oprlPsi μ (n + 1)).eval a * (oprlPsi μ n).eval b) := by ring
      rw [hrew]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (oprlRatio_zero_neg hμ hsupp n)) hprod
    obtain ⟨c, hc_Ioo, hc_P⟩ : ∃ c ∈ Set.Ioo a b, P.eval c = 0 := by
      rcases mul_neg_iff.mp hP_neg with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab.le P.continuous.continuousOn
          ⟨hb_neg.le, ha_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce],
          lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]⟩, hce⟩
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn
          ⟨ha_neg.le, hb_pos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc.1 fun h ↦ by linarith [h ▸ hce],
          lt_of_le_of_ne hc.2 fun h ↦ by linarith [h ▸ hce]⟩, hce⟩
    have hc_ne_zero : c ≠ 0 := by linarith [hc_Ioo.1, (oprlZero_mem_Ioo hμ hsupp n j).1]
    have hc_mul : c * (oprlPsi (muMulX μ) n).eval c = 0 := by
      have hev := congrArg (eval c) hPQ
      simpa [hc_P] using hev
    exact ⟨c, hc_Ioo, (mul_eq_zero.mp hc_mul).resolve_left hc_ne_zero⟩
  choose c hc_Ioo hc_root using hroots
  have hc_mono : StrictMono c := fun i j hij ↦ by
    have h1 : c i < oprlZero μ (n + 1) i.succ := (hc_Ioo i).2
    have h2 : oprlZero μ (n + 1) i.succ ≤ oprlZero μ (n + 1) j.castSucc :=
      (strictMono_oprlZero hμ hsupp (n + 1)).monotone (by change i.1 + 1 ≤ j.1; omega)
    have h3 : oprlZero μ (n + 1) j.castSucc < oprlZero μ n j := (oprlZero_interlace hμ hsupp n j).1
    have h4 : oprlZero μ n j < c j := (hc_Ioo j).1
    linarith
  have hc_mem : ∀ j : Fin n, c j ∈ (oprlPsi (muMulX μ) n).roots.toFinset := fun j ↦
    Multiset.mem_toFinset.mpr ((mem_roots (oprlPsi_ne_zero (muMulX μ) n)).mpr (hc_root j))
  have hc_eq : c = oprlZero (muMulX μ) n := by
    ext j
    simp only [oprlZero_def, card_roots_toFinset_oprlPsi hμ₀ hsupp₀ n, ↓reduceDIte]
    exact congrFun
      (Finset.orderEmbOfFin_unique (card_roots_toFinset_oprlPsi hμ₀ hsupp₀ n) hc_mem hc_mono) j
  have hck := hc_Ioo k
  rwa [hc_eq] at hck

/-- **Comparison of zeros** (`prop:comparison-of-zeros`): for every `k : Fin n`,
`ξ_{n, k} < x_{n, k} < ζ_{n, k}`, where `ξ_{n, k}` are the zeros of `Ψ_n(x; (1 - x) dμ)`,
`x_{n, k}` are the zeros of `Ψ_n(x; dμ)`, and `ζ_{n, k}` are the zeros of `Ψ_n(x; x dμ)`. -/
theorem oprlZero_comparison {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) (k : Fin n) :
    oprlZero (muMulOneSubX μ) n k < oprlZero μ n k ∧
      oprlZero μ n k < oprlZero (muMulX μ) n k :=
  ⟨(oprlZero_muMulOneSubX_between hμ hsupp n k).2,
    (oprlZero_muMulX_between hμ hsupp n k).1⟩

end Papers.arxiv_2606_02299
