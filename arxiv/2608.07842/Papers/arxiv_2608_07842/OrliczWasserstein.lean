module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, "Resolution of a Conjecture
   on Shifted R'enyi Divergence", arXiv:2608.07842, https://arxiv.org/abs/2608.07842v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal,
"Resolution of a Conjecture on Shifted Rényi Divergence", arXiv:2608.07842 (v1),
https://arxiv.org/abs/2608.07842v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_07842/README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Orlicz–Wasserstein Distance, Shifted Rényi Divergence, and Mean Displacement Bounds

This module develops the foundational objects and transport bounds for shifted Rényi divergence
under Orlicz–Wasserstein perturbations:

1. Real-valued Orlicz functions (`ProbabilityTheory.IsOrliczFunction`), their strict monotonicity,
   continuity, surjectivity, and concave inverse `ProbabilityTheory.IsOrliczFunction.invFun` on
   `[0, ∞)`, their bridge `ProbabilityTheory.orliczYoung` to extended Young functions
   (`MeasureTheory.IsYoungFunction`), and the sub-Gaussian specialization `psiOrlicz 2`
   ($\psi_2(t) = e^{t^2} - 1$).
2. The extended Orlicz norm `ProbabilityTheory.eOrliczNorm` of vector-valued random variables, its
   identification with the Luxemburg seminorm `MeasureTheory.eLuxemburgNorm`, constant-vector
   evaluations, and the sharp Jensen mean-displacement inequality bounding $\mathbb{E}\|D\|$ by
   $w\,\psi^{-1}(1)$ whenever $\|D\|_\psi \le w$.
3. The Orlicz–Wasserstein extended distance `MeasureTheory.orliczWassersteinEDist` over couplings,
   diagonal vanishing, pushforward displacement bounds, and the random-variable coupling
   characterization via `ProbabilityTheory.HasLaw`.
4. The shifted Rényi divergence `InformationTheory.shiftedRenyiDiv`, the deterministic Gaussian
   mean-shrinkage factor `InformationTheory.shiftedGaussianShrinkage`, and the statement
   `InformationTheory.AltschulerChewiConjectureAt` of the Altschuler–Chewi conjecture at order `q`.

## Main declarations

* `ProbabilityTheory.IsOrliczFunction`, `ProbabilityTheory.IsOrliczFunction.invFun`,
  `ProbabilityTheory.orliczYoung`, `ProbabilityTheory.isOrliczFunction_psiOrlicz_two`,
  `ProbabilityTheory.invFun_psiOrlicz_two`, `ProbabilityTheory.invFun_psiOrlicz_two_one`.
* `ProbabilityTheory.eOrliczNorm`, `ProbabilityTheory.eOrliczNorm_eq_eLuxemburgNorm`,
  `ProbabilityTheory.IsOrliczFunction.eOrliczNorm_le_ofReal_iff`,
  `ProbabilityTheory.IsOrliczFunction.eOrliczNorm_eq_zero_iff`,
  `ProbabilityTheory.IsOrliczFunction.eOrliczNorm_const`,
  `ProbabilityTheory.eOrliczNorm_psiOrlicz_two_const`.
* `ProbabilityTheory.IsOrliczFunction.integrable_norm_of_eOrliczNorm_le`,
  `ProbabilityTheory.IsOrliczFunction.integral_norm_le_of_eOrliczNorm_le`,
  `ProbabilityTheory.integral_norm_le_mul_invFun_one`,
  `ProbabilityTheory.integral_norm_le_mul_sqrt_log_two`.
* `MeasureTheory.orliczWassersteinEDist`, `MeasureTheory.orliczWassersteinEDist_self`,
  `MeasureTheory.orliczWassersteinEDist_map_sub_le`,
  `MeasureTheory.orliczWassersteinEDist_eq_iInf_hasLaw`.
* `InformationTheory.shiftedRenyiDiv`, `InformationTheory.shiftedRenyiDiv_eq_iInf_all`,
  `InformationTheory.shiftedGaussianShrinkage`, `InformationTheory.AltschulerChewiConjectureAt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.07842v1`):
* Section 1 introductory definitions (lines 80–97): `ProbabilityTheory.IsOrliczFunction`,
  `ProbabilityTheory.eOrliczNorm`, `MeasureTheory.orliczWassersteinEDist`,
  `MeasureTheory.orliczWassersteinEDist_eq_iInf_hasLaw`, `InformationTheory.shiftedRenyiDiv`,
  `InformationTheory.shiftedGaussianShrinkage`, `ProbabilityTheory.eOrliczNorm_psiOrlicz_two_const`.
* `\label{conj:main}`: `InformationTheory.AltschulerChewiConjectureAt`,
  `InformationTheory.altschulerChewiConjectureAt_def`,
  `InformationTheory.altschulerChewiConjectureAt_iff`.
* `\label{lem:jensen}` (and $\psi_2$ specialization on line 126):
  `ProbabilityTheory.IsOrliczFunction.integrable_norm_of_eOrliczNorm_le`,
  `ProbabilityTheory.IsOrliczFunction.integral_norm_le_of_eOrliczNorm_le`,
  `ProbabilityTheory.integral_norm_le_mul_invFun_one`,
  `ProbabilityTheory.integral_norm_le_mul_sqrt_log_two`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Orlicz functions and sub-Gaussian profile -/

namespace ProbabilityTheory

section OrliczFunction

/-- A function `ψ : ℝ → ℝ` is an *Orlicz function* on `[0, ∞)` if it is convex on `[0, ∞)`,
satisfies `ψ 0 = 0`, is strictly positive on `(0, ∞)`, and tends to `+∞` as `t → +∞`. -/
def IsOrliczFunction (ψ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) ψ ∧ ψ 0 = 0 ∧ (∀ t : ℝ, 0 < t → 0 < ψ t) ∧
    Filter.Tendsto ψ Filter.atTop Filter.atTop

/-- Definitional expansion of `ProbabilityTheory.IsOrliczFunction`. -/
theorem isOrliczFunction_def (ψ : ℝ → ℝ) :
    IsOrliczFunction ψ =
      (ConvexOn ℝ (Set.Ici 0) ψ ∧ ψ 0 = 0 ∧ (∀ t : ℝ, 0 < t → 0 < ψ t) ∧
        Filter.Tendsto ψ Filter.atTop Filter.atTop) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsOrliczFunction`. -/
@[simp, grind =]
theorem isOrliczFunction_iff {ψ : ℝ → ℝ} :
    IsOrliczFunction ψ ↔
      ConvexOn ℝ (Set.Ici 0) ψ ∧ ψ 0 = 0 ∧ (∀ t : ℝ, 0 < t → 0 < ψ t) ∧
        Filter.Tendsto ψ Filter.atTop Filter.atTop :=
  Iff.rfl

/-- An Orlicz function is convex on `[0, ∞)`. -/
theorem IsOrliczFunction.convexOn {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    ConvexOn ℝ (Set.Ici 0) ψ :=
  hψ.1

/-- An Orlicz function vanishes at `0`. -/
theorem IsOrliczFunction.map_zero {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) : ψ 0 = 0 :=
  hψ.2.1

/-- An Orlicz function is strictly positive at every strictly positive input. -/
theorem IsOrliczFunction.pos_of_pos {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {t : ℝ} (ht : 0 < t) :
    0 < ψ t :=
  hψ.2.2.1 t ht

/-- An Orlicz function tends to `+∞` at `+∞`. -/
theorem IsOrliczFunction.tendsto_atTop {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    Filter.Tendsto ψ Filter.atTop Filter.atTop :=
  hψ.2.2.2

/-- An Orlicz function is nonnegative on `[0, ∞)`. -/
theorem IsOrliczFunction.nonneg {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hψ.map_zero.symm.le
  · exact (hψ.pos_of_pos ht_pos).le

private lemma isOrliczFunction_map_mul_le {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {θ t : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) : ψ (θ * t) ≤ θ * ψ t := by
  have h := hψ.convexOn.2 (Set.mem_Ici.2 le_rfl) ht (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  simpa [smul_eq_mul, hψ.map_zero] using h

/-- Every Orlicz function is strictly increasing on `[0, ∞)`. -/
theorem IsOrliczFunction.strictMonoOn {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    StrictMonoOn ψ (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hx_pos
  · rw [hψ.map_zero]
    exact hψ.pos_of_pos hxy
  · have hy_pos : 0 < y := hx_pos.trans hxy
    have hθ0 : 0 ≤ x / y := div_nonneg hx_pos.le hy_pos.le
    have hθ1 : x / y < 1 := (div_lt_one hy_pos).2 hxy
    calc
      ψ x = ψ ((x / y) * y) := by rw [div_mul_cancel₀ x hy_pos.ne']
      _ ≤ (x / y) * ψ y := isOrliczFunction_map_mul_le hψ hθ0 hθ1.le hy
      _ < 1 * ψ y := mul_lt_mul_of_pos_right hθ1 (hψ.pos_of_pos hy_pos)
      _ = ψ y := one_mul _

/-- Every Orlicz function is continuous on `[0, ∞)`. -/
theorem IsOrliczFunction.continuousOn {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    ContinuousOn ψ (Set.Ici 0) := by
  refine hψ.convexOn.continuousOn_Ici ?_
  rw [ContinuousWithinAt, hψ.map_zero]
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≥] 0) (𝓝 0) := tendsto_const_nhds
  have h1 : Tendsto (fun t : ℝ ↦ t * ψ 1) (𝓝[≥] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t * ψ 1) (𝓝 0) (𝓝 (0 * ψ 1)) :=
      continuousAt_id.tendsto.mul_const (ψ 1)
    rw [zero_mul] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1
    (Filter.mem_of_superset hmem fun t ht ↦ hψ.nonneg ht.1)
    (Filter.mem_of_superset hmem fun t ht ↦ ?_)
  simpa using isOrliczFunction_map_mul_le hψ ht.1 ht.2 zero_le_one

/-- Every Orlicz function maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem IsOrliczFunction.surjOn {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    Set.SurjOn ψ (Set.Ici 0) (Set.Ici 0) := by
  intro v hv
  obtain ⟨b, hvb, hb0⟩ :=
    ((Filter.tendsto_atTop.1 hψ.tendsto_atTop v).and (eventually_ge_atTop (0 : ℝ))).exists
  have hmem : v ∈ Set.Icc (ψ 0) (ψ b) := ⟨hψ.map_zero.symm ▸ hv, hvb⟩
  obtain ⟨t, ht_icc, hψt⟩ :=
    intermediate_value_Icc hb0 (hψ.continuousOn.mono Set.Icc_subset_Ici_self) hmem
  exact ⟨t, ht_icc.1, hψt⟩

/-- The inverse of an Orlicz function `ψ` on `[0, ∞)`, returning the unique `t ≥ 0` with
`ψ t = v` when `0 ≤ v`, and `0` when `v < 0`. -/
noncomputable def IsOrliczFunction.invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) (v : ℝ) : ℝ :=
  if hv : 0 ≤ v then Classical.choose (hψ.surjOn hv) else 0

/-- The inverse of an Orlicz function is nonnegative everywhere on `ℝ`. -/
theorem IsOrliczFunction.invFun_nonneg {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) (v : ℝ) :
    0 ≤ hψ.invFun v := by
  unfold IsOrliczFunction.invFun
  split_ifs with hv
  · exact (Classical.choose_spec (hψ.surjOn hv)).1
  · exact le_rfl

/-- Right-inverse identity `ψ (hψ.invFun v) = v` for `0 ≤ v`. -/
theorem IsOrliczFunction.apply_invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {v : ℝ} (hv : 0 ≤ v) :
    ψ (hψ.invFun v) = v := by
  unfold IsOrliczFunction.invFun
  rw [dite_eq_left hv]
  exact (Classical.choose_spec (hψ.surjOn hv)).2

/-- Left-inverse identity `hψ.invFun (ψ t) = t` for `0 ≤ t`. -/
theorem IsOrliczFunction.invFun_apply {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    hψ.invFun (ψ t) = t :=
  hψ.strictMonoOn.injOn (hψ.invFun_nonneg (ψ t)) ht (hψ.apply_invFun (hψ.nonneg ht))

/-- The inverse of an Orlicz function vanishes at `0`. -/
@[simp, grind =]
theorem IsOrliczFunction.invFun_zero {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    hψ.invFun 0 = 0 := by
  simpa [hψ.map_zero] using hψ.invFun_apply le_rfl

/-- The inverse of an Orlicz function is strictly increasing on `[0, ∞)`. -/
theorem IsOrliczFunction.strictMonoOn_invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    StrictMonoOn hψ.invFun (Set.Ici 0) := by
  intro u hu v hv huv
  by_contra! hle
  have hψle := hψ.strictMonoOn.monotoneOn (hψ.invFun_nonneg v) (hψ.invFun_nonneg u) hle
  rw [hψ.apply_invFun hv, hψ.apply_invFun hu] at hψle
  exact (not_le_of_gt huv) hψle

/-- The inverse of an Orlicz function is monotone nondecreasing on `[0, ∞)`. -/
theorem IsOrliczFunction.monotoneOn_invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    MonotoneOn hψ.invFun (Set.Ici 0) :=
  hψ.strictMonoOn_invFun.monotoneOn

/-- For `v > 0`, the inverse of an Orlicz function satisfies `0 < hψ.invFun v`. -/
theorem IsOrliczFunction.invFun_pos {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {v : ℝ} (hv : 0 < v) :
    0 < hψ.invFun v := by
  simpa [hψ.invFun_zero] using hψ.strictMonoOn_invFun (Set.mem_Ici.2 le_rfl) hv.le hv

/-- At `1`, the inverse of an Orlicz function is strictly positive. -/
theorem IsOrliczFunction.invFun_one_pos {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    0 < hψ.invFun 1 :=
  hψ.invFun_pos zero_lt_one

/-- The inverse of an Orlicz function is concave on `[0, ∞)`. -/
theorem IsOrliczFunction.concaveOn_invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    ConcaveOn ℝ (Set.Ici 0) hψ.invFun := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ hψ.invFun u := hψ.invFun_nonneg u
  have hy0 : 0 ≤ hψ.invFun v := hψ.invFun_nonneg v
  have hcomb_x : 0 ≤ a * hψ.invFun u + b * hψ.invFun v := by positivity
  have hcomb_u : 0 ≤ a * u + b * v :=
    add_nonneg (mul_nonneg ha (Set.mem_Ici.1 hu)) (mul_nonneg hb (Set.mem_Ici.1 hv))
  have hψ_le : ψ (a * hψ.invFun u + b * hψ.invFun v) ≤ a * u + b * v := by
    calc
      ψ (a * hψ.invFun u + b * hψ.invFun v) ≤
          a * ψ (hψ.invFun u) + b * ψ (hψ.invFun v) := by
        simpa [smul_eq_mul] using hψ.convexOn.2 hx0 hy0 ha hb hab
      _ = a * u + b * v := by rw [hψ.apply_invFun hu, hψ.apply_invFun hv]
  rw [← hψ.invFun_apply hcomb_x]
  exact hψ.monotoneOn_invFun (hψ.nonneg hcomb_x) hcomb_u hψ_le

private lemma continuousOn_invFun {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    ContinuousOn hψ.invFun (Set.Ici 0) := by
  refine hψ.concaveOn_invFun.continuousOn_Ici ?_
  rw [ContinuousWithinAt, hψ.invFun_zero, Metric.tendsto_nhds]
  intro ε hε
  have hψε : 0 < ψ ε := hψ.pos_of_pos hε
  filter_upwards [Ico_mem_nhdsGE hψε] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ.invFun_nonneg v)]
  calc
    hψ.invFun v < hψ.invFun (ψ ε) := hψ.strictMonoOn_invFun hv.1 (hψ.nonneg hε.le) hv.2
    _ = ε := hψ.invFun_apply hε.le

/-- Extended Young-function lift `t ↦ ENNReal.ofReal (ψ t)` of a real profile `ψ : ℝ → ℝ`. -/
noncomputable def orliczYoung (ψ : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ t)

/-- Definitional expansion of `ProbabilityTheory.orliczYoung`. -/
theorem orliczYoung_def (ψ : ℝ → ℝ) :
    orliczYoung ψ = fun t : ℝ≥0 ↦ ENNReal.ofReal (ψ t) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.orliczYoung`. -/
@[simp, grind =]
theorem orliczYoung_apply (ψ : ℝ → ℝ) (t : ℝ≥0) :
    orliczYoung ψ t = ENNReal.ofReal (ψ t) := by
  rfl

/-- Every Orlicz function `ψ` induces an extended Young function `orliczYoung ψ`. -/
theorem IsOrliczFunction.isYoungFunction {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) :
    MeasureTheory.IsYoungFunction (orliczYoung ψ) := by
  rw [MeasureTheory.isYoungFunction_iff]
  have hcont : Continuous (orliczYoung ψ) :=
    ENNReal.continuous_ofReal.comp
      (hψ.continuousOn.comp_continuous NNReal.continuous_coe fun y ↦ y.coe_nonneg)
  refine ⟨by simp [hψ.map_zero], ?_, fun x ↦ hcont.continuousWithinAt,
    ⟨⟨1, zero_lt_one, by simp [ENNReal.ofReal_lt_top]⟩,
      ⟨1, by simp [hψ.pos_of_pos zero_lt_one]⟩⟩⟩
  intro a b t₁ t₂ ht
  have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  have hc := hψ.convexOn.2 a.coe_nonneg b.coe_nonneg t₁.coe_nonneg t₂.coe_nonneg ht'
  simp only [smul_eq_mul] at hc
  have hle : ψ ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) ≤ (t₁ : ℝ) * ψ a + (t₂ : ℝ) * ψ b := by
    simpa using hc
  have ha0 : 0 ≤ ψ a := hψ.nonneg a.coe_nonneg
  have hb0 : 0 ≤ ψ b := hψ.nonneg b.coe_nonneg
  simp only [orliczYoung_apply]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ha0) (mul_nonneg t₂.coe_nonneg hb0),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])

/-- The sub-Gaussian profile `psiOrlicz 2` ($\psi_2(t) = e^{t^2} - 1$) is an Orlicz function. -/
theorem isOrliczFunction_psiOrlicz_two : IsOrliczFunction (psiOrlicz 2) := by
  refine ⟨?_, psiOrlicz_zero two_pos, fun _ ht ↦ psiOrlicz_pos 2 ht, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [psiOrlicz_def, smul_eq_mul]
    have hrpow := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hrpow
    have hexp1 : Real.exp ((a * x + b * y) ^ (2 : ℝ)) ≤
        Real.exp (a * x ^ (2 : ℝ) + b * y ^ (2 : ℝ)) := Real.exp_le_exp.2 hrpow
    have hexp2 := convexOn_exp.2 (mem_univ (x ^ (2 : ℝ))) (mem_univ (y ^ (2 : ℝ))) ha hb hab
    simp only [smul_eq_mul] at hexp2
    linarith
  · have h_eq : psiOrlicz 2 = fun t : ℝ ↦ Real.exp (t ^ (2 : ℝ)) - 1 := by
      ext t; rw [psiOrlicz_def]
    rw [h_eq]
    exact Filter.tendsto_atTop_add_const_right _ (-1)
      (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop two_pos))

/-- Explicit inverse formula $\psi_2^{-1}(v) = \sqrt{\log(1 + v)}$ for `0 ≤ v`. -/
theorem invFun_psiOrlicz_two {v : ℝ} (hv : 0 ≤ v) :
    isOrliczFunction_psiOrlicz_two.invFun v = Real.sqrt (Real.log (1 + v)) := by
  have h1v : 1 ≤ 1 + v := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + v) := Real.log_nonneg h1v
  have h_eval : psiOrlicz 2 (Real.sqrt (Real.log (1 + v))) = v := by
    rw [psiOrlicz_def, Real.rpow_two, Real.sq_sqrt hlog_nn,
      Real.exp_log (zero_lt_one.trans_le h1v), add_sub_cancel_left]
  calc
    isOrliczFunction_psiOrlicz_two.invFun v =
        isOrliczFunction_psiOrlicz_two.invFun
          (psiOrlicz 2 (Real.sqrt (Real.log (1 + v)))) := by rw [h_eval]
    _ = Real.sqrt (Real.log (1 + v)) :=
      isOrliczFunction_psiOrlicz_two.invFun_apply (Real.sqrt_nonneg _)

/-- At `v = 1`, the inverse of `psiOrlicz 2` equals $\sqrt{\log 2}$. -/
@[simp, grind =]
theorem invFun_psiOrlicz_two_one :
    isOrliczFunction_psiOrlicz_two.invFun 1 = Real.sqrt (Real.log 2) := by
  rw [invFun_psiOrlicz_two zero_le_one, one_add_one_eq_two]

end OrliczFunction

/-! ### Extended Orlicz norm and Jensen mean-displacement inequality -/

section ExtendedOrliczNorm

/-- The extended Orlicz norm $\|Z\|_\psi = \inf\{\lambda > 0 : \mathbb{E}\,\psi(\|Z\|/\lambda)
\le 1\}$ of a vector-valued random variable `Z : Ω → E` with respect to `P`. -/
noncomputable def eOrliczNorm {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ψ : ℝ → ℝ) (Z : Ω → E) (P : Measure Ω) : ℝ≥0∞ :=
  ⨅ (lam : ℝ) (_ : 0 < lam) (_ : ∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / lam)) ∂P ≤ 1),
    ENNReal.ofReal lam

/-- Definitional expansion of `ProbabilityTheory.eOrliczNorm`. -/
theorem eOrliczNorm_def {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (ψ : ℝ → ℝ) (Z : Ω → E) (P : Measure Ω) :
    eOrliczNorm ψ Z P =
      ⨅ (lam : ℝ) (_ : 0 < lam) (_ : ∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / lam)) ∂P ≤ 1),
        ENNReal.ofReal lam := by
  rfl

/-- Exact identification of `eOrliczNorm ψ` with the Luxemburg seminorm for `orliczYoung ψ`. -/
theorem eOrliczNorm_eq_eLuxemburgNorm {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (ψ : ℝ → ℝ) (Z : Ω → E) (P : Measure Ω) :
    eOrliczNorm ψ Z P = MeasureTheory.eLuxemburgNorm (orliczYoung ψ) Z P := by
  rw [eOrliczNorm_def, MeasureTheory.eLuxemburgNorm_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    have hc' : 0 < (c : ℝ) := hc
    have hint' : ∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / (c : ℝ))) ∂P ≤ 1 := by
      simpa [orliczYoung_apply, NNReal.coe_div] using hint
    exact (iInf₂_le_of_le (c : ℝ) hc' (iInf_le _ hint')).trans_eq ENNReal.ofReal_coe_nnreal
  · refine le_iInf₂ fun lam hlam ↦ le_iInf fun hint ↦ ?_
    let c : ℝ≥0 := ⟨lam, hlam.le⟩
    have hc : 0 < c := NNReal.coe_pos.2 hlam
    have hc_coe : (c : ℝ) = lam := rfl
    have hint' : ∫⁻ ω, orliczYoung ψ (‖Z ω‖₊ / c) ∂P ≤ 1 := by
      refine (lintegral_congr fun ω ↦ ?_).trans_le hint
      rw [orliczYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe]
    exact (iInf₂_le_of_le c hc (iInf_le _ hint')).trans_eq
      (by rw [← hc_coe, ENNReal.ofReal_coe_nnreal])

/-- Threshold attainment for `eOrliczNorm`: for an Orlicz function `ψ`, a.e.-strongly-measurable
`Z`, and `w > 0`, `eOrliczNorm ψ Z P ≤ ENNReal.ofReal w` holds iff
`∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / w)) ∂P ≤ 1`. -/
theorem IsOrliczFunction.eOrliczNorm_le_ofReal_iff {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {Z : Ω → E} {P : Measure Ω}
    (hZ : AEStronglyMeasurable Z P) {w : ℝ} (hw : 0 < w) :
    eOrliczNorm ψ Z P ≤ ENNReal.ofReal w ↔
      ∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / w)) ∂P ≤ 1 := by
  let c : ℝ≥0 := ⟨w, hw.le⟩
  have hc : 0 < c := NNReal.coe_pos.2 hw
  have hc_coe : (c : ℝ) = w := rfl
  have hcoe : ENNReal.ofReal w = (c : ℝ≥0∞) := by rw [← hc_coe, ENNReal.ofReal_coe_nnreal]
  rw [eOrliczNorm_eq_eLuxemburgNorm, hcoe,
    MeasureTheory.eLuxemburgNorm_le_coe_iff hψ.isYoungFunction hZ hc]
  have heq : (∫⁻ ω, orliczYoung ψ (‖Z ω‖₊ / c) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (ψ (‖Z ω‖ / w)) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [orliczYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe]
  rw [heq]

/-- Nullity characterization for `eOrliczNorm`: for an Orlicz function `ψ` and
a.e.-strongly-measurable `Z`, `eOrliczNorm ψ Z P = 0 ↔ ∀ᵐ ω ∂P, ‖Z ω‖ = 0`. -/
theorem IsOrliczFunction.eOrliczNorm_eq_zero_iff {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {Z : Ω → E} {P : Measure Ω}
    (hZ : AEStronglyMeasurable Z P) :
    eOrliczNorm ψ Z P = 0 ↔ ∀ᵐ ω ∂P, ‖Z ω‖ = 0 := by
  rw [eOrliczNorm_eq_eLuxemburgNorm,
    MeasureTheory.eLuxemburgNorm_eq_zero_iff hψ.isYoungFunction hZ]

/-- On a probability space, a constant vector `v` has extended Orlicz norm
`ENNReal.ofReal (‖v‖ / hψ.invFun 1)`. -/
theorem IsOrliczFunction.eOrliczNorm_const {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) (v : E) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    eOrliczNorm ψ (fun _ ↦ v) P = ENNReal.ofReal (‖v‖ / hψ.invFun 1) := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · rw [← hv0, zero_div, ENNReal.ofReal_zero]
    exact (hψ.eOrliczNorm_eq_zero_iff aestronglyMeasurable_const).2 (ae_of_all _ fun _ ↦ hv0.symm)
  · have hinv1 : 0 < hψ.invFun 1 := hψ.invFun_one_pos
    set w : ℝ := ‖v‖ / hψ.invFun 1
    have hw : 0 < w := div_pos hv_pos hinv1
    have hiff : ∀ lam : ℝ, 0 < lam →
        ((∫⁻ _ : Ω, ENNReal.ofReal (ψ (‖v‖ / lam)) ∂P ≤ 1) ↔ w ≤ lam) := by
      intro lam hlam
      rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff zero_le_one, ← hψ.apply_invFun zero_le_one,
        hψ.strictMonoOn.le_iff_le (div_nonneg (norm_nonneg v) hlam.le) hinv1.le,
        div_le_iff₀ hlam, mul_comm, ← div_le_iff₀ hinv1]
    refine le_antisymm ?_ ?_
    · rw [eOrliczNorm_def]
      exact iInf₂_le_of_le w hw (iInf_le _ ((hiff w hw).2 le_rfl))
    · rw [eOrliczNorm_def]
      exact le_iInf₂ fun lam hlam ↦ le_iInf fun hint ↦
        ENNReal.ofReal_le_ofReal ((hiff lam hlam).1 hint)

/-- On a probability space, a constant vector `v` has sub-Gaussian `psiOrlicz 2` norm
`ENNReal.ofReal (‖v‖ / √(log 2))`. -/
theorem eOrliczNorm_psiOrlicz_two_const {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (v : E) (P : Measure Ω) [IsProbabilityMeasure P] :
    eOrliczNorm (psiOrlicz 2) (fun _ ↦ v) P = ENNReal.ofReal (‖v‖ / Real.sqrt (Real.log 2)) := by
  rw [isOrliczFunction_psiOrlicz_two.eOrliczNorm_const, invFun_psiOrlicz_two_one]

private lemma le_one_add_div_psi_one {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {u : ℝ} (hu : 0 ≤ u) :
    u ≤ 1 + ψ u / ψ 1 := by
  have hψ1 : 0 < ψ 1 := hψ.pos_of_pos zero_lt_one
  rcases le_or_gt u 1 with hu1 | hu1
  · exact hu1.trans (le_add_of_nonneg_right (div_nonneg (hψ.nonneg hu) hψ1.le))
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    have h1 : (1 / u) * u = 1 := one_div_mul_cancel hu_pos.ne'
    have hscale := isOrliczFunction_map_mul_le hψ (one_div_nonneg.2 hu_pos.le)
      (div_le_one_of_le₀ hu1.le hu_pos.le) hu
    rw [h1, one_div_mul_eq_div] at hscale
    have hdiv : u ≤ ψ u / ψ 1 := by
      rw [le_div_iff₀ hψ1, mul_comm]
      exact (le_div_iff₀ hu_pos).1 hscale
    linarith

private lemma integrable_psi_norm_div_of_eOrliczNorm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {D : Ω → E} {P : Measure Ω}
    (hD : AEStronglyMeasurable D P) {w : ℝ} (hw_pos : 0 < w)
    (hle : eOrliczNorm ψ D P ≤ ENNReal.ofReal w) :
    Integrable (fun ω ↦ ψ (‖D ω‖ / w)) P ∧ ∫ ω, ψ (‖D ω‖ / w) ∂P ≤ 1 := by
  have hint_l := (hψ.eOrliczNorm_le_ofReal_iff hD hw_pos).1 hle
  let c : ℝ≥0 := ⟨w, hw_pos.le⟩
  have hc_coe : (c : ℝ) = w := rfl
  have hV_nn : ∀ ω, 0 ≤ ψ (‖D ω‖ / w) :=
    fun ω ↦ hψ.nonneg (div_nonneg (norm_nonneg (D ω)) hw_pos.le)
  have hV_eq : (fun ω ↦ ψ (‖D ω‖ / w)) = fun ω ↦ (orliczYoung ψ (‖D ω‖₊ / c)).toReal := by
    ext ω
    rw [orliczYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe, ENNReal.toReal_ofReal (hV_nn ω)]
  have hV_meas : AEStronglyMeasurable (fun ω ↦ ψ (‖D ω‖ / w)) P := by
    rw [hV_eq]
    exact ((ENNReal.measurable_toReal.comp hψ.isYoungFunction.measurable).comp_aemeasurable
      (hD.nnNorm.aemeasurable.div_const c)).aestronglyMeasurable
  refine ⟨⟨hV_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hV_nn)).2
      (hint_l.trans_lt ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV_nn) hV_meas]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hint_l.trans_eq ENNReal.ofReal_one.symm)

/-- On a probability space, any a.e.-strongly-measurable `D` with bounded Orlicz norm
`eOrliczNorm ψ D P ≤ ENNReal.ofReal w` (`0 ≤ w`) has integrable norm `ω ↦ ‖D ω‖`. -/
theorem IsOrliczFunction.integrable_norm_of_eOrliczNorm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {D : Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hD : AEStronglyMeasurable D P) {w : ℝ} (hw : 0 ≤ w)
    (hle : eOrliczNorm ψ D P ≤ ENNReal.ofReal w) :
    Integrable (fun ω ↦ ‖D ω‖) P := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    exact (integrable_zero Ω ℝ P).congr
      (((hψ.eOrliczNorm_eq_zero_iff hD).1 hle).mono fun _ hω ↦ hω.symm)
  · obtain ⟨hV_int, -⟩ := integrable_psi_norm_div_of_eOrliczNorm_le hψ hD hw_pos hle
    have hdom_int : Integrable (fun ω ↦ w * (1 + ψ (‖D ω‖ / w) / ψ 1)) P :=
      ((integrable_const (1 : ℝ)).add (hV_int.div_const (ψ 1))).const_mul w
    refine hdom_int.mono' hD.norm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg (D ω))]
    have hu := le_one_add_div_psi_one hψ (div_nonneg (norm_nonneg (D ω)) hw_pos.le)
    calc
      ‖D ω‖ = w * (‖D ω‖ / w) := (mul_div_cancel₀ _ hw_pos.ne').symm
      _ ≤ w * (1 + ψ (‖D ω‖ / w) / ψ 1) := mul_le_mul_of_nonneg_left hu hw_pos.le

/-- **Jensen mean-displacement bound**: for an Orlicz function `ψ` and an a.e.-strongly-measurable
random variable `D` on a probability space with `eOrliczNorm ψ D P ≤ ENNReal.ofReal w` (`0 ≤ w`),
one has `∫ ω, ‖D ω‖ ∂P ≤ w * hψ.invFun 1`. -/
theorem IsOrliczFunction.integral_norm_le_of_eOrliczNorm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {D : Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hD : AEStronglyMeasurable D P) {w : ℝ} (hw : 0 ≤ w)
    (hle : eOrliczNorm ψ D P ≤ ENNReal.ofReal w) :
    ∫ ω, ‖D ω‖ ∂P ≤ w * hψ.invFun 1 := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    rw [integral_congr_ae ((hψ.eOrliczNorm_eq_zero_iff hD).1 hle), integral_zero, zero_mul]
  · obtain ⟨hV_int, hV_exp_le⟩ := integrable_psi_norm_div_of_eOrliczNorm_le hψ hD hw_pos hle
    let V : Ω → ℝ := fun ω ↦ ψ (‖D ω‖ / w)
    have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦ hψ.nonneg (div_nonneg (norm_nonneg _) hw_pos.le)
    have hV_exp_nn : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV_nn
    have hcomp_eq : (hψ.invFun ∘ V) = fun ω ↦ ‖D ω‖ / w := by
      ext ω
      exact hψ.invFun_apply (div_nonneg (norm_nonneg (D ω)) hw_pos.le)
    have hD_int : Integrable (fun ω ↦ ‖D ω‖) P :=
      hψ.integrable_norm_of_eOrliczNorm_le hD hw hle
    have hcomp_int : Integrable (hψ.invFun ∘ V) P := by
      rw [hcomp_eq]
      exact hD_int.div_const w
    have hjensen : ∫ ω, (hψ.invFun ∘ V) ω ∂P ≤ hψ.invFun (∫ ω, V ω ∂P) :=
      hψ.concaveOn_invFun.le_map_integral (continuousOn_invFun hψ) isClosed_Ici
        (ae_of_all _ hV_nn) hV_int hcomp_int
    rw [hcomp_eq, integral_div] at hjensen
    have hdiv_le : (∫ ω, ‖D ω‖ ∂P) / w ≤ hψ.invFun 1 :=
      hjensen.trans (hψ.monotoneOn_invFun hV_exp_nn zero_le_one hV_exp_le)
    exact (div_le_iff₀ hw_pos).1 hdiv_le |>.trans_eq (mul_comm _ _)

/-- Euclidean-space specialization of the Jensen mean-displacement bound: for an Orlicz function
`ψ` and an `ℝ^d`-valued random variable `D` with `eOrliczNorm ψ D P ≤ ENNReal.ofReal w` (`0 ≤ w`),
one has `∫ ω, ‖D ω‖ ∂P ≤ w * hψ.invFun 1`. -/
theorem integral_norm_le_mul_invFun_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ψ : ℝ → ℝ} (hψ : IsOrliczFunction ψ) {D : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hD : AEStronglyMeasurable D P) {w : ℝ} (hw : 0 ≤ w)
    (hle : eOrliczNorm ψ D P ≤ ENNReal.ofReal w) :
    ∫ ω, ‖D ω‖ ∂P ≤ w * hψ.invFun 1 :=
  hψ.integral_norm_le_of_eOrliczNorm_le hD hw hle

/-- Sub-Gaussian `psiOrlicz 2` specialization of the Jensen mean-displacement bound on
`EuclideanSpace ℝ (Fin d)`: if `eOrliczNorm (psiOrlicz 2) D P ≤ ENNReal.ofReal w` (`0 ≤ w`), then
`∫ ω, ‖D ω‖ ∂P ≤ w * √(log 2)`. -/
theorem integral_norm_le_mul_sqrt_log_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hD : AEStronglyMeasurable D P) {w : ℝ} (hw : 0 ≤ w)
    (hle : eOrliczNorm (psiOrlicz 2) D P ≤ ENNReal.ofReal w) :
    ∫ ω, ‖D ω‖ ∂P ≤ w * Real.sqrt (Real.log 2) := by
  simpa only [invFun_psiOrlicz_two_one] using
    integral_norm_le_mul_invFun_one isOrliczFunction_psiOrlicz_two hD hw hle

end ExtendedOrliczNorm

end ProbabilityTheory

/-! ### Orlicz–Wasserstein distance -/

namespace MeasureTheory

universe u

section OrliczWasserstein

/-- The *Orlicz–Wasserstein extended distance* $W_\psi(\mu, \nu)$, defined as the infimum of the
extended Orlicz norm $\|x - y\|_\psi$ over all couplings `π` of `μ` and `ν`. -/
noncomputable def orliczWassersteinEDist {E : Type*} [MeasurableSpace E]
    [SeminormedAddCommGroup E] (ψ : ℝ → ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : TauCeti.IsCoupling π μ ν),
    ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) π

/-- Definitional expansion of `MeasureTheory.orliczWassersteinEDist`. -/
theorem orliczWassersteinEDist_def {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    (ψ : ℝ → ℝ) (μ ν : Measure E) :
    orliczWassersteinEDist ψ μ ν =
      ⨅ (π : Measure (E × E)) (_ : TauCeti.IsCoupling π μ ν),
        ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) π := by
  rfl

/-- Every coupling `π` of `μ` and `ν` upper-bounds `orliczWassersteinEDist ψ μ ν`. -/
theorem orliczWassersteinEDist_le_of_isCoupling {E : Type*} [MeasurableSpace E]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : TauCeti.IsCoupling π μ ν) :
    orliczWassersteinEDist ψ μ ν ≤
      ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) π :=
  iInf₂_le π hπ

/-- Any uniform lower bound across all couplings of `μ` and `ν` lower-bounds
`orliczWassersteinEDist ψ μ ν`. -/
theorem le_orliczWassersteinEDist {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    {ψ : ℝ → ℝ} {μ ν : Measure E} {a : ℝ≥0∞}
    (h : ∀ π : Measure (E × E), TauCeti.IsCoupling π μ ν →
      a ≤ ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) π) :
    a ≤ orliczWassersteinEDist ψ μ ν :=
  le_iInf₂ h

/-- Strict upper-bound characterization of `orliczWassersteinEDist` by existence of a coupling. -/
theorem orliczWassersteinEDist_lt_iff {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    {ψ : ℝ → ℝ} {μ ν : Measure E} {a : ℝ≥0∞} :
    orliczWassersteinEDist ψ μ ν < a ↔
      ∃ π : Measure (E × E), TauCeti.IsCoupling π μ ν ∧
        ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) π < a := by
  simp only [orliczWassersteinEDist_def, iInf_lt_iff, exists_prop]

/-- When `ψ 0 = 0` and `E` has measurable diagonal, `orliczWassersteinEDist ψ μ μ = 0`, witnessed
by `Measure.diagonalCoupling`. -/
theorem orliczWassersteinEDist_self {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    [SeminormedAddCommGroup E] {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) (μ : Measure E) :
    orliczWassersteinEDist ψ μ μ = 0 := by
  refine nonpos_iff_eq_zero.1
    ((orliczWassersteinEDist_le_of_isCoupling μ.isCoupling_diagonalCoupling).trans ?_)
  have hae : ∀ᵐ z ∂μ.diagonalCoupling, z.1 = z.2 := by
    rw [ae_iff]
    have hs : MeasurableSet {z : E × E | ¬ z.1 = z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [μ.diagonalCoupling_apply hs]
    simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add, ProbabilityTheory.eOrliczNorm_def]
  have hε' : 0 < (ε : ℝ) := hε
  have hint : ∫⁻ z : E × E, ENNReal.ofReal (ψ (‖z.1 - z.2‖ / (ε : ℝ))) ∂μ.diagonalCoupling ≤ 1 := by
    have h0 : (fun z : E × E ↦ ENNReal.ofReal (ψ (‖z.1 - z.2‖ / (ε : ℝ)))) =ᵐ[μ.diagonalCoupling]
        fun _ ↦ 0 := by
      filter_upwards [hae] with z hz
      simp [hz, hψ0]
    rw [lintegral_congr_ae h0, lintegral_zero]
    exact zero_le_one
  exact (iInf₂_le_of_le (ε : ℝ) hε' (iInf_le _ hint)).trans_eq ENNReal.ofReal_coe_nnreal

private lemma eOrliczNorm_map_prodMk_sub {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [SeminormedAddCommGroup E] [OpensMeasurableSpace E] {ψ : ℝ → ℝ}
    (hψ : ProbabilityTheory.IsOrliczFunction ψ) (hsub : Measurable fun p : E × E ↦ p.1 - p.2)
    {P : Measure Ω} {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ProbabilityTheory.eOrliczNorm ψ (fun z : E × E ↦ z.1 - z.2) (P.map fun ω ↦ (X ω, Y ω)) =
      ProbabilityTheory.eOrliczNorm ψ (fun ω ↦ X ω - Y ω) P := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hint_eq : ∀ lam : ℝ, 0 < lam →
      (∫⁻ z : E × E, ENNReal.ofReal (ψ (‖z.1 - z.2‖ / lam)) ∂(P.map fun ω ↦ (X ω, Y ω))) =
        ∫⁻ ω, ENNReal.ofReal (ψ (‖X ω - Y ω‖ / lam)) ∂P := by
    intro lam hlam
    let c : ℝ≥0 := ⟨lam, hlam.le⟩
    have hc_coe : (c : ℝ) = lam := rfl
    have hm : Measurable (fun z : E × E ↦ ENNReal.ofReal (ψ (‖z.1 - z.2‖ / lam))) := by
      have hfn : (fun z : E × E ↦ ENNReal.ofReal (ψ (‖z.1 - z.2‖ / lam))) =
          fun z : E × E ↦ ProbabilityTheory.orliczYoung ψ (‖z.1 - z.2‖₊ / c) := by
        ext z
        rw [ProbabilityTheory.orliczYoung_apply, NNReal.coe_div, coe_nnNorm, hc_coe]
      rw [hfn]
      exact hψ.isYoungFunction.measurable.comp
        ((continuous_nnNorm.measurable.comp hsub).div_const c)
    exact lintegral_map' hm.aemeasurable hXY
  rw [ProbabilityTheory.eOrliczNorm_def, ProbabilityTheory.eOrliczNorm_def]
  exact iInf_congr fun lam ↦ iInf_congr fun hlam ↦ by rw [hint_eq lam hlam]

/-- **Pushforward displacement bound**: pushing a measure `μ` forward along `x ↦ x - D x` for a
measurable displacement `D : E → E` moves it in Orlicz–Wasserstein distance by at most
`eOrliczNorm ψ D μ`. -/
theorem orliczWassersteinEDist_map_sub_le {E : Type*} [MeasurableSpace E]
    [SeminormedAddCommGroup E] [OpensMeasurableSpace E] {ψ : ℝ → ℝ}
    (hψ : ProbabilityTheory.IsOrliczFunction ψ) (hsub : Measurable fun p : E × E ↦ p.1 - p.2)
    (μ : Measure E) {D : E → E} (hD : Measurable D) :
    orliczWassersteinEDist ψ μ (μ.map (fun x ↦ x - D x)) ≤
      ProbabilityTheory.eOrliczNorm ψ D μ := by
  have hT : Measurable (fun x : E ↦ x - D x) := hsub.comp (measurable_id.prodMk hD)
  have hπ : TauCeti.IsCoupling (μ.map fun x ↦ (x, x - D x)) μ (μ.map fun x ↦ x - D x) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id' hT.aemeasurable
      Measure.map_id rfl
  refine (orliczWassersteinEDist_le_of_isCoupling hπ).trans_eq ?_
  rw [eOrliczNorm_map_prodMk_sub hψ hsub aemeasurable_id' hT.aemeasurable]
  simp only [sub_sub_cancel]

/-- **Random-variable coupling characterization of `orliczWassersteinEDist`**: for a probability
measure `μ` and any measure `ν`, `orliczWassersteinEDist ψ μ ν` equals the infimum of
`eOrliczNorm ψ (X - Y) P` over all probability spaces `(Ω, P)` and pairs `(X, Y)` with laws `μ`
and `ν`. -/
theorem orliczWassersteinEDist_eq_iInf_hasLaw {E : Type u} [MeasurableSpace E]
    [SeminormedAddCommGroup E] [OpensMeasurableSpace E] {ψ : ℝ → ℝ}
    (hψ : ProbabilityTheory.IsOrliczFunction ψ) (hsub : Measurable fun p : E × E ↦ p.1 - p.2)
    (μ ν : Measure E) [IsProbabilityMeasure μ] :
    orliczWassersteinEDist ψ μ ν =
      ⨅ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : Ω → E) (Y : Ω → E) (_ : ProbabilityTheory.HasLaw X μ P)
        (_ : ProbabilityTheory.HasLaw Y ν P),
        ProbabilityTheory.eOrliczNorm ψ (fun ω ↦ X ω - Y ω) P := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Ω ↦ le_iInf fun mΩ ↦ le_iInf fun P ↦ le_iInf fun _ ↦
      le_iInf fun X ↦ le_iInf fun Y ↦ le_iInf fun hX ↦ le_iInf fun hY ↦ ?_
    have hπ : TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) μ ν :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hX.aemeasurable hY.aemeasurable
        hX.map_eq hY.map_eq
    exact (orliczWassersteinEDist_le_of_isCoupling hπ).trans_eq
      (eOrliczNorm_map_prodMk_sub hψ hsub hX.aemeasurable hY.aemeasurable)
  · refine le_orliczWassersteinEDist fun π hπ ↦ ?_
    have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    exact iInf₂_le_of_le (E × E) inferInstance <|
      iInf₂_le_of_le π hprob <|
        iInf₂_le_of_le Prod.fst Prod.snd <|
          iInf₂_le hπ.measurePreserving_fst.hasLaw hπ.measurePreserving_snd.hasLaw

end OrliczWasserstein

end MeasureTheory

/-! ### Shifted Rényi divergence, deterministic shrinkage, and Altschuler–Chewi conjecture -/

namespace InformationTheory

section ShiftedRenyi

/-- The *shifted Rényi divergence* $R^{(w)}_{q,\psi}(\mu \Vert \nu) = \inf\{R_q(\mu' \Vert \nu) :
W_\psi(\mu, \mu') \le w\}$ over probability measures `μ'` within Orlicz–Wasserstein distance `w`
of `μ`. -/
noncomputable def shiftedRenyiDiv {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    (q : ℝ≥0∞) (ψ : ℝ → ℝ) (w : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (μ' : Measure E) (_ : IsProbabilityMeasure μ')
    (_ : MeasureTheory.orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w), renyiDiv q μ' ν

/-- Definitional expansion of `InformationTheory.shiftedRenyiDiv`. -/
theorem shiftedRenyiDiv_def {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    (q : ℝ≥0∞) (ψ : ℝ → ℝ) (w : ℝ) (μ ν : Measure E) :
    shiftedRenyiDiv q ψ w μ ν =
      ⨅ (μ' : Measure E) (_ : IsProbabilityMeasure μ')
        (_ : MeasureTheory.orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w),
        renyiDiv q μ' ν := by
  rfl

/-- Every feasible probability measure `μ'` with `orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w`
upper-bounds `shiftedRenyiDiv q ψ w μ ν`. -/
theorem shiftedRenyiDiv_le {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    {q : ℝ≥0∞} {ψ : ℝ → ℝ} {w : ℝ} {μ μ' ν : Measure E} [IsProbabilityMeasure μ']
    (hw : MeasureTheory.orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w) :
    shiftedRenyiDiv q ψ w μ ν ≤ renyiDiv q μ' ν :=
  iInf₂_le_of_le μ' ‹_› (iInf_le _ hw)

/-- Any lower bound across all feasible probability measures `μ'` lower-bounds
`shiftedRenyiDiv q ψ w μ ν`. -/
theorem le_shiftedRenyiDiv {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    {q : ℝ≥0∞} {ψ : ℝ → ℝ} {w : ℝ} {μ ν : Measure E} {a : ℝ≥0∞}
    (h : ∀ μ' : Measure E, IsProbabilityMeasure μ' →
      MeasureTheory.orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w → a ≤ renyiDiv q μ' ν) :
    a ≤ shiftedRenyiDiv q ψ w μ ν :=
  le_iInf₂ fun μ' hprob ↦ le_iInf (h μ' hprob)

/-- When `μ` is a probability measure, any measure `μ'` at finite Orlicz–Wasserstein distance
`≤ ENNReal.ofReal w` from `μ` is automatically a probability measure, so the `IsProbabilityMeasure`
constraint in `shiftedRenyiDiv` may be omitted. -/
theorem shiftedRenyiDiv_eq_iInf_all {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    (q : ℝ≥0∞) (ψ : ℝ → ℝ) (w : ℝ) (μ ν : Measure E) [IsProbabilityMeasure μ] :
    shiftedRenyiDiv q ψ w μ ν =
      ⨅ (μ' : Measure E) (_ : MeasureTheory.orliczWassersteinEDist ψ μ μ' ≤ ENNReal.ofReal w),
        renyiDiv q μ' ν := by
  refine le_antisymm ?_ (le_shiftedRenyiDiv fun μ' _ hle ↦ iInf₂_le μ' hle)
  refine le_iInf₂ fun μ' hle ↦ ?_
  obtain ⟨π, hπ, -⟩ :=
    MeasureTheory.orliczWassersteinEDist_lt_iff.1 (hle.trans_lt ENNReal.ofReal_lt_top)
  let _ : IsProbabilityMeasure μ' := hπ.isProbabilityMeasure_right
  exact shiftedRenyiDiv_le hle

/-- The deterministic radial mean-shrinkage factor $c^*(s, m) = \max(0, 1 - s / m)$ (equal to `0`
at `m = 0`). -/
noncomputable def shiftedGaussianShrinkage (s m : ℝ) : ℝ :=
  if m = 0 then 0 else max 0 (1 - s / m)

/-- Definitional expansion of `InformationTheory.shiftedGaussianShrinkage`. -/
theorem shiftedGaussianShrinkage_def (s m : ℝ) :
    shiftedGaussianShrinkage s m = if m = 0 then 0 else max 0 (1 - s / m) := by
  rfl

/-- At `m = 0`, `shiftedGaussianShrinkage s 0 = 0`. -/
@[simp, grind =]
theorem shiftedGaussianShrinkage_zero (s : ℝ) : shiftedGaussianShrinkage s 0 = 0 := by
  simp [shiftedGaussianShrinkage_def]

/-- For `m > 0`, `shiftedGaussianShrinkage s m = max 0 (1 - s / m)`. -/
@[simp]
theorem shiftedGaussianShrinkage_of_pos {s m : ℝ} (hm : 0 < m) :
    shiftedGaussianShrinkage s m = max 0 (1 - s / m) := by
  rw [shiftedGaussianShrinkage_def, ite_eq_right_iff.2 fun h ↦ (hm.ne' h).elim]

/-- Acting on a vector `x` in a normed space, `shiftedGaussianShrinkage s ‖x‖ • x` agrees
unconditionally with `max 0 (1 - s / ‖x‖) • x`. -/
theorem shiftedGaussianShrinkage_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (x : E) :
    shiftedGaussianShrinkage s ‖x‖ • x = max 0 (1 - s / ‖x‖) • x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [shiftedGaussianShrinkage_of_pos (norm_pos_iff.2 hx)]

/-- For `0 ≤ s`, the shrunk vector `shiftedGaussianShrinkage s ‖x‖ • x` has norm
`max 0 (‖x‖ - s)`. -/
theorem norm_shiftedGaussianShrinkage_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 ≤ s) (x : E) :
    ‖shiftedGaussianShrinkage s ‖x‖ • x‖ = max 0 (‖x‖ - s) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hs]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [shiftedGaussianShrinkage_of_pos hx_pos, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left 0 _), max_mul_of_nonneg _ _ hx_pos.le, zero_mul, sub_mul, one_mul,
      div_mul_cancel₀ s hx_pos.ne']

/-- For `0 ≤ s`, the displacement `x - shiftedGaussianShrinkage s ‖x‖ • x` has norm
`min ‖x‖ s`. -/
theorem norm_sub_shiftedGaussianShrinkage_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℝ} (hs : 0 ≤ s) (x : E) :
    ‖x - shiftedGaussianShrinkage s ‖x‖ • x‖ = min ‖x‖ s := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hs]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    set c : ℝ := max 0 (1 - s / ‖x‖)
    have hc_le : c ≤ 1 := max_le zero_le_one (sub_le_self 1 (div_nonneg hs hx_pos.le))
    have hvec : x - shiftedGaussianShrinkage s ‖x‖ • x = (1 - c) • x := by
      rw [shiftedGaussianShrinkage_of_pos hx_pos, sub_smul, one_smul]
    have hcx : c * ‖x‖ = max 0 (‖x‖ - s) := by
      rw [max_mul_of_nonneg _ _ hx_pos.le, zero_mul, sub_mul, one_mul,
        div_mul_cancel₀ s hx_pos.ne']
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hc_le), sub_mul, one_mul,
      hcx]
    rcases le_total ‖x‖ s with hxs | hsx
    · rw [max_eq_left (sub_nonpos.2 hxs), sub_zero, min_eq_left hxs]
    · rw [max_eq_right (sub_nonneg.2 hsx), sub_sub_cancel, min_eq_right hsx]

/-- The *Altschuler–Chewi conjecture* at Rényi order `q` for isotropic Gaussians: for every
dimension `d : ℕ`, mean `x ∈ ℝ^d`, standard deviation `σ > 0`, and shift budget `w ≥ 0`, the
`psiOrlicz 2`-shifted Rényi divergence between $\mathcal{N}(x, \sigma^2 I_d)$ and
$\mathcal{N}(0, \sigma^2 I_d)$ equals $\frac{q (\|x\| - w\sqrt{\log 2})_+^2}{2\sigma^2}$. -/
def AltschulerChewiConjectureAt (q : ℝ) : Prop :=
  ∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {σ w : ℝ}, 0 < σ → 0 ≤ w →
    shiftedRenyiDiv (ENNReal.ofReal q) (ProbabilityTheory.psiOrlicz 2) w
      (ProbabilityTheory.multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
    ENNReal.ofReal (q * (max 0 (‖x‖ - w * Real.sqrt (Real.log 2))) ^ 2 / (2 * σ ^ 2))

/-- Definitional expansion of `InformationTheory.AltschulerChewiConjectureAt`. -/
theorem altschulerChewiConjectureAt_def (q : ℝ) :
    AltschulerChewiConjectureAt q =
      (∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {σ w : ℝ}, 0 < σ → 0 ≤ w →
        shiftedRenyiDiv (ENNReal.ofReal q) (ProbabilityTheory.psiOrlicz 2) w
          (ProbabilityTheory.multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        ENNReal.ofReal (q * (max 0 (‖x‖ - w * Real.sqrt (Real.log 2))) ^ 2 / (2 * σ ^ 2))) := by
  rfl

/-- Equivalence characterization of `InformationTheory.AltschulerChewiConjectureAt`. -/
@[simp, grind =]
theorem altschulerChewiConjectureAt_iff {q : ℝ} :
    AltschulerChewiConjectureAt q ↔
      ∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {σ w : ℝ}, 0 < σ → 0 ≤ w →
        shiftedRenyiDiv (ENNReal.ofReal q) (ProbabilityTheory.psiOrlicz 2) w
          (ProbabilityTheory.multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
        ENNReal.ofReal (q * (max 0 (‖x‖ - w * Real.sqrt (Real.log 2))) ^ 2 / (2 * σ ^ 2)) := by
  rfl

end ShiftedRenyi

end InformationTheory
