module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_16834.Lemmas

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# Shifted-Disk Bohr Radius, Refined Bohr Inequality, and Harmonic Bohr Inequalities

Establishes under standard Lean axioms the exact shifted-disk Bohr radius, the sharp refined
Bohr inequality for bounded analytic functions, and the sharp quasiconformal and sense-preserving
harmonic Bohr inequalities on the shifted disks $\Omega_\gamma$ ($\gamma < 1$) from Vasudevarao
Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon for analytic and harmonic mappings on shifted
disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`), in both `shiftedTaylorCoeff` / `shiftedMajorant`
form and explicit `HasSum` power-series form:

1. **Shifted-disk Bohr radius $B_{\Omega_\gamma} = 1 / 3$**: majorant monotonicity and triangle
   bounds, the classical shifted-disk Bohr inequality up to $1 / 3$ with unimodular-constant
   equality rigidity, sharpness on `shiftedMoebiusExtremal`, and the exact evaluation
   `shiftedBohrRadius γ = 1 / 3`.
2. **Sharp refined Bohr inequality on `shiftedDisk γ`**: the shifted squared radial $L^2$ tail
   `shiftedL2Tail`, pullback and Wiener upper bounds, the refined Bohr inequality up to radius
   $1 / 3$ with unimodular-constant equality rigidity, and sharpness of $1 / 3$ on
   `shiftedMoebiusExtremal`.
3. **Sharp harmonic Bohr inequality on `shiftedDisk γ`**: the harmonic majorant bound up to radius
   $1 / (2k + 3)$ under $|g'(z)| \le k |h'(z)|$ ($k \ge 0$) with quadratic deficit bound and
   equality rigidity, and sharpness of $1 / (2k + 3)$ for $k \in [0, 1)$ via the univalent
   `Complex.maximalDilatation k`-quasiregular harmonic witnesses `shiftedHarmonicExtremal`.
4. **Sense-preserving harmonic Bohr inequality on `shiftedDisk γ`**: specialization to
   sense-preserving harmonic decompositions $h + \overline{g}$ up to the sharp radius $1 / 5$
   (establishing strict inequality $< 1$ throughout $[0, 1 / 5]$), together with sharpness of
   $1 / 5$ via univalent sense-preserving harmonic mappings.

## Main declarations

* `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.shiftedMajorant_le_one`,
  `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.shiftedMajorant_eq_one_iff`,
  `Papers.arxiv_2603_16834.bohr_shiftedDisk_hasSum`,
  `Papers.arxiv_2603_16834.exists_shiftedMoebiusExtremal_one_lt_shiftedMajorant`,
  `Papers.arxiv_2603_16834.shiftedBohrRadius_eq_one_third`.
* `Papers.arxiv_2603_16834.shiftedL2Tail`,
  `Papers.arxiv_2603_16834.shiftedL2Tail_eq_unitDiskL2Tail_comp_fromUnitDisk`,
  `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.shiftedMajorant_add_shiftedL2Tail_le_one`,
  `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.shiftedMajorant_add_shiftedL2Tail_eq_one_iff`,
  `Papers.arxiv_2603_16834.refined_bohr_shiftedDisk_hasSum`,
  `Papers.arxiv_2603_16834.exists_shiftedMoebiusExtremal_one_lt_refined_bohr`,
  `Papers.arxiv_2603_16834.exists_isBoundedAnalyticOn_one_lt_refined_bohr_hasSum`.
* `Papers.arxiv_2603_16834.shiftedMajorant_harmonic_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_add_shiftedMajorant_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_harmonic_eq_one_iff`,
  `Papers.arxiv_2603_16834.harmonic_bohr_shiftedDisk_hasSum`,
  `Papers.arxiv_2603_16834.exists_shiftedHarmonicExtremal_one_lt_harmonic_bohr`,
  `Papers.arxiv_2603_16834.exists_harmonic_one_lt_harmonic_bohr_hasSum`.
* `Papers.arxiv_2603_16834.shiftedMajorant_sensePreserving_le_one`,
  `Papers.arxiv_2603_16834.shiftedMajorant_sensePreserving_lt_one`,
  `Papers.arxiv_2603_16834.sensePreserving_bohr_shiftedDisk_hasSum`,
  `Papers.arxiv_2603_16834.exists_shiftedHarmonicExtremal_one_lt_sensePreserving_bohr`,
  `Papers.arxiv_2603_16834.exists_sensePreserving_one_lt_bohr_hasSum`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* Shifted-disk Bohr radius $B_{\Omega_\gamma}$ (Section 2, lines 166–170):
  `IsBoundedAnalyticOn.shiftedMajorant_le_one`, `IsBoundedAnalyticOn.shiftedMajorant_eq_one_iff`,
  `bohr_shiftedDisk_hasSum`, `exists_shiftedMoebiusExtremal_one_lt_shiftedMajorant`,
  `shiftedBohrRadius_eq_one_third`.
* `\label{th0}` (Section 2, lines 204–206; Section 3 proof, lines 236–278): `shiftedL2Tail`,
  `IsBoundedAnalyticOn.shiftedMajorant_add_shiftedL2Tail_le_one`,
  `refined_bohr_shiftedDisk_hasSum`, `exists_shiftedMoebiusExtremal_one_lt_refined_bohr`,
  `exists_isBoundedAnalyticOn_one_lt_refined_bohr_hasSum`.
* `\label{th1}` (Section 2, lines 209–212; Section 3 proof, lines 279–315):
  `shiftedMajorant_harmonic_le_one`, `shiftedMajorant_add_shiftedMajorant_le_one`,
  `harmonic_bohr_shiftedDisk_hasSum`, `exists_shiftedHarmonicExtremal_one_lt_harmonic_bohr`,
  `exists_harmonic_one_lt_harmonic_bohr_hasSum`.
* First unlabelled `\begin{cor}` (Section 2, lines 214–217):
  `shiftedMajorant_sensePreserving_le_one`, `shiftedMajorant_sensePreserving_lt_one`,
  `sensePreserving_bohr_shiftedDisk_hasSum`,
  `exists_shiftedHarmonicExtremal_one_lt_sensePreserving_bohr`,
  `exists_sensePreserving_one_lt_bohr_hasSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate Real

/-! ### 1. Shifted-Disk Bohr Radius $B_{\Omega_\gamma} = 1 / 3$ -/

section ShiftedBohrRadius

/-- At $\rho = 0$, `shiftedMajorant γ f 0` equals `‖f (shiftedCenter γ)‖`. -/
theorem shiftedMajorant_zero_right (γ : ℝ) (f : ℂ → ℂ) :
    shiftedMajorant γ f 0 = ‖f (shiftedCenter γ)‖ := by
  rw [shiftedMajorant_def]
  have hrew : (fun n : ℕ ↦ (‖shiftedTaylorCoeff γ f n‖ / (1 - γ) ^ n) * (0 : ℝ) ^ n) =
      fun n : ℕ ↦ if n = 0 then ‖f (shiftedCenter γ)‖ else 0 := by
    ext n
    rcases n with _ | n <;> simp
  rw [hrew, tsum_ite_eq]

/-- Nonnegativity of `shiftedMajorant γ f ρ` for $\gamma < 1$ and $\rho \ge 0$. -/
theorem shiftedMajorant_nonneg {γ ρ : ℝ} (hγ : γ < 1) (f : ℂ → ℂ) (hρ : 0 ≤ ρ) :
    0 ≤ shiftedMajorant γ f ρ := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ
  exact tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hden.le n)) (pow_nonneg hρ n)

/-- Congruence of `shiftedMajorant` under equality on `shiftedDisk γ` ($\gamma < 1$). -/
theorem shiftedMajorant_congr {γ : ℝ} (hγ : γ < 1) {f₁ f₂ : ℂ → ℂ}
    (h : Set.EqOn f₁ f₂ (shiftedDisk γ)) (ρ : ℝ) :
    shiftedMajorant γ f₁ ρ = shiftedMajorant γ f₂ ρ := by
  simp_rw [shiftedMajorant_def, shiftedTaylorCoeff_congr hγ h]

/-- Radial monotonicity of `shiftedMajorant γ f` on $[0, 1)$ for $\gamma < 1$ and $f$ complex
differentiable on `shiftedDisk γ`. -/
theorem shiftedMajorant_mono {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ < 1) :
    shiftedMajorant γ f ρ₁ ≤ shiftedMajorant γ f ρ₂ := by
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf,
    shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf]
  exact Complex.bohrMajorant_mono
    (hf.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ))
    hρ₁ hρ₁₂ hρ₂

/-- Pointwise triangle inequality `‖f z‖ ≤ shiftedMajorant γ f ‖toUnitDisk γ z‖` on
`shiftedDisk γ` ($\gamma < 1$). -/
theorem norm_apply_le_shiftedMajorant {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    ‖f z‖ ≤ shiftedMajorant γ f ‖toUnitDisk γ z‖ := by
  have hξ : toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_toUnitDisk_unitDisk hγ hz
  have hcomp : DifferentiableOn ℂ (f ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hf.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf]
  simpa only [Function.comp_apply, fromUnitDisk_toUnitDisk hγ.ne] using
    Complex.norm_apply_le_bohrMajorant hcomp hξ

/-- Classical Bohr inequality on `shiftedDisk γ`: for $\gamma < 1$,
$f \in \mathcal{B}(\Omega_\gamma)$, and $0 \le \rho \le 1 / 3$, `shiftedMajorant γ f ρ ≤ 1`. -/
theorem IsBoundedAnalyticOn.shiftedMajorant_le_one {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ ≤ 1 := by
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf.differentiableOn]
  exact ((isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hf).bohrMajorant_le_one hρ0 hρ3

/-- Strict shifted-disk Bohr inequality on $0 \le \rho \le 1 / 3$ whenever `‖f z‖ < 1` throughout
`shiftedDisk γ` ($\gamma < 1$). -/
theorem IsBoundedAnalyticOn.shiftedMajorant_lt_one_of_norm_lt_one {γ ρ : ℝ} (hγ : γ < 1)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hlt : ∀ z ∈ shiftedDisk γ, ‖f z‖ < 1) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ < 1 := by
  have hself : Complex.IsUnitDiscSelfMap (f ∘ fromUnitDisk γ) :=
    ⟨((isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hf).differentiableOn,
      fun ξ hξ ↦ mem_ball_zero_iff.mpr (hlt _ (mapsTo_fromUnitDisk_shiftedDisk hγ hξ))⟩
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf.differentiableOn]
  exact hself.bohrMajorant_lt_one hρ0 hρ3

/-- Equality characterization in the shifted-disk Bohr inequality on $0 \le \rho \le 1 / 3$
($\gamma < 1$): `shiftedMajorant γ f ρ = 1` holds if and only if `f` agrees on `shiftedDisk γ` with
a unimodular constant. -/
theorem IsBoundedAnalyticOn.shiftedMajorant_eq_one_iff {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisk γ) := by
  have hcomp : Complex.IsBoundedByOneOnDisc (f ∘ fromUnitDisk γ) :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hf
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ hf.differentiableOn,
    hcomp.bohrMajorant_eq_one_iff hρ0 hρ3]
  constructor
  · rintro ⟨h0, heq⟩
    refine ⟨f (shiftedCenter γ), ?_, fun z hz ↦ ?_⟩
    · simpa only [Function.comp_apply, fromUnitDisk_zero_right] using h0
    · have hval := heq (mapsTo_toUnitDisk_unitDisk hγ hz)
      simpa only [Function.comp_apply, Function.const_apply, fromUnitDisk_toUnitDisk hγ.ne,
        fromUnitDisk_zero_right] using hval
  · rintro ⟨c, hc1, heq⟩
    have hc0 : f (shiftedCenter γ) = c := heq (shiftedCenter_mem_shiftedDisk hγ)
    refine ⟨?_, fun ξ hξ ↦ ?_⟩
    · simpa only [Function.comp_apply, fromUnitDisk_zero_right, hc0] using hc1
    · simp only [Function.comp_apply, Function.const_apply, fromUnitDisk_zero_right, hc0]
      exact heq (mapsTo_fromUnitDisk_shiftedDisk hγ hξ)

/-- Explicit `HasSum` form of the shifted-disk Bohr inequality: if $\gamma < 1$ and
$f(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in \mathcal{B}(\Omega_\gamma)$, then
$\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n \le 1$ for $0 \le \rho \le 1 / 3$. -/
theorem bohr_shiftedDisk_hasSum {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    ∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n ≤ 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  simpa only [shiftedMajorant_def, ha] using hf.shiftedMajorant_le_one hγ hρ0 hρ3

/-- Explicit `HasSum` equality characterization in the shifted-disk Bohr inequality on
$0 \le \rho \le 1 / 3$ ($\gamma < 1$). -/
theorem bohr_shiftedDisk_eq_one_iff_hasSum {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisk γ) := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  simpa only [shiftedMajorant_def, ha] using hf.shiftedMajorant_eq_one_iff hγ hρ0 hρ3

/-- Explicit sharpness of radius $1 / 3$ on `shiftedMoebiusExtremal γ a` for $\gamma < 1$,
$1 / 3 < \rho < 1$, and $a \in (\max(0, (1 - \rho) / (2\rho)), 1)$. -/
theorem one_lt_shiftedMajorant_shiftedMoebiusExtremal {γ ρ a : ℝ} (hγ : γ < 1)
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) (ha : a ∈ Set.Ioo (max 0 ((1 - ρ) / (2 * ρ))) 1) :
    1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ := by
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha.1
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha.2
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha_abs).differentiableOn,
    shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne]
  exact Complex.one_lt_bohrMajorant_bohrExtremal hρ3 hρ1 ha

/-- Sharpness of radius $1 / 3$ on `shiftedDisk γ` ($\gamma < 1$): for every
$\rho \in (1 / 3, 1)$, there exists $a \in (0, 1)$ such that
`1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ`. -/
theorem exists_shiftedMoebiusExtremal_one_lt_shiftedMajorant {γ ρ : ℝ} (hγ : γ < 1)
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ := by
  have hm_lt : max 0 ((1 - ρ) / (2 * ρ)) < 1 :=
    max_lt zero_lt_one ((div_lt_one (by linarith)).mpr (by linarith))
  set a : ℝ := (max 0 ((1 - ρ) / (2 * ρ)) + 1) / 2
  have ha_mem : a ∈ Set.Ioo (max 0 ((1 - ρ) / (2 * ρ))) 1 :=
    ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha_mem.1
  exact ⟨a, ⟨ha0, ha_mem.2⟩, one_lt_shiftedMajorant_shiftedMoebiusExtremal hγ hρ3 hρ1 ha_mem⟩

/-- Exact evaluation of the shifted-disk Bohr radius: for every $\gamma < 1$,
$B_{\Omega_\gamma} = 1 / 3$. -/
theorem shiftedBohrRadius_eq_one_third {γ : ℝ} (hγ : γ < 1) :
    shiftedBohrRadius γ = 1 / 3 := by
  let S : Set ℝ := {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f → shiftedMajorant γ f ρ ≤ 1}
  have hmem_third : (1 / 3 : ℝ) ∈ S :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ hf ↦ hf.shiftedMajorant_le_one hγ (by norm_num) le_rfl⟩
  rw [shiftedBohrRadius_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨1 / 3, hmem_third⟩ (fun ρ hρ ↦ ?_)
    fun w hw ↦ ⟨1 / 3, hmem_third, hw⟩
  by_contra! hgt
  obtain ⟨a, ha, hlt⟩ := exists_shiftedMoebiusExtremal_one_lt_shiftedMajorant hγ hgt hρ.1.2
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha.1]; exact ha.2
  exact (hlt.trans_le (hρ.2 _ (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha_abs))).false

end ShiftedBohrRadius

/-! ### 2. Sharp Refined Bohr Inequality on `shiftedDisk γ` -/

section RefinedBohrInequality

/-- Squared radial $L^2$ tail
$\sum_{n=1}^\infty (|a_n| / (1 - \gamma)^n)^2 \rho^{2n}$ of the shifted Taylor expansion of `f`
around `shiftedCenter γ`. -/
noncomputable def shiftedL2Tail (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1))

/-- Definitional formula for `shiftedL2Tail`. -/
theorem shiftedL2Tail_def (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedL2Tail γ f ρ =
      ∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1)) :=
  rfl

/-- `shiftedL2Tail γ f ρ` is always nonnegative. -/
theorem shiftedL2Tail_nonneg (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    0 ≤ shiftedL2Tail γ f ρ :=
  tsum_nonneg fun _ ↦ by rw [pow_mul]; positivity

/-- At $\rho = 0$, `shiftedL2Tail γ f 0 = 0`. -/
@[simp, grind =]
theorem shiftedL2Tail_zero_right (γ : ℝ) (f : ℂ → ℂ) :
    shiftedL2Tail γ f 0 = 0 := by
  simp [shiftedL2Tail_def]

/-- At $\gamma = 0$, `shiftedL2Tail 0 f ρ` coincides with `unitDiskL2Tail f ρ`. -/
@[simp]
theorem shiftedL2Tail_zero_left (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedL2Tail 0 f ρ = unitDiskL2Tail f ρ := by
  simp [shiftedL2Tail_def, unitDiskL2Tail_def]

/-- Equivalent quotient-of-squares series representation
$\sum_{n=1}^\infty (|a_n|^2 / (1 - \gamma)^{2n}) \rho^{2n}$ for `shiftedL2Tail`. -/
theorem shiftedL2Tail_eq_tsum_div_pow (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedL2Tail γ f ρ =
      ∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) *
        ρ ^ (2 * (n + 1)) := by
  rw [shiftedL2Tail_def]
  refine tsum_congr fun n ↦ ?_
  rw [div_pow, ← pow_mul, mul_comm (n + 1) 2]

/-- Congruence of `shiftedL2Tail` under equality on `shiftedDisk γ` ($\gamma < 1$). -/
theorem shiftedL2Tail_congr {γ : ℝ} (hγ : γ < 1) {f₁ f₂ : ℂ → ℂ}
    (h : Set.EqOn f₁ f₂ (shiftedDisk γ)) (ρ : ℝ) :
    shiftedL2Tail γ f₁ ρ = shiftedL2Tail γ f₂ ρ := by
  simp_rw [shiftedL2Tail_def, shiftedTaylorCoeff_congr hγ h]

/-- Pullback identity: for $\gamma < 1$ and $f$ complex differentiable on `shiftedDisk γ`,
`shiftedL2Tail γ f ρ = unitDiskL2Tail (f ∘ fromUnitDisk γ) ρ`. -/
theorem shiftedL2Tail_eq_unitDiskL2Tail_comp_fromUnitDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (ρ : ℝ) :
    shiftedL2Tail γ f ρ = unitDiskL2Tail (f ∘ fromUnitDisk γ) ρ := by
  rw [shiftedL2Tail_def, unitDiskL2Tail_def]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hf (n + 1)]

/-- Summability of the `shiftedL2Tail` series for $\gamma < 1$, $0 \le \rho < 1$, and $f$ complex
differentiable on `shiftedDisk γ`. -/
theorem summable_shiftedL2Tail {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦
      (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1)) := by
  have hcomp : DifferentiableOn ℂ (f ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hf.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hρ_abs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  exact ((summable_nat_add_iff 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hcomp hρ_abs)).congr fun n ↦ by
      rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hf (n + 1)]

/-- Radial monotonicity of `shiftedL2Tail γ f` on $[0, 1)$ for $\gamma < 1$ and $f$ complex
differentiable on `shiftedDisk γ`. -/
theorem shiftedL2Tail_mono {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ < 1) :
    shiftedL2Tail γ f ρ₁ ≤ shiftedL2Tail γ f ρ₂ :=
  (summable_shiftedL2Tail hγ hf hρ₁ (hρ₁₂.trans_lt hρ₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ₁₂ (2 * (n + 1))) (sq_nonneg _))
    (summable_shiftedL2Tail hγ hf (hρ₁.trans hρ₁₂) hρ₂)

/-- Closed form of `shiftedL2Tail γ (shiftedMoebiusExtremal γ a) ρ` for $\gamma < 1$,
$a \in [0, 1)$, and $0 \le \rho < 1$. -/
theorem shiftedL2Tail_shiftedMoebiusExtremal {γ a ρ : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedL2Tail γ (shiftedMoebiusExtremal γ a) ρ =
      (1 - a ^ 2) ^ 2 * ρ ^ 2 / (1 - a ^ 2 * ρ ^ 2) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ
  have har2_lt : (a * ρ) ^ 2 < 1 :=
    pow_lt_one₀ (mul_nonneg ha.1 hρ0)
      ((mul_le_of_le_one_right ha.1 hρ1.le).trans_lt ha.2) two_ne_zero
  rw [shiftedL2Tail_def]
  have hrew : (fun n : ℕ ↦
      (‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1))) =
      fun n : ℕ ↦ ((1 - a ^ 2) ^ 2 * ρ ^ 2) * ((a * ρ) ^ 2) ^ n := by
    ext n
    rw [norm_shiftedTaylorCoeff_shiftedMoebiusExtremal_succ hγ ha n,
      mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) hden.ne'), mul_pow (1 - a ^ 2) (a ^ n) 2,
      ← pow_mul a n 2, mul_comm n 2, pow_mul a 2 n, mul_add 2 n 1, mul_one,
      pow_add ρ (2 * n) 2, pow_mul ρ 2 n, mul_pow a ρ 2, mul_pow (a ^ 2) (ρ ^ 2) n]
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) har2_lt, mul_pow, div_eq_mul_inv]

/-- Wiener upper bound on `shiftedL2Tail`: for $\gamma < 1$, $f \in \mathcal{B}(\Omega_\gamma)$, and
$0 \le \rho < 1$,
`shiftedL2Tail γ f ρ ≤ (1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2) ^ 2 * ρ ^ 2 / (1 - ρ ^ 2)`. -/
theorem IsBoundedAnalyticOn.shiftedL2Tail_le {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedL2Tail γ f ρ ≤
      (1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2) ^ 2 * ρ ^ 2 / (1 - ρ ^ 2) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ
  have hρ2_lt : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ1 two_ne_zero
  rw [shiftedL2Tail_def]
  refine ((summable_shiftedL2Tail hγ hf.differentiableOn hρ0 hρ1).tsum_le_tsum
    (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left
      ((1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2) ^ 2 * ρ ^ 2))).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt, div_eq_mul_inv])
  have hcoeff : ‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1) ≤
      1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2 := by
    rw [div_le_iff₀ (pow_pos hden (n + 1)), mul_comm]
    exact hf.norm_shiftedTaylorCoeff_le hγ (Nat.succ_pos n)
  have hpow : ρ ^ (2 * (n + 1)) = ρ ^ 2 * (ρ ^ 2) ^ n := by
    rw [mul_add 2 n 1, mul_one, pow_add, pow_mul, mul_comm]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (pow_nonneg hden.le _)) hcoeff 2)
      (sq_nonneg ρ))
    (pow_nonneg (sq_nonneg ρ) n)

private lemma refined_bohr_cubic_deficit {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ +
      (1 / (1 + ‖shiftedTaylorCoeff γ f 0‖) + ρ / (1 - ρ)) * shiftedL2Tail γ f ρ ≤
      1 - (1 - ‖shiftedTaylorCoeff γ f 0‖) ^ 3 * (5 + ‖shiftedTaylorCoeff γ f 0‖) / 16 := by
  set a₀ : ℝ := ‖shiftedTaylorCoeff γ f 0‖
  have ha₀0 : 0 ≤ a₀ := norm_nonneg _
  have h1pa : 0 < 1 + a₀ := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hmaj_mono : shiftedMajorant γ f ρ ≤ shiftedMajorant γ f (1 / 3) :=
    shiftedMajorant_mono hγ hf.differentiableOn hρ0 hρ3 (by norm_num)
  have htail_mono : shiftedL2Tail γ f ρ ≤ shiftedL2Tail γ f (1 / 3) :=
    shiftedL2Tail_mono hγ hf.differentiableOn hρ0 hρ3 (by norm_num)
  have hweight_le : 1 / (1 + a₀) + ρ / (1 - ρ) ≤ 1 / (1 + a₀) + 1 / 2 := by
    have hfrac : ρ / (1 - ρ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h1mρ two_pos]
      linarith
    linarith
  have hprod_mono : (1 / (1 + a₀) + ρ / (1 - ρ)) * shiftedL2Tail γ f ρ ≤
      (1 / (1 + a₀) + 1 / 2) * shiftedL2Tail γ f (1 / 3) :=
    mul_le_mul hweight_le htail_mono (shiftedL2Tail_nonneg γ f ρ) (by positivity)
  have hmaj_third : shiftedMajorant γ f (1 / 3) ≤ a₀ + (1 - a₀ ^ 2) / 2 := by
    rw [shiftedMajorant_eq_norm_center_add_tsum hγ hf.differentiableOn
      (by norm_num) (by norm_num)]
    have hw := tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_wiener hγ hf
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    have ha₀_eq : ‖f (shiftedCenter γ)‖ = a₀ := by simp [a₀]
    rw [ha₀_eq] at hw ⊢
    linarith [show (1 - a₀ ^ 2) * (1 / 3 : ℝ) / (1 - 1 / 3) = (1 - a₀ ^ 2) / 2 by ring]
  have htail_third : shiftedL2Tail γ f (1 / 3) ≤ (1 - a₀ ^ 2) ^ 2 / 8 := by
    refine (hf.shiftedL2Tail_le hγ (by norm_num) (by norm_num)).trans_eq ?_
    change (1 - a₀ ^ 2) ^ 2 * (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ) ^ 2) = (1 - a₀ ^ 2) ^ 2 / 8
    ring
  have hprod_third : (1 / (1 + a₀) + 1 / 2) * shiftedL2Tail γ f (1 / 3) ≤
      (1 / (1 + a₀) + 1 / 2) * ((1 - a₀ ^ 2) ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left htail_third (by positivity)
  have hident : a₀ + (1 - a₀ ^ 2) / 2 + (1 / (1 + a₀) + 1 / 2) * ((1 - a₀ ^ 2) ^ 2 / 8) =
      1 - (1 - a₀) ^ 3 * (5 + a₀) / 16 := by
    field_simp [h1pa.ne']
    ring
  linarith

/-- Sharp refined Bohr inequality on `shiftedDisk γ`: for $\gamma < 1$,
$f \in \mathcal{B}(\Omega_\gamma)$, and $0 \le \rho \le 1 / 3$,
`shiftedMajorant γ f ρ + (1 / (1 + ‖shiftedTaylorCoeff γ f 0‖) + ρ / (1 - ρ)) *
shiftedL2Tail γ f ρ ≤ 1`. -/
theorem IsBoundedAnalyticOn.shiftedMajorant_add_shiftedL2Tail_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ +
      (1 / (1 + ‖shiftedTaylorCoeff γ f 0‖) + ρ / (1 - ρ)) * shiftedL2Tail γ f ρ ≤ 1 := by
  have ha₀1 : ‖shiftedTaylorCoeff γ f 0‖ ≤ 1 := by
    rw [shiftedTaylorCoeff_zero]
    exact hf.norm_le_one (shiftedCenter_mem_shiftedDisk hγ)
  have hdef : 0 ≤
      (1 - ‖shiftedTaylorCoeff γ f 0‖) ^ 3 * (5 + ‖shiftedTaylorCoeff γ f 0‖) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ha₀1) 3) (by positivity)) (by positivity)
  linarith [refined_bohr_cubic_deficit hγ hf hρ0 hρ3]

/-- Equality characterization in the refined Bohr inequality on `shiftedDisk γ` ($\gamma < 1$,
$0 \le \rho \le 1 / 3$): equality holds if and only if `f` agrees on `shiftedDisk γ` with a
unimodular constant. -/
theorem IsBoundedAnalyticOn.shiftedMajorant_add_shiftedL2Tail_eq_one_iff {γ ρ : ℝ} (hγ : γ < 1)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    shiftedMajorant γ f ρ +
        (1 / (1 + ‖shiftedTaylorCoeff γ f 0‖) + ρ / (1 - ρ)) * shiftedL2Tail γ f ρ = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisk γ) := by
  constructor
  · intro heq
    have hcub := refined_bohr_cubic_deficit hγ hf hρ0 hρ3
    rw [heq] at hcub
    have hpos5 : 0 < 5 + ‖shiftedTaylorCoeff γ f 0‖ := by positivity
    have ha₀1 : ‖f (shiftedCenter γ)‖ ≤ 1 := hf.norm_le_one (shiftedCenter_mem_shiftedDisk hγ)
    have hpow_le : (1 - ‖f (shiftedCenter γ)‖) ^ 3 ≤ 0 := by
      rw [shiftedTaylorCoeff_zero] at hcub hpos5
      nlinarith [hcub, hpos5]
    have hnorm1 : ‖f (shiftedCenter γ)‖ = 1 := by
      by_contra hne
      have hpos : 0 < (1 - ‖f (shiftedCenter γ)‖) ^ 3 :=
        pow_pos (sub_pos.mpr (lt_of_le_of_ne ha₀1 hne)) 3
      linarith
    exact ⟨f (shiftedCenter γ), hnorm1,
      hf.eqOn_const_of_norm_eq_one_shiftedDisk (shiftedCenter_mem_shiftedDisk hγ) hnorm1⟩
  · rintro ⟨c, hc1, heq⟩
    have hmaj1 : shiftedMajorant γ f ρ = 1 :=
      (hf.shiftedMajorant_eq_one_iff hγ hρ0 hρ3).mpr ⟨c, hc1, heq⟩
    have htail0 : shiftedL2Tail γ f ρ = 0 := by
      rw [shiftedL2Tail_congr hγ heq, shiftedL2Tail_def]
      have hconst : ∀ n : ℕ, shiftedTaylorCoeff γ (Function.const ℂ c) (n + 1) = 0 := fun n ↦ by
        change (Nat.factorial (n + 1) : ℂ)⁻¹ *
          iteratedDeriv (n + 1) (fun _ : ℂ ↦ c) (shiftedCenter γ) = 0
        rw [iteratedDeriv_const]
        simp
      simp [hconst]
    rw [hmaj1, htail0, mul_zero, add_zero]

/-- Explicit `HasSum` form of the sharp refined Bohr inequality on `shiftedDisk γ`: if
$\gamma < 1$ and $f(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in
\mathcal{B}(\Omega_\gamma)$, then for $0 \le \rho \le 1 / 3$,
$\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n +
(1 / (1 + |a_0|) + \rho / (1 - \rho)) \sum_{n=1}^\infty (|a_n| / (1 - \gamma)^n)^2 \rho^{2n}
\le 1$. -/
theorem refined_bohr_shiftedDisk_hasSum {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
      (1 / (1 + ‖a 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, (‖a (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  simpa only [shiftedMajorant_def, shiftedL2Tail_def, ha] using
    hf.shiftedMajorant_add_shiftedL2Tail_le_one hγ hρ0 hρ3

/-- Companion `HasSum` form of the refined Bohr inequality written with
`‖a (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))`. -/
theorem refined_bohr_shiftedDisk_div_pow_hasSum {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
      (1 / (1 + ‖a 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, (‖a (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (2 * (n + 1))) ≤ 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  simpa only [shiftedMajorant_def, shiftedL2Tail_eq_tsum_div_pow, ha] using
    hf.shiftedMajorant_add_shiftedL2Tail_le_one hγ hρ0 hρ3

/-- Explicit sharpness of radius $1 / 3$ in the refined Bohr inequality on
`shiftedMoebiusExtremal γ a` for $\gamma < 1$, $1 / 3 < \rho < 1$, and
$a \in (\max(0, (1 - \rho) / (2\rho)), 1)$. -/
theorem one_lt_refined_bohr_shiftedMoebiusExtremal {γ ρ a : ℝ} (hγ : γ < 1)
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) (ha : a ∈ Set.Ioo (max 0 ((1 - ρ) / (2 * ρ))) 1) :
    1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
      (1 / (1 + ‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) 0‖) + ρ / (1 - ρ)) *
        shiftedL2Tail γ (shiftedMoebiusExtremal γ a) ρ := by
  have hmaj : 1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ :=
    one_lt_shiftedMajorant_shiftedMoebiusExtremal hγ hρ3 hρ1 ha
  have hρ0 : 0 ≤ ρ := by linarith
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hweight_nn :
      0 ≤ 1 / (1 + ‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) 0‖) + ρ / (1 - ρ) :=
    add_nonneg (by positivity) (div_nonneg hρ0 h1mρ.le)
  have hextra_nn : 0 ≤
      (1 / (1 + ‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) 0‖) + ρ / (1 - ρ)) *
        shiftedL2Tail γ (shiftedMoebiusExtremal γ a) ρ :=
    mul_nonneg hweight_nn (shiftedL2Tail_nonneg _ _ _)
  linarith

/-- Sharpness of radius $1 / 3$ in the refined Bohr inequality on `shiftedDisk γ` ($\gamma < 1$):
for every $\rho \in (1 / 3, 1)$, there exists $a \in (0, 1)$ such that
`shiftedMoebiusExtremal γ a` strictly exceeds $1$ in the refined Bohr functional. -/
theorem exists_shiftedMoebiusExtremal_one_lt_refined_bohr {γ ρ : ℝ} (hγ : γ < 1)
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
        (1 / (1 + ‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) 0‖) + ρ / (1 - ρ)) *
          shiftedL2Tail γ (shiftedMoebiusExtremal γ a) ρ := by
  have hm_lt : max 0 ((1 - ρ) / (2 * ρ)) < 1 :=
    max_lt zero_lt_one ((div_lt_one (by linarith)).mpr (by linarith))
  set a : ℝ := (max 0 ((1 - ρ) / (2 * ρ)) + 1) / 2
  have ha_mem : a ∈ Set.Ioo (max 0 ((1 - ρ) / (2 * ρ))) 1 :=
    ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha_mem.1
  exact ⟨a, ⟨ha0, ha_mem.2⟩, one_lt_refined_bohr_shiftedMoebiusExtremal hγ hρ3 hρ1 ha_mem⟩

/-- Explicit `HasSum` sharpness of radius $1 / 3$ in the refined Bohr inequality on
`shiftedDisk γ` ($\gamma < 1$): for every $\rho \in (1 / 3, 1)$, there exists a univalent
bounded analytic function $f \in \mathcal{B}(\Omega_\gamma)$ with explicit shifted power series
violating the refined Bohr bound at $\rho$. -/
theorem exists_isBoundedAnalyticOn_one_lt_refined_bohr_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ),
      IsBoundedAnalyticOn (shiftedDisk γ) f ∧
      Set.InjOn f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z)) ∧
      1 < (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (1 / (1 + ‖a 0‖) + ρ / (1 - ρ)) *
          (∑' n : ℕ, (‖a (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1))) := by
  obtain ⟨r, hr, hlt⟩ := exists_shiftedMoebiusExtremal_one_lt_refined_bohr hγ hρ3 hρ1
  have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  let f : ℂ → ℂ := shiftedMoebiusExtremal γ r
  let a : ℕ → ℂ := fun n ↦
    if n = 0 then (r : ℂ)
    else -((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (n - 1) * (1 - (γ : ℂ)) ^ n
  have hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z) :=
    fun _ hz ↦ hasSum_shiftedMoebiusExtremal hγ hr_abs hz
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  change 1 < shiftedMajorant γ f ρ +
    (1 / (1 + ‖shiftedTaylorCoeff γ f 0‖) + ρ / (1 - ρ)) * shiftedL2Tail γ f ρ at hlt
  refine ⟨f, a, isBoundedAnalyticOn_shiftedMoebiusExtremal hγ hr_abs,
    injOn_shiftedMoebiusExtremal hγ hr_abs, hsum, ?_⟩
  simpa only [shiftedMajorant_def, shiftedL2Tail_def, ha] using hlt

end RefinedBohrInequality

/-! ### 3. Sharp Bohr Inequality for Harmonic Mappings on `shiftedDisk γ` -/

section HarmonicBohrInequality

/-- Summability of the positive-degree shifted majorant tail for $\gamma < 1$, $0 \le \rho < 1$,
and $g$ complex differentiable on `shiftedDisk γ`. -/
theorem summable_shiftedTaylorCoeff_succ_div_pow {γ ρ : ℝ} (hγ : γ < 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (shiftedDisk γ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) :=
  (summable_nat_add_iff 1).mpr (summable_shiftedMajorant hγ hg hρ0 hρ1)

private lemma harmonic_bohr_quadratic_deficit {γ k ρ : ℝ} (hγ : γ < 1) (hk : 0 ≤ k)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤
      1 - (1 - ‖h (shiftedCenter γ)‖) ^ 2 / 2 := by
  set ρ₀ : ℝ := 1 / (2 * k + 3)
  have h2k3 : 0 < 2 * k + 3 := by linarith
  have hρ₀0 : 0 ≤ ρ₀ := div_nonneg zero_le_one h2k3.le
  have hρ₀1 : ρ₀ < 1 := (div_lt_one h2k3).mpr (by linarith)
  have hden : 0 < 1 - γ := sub_pos.mpr hγ
  have hmaj_mono : shiftedMajorant γ h ρ ≤ shiftedMajorant γ h ρ₀ :=
    shiftedMajorant_mono hγ hh.differentiableOn hρ0 hρ hρ₀1
  have hg_mono :
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤
      ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ₀ ^ (n + 1) :=
    (summable_shiftedTaylorCoeff_succ_div_pow hγ hg hρ0 (hρ.trans_lt hρ₀1)).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ (n + 1))
        (div_nonneg (norm_nonneg _) (pow_nonneg hden.le (n + 1))))
      (summable_shiftedTaylorCoeff_succ_div_pow hγ hg hρ₀0 hρ₀1)
  have hh_tail := tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_wiener hγ hh hρ₀0 hρ₀1
  have hg_tail := tsum_norm_shiftedTaylorCoeff_succ_le_wiener hγ hh hg hk hdil hρ₀0 hρ₀1
  rw [shiftedMajorant_eq_norm_center_add_tsum hγ hh.differentiableOn hρ₀0 hρ₀1] at hmaj_mono
  set a₀ : ℝ := ‖h (shiftedCenter γ)‖
  have h1mρ₀ : 1 - ρ₀ ≠ 0 := (sub_pos.mpr hρ₀1).ne'
  have hident : a₀ + (1 - a₀ ^ 2) * ρ₀ / (1 - ρ₀) + k * (1 - a₀ ^ 2) * ρ₀ / (1 - ρ₀) =
      1 - (1 - a₀) ^ 2 / 2 := by
    have hρ₀_frac : (1 + k) * ρ₀ / (1 - ρ₀) = 1 / 2 := by
      rw [div_eq_div_iff h1mρ₀ two_ne_zero]
      dsimp only [ρ₀]
      field_simp [h2k3.ne']
      ring
    calc
      a₀ + (1 - a₀ ^ 2) * ρ₀ / (1 - ρ₀) + k * (1 - a₀ ^ 2) * ρ₀ / (1 - ρ₀)
          = a₀ + (1 - a₀ ^ 2) * ((1 + k) * ρ₀ / (1 - ρ₀)) := by ring
      _ = a₀ + (1 - a₀ ^ 2) * (1 / 2) := by rw [hρ₀_frac]
      _ = 1 - (1 - a₀) ^ 2 / 2 := by ring
  linarith

/-- Sharp harmonic Bohr inequality on `shiftedDisk γ`: for $\gamma < 1$, $k \ge 0$,
$h \in \mathcal{B}(\Omega_\gamma)$, $g$ complex differentiable on `shiftedDisk γ` with
$|g'(z)| \le k |h'(z)|$ throughout `shiftedDisk γ`, and $0 \le \rho \le 1 / (2k + 3)$,
`shiftedMajorant γ h ρ + ∑' n, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)
≤ 1`. -/
theorem shiftedMajorant_harmonic_le_one {γ k ρ : ℝ} (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤ 1 := by
  linarith [harmonic_bohr_quadratic_deficit hγ hk hh hg hdil hρ0 hρ,
    sq_nonneg (1 - ‖h (shiftedCenter γ)‖)]

/-- Normalized co-analytic form of `shiftedMajorant_harmonic_le_one`: when additionally
`g (shiftedCenter γ) = 0`, `shiftedMajorant γ h ρ + shiftedMajorant γ g ρ ≤ 1` for
$0 \le \rho \le 1 / (2k + 3)$. -/
theorem shiftedMajorant_add_shiftedMajorant_le_one {γ k ρ : ℝ} (hγ : γ < 1) (hk : 0 ≤ k)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ)) (hg0 : g (shiftedCenter γ) = 0)
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ + shiftedMajorant γ g ρ ≤ 1 := by
  have h2k3 : 0 < 2 * k + 3 := by linarith
  have hρ1 : ρ < 1 := hρ.trans_lt ((div_lt_one h2k3).mpr (by linarith))
  rw [shiftedMajorant_eq_norm_center_add_tsum hγ hg hρ0 hρ1, hg0, norm_zero, zero_add]
  exact shiftedMajorant_harmonic_le_one hγ hk hh hg hdil hρ0 hρ

/-- Equality characterization in `shiftedMajorant_harmonic_le_one` ($\gamma < 1$, $k \ge 0$,
$0 \le \rho \le 1 / (2k + 3)$): equality holds if and only if $h$ agrees on `shiftedDisk γ` with a
unimodular constant. -/
theorem shiftedMajorant_harmonic_eq_one_iff {γ k ρ : ℝ} (hγ : γ < 1) (hk : 0 ≤ k) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 * k + 3)) :
    shiftedMajorant γ h ρ +
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn h (Function.const ℂ c) (shiftedDisk γ) := by
  have hρ3 : ρ ≤ 1 / 3 :=
    hρ.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  constructor
  · intro heq
    have hq := harmonic_bohr_quadratic_deficit hγ hk hh hg hdil hρ0 hρ
    rw [heq] at hq
    have hnorm1 : ‖h (shiftedCenter γ)‖ = 1 := by
      by_contra hne
      have hpos : 0 < (1 - ‖h (shiftedCenter γ)‖) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      linarith
    exact ⟨h (shiftedCenter γ), hnorm1,
      hh.eqOn_const_of_norm_eq_one_shiftedDisk (shiftedCenter_mem_shiftedDisk hγ) hnorm1⟩
  · rintro ⟨c, hc1, heq⟩
    have hmaj1 : shiftedMajorant γ h ρ = 1 :=
      (hh.shiftedMajorant_eq_one_iff hγ hρ0 hρ3).mpr ⟨c, hc1, heq⟩
    have hhc : ‖h (shiftedCenter γ)‖ = 1 := by
      rw [heq (shiftedCenter_mem_shiftedDisk hγ), Function.const_apply, hc1]
    have hden : 0 < 1 - γ := sub_pos.mpr hγ
    have hρ1 : ρ < 1 := by linarith
    have hgtail_le := tsum_norm_shiftedTaylorCoeff_succ_le_wiener hγ hh hg hk hdil hρ0 hρ1
    rw [hhc] at hgtail_le
    have hgtail_nn :
        0 ≤ ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) :=
      tsum_nonneg fun _ ↦
        mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hden.le _)) (pow_nonneg hρ0 _)
    have hgtail0 :
        (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) = 0 :=
      le_antisymm (by simpa using hgtail_le) hgtail_nn
    rw [hmaj1, hgtail0, add_zero]

/-- Explicit `HasSum` form of the sharp harmonic Bohr inequality on `shiftedDisk γ`: if
$\gamma < 1$, $k \in [0, 1)$, $h(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in
\mathcal{B}(\Omega_\gamma)$, $g(z) = \sum_{n=1}^\infty b_n (z + \gamma / (1 - \gamma))^n$ on
$\Omega_\gamma$, and $|g'(z)| \le k |h'(z)|$ throughout $\Omega_\gamma$, then for
$0 \le \rho \le 1 / (2k + 3)$,
$\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n +
\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n \le 1$. -/
theorem harmonic_bohr_shiftedDisk_hasSum {γ k ρ : ℝ} (hγ : γ < 1) (hk : k ∈ Set.Ico (0 : ℝ) 1)
    {h g : ℂ → ℂ} {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 * k + 3)) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
      (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤ 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simpa only [shiftedMajorant_def, ha, hb] using
    shiftedMajorant_harmonic_le_one hγ hk.1 hh hg_diff hdil hρ0 hρ

/-- Positive-degree `HasSum` expansion of `shiftedHarmonicCoAnalytic γ a k` on `shiftedDisk γ`
($\gamma < 1$, $|a| < 1$), matching $g(z) = \sum_{n=1}^\infty b_n (z + \gamma / (1 - \gamma))^n$. -/
theorem hasSum_shiftedHarmonicCoAnalytic_succ {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) (k : ℝ)
    {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    HasSum
      (fun n : ℕ ↦
        (-(k : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ n * (1 - (γ : ℂ)) ^ (n + 1)) *
          (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1))
      (shiftedHarmonicCoAnalytic γ a k z) := by
  have hfull := hasSum_shiftedHarmonicCoAnalytic hγ ha k hz
  have hshift := (hasSum_nat_add_iff' 1).mpr hfull
  simpa [Finset.sum_range_one] using hshift

/-- Explicit sharpness of radius $1 / (2k + 3)$ on `shiftedHarmonicExtremal γ a k` for $\gamma < 1$,
$k \ge 0$, $1 / (2k + 3) < \rho < 1$, and
$a \in (\max(0, (1 - (1 + k)\rho) / ((2 + k)\rho)), 1)$. -/
theorem one_lt_harmonic_bohr_shiftedHarmonicExtremal {γ k ρ a : ℝ} (hγ : γ < 1) (hk : 0 ≤ k)
    (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1)
    (ha : a ∈ Set.Ioo (max 0 ((1 - (1 + k) * ρ) / ((2 + k) * ρ))) 1) :
    1 < shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ +
      shiftedMajorant γ (shiftedHarmonicCoAnalytic γ a k) ρ := by
  have h2k3 : 0 < 2 * k + 3 := by linarith
  have hρ_pos : 0 < ρ := (div_pos one_pos h2k3).trans hρk
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha.1
  have hden : 0 < 1 - a * ρ := by nlinarith [ha.2, hρ1]
  have h2pk_pos : 0 < (2 + k) * ρ := mul_pos (by linarith) hρ_pos
  have hlin : 0 < (2 + k) * ρ * a + (1 + k) * ρ - 1 := by
    have hgt := (div_lt_iff₀ h2pk_pos).mp ((le_max_right 0 _).trans_lt ha.1)
    linarith
  rw [shiftedMajorant_shiftedMoebiusExtremal hγ ⟨ha0.le, ha.2⟩ hρ_pos.le hρ1,
    shiftedMajorant_shiftedHarmonicCoAnalytic hγ ⟨ha0.le, ha.2⟩ hk hρ_pos.le hρ1]
  have hdiff : a + (1 - a ^ 2) * ρ / (1 - a * ρ) + k * (1 - a ^ 2) * ρ / (1 - a * ρ) - 1 =
      (1 - a) * ((2 + k) * ρ * a + (1 + k) * ρ - 1) / (1 - a * ρ) := by
    field_simp [hden.ne']
    ring
  have hquot_pos : 0 < (1 - a) * ((2 + k) * ρ * a + (1 + k) * ρ - 1) / (1 - a * ρ) :=
    div_pos (mul_pos (sub_pos.mpr ha.2) hlin) hden
  linarith

/-- Sharpness of radius $1 / (2k + 3)$ for harmonic mappings on `shiftedDisk γ` ($\gamma < 1$,
$k \in [0, 1)$): for every $\rho \in (1 / (2k + 3), 1)$, there exists $a \in (0, 1)$ such that
`h = shiftedMoebiusExtremal γ a` and `g = shiftedHarmonicCoAnalytic γ a k` form a univalent,
sense-preserving, `Complex.maximalDilatation k`-quasiregular harmonic mapping on `shiftedDisk γ`
with `1 < shiftedMajorant γ h ρ + shiftedMajorant γ g ρ`. -/
theorem exists_shiftedHarmonicExtremal_one_lt_harmonic_bohr {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)
        (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Set.InjOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      DifferentiableOn ℂ g (shiftedDisk γ) ∧
      g (shiftedCenter γ) = 0 ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      1 < shiftedMajorant γ h ρ + shiftedMajorant γ g ρ := by
  have h2k3 : 0 < 2 * k + 3 := by linarith [hk.1]
  have hρ_pos : 0 < ρ := (div_pos one_pos h2k3).trans hρk
  have h2pk_pos : 0 < (2 + k) * ρ := mul_pos (by linarith [hk.1]) hρ_pos
  have h1lt : 1 < ρ * (2 * k + 3) := (div_lt_iff₀ h2k3).mp hρk
  have hm_lt : max 0 ((1 - (1 + k) * ρ) / ((2 + k) * ρ)) < 1 :=
    max_lt zero_lt_one ((div_lt_one h2pk_pos).mpr (by linarith))
  set a : ℝ := (max 0 ((1 - (1 + k) * ρ) / ((2 + k) * ρ)) + 1) / 2
  have ha_mem : a ∈ Set.Ioo (max 0 ((1 - (1 + k) * ρ) / ((2 + k) * ρ))) 1 :=
    ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have ha0 : 0 < a := (le_max_left 0 _).trans_lt ha_mem.1
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha_mem.2
  refine ⟨a, ⟨ha0, ha_mem.2⟩, ?_⟩
  dsimp only
  rw [← shiftedHarmonicExtremal_def]
  exact ⟨harmonicOnNhd_shiftedHarmonicExtremal hγ ha_abs k,
    isSensePreservingOn_shiftedHarmonicExtremal hγ ha_abs hk,
    isQuasiregularHarmonicOn_shiftedHarmonicExtremal hγ ha_abs hk,
    injOn_shiftedHarmonicExtremal hγ ha_abs hk,
    isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha_abs,
    (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha_abs k).differentiableOn,
    shiftedHarmonicCoAnalytic_shiftedCenter hγ.ne a k,
    fun z _ ↦ norm_deriv_shiftedHarmonicCoAnalytic_eq hk.1 γ a z,
    one_lt_harmonic_bohr_shiftedHarmonicExtremal hγ hk.1 hρk hρ1 ha_mem⟩

/-- Explicit `HasSum` sharpness of radius $1 / (2k + 3)$ for harmonic mappings on `shiftedDisk γ`
($\gamma < 1$, $k \in [0, 1)$): for every $\rho \in (1 / (2k + 3), 1)$, there exist complex
analytic $h, g$ on `shiftedDisk γ` with explicit shifted power series such that $h + \overline{g}$
is univalent, sense-preserving, and `Complex.maximalDilatation k`-quasiregular harmonic on
`shiftedDisk γ`, $h \in \mathcal{B}(\Omega_\gamma)$, $|g'(z)| = k |h'(z)|$ on `shiftedDisk γ`, and
$\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n +
\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n > 1$. -/
theorem exists_harmonic_one_lt_harmonic_bohr_hasSum {γ k ρ : ℝ} (hγ : γ < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρk : 1 / (2 * k + 3) < ρ) (hρ1 : ρ < 1) :
    ∃ (h g : ℂ → ℂ) (a b : ℕ → ℂ),
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)
        (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Set.InjOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z)) ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z)) ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      1 < (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) := by
  obtain ⟨r, hr, hharm, hsense, hqr, hinj, hh_bdd, -, -, hdil_eq, hlt⟩ :=
    exists_shiftedHarmonicExtremal_one_lt_harmonic_bohr hγ hk hρk hρ1
  have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  let h : ℂ → ℂ := shiftedMoebiusExtremal γ r
  let g : ℂ → ℂ := shiftedHarmonicCoAnalytic γ r k
  let a : ℕ → ℂ := fun n ↦
    if n = 0 then (r : ℂ)
    else -((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (n - 1) * (1 - (γ : ℂ)) ^ n
  let b : ℕ → ℂ := fun n ↦
    if n = 0 then 0
    else -(k : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (n - 1) * (1 - (γ : ℂ)) ^ n
  have hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z) :=
    fun _ hz ↦ hasSum_shiftedMoebiusExtremal hγ hr_abs hz
  have hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z) :=
    fun _ hz ↦ (hasSum_shiftedHarmonicCoAnalytic_succ hγ hr_abs k hz).congr_fun fun n ↦ by
      simp [b]
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, hg0, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  have hρ0 : 0 ≤ ρ := ((div_pos one_pos (by linarith [hk.1])).trans hρk).le
  change 1 < shiftedMajorant γ h ρ + shiftedMajorant γ g ρ at hlt
  rw [shiftedMajorant_eq_norm_center_add_tsum hγ hg_diff hρ0 hρ1, hg0, norm_zero, zero_add] at hlt
  refine ⟨h, g, a, b, hharm, hsense, hqr, hinj, hh_bdd, hh_sum, hg_sum, hdil_eq, ?_⟩
  simpa only [shiftedMajorant_def, ha, hb] using hlt

end HarmonicBohrInequality

/-! ### 4. Sense-Preserving Harmonic Bohr Inequality on `shiftedDisk γ` (Radius $1 / 5$) -/

section SensePreservingBohrInequality

private lemma norm_deriv_lt_of_isSensePreservingOn_add_conj {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) Ω) :
    ∀ z ∈ Ω, ‖deriv g z‖ < ‖deriv h z‖ :=
  (Complex.isSensePreservingOn_add_conj_iff
    (fun _ hz ↦ hh.differentiableAt (hΩ.mem_nhds hz))
    (fun _ hz ↦ hg.differentiableAt (hΩ.mem_nhds hz))).mp hsense

/-- Sense-preserving harmonic Bohr inequality on `shiftedDisk γ`: for $\gamma < 1$,
$h \in \mathcal{B}(\Omega_\gamma)$, $g$ complex differentiable on `shiftedDisk γ` such that
$h + \overline{g}$ is sense-preserving on `shiftedDisk γ`, and $0 \le \rho \le 1 / 5$,
`shiftedMajorant γ h ρ + ∑' n, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)
≤ 1`. -/
theorem shiftedMajorant_sensePreserving_le_one {γ ρ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤ 1 := by
  have hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ 1 * ‖deriv h z‖ := fun z hz ↦ by
    rw [one_mul]
    exact (norm_deriv_lt_of_isSensePreservingOn_add_conj
      (isOpen_shiftedDisk γ) hh.differentiableOn hg hsense z hz).le
  exact shiftedMajorant_harmonic_le_one hγ zero_le_one hh hg hdil hρ0
    (by linarith : ρ ≤ 1 / (2 * 1 + 3))

/-- Normalized co-analytic form of `shiftedMajorant_sensePreserving_le_one`: when additionally
`g (shiftedCenter γ) = 0`, `shiftedMajorant γ h ρ + shiftedMajorant γ g ρ ≤ 1` for
$0 \le \rho \le 1 / 5$. -/
theorem shiftedMajorant_add_shiftedMajorant_sensePreserving_le_one {γ ρ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ)) (hg0 : g (shiftedCenter γ) = 0)
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ + shiftedMajorant γ g ρ ≤ 1 := by
  have hρ1 : ρ < 1 := by linarith
  rw [shiftedMajorant_eq_norm_center_add_tsum hγ hg hρ0 hρ1, hg0, norm_zero, zero_add]
  exact shiftedMajorant_sensePreserving_le_one hγ hh hg hsense hρ0 hρ5

/-- Strict sense-preserving harmonic Bohr inequality on `shiftedDisk γ` ($\gamma < 1$): because a
sense-preserving decomposition $h + \overline{g}$ has $h' \ne 0$ and hence $h$ cannot be a
unimodular constant, the majorant sum is strictly less than $1$ for every $0 \le \rho \le 1 / 5$. -/
theorem shiftedMajorant_sensePreserving_lt_one {γ ρ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    shiftedMajorant γ h ρ +
      (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) < 1 := by
  have hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ 1 * ‖deriv h z‖ := fun z hz ↦ by
    rw [one_mul]
    exact (norm_deriv_lt_of_isSensePreservingOn_add_conj
      (isOpen_shiftedDisk γ) hh.differentiableOn hg hsense z hz).le
  refine lt_of_le_of_ne (shiftedMajorant_sensePreserving_le_one hγ hh hg hsense hρ0 hρ5) ?_
  intro heq
  obtain ⟨c, -, hconst⟩ := (shiftedMajorant_harmonic_eq_one_iff hγ zero_le_one hh hg hdil hρ0
    (by linarith : ρ ≤ 1 / (2 * 1 + 3))).mp heq
  have hz₀ : shiftedCenter γ ∈ shiftedDisk γ := shiftedCenter_mem_shiftedDisk hγ
  have hdh0 : deriv h (shiftedCenter γ) = 0 := by
    rw [(eventuallyEq_of_mem ((isOpen_shiftedDisk γ).mem_nhds hz₀) hconst).deriv_eq]
    exact deriv_const (shiftedCenter γ) c
  have hlt := norm_deriv_lt_of_isSensePreservingOn_add_conj
    (isOpen_shiftedDisk γ) hh.differentiableOn hg hsense (shiftedCenter γ) hz₀
  rw [hdh0, norm_zero] at hlt
  exact (norm_nonneg _).not_gt hlt

/-- Explicit `HasSum` form of the sense-preserving harmonic Bohr inequality on `shiftedDisk γ`: if
$\gamma < 1$, $h(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in
\mathcal{B}(\Omega_\gamma)$, $g(z) = \sum_{n=1}^\infty b_n (z + \gamma / (1 - \gamma))^n$ on
$\Omega_\gamma$, and $f = h + \overline{g}$ is sense-preserving on $\Omega_\gamma$, then for
$0 \le \rho \le 1 / 5$,
$\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n +
\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n \le 1$. -/
theorem sensePreserving_bohr_shiftedDisk_hasSum {γ ρ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
      (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) ≤ 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simpa only [shiftedMajorant_def, ha, hb] using
    shiftedMajorant_sensePreserving_le_one hγ hh hg_diff hsense hρ0 hρ5

/-- Strict `HasSum` companion to `sensePreserving_bohr_shiftedDisk_hasSum` on $0 \le \rho \le 1 / 5$
($\gamma < 1$). -/
theorem sensePreserving_bohr_shiftedDisk_lt_one_hasSum {γ ρ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    {a b : ℕ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ5 : ρ ≤ 1 / 5) :
    (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
      (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) < 1 := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  obtain ⟨hg_diff, -, hb⟩ := differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum_succ hγ hg_sum
  simpa only [shiftedMajorant_def, ha, hb] using
    shiftedMajorant_sensePreserving_lt_one hγ hh hg_diff hsense hρ0 hρ5

private lemma exists_dilatation_mem_Ioo_of_one_fifth_lt {ρ : ℝ} (hρ5 : 1 / 5 < ρ) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, 1 / (2 * k + 3) < ρ := by
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  set m : ℝ := max 0 ((1 - 3 * ρ) / (2 * ρ))
  have hm_lt : m < 1 := max_lt zero_lt_one ((div_lt_one h2ρ_pos).mpr (by linarith))
  set k : ℝ := (m + 1) / 2
  have hk_gt_m : m < k := by dsimp only [k]; linarith
  have hk0 : 0 < k := (le_max_left 0 ((1 - 3 * ρ) / (2 * ρ))).trans_lt hk_gt_m
  have hk1 : k < 1 := by dsimp only [k]; linarith
  have hgt : (1 - 3 * ρ) / (2 * ρ) < k :=
    (le_max_right 0 ((1 - 3 * ρ) / (2 * ρ))).trans_lt hk_gt_m
  have h2k3 : 0 < 2 * k + 3 := by linarith
  refine ⟨k, ⟨hk0, hk1⟩, (div_lt_iff₀ h2k3).mpr ?_⟩
  have hmul := (div_lt_iff₀ h2ρ_pos).mp hgt
  linarith

/-- Sharpness of radius $1 / 5$ for sense-preserving harmonic mappings on `shiftedDisk γ`
($\gamma < 1$): for every $\rho \in (1 / 5, 1)$, there exist $a, k \in (0, 1)$ such that
`h = shiftedMoebiusExtremal γ a` and `g = shiftedHarmonicCoAnalytic γ a k` form a univalent
sense-preserving harmonic mapping on `shiftedDisk γ` with
`1 < shiftedMajorant γ h ρ + shiftedMajorant γ g ρ`. -/
theorem exists_shiftedHarmonicExtremal_one_lt_sensePreserving_bohr {γ ρ : ℝ} (hγ : γ < 1)
    (hρ5 : 1 / 5 < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ k ∈ Set.Ioo (0 : ℝ) 1,
      let h := shiftedMoebiusExtremal γ a
      let g := shiftedHarmonicCoAnalytic γ a k
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Set.InjOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      DifferentiableOn ℂ g (shiftedDisk γ) ∧
      g (shiftedCenter γ) = 0 ∧
      1 < shiftedMajorant γ h ρ + shiftedMajorant γ g ρ := by
  obtain ⟨k, hk, hρk⟩ := exists_dilatation_mem_Ioo_of_one_fifth_lt hρ5
  obtain ⟨a, ha, hharm, hsense, -, hinj, hh_bdd, hg_diff, hg0, -, hlt⟩ :=
    exists_shiftedHarmonicExtremal_one_lt_harmonic_bohr hγ ⟨hk.1.le, hk.2⟩ hρk hρ1
  exact ⟨a, ha, k, hk, hharm, hsense, hinj, hh_bdd, hg_diff, hg0, hlt⟩

/-- Explicit `HasSum` sharpness of radius $1 / 5$ for sense-preserving harmonic mappings on
`shiftedDisk γ` ($\gamma < 1$): for every $\rho \in (1 / 5, 1)$, there exist complex analytic
$h, g$ on `shiftedDisk γ` with explicit shifted power series such that $h + \overline{g}$ is
univalent, harmonic, and sense-preserving on `shiftedDisk γ`, $h \in \mathcal{B}(\Omega_\gamma)$,
and $\sum_{n=0}^\infty (|a_n| / (1 - \gamma)^n) \rho^n +
\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n > 1$. -/
theorem exists_sensePreserving_one_lt_bohr_hasSum {γ ρ : ℝ} (hγ : γ < 1)
    (hρ5 : 1 / 5 < ρ) (hρ1 : ρ < 1) :
    ∃ (h g : ℂ → ℂ) (a b : ℕ → ℂ),
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Set.InjOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z)) ∧
      (∀ z ∈ shiftedDisk γ,
        HasSum (fun n : ℕ ↦ b (n + 1) * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ (n + 1)) (g z)) ∧
      1 < (∑' n : ℕ, (‖a n‖ / (1 - γ) ^ n) * ρ ^ n) +
        (∑' n : ℕ, (‖b (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) := by
  obtain ⟨k, hk, hρk⟩ := exists_dilatation_mem_Ioo_of_one_fifth_lt hρ5
  obtain ⟨h, g, a, b, hharm, hsense, -, hinj, hh_bdd, hh_sum, hg_sum, -, hlt⟩ :=
    exists_harmonic_one_lt_harmonic_bohr_hasSum hγ ⟨hk.1.le, hk.2⟩ hρk hρ1
  exact ⟨h, g, a, b, hharm, hsense, hinj, hh_bdd, hh_sum, hg_sum, hlt⟩

end SensePreservingBohrInequality

end Papers.arxiv_2603_16834
