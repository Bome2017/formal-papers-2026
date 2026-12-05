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
# Surveyed Bohr Inequalities on the Unit Disk and Shifted Disks (Section 1, Part I)

Formalization, sharpness proofs, and sharp area-constant upgrade under standard Lean axioms for
the classical, Fournier–Ruscheweyh, and Evdoridis–Ponnusamy–Rasila background theorems surveyed in
Section 1 of Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon for analytic and
harmonic mappings on shifted disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`): classical
unit-disk and
Fournier–Ruscheweyh shifted-disk Bohr theorems and `domainBohrRadius` evaluations, the improved
area Bohr inequality (upgraded to the sharp universal constant $16 / 9 > 8 / 9$), the refined
$L^2$-tail Bohr inequality, and harmonic ($k$-dilatation and sense-preserving) shifted-disk unit
Bohr inequalities. Counterexamples and sharp repairs for the remaining Section 1 refinements live in
`Papers/arxiv_2603_16834/BackgroundSurveyRefinements.lean`.

## Main declarations

* `domainBohrRadius_unitDisk`, `IsBoundedAnalyticOn.bohrMajorant_le_one_unitDisk`,
  `one_lt_bohrMajorant_bohrExtremal_iff`, `IsBoundedAnalyticOn.bohrMajorant_le_one_shiftedDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff`,
  `domainBohrRadius_shiftedDisk`.
* `IsBoundedAnalyticOn.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_discSubdiskArea_le_one_shiftedDisk`,
  `eight_div_nine_not_maximal_in_shiftedDisk_improved_bohr`.
* `IsBoundedAnalyticOn.bohrMajorant_add_unitDiskL2Tail_le_one_shiftedDisk`,
  `bohrMajorant_add_unitDiskL2Tail_shiftedDisk_hasSum_le_one`,
  `harmonic_unitDisk_bohr_shiftedDisk`, `sensePreserving_unitDisk_bohr_shiftedDisk`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex` (Section 1, lines 85–149):
* Theorem A & Eq. (1.3) (lines 88–97): `IsBoundedAnalyticOn.bohrMajorant_le_one_unitDisk`,
  `bohrMajorant_unitDisk_hasSum_le_one`, `one_lt_bohrMajorant_bohrExtremal_iff`,
  `exists_isBoundedAnalyticOn_unitDisk_one_lt_bohrMajorant`, `domainBohrRadius_unitDisk`.
* Theorem B & Eq. (1.5) (lines 116–118): `IsBoundedAnalyticOn.bohrMajorant_le_one_shiftedDisk`,
  `bohrMajorant_shiftedDisk_hasSum_le_one`,
  `IsBoundedAnalyticOn.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff`,
  `exists_originShiftedMoebius_one_lt_bohrMajorant`, `domainBohrRadius_shiftedDisk`.
* Theorem C (lines 120–123):
  `IsBoundedAnalyticOn.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_discSubdiskArea_le_one_shiftedDisk`,
  `IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_unitDiskImageArea_le_one_shiftedDisk`,
  `eight_div_nine_not_maximal_in_shiftedDisk_improved_bohr`.
* Theorem D (lines 127–129):
  `IsBoundedAnalyticOn.bohrMajorant_add_unitDiskL2Tail_le_one_shiftedDisk`,
  `bohrMajorant_add_unitDiskL2Tail_shiftedDisk_hasSum_le_one`,
  `exists_originShiftedMoebius_one_lt_bohrMajorant_add_unitDiskL2Tail`.
* Theorem F & Corollary A (lines 143–149): `harmonic_unitDisk_bohr_shiftedDisk`,
  `harmonic_unitDisk_bohr_shiftedDisk_hasSum`, `exists_harmonic_shiftedDisk_one_lt_bohrMajorant`,
  `sensePreserving_unitDisk_bohr_shiftedDisk`, `sensePreserving_unitDisk_bohr_shiftedDisk_hasSum`,
  `exists_sensePreserving_shiftedDisk_one_lt_bohrMajorant`.

## Formalization Notes

In Theorem C (`P1_Allu_Biswas_Mandal.tex`, lines 120–123, `arXiv:2603.16834v1`), the area weight
$8 / 9$ holds on $0 \le \rho \le \rho_\gamma$, whereas the claim that $8 / 9$ cannot be replaced by
a larger value does not hold; conformal subordination to the Kayumov–Ponnusamy unit-disk theorem
yields the strictly larger universal weight $16 / 9$ for every $\gamma \in [0, 1)$, sharp at
$\gamma = 0$ (`eight_div_nine_not_maximal_in_shiftedDisk_improved_bohr`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Classical Bohr Theorem, Extremal Threshold, and Unit-Disk Bohr Radius -/

section ClassicalBohrAndUnitDomain

/-- Classical Bohr inequality on $\mathbb{D}$: `Complex.bohrMajorant f ρ ≤ 1` on $[0, 1 / 3]$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_le_one_unitDisk {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) : Complex.bohrMajorant f ρ ≤ 1 :=
  (isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mp hf).bohrMajorant_le_one hρ0 hρ3

/-- `HasSum` Maclaurin form of the classical Bohr inequality on $\mathbb{D}$. -/
theorem bohrMajorant_unitDisk_hasSum_le_one {f : ℂ → ℂ} {α : ℕ → ℂ} {ρ : ℝ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 1 / 3) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧ ∑' n : ℕ, ‖α n‖ * ρ ^ n ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  have hρ_abs : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; linarith
  exact ⟨(Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn hρ_abs).congr
    fun n ↦ by rw [htc n],
    by simpa only [Complex.bohrMajorant_def, htc] using hf.bohrMajorant_le_one_unitDisk hρ0 hρ3⟩

/-- Extremal Möbius majorant threshold on $\mathbb{D}$:
$M_{\varphi_r}(\rho) > 1 \iff \rho > 1 / (1 + 2 r)$. -/
theorem one_lt_bohrMajorant_bohrExtremal_iff {r ρ : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    1 < Complex.bohrMajorant (Complex.bohrExtremal r) ρ ↔ 1 / (1 + 2 * r) < ρ := by
  rw [Complex.bohrMajorant_bohrExtremal hr hρ.1 hρ.2]
  have hden : 0 < 1 - r * ρ := by nlinarith [hr.1, hr.2, hρ.1, hρ.2]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h12r : 0 < 1 + 2 * r := by linarith [hr.1]
  have hident : r + (1 - r ^ 2) * ρ / (1 - r * ρ) - 1 =
      (1 - r) * ((1 + 2 * r) * ρ - 1) / (1 - r * ρ) := by field_simp [hden.ne']; ring
  rw [div_lt_iff₀ h12r, mul_comm ρ (1 + 2 * r)]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hpos : 0 < (1 - r) * ((1 + 2 * r) * ρ - 1) / (1 - r * ρ) := by linarith [hident]
    have hnum : 0 < (1 - r) * ((1 + 2 * r) * ρ - 1) := (div_pos_iff_of_pos_right hden).mp hpos
    nlinarith
  · linarith [hident, div_pos (mul_pos h1mr (by linarith : 0 < (1 + 2 * r) * ρ - 1)) hden]

/-- Sharpness of the classical Bohr radius $1 / 3$ in $\mathcal{B}(\mathbb{D})$. -/
theorem exists_isBoundedAnalyticOn_unitDisk_one_lt_bohrMajorant {ρ : ℝ}
    (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ f : ℂ → ℂ, IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f ∧
      1 < Complex.bohrMajorant f ρ := by
  obtain ⟨f, hf, hlt⟩ := Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant hρ3 hρ1
  exact ⟨f, isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mpr hf.isBoundedByOneOnDisc, hlt⟩

/-- Domain Bohr radius of the open unit disk: `domainBohrRadius (Metric.ball (0 : ℂ) 1) = 1 / 3`. -/
theorem domainBohrRadius_unitDisk : domainBohrRadius (Metric.ball (0 : ℂ) 1) = 1 / 3 := by
  rw [domainBohrRadius_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun f hf ↦
      hf.bohrMajorant_le_one_unitDisk (by norm_num) le_rfl⟩
    (fun ρ ⟨⟨_, hρ1⟩, hmaj⟩ ↦ ?_)
    (fun b hb ↦ ⟨1 / 3, ⟨⟨by norm_num, by norm_num⟩, fun f hf ↦
      hf.bohrMajorant_le_one_unitDisk (by norm_num) le_rfl⟩, hb⟩)
  by_contra hnot
  obtain ⟨f, hf, hlt⟩ := exists_isBoundedAnalyticOn_unitDisk_one_lt_bohrMajorant
    (lt_of_not_ge hnot) hρ1
  linarith [hmaj f hf]

end ClassicalBohrAndUnitDomain

/-! ### 2. Fournier–Ruscheweyh Shifted-Disk Unit Bohr Theorem and Domain Bohr Radius -/

section FournierRuscheweyh

private lemma tsum_norm_taylorCoeffAtZero_succ_le_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖Complex.taylorCoeffAtZero f (n + 1)‖ * ρ ^ (n + 1)) ≤
      ((1 - ‖f 0‖ ^ 2) / (1 + γ)) * (ρ / (1 - ρ)) := by
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  refine (((summable_nat_add_iff 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit
      (by rwa [abs_of_nonneg hρ0]))).tsum_le_tsum (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
      (((1 - ‖f 0‖ ^ 2) / (1 + γ)) * ρ))).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring)
  rw [pow_succ' ρ n, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf.norm_taylorCoeffAtZero_le_shiftedDisk hγ (by omega)) hρ0)
    (pow_nonneg hρ0 n)

/-- Quadratic upper bound on the Bohr majorant on `shiftedDisk γ` for $0 \le \rho \le \rho_\gamma$:
`Complex.bohrMajorant f ρ ≤ ‖f 0‖ + (1 - ‖f 0‖ ^ 2) / 2`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_le_quad_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ ≤ ‖f 0‖ + (1 - ‖f 0‖ ^ 2) / 2 := by
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  set q : ℝ := shiftedDiskUnitBohrRadius γ
  have hq0 : 0 < q := shiftedDiskUnitBohrRadius_pos hγ
  have hq1 : q < 1 := (shiftedDiskUnitBohrRadius_lt_half hγ).trans (by norm_num)
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  refine (Complex.bohrMajorant_mono hf_unit hρ0 hρ hq1).trans ?_
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hf_unit (by rwa [abs_of_nonneg hq0.le])]
  have hlin := tsum_norm_taylorCoeffAtZero_succ_le_shiftedDisk hγ hf hq0.le hq1
  have hrat : q / (1 - q) = (1 + γ) / 2 := by
    dsimp [q]; rw [shiftedDiskUnitBohrRadius_def]; field_simp [h3pg.ne']; ring
  rw [hrat, show ((1 - ‖f 0‖ ^ 2) / (1 + γ)) * ((1 + γ) / 2) = (1 - ‖f 0‖ ^ 2) / 2 by
    field_simp [h1pg.ne']] at hlin
  linarith

/-- Fournier–Ruscheweyh Bohr inequality on `shiftedDisk γ` up to
$\rho_\gamma = (1 + \gamma) / (3 + \gamma)$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_le_one_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) : Complex.bohrMajorant f ρ ≤ 1 :=
  (bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third hγ hf.differentiableOn hρ0 hρ).trans
    ((isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ hf).bohrMajorant_le_one
      (by norm_num) le_rfl)

/-- `HasSum` Maclaurin form of the Fournier–Ruscheweyh Bohr inequality on `shiftedDisk γ`. -/
theorem bohrMajorant_shiftedDisk_hasSum_le_one {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    {f : ℂ → ℂ} {α : ℕ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧ ∑' n : ℕ, ‖α n‖ * ρ ^ n ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_nonneg hρ0]; linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  exact ⟨(Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit hρ_abs).congr fun n ↦ by
    rw [htc n], by simpa only [Complex.bohrMajorant_def, htc] using
      hf.bohrMajorant_le_one_shiftedDisk hγ hρ0 hρ⟩

/-- Equality characterization at $\rho_\gamma$ on `shiftedDisk γ`: equality holds iff $f$ is a
unimodular constant on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) :
    Complex.bohrMajorant f (shiftedDiskUnitBohrRadius γ) = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisk γ) := by
  have hρ0 : 0 ≤ shiftedDiskUnitBohrRadius γ := (shiftedDiskUnitBohrRadius_pos hγ).le
  have hρ1 : shiftedDiskUnitBohrRadius γ < 1 :=
    (shiftedDiskUnitBohrRadius_lt_half hγ).trans (by norm_num)
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, heq⟩ ↦ ?_⟩
  · let F : ℂ → ℂ := f ∘ toShiftedDiskFromOrigin γ
    have hF : Complex.IsBoundedByOneOnDisc F :=
      isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ hf
    have hF_eq : Complex.bohrMajorant F (1 / 3) = 1 :=
      le_antisymm (hF.bohrMajorant_le_one (by norm_num) le_rfl) (heq ▸
        bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third hγ hf.differentiableOn hρ0 le_rfl)
    have hf0 : ‖f 0‖ = 1 := by
      simpa [F, toShiftedDiskFromOrigin_apply] using
        ((hF.bohrMajorant_eq_one_iff (by norm_num) le_rfl).mp hF_eq).1
    exact ⟨f 0, hf0, hf.eqOn_const_of_norm_eq_one_shiftedDisk (zero_mem_shiftedDisk hγ) hf0⟩
  · rw [Complex.bohrMajorant_congr (heq.mono (unitDisk_subset_shiftedDisk hγ)),
      show Function.const ℂ c = fun _ : ℂ ↦ c from rfl,
      Complex.bohrMajorant_eq_norm_zero_add_tsum (differentiableOn_const c)
        (by rwa [abs_of_nonneg hρ0])]
    simp [hc]

/-- Unit-disk restriction form of the Fournier–Ruscheweyh equality characterization. -/
theorem IsBoundedAnalyticOn.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff_unitDisk {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) :
    Complex.bohrMajorant f (shiftedDiskUnitBohrRadius γ) = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball (0 : ℂ) 1) := by
  rw [hf.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff hγ]
  refine ⟨fun ⟨c, hc, heq⟩ ↦ ⟨c, hc, heq.mono (unitDisk_subset_shiftedDisk hγ)⟩,
    fun ⟨c, hc, heq_u⟩ ↦ ?_⟩
  have hf0 : f 0 = c := heq_u (mem_ball_self zero_lt_one)
  exact ⟨c, hc, hf0 ▸ hf.eqOn_const_of_norm_eq_one_shiftedDisk (zero_mem_shiftedDisk hγ)
    (hf0.symm ▸ hc)⟩

/-- `HasSum` Maclaurin form of the Fournier–Ruscheweyh equality characterization on $\mathbb{D}$. -/
theorem bohrMajorant_shiftedDiskUnitBohrRadius_hasSum_eq_one_iff {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} {α : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z)) :
    (∑' n : ℕ, ‖α n‖ * shiftedDiskUnitBohrRadius γ ^ n = 1) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (Metric.ball (0 : ℂ) 1) := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  simpa only [Complex.bohrMajorant_def, htc] using
    hf.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff_unitDisk hγ

/-- Strict Fournier–Ruscheweyh inequality for non-constant $f \in \mathcal{B}(\Omega_\gamma)$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_lt_one_shiftedDisk_of_not_const {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) : Complex.bohrMajorant f ρ < 1 := by
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hmono := Complex.bohrMajorant_mono hf_unit hρ0 hρ
    ((shiftedDiskUnitBohrRadius_lt_half hγ).trans (by norm_num))
  have hle1 := hf.bohrMajorant_le_one_shiftedDisk hγ (shiftedDiskUnitBohrRadius_pos hγ).le le_rfl
  refine hmono.trans_lt (lt_of_le_of_ne hle1 fun heq ↦ ?_)
  obtain ⟨c, _, heq_c⟩ := (hf.bohrMajorant_shiftedDiskUnitBohrRadius_eq_one_iff hγ).mp heq
  exact hnc ⟨c, heq_c⟩

/-- Sharpness of $\rho_\gamma = (1 + \gamma) / (3 + \gamma)$ via `originShiftedMoebius`. -/
theorem exists_originShiftedMoebius_one_lt_bohrMajorant {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hρ_gt : shiftedDiskUnitBohrRadius γ < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ := by
  have hρ_pos : 0 < ρ := (shiftedDiskUnitBohrRadius_pos hγ).trans hρ_gt
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  have hmul_gt : 1 + γ < ρ * (3 + γ) := by
    rwa [shiftedDiskUnitBohrRadius_def, div_lt_iff₀ h3pg] at hρ_gt
  have hdiv_lt : ((1 + γ) / ρ - (1 + γ)) / 2 < 1 := by
    linarith [(div_lt_iff₀ hρ_pos).mpr (by linarith : 1 + γ < (3 + γ) * ρ)]
  set t : ℝ := max 0 (((1 + γ) / ρ - (1 + γ)) / 2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := max_lt zero_lt_one hdiv_lt
  set a : ℝ := (t + 1) / 2
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  refine ⟨a, ha_mem, isBoundedAnalyticOn_originShiftedMoebius hγ ha_ico, ?_⟩
  rw [bohrMajorant_originShiftedMoebius hγ ha_ico hρ_pos.le hρ1]
  have hden : 0 < 1 + γ - (a + γ) * ρ := by
    linarith [mul_lt_mul'' (by linarith [ha_mem.2] : a + γ < 1 + γ) hρ1
      (by linarith [ha_mem.1, hγ.1]) (by linarith)]
  have h2a_gt : (1 + γ) / ρ - (1 + γ) < 2 * a := by
    have ht_ge : ((1 + γ) / ρ - (1 + γ)) / 2 ≤ t := le_max_right _ _
    dsimp [a]; linarith
  have hnum_pos : 0 < (2 * a + 1 + γ) * ρ - (1 + γ) := by
    linarith [(div_lt_iff₀ hρ_pos).mp (by linarith : (1 + γ) / ρ < 2 * a + 1 + γ)]
  have hident : a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) - 1 =
      (1 - a) * ((2 * a + 1 + γ) * ρ - (1 + γ)) / (1 + γ - (a + γ) * ρ) := by
    apply mul_right_cancel₀ hden.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne']; ring
  linarith [hident, div_pos (mul_pos (sub_pos.mpr ha_mem.2) hnum_pos) hden]

/-- Domain Bohr radius of `shiftedDisk γ`:
`domainBohrRadius (shiftedDisk γ) = shiftedDiskUnitBohrRadius γ`. -/
theorem domainBohrRadius_shiftedDisk {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    domainBohrRadius (shiftedDisk γ) = shiftedDiskUnitBohrRadius γ := by
  have hpos : 0 < shiftedDiskUnitBohrRadius γ := shiftedDiskUnitBohrRadius_pos hγ
  have hlt1 : shiftedDiskUnitBohrRadius γ < 1 :=
    (shiftedDiskUnitBohrRadius_lt_half hγ).trans (by norm_num)
  have hmem : shiftedDiskUnitBohrRadius γ ∈
      {ρ : ℝ | ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) f → Complex.bohrMajorant f ρ ≤ 1} :=
    ⟨⟨hpos, hlt1⟩, fun f hf ↦ hf.bohrMajorant_le_one_shiftedDisk hγ hpos.le le_rfl⟩
  rw [domainBohrRadius_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨shiftedDiskUnitBohrRadius γ, hmem⟩
    (fun ρ ⟨⟨_, hρ1⟩, hmaj⟩ ↦ ?_) (fun b hb ↦ ⟨shiftedDiskUnitBohrRadius γ, hmem, hb⟩)
  by_contra hnot
  obtain ⟨a, _, hf, hgt⟩ :=
    exists_originShiftedMoebius_one_lt_bohrMajorant hγ (lt_of_not_ge hnot) hρ1
  linarith [hmaj (originShiftedMoebius γ a) hf]

end FournierRuscheweyh

/-! ### 3. Evdoridis–Ponnusamy–Rasila Improved Bohr Inequality & Sharp $16 / 9$ Upgrade -/

section ImprovedBohrArea

/-- Strengthened $16 / 9$ subdisk-area Bohr inequality on `shiftedDisk γ` up to $\rho_\gamma$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ +
      (16 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 := by
  have hmaj := bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third hγ hf.differentiableOn hρ0 hρ
  have harea := discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third hγ hf hρ0 hρ
  have hkp := (isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ
    hf).bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one (r := 1 / 3)
    (by norm_num) le_rfl
  have harea' : (16 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤
      16 / (9 * Real.pi) * Complex.discSubdiskArea (f ∘ toShiftedDiskFromOrigin γ) (1 / 3) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right harea Real.pi_pos.le)
      (by norm_num)).trans_eq (by ring)
  linarith

/-- Strengthened $16 / 9$ geometric image-area Bohr inequality on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_sixteen_div_nine_unitDiskImageArea_le_one_shiftedDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ + (16 / 9) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 := by
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hr1 : ρ * (1 - γ) < 1 := by
    have hr_le : ρ * (1 - γ) ≤ ρ := mul_le_of_le_one_right hρ0 (by linarith [hγ.1])
    linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  have himg := div_le_div_of_nonneg_right (unitDiskImageArea_le_discSubdiskArea hf_unit hr1)
    Real.pi_pos.le
  linarith [mul_le_mul_of_nonneg_left himg (by norm_num : (0 : ℝ) ≤ 16 / 9),
    hf.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk hγ hρ0 hρ]

/-- Subdisk-area improved Bohr inequality with weight $8 / 9$ on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_discSubdiskArea_le_one_shiftedDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ +
      (8 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 := by
  have hnn : 0 ≤ Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi :=
    div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le
  linarith [hf.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk hγ hρ0 hρ]

/-- Geometric image-area improved Bohr inequality with weight $8 / 9$ on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_unitDiskImageArea_le_one_shiftedDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ + (8 / 9) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 := by
  have hnn : 0 ≤ unitDiskImageArea f (ρ * (1 - γ)) / Real.pi :=
    div_nonneg (unitDiskImageArea_nonneg _ _) Real.pi_pos.le
  linarith [hf.bohrMajorant_add_sixteen_div_nine_unitDiskImageArea_le_one_shiftedDisk hγ hρ0 hρ]

/-- `HasSum` Maclaurin form of the $8 / 9$ improved Bohr inequality on `shiftedDisk γ`. -/
theorem bohrMajorant_add_eight_div_nine_area_shiftedDisk_hasSum_le_one {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} {α : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) +
        (8 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) +
        (8 / 9) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  obtain ⟨hs, _⟩ := bohrMajorant_shiftedDisk_hasSum_le_one hγ hf hsum hρ0 hρ
  exact ⟨hs,
    by simpa only [Complex.bohrMajorant_def, htc] using
      hf.bohrMajorant_add_eight_div_nine_discSubdiskArea_le_one_shiftedDisk hγ hρ0 hρ,
    by simpa only [Complex.bohrMajorant_def, htc] using
      hf.bohrMajorant_add_eight_div_nine_unitDiskImageArea_le_one_shiftedDisk hγ hρ0 hρ⟩

/-- Strict $16 / 9$ subdisk-area Bohr inequality for non-constant functions in
$\mathcal{B}(\Omega_\gamma)$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_lt_one_shiftedDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ +
      (16 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) < 1 := by
  let F : ℂ → ℂ := f ∘ toShiftedDiskFromOrigin γ
  have hF : Complex.IsBoundedByOneOnDisc F :=
    isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ hf
  have hF0_lt : ‖F 0‖ < 1 := by
    have hf0_le : ‖f 0‖ ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisk hγ)
    have hf0_ne : ‖f 0‖ ≠ 1 := fun heq ↦
      hnc ⟨f 0, hf.eqOn_const_of_norm_eq_one_shiftedDisk (zero_mem_shiftedDisk hγ) heq⟩
    simpa [F, toShiftedDiskFromOrigin_apply] using lt_of_le_of_ne hf0_le hf0_ne
  set x : ℝ := ‖F 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hmaj_le := bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third hγ hf.differentiableOn
    hρ0 hρ
  have harea_le := discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third hγ hf
    hρ0 hρ
  have harea_q : (16 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤
      (1 - x ^ 2) ^ 2 / 4 := by
    have h1 : Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi ≤
        Complex.discSubdiskArea F (1 / 3) / Real.pi :=
      div_le_div_of_nonneg_right harea_le Real.pi_pos.le
    have h2 := hF.discSubdiskArea_div_pi_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)).trans_eq (by dsimp [x]; ring)
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hF.differentiableOn
    (by norm_num : |(1 / 3 : ℝ)| < 1)] at hmaj_le
  rcases le_or_gt (1 / 3) x with hx3 | hx3
  · have htail := hF.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hx3
    have hden_pos : 0 < 3 - x := by linarith [hF0_lt]
    rw [show ‖F 0‖ = x from rfl,
      show (1 / 3 : ℝ) * (1 - x ^ 2) / (1 - (1 / 3) * x) = (1 - x ^ 2) / (3 - x) by
        rw [div_eq_div_iff (by linarith [hF0_lt]) hden_pos.ne']; ring] at htail
    have hident : x + (1 - x ^ 2) / (3 - x) + (1 - x ^ 2) ^ 2 / 4 - 1 =
        -((1 - x) ^ 3 * (5 - x ^ 2) / (4 * (3 - x))) := by field_simp [hden_pos.ne']; ring
    have hpos : 0 < (1 - x) ^ 3 * (5 - x ^ 2) / (4 * (3 - x)) :=
      div_pos (mul_pos (pow_pos (sub_pos.mpr hF0_lt) 3) (by nlinarith [hF0_lt])) (by positivity)
    linarith
  · have htail : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (k + 1)‖ * (1 / 3) ^ (k + 1)) ≤
        (1 - x ^ 2) / 2 := by
      refine (((summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_mul_pow hF.differentiableOn
          (by norm_num : |(1 / 3 : ℝ)| < 1))).tsum_le_tsum (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1)).mul_left ((1 - x ^ 2) * (1 / 3)))).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hF.norm_taylorCoeffAtZero_le (by omega)) (by norm_num))
        (by positivity)
    have h1 : x - x ^ 2 < 2 / 9 := by
      have hprod : 0 < (1 / 3 - x) * (2 / 3 - x) := mul_pos (by linarith) (by linarith)
      linarith [show 2 / 9 - (x - x ^ 2) = (1 / 3 - x) * (2 / 3 - x) by ring]
    have h2 : x ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx3.le 4
    linarith [show x + (1 - x ^ 2) / 2 + (1 - x ^ 2) ^ 2 / 4 = 3 / 4 + (x - x ^ 2) + x ^ 4 / 4 by
      ring]

/-- Strict $8 / 9$ improved Bohr inequality for non-constant $f \in \mathcal{B}(\Omega_\gamma)$. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_area_lt_one_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ + (8 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) < 1 ∧
      Complex.bohrMajorant f ρ + (8 / 9) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) < 1 := by
  have hlt := hf.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_lt_one_shiftedDisk hγ hnc hρ0 hρ
  have hnn_d : 0 ≤ Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi :=
    div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hr1 : ρ * (1 - γ) < 1 := by
    have hr_le : ρ * (1 - γ) ≤ ρ := mul_le_of_le_one_right hρ0 (by linarith [hγ.1])
    linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  have himg_le : unitDiskImageArea f (ρ * (1 - γ)) / Real.pi ≤
      Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi :=
    div_le_div_of_nonneg_right (unitDiskImageArea_le_discSubdiskArea hf_unit hr1) Real.pi_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Sharpness of $\rho_\gamma$ in the improved Bohr inequality for all $C \ge 0$. -/
theorem exists_originShiftedMoebius_one_lt_bohrMajorant_add_area {γ ρ C : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hC : 0 ≤ C) (hρ_gt : shiftedDiskUnitBohrRadius γ < ρ)
    (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ +
        C * (Complex.discSubdiskArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ +
        C * (unitDiskImageArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) := by
  obtain ⟨a, ha, hf, hgt⟩ := exists_originShiftedMoebius_one_lt_bohrMajorant hγ hρ_gt hρ1
  have hnn1 : 0 ≤ C * (Complex.discSubdiskArea (originShiftedMoebius γ a) (ρ * (1 - γ)) /
      Real.pi) := mul_nonneg hC (div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le)
  have hnn2 : 0 ≤ C * (unitDiskImageArea (originShiftedMoebius γ a) (ρ * (1 - γ)) / Real.pi) :=
    mul_nonneg hC (div_nonneg (unitDiskImageArea_nonneg _ _) Real.pi_pos.le)
  exact ⟨a, ha, hf, by linarith, by linarith⟩

/-- Refutation of non-improvability of $8 / 9$ on `shiftedDisk γ` (since $16 / 9 > 8 / 9$ holds
universally for all $\gamma \in [0, 1)$), paired with sharpness of $16 / 9$ at $\gamma = 0$. -/
theorem eight_div_nine_not_maximal_in_shiftedDisk_improved_bohr :
    (∃ C : ℝ, 8 / 9 < C ∧ ∀ γ ∈ Set.Ico (0 : ℝ) 1, ∀ f : ℂ → ℂ,
      IsBoundedAnalyticOn (shiftedDisk γ) f → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ shiftedDiskUnitBohrRadius γ →
        Complex.bohrMajorant f ρ + C * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) ≤ 1 ∧
        Complex.bohrMajorant f ρ + C * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) ≤ 1) ∧
    (∀ C : ℝ, 16 / 9 < C → ∃ f : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk 0) f ∧
      1 < Complex.bohrMajorant f (shiftedDiskUnitBohrRadius 0) +
        C * (Complex.discSubdiskArea f (shiftedDiskUnitBohrRadius 0 * (1 - 0)) / Real.pi)) := by
  refine ⟨⟨16 / 9, by norm_num, fun γ hγ f hf ρ hρ0 hρ ↦
    ⟨hf.bohrMajorant_add_sixteen_div_nine_discSubdiskArea_le_one_shiftedDisk hγ hρ0 hρ,
      hf.bohrMajorant_add_sixteen_div_nine_unitDiskImageArea_le_one_shiftedDisk hγ hρ0 hρ⟩⟩,
    fun C hC ↦ ?_⟩
  obtain ⟨f, hf, hgt⟩ :=
    Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt hC
  refine ⟨f, ?_, ?_⟩
  · rw [shiftedDisk_zero, isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc]
    exact hf.isBoundedByOneOnDisc
  · rw [shiftedDiskUnitBohrRadius_zero, sub_zero, mul_one]
    linarith [show C / Real.pi * Complex.discSubdiskArea f (1 / 3) =
      C * (Complex.discSubdiskArea f (1 / 3) / Real.pi) by ring]

/-- Unit-disk non-constancy variant of the strict $8 / 9$ improved Bohr inequality. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_eight_div_nine_area_lt_one_of_not_const_unitDisk
    {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hnc : ¬ ∃ c : ℂ, Set.EqOn f (Function.const ℂ c) (Metric.ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ + (8 / 9) * (Complex.discSubdiskArea f (ρ * (1 - γ)) / Real.pi) < 1 ∧
      Complex.bohrMajorant f ρ + (8 / 9) * (unitDiskImageArea f (ρ * (1 - γ)) / Real.pi) < 1 :=
  hf.bohrMajorant_add_eight_div_nine_area_lt_one_shiftedDisk hγ
    (fun ⟨c, heq⟩ ↦ hnc ⟨c, heq.mono (unitDisk_subset_shiftedDisk hγ)⟩) hρ0 hρ

end ImprovedBohrArea

/-! ### 4. Evdoridis–Ponnusamy–Rasila Refined $L^2$-Tail Bohr Inequality -/

section RefinedBohrL2Tail

/-- Evdoridis–Ponnusamy–Rasila refined $L^2$-tail Bohr inequality on `shiftedDisk γ`. -/
theorem IsBoundedAnalyticOn.bohrMajorant_add_unitDiskL2Tail_le_one_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ + (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) * unitDiskL2Tail f ρ ≤ 1 := by
  set q : ℝ := shiftedDiskUnitBohrRadius γ
  have hq0 : 0 < q := shiftedDiskUnitBohrRadius_pos hγ
  have hq1 : q < 1 := (shiftedDiskUnitBohrRadius_lt_half hγ).trans (by norm_num)
  have hρ1 : ρ < 1 := hρ.trans_lt hq1
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hmaj_q := hf.bohrMajorant_le_quad_shiftedDisk hγ hρ0 hρ
  have htail_mono : unitDiskL2Tail f ρ ≤ unitDiskL2Tail f q := by
    rw [unitDiskL2Tail_def, unitDiskL2Tail_def]
    exact (((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow
      hf_unit (by rwa [abs_of_nonneg hρ0]))).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (sq_nonneg _))
      ((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf_unit
        (by rwa [abs_of_nonneg hq0.le]))))
  have hw_mono : 1 / (1 + ‖f 0‖) + ρ / (1 - ρ) ≤ 1 / (1 + ‖f 0‖) + q / (1 - q) := by
    have hfrac : ρ / (1 - ρ) ≤ q / (1 - q) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hρ1) (sub_pos.mpr hq1)]; nlinarith
    linarith
  have hprod_mono := mul_le_mul hw_mono htail_mono (unitDiskL2Tail_nonneg f ρ)
    (add_nonneg (by positivity) (div_nonneg hq0.le (sub_pos.mpr hq1).le))
  set a : ℝ := ‖f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _; have ha1 : a ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisk hγ)
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  have h2pg : 0 < 2 + γ := by linarith [hγ.1]
  have hq_ratio : q / (1 - q) = (1 + γ) / 2 := by
    dsimp [q]; rw [shiftedDiskUnitBohrRadius_def]; field_simp [h3pg.ne']; ring
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hq2_ratio : q ^ 2 / (1 - q ^ 2) = (1 + γ) ^ 2 / (4 * (2 + γ)) := by
    rw [div_eq_div_iff (sub_pos.mpr hq2_lt).ne' (by positivity)]
    dsimp only [q]; rw [shiftedDiskUnitBohrRadius_def]; field_simp [h3pg.ne']; ring
  have htail_q : unitDiskL2Tail f q ≤ (1 - a ^ 2) ^ 2 / (4 * (2 + γ)) := by
    rw [unitDiskL2Tail_def]
    refine (((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow
      hf_unit (by rwa [abs_of_nonneg hq0.le]))).tsum_le_tsum (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg q) hq2_lt).mul_left
        (((1 - a ^ 2) / (1 + γ)) ^ 2 * q ^ 2))).trans_eq ?_
    · rw [pow_mul q 2 (n + 1), pow_succ' (q ^ 2) n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hf.norm_taylorCoeffAtZero_le_shiftedDisk hγ (by omega)) 2) (sq_nonneg q))
        (pow_nonneg (sq_nonneg q) n)
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2_lt, mul_assoc,
        ← div_eq_mul_inv, hq2_ratio]; field_simp [h1pg.ne', h2pg.ne']
  have h1pa : 0 < 1 + a := by linarith
  have hterm_q : (1 / (1 + a) + q / (1 - q)) * unitDiskL2Tail f q ≤ (1 - a) ^ 2 / 2 := by
    rw [hq_ratio]; refine (mul_le_mul_of_nonneg_left htail_q (by positivity)).trans ?_
    rw [show (1 / (1 + a) + (1 + γ) / 2) * ((1 - a ^ 2) ^ 2 / (4 * (2 + γ))) =
        (1 - a) ^ 2 * ((1 + a) * (2 + (1 + a) * (1 + γ))) / (8 * (2 + γ)) by
          field_simp [h1pa.ne', h2pg.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod_le : (1 + a) * (2 + (1 + a) * (1 + γ)) ≤ 4 * (2 + γ) :=
      (mul_le_mul (by linarith : 1 + a ≤ 2) (by nlinarith : 2 + (1 + a) * (1 + γ) ≤ 2 * (2 + γ))
        (by positivity) (by norm_num)).trans_eq (by ring)
    nlinarith [sq_nonneg (1 - a)]
  dsimp [a] at hmaj_q ⊢
  linarith [show ‖f 0‖ + (1 - ‖f 0‖ ^ 2) / 2 + (1 - ‖f 0‖) ^ 2 / 2 = 1 by ring]

/-- `HasSum` Maclaurin form of the refined $L^2$-tail Bohr inequality on `shiftedDisk γ`. -/
theorem bohrMajorant_add_unitDiskL2Tail_shiftedDisk_hasSum_le_one {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} {α : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧
      Summable (fun n : ℕ ↦ ‖α (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) +
        (1 / (1 + ‖α 0‖) + ρ / (1 - ρ)) * (∑' n : ℕ, ‖α (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  have hf_unit := (hf.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_nonneg hρ0]; linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  obtain ⟨hs1, _⟩ := bohrMajorant_shiftedDisk_hasSum_le_one hγ hf hsum hρ0 hρ
  have hs2 := (((summable_nat_add_iff 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf_unit hρ_abs)).congr fun n ↦ by
      rw [htc (n + 1)])
  have hα0 : ‖α 0‖ = ‖f 0‖ := by rw [← htc 0, Complex.taylorCoeffAtZero_zero]
  exact ⟨hs1, hs2, by simpa only [Complex.bohrMajorant_def, unitDiskL2Tail_def, htc, hα0] using
    hf.bohrMajorant_add_unitDiskL2Tail_le_one_shiftedDisk hγ hρ0 hρ⟩

/-- Sharpness of $\rho_\gamma$ in the refined $L^2$-tail Bohr inequality on `shiftedDisk γ`. -/
theorem exists_originShiftedMoebius_one_lt_bohrMajorant_add_unitDiskL2Tail {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hρ_gt : shiftedDiskUnitBohrRadius γ < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) ∧
      1 < Complex.bohrMajorant (originShiftedMoebius γ a) ρ +
        (1 / (1 + ‖originShiftedMoebius γ a 0‖) + ρ / (1 - ρ)) *
          unitDiskL2Tail (originShiftedMoebius γ a) ρ := by
  obtain ⟨a, ha, hf, hgt⟩ := exists_originShiftedMoebius_one_lt_bohrMajorant hγ hρ_gt hρ1
  have hρ_pos : 0 < ρ := (shiftedDiskUnitBohrRadius_pos hγ).trans hρ_gt
  have hnn : 0 ≤ (1 / (1 + ‖originShiftedMoebius γ a 0‖) + ρ / (1 - ρ)) *
      unitDiskL2Tail (originShiftedMoebius γ a) ρ :=
    mul_nonneg (add_nonneg (by positivity) (div_nonneg hρ_pos.le (sub_pos.mpr hρ1).le))
      (unitDiskL2Tail_nonneg _ _)
  exact ⟨a, ha, hf, by linarith⟩

end RefinedBohrL2Tail

/-! ### 5. Harmonic Shifted-Disk Unit Bohr Inequalities -/

section HarmonicUnitBohr

/-- Harmonic shifted-disk unit Bohr inequality under $k$-dilatation bound up to
$(1 + \gamma) / (3 + 2 k + \gamma)$. -/
theorem harmonic_unitDisk_bohr_shiftedDisk {γ k ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 + γ) / (3 + 2 * k + γ)) :
    Complex.bohrMajorant h ρ +
      ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1) ≤ 1 := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simpa using hh.norm_le_one (zero_mem_shiftedDisk hγ)
  have hden_k : 0 < 3 + 2 * k + γ := by linarith [hγ.1, hk.1]
  have hρ1 : ρ < 1 := hρ.trans_lt ((div_lt_one hden_k).mpr (by linarith [hk.1]))
  have hh_unit := (hh.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  set a : ℝ := ‖h 0‖; have ha1 : a ≤ 1 := hh.norm_le_one (zero_mem_shiftedDisk hγ)
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hh_tail := tsum_norm_taylorCoeffAtZero_succ_le_shiftedDisk hγ hh hρ0 hρ1
  have hsqrt_abs : |Real.sqrt ρ| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ)]
    exact (Real.sqrt_lt_sqrt hρ0 hρ1).trans_eq Real.sqrt_one
  let u_seq : ℕ → ℝ := fun n ↦ ‖Complex.taylorCoeffAtZero g (n + 1)‖ * (Real.sqrt ρ) ^ (n + 1)
  let v_seq : ℕ → ℝ := fun n ↦ (Real.sqrt ρ) ^ (n + 1)
  have hsu : Summable fun n : ℕ ↦ u_seq n ^ 2 :=
    ((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hg hsqrt_abs)).congr fun n ↦ by
        dsimp only [u_seq]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
  have hsv_eq : (fun n : ℕ ↦ v_seq n ^ 2) = fun n : ℕ ↦ ρ * ρ ^ n := funext fun n ↦ by
    dsimp only [v_seq]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hρ0, pow_succ']
  have hsv : Summable fun n : ℕ ↦ v_seq n ^ 2 :=
    hsv_eq.symm ▸ (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
  have hg_tail : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1)) ≤
      k * ((1 - a ^ 2) / (1 + γ)) * (ρ / (1 - ρ)) := by
    have hrew : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1)) =
        ∑' n : ℕ, u_seq n * v_seq n := tsum_congr fun n ↦ by
      dsimp only [u_seq, v_seq]; rw [mul_assoc, ← mul_pow, Real.mul_self_sqrt hρ0]
    have hu_le : ∑' n : ℕ, u_seq n ^ 2 ≤
        k ^ 2 * ((1 - a ^ 2) / (1 + γ)) ^ 2 * (ρ / (1 - ρ)) := by
      have h1 : (∑' n : ℕ, u_seq n ^ 2) =
          ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1) := tsum_congr fun n ↦ by
        dsimp only [u_seq]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hρ0]
      have h2 := tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le hh_unit hg hk.1
        hdil hρ0 hρ1
      have hh_sq : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
          ((1 - a ^ 2) / (1 + γ)) ^ 2 * (ρ / (1 - ρ)) := by
        have hsh : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1) :=
          ((summable_nat_add_iff 1).mpr (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hh_unit
            hsqrt_abs)).congr fun n ↦ by rw [pow_mul, Real.sq_sqrt hρ0]
        refine (hsh.tsum_le_tsum (fun n ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
          (((1 - a ^ 2) / (1 + γ)) ^ 2 * ρ))).trans_eq
          (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring)
        rw [pow_succ' ρ n, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (norm_nonneg _) (hh.norm_taylorCoeffAtZero_le_shiftedDisk hγ (by omega)) 2) hρ0)
          (pow_nonneg hρ0 n)
      rw [h1]; exact h2.trans ((mul_le_mul_of_nonneg_left hh_sq (sq_nonneg k)).trans_eq (by ring))
    rw [hrew]
    refine (tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq (fun n ↦ by dsimp [u_seq]; positivity)
      (fun n ↦ by dsimp [v_seq]; positivity) hsu hsv).trans ?_
    rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _), hsv_eq, tsum_mul_left,
      tsum_geometric_of_lt_one hρ0 hρ1, ← div_eq_mul_inv]
    have hrhs_nn : 0 ≤ k * ((1 - a ^ 2) / (1 + γ)) * (ρ / (1 - ρ)) :=
      mul_nonneg (mul_nonneg hk.1 (div_nonneg (by nlinarith [norm_nonneg (h 0)]) h1pg.le))
        (div_nonneg hρ0 h1mρ.le)
    exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hu_le
      (div_nonneg hρ0 h1mρ.le)).trans_eq (by ring))).trans_eq (Real.sqrt_sq hrhs_nn)
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hh_unit (by rwa [abs_of_nonneg hρ0])]
  have hratio_le : ρ / (1 - ρ) ≤ (1 + γ) / (2 * (1 + k)) := by
    rw [div_le_div_iff₀ h1mρ (by linarith [hk.1])]; linarith [(le_div_iff₀ hden_k).mp hρ]
  have hcomb : (1 + k) * ((1 - a ^ 2) / (1 + γ)) * (ρ / (1 - ρ)) ≤ (1 - a ^ 2) / 2 := by
    refine (mul_le_mul_of_nonneg_left hratio_le (mul_nonneg (by linarith [hk.1])
      (div_nonneg (by nlinarith [norm_nonneg (h 0)]) h1pg.le))).trans_eq ?_
    have h1pk : 1 + k ≠ 0 := by linarith [hk.1]
    field_simp [h1pg.ne', h1pk]
  linarith [show a + (1 - a ^ 2) / 2 ≤ 1 by nlinarith [sq_nonneg (1 - a)]]

/-- `HasSum` Maclaurin form of the harmonic shifted-disk unit Bohr inequality. -/
theorem harmonic_unitDisk_bohr_shiftedDisk_hasSum {γ k ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1) {h g : ℂ → ℂ} {α β : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hh_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (h z))
    (hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ β (n + 1) * z ^ (n + 1)) (g z))
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 + γ) / (3 + 2 * k + γ)) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧ Summable (fun n : ℕ ↦ ‖β (n + 1)‖ * ρ ^ (n + 1)) ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) + (∑' n : ℕ, ‖β (n + 1)‖ * ρ ^ (n + 1)) ≤ 1 := by
  have hg_unit := hg.mono (unitDisk_subset_shiftedDisk hγ)
  have hh_unit := (hh.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have htc_h := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hh_sum).2
  have hg_full : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then 0 else β n) * z ^ n) (g z) := fun z hz ↦
    (hasSum_nat_add_iff' (f := fun n ↦ (if n = 0 then (0 : ℂ) else β n) * z ^ n) 1).mp
      (by simpa [Finset.sum_range_one] using hg_sum z hz)
  have hβ_eq : ∀ n : ℕ, Complex.taylorCoeffAtZero g (n + 1) = β (n + 1) := fun n ↦ by
    simpa using (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hg_full).2 (n + 1)
  have hden_k : 0 < 3 + 2 * k + γ := by linarith [hγ.1, hk.1]
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_nonneg hρ0]; exact hρ.trans_lt ((div_lt_one hden_k).mpr (by linarith [hk.1]))
  refine ⟨(Complex.summable_norm_taylorCoeffAtZero_mul_pow hh_unit hρ_abs).congr
      fun n ↦ by rw [htc_h n],
    ((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow hg_unit hρ_abs)).congr
      fun n ↦ by rw [hβ_eq n], ?_⟩
  simpa only [Complex.bohrMajorant_def, htc_h, hβ_eq] using
    harmonic_unitDisk_bohr_shiftedDisk hγ hk hh hg_unit hdil hρ0 hρ

private lemma exists_originHarmonic_param_one_lt {γ k ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hk0 : 0 ≤ k)
    (hρ_gt : (1 + γ) / (3 + 2 * k + γ) < ρ) (hρ1 : ρ < 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let h : ℂ → ℂ := originShiftedMoebius γ a
      let g : ℂ → ℂ := fun z ↦ (k : ℂ) * (h z - (a : ℂ))
      IsBoundedAnalyticOn (shiftedDisk γ) h ∧ DifferentiableOn ℂ g (shiftedDisk γ) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧ g 0 = 0 ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖) ∧
      1 < Complex.bohrMajorant h ρ +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1) := by
  have hden_k : 0 < 3 + 2 * k + γ := by linarith [hγ.1, hk0]
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have hρ_pos : 0 < ρ := (div_pos h1pg hden_k).trans hρ_gt
  have h2pk : 0 < 2 + k := by linarith [hk0]
  have hmul_gt : 1 + γ < ρ * (3 + 2 * k + γ) := (div_lt_iff₀ hden_k).mp hρ_gt
  have hdiv_lt : ((1 + γ) / ρ - (1 + k + γ)) / (2 + k) < 1 := (div_lt_one h2pk).mpr
    (by linarith [(div_lt_iff₀ hρ_pos).mpr (by linarith : 1 + γ < (3 + 2 * k + γ) * ρ)])
  set t : ℝ := max 0 (((1 + γ) / ρ - (1 + k + γ)) / (2 + k))
  have ht0 : 0 ≤ t := le_max_left _ _; have ht1 : t < 1 := max_lt zero_lt_one hdiv_lt
  set a : ℝ := (t + 1) / 2
  have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  let h : ℂ → ℂ := originShiftedMoebius γ a
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * (h z - (a : ℂ))
  have hh : IsBoundedAnalyticOn (shiftedDisk γ) h :=
    isBoundedAnalyticOn_originShiftedMoebius hγ ha_ico
  have hg : DifferentiableOn ℂ g (shiftedDisk γ) :=
    (hh.differentiableOn.sub (differentiableOn_const (a : ℂ))).const_mul (k : ℂ)
  have hharm := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (hh.differentiableOn.analyticOnNhd (isOpen_shiftedDisk γ))
    (hg.analyticOnNhd (isOpen_shiftedDisk γ))
  have hdg : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ = k * ‖deriv h z‖ := fun z _ ↦ by
    dsimp only [g]
    rw [deriv_const_mul_field, deriv_sub_const, norm_mul, Complex.norm_of_nonneg hk0]
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
      (if n = 0 then (0 : ℂ) else -(k : ℂ) * (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) *
        (((a + γ) / (1 + γ) : ℝ) : ℂ) ^ (n - 1)) * z ^ n) (g z) := fun z hz ↦ by
    have h0 : HasSum (fun n : ℕ ↦ (if n = 0 then (a : ℂ) else 0) * z ^ n) (a : ℂ) :=
      (hasSum_ite_eq 0 (a : ℂ)).congr_fun fun n ↦ by rcases n with _ | n <;> simp
    have hsub : HasSum (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ) else -(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) *
          (((a + γ) / (1 + γ) : ℝ) : ℂ) ^ (n - 1)) * z ^ n) (h z - (a : ℂ)) :=
      ((hasSum_originShiftedMoebius_unitDisk hγ ha_ico hz).sub h0).congr_fun fun n ↦ by
        rcases n with _ | n <;> simp
    exact (hsub.mul_left (k : ℂ)).congr_fun fun n ↦ by rcases n with _ | n <;> simp; ring
  have htc_g := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hg_sum).2
  have hg_coeff_norm : ∀ n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ =
      k * ‖Complex.taylorCoeffAtZero h (n + 1)‖ := fun n ↦ by
    rw [htc_g (n + 1), ite_eq_right (fun hc ↦ absurd hc (Nat.succ_ne_zero n)),
      Nat.add_sub_cancel, norm_taylorCoeffAtZero_originShiftedMoebius_succ hγ ha_ico n,
      norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hk0,
      Complex.norm_of_nonneg (div_nonneg (by nlinarith [ha_mem.1, ha_mem.2]) h1pg.le),
      Complex.norm_of_nonneg (div_nonneg (by linarith [ha_mem.1, hγ.1]) h1pg.le), mul_assoc]
  have hg_tsum : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1)) =
      k * ((1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ)) := by
    have hh_unit := (hh.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
    have hmaj_h := bohrMajorant_originShiftedMoebius hγ ha_ico hρ_pos.le hρ1
    have hh0_norm : ‖h 0‖ = a := by
      dsimp only [h]; rw [originShiftedMoebius_apply]; simpa using Complex.norm_of_nonneg ha_ico.1
    rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hh_unit
      (by rwa [abs_of_nonneg hρ_pos.le])] at hmaj_h
    change ‖h 0‖ + (∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 1)‖ * ρ ^ (n + 1)) = _ at hmaj_h
    rw [hh0_norm] at hmaj_h
    have hh_tsum : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 1)‖ * ρ ^ (n + 1)) =
        (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) := by linarith
    rw [show (fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1)) =
        fun n : ℕ ↦ k * (‖Complex.taylorCoeffAtZero h (n + 1)‖ * ρ ^ (n + 1)) from
        funext fun n ↦ by rw [hg_coeff_norm n]; ring, tsum_mul_left, hh_tsum]
  have hg0 : g 0 = 0 := by dsimp [g, h]; simp
  refine ⟨a, ha_mem, hh, hg, hharm, hg0, hdg, ?_⟩
  rw [bohrMajorant_originShiftedMoebius hγ ha_ico hρ_pos.le hρ1, hg_tsum]
  have hden : 0 < 1 + γ - (a + γ) * ρ := by
    linarith [mul_lt_mul'' (by linarith [ha_mem.2] : a + γ < 1 + γ) hρ1
      (by linarith [ha_mem.1, hγ.1]) (by linarith)]
  have ha_gt : (1 + γ) / ρ - (1 + k + γ) < (2 + k) * a := by
    have ht_lt : ((1 + γ) / ρ - (1 + k + γ)) / (2 + k) < a :=
      (le_max_right _ _).trans_lt (by dsimp [a]; linarith : t < a)
    linarith [(div_lt_iff₀ h2pk).mp ht_lt]
  have hnum_pos : 0 < (1 + k + γ + (2 + k) * a) * ρ - (1 + γ) := by
    linarith [(div_lt_iff₀ hρ_pos).mp (by linarith : (1 + γ) / ρ < 1 + k + γ + (2 + k) * a)]
  have hident : a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) +
      k * ((1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ)) - 1 =
      (1 - a) * ((1 + k + γ + (2 + k) * a) * ρ - (1 + γ)) / (1 + γ - (a + γ) * ρ) := by
    apply mul_right_cancel₀ hden.ne'
    rw [sub_mul, add_mul, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden.ne',
      div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne']; ring
  linarith [hident, div_pos (mul_pos (sub_pos.mpr ha_mem.2) hnum_pos) hden]

/-- Sharpness of the harmonic Bohr radius $(1 + \gamma) / (3 + 2 k + \gamma)$ on `shiftedDisk γ`.
-/
theorem exists_harmonic_shiftedDisk_one_lt_bohrMajorant {γ k ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hρ_gt : (1 + γ) / (3 + 2 * k + γ) < ρ) (hρ1 : ρ < 1) :
    ∃ h g : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) h ∧ DifferentiableOn ℂ g (shiftedDisk γ) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧ g 0 = 0 ∧
      (∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖) ∧
      1 < Complex.bohrMajorant h ρ +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1) := by
  obtain ⟨a, _, hh, hg, hharm, hg0, hdg, hgt⟩ :=
    exists_originHarmonic_param_one_lt hγ hk.1 hρ_gt hρ1
  exact ⟨originShiftedMoebius γ a, fun z ↦ (k : ℂ) * (originShiftedMoebius γ a z - (a : ℂ)),
    hh, hg, hharm, hg0, fun z hz ↦ (hdg z hz).le, hgt⟩

/-- Sense-preserving harmonic shifted-disk unit Bohr inequality up to $(1 + \gamma) / (5 + \gamma)$.
-/
theorem sensePreserving_unitDisk_bohr_shiftedDisk {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (Metric.ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 + γ) / (5 + γ)) :
    Complex.bohrMajorant h ρ +
      ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1) ≤ 1 := by
  have hh_unit := (hh.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hdil_lt := (Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh_unit.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz))).mp hsense
  refine harmonic_unitDisk_bohr_shiftedDisk hγ (k := 1) ⟨zero_le_one, le_rfl⟩ hh hg
    (fun z hz ↦ by simpa using (hdil_lt z hz).le) hρ0 ?_
  rw [show (3 : ℝ) + 2 * 1 + γ = 5 + γ by ring]; exact hρ

/-- `HasSum` Maclaurin form of the sense-preserving harmonic shifted-disk unit Bohr inequality. -/
theorem sensePreserving_unitDisk_bohr_shiftedDisk_hasSum {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {h g : ℂ → ℂ} {α β : ℕ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hh_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (h z))
    (hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ β (n + 1) * z ^ (n + 1)) (g z))
    (hsense : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (Metric.ball (0 : ℂ) 1))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 + γ) / (5 + γ)) :
    Summable (fun n : ℕ ↦ ‖α n‖ * ρ ^ n) ∧ Summable (fun n : ℕ ↦ ‖β (n + 1)‖ * ρ ^ (n + 1)) ∧
      (∑' n : ℕ, ‖α n‖ * ρ ^ n) + (∑' n : ℕ, ‖β (n + 1)‖ * ρ ^ (n + 1)) ≤ 1 := by
  have hh_unit := (hh.mono (unitDisk_subset_shiftedDisk hγ)).differentiableOn
  have hg_unit := hg.mono (unitDisk_subset_shiftedDisk hγ)
  have hdil_lt := (Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh_unit.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ hg_unit.differentiableAt (isOpen_ball.mem_nhds hz))).mp hsense
  refine harmonic_unitDisk_bohr_shiftedDisk_hasSum hγ (k := 1) ⟨zero_le_one, le_rfl⟩ hh hg
    hh_sum hg_sum (fun z hz ↦ by simpa using (hdil_lt z hz).le) hρ0 ?_
  rw [show (3 : ℝ) + 2 * 1 + γ = 5 + γ by ring]; exact hρ

/-- Sharpness of the sense-preserving harmonic Bohr radius $(1 + \gamma) / (5 + \gamma)$ on
`shiftedDisk γ`. -/
theorem exists_sensePreserving_shiftedDisk_one_lt_bohrMajorant {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hρ_gt : (1 + γ) / (5 + γ) < ρ) (hρ1 : ρ < 1) :
    ∃ h g : ℂ → ℂ, IsBoundedAnalyticOn (shiftedDisk γ) h ∧ DifferentiableOn ℂ g (shiftedDisk γ) ∧
      InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧
      Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (shiftedDisk γ) ∧ g 0 = 0 ∧
      1 < Complex.bohrMajorant h ρ +
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ * ρ ^ (n + 1) := by
  have h5pg : 0 < 5 + γ := by linarith [hγ.1]
  have hρ_pos : 0 < ρ := (div_pos (by linarith [hγ.1]) h5pg).trans hρ_gt
  have hmul_gt : 1 + γ < ρ * (5 + γ) := (div_lt_iff₀ h5pg).mp hρ_gt
  have hk_div : ((1 + γ) / ρ - (3 + γ)) / 2 < 1 := by
    linarith [(div_lt_iff₀ hρ_pos).mpr (by linarith : 1 + γ < (5 + γ) * ρ)]
  set tk : ℝ := max 0 (((1 + γ) / ρ - (3 + γ)) / 2)
  have htk0 : 0 ≤ tk := le_max_left _ _; have htk1 : tk < 1 := max_lt zero_lt_one hk_div
  set k : ℝ := (tk + 1) / 2
  have hk_mem : k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
  have hρ_k : (1 + γ) / (3 + 2 * k + γ) < ρ := by
    rw [div_lt_iff₀ (by linarith [hγ.1, hk_mem.1])]
    have h2k : (1 + γ) / ρ - (3 + γ) < 2 * k := by
      have := le_max_right 0 (((1 + γ) / ρ - (3 + γ)) / 2); dsimp [k]; linarith
    linarith [(div_lt_iff₀ hρ_pos).mp (by linarith : (1 + γ) / ρ < 3 + 2 * k + γ)]
  obtain ⟨a, ha_mem, hh, hg, hharm, hg0, hdg, hgt⟩ :=
    exists_originHarmonic_param_one_lt hγ hk_mem.1.le hρ_k hρ1
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_mem.1.le, ha_mem.2⟩
  refine ⟨originShiftedMoebius γ a, fun z ↦ (k : ℂ) * (originShiftedMoebius γ a z - (a : ℂ)),
    hh, hg, hharm, ?_, hg0, hgt⟩
  rw [Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh.differentiableOn.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
    (fun z hz ↦ hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))]
  intro z hz
  obtain ⟨hb, heq⟩ := originShiftedMoebius_eq_bohrExtremal_comp_toUnitDisk hγ ha_ico
  have hb_abs : |(a + γ) / (1 + a * γ)| < 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have hpos : 0 < ‖deriv (originShiftedMoebius γ a) z‖ := by
    rw [(eventuallyEq_of_mem ((isOpen_shiftedDisk γ).mem_nhds hz) heq).deriv_eq]
    exact norm_pos_iff.mpr (deriv_shiftedMoebiusExtremal_ne_zero hγ.2 hb_abs hz)
  rw [hdg z hz]; exact (mul_lt_iff_lt_one_left hpos).mpr hk_mem.2

end HarmonicUnitBohr

end Papers.arxiv_2603_16834
