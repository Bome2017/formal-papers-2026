module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_28940.SensingZones

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Sector and Disk Chord Geometry and LoS-Thinned Chord Intensities

This module formalizes the geometric cross-sections of Figure 4 and the LoS-thinned chord
intensities of Theorem 3 and Corollary 3.5 (`arXiv:2606.28940v1`):

1. **Symmetric sector cross-sections (Figure 4, eqs. `\label{vchord}`–`\label{hcord}`)**:
   horizontal and vertical chord intervals `horizChordInterval`, `vertChordInterval` and chord
   lengths `horizChordLength`, `vertChordLength` for all signed offsets $\rho \in \mathbb{R}$,
   exact slice characterizations and Lebesgue cross-section lengths, and exact axis projections
   `yProj` and `xProj` of `cartesianSectorRegion rs γ`.
2. **Symmetric full-scan disk cross-sections (Corollary 3.5)**:
   `diskChordInterval` and exact horizontal/vertical cross-sections and projections of
   `closedDisk2D (0, 0) rs`.
3. **LoS-thinned chord intensities (`\label{Lambdah}`–`\label{Lambdav}`, line 966)**:
   `horizChordIntensity`, `vertChordIntensity`, and `omniChordIntensity`, together with
   no-blockage reductions, symmetry under $\rho \mapsto -\rho$, nonnegativity, strict positivity,
   and continuity/measurability on bounded intervals.

## Main declarations

- `Papers.arxiv_2606_28940.horizChordInterval`, `Papers.arxiv_2606_28940.horizChordLength`,
  `Papers.arxiv_2606_28940.vertChordHalfLength`, `Papers.arxiv_2606_28940.vertChordInterval`,
  `Papers.arxiv_2606_28940.vertChordLength`, `Papers.arxiv_2606_28940.diskChordInterval`:
  symmetric sector and disk chords.
- `Papers.arxiv_2606_28940.yProj_cartesianSectorRegion`,
  `Papers.arxiv_2606_28940.xProj_cartesianSectorRegion`,
  `Papers.arxiv_2606_28940.yProj_closedDisk2D_zero`,
  `Papers.arxiv_2606_28940.xProj_closedDisk2D_zero`:
  exact axis projections and cross-section lengths.
- `Papers.arxiv_2606_28940.horizChordIntensity`,
  `Papers.arxiv_2606_28940.vertChordIntensity`,
  `Papers.arxiv_2606_28940.omniChordIntensity`,
  `Papers.arxiv_2606_28940.chordIntensity_no_blockage`,
  `Papers.arxiv_2606_28940.omniChordIntensity_one_pos`:
  LoS-thinned Poisson mean counts along horizontal, vertical, and omnidirectional chords.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section III, eqs. (32)–(35), line 865, Corollary 3.5 line 966,
  Figure 4, and Appendix C (`\label{proofthmpmf}`, line 1861).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Figure 4: Symmetric horizontal, vertical, and full-disk chord intervals -/

/-- Horizontal chord interval $\ell_{\mathrm{h}}(\rho, \gamma) =
\left[|\rho|\cot(\gamma/2),\; \sqrt{r_{\mathrm{s}}^2 - \rho^2}\right]$ at signed ordinate
$\rho \in \mathbb{R}$. -/
def horizChordInterval (rs γ ρ : ℝ) : Set ℝ :=
  Icc (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (√(rs ^ 2 - ρ ^ 2))

/-- Defining equation for `horizChordInterval`. -/
theorem horizChordInterval_def (rs γ ρ : ℝ) :
    horizChordInterval rs γ ρ =
      Icc (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))) (√(rs ^ 2 - ρ ^ 2)) := (rfl)

/-- Length $|\ell_{\mathrm{h}}(\rho, \gamma)| = \sqrt{r_{\mathrm{s}}^2 - \rho^2} -
|\rho|\cot(\gamma/2)$ of the horizontal chord. -/
def horizChordLength (rs γ ρ : ℝ) : ℝ :=
  √(rs ^ 2 - ρ ^ 2) - |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))

/-- Defining equation for `horizChordLength`. -/
theorem horizChordLength_def (rs γ ρ : ℝ) :
    horizChordLength rs γ ρ =
      √(rs ^ 2 - ρ ^ 2) - |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) := (rfl)

/-- Symmetry of `horizChordInterval` under $\rho \mapsto -\rho$. -/
@[simp]
theorem horizChordInterval_neg (rs γ ρ : ℝ) :
    horizChordInterval rs γ (-ρ) = horizChordInterval rs γ ρ := by
  simp [horizChordInterval_def]

/-- Symmetry of `horizChordLength` under $\rho \mapsto -\rho$. -/
@[simp]
theorem horizChordLength_neg (rs γ ρ : ℝ) :
    horizChordLength rs γ (-ρ) = horizChordLength rs γ ρ := by
  simp [horizChordLength_def]

/-- For $\rho \ge 0$, `horizChordLength` simplifies to
$\sqrt{r_{\mathrm{s}}^2 - \rho^2} - \rho\cot(\gamma/2)$. -/
theorem horizChordLength_of_nonneg {rs γ ρ : ℝ} (hρ : 0 ≤ ρ) :
    horizChordLength rs γ ρ = √(rs ^ 2 - ρ ^ 2) - ρ * (Real.cos (γ / 2) / Real.sin (γ / 2)) := by
  rw [horizChordLength_def, abs_of_nonneg hρ]

/-- Half-length $\min\!\left(\sqrt{r_{\mathrm{s}}^2 - \rho^2},\; \rho\tan(\gamma/2)\right)$ of the
vertical chord at abscissa $\rho$. -/
def vertChordHalfLength (rs γ ρ : ℝ) : ℝ :=
  min (√(rs ^ 2 - ρ ^ 2)) (ρ * Real.tan (γ / 2))

/-- Defining equation for `vertChordHalfLength`. -/
theorem vertChordHalfLength_def (rs γ ρ : ℝ) :
    vertChordHalfLength rs γ ρ = min (√(rs ^ 2 - ρ ^ 2)) (ρ * Real.tan (γ / 2)) := (rfl)

/-- Vertical chord interval $\ell_{\mathrm{v}}(\rho, \gamma)$ at abscissa $\rho$. -/
def vertChordInterval (rs γ ρ : ℝ) : Set ℝ :=
  Icc (-vertChordHalfLength rs γ ρ) (vertChordHalfLength rs γ ρ)

/-- Defining equation for `vertChordInterval`. -/
theorem vertChordInterval_def (rs γ ρ : ℝ) :
    vertChordInterval rs γ ρ =
      Icc (-vertChordHalfLength rs γ ρ) (vertChordHalfLength rs γ ρ) := (rfl)

/-- Length $|\ell_{\mathrm{v}}(\rho, \gamma)| = 2\min\!\left(\sqrt{r_{\mathrm{s}}^2 - \rho^2},\;
\rho\tan(\gamma/2)\right)$ of the vertical chord. -/
def vertChordLength (rs γ ρ : ℝ) : ℝ :=
  2 * min (√(rs ^ 2 - ρ ^ 2)) (ρ * Real.tan (γ / 2))

/-- Defining equation for `vertChordLength`. -/
theorem vertChordLength_def (rs γ ρ : ℝ) :
    vertChordLength rs γ ρ = 2 * min (√(rs ^ 2 - ρ ^ 2)) (ρ * Real.tan (γ / 2)) := (rfl)

/-- Full-disk chord interval $[-\sqrt{r_{\mathrm{s}}^2 - \rho^2}, \sqrt{r_{\mathrm{s}}^2 -
\rho^2}]$ for the full-scan disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$. -/
def diskChordInterval (rs ρ : ℝ) : Set ℝ :=
  Icc (-√(rs ^ 2 - ρ ^ 2)) (√(rs ^ 2 - ρ ^ 2))

/-- Defining equation for `diskChordInterval`. -/
theorem diskChordInterval_def (rs ρ : ℝ) :
    diskChordInterval rs ρ = Icc (-√(rs ^ 2 - ρ ^ 2)) (√(rs ^ 2 - ρ ^ 2)) := (rfl)

/-- For $0 < \gamma < \pi$ and $|\rho| \le r_{\mathrm{s}} \sin(\gamma / 2)$, the horizontal
chord length $|\ell_{\mathrm{h}}(\rho, \gamma)|$ is nonnegative. -/
theorem horizChordLength_nonneg {rs γ ρ : ℝ} (hrs : 0 ≤ rs)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ : |ρ| ≤ rs * Real.sin (γ / 2)) :
    0 ≤ horizChordLength rs γ ρ := by
  have hsin : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [horizChordLength_def, sub_nonneg]
  have h1 : |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ rs * Real.cos (γ / 2) := by
    calc |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))
        ≤ (rs * Real.sin (γ / 2)) * (Real.cos (γ / 2) / Real.sin (γ / 2)) :=
          mul_le_mul_of_nonneg_right hρ (div_nonneg hcos.le hsin.le)
      _ = rs * Real.cos (γ / 2) := by field_simp [hsin.ne']
  have hρ2 : ρ ^ 2 ≤ (rs * Real.sin (γ / 2)) ^ 2 := by
    rw [← sq_abs ρ]
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hrs hsin.le)])
  have hcs := Real.sin_sq_add_cos_sq (γ / 2)
  have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := by nlinarith
  have h2 : rs * Real.cos (γ / 2) ≤ √(rs ^ 2 - ρ ^ 2) := by
    rw [Real.le_sqrt (mul_nonneg hrs hcos.le) hsub]
    nlinarith
  exact h1.trans h2

/-- Symmetric horizontal chord cross-section of the sector: for $0 \le r_{\mathrm{s}}$,
$0 < \gamma < \pi$, and $|\rho| \le r_{\mathrm{s}}$, a point $(x, \rho)$ lies in
`cartesianSectorRegion rs γ` iff $x \in \mathrm{horizChordInterval}\, r_{\mathrm{s}}\,
\gamma\, \rho$. -/
theorem mem_cartesianSectorRegion_horiz_iff {rs γ ρ x : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ : |ρ| ≤ rs) :
    (x, ρ) ∈ cartesianSectorRegion rs γ ↔ x ∈ horizChordInterval rs γ ρ := by
  have hsin : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := by
    rw [← sq_abs ρ]
    nlinarith [abs_nonneg ρ]
  rw [mem_cartesianSectorRegion_iff, horizChordInterval_def, mem_Icc]
  dsimp only
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀ hcos]
  have hang_iff : |ρ| * Real.cos (γ / 2) ≤ x * Real.sin (γ / 2) ↔
      |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ x := by
    rw [← div_le_iff₀ hsin, mul_div_assoc]
  rw [hang_iff]
  constructor
  · rintro ⟨hx0, hxd, hxa⟩
    refine ⟨hxa, ?_⟩
    rw [← Real.sqrt_sq hx0]
    exact Real.sqrt_le_sqrt (by linarith)
  · rintro ⟨hxa, hxd⟩
    have hx0 : 0 ≤ x := le_trans (mul_nonneg (abs_nonneg ρ) (div_nonneg hcos.le hsin.le)) hxa
    refine ⟨hx0, ?_, hxa⟩
    have hsq := (Real.le_sqrt hx0 hsub).mp hxd
    linarith

/-- If `(x, ρ) ∈ cartesianSectorRegion rs γ` with $0 \le r_{\mathrm{s}}$ and $0 < \gamma < \pi$,
then $|\rho| \le r_{\mathrm{s}} \sin(\gamma / 2)$. -/
theorem abs_le_mul_sin_of_mem_cartesianSectorRegion {rs γ ρ x : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hp : (x, ρ) ∈ cartesianSectorRegion rs γ) :
    |ρ| ≤ rs * Real.sin (γ / 2) := by
  have hsin : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hρ_le_rs : |ρ| ≤ rs := by
    rw [mem_cartesianSectorRegion_iff] at hp
    rcases hp with ⟨_, hdisk, _⟩
    dsimp only at hdisk
    have hsq : ρ ^ 2 ≤ rs ^ 2 := by linarith [sq_nonneg x]
    rw [← sq_abs ρ] at hsq
    nlinarith [abs_nonneg ρ]
  have hchord := (mem_cartesianSectorRegion_horiz_iff hrs hγ0 hγπ hρ_le_rs).mp hp
  have hle : |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ √(rs ^ 2 - ρ ^ 2) :=
    hchord.1.trans hchord.2
  have hmul : |ρ| * Real.cos (γ / 2) ≤ √(rs ^ 2 - ρ ^ 2) * Real.sin (γ / 2) := by
    rwa [mul_div_assoc', div_le_iff₀ hsin] at hle
  have hsq : (|ρ| * Real.cos (γ / 2)) ^ 2 ≤ (√(rs ^ 2 - ρ ^ 2) * Real.sin (γ / 2)) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg ρ) hcos.le),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsin.le)]
      exact hmul)
  have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := by
    rw [← sq_abs ρ]
    nlinarith [abs_nonneg ρ]
  rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hsub] at hsq
  have hcs := Real.sin_sq_add_cos_sq (γ / 2)
  have hsq_final : |ρ| ^ 2 ≤ (rs * Real.sin (γ / 2)) ^ 2 := by
    rw [sq_abs]
    nlinarith
  nlinarith [abs_nonneg ρ, mul_nonneg hrs hsin.le]

/-- Exact horizontal cross-section Lebesgue length of `cartesianSectorRegion rs γ` for every
signed ordinate $\rho \in \mathbb{R}$. -/
theorem volume_real_horizSlice_cartesianSectorRegion {rs γ ρ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    volume.real {x : ℝ | (x, ρ) ∈ cartesianSectorRegion rs γ} =
      if |ρ| ≤ rs * Real.sin (γ / 2) then horizChordLength rs γ ρ else 0 := by
  by_cases hρ : |ρ| ≤ rs * Real.sin (γ / 2)
  · have hsin_le : Real.sin (γ / 2) ≤ 1 := Real.sin_le_one _
    have hρ_rs : |ρ| ≤ rs := hρ.trans (mul_le_of_le_one_right hrs hsin_le)
    have hset : {x : ℝ | (x, ρ) ∈ cartesianSectorRegion rs γ} = horizChordInterval rs γ ρ := by
      ext x
      exact mem_cartesianSectorRegion_horiz_iff hrs hγ0 hγπ hρ_rs
    have hlen := horizChordLength_nonneg hrs hγ0 hγπ hρ
    rw [horizChordLength_def] at hlen
    simp only [hρ, ↓reduceIte, hset, horizChordInterval_def, measureReal_def, Real.volume_Icc,
      horizChordLength_def, ENNReal.toReal_ofReal hlen]
  · have hemp : {x : ℝ | (x, ρ) ∈ cartesianSectorRegion rs γ} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      exact hρ (abs_le_mul_sin_of_mem_cartesianSectorRegion hrs hγ0 hγπ hx)
    simp only [hρ, ↓reduceIte, hemp, measureReal_empty]

/-- Exact $\mathsf{y}$-axis projection of `cartesianSectorRegion rs γ`:
$\mathsf{P}_y(\mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}}, \gamma)) =
[-r_{\mathrm{s}}\sin(\gamma/2),\, r_{\mathrm{s}}\sin(\gamma/2)]$. -/
theorem yProj_cartesianSectorRegion {rs γ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    yProj (cartesianSectorRegion rs γ) =
      Icc (-(rs * Real.sin (γ / 2))) (rs * Real.sin (γ / 2)) := by
  have hsin_le : Real.sin (γ / 2) ≤ 1 := Real.sin_le_one _
  ext ρ
  simp only [yProj_def, mem_image, Prod.exists, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨x, y, hx, rfl⟩
    exact abs_le_mul_sin_of_mem_cartesianSectorRegion hrs hγ0 hγπ hx
  · intro hρ
    have hρ_rs : |ρ| ≤ rs := hρ.trans (mul_le_of_le_one_right hrs hsin_le)
    have hlen := horizChordLength_nonneg hrs hγ0 hγπ hρ
    rw [horizChordLength_def, sub_nonneg] at hlen
    exact ⟨√(rs ^ 2 - ρ ^ 2), ρ,
      (mem_cartesianSectorRegion_horiz_iff hrs hγ0 hγπ hρ_rs).mpr ⟨hlen, le_rfl⟩, rfl⟩

/-- The $\mathsf{y}$-projection length of `cartesianSectorRegion rs γ` is
$2 r_{\mathrm{s}} \sin(\gamma / 2)$. -/
theorem volume_real_yProj_cartesianSectorRegion {rs γ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    volume.real (yProj (cartesianSectorRegion rs γ)) = 2 * rs * Real.sin (γ / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (γ / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  rw [yProj_cartesianSectorRegion hrs hγ0 hγπ, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by nlinarith)]
  ring

/-- Vertical chord cross-section of the sector for all $\rho \in \mathbb{R}$. -/
theorem mem_cartesianSectorRegion_vert_iff {rs γ ρ y : ℝ} (hrs : 0 ≤ rs) :
    (ρ, y) ∈ cartesianSectorRegion rs γ ↔
      0 ≤ ρ ∧ ρ ≤ rs ∧ y ∈ vertChordInterval rs γ ρ := by
  rw [mem_cartesianSectorRegion_iff, vertChordInterval_def, vertChordHalfLength_def,
    mem_Icc, ← abs_le, le_min_iff]
  dsimp only
  constructor
  · rintro ⟨hρ0, hdisk, ha⟩
    have hρ2 : ρ ^ 2 ≤ rs ^ 2 := by linarith [sq_nonneg y]
    have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := sub_nonneg.mpr hρ2
    have hρ_rs : ρ ≤ rs := by nlinarith
    refine ⟨hρ0, hρ_rs, ?_, ha⟩
    rw [← Real.sqrt_sq_eq_abs y, Real.sqrt_le_sqrt_iff hsub]
    linarith
  · rintro ⟨hρ0, hρ_rs, hd, ha⟩
    have hρ2 : ρ ^ 2 ≤ rs ^ 2 := by nlinarith
    have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := sub_nonneg.mpr hρ2
    rw [← Real.sqrt_sq_eq_abs y, Real.sqrt_le_sqrt_iff hsub] at hd
    exact ⟨hρ0, by linarith, ha⟩

/-- Exact vertical cross-section Lebesgue length of `cartesianSectorRegion rs γ` for every
abscissa $\rho \in \mathbb{R}$. -/
theorem volume_real_vertSlice_cartesianSectorRegion {rs γ ρ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    volume.real {y : ℝ | (ρ, y) ∈ cartesianSectorRegion rs γ} =
      if ρ ∈ Icc 0 rs then vertChordLength rs γ ρ else 0 := by
  by_cases hρ : ρ ∈ Icc 0 rs
  · have htan : 0 < Real.tan (γ / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hhalf : 0 ≤ vertChordHalfLength rs γ ρ := by
      rw [vertChordHalfLength_def]
      exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ.1 htan.le)
    have hlen : 0 ≤ vertChordHalfLength rs γ ρ - -vertChordHalfLength rs γ ρ := by linarith
    have hset : {y : ℝ | (ρ, y) ∈ cartesianSectorRegion rs γ} = vertChordInterval rs γ ρ := by
      ext y
      simp [mem_cartesianSectorRegion_vert_iff hrs, hρ.1, hρ.2]
    simp only [hρ, ↓reduceIte, hset, vertChordInterval_def, measureReal_def]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal hlen, vertChordLength_def, vertChordHalfLength_def]
    ring
  · have hemp : {y : ℝ | (ρ, y) ∈ cartesianSectorRegion rs γ} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have ⟨h0, hrs', _⟩ := (mem_cartesianSectorRegion_vert_iff hrs).mp hy
      exact hρ ⟨h0, hrs'⟩
    simp only [hρ, ↓reduceIte, hemp, measureReal_empty]

/-- Exact $\mathsf{x}$-axis projection of `cartesianSectorRegion rs γ`:
$\mathsf{P}_x(\mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}}, \gamma)) = [0, r_{\mathrm{s}}]$. -/
theorem xProj_cartesianSectorRegion {rs γ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    xProj (cartesianSectorRegion rs γ) = Icc 0 rs := by
  have htan : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  ext ρ
  simp only [xProj_def, mem_image, Prod.exists, mem_Icc]
  constructor
  · rintro ⟨x, y, hy, rfl⟩
    have ⟨h0, hrs', _⟩ := (mem_cartesianSectorRegion_vert_iff hrs).mp hy
    exact ⟨h0, hrs'⟩
  · rintro ⟨h0, hle⟩
    refine ⟨ρ, 0, ?_, rfl⟩
    rw [mem_cartesianSectorRegion_iff]
    dsimp only
    rw [abs_zero]
    exact ⟨h0, by nlinarith, mul_nonneg h0 htan.le⟩

/-- The $\mathsf{x}$-projection length of `cartesianSectorRegion rs γ` is $r_{\mathrm{s}}$. -/
theorem volume_real_xProj_cartesianSectorRegion {rs γ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    volume.real (xProj (cartesianSectorRegion rs γ)) = rs := by
  rw [xProj_cartesianSectorRegion hrs hγ0 hγπ, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hrs]

/-- Symmetric horizontal cross-section of the full-scan disk $\mathbf{b}_2(\mathrm{o},
r_{\mathrm{s}})$. -/
theorem mem_closedDisk2D_horiz_iff {rs ρ x : ℝ} (hrs : 0 ≤ rs) :
    (x, ρ) ∈ closedDisk2D (0, 0) rs ↔ |ρ| ≤ rs ∧ x ∈ diskChordInterval rs ρ := by
  rw [mem_closedDisk2D_iff, diskChordInterval_def, mem_Icc, ← abs_le]
  dsimp only
  simp only [sub_zero]
  constructor
  · intro hdisk
    have hρ2 : ρ ^ 2 ≤ rs ^ 2 := by linarith [sq_nonneg x]
    have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := sub_nonneg.mpr hρ2
    refine ⟨by rw [← sq_abs ρ] at hρ2; nlinarith [abs_nonneg ρ], ?_⟩
    rw [← Real.sqrt_sq_eq_abs x, Real.sqrt_le_sqrt_iff hsub]
    linarith
  · rintro ⟨hρ, hx⟩
    have hρ2 : ρ ^ 2 ≤ rs ^ 2 := by rw [← sq_abs ρ]; nlinarith [abs_nonneg ρ]
    have hsub : 0 ≤ rs ^ 2 - ρ ^ 2 := sub_nonneg.mpr hρ2
    rw [← Real.sqrt_sq_eq_abs x, Real.sqrt_le_sqrt_iff hsub] at hx
    linarith

/-- Symmetric vertical cross-section of the full-scan disk $\mathbf{b}_2(\mathrm{o},
r_{\mathrm{s}})$. -/
theorem mem_closedDisk2D_vert_iff {rs ρ y : ℝ} (hrs : 0 ≤ rs) :
    (ρ, y) ∈ closedDisk2D (0, 0) rs ↔ |ρ| ≤ rs ∧ y ∈ diskChordInterval rs ρ := by
  have hswap : (ρ, y) ∈ closedDisk2D (0, 0) rs ↔ (y, ρ) ∈ closedDisk2D (0, 0) rs := by
    simp only [mem_closedDisk2D_iff, sub_zero, add_comm]
  rw [hswap]
  exact mem_closedDisk2D_horiz_iff hrs

/-- Exact $\mathsf{y}$-axis projection of `closedDisk2D (0, 0) rs` is $[-r_{\mathrm{s}},
r_{\mathrm{s}}]$. -/
theorem yProj_closedDisk2D_zero {rs : ℝ} (hrs : 0 ≤ rs) :
    yProj (closedDisk2D (0, 0) rs) = Icc (-rs) rs := by
  ext ρ
  simp only [yProj_def, mem_image, Prod.exists, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨x, y, hx, rfl⟩
    exact ((mem_closedDisk2D_horiz_iff hrs).mp hx).1
  · intro hρ
    refine ⟨0, ρ, (mem_closedDisk2D_horiz_iff hrs).mpr ⟨hρ, ?_⟩, rfl⟩
    rw [diskChordInterval_def, mem_Icc]
    exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩

/-- Exact $\mathsf{x}$-axis projection of `closedDisk2D (0, 0) rs` is $[-r_{\mathrm{s}},
r_{\mathrm{s}}]$. -/
theorem xProj_closedDisk2D_zero {rs : ℝ} (hrs : 0 ≤ rs) :
    xProj (closedDisk2D (0, 0) rs) = Icc (-rs) rs := by
  ext ρ
  simp only [xProj_def, mem_image, Prod.exists, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨x, y, hy, rfl⟩
    exact ((mem_closedDisk2D_vert_iff hrs).mp hy).1
  · intro hρ
    refine ⟨ρ, 0, (mem_closedDisk2D_vert_iff hrs).mpr ⟨hρ, ?_⟩, rfl⟩
    rw [diskChordInterval_def, mem_Icc]
    exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩

/-- Both projections of `closedDisk2D (0, 0) rs` have Lebesgue length $2 r_{\mathrm{s}}$
(yielding total road-hitting span $4 r_{\mathrm{s}}$). -/
theorem volume_real_proj_closedDisk2D_zero {rs : ℝ} (hrs : 0 ≤ rs) :
    volume.real (yProj (closedDisk2D (0, 0) rs)) = 2 * rs ∧
      volume.real (xProj (closedDisk2D (0, 0) rs)) = 2 * rs := by
  rw [yProj_closedDisk2D_zero hrs, xProj_closedDisk2D_zero hrs, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  exact ⟨by ring, by ring⟩

/-! ### LoS-thinned chord intensities $\Lambda_{\mathrm{h}}, \Lambda_{\mathrm{v}}, \Lambda$ -/

/-- Expected number $\Lambda_{\mathrm{h}}(\rho)$ of LoS-detectable vehicles on a horizontal chord
at signed ordinate $\rho \in \mathbb{R}$:
$$\Lambda_{\mathrm{h}}(\rho) = \int_{|\rho|\cot(\gamma/2)}^{\sqrt{r_{\mathrm{s}}^2 - \rho^2}}
  \lambda\, p_{\mathsf{L}}\!\left(\sqrt{x^2 + \rho^2}, H\right) \mathrm{d}x.$$ -/
def horizChordIntensity (a b H rs γ lamV ρ : ℝ) : ℝ :=
  ∫ x in (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)))..√(rs ^ 2 - ρ ^ 2),
    lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H

/-- Defining equation for `horizChordIntensity`. -/
theorem horizChordIntensity_def (a b H rs γ lamV ρ : ℝ) :
    horizChordIntensity a b H rs γ lamV ρ =
      ∫ x in (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)))..√(rs ^ 2 - ρ ^ 2),
        lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H := (rfl)

/-- Symmetry of `horizChordIntensity` under $\rho \mapsto -\rho$. -/
@[simp]
theorem horizChordIntensity_neg (a b H rs γ lamV ρ : ℝ) :
    horizChordIntensity a b H rs γ lamV (-ρ) = horizChordIntensity a b H rs γ lamV ρ := by
  simp [horizChordIntensity_def]

/-- Expected number $\Lambda_{\mathrm{v}}(\rho)$ of LoS-detectable vehicles on a vertical chord at
abscissa $\rho$. -/
def vertChordIntensity (a b H rs γ lamV ρ : ℝ) : ℝ :=
  ∫ y in (-vertChordHalfLength rs γ ρ)..(vertChordHalfLength rs γ ρ),
    lamV * losProb a b (√(ρ ^ 2 + y ^ 2)) H

/-- Defining equation for `vertChordIntensity`. -/
theorem vertChordIntensity_def (a b H rs γ lamV ρ : ℝ) :
    vertChordIntensity a b H rs γ lamV ρ =
      ∫ y in (-vertChordHalfLength rs γ ρ)..(vertChordHalfLength rs γ ρ),
        lamV * losProb a b (√(ρ ^ 2 + y ^ 2)) H := (rfl)

/-- Full-disk LoS-thinned chord vehicle intensity $\Lambda(\rho)$ for an omnidirectional /
full-scan sensing disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$:
$$\Lambda(\rho) = 2 \int_0^{\sqrt{r_{\mathrm{s}}^2 - \rho^2}}
  \lambda\, p_{\mathsf{L}}\!\left(\sqrt{x^2 + \rho^2}, H\right)\mathrm{d}x.$$ -/
def omniChordIntensity (a b H rs lamV ρ : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..√(rs ^ 2 - ρ ^ 2), lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H

/-- Defining equation for `omniChordIntensity`. -/
theorem omniChordIntensity_def (a b H rs lamV ρ : ℝ) :
    omniChordIntensity a b H rs lamV ρ =
      2 * ∫ x in (0 : ℝ)..√(rs ^ 2 - ρ ^ 2), lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H := (rfl)

/-- Symmetry of `omniChordIntensity` under $\rho \mapsto -\rho$. -/
@[simp]
theorem omniChordIntensity_neg (a b H rs lamV ρ : ℝ) :
    omniChordIntensity a b H rs lamV (-ρ) = omniChordIntensity a b H rs lamV ρ := by
  simp [omniChordIntensity_def]

/-- No-blockage reduction: when $p_{\mathsf{L}} \equiv 1$ ($a = 0$),
$\Lambda_{\mathrm{h}}(\rho) = \lambda |\ell_{\mathrm{h}}(\rho, \gamma)|$ and
$\Lambda_{\mathrm{v}}(\rho) = \lambda |\ell_{\mathrm{v}}(\rho, \gamma)|$. -/
theorem chordIntensity_no_blockage (b H rs γ lamV ρ : ℝ) :
    horizChordIntensity 0 b H rs γ lamV ρ = lamV * horizChordLength rs γ ρ ∧
      vertChordIntensity 0 b H rs γ lamV ρ = lamV * vertChordLength rs γ ρ := by
  constructor
  · simp [horizChordIntensity_def, horizChordLength_def, mul_comm]
  · simp [vertChordIntensity_def, vertChordLength_def, vertChordHalfLength_def]
    ring

/-- Linear scaling of `omniChordIntensity` with vehicular density $\lambda$:
$\Lambda(\rho; \lambda) = \lambda \cdot \Lambda(\rho; 1)$. -/
theorem omniChordIntensity_eq_mul_unit (a b H rs lamV ρ : ℝ) :
    omniChordIntensity a b H rs lamV ρ = lamV * omniChordIntensity a b H rs 1 ρ := by
  simp only [omniChordIntensity_def, one_mul, intervalIntegral.integral_const_mul]
  ring

private lemma continuous_losProb_comp {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {α : Type*}
    [TopologicalSpace α] {g : α → ℝ} (hg : Continuous g) (hg_pos : ∀ z, 0 < g z) :
    Continuous (fun z ↦ losProb a b (g z) H) := by
  by_cases hH : 0 < H
  · exact (continuous_losProb ha b hH).comp hg
  · have heq : (fun z ↦ losProb a b (g z) H) =
        fun z ↦ 1 / (1 + a * Real.exp (-b * ((180 / Real.pi) * Real.arctan (H / g z) - a))) := by
      ext z
      simp [losProb_def, elevationAngle_def, hH]
    rw [heq]
    have hdiv : Continuous (fun z ↦ H / g z) := continuous_const.div hg fun z ↦ (hg_pos z).ne'
    have harctan : Continuous (fun z ↦ Real.arctan (H / g z)) := continuous_arctan.comp hdiv
    have hexp : Continuous
        (fun z ↦ 1 + a * Real.exp (-b * ((180 / Real.pi) * Real.arctan (H / g z) - a))) := by
      fun_prop
    refine continuous_const.div hexp fun z ↦ ?_
    have := mul_nonneg ha
      (Real.exp_nonneg (-b * ((180 / Real.pi) * Real.arctan (H / g z) - a)))
    linarith

/-- For $a \ge 0$, $0 < r_{\mathrm{s}}$, and $0 < |\rho| < r_{\mathrm{s}}$, the unit-density disk
chord integral $\Lambda(\rho; 1)$ is strictly positive. -/
theorem omniChordIntensity_one_pos {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {rs ρ : ℝ}
    (hrs : 0 < rs) (hρ0 : 0 < ρ) (hρlt : ρ < rs) :
    0 < omniChordIntensity a b H rs 1 ρ := by
  have hsub : 0 < rs ^ 2 - ρ ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hρ0, abs_of_pos hrs]))
  have hL : 0 < √(rs ^ 2 - ρ ^ 2) := Real.sqrt_pos.mpr hsub
  have hcont : Continuous (fun x : ℝ ↦ (1 : ℝ) * losProb a b (√(x ^ 2 + ρ ^ 2)) H) := by
    refine continuous_const.mul (continuous_losProb_comp ha b H (by fun_prop) fun x ↦ ?_)
    exact Real.sqrt_pos.mpr (by positivity)
  rw [omniChordIntensity_def]
  exact mul_pos two_pos (intervalIntegral.integral_pos hL hcont.continuousOn
    (fun x _ ↦ by linarith [losProb_pos ha b (√(x ^ 2 + ρ ^ 2)) H])
    ⟨0, left_mem_Icc.mpr hL.le, by linarith [losProb_pos ha b (√(0 ^ 2 + ρ ^ 2)) H]⟩)

/-- Measurability of `(x, y) ↦ losProb a b (√(x ^ 2 + y ^ 2)) H` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_losProb_euclid (a b H : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ losProb a b (√(p.1 ^ 2 + p.2 ^ 2)) H) :=
  (measurable_losProb a b H).comp
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt)

/-- For `a ≥ 0`, `|losProb a b r H| ≤ 1`. -/
theorem abs_losProb_le_one {a : ℝ} (ha : 0 ≤ a) (b r H : ℝ) : |losProb a b r H| ≤ 1 :=
  abs_le.mpr ⟨by linarith [losProb_pos ha b r H], losProb_le_one ha b r H⟩

/-- Interval integrability of the chord LoS integrand `x ↦ lamV * losProb a b (√(x^2 + ρ^2)) H`
on any interval `u..v`. -/
theorem intervalIntegrable_lamV_mul_losProb {a : ℝ} (ha : 0 ≤ a) (b H lamV ρ u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H) volume u v := by
  have hm : Measurable (fun x : ℝ ↦ lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H) :=
    measurable_const.mul ((measurable_losProb a b H).comp
      (((measurable_id.pow_const 2).add measurable_const).sqrt))
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  refine MeasureTheory.Integrable.mono' (g := fun _ ↦ |lamV|) (integrableOn_const (by simp))
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |lamV| * |losProb a b (√(x ^ 2 + ρ ^ 2)) H|
      ≤ |lamV| * 1 := mul_le_mul_of_nonneg_left (abs_losProb_le_one ha b _ H) (abs_nonneg lamV)
    _ = |lamV| := mul_one _

/-- Helper: measurability of a parametric interval integral with measurable endpoints and jointly
measurable integrand. -/
private lemma measurable_parametric_intervalIntegral {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun ρ : ℝ ↦ ∫ x in u ρ..v ρ, f (ρ, x) := by
  have hind (ρ : ℝ) :
      (∫ x in u ρ..v ρ, f (ρ, x)) =
        ∫ x : ℝ, (if u ρ ≤ v ρ then
          if u ρ < x ∧ x ≤ v ρ then f (ρ, x) else 0
        else
          -(if v ρ < x ∧ x ≤ u ρ then f (ρ, x) else 0)) := by
    by_cases huv : u ρ ≤ v ρ
    · rw [intervalIntegral.integral_of_le huv]
      simp only [huv, ↓reduceIte]
      have hset : (Ioc (u ρ) (v ρ)).indicator (fun x ↦ f (ρ, x)) =
          fun x ↦ if u ρ < x ∧ x ≤ v ρ then f (ρ, x) else 0 := by
        ext x; simp [indicator, mem_Ioc]
      rw [← hset, integral_indicator measurableSet_Ioc]
    · have hvu : v ρ ≤ u ρ := le_of_not_ge huv
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hvu]
      simp only [huv, ↓reduceIte, integral_neg]
      congr 1
      have hset : (Ioc (v ρ) (u ρ)).indicator (fun x ↦ f (ρ, x)) =
          fun x ↦ if v ρ < x ∧ x ≤ u ρ then f (ρ, x) else 0 := by
        ext x; simp [indicator, mem_Ioc]
      rw [← hset, integral_indicator measurableSet_Ioc]
  simp_rw [hind]
  have hS_uv : MeasurableSet {p : ℝ × ℝ | u p.1 ≤ v p.1} :=
    measurableSet_le (hu.comp measurable_fst) (hv.comp measurable_fst)
  have hS_ioc1 : MeasurableSet {p : ℝ × ℝ | u p.1 < p.2 ∧ p.2 ≤ v p.1} :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  have hS_ioc2 : MeasurableSet {p : ℝ × ℝ | v p.1 < p.2 ∧ p.2 ≤ u p.1} :=
    (measurableSet_lt (hv.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst))
  have hm_prod : Measurable fun p : ℝ × ℝ ↦
      (if u p.1 ≤ v p.1 then
        if u p.1 < p.2 ∧ p.2 ≤ v p.1 then f p else 0
      else
        -(if v p.1 < p.2 ∧ p.2 ≤ u p.1 then f p else 0)) :=
    Measurable.ite hS_uv
      (Measurable.ite hS_ioc1 hf measurable_const)
      (Measurable.ite hS_ioc2 hf measurable_const).neg
  exact hm_prod.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `horizChordIntensity a b H rs γ lamV` in $\rho$. -/
@[fun_prop]
theorem measurable_horizChordIntensity (a b H rs γ lamV : ℝ) :
    Measurable (horizChordIntensity a b H rs γ lamV) := by
  change Measurable fun ρ ↦ horizChordIntensity a b H rs γ lamV ρ
  simp only [horizChordIntensity_def]
  have hu : Measurable fun ρ : ℝ ↦ |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) :=
    continuous_abs.measurable.mul measurable_const
  have hv : Measurable fun ρ : ℝ ↦ √(rs ^ 2 - ρ ^ 2) :=
    (measurable_const.sub (measurable_id.pow_const 2)).sqrt
  have hf : Measurable fun p : ℝ × ℝ ↦ lamV * losProb a b (√(p.2 ^ 2 + p.1 ^ 2)) H :=
    measurable_const.mul ((measurable_losProb a b H).comp
      (((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)).sqrt))
  exact measurable_parametric_intervalIntegral hu hv hf

/-- Measurability of `vertChordIntensity a b H rs γ lamV` in $\rho$. -/
@[fun_prop]
theorem measurable_vertChordIntensity (a b H rs γ lamV : ℝ) :
    Measurable (vertChordIntensity a b H rs γ lamV) := by
  change Measurable fun ρ ↦ vertChordIntensity a b H rs γ lamV ρ
  simp only [vertChordIntensity_def]
  have hv : Measurable fun ρ : ℝ ↦ vertChordHalfLength rs γ ρ := by
    simp only [vertChordHalfLength_def]
    exact (measurable_const.sub (measurable_id.pow_const 2)).sqrt.min
      (measurable_id.mul measurable_const)
  have hf : Measurable fun p : ℝ × ℝ ↦ lamV * losProb a b (√(p.1 ^ 2 + p.2 ^ 2)) H :=
    measurable_const.mul ((measurable_losProb a b H).comp
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt))
  exact measurable_parametric_intervalIntegral hv.neg hv hf

/-- Measurability of `omniChordIntensity a b H rs lamV` in $\rho$. -/
@[fun_prop]
theorem measurable_omniChordIntensity (a b H rs lamV : ℝ) :
    Measurable (omniChordIntensity a b H rs lamV) := by
  change Measurable fun ρ ↦ omniChordIntensity a b H rs lamV ρ
  simp only [omniChordIntensity_def]
  have hv : Measurable fun ρ : ℝ ↦ √(rs ^ 2 - ρ ^ 2) :=
    (measurable_const.sub (measurable_id.pow_const 2)).sqrt
  have hf : Measurable fun p : ℝ × ℝ ↦ lamV * losProb a b (√(p.2 ^ 2 + p.1 ^ 2)) H :=
    measurable_const.mul ((measurable_losProb a b H).comp
      (((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)).sqrt))
  exact measurable_const.mul (measurable_parametric_intervalIntegral measurable_const hv hf)

/-- For $a \ge 0$, $0 \le r_{\mathrm{s}}$, $0 < \gamma < \pi$, $|\rho| \le r_{\mathrm{s}}
\sin(\gamma/2)$, and $\lambda \ge 0$, `horizChordIntensity` is nonnegative. -/
theorem horizChordIntensity_nonneg {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {rs γ lamV ρ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ : |ρ| ≤ rs * Real.sin (γ / 2))
    (hlamV : 0 ≤ lamV) :
    0 ≤ horizChordIntensity a b H rs γ lamV ρ := by
  have hlen := horizChordLength_nonneg hrs hγ0 hγπ hρ
  rw [horizChordLength_def, sub_nonneg] at hlen
  rw [horizChordIntensity_def]
  exact intervalIntegral.integral_nonneg hlen fun x _ ↦
    mul_nonneg hlamV (losProb_pos ha b _ H).le

/-- For $a \ge 0$, $0 < \gamma < \pi$, $0 \le \rho$, and $\lambda \ge 0$,
`vertChordIntensity` is nonnegative. -/
theorem vertChordIntensity_nonneg {a : ℝ} (ha : 0 ≤ a) (b H rs : ℝ) {γ lamV ρ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ0 : 0 ≤ ρ) (hlamV : 0 ≤ lamV) :
    0 ≤ vertChordIntensity a b H rs γ lamV ρ := by
  have htan : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hhalf : 0 ≤ vertChordHalfLength rs γ ρ := by
    rw [vertChordHalfLength_def]
    exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ0 htan.le)
  rw [vertChordIntensity_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun y _ ↦
    mul_nonneg hlamV (losProb_pos ha b _ H).le

/-- For $a \ge 0$ and $\lambda \ge 0$, `omniChordIntensity` is nonnegative. -/
theorem omniChordIntensity_nonneg {a : ℝ} (ha : 0 ≤ a) (b H rs : ℝ) {lamV : ℝ}
    (hlamV : 0 ≤ lamV) (ρ : ℝ) :
    0 ≤ omniChordIntensity a b H rs lamV ρ := by
  rw [omniChordIntensity_def]
  exact mul_nonneg zero_le_two
    (intervalIntegral.integral_nonneg (Real.sqrt_nonneg _) fun x _ ↦
      mul_nonneg hlamV (losProb_pos ha b _ H).le)

/-- Symmetric integral over $[-\sqrt{r_{\mathrm{s}}^2 - \rho^2}, \sqrt{r_{\mathrm{s}}^2 - \rho^2}]$
equals `omniChordIntensity`. -/
theorem intervalIntegral_diskChord_eq_omniChordIntensity {a : ℝ} (ha : 0 ≤ a)
    (b H rs lamV ρ : ℝ) :
    (∫ x in (-√(rs ^ 2 - ρ ^ 2))..√(rs ^ 2 - ρ ^ 2),
      lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H) = omniChordIntensity a b H rs lamV ρ := by
  set L := √(rs ^ 2 - ρ ^ 2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ (-L) 0)
    (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ 0 L)
  have hneg :
      (∫ x in (-L)..0, lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H) =
        ∫ x in (0 : ℝ)..L, lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H) (a := -L) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    have heven : (fun x : ℝ ↦ lamV * losProb a b (√((-x) ^ 2 + ρ ^ 2)) H) =
        fun x : ℝ ↦ lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H := by
      ext x; simp only [neg_sq]
    rw [heven] at hcomp
    exact hcomp
  rw [← hsplit, hneg, omniChordIntensity_def]
  ring

/-- Upper bound `horizChordIntensity ≤ lamV * rs` for `0 ≤ rs`, `0 < γ < π`, `|ρ| ≤ rs * sin(γ/2)`,
and `0 ≤ lamV`. -/
theorem horizChordIntensity_le {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {rs γ lamV ρ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ : |ρ| ≤ rs * Real.sin (γ / 2))
    (hlamV : 0 ≤ lamV) :
    horizChordIntensity a b H rs γ lamV ρ ≤ lamV * rs := by
  have hlen := horizChordLength_nonneg hrs hγ0 hγπ hρ
  rw [horizChordLength_def, sub_nonneg] at hlen
  have hsin : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hle_const :
      horizChordIntensity a b H rs γ lamV ρ ≤
        ∫ _ in (|ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)))..√(rs ^ 2 - ρ ^ 2), lamV := by
    rw [horizChordIntensity_def]
    refine intervalIntegral.integral_mono_on hlen
      (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ _ _) intervalIntegrable_const ?_
    intro x _
    exact mul_le_of_le_one_right hlamV (losProb_le_one ha b _ H)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
  have hsub_le : √(rs ^ 2 - ρ ^ 2) - |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) ≤ rs := by
    have h1 : √(rs ^ 2 - ρ ^ 2) ≤ rs := by
      calc √(rs ^ 2 - ρ ^ 2) ≤ √(rs ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
        _ = rs := Real.sqrt_sq hrs
    have h2 : 0 ≤ |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2)) :=
      mul_nonneg (abs_nonneg ρ) (div_nonneg hcos.le hsin.le)
    linarith
  calc horizChordIntensity a b H rs γ lamV ρ
      ≤ (√(rs ^ 2 - ρ ^ 2) - |ρ| * (Real.cos (γ / 2) / Real.sin (γ / 2))) * lamV := hle_const
    _ ≤ rs * lamV := mul_le_mul_of_nonneg_right hsub_le hlamV
    _ = lamV * rs := mul_comm _ _

/-- Upper bound `vertChordIntensity ≤ 2 * lamV * rs` for `0 ≤ rs`, `0 < γ < π`, `0 ≤ ρ`,
and `0 ≤ lamV`. -/
theorem vertChordIntensity_le {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {rs γ lamV ρ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hρ0 : 0 ≤ ρ) (hlamV : 0 ≤ lamV) :
    vertChordIntensity a b H rs γ lamV ρ ≤ 2 * lamV * rs := by
  have htan : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hhalf : 0 ≤ vertChordHalfLength rs γ ρ := by
    rw [vertChordHalfLength_def]
    exact le_min (Real.sqrt_nonneg _) (mul_nonneg hρ0 htan.le)
  have hint_vert : IntervalIntegrable (fun y : ℝ ↦ lamV * losProb a b (√(ρ ^ 2 + y ^ 2)) H)
      volume (-vertChordHalfLength rs γ ρ) (vertChordHalfLength rs γ ρ) := by
    have hswap : (fun y : ℝ ↦ lamV * losProb a b (√(ρ ^ 2 + y ^ 2)) H) =
        fun y : ℝ ↦ lamV * losProb a b (√(y ^ 2 + ρ ^ 2)) H := by
      ext y; simp only [add_comm]
    rw [hswap]
    exact intervalIntegrable_lamV_mul_losProb ha b H lamV ρ _ _
  have hle_const :
      vertChordIntensity a b H rs γ lamV ρ ≤
        ∫ _ in (-vertChordHalfLength rs γ ρ)..(vertChordHalfLength rs γ ρ), lamV := by
    rw [vertChordIntensity_def]
    refine intervalIntegral.integral_mono_on (by linarith) hint_vert intervalIntegrable_const ?_
    intro y _
    exact mul_le_of_le_one_right hlamV (losProb_le_one ha b _ H)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
  have hhalf_rs : vertChordHalfLength rs γ ρ ≤ rs := by
    rw [vertChordHalfLength_def]
    calc min (√(rs ^ 2 - ρ ^ 2)) (ρ * Real.tan (γ / 2))
        ≤ √(rs ^ 2 - ρ ^ 2) := min_le_left _ _
      _ ≤ √(rs ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
      _ = rs := Real.sqrt_sq hrs
  nlinarith

/-- Upper bound `omniChordIntensity ≤ 2 * lamV * rs` for `0 ≤ rs` and `0 ≤ lamV`. -/
theorem omniChordIntensity_le {a : ℝ} (ha : 0 ≤ a) (b H : ℝ) {rs lamV : ℝ}
    (hrs : 0 ≤ rs) (hlamV : 0 ≤ lamV) (ρ : ℝ) :
    omniChordIntensity a b H rs lamV ρ ≤ 2 * lamV * rs := by
  have hle_const :
      ∫ x in (0 : ℝ)..√(rs ^ 2 - ρ ^ 2), lamV * losProb a b (√(x ^ 2 + ρ ^ 2)) H ≤
        ∫ _ in (0 : ℝ)..√(rs ^ 2 - ρ ^ 2), lamV := by
    refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg _)
      (intervalIntegrable_lamV_mul_losProb ha b H lamV ρ _ _) intervalIntegrable_const ?_
    intro x _
    exact mul_le_of_le_one_right hlamV (losProb_le_one ha b _ H)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_const
  have hsqrt : √(rs ^ 2 - ρ ^ 2) ≤ rs := by
    calc √(rs ^ 2 - ρ ^ 2) ≤ √(rs ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
      _ = rs := Real.sqrt_sq hrs
  rw [omniChordIntensity_def]
  have hmul : √(rs ^ 2 - ρ ^ 2) * lamV ≤ rs * lamV := mul_le_mul_of_nonneg_right hsqrt hlamV
  nlinarith

end Papers.arxiv_2606_28940
