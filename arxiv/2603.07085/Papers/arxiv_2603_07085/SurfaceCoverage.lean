module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Surface Coverage, Horizon Visibility, and Overflight Time

This module formalizes the geometric surface-coverage model, horizon visibility criteria, polar
visibility bounds, and discretized total overflight time from Section 5.1 of Pozzi, Pontani,
Beolchi, Susanto, and Fantino, *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with
Full Lunar Surface Coverage* (`arXiv:2603.07085`).

## Main declarations

- Spherical moon surface and spacecraft coordinates:
  `Papers.arxiv_2603_07085.spherePoint`, `Papers.arxiv_2603_07085.dotProduct_spherePoint_self`,
  `Papers.arxiv_2603_07085.northPole_eq_spherePoint`,
  `Papers.arxiv_2603_07085.southPole_eq_spherePoint`,
  `Papers.arxiv_2603_07085.scPoint`, `Papers.arxiv_2603_07085.dotProduct_scPoint_self`
- Horizon visibility and instantaneous coverage latitudes:
  `Papers.arxiv_2603_07085.IsVisibleFrom`,
  `Papers.arxiv_2603_07085.isVisibleFrom_iff_dotProduct_ge`,
  `Papers.arxiv_2603_07085.horizonHalfAngle`, `Papers.arxiv_2603_07085.horizonHalfAngle_pos`,
  `Papers.arxiv_2603_07085.horizonHalfAngle_lt_pi_div_two`,
  `Papers.arxiv_2603_07085.cos_horizonHalfAngle`,
  `Papers.arxiv_2603_07085.horizonHalfAngle_mono_altitude`,
  `Papers.arxiv_2603_07085.coverageLatMin`, `Papers.arxiv_2603_07085.coverageLatMax`,
  `Papers.arxiv_2603_07085.mem_Icc_coverageLat_iff`,
  `Papers.arxiv_2603_07085.dotProduct_spherePoint_scPoint`,
  `Papers.arxiv_2603_07085.isVisibleFrom_spherePoint_scPoint_iff`,
  `Papers.arxiv_2603_07085.isVisibleFrom_mono_altitude`,
  `Papers.arxiv_2603_07085.abs_sub_le_horizonHalfAngle_of_isVisibleFrom`,
  `Papers.arxiv_2603_07085.mem_Icc_coverageLat_of_isVisibleFrom`,
  `Papers.arxiv_2603_07085.isVisibleFrom_meridian_iff`
- Polar visibility criteria and impossibility theorems:
  `Papers.arxiv_2603_07085.isVisibleFrom_northPole_iff`,
  `Papers.arxiv_2603_07085.isVisibleFrom_southPole_iff`,
  `Papers.arxiv_2603_07085.not_isVisibleFrom_northPole_equatorial`,
  `Papers.arxiv_2603_07085.not_isVisibleFrom_southPole_equatorial`,
  `Papers.arxiv_2603_07085.not_isVisibleFrom_poles_equatorial`,
  `Papers.arxiv_2603_07085.not_isVisibleFrom_both_poles`
- Discretized total overflight time and Enceladus polar-visibility witness:
  `Papers.arxiv_2603_07085.elemOverflightTime`, `Papers.arxiv_2603_07085.totalOverflightTime`,
  `Papers.arxiv_2603_07085.totalOverflightTime_eq_card_mul`,
  `Papers.arxiv_2603_07085.totalOverflightTime_nonneg`,
  `Papers.arxiv_2603_07085.totalOverflightTime_le`,
  `Papers.arxiv_2603_07085.totalOverflightTime_mono`,
  `Papers.arxiv_2603_07085.totalOverflightTime_eq_zero_iff`,
  `Papers.arxiv_2603_07085.totalOverflightTime_eq_mul_iff`,
  `Papers.arxiv_2603_07085.totalOverflightTime_pos_iff`,
  `Papers.arxiv_2603_07085.totalOverflightTime_equatorial_northPole_eq_zero`,
  `Papers.arxiv_2603_07085.totalOverflightTime_equatorial_southPole_eq_zero`,
  `Papers.arxiv_2603_07085.enceladus_northPole_visible_pi_div_three`,
  `Papers.arxiv_2603_07085.enceladus_northPole_not_visible_equatorial`,
  `Papers.arxiv_2603_07085.enceladus_polar_visibility_witness`,
  `Papers.arxiv_2603_07085.enceladus_polar_overflight_witness`

## Source correspondence

- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 5.1, Figure 11
  (`\label{LambdaScheme}`, line 932), Equations (27)–(28) (lines 928–931; prose lines
  928–938): `horizonHalfAngle`, `coverageLatMin`, `coverageLatMax`, `IsVisibleFrom`,
  `abs_sub_le_horizonHalfAngle_of_isVisibleFrom`, `isVisibleFrom_meridian_iff`,
  `isVisibleFrom_northPole_iff`, `isVisibleFrom_southPole_iff`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 5.1, Equation (29) (lines 940–945; prose lines
  939–951) and Table 8 (`\label{tab:polar_coverage_metrics}`, lines 1030–1098; prose lines
  952–959): `elemOverflightTime`, `totalOverflightTime`, `totalOverflightTime_nonneg`,
  `totalOverflightTime_le`, `totalOverflightTime_mono`, `totalOverflightTime_eq_zero_iff`,
  `totalOverflightTime_eq_mul_iff`, `not_isVisibleFrom_poles_equatorial`,
  `not_isVisibleFrom_both_poles`, `totalOverflightTime_equatorial_northPole_eq_zero`,
  `totalOverflightTime_equatorial_southPole_eq_zero`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Table 1 (`\label{tab:saturn_moons}`, line 238, Enceladus
  radius $R = 256.6\,\mathrm{km}$): `enceladus_northPole_visible_pi_div_three`,
  `enceladus_northPole_not_visible_equatorial`, `enceladus_polar_visibility_witness`,
  `enceladus_polar_overflight_witness`.
-/

public section

namespace Papers.arxiv_2603_07085

section SphericalCoordinates

/-- Moon-centered Cartesian coordinates of a spherical surface point at radius `R`,
longitude `lam`, and latitude `β` (measured positively northward from the equator). -/
@[expose]
noncomputable def spherePoint (R lam β : ℝ) : Fin 3 → ℝ :=
  ![R * Real.cos β * Real.cos lam, R * Real.cos β * Real.sin lam, R * Real.sin β]

lemma spherePoint_def (R lam β : ℝ) :
    spherePoint R lam β =
      ![R * Real.cos β * Real.cos lam, R * Real.cos β * Real.sin lam, R * Real.sin β] := rfl

@[simp, grind =]
lemma spherePoint_zero (R lam β : ℝ) :
    spherePoint R lam β 0 = R * Real.cos β * Real.cos lam := rfl

@[simp, grind =]
lemma spherePoint_one (R lam β : ℝ) :
    spherePoint R lam β 1 = R * Real.cos β * Real.sin lam := rfl

@[simp, grind =]
lemma spherePoint_two (R lam β : ℝ) :
    spherePoint R lam β 2 = R * Real.sin β := rfl

@[simp, grind =]
lemma spherePoint_zero_radius (lam β : ℝ) : spherePoint 0 lam β = 0 := by
  ext i
  fin_cases i <;> simp

/-- The squared Euclidean norm of `spherePoint R lam β` equals `R ^ 2`. -/
@[simp, grind =]
theorem dotProduct_spherePoint_self (R lam β : ℝ) :
    dotProduct (spherePoint R lam β) (spherePoint R lam β) = R ^ 2 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [spherePoint_zero, spherePoint_one, spherePoint_two]
  have htrig : Real.cos β ^ 2 * (Real.cos lam ^ 2 + Real.sin lam ^ 2) + Real.sin β ^ 2 = 1 := by
    rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  calc
    R * Real.cos β * Real.cos lam * (R * Real.cos β * Real.cos lam) +
        R * Real.cos β * Real.sin lam * (R * Real.cos β * Real.sin lam) +
        R * Real.sin β * (R * Real.sin β)
      = R ^ 2 * (Real.cos β ^ 2 * (Real.cos lam ^ 2 + Real.sin lam ^ 2) + Real.sin β ^ 2) := by
        ring
    _ = R ^ 2 := by rw [htrig, mul_one]

/-- The North Pole `![0, 0, R]` is represented by `spherePoint R lam (Real.pi / 2)` for every
longitude `lam`. -/
theorem northPole_eq_spherePoint (R lam : ℝ) :
    ![0, 0, R] = spherePoint R lam (Real.pi / 2) := by
  ext i
  fin_cases i <;> simp

/-- The South Pole `![0, 0, -R]` is represented by `spherePoint R lam (-(Real.pi / 2))` for every
longitude `lam`. -/
theorem southPole_eq_spherePoint (R lam : ℝ) :
    ![0, 0, -R] = spherePoint R lam (-(Real.pi / 2)) := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
lemma spherePoint_pi_div_two (R lam : ℝ) :
    spherePoint R lam (Real.pi / 2) = ![0, 0, R] :=
  (northPole_eq_spherePoint R lam).symm

@[simp, grind =]
lemma spherePoint_neg_pi_div_two (R lam : ℝ) :
    spherePoint R lam (-(Real.pi / 2)) = ![0, 0, -R] :=
  (southPole_eq_spherePoint R lam).symm

/-- Moon-centered Cartesian position of a spacecraft at altitude `h`, sub-spacecraft longitude
`lam₀`, and sub-spacecraft latitude `φ` above a spherical moon of radius `R`. -/
@[expose]
noncomputable def scPoint (R h lam₀ φ : ℝ) : Fin 3 → ℝ :=
  spherePoint (R + h) lam₀ φ

lemma scPoint_def (R h lam₀ φ : ℝ) :
    scPoint R h lam₀ φ = spherePoint (R + h) lam₀ φ := rfl

@[simp, grind =]
lemma scPoint_zero (R h lam₀ φ : ℝ) :
    scPoint R h lam₀ φ 0 = (R + h) * Real.cos φ * Real.cos lam₀ := rfl

@[simp, grind =]
lemma scPoint_one (R h lam₀ φ : ℝ) :
    scPoint R h lam₀ φ 1 = (R + h) * Real.cos φ * Real.sin lam₀ := rfl

@[simp, grind =]
lemma scPoint_two (R h lam₀ φ : ℝ) :
    scPoint R h lam₀ φ 2 = (R + h) * Real.sin φ := rfl

@[simp, grind =]
lemma scPoint_zero_altitude (R lam₀ φ : ℝ) :
    scPoint R 0 lam₀ φ = spherePoint R lam₀ φ := by
  rw [scPoint_def, add_zero]

/-- The squared Euclidean norm of `scPoint R h lam₀ φ` equals `(R + h) ^ 2`. -/
@[simp, grind =]
theorem dotProduct_scPoint_self (R h lam₀ φ : ℝ) :
    dotProduct (scPoint R h lam₀ φ) (scPoint R h lam₀ φ) = (R + h) ^ 2 := by
  rw [scPoint_def, dotProduct_spherePoint_self]

end SphericalCoordinates

section HorizonVisibility

/-- Geometric horizon visibility predicate: a moon surface point `P` has non-negative elevation
angle above its local tangent plane when viewing a spacecraft at `rSC`. -/
@[expose]
def IsVisibleFrom (P rSC : Fin 3 → ℝ) : Prop :=
  0 ≤ dotProduct P (rSC - P)

lemma isVisibleFrom_def (P rSC : Fin 3 → ℝ) :
    IsVisibleFrom P rSC = (0 ≤ dotProduct P (rSC - P)) := rfl

@[simp, grind =]
lemma isVisibleFrom_iff (P rSC : Fin 3 → ℝ) :
    IsVisibleFrom P rSC ↔ 0 ≤ dotProduct P (rSC - P) := Iff.rfl

/-- On a sphere of radius `R` (so `dotProduct P P = R ^ 2`), horizon visibility is equivalent to
`R ^ 2 ≤ dotProduct P rSC`. -/
theorem isVisibleFrom_iff_dotProduct_ge {P rSC : Fin 3 → ℝ} {R : ℝ}
    (hP : dotProduct P P = R ^ 2) :
    IsVisibleFrom P rSC ↔ R ^ 2 ≤ dotProduct P rSC := by
  rw [isVisibleFrom_iff, dotProduct_sub, hP, sub_nonneg]

/-- Horizon half-angle $\alpha = \arccos(R / (R + h))$ of the instantaneous visibility spherical
cap for moon radius `R` and spacecraft altitude `h`. -/
@[expose]
noncomputable def horizonHalfAngle (R h : ℝ) : ℝ :=
  Real.arccos (R / (R + h))

lemma horizonHalfAngle_def (R h : ℝ) :
    horizonHalfAngle R h = Real.arccos (R / (R + h)) := rfl

@[simp, grind =]
lemma horizonHalfAngle_zero_left (h : ℝ) :
    horizonHalfAngle 0 h = Real.pi / 2 := by
  rw [horizonHalfAngle_def, zero_div, Real.arccos_zero]

/-- The horizon half-angle is always non-negative. -/
lemma horizonHalfAngle_nonneg (R h : ℝ) : 0 ≤ horizonHalfAngle R h :=
  Real.arccos_nonneg _

/-- The horizon half-angle is at most $\pi$. -/
lemma horizonHalfAngle_le_pi (R h : ℝ) : horizonHalfAngle R h ≤ Real.pi :=
  Real.arccos_le_pi _

/-- For positive moon radius `R > 0` and positive altitude `h > 0`, the horizon half-angle is
strictly positive. -/
theorem horizonHalfAngle_pos {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    0 < horizonHalfAngle R h := by
  rw [horizonHalfAngle_def, Real.arccos_pos, div_lt_one (by linarith)]
  linarith

/-- For positive moon radius `R > 0` and positive altitude `h > 0`, the horizon half-angle is
strictly less than $\pi / 2$. -/
theorem horizonHalfAngle_lt_pi_div_two {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    horizonHalfAngle R h < Real.pi / 2 := by
  rw [horizonHalfAngle_def, Real.arccos_lt_pi_div_two]
  positivity

/-- Cosine of the horizon half-angle: $\cos \alpha = R / (R + h)$ for `R > 0` and `h > 0`. -/
@[simp, grind =]
theorem cos_horizonHalfAngle {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Real.cos (horizonHalfAngle R h) = R / (R + h) := by
  rw [horizonHalfAngle_def]
  exact Real.cos_arccos
    (le_trans (by norm_num) (div_nonneg hR.le (by linarith)))
    ((div_le_one (by linarith)).2 (by linarith))

/-- Increasing spacecraft altitude increases the horizon half-angle. -/
theorem horizonHalfAngle_mono_altitude {R h₁ h₂ : ℝ} (hR : 0 < R) (hh₁ : 0 < h₁) (hh : h₁ ≤ h₂) :
    horizonHalfAngle R h₁ ≤ horizonHalfAngle R h₂ := by
  rw [horizonHalfAngle_def, horizonHalfAngle_def]
  apply Real.arccos_le_arccos
  gcongr

/-- Lower instantaneous coverage latitude bound $\Lambda_1 = \phi - \alpha$. -/
@[expose]
noncomputable def coverageLatMin (R h φ : ℝ) : ℝ :=
  φ - horizonHalfAngle R h

lemma coverageLatMin_def (R h φ : ℝ) :
    coverageLatMin R h φ = φ - horizonHalfAngle R h := rfl

/-- Upper instantaneous coverage latitude bound $\Lambda_2 = \phi + \alpha$. -/
@[expose]
noncomputable def coverageLatMax (R h φ : ℝ) : ℝ :=
  φ + horizonHalfAngle R h

lemma coverageLatMax_def (R h φ : ℝ) :
    coverageLatMax R h φ = φ + horizonHalfAngle R h := rfl

@[simp, grind =]
lemma coverageLatMin_add_horizonHalfAngle (R h φ : ℝ) :
    coverageLatMin R h φ + horizonHalfAngle R h = φ :=
  sub_add_cancel _ _

@[simp, grind =]
lemma coverageLatMax_sub_horizonHalfAngle (R h φ : ℝ) :
    coverageLatMax R h φ - horizonHalfAngle R h = φ :=
  add_sub_cancel_right _ _

/-- The instantaneous latitudinal coverage span $\Lambda_2 - \Lambda_1$ equals the central
coverage angle $2\alpha$. -/
@[simp, grind =]
lemma coverageLatMax_sub_coverageLatMin (R h φ : ℝ) :
    coverageLatMax R h φ - coverageLatMin R h φ = 2 * horizonHalfAngle R h := by
  rw [coverageLatMax_def, coverageLatMin_def]
  ring

/-- The lower coverage latitude bound never exceeds the upper coverage latitude bound. -/
lemma coverageLatMin_le_coverageLatMax (R h φ : ℝ) :
    coverageLatMin R h φ ≤ coverageLatMax R h φ := by
  rw [coverageLatMin_def, coverageLatMax_def]
  linarith [horizonHalfAngle_nonneg R h]

/-- Membership in the instantaneous coverage latitude interval $[\Lambda_1, \Lambda_2]$ is
equivalent to $|\beta - \phi| \le \alpha$. -/
lemma mem_Icc_coverageLat_iff (R h φ β : ℝ) :
    β ∈ Set.Icc (coverageLatMin R h φ) (coverageLatMax R h φ) ↔
      |β - φ| ≤ horizonHalfAngle R h := by
  rw [Set.mem_Icc, coverageLatMin_def, coverageLatMax_def, abs_le]
  constructor <;> intro hmem <;> constructor <;> linarith

/-- Exact spherical-cosine dot-product identity between a moon surface point at `(lam, β)` and
the spacecraft at `(lam₀, φ)` at altitude `h`. -/
theorem dotProduct_spherePoint_scPoint (R h lam β lam₀ φ : ℝ) :
    dotProduct (spherePoint R lam β) (scPoint R h lam₀ φ) =
      R * (R + h) * (Real.sin β * Real.sin φ +
        Real.cos β * Real.cos φ * Real.cos (lam - lam₀)) := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [spherePoint_zero, spherePoint_one, spherePoint_two,
    scPoint_zero, scPoint_one, scPoint_two]
  rw [Real.cos_sub lam lam₀]
  ring

/-- Geometric visibility of `spherePoint R lam β` from `scPoint R h lam₀ φ` is equivalent to the
spherical-cosine lower bound $R / (R + h) \le \sin \beta \sin \phi + \cos \beta \cos \phi
\cos(\lambda - \lambda_0)$. -/
theorem isVisibleFrom_spherePoint_scPoint_iff {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (lam β lam₀ φ : ℝ) :
    IsVisibleFrom (spherePoint R lam β) (scPoint R h lam₀ φ) ↔
      R / (R + h) ≤
        Real.sin β * Real.sin φ + Real.cos β * Real.cos φ * Real.cos (lam - lam₀) := by
  rw [isVisibleFrom_iff_dotProduct_ge (dotProduct_spherePoint_self R lam β),
    dotProduct_spherePoint_scPoint]
  have hRh : 0 < R + h := by linarith
  have hdiv : R ^ 2 = R * (R + h) * (R / (R + h)) := by
    field_simp
  rw [hdiv]
  exact mul_le_mul_iff_right₀ (mul_pos hR hRh)

/-- Visibility of any fixed surface point is monotone in spacecraft altitude `h`. -/
theorem isVisibleFrom_mono_altitude {R h₁ h₂ : ℝ} (hR : 0 < R) (hh₁ : 0 < h₁) (hh : h₁ ≤ h₂)
    {lam β lam₀ φ : ℝ} (hvis : IsVisibleFrom (spherePoint R lam β) (scPoint R h₁ lam₀ φ)) :
    IsVisibleFrom (spherePoint R lam β) (scPoint R h₂ lam₀ φ) := by
  rw [isVisibleFrom_spherePoint_scPoint_iff hR hh₁] at hvis
  rw [isVisibleFrom_spherePoint_scPoint_iff hR (lt_of_lt_of_le hh₁ hh)]
  have hfrac : R / (R + h₂) ≤ R / (R + h₁) := by gcongr
  exact le_trans hfrac hvis

/-- Every visible moon surface point with $\beta, \phi \in [-\pi/2, \pi/2]$ lies within angular
latitude distance $\alpha$ of the sub-spacecraft latitude $\phi$. -/
theorem abs_sub_le_horizonHalfAngle_of_isVisibleFrom {R h lam β lam₀ φ : ℝ}
    (hR : 0 < R) (hh : 0 < h)
    (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hvis : IsVisibleFrom (spherePoint R lam β) (scPoint R h lam₀ φ)) :
    |β - φ| ≤ horizonHalfAngle R h := by
  rw [isVisibleFrom_spherePoint_scPoint_iff hR hh] at hvis
  have hcosβ : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc hβ
  have hcosφ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ
  have hcos_lam : Real.cos β * Real.cos φ * Real.cos (lam - lam₀) ≤
      Real.cos β * Real.cos φ := by
    calc
      Real.cos β * Real.cos φ * Real.cos (lam - lam₀)
        ≤ Real.cos β * Real.cos φ * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hcosβ hcosφ)
      _ = Real.cos β * Real.cos φ := mul_one _
  have hcos_diff : R / (R + h) ≤ Real.cos |β - φ| := by
    rw [Real.cos_abs, Real.cos_sub]
    linarith
  have habs_le : |β - φ| ≤ Real.pi :=
    abs_le.2 ⟨by linarith [hβ.1, hφ.2], by linarith [hβ.2, hφ.1]⟩
  rw [horizonHalfAngle_def, ← Real.arccos_cos (abs_nonneg _) habs_le]
  exact Real.arccos_le_arccos hcos_diff

/-- Every visible moon surface point with $\beta, \phi \in [-\pi/2, \pi/2]$ lies in the
instantaneous coverage latitude band $[\Lambda_1, \Lambda_2]$. -/
theorem mem_Icc_coverageLat_of_isVisibleFrom {R h lam β lam₀ φ : ℝ}
    (hR : 0 < R) (hh : 0 < h)
    (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hvis : IsVisibleFrom (spherePoint R lam β) (scPoint R h lam₀ φ)) :
    β ∈ Set.Icc (coverageLatMin R h φ) (coverageLatMax R h φ) :=
  (mem_Icc_coverageLat_iff R h φ β).2
    (abs_sub_le_horizonHalfAngle_of_isVisibleFrom hR hh hβ hφ hvis)

/-- On the sub-spacecraft meridian $\lambda = \lambda_0$, visibility of `(lam₀, β)` is
equivalent to membership in the instantaneous coverage latitude band $[\Lambda_1, \Lambda_2]$. -/
theorem isVisibleFrom_meridian_iff {R h lam₀ β φ : ℝ}
    (hR : 0 < R) (hh : 0 < h)
    (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    IsVisibleFrom (spherePoint R lam₀ β) (scPoint R h lam₀ φ) ↔
      β ∈ Set.Icc (coverageLatMin R h φ) (coverageLatMax R h φ) := by
  refine ⟨mem_Icc_coverageLat_of_isVisibleFrom hR hh hβ hφ, fun hmem ↦ ?_⟩
  rw [mem_Icc_coverageLat_iff] at hmem
  have hcos : Real.cos (horizonHalfAngle R h) ≤ Real.cos |β - φ| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (horizonHalfAngle_le_pi R h) hmem
  rw [cos_horizonHalfAngle hR hh, Real.cos_abs, Real.cos_sub] at hcos
  rw [isVisibleFrom_spherePoint_scPoint_iff hR hh, sub_self, Real.cos_zero, mul_one]
  linarith

/-- Polar visibility criterion (North Pole): for $\phi \in [-\pi/2, \pi/2]$, the North Pole
`![0, 0, R]` is visible if and only if $\pi / 2 \le \Lambda_2$. -/
theorem isVisibleFrom_northPole_iff {R h lam₀ φ : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    IsVisibleFrom ![0, 0, R] (scPoint R h lam₀ φ) ↔ Real.pi / 2 ≤ coverageLatMax R h φ := by
  have hnp_mem : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [northPole_eq_spherePoint R lam₀, isVisibleFrom_meridian_iff hR hh hnp_mem hφ, Set.mem_Icc]
  have hmin : coverageLatMin R h φ ≤ Real.pi / 2 := by
    rw [coverageLatMin_def]
    linarith [hφ.2, horizonHalfAngle_nonneg R h]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmin, h⟩⟩

/-- Polar visibility criterion (South Pole): for $\phi \in [-\pi/2, \pi/2]$, the South Pole
`![0, 0, -R]` is visible if and only if $\Lambda_1 \le -\pi / 2$. -/
theorem isVisibleFrom_southPole_iff {R h lam₀ φ : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    IsVisibleFrom ![0, 0, -R] (scPoint R h lam₀ φ) ↔ coverageLatMin R h φ ≤ -(Real.pi / 2) := by
  have hsp_mem : -(Real.pi / 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  rw [southPole_eq_spherePoint R lam₀, isVisibleFrom_meridian_iff hR hh hsp_mem hφ, Set.mem_Icc]
  have hmax : -(Real.pi / 2) ≤ coverageLatMax R h φ := by
    rw [coverageLatMax_def]
    linarith [hφ.1, horizonHalfAngle_nonneg R h]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmax⟩⟩

/-- Planar impossibility (North Pole): an equatorial spacecraft ($\phi = 0$) at any positive
altitude $h > 0$ cannot see the North Pole. -/
theorem not_isVisibleFrom_northPole_equatorial {R h lam₀ : ℝ} (hR : 0 < R) (hh : 0 < h) :
    ¬ IsVisibleFrom ![0, 0, R] (scPoint R h lam₀ 0) := by
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [isVisibleFrom_northPole_iff hR hh hzero_mem, coverageLatMax_def, zero_add, not_le]
  exact horizonHalfAngle_lt_pi_div_two hR hh

/-- Planar impossibility (South Pole): an equatorial spacecraft ($\phi = 0$) at any positive
altitude $h > 0$ cannot see the South Pole. -/
theorem not_isVisibleFrom_southPole_equatorial {R h lam₀ : ℝ} (hR : 0 < R) (hh : 0 < h) :
    ¬ IsVisibleFrom ![0, 0, -R] (scPoint R h lam₀ 0) := by
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [isVisibleFrom_southPole_iff hR hh hzero_mem, coverageLatMin_def, zero_sub, not_le]
  linarith [horizonHalfAngle_lt_pi_div_two hR hh]

/-- Planar impossibility theorem: a spacecraft in the equatorial plane ($\phi = 0$) at any
positive altitude $h > 0$ cannot observe either pole. -/
theorem not_isVisibleFrom_poles_equatorial {R h lam₀ : ℝ} (hR : 0 < R) (hh : 0 < h) :
    ¬ IsVisibleFrom ![0, 0, R] (scPoint R h lam₀ 0) ∧
      ¬ IsVisibleFrom ![0, 0, -R] (scPoint R h lam₀ 0) :=
  ⟨not_isVisibleFrom_northPole_equatorial hR hh, not_isVisibleFrom_southPole_equatorial hR hh⟩

/-- Simultaneous polar visibility impossibility: at any single orbital instant, a spacecraft cannot
see both the North Pole and the South Pole of a positive-radius spherical moon. -/
theorem not_isVisibleFrom_both_poles {R h lam₀ φ : ℝ} (hR : 0 < R) :
    ¬ (IsVisibleFrom ![0, 0, R] (scPoint R h lam₀ φ) ∧
      IsVisibleFrom ![0, 0, -R] (scPoint R h lam₀ φ)) := by
  rintro ⟨hnp, hsp⟩
  have hnp_dot : dotProduct ![0, 0, R] ![0, 0, R] = R ^ 2 := by
    rw [northPole_eq_spherePoint R lam₀, dotProduct_spherePoint_self]
  have hsp_dot : dotProduct ![0, 0, -R] ![0, 0, -R] = R ^ 2 := by
    rw [southPole_eq_spherePoint R lam₀, dotProduct_spherePoint_self]
  rw [isVisibleFrom_iff_dotProduct_ge hnp_dot] at hnp
  rw [isVisibleFrom_iff_dotProduct_ge hsp_dot] at hsp
  have hsum : dotProduct ![0, 0, R] (scPoint R h lam₀ φ) +
      dotProduct ![0, 0, -R] (scPoint R h lam₀ φ) = 0 := by
    rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  linarith [sq_pos_of_pos hR]

end HorizonVisibility

section OverflightTimeAndWitness

/-- Elementary overflight time $\delta \tau_i$ assigned to a segment of duration `dt` when the
local horizon elevation parameter `θe` satisfies `0 ≤ θe`. -/
@[expose]
noncomputable def elemOverflightTime (dt θe : ℝ) : ℝ :=
  if 0 ≤ θe then dt else 0

lemma elemOverflightTime_def (dt θe : ℝ) :
    elemOverflightTime dt θe = if 0 ≤ θe then dt else 0 := rfl

@[simp, grind =]
lemma elemOverflightTime_of_nonneg (dt : ℝ) {θe : ℝ} (h : 0 ≤ θe) :
    elemOverflightTime dt θe = dt := by
  simp [elemOverflightTime_def, h]

@[simp, grind =]
lemma elemOverflightTime_of_neg (dt : ℝ) {θe : ℝ} (h : θe < 0) :
    elemOverflightTime dt θe = 0 := by
  simp [elemOverflightTime_def, not_le.mpr h]

@[simp, grind =]
lemma elemOverflightTime_zero (θe : ℝ) :
    elemOverflightTime 0 θe = 0 := by
  rw [elemOverflightTime_def, ite_self]

/-- Elementary overflight time is non-negative when `0 ≤ dt`. -/
lemma elemOverflightTime_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (θe : ℝ) :
    0 ≤ elemOverflightTime dt θe := by
  by_cases h : 0 ≤ θe
  · simp [h, hdt]
  · simp [not_le.mp h]

/-- Elementary overflight time never exceeds the step duration `dt` when `0 ≤ dt`. -/
lemma elemOverflightTime_le {dt : ℝ} (hdt : 0 ≤ dt) (θe : ℝ) :
    elemOverflightTime dt θe ≤ dt := by
  by_cases h : 0 ≤ θe
  · simp [h]
  · simp [not_le.mp h, hdt]

/-- Elementary overflight time is monotone in the elevation parameter `θe` when `0 ≤ dt`. -/
lemma elemOverflightTime_mono {dt : ℝ} (hdt : 0 ≤ dt) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    elemOverflightTime dt θ₁ ≤ elemOverflightTime dt θ₂ := by
  by_cases h₁ : 0 ≤ θ₁
  · have h₂ : 0 ≤ θ₂ := le_trans h₁ h
    simp [h₁, h₂]
  · rw [elemOverflightTime_of_neg dt (lt_of_not_ge h₁)]
    exact elemOverflightTime_nonneg hdt θ₂

/-- Discretized total overflight time $\tau = \sum_{i=1}^K \delta \tau_i$ over `K` segments of
fixed duration `dt` with elevation sequence `elev`. -/
@[expose]
noncomputable def totalOverflightTime {K : ℕ} (dt : ℝ) (elev : Fin K → ℝ) : ℝ :=
  ∑ i, elemOverflightTime dt (elev i)

lemma totalOverflightTime_def {K : ℕ} (dt : ℝ) (elev : Fin K → ℝ) :
    totalOverflightTime dt elev = ∑ i, elemOverflightTime dt (elev i) := rfl

@[simp, grind =]
lemma totalOverflightTime_zero_steps (dt : ℝ) (elev : Fin 0 → ℝ) :
    totalOverflightTime dt elev = 0 := by
  simp [totalOverflightTime_def]

@[simp, grind =]
lemma totalOverflightTime_zero_dt {K : ℕ} (elev : Fin K → ℝ) :
    totalOverflightTime 0 elev = 0 := by
  simp [totalOverflightTime_def]

@[simp]
lemma totalOverflightTime_const_nonneg {K : ℕ} (dt c : ℝ) (hc : 0 ≤ c) :
    totalOverflightTime dt (fun _ : Fin K ↦ c) = (K : ℝ) * dt := by
  simp [totalOverflightTime_def, hc]

@[simp]
lemma totalOverflightTime_const_neg {K : ℕ} (dt c : ℝ) (hc : c < 0) :
    totalOverflightTime dt (fun _ : Fin K ↦ c) = 0 := by
  simp [totalOverflightTime_def, hc]

/-- Card-weighted representation of `totalOverflightTime` as the number of visible segments times
the step duration `dt`. -/
theorem totalOverflightTime_eq_card_mul {K : ℕ} (dt : ℝ) (elev : Fin K → ℝ) :
    totalOverflightTime dt elev =
      ((Finset.univ.filter fun i : Fin K ↦ 0 ≤ elev i).card : ℝ) * dt := by
  classical
  rw [totalOverflightTime_def]
  simp only [elemOverflightTime_def]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Total overflight time is non-negative when `0 ≤ dt`. -/
theorem totalOverflightTime_nonneg {K : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) (elev : Fin K → ℝ) :
    0 ≤ totalOverflightTime dt elev := by
  rw [totalOverflightTime_eq_card_mul]
  exact mul_nonneg (Nat.cast_nonneg _) hdt

/-- Total overflight time cannot exceed the total flight duration `(K : ℝ) * dt`. -/
theorem totalOverflightTime_le {K : ℕ} {dt : ℝ} (hdt : 0 ≤ dt) (elev : Fin K → ℝ) :
    totalOverflightTime dt elev ≤ (K : ℝ) * dt := by
  rw [totalOverflightTime_eq_card_mul]
  have hcard : (Finset.univ.filter fun i : Fin K ↦ 0 ≤ elev i).card ≤ K := by
    calc
      (Finset.univ.filter fun i : Fin K ↦ 0 ≤ elev i).card
        ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
      _ = K := Finset.card_fin K
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hdt

/-- Monotonicity of total overflight time in the pointwise elevation sequence. -/
theorem totalOverflightTime_mono {K : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {elev₁ elev₂ : Fin K → ℝ} (h : ∀ i, elev₁ i ≤ elev₂ i) :
    totalOverflightTime dt elev₁ ≤ totalOverflightTime dt elev₂ := by
  rw [totalOverflightTime_def, totalOverflightTime_def]
  exact Finset.sum_le_sum fun i _ ↦ elemOverflightTime_mono hdt (h i)

/-- For `dt > 0`, total overflight time vanishes if and only if every segment has negative
elevation. -/
theorem totalOverflightTime_eq_zero_iff {K : ℕ} {dt : ℝ} (hdt : 0 < dt) (elev : Fin K → ℝ) :
    totalOverflightTime dt elev = 0 ↔ ∀ i, elev i < 0 := by
  classical
  rw [totalOverflightTime_eq_card_mul, mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp [hdt.ne']

/-- For `dt > 0`, total overflight time equals the full flight time `(K : ℝ) * dt` if and only
if every segment has non-negative elevation. -/
theorem totalOverflightTime_eq_mul_iff {K : ℕ} {dt : ℝ} (hdt : 0 < dt) (elev : Fin K → ℝ) :
    totalOverflightTime dt elev = (K : ℝ) * dt ↔ ∀ i, 0 ≤ elev i := by
  classical
  rw [totalOverflightTime_eq_card_mul, mul_eq_mul_right_iff]
  simp only [hdt.ne', or_false]
  constructor
  · intro hcard i
    have hnat : (Finset.univ.filter fun i : Fin K ↦ 0 ≤ elev i).card = K := by
      exact_mod_cast hcard
    have hfilt : (Finset.univ.filter fun j : Fin K ↦ 0 ≤ elev j) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_fin, hnat]
    have hmem : i ∈ Finset.univ.filter fun j : Fin K ↦ 0 ≤ elev j := by
      rw [hfilt]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have hfilt : (Finset.univ.filter fun i : Fin K ↦ 0 ≤ elev i) = Finset.univ := by
      ext i
      simp [hall i]
    rw [hfilt, Finset.card_fin]

/-- For `dt > 0`, total overflight time is strictly positive if and only if at least one segment
has non-negative elevation. -/
theorem totalOverflightTime_pos_iff {K : ℕ} {dt : ℝ} (hdt : 0 < dt) (elev : Fin K → ℝ) :
    0 < totalOverflightTime dt elev ↔ ∃ i, 0 ≤ elev i := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, totalOverflightTime_eq_zero_iff hdt]
  simp [totalOverflightTime_nonneg hdt.le elev]

/-- Any discretized trajectory remaining in the equatorial plane ($\phi = 0$) at positive
altitudes accumulates zero overflight time over the North Pole. -/
theorem totalOverflightTime_equatorial_northPole_eq_zero {K : ℕ} {dt R : ℝ}
    {h lam₀ : Fin K → ℝ} (hR : 0 < R) (hh : ∀ i, 0 < h i) :
    totalOverflightTime dt
      (fun i ↦ dotProduct ![0, 0, R] (scPoint R (h i) (lam₀ i) 0 - ![0, 0, R])) = 0 := by
  have hneg : ∀ i, dotProduct ![0, 0, R] (scPoint R (h i) (lam₀ i) 0 - ![0, 0, R]) < 0 := by
    intro i
    rw [← not_le, ← isVisibleFrom_iff]
    exact not_isVisibleFrom_northPole_equatorial hR (hh i)
  rw [totalOverflightTime_def]
  exact Finset.sum_eq_zero fun i _ ↦ elemOverflightTime_of_neg dt (hneg i)

/-- Any discretized trajectory remaining in the equatorial plane ($\phi = 0$) at positive
altitudes accumulates zero overflight time over the South Pole. -/
theorem totalOverflightTime_equatorial_southPole_eq_zero {K : ℕ} {dt R : ℝ}
    {h lam₀ : Fin K → ℝ} (hR : 0 < R) (hh : ∀ i, 0 < h i) :
    totalOverflightTime dt
      (fun i ↦ dotProduct ![0, 0, -R] (scPoint R (h i) (lam₀ i) 0 - ![0, 0, -R])) = 0 := by
  have hneg : ∀ i, dotProduct ![0, 0, -R] (scPoint R (h i) (lam₀ i) 0 - ![0, 0, -R]) < 0 := by
    intro i
    rw [← not_le, ← isVisibleFrom_iff]
    exact not_isVisibleFrom_southPole_equatorial hR (hh i)
  rw [totalOverflightTime_def]
  exact Finset.sum_eq_zero fun i _ ↦ elemOverflightTime_of_neg dt (hneg i)

/-- Concrete Enceladus polar-visibility witness ($R = 256.6\,\mathrm{km}$, $h = 200\,\mathrm{km}$):
at sub-spacecraft latitude $\phi = \pi / 3$, the North Pole is visible. -/
theorem enceladus_northPole_visible_pi_div_three (lam₀ : ℝ) :
    IsVisibleFrom ![0, 0, 256.6] (scPoint 256.6 200 lam₀ (Real.pi / 3)) := by
  have hφ : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [isVisibleFrom_northPole_iff (by norm_num) (by norm_num) hφ, coverageLatMax_def]
  have hsqrt : (3 : ℝ) / 2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hcos_le : (256.6 : ℝ) / (256.6 + 200) ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    linarith [show (256.6 : ℝ) / (256.6 + 200) ≤ 3 / 4 by norm_num]
  have halpha : Real.pi / 6 ≤ horizonHalfAngle 256.6 200 := by
    rw [horizonHalfAngle_def,
      ← Real.arccos_cos (x := Real.pi / 6) (by positivity) (by linarith [Real.pi_pos])]
    exact Real.arccos_le_arccos hcos_le
  linarith

/-- Concrete Enceladus equatorial non-visibility witness ($R = 256.6\,\mathrm{km}$,
$h = 200\,\mathrm{km}$): at $\phi = 0$, the North Pole is not visible. -/
theorem enceladus_northPole_not_visible_equatorial (lam₀ : ℝ) :
    ¬ IsVisibleFrom ![0, 0, 256.6] (scPoint 256.6 200 lam₀ 0) :=
  not_isVisibleFrom_northPole_equatorial (by norm_num) (by norm_num)

/-- Combined Enceladus polar-visibility witness: at $R = 256.6\,\mathrm{km}$ and
$h = 200\,\mathrm{km}$, latitude $\phi = \pi / 3$ sees the North Pole while the equatorial plane
$\phi = 0$ does not. -/
theorem enceladus_polar_visibility_witness (lam₀ : ℝ) :
    IsVisibleFrom ![0, 0, 256.6] (scPoint 256.6 200 lam₀ (Real.pi / 3)) ∧
      ¬ IsVisibleFrom ![0, 0, 256.6] (scPoint 256.6 200 lam₀ 0) :=
  ⟨enceladus_northPole_visible_pi_div_three lam₀,
    enceladus_northPole_not_visible_equatorial lam₀⟩

/-- Discretized Enceladus polar-overflight comparison: over `K > 0` segments of positive duration
`dt > 0` at $R = 256.6\,\mathrm{km}$ and $h = 200\,\mathrm{km}$, a trajectory at latitude
$\phi = \pi / 3$ accumulates strictly positive North Pole overflight time while an equatorial
trajectory ($\phi = 0$) accumulates zero. -/
theorem enceladus_polar_overflight_witness {K : ℕ} (hK : 0 < K) {dt : ℝ} (hdt : 0 < dt)
    (lam₀ : Fin K → ℝ) :
    0 < totalOverflightTime dt
        (fun i ↦ dotProduct ![0, 0, 256.6]
          (scPoint 256.6 200 (lam₀ i) (Real.pi / 3) - ![0, 0, 256.6])) ∧
      totalOverflightTime dt
        (fun i ↦ dotProduct ![0, 0, 256.6]
          (scPoint 256.6 200 (lam₀ i) 0 - ![0, 0, 256.6])) = 0 := by
  refine ⟨?_, totalOverflightTime_equatorial_northPole_eq_zero (by norm_num) fun _ ↦ by norm_num⟩
  rw [totalOverflightTime_pos_iff hdt]
  refine ⟨⟨0, hK⟩, ?_⟩
  rw [← isVisibleFrom_iff]
  exact enceladus_northPole_visible_pi_div_three (lam₀ ⟨0, hK⟩)

end OverflightTimeAndWitness

end Papers.arxiv_2603_07085
