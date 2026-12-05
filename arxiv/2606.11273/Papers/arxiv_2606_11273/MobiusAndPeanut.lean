module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_11273.Basic
public import Papers.arxiv_2606_11273.ShieldingEllipse

/-!
# Möbius Boundary Clustering, Fine Collocation Set, Proxy Circle Radius, and Peanut Geometry

This module formalizes the Möbius boundary collocation angle clustering, combined equispaced and
Möbius fine collocation set $\vec{\mathcal{X}}^{(1\text{-}2)}$, concentric MFS proxy circle radius
bounds, and peanut separation geometry of Sections 3.3, 5, and 6 in `arXiv:2606.11273v1` (under
standard Lean axioms):

1. `mobiusClusterComplex` $(z + r)/(1 + r z)$, `mobiusClusterAngle`, unit-circle bijectivity for
   $|r| < 1$, and the combined fine boundary collocation `Finset` `pairFineCollocSet` with
   unit-sphere containment and cardinality bounds.
2. `proxyCircleRadius` $R = 1 - N^{-1}\log(\varepsilon^{-1})$ and strict interiority $0 < R < 1$
   at benchmark parameters $N_c \in \{80, 150\}$, $\varepsilon = 10^{-12}$.
3. `isNearContactPair`, `peanutNeckHeight`, `peanutRollingCenterPos`, `peanutRollingCenterNeg`:
   external tangency of the two rolling radius-$R$ disks, exact self-intersection threshold
   $\delta \ge 2(\sqrt{3} - 1)R$ on $2R < \|c_1 - c_2\| \le 4R$, concrete gap-one separation
   witness, and sharp parallelogram-law third-body clearance bound from the pair midpoint.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `mobiusClusterComplex`, `mobiusClusterAngle`, `bijOn_mobiusClusterComplex_unitCircle`,
  `fineCollocEquispacedCount`, `fineCollocMobiusCount`, `mobiusPairCollocNodes1`,
  `mobiusPairCollocNodes2`, `bodyFineCollocSet1`, `bodyFineCollocSet2`, `pairFineCollocSet`,
  `mem_pairFineCollocSet_spheres`, `card_pairFineCollocSet_le`, `pairFineCollocSet_benchmark`.
* `proxyCircleRadius`, `proxyCircleRadius_mem_Ioo`, `proxyCircleRadius_benchmark_80`,
  `proxyCircleRadius_benchmark_150`.
* `isNearContactPair`, `peanutNeckHeight`, `peanutRollingCenterPos`, `peanutRollingCenterNeg`,
  `peanutRollingCenterPos_externally_tangent`, `peanutRollingCenterNeg_externally_tangent`,
  `peanut_neck_selfIntersects_iff`, `peanut_neck_selfIntersects_unitDiameter_iff`,
  `peanut_neck_selfIntersects_unitRadius_iff`, `unitRadius_peanut_disjoint_at_gap_one`,
  `nearContactCutoff_lt_thresholds`, `third_unit_disk_clearance_from_midpoint`.

## Source correspondence

* Section 3.3 (`\label{sec:peanut}`, Figure `\label{peanut_fig}`, `main.tex:1738--1746`):
  `peanutNeckHeight`, `peanutRollingCenterPos`, `peanutRollingCenterNeg`, external tangency, and
  `third_unit_disk_clearance_from_midpoint`.
* Section 5 (`\label{sec:fine}`, `main.tex:2544`, `2546`): `mobiusClusterComplex`,
  `mobiusClusterAngle`, `bodyFineCollocSet1`, `bodyFineCollocSet2`, `pairFineCollocSet`.
* Section 6 (`\label{sec:num}`, `main.tex:2582--2585`, Footnote 1): `isNearContactPair`,
  `proxyCircleRadius`, `proxyCircleRadius_benchmark_80`, `proxyCircleRadius_benchmark_150`, and
  peanut self-intersection threshold theorems.

## Formalization Notes

In Section 6, Footnote 1 (`main.tex:2582`, `arXiv:2606.11273v1`), the text notes for unit-radius
disks (`‖c₁ - c₂‖ ≤ 2 + δ_c`) that the peanut self-intersects for separation `D ≥ √3 - 1`. For two
disks of general radius $R > 0$ separated by surface gap $\delta = \|c_1 - c_2\| - 2R > 0$ with
$\|c_1 - c_2\| \le 4R$, the two concave radius-$R$ rolling neck arcs intersect iff
$\delta \ge 2(\sqrt{3} - 1)R$ (`peanut_neck_selfIntersects_iff`). Thus $\sqrt{3} - 1$ is the gap
threshold for unit-diameter disks ($R = 1/2$, `peanut_neck_selfIntersects_unitDiameter_iff`) or the
half-gap $\delta / 2$ for unit-radius disks, whereas for unit-radius disks ($R = 1$) the gap
threshold is $2(\sqrt{3} - 1) \approx 1.464$ (`unitRadius_peanut_disjoint_at_gap_one`). Since the
paper's cutoff $\delta_c = 0.2$ lies strictly below both thresholds
(`nearContactCutoff_lt_thresholds`), all computations operate inside the non-self-intersecting
regime.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2606_11273

/-! ### 3. Möbius Boundary Angle Clustering and Proxy Circle Radius -/

/-- Disk automorphism $z \mapsto (z + r) / (1 + r z)$ used to cluster boundary collocation nodes
near the contact point while preserving the unit circle for `|r| < 1`. -/
noncomputable def mobiusClusterComplex (r : ℝ) (z : ℂ) : ℂ := (z + r) / (1 + r * z)

theorem mobiusClusterComplex_def (r : ℝ) (z : ℂ) :
    mobiusClusterComplex r z = (z + r) / (1 + r * z) := rfl

@[simp, grind =]
theorem mobiusClusterComplex_zero (z : ℂ) : mobiusClusterComplex 0 z = z := by
  simp [mobiusClusterComplex_def]

/-- Möbius boundary angle reparameterization
$\tilde{\theta} = \pi + \arg((e^{i\theta} + r)/(1 + r e^{i\theta}))$. -/
noncomputable def mobiusClusterAngle (r θ : ℝ) : ℝ :=
  Real.pi + Complex.arg (mobiusClusterComplex r (Complex.exp (θ * Complex.I)))

theorem mobiusClusterAngle_def (r θ : ℝ) :
    mobiusClusterAngle r θ =
      Real.pi + Complex.arg (mobiusClusterComplex r (Complex.exp (θ * Complex.I))) := rfl

/-- Every reparameterized Möbius boundary angle lies in `(0, 2 * Real.pi]`. -/
theorem mobiusClusterAngle_mem_Ioc (r θ : ℝ) : mobiusClusterAngle r θ ∈ Ioc 0 (2 * Real.pi) := by
  rw [mobiusClusterAngle_def, mem_Ioc]
  have hgt := Complex.neg_pi_lt_arg (mobiusClusterComplex r (Complex.exp (θ * Complex.I)))
  have hle := Complex.arg_le_pi (mobiusClusterComplex r (Complex.exp (θ * Complex.I)))
  exact ⟨by linarith, by linarith⟩

/-- For `|r| < 1` and `‖z‖ = 1`, the Möbius denominator `1 + r * z` is nonzero. -/
theorem mobiusClusterComplex_denom_ne_zero {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ = 1) :
    (1 : ℂ) + r * z ≠ 0 := by
  intro hzero
  have hnorm : ‖(r : ℂ) * z‖ = ‖(-1 : ℂ)‖ := congrArg norm (eq_neg_of_add_eq_zero_right hzero)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one, norm_neg, norm_one] at hnorm
  linarith

/-- For `|r| < 1` and `‖z‖ = 1`, `mobiusClusterComplex r z` lies on the unit circle (`‖w‖ = 1`). -/
theorem norm_mobiusClusterComplex {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ = 1) :
    ‖mobiusClusterComplex r z‖ = 1 := by
  have hden : (1 : ℂ) + r * z ≠ 0 := mobiusClusterComplex_denom_ne_zero hr hz
  have hzz : z * starRingEnd ℂ z = 1 := by rw [mul_comm, Complex.conj_mul', hz]; norm_num
  have hnum_eq : z * starRingEnd ℂ ((1 : ℂ) + r * z) = z + r := by
    calc
      z * starRingEnd ℂ ((1 : ℂ) + r * z)
          = z * (1 + (r : ℂ) * starRingEnd ℂ z) := by simp [Complex.conj_ofReal]
      _ = z + (r : ℂ) * (z * starRingEnd ℂ z) := by ring
      _ = z + r := by rw [hzz, mul_one]
  have hnorm_eq : ‖z + (r : ℂ)‖ = ‖(1 : ℂ) + r * z‖ := by
    rw [← hnum_eq, norm_mul, hz, one_mul, Complex.norm_conj]
  rw [mobiusClusterComplex_def, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]

/-- Inverse relation `mobiusClusterComplex (-r) (mobiusClusterComplex r z) = z` for `|r| < 1` and
`‖z‖ = 1`, establishing that `mobiusClusterComplex r` is a self-bijection of the unit circle. -/
theorem mobiusClusterComplex_neg_comp {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ = 1) :
    mobiusClusterComplex (-r) (mobiusClusterComplex r z) = z := by
  have hden : (1 : ℂ) + r * z ≠ 0 := mobiusClusterComplex_denom_ne_zero hr hz
  have hden' : (1 : ℂ) + z * r ≠ 0 := by rw [mul_comm z]; exact hden
  have hr2 : (1 : ℝ) - r ^ 2 ≠ 0 := by obtain ⟨_, _⟩ := abs_lt.mp hr; nlinarith
  have hr2C : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr2
  have hnum : (z + (r : ℂ)) / (1 + (r : ℂ) * z) + -(r : ℂ) =
      z * (1 - (r : ℂ) ^ 2) / (1 + (r : ℂ) * z) := by field_simp [hden, hden']; ring
  have hden2 : (1 : ℂ) + -(r : ℂ) * ((z + (r : ℂ)) / (1 + (r : ℂ) * z)) =
      (1 - (r : ℂ) ^ 2) / (1 + (r : ℂ) * z) := by field_simp [hden, hden']; ring
  rw [mobiusClusterComplex_def (-r), mobiusClusterComplex_def r, Complex.ofReal_neg, hnum, hden2]
  field_simp [hden, hden', hr2C]

/-- `mobiusClusterComplex r` restricts to a bijection of the complex unit circle onto itself for
`|r| < 1`. -/
theorem bijOn_mobiusClusterComplex_unitCircle {r : ℝ} (hr : |r| < 1) :
    BijOn (mobiusClusterComplex r) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  have hmaps : ∀ {s : ℝ}, |s| < 1 → MapsTo (mobiusClusterComplex s) (sphere 0 1) (sphere 0 1) :=
    fun hs _ hz ↦ mem_sphere_zero_iff_norm.mpr
      (norm_mobiusClusterComplex hs (mem_sphere_zero_iff_norm.mp hz))
  refine ⟨hmaps hr, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hz₁ hz₂
    calc
      z₁ = mobiusClusterComplex (-r) (mobiusClusterComplex r z₁) :=
            (mobiusClusterComplex_neg_comp hr hz₁).symm
      _ = mobiusClusterComplex (-r) (mobiusClusterComplex r z₂) := by rw [heq]
      _ = z₂ := mobiusClusterComplex_neg_comp hr hz₂
  · have hnr : |-r| < 1 := by simpa only [abs_neg] using hr
    refine ⟨mobiusClusterComplex (-r) w, hmaps hnr hw, ?_⟩
    simpa only [neg_neg] using mobiusClusterComplex_neg_comp hnr (mem_sphere_zero_iff_norm.mp hw)

/-- Complex exponential of `mobiusClusterAngle r θ` agrees with `-mobiusClusterComplex r e^{iθ}`
for `|r| < 1`. -/
theorem complex_exp_mobiusClusterAngle {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    Complex.exp (mobiusClusterAngle r θ * Complex.I) =
      -mobiusClusterComplex r (Complex.exp (θ * Complex.I)) := by
  rw [mobiusClusterAngle_def, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, neg_one_mul]
  have hnorm : ‖mobiusClusterComplex r (Complex.exp (θ * Complex.I))‖ = 1 :=
    norm_mobiusClusterComplex hr (Complex.norm_exp_ofReal_mul_I θ)
  have hmul := Complex.norm_mul_exp_arg_mul_I
    (mobiusClusterComplex r (Complex.exp (θ * Complex.I)))
  rw [hnorm, Complex.ofReal_one, one_mul] at hmul
  rw [hmul]

/-- At `θ = 0`, `mobiusClusterAngle r 0 = Real.pi` whenever `|r| < 1`, placing the cluster midpoint
at the near-contact direction. -/
theorem mobiusClusterAngle_zero {r : ℝ} (hr : |r| < 1) :
    mobiusClusterAngle r 0 = Real.pi := by
  have hden : (1 : ℂ) + (r : ℂ) ≠ 0 := by
    simpa using mobiusClusterComplex_denom_ne_zero hr (by simp : ‖(1 : ℂ)‖ = 1)
  have hval : mobiusClusterComplex r (Complex.exp ((0 : ℝ) * Complex.I)) = 1 := by
    rw [mobiusClusterComplex_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      div_self hden]
  rw [mobiusClusterAngle_def, hval, Complex.arg_one, add_zero]

/-- Equispaced fine boundary collocation count $M_{\mathrm{eq}} = \lceil a_f N_{fp} \rceil$
(`main.tex:2544`). -/
noncomputable def fineCollocEquispacedCount (a_f : ℝ) (N_fp : ℕ) : ℕ :=
  Nat.ceil (a_f * N_fp)

theorem fineCollocEquispacedCount_def (a_f : ℝ) (N_fp : ℕ) :
    fineCollocEquispacedCount a_f N_fp = Nat.ceil (a_f * N_fp) := rfl

/-- Möbius-clustered fine boundary collocation count $M_{\mathrm{ell}} = \lceil a_{\mathrm{ell}}
N_{\mathrm{ell}} \rceil$ (`main.tex:2546`). -/
noncomputable def fineCollocMobiusCount (a_ell : ℝ) (N_ell : ℕ) : ℕ :=
  Nat.ceil (a_ell * N_ell)

theorem fineCollocMobiusCount_def (a_ell : ℝ) (N_ell : ℕ) :
    fineCollocMobiusCount a_ell N_ell = Nat.ceil (a_ell * N_ell) := rfl

/-- Benchmark Möbius count identity `fineCollocMobiusCount 5 N_ell = 5 * N_ell` for `a_ell = 5`
(`main.tex:2546`). -/
theorem fineCollocMobiusCount_benchmark (N_ell : ℕ) :
    fineCollocMobiusCount 5 N_ell = 5 * N_ell := by
  rw [fineCollocMobiusCount_def]
  exact_mod_cast Nat.ceil_natCast (5 * N_ell)

/-- Pair-adapted Möbius boundary collocation nodes on particle 1 (`c₁`, center-to-center angle
`φ`, Möbius parameter `r`, count `M_ell`), concentrated toward the contact point `c₁ + e^{iφ}`. -/
noncomputable def mobiusPairCollocNodes1 (c₁ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ) (M_ell : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Finset.image (fun j : Fin M_ell ↦
    c₁ - complexToEuclid2
      (Complex.exp ((φ + mobiusClusterAngle r (proxyCircleAngle M_ell j)) * Complex.I)))
    Finset.univ

/-- Pair-adapted Möbius boundary collocation nodes on particle 2 (`c₂`, center-to-center angle
`φ`, Möbius parameter `r`, count `M_ell`), concentrated toward the contact point `c₂ - e^{iφ}`. -/
noncomputable def mobiusPairCollocNodes2 (c₂ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ) (M_ell : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Finset.image (fun j : Fin M_ell ↦
    c₂ + complexToEuclid2
      (Complex.exp ((φ + mobiusClusterAngle r (proxyCircleAngle M_ell j)) * Complex.I)))
    Finset.univ

@[simp, grind =]
theorem mem_mobiusPairCollocNodes1 {c₁ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_ell : ℕ} :
    x ∈ mobiusPairCollocNodes1 c₁ φ r M_ell ↔ ∃ j : Fin M_ell,
      c₁ -
          complexToEuclid2
            (Complex.exp ((φ + mobiusClusterAngle r (proxyCircleAngle M_ell j)) * Complex.I)) =
        x := by
  classical simp [mobiusPairCollocNodes1]

@[simp, grind =]
theorem mem_mobiusPairCollocNodes2 {c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_ell : ℕ} :
    x ∈ mobiusPairCollocNodes2 c₂ φ r M_ell ↔ ∃ j : Fin M_ell,
      c₂ +
          complexToEuclid2
            (Complex.exp ((φ + mobiusClusterAngle r (proxyCircleAngle M_ell j)) * Complex.I)) =
        x := by
  classical simp [mobiusPairCollocNodes2]

/-- Rotating `φ` by `Real.pi` sends `mobiusPairCollocNodes1` at `c₂` onto `mobiusPairCollocNodes2`
at `c₂`. -/
theorem mobiusPairCollocNodes2_eq_mobiusPairCollocNodes1_add_pi (c₂ : EuclideanSpace ℝ (Fin 2))
    (φ r : ℝ) (M_ell : ℕ) :
    mobiusPairCollocNodes2 c₂ φ r M_ell = mobiusPairCollocNodes1 c₂ (φ + Real.pi) r M_ell := by
  ext x
  have hexp : ∀ θ : ℝ,
      Complex.exp ((((φ + Real.pi : ℝ) : ℂ) + (θ : ℂ)) * Complex.I) =
        -Complex.exp (((φ : ℂ) + (θ : ℂ)) * Complex.I) := fun θ ↦ by
    rw [show (((φ + Real.pi : ℝ) : ℂ) + (θ : ℂ)) * Complex.I =
        ((φ : ℂ) + (θ : ℂ)) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  simp only [mem_mobiusPairCollocNodes2, mem_mobiusPairCollocNodes1, hexp, complexToEuclid2_neg,
    sub_neg_eq_add]

/-- Every node in `mobiusPairCollocNodes1` lies on the unit circle `sphere c₁ 1`. -/
theorem mem_mobiusPairCollocNodes1_sphere {c₁ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_ell : ℕ}
    (hx : x ∈ mobiusPairCollocNodes1 c₁ φ r M_ell) : x ∈ sphere c₁ 1 := by
  obtain ⟨j, rfl⟩ := mem_mobiusPairCollocNodes1.mp hx
  rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_complexToEuclid2,
    ← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I]

/-- Every node in `mobiusPairCollocNodes2` lies on the unit circle `sphere c₂ 1`. -/
theorem mem_mobiusPairCollocNodes2_sphere {c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_ell : ℕ}
    (hx : x ∈ mobiusPairCollocNodes2 c₂ φ r M_ell) : x ∈ sphere c₂ 1 := by
  rw [mobiusPairCollocNodes2_eq_mobiusPairCollocNodes1_add_pi] at hx
  exact mem_mobiusPairCollocNodes1_sphere hx

/-- At `j = 0` (`θ₀ = 0`), for `0 < M_ell` and `|r| < 1`, `mobiusPairCollocNodes1` contains
`c₁ + complexToEuclid2 (e^{iφ})` and `mobiusPairCollocNodes2` contains
`c₂ - complexToEuclid2 (e^{iφ})`, anchoring both clusters at the pair contact points. -/
theorem mobiusPairCollocNodes_zero_contact (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) {r : ℝ}
    (hr : |r| < 1) {M_ell : ℕ} (hM : 0 < M_ell) :
    c₁ + complexToEuclid2 (Complex.exp (φ * Complex.I)) ∈ mobiusPairCollocNodes1 c₁ φ r M_ell ∧
      c₂ - complexToEuclid2 (Complex.exp (φ * Complex.I)) ∈
        mobiusPairCollocNodes2 c₂ φ r M_ell := by
  have hθ0 : proxyCircleAngle M_ell ⟨0, hM⟩ = 0 := by simp [proxyCircleAngle_def]
  have hexp0 :
      Complex.exp ((φ + mobiusClusterAngle r (proxyCircleAngle M_ell ⟨0, hM⟩)) * Complex.I) =
        -Complex.exp (φ * Complex.I) := by
    rw [hθ0, mobiusClusterAngle_zero hr, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one]
  refine ⟨mem_mobiusPairCollocNodes1.mpr ⟨⟨0, hM⟩, ?_⟩,
      mem_mobiusPairCollocNodes2.mpr ⟨⟨0, hM⟩, ?_⟩⟩
  · rw [hexp0, complexToEuclid2_neg, sub_neg_eq_add]
  · rw [hexp0, complexToEuclid2_neg, ← sub_eq_add_neg]

/-- Combined equispaced + Möbius fine boundary collocation set on particle 1 (`M_eq` equispaced
nodes and `M_ell` Möbius-clustered nodes, `main.tex:2544, 2546`). -/
noncomputable def bodyFineCollocSet1 (c₁ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ)
    (M_eq M_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact fineProxyCircleSources c₁ 1 M_eq ∪ mobiusPairCollocNodes1 c₁ φ r M_ell

/-- Combined equispaced + Möbius fine boundary collocation set on particle 2 (`M_eq` equispaced
nodes and `M_ell` Möbius-clustered nodes, `main.tex:2544, 2546`). -/
noncomputable def bodyFineCollocSet2 (c₂ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ)
    (M_eq M_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact fineProxyCircleSources c₂ 1 M_eq ∪ mobiusPairCollocNodes2 c₂ φ r M_ell

/-- Combined two-body fine boundary collocation set $\vec{\mathcal{X}}^{(1\text{-}2)}$
(`main.tex:2544, 2546`). -/
noncomputable def pairFineCollocSet (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ)
    (M_eq M_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact bodyFineCollocSet1 c₁ φ r M_eq M_ell ∪ bodyFineCollocSet2 c₂ φ r M_eq M_ell

@[simp, grind =]
theorem mem_bodyFineCollocSet1 {c₁ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_eq M_ell : ℕ} :
    x ∈ bodyFineCollocSet1 c₁ φ r M_eq M_ell ↔
      x ∈ fineProxyCircleSources c₁ 1 M_eq ∨ x ∈ mobiusPairCollocNodes1 c₁ φ r M_ell := by
  classical simp [bodyFineCollocSet1]

@[simp, grind =]
theorem mem_bodyFineCollocSet2 {c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_eq M_ell : ℕ} :
    x ∈ bodyFineCollocSet2 c₂ φ r M_eq M_ell ↔
      x ∈ fineProxyCircleSources c₂ 1 M_eq ∨ x ∈ mobiusPairCollocNodes2 c₂ φ r M_ell := by
  classical simp [bodyFineCollocSet2]

@[simp, grind =]
theorem mem_pairFineCollocSet {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ} {M_eq M_ell : ℕ} :
    x ∈ pairFineCollocSet c₁ c₂ φ r M_eq M_ell ↔
      x ∈ bodyFineCollocSet1 c₁ φ r M_eq M_ell ∨
        x ∈ bodyFineCollocSet2 c₂ φ r M_eq M_ell := by
  classical simp [pairFineCollocSet]

/-- Every collocation node in `bodyFineCollocSet1` lies on `sphere c₁ 1`. -/
theorem mem_bodyFineCollocSet1_sphere {c₁ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ}
    {M_eq M_ell : ℕ} (hx : x ∈ bodyFineCollocSet1 c₁ φ r M_eq M_ell) : x ∈ sphere c₁ 1 := by
  rcases mem_bodyFineCollocSet1.mp hx with h | h
  · rw [mem_sphere, dist_eq_norm]
    exact norm_sub_of_mem_fineProxyCircleSources zero_le_one h
  · exact mem_mobiusPairCollocNodes1_sphere h

/-- Every collocation node in `bodyFineCollocSet2` lies on `sphere c₂ 1`. -/
theorem mem_bodyFineCollocSet2_sphere {c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ}
    {M_eq M_ell : ℕ} (hx : x ∈ bodyFineCollocSet2 c₂ φ r M_eq M_ell) : x ∈ sphere c₂ 1 := by
  rcases mem_bodyFineCollocSet2.mp hx with h | h
  · rw [mem_sphere, dist_eq_norm]
    exact norm_sub_of_mem_fineProxyCircleSources zero_le_one h
  · exact mem_mobiusPairCollocNodes2_sphere h

/-- Every collocation node in `pairFineCollocSet` lies on the two unit boundaries
`sphere c₁ 1 ∪ sphere c₂ 1`. -/
theorem mem_pairFineCollocSet_spheres {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ}
    {M_eq M_ell : ℕ} (hx : x ∈ pairFineCollocSet c₁ c₂ φ r M_eq M_ell) :
    x ∈ sphere c₁ 1 ∪ sphere c₂ 1 := by
  rcases mem_pairFineCollocSet.mp hx with h1 | h2
  · exact Or.inl (mem_bodyFineCollocSet1_sphere h1)
  · exact Or.inr (mem_bodyFineCollocSet2_sphere h2)

/-- Per-body fine collocation cardinality bound `(bodyFineCollocSet1 ...).card ≤ M_eq + M_ell`. -/
theorem card_bodyFineCollocSet1_le (c₁ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ) (M_eq M_ell : ℕ) :
    (bodyFineCollocSet1 c₁ φ r M_eq M_ell).card ≤ M_eq + M_ell := by
  classical rw [bodyFineCollocSet1]
  have h1 := card_fineProxyCircleSources_le c₁ 1 M_eq
  have h2 : (mobiusPairCollocNodes1 c₁ φ r M_ell).card ≤ M_ell := by
    rw [mobiusPairCollocNodes1]; exact Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- Per-body fine collocation cardinality bound `(bodyFineCollocSet2 ...).card ≤ M_eq + M_ell`. -/
theorem card_bodyFineCollocSet2_le (c₂ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ) (M_eq M_ell : ℕ) :
    (bodyFineCollocSet2 c₂ φ r M_eq M_ell).card ≤ M_eq + M_ell := by
  classical rw [bodyFineCollocSet2]
  have h1 := card_fineProxyCircleSources_le c₂ 1 M_eq
  have h2 : (mobiusPairCollocNodes2 c₂ φ r M_ell).card ≤ M_ell := by
    rw [mobiusPairCollocNodes2]; exact Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- Full pair fine collocation cardinality bound
$|\vec{\mathcal{X}}^{(1\text{-}2)}| \le 2(M_{\mathrm{eq}} + M_{\mathrm{ell}})$. -/
theorem card_pairFineCollocSet_le (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ r : ℝ) (M_eq M_ell : ℕ) :
    (pairFineCollocSet c₁ c₂ φ r M_eq M_ell).card ≤ 2 * (M_eq + M_ell) := by
  classical rw [pairFineCollocSet, two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_bodyFineCollocSet1_le c₁ φ r M_eq M_ell)
      (card_bodyFineCollocSet2_le c₂ φ r M_eq M_ell))

/-- Benchmark Section 5 fine collocation parameters (`a_f = 1.2`, `r = 0.6`, `a_ell = 5`,
`main.tex:2546`): `|r| < 1`, unit-sphere containment, and cardinality bounded by
`2 * (⌈(6 / 5 : ℝ) * N_fp⌉₊ + 5 * N_ell)`. -/
theorem pairFineCollocSet_benchmark (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) (N_fp N_ell : ℕ) :
    let M_eq := fineCollocEquispacedCount (6 / 5) N_fp
    let M_ell := fineCollocMobiusCount 5 N_ell
    let Xf := pairFineCollocSet c₁ c₂ φ (3 / 5) M_eq M_ell
    |(3 / 5 : ℝ)| < 1 ∧
      M_ell = 5 * N_ell ∧
      (∀ x ∈ Xf, x ∈ sphere c₁ 1 ∪ sphere c₂ 1) ∧
      Xf.card ≤ 2 * (⌈(6 / 5 : ℝ) * N_fp⌉₊ + 5 * N_ell) := by
  intro M_eq M_ell Xf
  have hM : M_ell = 5 * N_ell := fineCollocMobiusCount_benchmark N_ell
  refine ⟨by norm_num, hM, fun x hx ↦ mem_pairFineCollocSet_spheres hx, ?_⟩
  have hc := card_pairFineCollocSet_le c₁ c₂ φ (3 / 5) M_eq M_ell
  simpa only [M_eq, M_ell, Xf, hM, fineCollocEquispacedCount_def] using hc

/-- Concentric MFS proxy circle radius $R = 1 - \frac{1}{N}\log(\varepsilon^{-1})$ for `N` sources
and target tolerance `ε`. -/
noncomputable def proxyCircleRadius (N : ℕ) (ε : ℝ) : ℝ :=
  1 - (1 / (N : ℝ)) * Real.log (ε⁻¹)

theorem proxyCircleRadius_def (N : ℕ) (ε : ℝ) :
    proxyCircleRadius N ε = 1 - (1 / (N : ℝ)) * Real.log (ε⁻¹) := rfl

/-- Whenever `0 < ε`, `ε < 1`, and `Real.log (ε⁻¹) < (N : ℝ)`, the concentric proxy circle radius
`proxyCircleRadius N ε` lies strictly in `(0, 1)`. -/
theorem proxyCircleRadius_mem_Ioo {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hN : Real.log (ε⁻¹) < (N : ℝ)) :
    0 < proxyCircleRadius N ε ∧ proxyCircleRadius N ε < 1 := by
  have hlog_pos : 0 < Real.log (ε⁻¹) := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hN_pos : 0 < (N : ℝ) := hlog_pos.trans hN
  have hquot_pos : 0 < (1 / (N : ℝ)) * Real.log (ε⁻¹) := by positivity
  have hquot_lt : (1 / (N : ℝ)) * Real.log (ε⁻¹) < 1 := by
    rwa [one_div_mul_eq_div, div_lt_one hN_pos]
  rw [proxyCircleRadius_def]
  exact ⟨by linarith, by linarith⟩

/-- Exponential-form criterion avoiding `Real.log` in hypotheses: if `Real.exp (-(N : ℝ)) < ε` and
`ε < 1`, then `0 < proxyCircleRadius N ε ∧ proxyCircleRadius N ε < 1`. -/
theorem proxyCircleRadius_mem_Ioo_of_exp_neg_lt {N : ℕ} {ε : ℝ}
    (hexp : Real.exp (-(N : ℝ)) < ε) (hε1 : ε < 1) :
    0 < proxyCircleRadius N ε ∧ proxyCircleRadius N ε < 1 := by
  have hε0 : 0 < ε := (Real.exp_pos _).trans hexp
  have hinv_lt : ε⁻¹ < Real.exp (N : ℝ) :=
    (inv_strictAnti₀ (Real.exp_pos _) hexp).trans_eq (by rw [Real.exp_neg, inv_inv])
  have hlog_lt : Real.log (ε⁻¹) < (N : ℝ) :=
    (Real.log_lt_log (inv_pos.mpr hε0) hinv_lt).trans_eq (Real.log_exp (N : ℝ))
  exact proxyCircleRadius_mem_Ioo hε0 hε1 hlog_lt

private lemma ten_zpow_neg_twelve_bounds :
    0 < (10 : ℝ) ^ (-12 : ℤ) ∧ (10 : ℝ) ^ (-12 : ℤ) < 1 ∧
      Real.log (((10 : ℝ) ^ (-12 : ℤ))⁻¹) < 48 := by
  have hpos : 0 < (10 : ℝ) ^ (-12 : ℤ) := by positivity
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10_lt_exp4 : (10 : ℝ) < Real.exp 4 := by
    have h16_le : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 4
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (10 : ℝ) < (2 : ℝ) ^ 4 by norm_num]
  have hpow12 : ((10 : ℝ) ^ (-12 : ℤ))⁻¹ < Real.exp 48 := by
    have hinv_eq : ((10 : ℝ) ^ (-12 : ℤ))⁻¹ = (10 : ℝ) ^ (12 : ℕ) := by norm_num
    have hexp48 : (Real.exp 4) ^ (12 : ℕ) = Real.exp 48 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hinv_eq, ← hexp48]
    exact pow_lt_pow_left₀ h10_lt_exp4 (by norm_num) (by decide)
  exact ⟨hpos, by norm_num,
    (Real.log_lt_log (inv_pos.mpr hpos) hpow12).trans_eq (Real.log_exp 48)⟩

/-- Benchmark verification of `0 < proxyCircleRadius 80 (10⁻¹²) < 1` for the mobility coarse grid
parameter `N_c = 80` and tolerance `ε = 10⁻¹²`. -/
theorem proxyCircleRadius_benchmark_80 :
    0 < proxyCircleRadius 80 ((10 : ℝ) ^ (-12 : ℤ)) ∧
      proxyCircleRadius 80 ((10 : ℝ) ^ (-12 : ℤ)) < 1 := by
  obtain ⟨hpos, hlt1, hlog⟩ := ten_zpow_neg_twelve_bounds
  exact proxyCircleRadius_mem_Ioo hpos hlt1 (by linarith)

/-- Benchmark verification of `0 < proxyCircleRadius 150 (10⁻¹²) < 1` for the resistance coarse
grid parameter `N_c = 150` and tolerance `ε = 10⁻¹²`. -/
theorem proxyCircleRadius_benchmark_150 :
    0 < proxyCircleRadius 150 ((10 : ℝ) ^ (-12 : ℤ)) ∧
      proxyCircleRadius 150 ((10 : ℝ) ^ (-12 : ℤ)) < 1 := by
  obtain ⟨hpos, hlt1, hlog⟩ := ten_zpow_neg_twelve_bounds
  exact proxyCircleRadius_mem_Ioo hpos hlt1 (by linarith)

/-! ### 4. Peanut Separation Geometry, Self-Intersection Threshold, and Third-Body Clearance -/

/-- Near-contact predicate `‖c₁ - c₂‖ ≤ 2 + δ_c` for two unit-radius disk centers `c₁, c₂` at
cutoff separation `δ_c`. -/
def isNearContactPair (δ_c : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ‖c₁ - c₂‖ ≤ 2 + δ_c

theorem isNearContactPair_def (δ_c : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    isNearContactPair δ_c c₁ c₂ = (‖c₁ - c₂‖ ≤ 2 + δ_c) := rfl

@[simp, grind =]
theorem isNearContactPair_iff {δ_c : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} :
    isNearContactPair δ_c c₁ c₂ ↔ ‖c₁ - c₂‖ ≤ 2 + δ_c := Iff.rfl

theorem isNearContactPair_comm {δ_c : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} :
    isNearContactPair δ_c c₁ c₂ ↔ isNearContactPair δ_c c₂ c₁ := by
  rw [isNearContactPair_iff, isNearContactPair_iff, norm_sub_rev]


/-- Perpendicular distance $\sqrt{4 R^2 - (\|c_1 - c_2\| / 2)^2}$ from the pair midpoint to each of
the two externally tangent rolling radius-`R` disk centers. -/
noncomputable def peanutNeckHeight (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2)

theorem peanutNeckHeight_def (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    peanutNeckHeight R c₁ c₂ = Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2) := rfl

private lemma peanutNeckHeight_comm (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    peanutNeckHeight R c₂ c₁ = peanutNeckHeight R c₁ c₂ := by
  rw [peanutNeckHeight_def, peanutNeckHeight_def, norm_sub_rev]

/-- Center $c_+$ of the positive-side rolling radius-`R` disk externally tangent to the radius-`R`
disks centered at `c₁` and `c₂`. -/
noncomputable def peanutRollingCenterPos (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ c₁ c₂ + (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖) • planarPerp (c₂ - c₁)

theorem peanutRollingCenterPos_def (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    peanutRollingCenterPos R c₁ c₂ =
      midpoint ℝ c₁ c₂ + (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖) • planarPerp (c₂ - c₁) := rfl

/-- Center $c_-$ of the negative-side rolling radius-`R` disk externally tangent to the radius-`R`
disks centered at `c₁` and `c₂`. -/
noncomputable def peanutRollingCenterNeg (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ c₁ c₂ - (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖) • planarPerp (c₂ - c₁)

theorem peanutRollingCenterNeg_def (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    peanutRollingCenterNeg R c₁ c₂ =
      midpoint ℝ c₁ c₂ - (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖) • planarPerp (c₂ - c₁) := rfl

/-- Swapping `c₁` and `c₂` exchanges the positive and negative rolling centers. -/
theorem peanutRollingCenterNeg_eq_pos_swap (R : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    peanutRollingCenterNeg R c₁ c₂ = peanutRollingCenterPos R c₂ c₁ := by
  have hneg : c₁ - c₂ = -(c₂ - c₁) := (neg_sub c₂ c₁).symm
  rw [peanutRollingCenterNeg_def, peanutRollingCenterPos_def, midpoint_comm,
    peanutNeckHeight_comm, norm_sub_rev c₁ c₂, hneg, planarPerp_neg, smul_neg, sub_eq_add_neg]

private lemma midpoint_sub_left_euclid (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ c₁ c₂ - c₁ = (2⁻¹ : ℝ) • (c₂ - c₁) := by
  rw [midpoint_eq_smul_add]; ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring

private lemma midpoint_sub_right_euclid (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ c₁ c₂ - c₂ = -(2⁻¹ : ℝ) • (c₂ - c₁) := by
  rw [midpoint_eq_smul_add]; ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring

private lemma peanutNeckHeight_sq {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    (peanutNeckHeight R c₁ c₂) ^ 2 = 4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2 := by
  rw [peanutNeckHeight_def, Real.sq_sqrt]
  have hd_nonneg : 0 ≤ ‖c₁ - c₂‖ := norm_nonneg _
  have hsq : (‖c₁ - c₂‖ / 2) ^ 2 ≤ (2 * R) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

/-- Distance from `peanutRollingCenterPos R c₁ c₂` to `midpoint ℝ c₁ c₂` equals
`peanutNeckHeight R c₁ c₂` whenever `c₁ ≠ c₂`. -/
theorem norm_peanutRollingCenterPos_sub_midpoint (R : ℝ) {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : c₁ ≠ c₂) :
    ‖peanutRollingCenterPos R c₁ c₂ - midpoint ℝ c₁ c₂‖ = peanutNeckHeight R c₁ c₂ := by
  have hd_pos : 0 < ‖c₂ - c₁‖ := norm_sub_pos_iff.mpr hne.symm
  have hh_nonneg : 0 ≤ peanutNeckHeight R c₁ c₂ := Real.sqrt_nonneg _
  rw [peanutRollingCenterPos_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hh_nonneg hd_pos.le), norm_planarPerp,
    div_mul_cancel₀ _ hd_pos.ne']

/-- Distance from `peanutRollingCenterNeg R c₁ c₂` to `midpoint ℝ c₁ c₂` equals
`peanutNeckHeight R c₁ c₂` whenever `c₁ ≠ c₂`. -/
theorem norm_peanutRollingCenterNeg_sub_midpoint (R : ℝ) {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : c₁ ≠ c₂) :
    ‖peanutRollingCenterNeg R c₁ c₂ - midpoint ℝ c₁ c₂‖ = peanutNeckHeight R c₁ c₂ := by
  rw [peanutRollingCenterNeg_eq_pos_swap, midpoint_comm c₁ c₂,
    norm_peanutRollingCenterPos_sub_midpoint R hne.symm, peanutNeckHeight_comm]

/-- For `0 < R` and `2 * R < ‖c₁ - c₂‖ ≤ 4 * R`, `peanutRollingCenterPos R c₁ c₂` lies at distance
`2 * R` from both `c₁` and `c₂`. -/
theorem norm_peanutRollingCenterPos_sub_centers {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    ‖peanutRollingCenterPos R c₁ c₂ - c₁‖ = 2 * R ∧
      ‖peanutRollingCenterPos R c₁ c₂ - c₂‖ = 2 * R := by
  have hne : c₁ ≠ c₂ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hd_gt; linarith
  have hh_sq := peanutNeckHeight_sq hd_le
  set u := (2⁻¹ : ℝ) • (c₂ - c₁)
  set w := (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖) • planarPerp (c₂ - c₁)
  have horth_uw : inner ℝ u w = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_self_planarPerp, mul_zero, mul_zero]
  have horth_wu : inner ℝ w u = 0 := by rw [real_inner_comm, horth_uw]
  have hu_sq : ‖u‖ ^ 2 = (‖c₁ - c₂‖ / 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), norm_sub_rev]; ring
  have hw_sq : ‖w‖ ^ 2 = 4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2 := by
    have hw_norm : ‖w‖ = peanutNeckHeight R c₁ c₂ := by
      simpa only [peanutRollingCenterPos_def, add_sub_cancel_left] using
        norm_peanutRollingCenterPos_sub_midpoint R hne
    rw [hw_norm, hh_sq]
  have h2R : 0 ≤ 2 * R := by positivity
  constructor
  · have hsub1 : peanutRollingCenterPos R c₁ c₂ - c₁ = u + w := by
      rw [peanutRollingCenterPos_def, add_sub_right_comm, midpoint_sub_left_euclid]
    have hsq1 : ‖peanutRollingCenterPos R c₁ c₂ - c₁‖ ^ 2 = (2 * R) ^ 2 := by
      rw [hsub1, norm_add_sq_real, horth_uw, hu_sq, hw_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) h2R).mp hsq1
  · have hsub2 : peanutRollingCenterPos R c₁ c₂ - c₂ = w - u := by
      rw [peanutRollingCenterPos_def, add_sub_right_comm, midpoint_sub_right_euclid, neg_smul,
        neg_add_eq_sub]
    have hsq2 : ‖peanutRollingCenterPos R c₁ c₂ - c₂‖ ^ 2 = (2 * R) ^ 2 := by
      rw [hsub2, norm_sub_sq_real, horth_wu, hu_sq, hw_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) h2R).mp hsq2

/-- For `0 < R` and `2 * R < ‖c₁ - c₂‖ ≤ 4 * R`, `peanutRollingCenterNeg R c₁ c₂` lies at distance
`2 * R` from both `c₁` and `c₂`. -/
theorem norm_peanutRollingCenterNeg_sub_centers {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    ‖peanutRollingCenterNeg R c₁ c₂ - c₁‖ = 2 * R ∧
      ‖peanutRollingCenterNeg R c₁ c₂ - c₂‖ = 2 * R := by
  rw [peanutRollingCenterNeg_eq_pos_swap, and_comm]
  rw [norm_sub_rev] at hd_gt hd_le
  exact norm_peanutRollingCenterPos_sub_centers hR hd_gt hd_le

private lemma externally_tangent_of_norm_sub_eq_two_mul {p q : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hdist : ‖p - q‖ = 2 * R) :
    Disjoint (ball p R) (ball q R) ∧ (sphere p R ∩ sphere q R).Nonempty := by
  refine ⟨disjoint_left.mpr fun x hxp hxq ↦ ?_, ⟨midpoint ℝ p q, ?_, ?_⟩⟩
  · rw [mem_ball, dist_eq_norm] at hxp hxq
    have htri := norm_sub_le_norm_sub_add_norm_sub p x q
    rw [norm_sub_rev p x] at htri; linarith
  · rw [mem_sphere, dist_eq_norm, midpoint_sub_left_euclid, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), norm_sub_rev, hdist]; ring
  · rw [mem_sphere, dist_eq_norm, midpoint_sub_right_euclid, neg_smul, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), norm_sub_rev, hdist]; ring

/-- External tangency of the positive rolling disk `ball (peanutRollingCenterPos R c₁ c₂) R` to
both `ball c₁ R` and `ball c₂ R`: its open interior is disjoint from both disks while its boundary
circle meets each boundary circle. -/
theorem peanutRollingCenterPos_externally_tangent {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    (Disjoint (ball (peanutRollingCenterPos R c₁ c₂) R) (ball c₁ R) ∧
      (sphere (peanutRollingCenterPos R c₁ c₂) R ∩ sphere c₁ R).Nonempty) ∧
    (Disjoint (ball (peanutRollingCenterPos R c₁ c₂) R) (ball c₂ R) ∧
      (sphere (peanutRollingCenterPos R c₁ c₂) R ∩ sphere c₂ R).Nonempty) := by
  obtain ⟨h1, h2⟩ := norm_peanutRollingCenterPos_sub_centers hR hd_gt hd_le
  exact ⟨externally_tangent_of_norm_sub_eq_two_mul h1,
    externally_tangent_of_norm_sub_eq_two_mul h2⟩

/-- External tangency of the negative rolling disk `ball (peanutRollingCenterNeg R c₁ c₂) R` to
both `ball c₁ R` and `ball c₂ R`. -/
theorem peanutRollingCenterNeg_externally_tangent {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    (Disjoint (ball (peanutRollingCenterNeg R c₁ c₂) R) (ball c₁ R) ∧
      (sphere (peanutRollingCenterNeg R c₁ c₂) R ∩ sphere c₁ R).Nonempty) ∧
    (Disjoint (ball (peanutRollingCenterNeg R c₁ c₂) R) (ball c₂ R) ∧
      (sphere (peanutRollingCenterNeg R c₁ c₂) R ∩ sphere c₂ R).Nonempty) := by
  obtain ⟨h1, h2⟩ := norm_peanutRollingCenterNeg_sub_centers hR hd_gt hd_le
  exact ⟨externally_tangent_of_norm_sub_eq_two_mul h1,
    externally_tangent_of_norm_sub_eq_two_mul h2⟩

/-- Center-to-center distance between the two rolling tangent disks:
$\|c_+ - c_-\| = 2\sqrt{4 R^2 - (\|c_1 - c_2\| / 2)^2}$ whenever `c₁ ≠ c₂`. -/
theorem norm_peanutRollingCenterPos_sub_neg (R : ℝ) {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : c₁ ≠ c₂) :
    ‖peanutRollingCenterPos R c₁ c₂ - peanutRollingCenterNeg R c₁ c₂‖ =
      2 * Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2) := by
  have hd_pos : 0 < ‖c₂ - c₁‖ := norm_sub_pos_iff.mpr hne.symm
  have hh_nonneg : 0 ≤ peanutNeckHeight R c₁ c₂ := Real.sqrt_nonneg _
  have hdiff : peanutRollingCenterPos R c₁ c₂ - peanutRollingCenterNeg R c₁ c₂ =
      (2 * (peanutNeckHeight R c₁ c₂ / ‖c₂ - c₁‖)) • planarPerp (c₂ - c₁) := by
    rw [peanutRollingCenterPos_def, peanutRollingCenterNeg_def]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg hh_nonneg hd_pos.le)),
    norm_planarPerp, mul_assoc, div_mul_cancel₀ _ hd_pos.ne', peanutNeckHeight_def]

/-- For `0 < R` and `2 * R < ‖c₁ - c₂‖ < 4 * R`, the two rolling centers are distinct. -/
theorem peanutRollingCenterPos_ne_neg {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_lt : ‖c₁ - c₂‖ < 4 * R) :
    peanutRollingCenterPos R c₁ c₂ ≠ peanutRollingCenterNeg R c₁ c₂ := by
  have hne : c₁ ≠ c₂ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hd_gt; linarith
  intro heq
  have hnorm0 : ‖peanutRollingCenterPos R c₁ c₂ - peanutRollingCenterNeg R c₁ c₂‖ = 0 := by
    rw [heq, sub_self, norm_zero]
  rw [norm_peanutRollingCenterPos_sub_neg R hne] at hnorm0
  have hsq_lt : (‖c₁ - c₂‖ / 2) ^ 2 < 4 * R ^ 2 := by
    have : (‖c₁ - c₂‖ / 2) ^ 2 < (2 * R) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith
  have hpos : 0 < Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2) := Real.sqrt_pos.mpr (by linarith)
  linarith

/-- Exact neck self-intersection threshold in terms of rolling center distance: for `0 < R` and
`2 * R < ‖c₁ - c₂‖ ≤ 4 * R`, `‖c_+ - c_-‖ ≤ 2 * R` if and only if
`2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R`. -/
theorem norm_peanutRollingCenterPos_sub_neg_le_iff {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    ‖peanutRollingCenterPos R c₁ c₂ - peanutRollingCenterNeg R c₁ c₂‖ ≤ 2 * R ↔
      2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R := by
  have hne : c₁ ≠ c₂ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hd_gt; linarith
  have _ := hd_le
  rw [norm_peanutRollingCenterPos_sub_neg R hne]
  have hsqrt_iff : 2 * Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2) ≤ 2 * R ↔
      Real.sqrt (4 * R ^ 2 - (‖c₁ - c₂‖ / 2) ^ 2) ≤ R := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsqrt_iff, Real.sqrt_le_iff]
  have hsq3 : (Real.sqrt 3 * R) ^ 2 = 3 * R ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h_pos_lhs : 0 ≤ Real.sqrt 3 * R := by positivity
  have h_pos_rhs : 0 ≤ ‖c₁ - c₂‖ / 2 := by positivity
  constructor
  · rintro ⟨_, hle⟩
    have hlin : Real.sqrt 3 * R ≤ ‖c₁ - c₂‖ / 2 :=
      (sq_le_sq₀ h_pos_lhs h_pos_rhs).mp (by linarith [hsq3])
    linarith
  · intro hgap
    have h3 : (Real.sqrt 3 * R) ^ 2 ≤ (‖c₁ - c₂‖ / 2) ^ 2 :=
      (sq_le_sq₀ h_pos_lhs h_pos_rhs).mpr (by linarith)
    exact ⟨hR.le, by linarith [hsq3]⟩

/-- Midpoint characterization of peanut neck self-intersection: for `0 < R` and
`2 * R < ‖c₁ - c₂‖ ≤ 4 * R`, `midpoint ℝ c₁ c₂` belongs to both rolling closed balls if and only
if `2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R`. -/
theorem peanut_neck_midpoint_mem_iff {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    (midpoint ℝ c₁ c₂ ∈ closedBall (peanutRollingCenterPos R c₁ c₂) R ∧
      midpoint ℝ c₁ c₂ ∈ closedBall (peanutRollingCenterNeg R c₁ c₂) R) ↔
      2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R := by
  have hne : c₁ ≠ c₂ := fun heq ↦ by rw [heq, sub_self, norm_zero] at hd_gt; linarith
  rw [← norm_peanutRollingCenterPos_sub_neg_le_iff hR hd_gt hd_le,
    norm_peanutRollingCenterPos_sub_neg R hne, mem_closedBall, mem_closedBall, dist_eq_norm,
    dist_eq_norm, norm_sub_rev, norm_sub_rev (midpoint ℝ c₁ c₂),
    norm_peanutRollingCenterPos_sub_midpoint R hne,
    norm_peanutRollingCenterNeg_sub_midpoint R hne, peanutNeckHeight_def]
  exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact self-intersection equivalence for the two concave radius-`R` peanut neck closed disks:
for `0 < R` and `2 * R < ‖c₁ - c₂‖ ≤ 4 * R`, the closed balls around `peanutRollingCenterPos` and
`peanutRollingCenterNeg` intersect iff `2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R`. -/
theorem peanut_neck_selfIntersects_iff {R : ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hd_gt : 2 * R < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4 * R) :
    (closedBall (peanutRollingCenterPos R c₁ c₂) R ∩
        closedBall (peanutRollingCenterNeg R c₁ c₂) R).Nonempty ↔
      2 * (Real.sqrt 3 - 1) * R ≤ ‖c₁ - c₂‖ - 2 * R := by
  refine ⟨fun ⟨x, hx_pos, hx_neg⟩ ↦ ?_, fun h ↦
    ⟨midpoint ℝ c₁ c₂, (peanut_neck_midpoint_mem_iff hR hd_gt hd_le).mpr h⟩⟩
  rw [← norm_peanutRollingCenterPos_sub_neg_le_iff hR hd_gt hd_le]
  rw [mem_closedBall, dist_eq_norm] at hx_pos hx_neg
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (peanutRollingCenterPos R c₁ c₂) x (peanutRollingCenterNeg R c₁ c₂)
  rw [norm_sub_rev (peanutRollingCenterPos R c₁ c₂) x] at htri; linarith

/-- For unit-diameter disks (`R = 1 / 2`) with `1 < ‖c₁ - c₂‖ ≤ 2`, the two concave peanut neck
arcs self-intersect iff the surface-to-surface gap `‖c₁ - c₂‖ - 1` is at least `Real.sqrt 3 - 1`.
-/
theorem peanut_neck_selfIntersects_unitDiameter_iff {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hd_gt : 1 < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 2) :
    (closedBall (peanutRollingCenterPos (1 / 2) c₁ c₂) (1 / 2) ∩
        closedBall (peanutRollingCenterNeg (1 / 2) c₁ c₂) (1 / 2)).Nonempty ↔
      Real.sqrt 3 - 1 ≤ ‖c₁ - c₂‖ - 1 :=
  (peanut_neck_selfIntersects_iff (R := 1 / 2) (by norm_num) (by linarith) (by linarith)).trans
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For unit-radius disks (`R = 1`) with `2 < ‖c₁ - c₂‖ ≤ 4`, the two concave peanut neck arcs
self-intersect iff the surface-to-surface gap `‖c₁ - c₂‖ - 2` is at least
`2 * (Real.sqrt 3 - 1)`. -/
theorem peanut_neck_selfIntersects_unitRadius_iff {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hd_gt : 2 < ‖c₁ - c₂‖) (hd_le : ‖c₁ - c₂‖ ≤ 4) :
    (closedBall (peanutRollingCenterPos 1 c₁ c₂) 1 ∩
        closedBall (peanutRollingCenterNeg 1 c₁ c₂) 1).Nonempty ↔
      2 * (Real.sqrt 3 - 1) ≤ ‖c₁ - c₂‖ - 2 :=
  (peanut_neck_selfIntersects_iff (R := 1) (by norm_num) (by linarith) (by linarith)).trans
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sqrt_three_bounds : (8 / 5 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Concrete separation witness at `R = 1` and gap `δ = 1` (`c₁ = 0`, `c₂ = (3, 0)`): the gap
satisfies `Real.sqrt 3 - 1 ≤ 1`, yet the two rolling unit closed balls are disjoint because
`1 < 2 * (Real.sqrt 3 - 1)`. -/
theorem unitRadius_peanut_disjoint_at_gap_one :
    let c₁ : EuclideanSpace ℝ (Fin 2) := 0
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    ‖c₁ - c₂‖ - 2 = 1 ∧
      Real.sqrt 3 - 1 ≤ ‖c₁ - c₂‖ - 2 ∧
      Disjoint (closedBall (peanutRollingCenterPos 1 c₁ c₂) 1)
        (closedBall (peanutRollingCenterNeg 1 c₁ c₂) 1) := by
  intro c₁ c₂
  have hnorm : ‖c₁ - c₂‖ = 3 := by
    have hsq : ‖c₁ - c₂‖ ^ 2 = (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c₁, c₂]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  obtain ⟨hgt, hlt⟩ := sqrt_three_bounds
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hnonempty
  have hthresh :=
    (peanut_neck_selfIntersects_unitRadius_iff (by linarith) (by linarith)).mp hnonempty
  linarith

/-- Concrete self-intersection witness at `R = 1` and gap `δ = 3 / 2` (`c₁ = 0`,
`c₂ = (7 / 2, 0)`): since `2 * (Real.sqrt 3 - 1) ≤ 3 / 2`, the two rolling unit closed balls
intersect. -/
theorem unitRadius_peanut_selfIntersects_at_gap_three_halves :
    let c₁ : EuclideanSpace ℝ (Fin 2) := 0
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 2, 0]
    ‖c₁ - c₂‖ - 2 = 3 / 2 ∧
      (closedBall (peanutRollingCenterPos 1 c₁ c₂) 1 ∩
        closedBall (peanutRollingCenterNeg 1 c₁ c₂) 1).Nonempty := by
  intro c₁ c₂
  have hnorm : ‖c₁ - c₂‖ = 7 / 2 := by
    have hsq : ‖c₁ - c₂‖ ^ 2 = (7 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c₁, c₂]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  obtain ⟨_, hlt⟩ := sqrt_three_bounds
  exact ⟨by linarith,
    (peanut_neck_selfIntersects_unitRadius_iff (by linarith) (by linarith)).mpr (by linarith)⟩

/-- The near-contact cutoff `δ_c = 1 / 5` (`0.2`) lies strictly below both `Real.sqrt 3 - 1` and
`2 * (Real.sqrt 3 - 1)`. -/
theorem nearContactCutoff_lt_thresholds :
    (1 / 5 : ℝ) < Real.sqrt 3 - 1 ∧ (1 / 5 : ℝ) < 2 * (Real.sqrt 3 - 1) := by
  obtain ⟨hgt, _⟩ := sqrt_three_bounds; exact ⟨by linarith, by linarith⟩

/-- Parallelogram-law lower bound on the distance from any admissible third unit disk center `c₃`
(`2 ≤ ‖c₃ - c₁‖` and `2 ≤ ‖c₃ - c₂‖`) to the pair midpoint `midpoint ℝ c₁ c₂` when
`‖c₁ - c₂‖ ≤ 4`. -/
theorem third_unit_disk_center_dist_midpoint_ge {c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 2)}
    (hd_le : ‖c₁ - c₂‖ ≤ 4) (hc₁ : 2 ≤ ‖c₃ - c₁‖) (hc₂ : 2 ≤ ‖c₃ - c₂‖) :
    Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) ≤ ‖c₃ - midpoint ℝ c₁ c₂‖ := by
  have _ := hd_le
  set u := c₃ - midpoint ℝ c₁ c₂
  set v := (2⁻¹ : ℝ) • (c₁ - c₂)
  have huv_add : u + v = c₃ - c₂ := by
    simp only [u, v, midpoint_eq_smul_add]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  have huv_sub : u - v = c₃ - c₁ := by
    simp only [u, v, midpoint_eq_smul_add]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]; ring
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    linear_combination norm_add_sq_real u v + norm_sub_sq_real u v
  have hv_sq : ‖v‖ ^ 2 = (‖c₁ - c₂‖ / 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; ring
  have hu_sq : 4 - (‖c₁ - c₂‖ / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [huv_add, huv_sub, hv_sq] at hpar
    nlinarith [norm_nonneg (c₃ - c₁), norm_nonneg (c₃ - c₂)]
  exact (Real.sqrt_le_left (norm_nonneg u)).mpr hu_sq

/-- Third-body minimal clearance theorem for a near-contact pair of unit disks below the peanut
self-intersection threshold (`2 < ‖c₁ - c₂‖ < 2 + 2 * (Real.sqrt 3 - 1)`): the two pair disks are
disjoint, and for any third unit disk center `c₃` satisfying `2 ≤ ‖c₃ - c₁‖` and `2 ≤ ‖c₃ - c₂‖`,
`ball c₃ 1` is disjoint from `closedBall c₁ 1 ∪ closedBall c₂ 1`, every point of `closedBall c₃ 1`
has strictly positive clearance at least $\sqrt{4 - (\|c_1 - c_2\| / 2)^2} - 1 > 0$ from
`midpoint ℝ c₁ c₂`, and in particular `midpoint ℝ c₁ c₂ ∉ closedBall c₃ 1`. -/
theorem third_unit_disk_clearance_from_midpoint {c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 2)}
    (hd_gt : 2 < ‖c₁ - c₂‖) (hd_lt : ‖c₁ - c₂‖ < 2 + 2 * (Real.sqrt 3 - 1))
    (hc₁ : 2 ≤ ‖c₃ - c₁‖) (hc₂ : 2 ≤ ‖c₃ - c₂‖) :
    Disjoint (closedBall c₁ 1) (closedBall c₂ 1) ∧
    Disjoint (ball c₃ 1) (closedBall c₁ 1 ∪ closedBall c₂ 1) ∧
    0 < Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) - 1 ∧
    (∀ x ∈ closedBall c₃ 1,
      Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) - 1 ≤ ‖x - midpoint ℝ c₁ c₂‖) ∧
    midpoint ℝ c₁ c₂ ∉ closedBall c₃ 1 := by
  have hdisj_ball : ∀ {p q : EuclideanSpace ℝ (Fin 2)}, 2 ≤ ‖p - q‖ →
      Disjoint (ball p 1) (closedBall q 1) := fun {p q} hpq ↦
    disjoint_left.mpr fun x hxp hxq ↦ by
      rw [mem_ball, dist_eq_norm] at hxp; rw [mem_closedBall, dist_eq_norm] at hxq
      have htri := norm_sub_le_norm_sub_add_norm_sub p x q
      rw [norm_sub_rev p x] at htri; linarith
  have hpair_disj : Disjoint (closedBall c₁ 1) (closedBall c₂ 1) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_closedBall, dist_eq_norm] at hx1 hx2
      have htri := norm_sub_le_norm_sub_add_norm_sub c₁ x c₂
      rw [norm_sub_rev c₁ x] at htri; linarith
  have hclear_pos : 0 < Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) - 1 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt_sq : (‖c₁ - c₂‖ / 2) ^ 2 < (Real.sqrt 3) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have hgt1 : 1 < Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hd_le : ‖c₁ - c₂‖ ≤ 4 := by linarith [sqrt_three_bounds.2]
  have hcenter_ge := third_unit_disk_center_dist_midpoint_ge hd_le hc₁ hc₂
  have hclear_ball : ∀ x ∈ closedBall c₃ 1,
      Real.sqrt (4 - (‖c₁ - c₂‖ / 2) ^ 2) - 1 ≤ ‖x - midpoint ℝ c₁ c₂‖ := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    have htri := norm_sub_le_norm_sub_add_norm_sub c₃ x (midpoint ℝ c₁ c₂)
    rw [norm_sub_rev c₃ x] at htri; linarith
  refine ⟨hpair_disj, (hdisj_ball hc₁).union_right (hdisj_ball hc₂), hclear_pos, hclear_ball,
    fun hmem ↦ ?_⟩
  have hge := hclear_ball (midpoint ℝ c₁ c₂) hmem
  rw [sub_self, norm_zero] at hge; linarith


end Papers.arxiv_2606_11273
