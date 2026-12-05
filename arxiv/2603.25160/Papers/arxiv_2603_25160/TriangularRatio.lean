module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masayo Fujimura, Matti Vuorinen, "The
   Ptolemy-Alhazen problem with source at infinity", arXiv:2603.25160,
   https://arxiv.org/abs/2603.25160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Triangular Ratio Metric and Fujimura Quartic

Formalization of Section 2 ("Preliminaries") of Masayo Fujimura and Matti Vuorinen,
*The Ptolemy-Alhazen problem with source at infinity* (`arXiv:2603.25160`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_25160.triangularRatioMetric`: the triangular ratio metric $s_G(z_1, z_2)$
  on planar domains $G \subset \mathbb{C}$, with `triangularRatioMetric_def`,
  `triangularRatioMetric_self`, `triangularRatioMetric_nonneg`, and `triangularRatioMetric_comm`.
* `Papers.arxiv_2603_25160.exists_extremal_triangularRatioMetric_unitDisk`: existence of an
  extremal point $w \in \partial\mathbb{B}^2$ attaining $s_{\mathbb{B}^2}(z_1, z_2)$ on the open
  unit disk.
* `Papers.arxiv_2603_25160.ellipseFocalSum`, `Papers.arxiv_2603_25160.ellipseMajorSemiaxis`,
  `Papers.arxiv_2603_25160.ellipseMinorSemiaxis`,
  `Papers.arxiv_2603_25160.ellipseEccentricity`, and
  `Papers.arxiv_2603_25160.ellipse_eccentricity_eq_triangularRatioMetric`: identification of
  $s_{\mathbb{B}^2}(z_1, z_2)$ with the eccentricity of the maximal inscribed ellipse with foci
  $z_1, z_2$.
* `Papers.arxiv_2603_25160.fujimuraQuartic` and
  `Papers.arxiv_2603_25160.fujimuraQuartic_eval`: Fujimura's fourth-degree polynomial
  $\overline{z_1}\overline{z_2}w^4 - (\overline{z_1} + \overline{z_2})w^3 + (z_1 + z_2)w - z_1 z_2$.
* `Papers.arxiv_2603_25160.extremal_unitDisk_isRoot_fujimuraQuartic` and
  `Papers.arxiv_2603_25160.extremal_unitDisk_isRoot_fujimuraQuartic_of_eq`: any extremal point
  $w \in \partial\mathbb{B}^2$ for $z_1, z_2 \in \mathbb{B}^2$ is a root of Fujimura's quartic.
* `Papers.arxiv_2603_25160.triangularRatioMetric_unitDisk_eq_of_minimizing_root`: formula for
  $s_{\mathbb{B}^2}(z_1, z_2)$ in terms of a minimizing root $w \in \partial\mathbb{B}^2$.

## Source correspondence

All references below are to Section 2 (`lines 202–292`) of
`paInfty20260326.tex`:

* `triangularRatioMetric`: unnumbered display (`lines 211–213`) defining $s_G(z_1, z_2)$.
* `exists_extremal_triangularRatioMetric_unitDisk`: `\eqref{extrpt}` (`lines 214–221`).
* `ellipseFocalSum`, `ellipseMajorSemiaxis`, `ellipseMinorSemiaxis`, `ellipseEccentricity`,
  `ellipse_eccentricity_eq_triangularRatioMetric`: `\ref{excent}` (`lines 230–244`).
* `fujimuraQuartic`, `extremal_unitDisk_isRoot_fujimuraQuartic`: `\ref{thm:Fuji}` and
  `\eqref{eq:equation}` (`lines 264–271`).
* `triangularRatioMetric_unitDisk_eq_of_minimizing_root`: `\ref{cor:sDformula}` (`lines 284–291`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25160

open Complex Metric Polynomial

/-! ### Triangular ratio metric -/

/-- The triangular ratio metric $s_G(z_1, z_2)$ of a planar domain $G \subset \mathbb{C}$,
defined as $\sup_{w \in \partial G} \frac{|z_1 - z_2|}{|z_1 - w| + |w - z_2|}$ when
$\partial G$ is nonempty and $0$ otherwise. -/
noncomputable def triangularRatioMetric (G : Set ℂ) (z₁ z₂ : ℂ) : ℝ := by
  classical
  exact if (frontier G).Nonempty then
    sSup (Set.range fun w : frontier G ↦ ‖z₁ - z₂‖ / (‖z₁ - (w : ℂ)‖ + ‖(w : ℂ) - z₂‖))
  else 0

/-- Unfolding lemma for `triangularRatioMetric` on domains with nonempty frontier. -/
theorem triangularRatioMetric_def {G : Set ℂ} (hG : (frontier G).Nonempty) (z₁ z₂ : ℂ) :
    triangularRatioMetric G z₁ z₂ =
      sSup (Set.range fun w : frontier G ↦ ‖z₁ - z₂‖ / (‖z₁ - (w : ℂ)‖ + ‖(w : ℂ) - z₂‖)) := by
  classical
  simp [triangularRatioMetric, hG]

@[simp] theorem triangularRatioMetric_of_frontier_eq_empty {G : Set ℂ} (hG : frontier G = ∅)
    (z₁ z₂ : ℂ) : triangularRatioMetric G z₁ z₂ = 0 := by
  classical
  simp [triangularRatioMetric, hG]

@[simp] theorem triangularRatioMetric_self (G : Set ℂ) (z : ℂ) :
    triangularRatioMetric G z z = 0 := by
  classical
  by_cases hG : (frontier G).Nonempty
  · rw [triangularRatioMetric_def hG]
    have hrange : (Set.range fun w : frontier G ↦
        ‖z - z‖ / (‖z - (w : ℂ)‖ + ‖(w : ℂ) - z‖)) = {0} := by
      ext x
      simp only [Set.mem_range, sub_self, norm_zero, zero_div, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl
        obtain ⟨w, hw⟩ := hG
        exact ⟨⟨w, hw⟩, rfl⟩
    rw [hrange, csSup_singleton]
  · simp [triangularRatioMetric, hG]

/-- The triangular ratio metric is always nonnegative. -/
theorem triangularRatioMetric_nonneg (G : Set ℂ) (z₁ z₂ : ℂ) :
    0 ≤ triangularRatioMetric G z₁ z₂ := by
  classical
  by_cases hG : (frontier G).Nonempty
  · rw [triangularRatioMetric_def hG]
    apply Real.sSup_nonneg
    rintro _ ⟨w, rfl⟩
    exact div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · simp [triangularRatioMetric, hG]

/-- Symmetry of the triangular ratio metric in its two point arguments. -/
theorem triangularRatioMetric_comm (G : Set ℂ) (z₁ z₂ : ℂ) :
    triangularRatioMetric G z₁ z₂ = triangularRatioMetric G z₂ z₁ := by
  classical
  by_cases hG : (frontier G).Nonempty
  · simp only [triangularRatioMetric_def hG]
    have hrange : (Set.range fun w : frontier G ↦
        ‖z₁ - z₂‖ / (‖z₁ - (w : ℂ)‖ + ‖(w : ℂ) - z₂‖)) =
        (Set.range fun w : frontier G ↦
        ‖z₂ - z₁‖ / (‖z₂ - (w : ℂ)‖ + ‖(w : ℂ) - z₁‖)) := by
      congr 1
      funext w
      rw [norm_sub_rev z₁ z₂, norm_sub_rev z₁ (w : ℂ), norm_sub_rev (w : ℂ) z₂, add_comm]
    rw [hrange]
  · simp [triangularRatioMetric, hG]

private lemma frontier_unitDisk : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := by
  rw [frontier_ball (0 : ℂ) one_ne_zero]

private lemma sphere_unit_nonempty : (sphere (0 : ℂ) 1).Nonempty :=
  ⟨1, by simp⟩

private lemma focalSum_pos_of_mem_unitDisk {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hw : w ∈ sphere (0 : ℂ) 1) :
    0 < ‖z₁ - w‖ + ‖z₂ - w‖ := by
  rw [mem_ball_zero_iff] at hz₁ hz₂
  rw [mem_sphere_zero_iff_norm] at hw
  have h1 : 0 < ‖z₁ - w‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    linarith
  have h2 : 0 < ‖z₂ - w‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    linarith
  linarith

/-- On the open unit disk, any boundary point minimizing the sum of distances to $z_1$ and $z_2$
attains the supremum defining the triangular ratio metric. -/
theorem triangularRatioMetric_unitDisk_eq_of_isMinOn {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hmin : ∀ u ∈ sphere (0 : ℂ) 1, ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖) :
    triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ =
      ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) := by
  have hfront : (frontier (ball (0 : ℂ) 1)).Nonempty := by
    rw [frontier_unitDisk]
    exact sphere_unit_nonempty
  rw [triangularRatioMetric_def hfront]
  have hw_front : w ∈ frontier (ball (0 : ℂ) 1) := by
    rw [frontier_unitDisk]
    exact hw
  have hpos : 0 < ‖z₁ - w‖ + ‖z₂ - w‖ := focalSum_pos_of_mem_unitDisk hz₁ hz₂ hw
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨w, hw_front⟩, by simp [norm_sub_rev]⟩, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have hu_sph : u ∈ sphere (0 : ℂ) 1 := by
    rwa [frontier_unitDisk] at hu
  have hle : ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖u - z₂‖ := by
    rw [norm_sub_rev u z₂]
    exact hmin u hu_sph
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hle

/-- On the open unit disk, there exists a boundary point $w \in \partial\mathbb{B}^2$ minimizing
$|z_1 - w| + |z_2 - w|$ and attaining the supremum in $s_{\mathbb{B}^2}(z_1, z_2)$. -/
theorem exists_extremal_triangularRatioMetric_unitDisk {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    ∃ w ∈ sphere (0 : ℂ) 1,
      (∀ u ∈ sphere (0 : ℂ) 1, ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖) ∧
      triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ =
        ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) := by
  have hcont : Continuous fun u : ℂ ↦ ‖z₁ - u‖ + ‖z₂ - u‖ :=
    (continuous_const.sub continuous_id).norm.add (continuous_const.sub continuous_id).norm
  obtain ⟨w, hw, hmin⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn sphere_unit_nonempty hcont.continuousOn
  rw [isMinOn_iff] at hmin
  exact ⟨w, hw, hmin, triangularRatioMetric_unitDisk_eq_of_isMinOn hz₁ hz₂ hw hmin⟩

/-! ### Ellipse eccentricity -/

/-- The focal sum $c = |z_1 - w| + |z_2 - w|$ of an ellipse with foci $z_1, z_2$ passing
through $w$. -/
@[expose] noncomputable def ellipseFocalSum (z₁ z₂ w : ℂ) : ℝ := ‖z₁ - w‖ + ‖z₂ - w‖

/-- Unfolding lemma for `ellipseFocalSum`. -/
theorem ellipseFocalSum_def (z₁ z₂ w : ℂ) :
    ellipseFocalSum z₁ z₂ w = ‖z₁ - w‖ + ‖z₂ - w‖ := rfl

/-- The major semiaxis length $\lambda = c / 2$ of an ellipse with focal sum $c$. -/
@[expose] noncomputable def ellipseMajorSemiaxis (z₁ z₂ w : ℂ) : ℝ := ellipseFocalSum z₁ z₂ w / 2

/-- Unfolding lemma for `ellipseMajorSemiaxis`. -/
theorem ellipseMajorSemiaxis_def (z₁ z₂ w : ℂ) :
    ellipseMajorSemiaxis z₁ z₂ w = ellipseFocalSum z₁ z₂ w / 2 := rfl

/-- The minor semiaxis length $\sigma = \frac{1}{2}\sqrt{c^2 - |z_1 - z_2|^2}$ of an ellipse
with foci $z_1, z_2$ passing through $w$. -/
@[expose] noncomputable def ellipseMinorSemiaxis (z₁ z₂ w : ℂ) : ℝ :=
  Real.sqrt (ellipseFocalSum z₁ z₂ w ^ 2 - ‖z₁ - z₂‖ ^ 2) / 2

/-- Unfolding lemma for `ellipseMinorSemiaxis`. -/
theorem ellipseMinorSemiaxis_def (z₁ z₂ w : ℂ) :
    ellipseMinorSemiaxis z₁ z₂ w =
      Real.sqrt (ellipseFocalSum z₁ z₂ w ^ 2 - ‖z₁ - z₂‖ ^ 2) / 2 := rfl

/-- The eccentricity $\sqrt{(\lambda^2 - \sigma^2) / \lambda^2}$ of an ellipse with major
semiaxis $\lambda$ and minor semiaxis $\sigma$. -/
@[expose] noncomputable def ellipseEccentricity (lam sig : ℝ) : ℝ :=
  Real.sqrt ((lam ^ 2 - sig ^ 2) / lam ^ 2)

/-- Unfolding lemma for `ellipseEccentricity`. -/
theorem ellipseEccentricity_def (lam sig : ℝ) :
    ellipseEccentricity lam sig = Real.sqrt ((lam ^ 2 - sig ^ 2) / lam ^ 2) := rfl

/-- For distinct foci $z_1, z_2 \in \mathbb{B}^2$ and an extremal boundary point
$w \in \partial\mathbb{B}^2$, the focal sum satisfies $c = |z_1 - z_2| / s_{\mathbb{B}^2}(z_1, z_2)$
and the eccentricity of the maximal inscribed ellipse equals $s_{\mathbb{B}^2}(z_1, z_2)$. -/
theorem ellipse_eccentricity_eq_triangularRatioMetric {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hne : z₁ ≠ z₂) (hw : w ∈ sphere (0 : ℂ) 1)
    (hext : triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ =
      ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖)) :
    ellipseFocalSum z₁ z₂ w =
      ‖z₁ - z₂‖ / triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ ∧
    0 < ellipseMajorSemiaxis z₁ z₂ w ∧
    ellipseEccentricity (ellipseMajorSemiaxis z₁ z₂ w) (ellipseMinorSemiaxis z₁ z₂ w) =
      Real.sqrt (1 - (ellipseMinorSemiaxis z₁ z₂ w / ellipseMajorSemiaxis z₁ z₂ w) ^ 2) ∧
    ellipseEccentricity (ellipseMajorSemiaxis z₁ z₂ w) (ellipseMinorSemiaxis z₁ z₂ w) =
      triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ := by
  set c := ellipseFocalSum z₁ z₂ w
  set d := ‖z₁ - z₂‖
  set lam := ellipseMajorSemiaxis z₁ z₂ w
  set sig := ellipseMinorSemiaxis z₁ z₂ w
  have hc_eq : c = ‖z₁ - w‖ + ‖z₂ - w‖ := rfl
  have hc_pos : 0 < c := focalSum_pos_of_mem_unitDisk hz₁ hz₂ hw
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  have hd_le_c : d ≤ c := by
    have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - w‖ + ‖w - z₂‖ := norm_sub_le_norm_sub_add_norm_sub z₁ w z₂
    rw [norm_sub_rev w z₂] at htri
    exact htri
  have hdisc_nonneg : 0 ≤ c ^ 2 - d ^ 2 := by nlinarith
  have hlam_eq : lam = c / 2 := rfl
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hsig_sq : sig ^ 2 = (c ^ 2 - d ^ 2) / 4 := by
    have hsig_eq : sig = Real.sqrt (c ^ 2 - d ^ 2) / 2 := rfl
    rw [hsig_eq, div_pow, Real.sq_sqrt hdisc_nonneg]
    norm_num
  have h1 : c = d / triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ := by
    rw [hext, ← hc_eq, div_div_cancel₀ hd_pos.ne']
  have h3 : ellipseEccentricity lam sig = Real.sqrt (1 - (sig / lam) ^ 2) := by
    rw [ellipseEccentricity_def]
    congr 1
    field_simp
  have h4 : ellipseEccentricity lam sig = triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ := by
    rw [ellipseEccentricity_def, hext, ← hc_eq]
    have hratio : (lam ^ 2 - sig ^ 2) / lam ^ 2 = (d / c) ^ 2 := by
      rw [hlam_eq, hsig_sq]
      field_simp
      ring
    rw [hratio, Real.sqrt_sq (div_nonneg hd_pos.le hc_pos.le)]
  exact ⟨h1, hlam_pos, h3, h4⟩

/-! ### Fujimura quartic equation -/

/-- Fujimura's fourth-degree polynomial
$\overline{z_1}\overline{z_2}w^4 - (\overline{z_1} + \overline{z_2})w^3 + (z_1 + z_2)w - z_1 z_2$
whose roots on the unit circle include the extremal point for $z_1, z_2 \in \mathbb{B}^2$. -/
@[expose] noncomputable def fujimuraQuartic (z₁ z₂ : ℂ) : Polynomial ℂ :=
  C (star z₁ * star z₂) * X ^ 4 -
    C (star z₁ + star z₂) * X ^ 3 +
    C (z₁ + z₂) * X -
    C (z₁ * z₂)

@[simp] theorem fujimuraQuartic_eval (z₁ z₂ w : ℂ) :
    (fujimuraQuartic z₁ z₂).eval w =
      star z₁ * star z₂ * w ^ 4 - (star z₁ + star z₂) * w ^ 3 +
        (z₁ + z₂) * w - z₁ * z₂ := by
  simp [fujimuraQuartic]

private lemma hasDerivAt_norm_circle_sub {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ ‖z - w * exp ((t : ℂ) * I)‖)
      (((w - z).re * (w * I).re + (w - z).im * (w * I).im) / ‖w - z‖) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ w * exp ((t : ℂ) * I)) (w * I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) ((1 : ℝ) * I) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    have h2 : HasDerivAt (fun t : ℝ ↦ exp ((t : ℂ) * I))
        (exp (((0 : ℝ) : ℂ) * I) * ((1 : ℝ) * I)) 0 :=
      (Complex.hasDerivAt_exp _).comp 0 h1
    simpa using h2.const_mul w
  have hc : HasDerivAt (fun t : ℝ ↦ w * exp ((t : ℂ) * I) - z) (w * I) 0 :=
    hγ.sub_const z
  have hre : HasDerivAt (fun t : ℝ ↦ (w * exp ((t : ℂ) * I) - z).re) (w * I).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have him : HasDerivAt (fun t : ℝ ↦ (w * exp ((t : ℂ) * I) - z).im) (w * I).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  have hnsq : HasDerivAt (fun t : ℝ ↦ normSq (w * exp ((t : ℂ) * I) - z))
      (2 * (w - z).re * (w * I).re + 2 * (w - z).im * (w * I).im) 0 := by
    have hsq := (hre.pow 2).add (him.pow 2)
    have hfun : (fun t : ℝ ↦ normSq (w * exp ((t : ℂ) * I) - z)) =
        (fun t : ℝ ↦ (w * exp ((t : ℂ) * I) - z).re ^ 2 +
          (w * exp ((t : ℂ) * I) - z).im ^ 2) := by
      ext t
      simp [normSq_apply, sq]
    rw [hfun]
    convert hsq using 1
    simp [mul_assoc, mul_left_comm]
  have hwz_ne : w - z ≠ 0 := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_sphere_zero_iff_norm] at hw
    intro h0
    have : w = z := sub_eq_zero.mp h0
    subst this
    linarith
  have hnsq_pos : 0 < normSq (w - z) := normSq_pos.mpr hwz_ne
  have hnsq0 : normSq (w * exp (((0 : ℝ) : ℂ) * I) - z) = normSq (w - z) := by simp
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (normSq (w * exp ((t : ℂ) * I) - z)))
      ((2 * (w - z).re * (w * I).re + 2 * (w - z).im * (w * I).im) /
        (2 * Real.sqrt (normSq (w - z)))) 0 := by
    have hne0 : normSq (w * exp (((0 : ℝ) : ℂ) * I) - z) ≠ 0 := by
      rw [hnsq0]
      exact hnsq_pos.ne'
    simpa [hnsq0] using hnsq.sqrt hne0
  have hfun_norm : (fun t : ℝ ↦ ‖z - w * exp ((t : ℂ) * I)‖) =
      (fun t : ℝ ↦ Real.sqrt (normSq (w * exp ((t : ℂ) * I) - z))) := by
    ext t
    rw [norm_sub_rev, Complex.norm_def]
  rw [hfun_norm]
  convert hsqrt using 1
  rw [← Complex.norm_def]
  field_simp [norm_ne_zero_iff.mpr hwz_ne]

private lemma deriv_term_complex_eq {w z : ℂ} (hw : w * star w = 1) :
    2 * w * (((w - z).re * (w * I).re + (w - z).im * (w * I).im : ℝ) : ℂ) =
      I * (z - star z * w ^ 2) := by
  have hpair : (2 * (((w - z).re * (w * I).re + (w - z).im * (w * I).im : ℝ) : ℂ)) =
      star (w - z) * (w * I) + (w - z) * star (w * I) := by
    apply Complex.ext <;> simp <;> ring
  have hstar_prod : star (w * I) = -(star w * I) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I]
    ring
  calc 2 * w * (((w - z).re * (w * I).re + (w - z).im * (w * I).im : ℝ) : ℂ)
      = w * (2 * (((w - z).re * (w * I).re + (w - z).im * (w * I).im : ℝ) : ℂ)) := by ring
    _ = w * (star (w - z) * (w * I) + (w - z) * star (w * I)) := by rw [hpair]
    _ = w * ((star w - star z) * (w * I) + (w - z) * (-(star w * I))) := by
        rw [star_sub, hstar_prod]
    _ = I * ((w * star w) * z - star z * w ^ 2) := by ring
    _ = I * (z - star z * w ^ 2) := by rw [hw, one_mul]

private lemma fujimuraQuartic_root_of_balanced_gradient {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hbal : (z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) +
      (z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ) = 0) :
    (fujimuraQuartic z₁ z₂).eval w = 0 := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_mul : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
    norm_num
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  have hr₁_pos : 0 < ‖w - z₁‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    linarith
  have hr₂_pos : 0 < ‖w - z₂‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    linarith
  have hsq : (z₁ - star z₁ * w ^ 2) ^ 2 * ((‖w - z₂‖ : ℂ) ^ 2) =
      (z₂ - star z₂ * w ^ 2) ^ 2 * ((‖w - z₁‖ : ℂ) ^ 2) := by
    have hlin : (z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) =
        -((z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ)) := eq_neg_of_add_eq_zero_left hbal
    calc (z₁ - star z₁ * w ^ 2) ^ 2 * ((‖w - z₂‖ : ℂ) ^ 2)
        = ((z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ)) ^ 2 := by ring
      _ = (-((z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ))) ^ 2 := by rw [hlin]
      _ = (z₂ - star z₂ * w ^ 2) ^ 2 * ((‖w - z₁‖ : ℂ) ^ 2) := by ring
  have hnorm_sq (z : ℂ) : w * ((‖w - z‖ : ℂ) ^ 2) = (w - z) * (1 - star z * w) := by
    have h1 : ((‖w - z‖ : ℂ) ^ 2) = (w - z) * star (w - z) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def,
        Complex.mul_conj]
    calc w * ((‖w - z‖ : ℂ) ^ 2)
        = w * ((w - z) * (star w - star z)) := by rw [h1, star_sub]
      _ = (w - z) * (w * star w - star z * w) := by ring
      _ = (w - z) * (1 - star z * w) := by rw [hw_mul]
  have hpoly : (z₁ - star z₁ * w ^ 2) ^ 2 * (w - z₂) * (1 - star z₂ * w) -
      (z₂ - star z₂ * w ^ 2) ^ 2 * (w - z₁) * (1 - star z₁ * w) = 0 := by
    have hmul_w : (z₁ - star z₁ * w ^ 2) ^ 2 * (w * ((‖w - z₂‖ : ℂ) ^ 2)) =
        (z₂ - star z₂ * w ^ 2) ^ 2 * (w * ((‖w - z₁‖ : ℂ) ^ 2)) := by
      calc (z₁ - star z₁ * w ^ 2) ^ 2 * (w * ((‖w - z₂‖ : ℂ) ^ 2))
          = w * ((z₁ - star z₁ * w ^ 2) ^ 2 * ((‖w - z₂‖ : ℂ) ^ 2)) := by ring
        _ = w * ((z₂ - star z₂ * w ^ 2) ^ 2 * ((‖w - z₁‖ : ℂ) ^ 2)) := by rw [hsq]
        _ = (z₂ - star z₂ * w ^ 2) ^ 2 * (w * ((‖w - z₁‖ : ℂ) ^ 2)) := by ring
    rw [hnorm_sq z₂, hnorm_sq z₁] at hmul_w
    linear_combination hmul_w
  set A := -(star z₁ - star z₂) * w ^ 2 + (star z₁ * z₂ - z₁ * star z₂) * w + (z₁ - z₂)
  have hfact : (z₁ - star z₁ * w ^ 2) ^ 2 * (w - z₂) * (1 - star z₂ * w) -
      (z₂ - star z₂ * w ^ 2) ^ 2 * (w - z₁) * (1 - star z₁ * w) =
      A * (fujimuraQuartic z₁ z₂).eval w := by
    rw [fujimuraQuartic_eval]
    dsimp [A]
    ring
  rw [hpoly] at hfact
  rcases mul_eq_zero.mp hfact.symm with hA | hQ
  · have hA_conj : star (w - z₁) * (w - z₂) = (w - z₁) * star (w - z₂) := by
      have hid : star w * A = star (w - z₁) * (w - z₂) - (w - z₁) * star (w - z₂) := by
        dsimp [A]
        calc star w * (-(star z₁ - star z₂) * w ^ 2 +
                (star z₁ * z₂ - z₁ * star z₂) * w + (z₁ - z₂))
            = -(star z₁ - star z₂) * (w * star w) * w +
                (star z₁ * z₂ - z₁ * star z₂) * (w * star w) + (z₁ - z₂) * star w := by ring
          _ = -(star z₁ - star z₂) * 1 * w +
                (star z₁ * z₂ - z₁ * star z₂) * 1 + (z₁ - z₂) * star w := by rw [hw_mul]
          _ = (star w - star z₁) * (w - z₂) - (w - z₁) * (star w - star z₂) := by ring
          _ = star (w - z₁) * (w - z₂) - (w - z₁) * star (w - z₂) := by
              rw [star_sub, star_sub]
      rw [hA, mul_zero] at hid
      exact sub_eq_zero.mp hid.symm
    set u := star (w - z₁) * (w - z₂)
    have hu_real : u = (u.re : ℂ) := by
      apply Complex.ext
      · simp
      · have hstar_u : star u = u := by
          change (starRingEnd ℂ) ((starRingEnd ℂ) (w - z₁) * (w - z₂)) =
            (starRingEnd ℂ) (w - z₁) * (w - z₂)
          rw [map_mul, starRingEnd_self_apply]
          exact hA_conj.symm
        have him_eq : -u.im = u.im := by
          simpa [Complex.star_def] using congrArg Complex.im hstar_u
        simp only [Complex.ofReal_im]
        linarith
    set t : ℝ := u.re / ‖w - z₁‖ ^ 2
    have hv_rel : w - z₂ = (t : ℂ) * (w - z₁) := by
      have h1 : ((‖w - z₁‖ : ℂ) ^ 2) * (w - z₂) = u * (w - z₁) := by
        have hnorm1 : ((‖w - z₁‖ : ℂ) ^ 2) = (w - z₁) * star (w - z₁) := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def,
            Complex.mul_conj]
        calc ((‖w - z₁‖ : ℂ) ^ 2) * (w - z₂)
            = (w - z₁) * (star (w - z₁) * (w - z₂)) := by rw [hnorm1]; ring
          _ = u * (w - z₁) := by dsimp [u]; ring
      have hr1_sq_ne : ((‖w - z₁‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr₁_pos.ne')
      rw [hu_real] at h1
      dsimp [t]
      push_cast
      calc w - z₂ = (((‖w - z₁‖ : ℂ) ^ 2) * (w - z₂)) / ((‖w - z₁‖ : ℂ) ^ 2) := by
            rw [mul_div_cancel_left₀ _ hr1_sq_ne]
        _ = ((u.re : ℂ) * (w - z₁)) / ((‖w - z₁‖ : ℂ) ^ 2) := by rw [h1]
        _ = (u.re : ℂ) / ((‖w - z₁‖ : ℂ) ^ 2) * (w - z₁) := by ring
    have hre_pos (z : ℂ) (hz : ‖z‖ < 1) : 0 < (w * star (w - z)).re := by
      have hid : w * star (w - z) = 1 - w * star z := by
        rw [star_sub, mul_sub, hw_mul]
      rw [hid, Complex.sub_re, Complex.one_re]
      have hle : (w * star z).re ≤ ‖w * star z‖ := Complex.re_le_norm _
      rw [norm_mul, hw_norm, one_mul, Complex.star_def, Complex.norm_conj] at hle
      rw [Complex.star_def]
      linarith
    have ht_pos : 0 < t := by
      have hre2 : (w * star (w - z₂)).re = t * (w * star (w - z₁)).re := by
        rw [hv_rel, star_mul, Complex.star_def, Complex.conj_ofReal]
        have : w * ((starRingEnd ℂ) (w - z₁) * (t : ℂ)) =
            (t : ℂ) * (w * (starRingEnd ℂ) (w - z₁)) := by ring
        rw [this, Complex.re_ofReal_mul]
      have hp1 := hre_pos z₁ hz₁_lt
      have hp2 := hre_pos z₂ hz₂_lt
      rw [hre2] at hp2
      exact (mul_pos_iff_of_pos_right hp1).mp hp2
    have hdiff_rel : z₂ - star z₂ * w ^ 2 = (t : ℂ) * (z₁ - star z₁ * w ^ 2) := by
      have hid (z : ℂ) : z - star z * w ^ 2 = -(w - z) + w ^ 2 * star (w - z) := by
        rw [star_sub]
        calc z - star z * w ^ 2
            = -(w - z) + w * (w * star w) - w ^ 2 * star z := by rw [hw_mul]; ring
          _ = -(w - z) + w ^ 2 * (star w - star z) := by ring
      rw [hid z₂, hid z₁, hv_rel, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hr₂_rel : ‖w - z₂‖ = t * ‖w - z₁‖ := by
      rw [hv_rel, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    rw [hdiff_rel, hr₂_rel, Complex.ofReal_mul] at hbal
    have hzero : (2 * (t : ℂ) * (‖w - z₁‖ : ℂ)) * (z₁ - star z₁ * w ^ 2) = 0 := by
      linear_combination hbal
    have hcoeff_ne : 2 * (t : ℂ) * (‖w - z₁‖ : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr ht_pos.ne'
      · exact Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
    have hz₁_eq : z₁ = star z₁ * w ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoeff_ne)
    have hz₂_eq : z₂ = star z₂ * w ^ 2 := by
      have : z₂ - star z₂ * w ^ 2 = 0 := by
        rw [hdiff_rel, sub_eq_zero.mpr hz₁_eq, mul_zero]
      exact sub_eq_zero.mp this
    rw [fujimuraQuartic_eval]
    calc star z₁ * star z₂ * w ^ 4 - (star z₁ + star z₂) * w ^ 3 +
            (z₁ + z₂) * w - z₁ * z₂
        = star z₁ * star z₂ * w ^ 4 - (star z₁ + star z₂) * w ^ 3 +
            (star z₁ * w ^ 2 + star z₂ * w ^ 2) * w -
            (star z₁ * w ^ 2) * (star z₂ * w ^ 2) := by
          nth_rw 3 [hz₁_eq]
          nth_rw 4 [hz₁_eq]
          nth_rw 3 [hz₂_eq]
          nth_rw 4 [hz₂_eq]
      _ = 0 := by ring
  · exact hQ

/-- Any boundary point $w \in \partial\mathbb{B}^2$ minimizing $|z_1 - w| + |z_2 - w|$ for
$z_1, z_2 \in \mathbb{B}^2$ is a root of Fujimura's quartic polynomial. -/
theorem extremal_unitDisk_isRoot_fujimuraQuartic {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hmin : ∀ u ∈ sphere (0 : ℂ) 1, ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖) :
    (fujimuraQuartic z₁ z₂).eval w = 0 := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_mul : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
    norm_num
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  have hr₁_ne : ‖w - z₁‖ ≠ 0 := by
    rw [ne_eq, norm_eq_zero, sub_eq_zero]
    rintro rfl
    linarith
  have hr₂_ne : ‖w - z₂‖ ≠ 0 := by
    rw [ne_eq, norm_eq_zero, sub_eq_zero]
    rintro rfl
    linarith
  set f : ℝ → ℝ := fun t ↦
    ‖z₁ - w * exp ((t : ℂ) * I)‖ + ‖z₂ - w * exp ((t : ℂ) * I)‖
  set d₁ : ℝ := ((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im) / ‖w - z₁‖
  set d₂ : ℝ := ((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im) / ‖w - z₂‖
  have hf_deriv : HasDerivAt f (d₁ + d₂) 0 :=
    (hasDerivAt_norm_circle_sub hz₁ hw).add (hasDerivAt_norm_circle_sub hz₂ hw)
  have hf_min : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hγ_mem : w * exp ((t : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hw_norm, one_mul,
        Complex.norm_exp_ofReal_mul_I]
    simpa [f] using hmin _ hγ_mem
  have hderiv_zero : d₁ + d₂ = 0 := by
    rw [← hf_deriv.deriv]
    exact hf_min.deriv_eq_zero
  have hderiv_c : ((d₁ + d₂ : ℝ) : ℂ) = 0 := by exact_mod_cast hderiv_zero
  have hbal_I : I * ((z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) +
      (z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ)) = 0 := by
    have hr1c : (‖w - z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_ne
    have hr2c : (‖w - z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂_ne
    have hscaled : 2 * w * (‖w - z₁‖ : ℂ) * (‖w - z₂‖ : ℂ) * ((d₁ + d₂ : ℝ) : ℂ) = 0 := by
      rw [hderiv_c, mul_zero]
    have hsum : ((d₁ + d₂ : ℝ) : ℂ) = (d₁ : ℂ) + (d₂ : ℂ) := Complex.ofReal_add d₁ d₂
    have hd1c : (d₁ : ℂ) =
        (((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im : ℝ) : ℂ) /
          (‖w - z₁‖ : ℂ) := Complex.ofReal_div _ _
    have hd2c : (d₂ : ℂ) =
        (((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im : ℝ) : ℂ) /
          (‖w - z₂‖ : ℂ) := Complex.ofReal_div _ _
    have hexp : 2 * w * (‖w - z₁‖ : ℂ) * (‖w - z₂‖ : ℂ) * ((d₁ + d₂ : ℝ) : ℂ) =
        I * ((z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) +
          (z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ)) := by
      rw [hsum, hd1c, hd2c]
      have ht1 : 2 * w * (‖w - z₁‖ : ℂ) * (‖w - z₂‖ : ℂ) *
          ((((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im : ℝ) : ℂ) /
            (‖w - z₁‖ : ℂ)) =
          (2 * w * (((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im : ℝ) : ℂ)) *
            (‖w - z₂‖ : ℂ) := by
        field_simp
      have ht2 : 2 * w * (‖w - z₁‖ : ℂ) * (‖w - z₂‖ : ℂ) *
          ((((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im : ℝ) : ℂ) /
            (‖w - z₂‖ : ℂ)) =
          (2 * w * (((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im : ℝ) : ℂ)) *
            (‖w - z₁‖ : ℂ) := by
        field_simp
      calc 2 * w * (‖w - z₁‖ : ℂ) * (‖w - z₂‖ : ℂ) *
              ((((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im : ℝ) : ℂ) /
                (‖w - z₁‖ : ℂ) +
               (((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im : ℝ) : ℂ) /
                (‖w - z₂‖ : ℂ))
          = (2 * w * (((w - z₁).re * (w * I).re + (w - z₁).im * (w * I).im : ℝ) : ℂ)) *
              (‖w - z₂‖ : ℂ) +
            (2 * w * (((w - z₂).re * (w * I).re + (w - z₂).im * (w * I).im : ℝ) : ℂ)) *
              (‖w - z₁‖ : ℂ) := by
            rw [mul_add, ht1, ht2]
        _ = (I * (z₁ - star z₁ * w ^ 2)) * (‖w - z₂‖ : ℂ) +
            (I * (z₂ - star z₂ * w ^ 2)) * (‖w - z₁‖ : ℂ) := by
            rw [deriv_term_complex_eq hw_mul, deriv_term_complex_eq hw_mul]
        _ = I * ((z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) +
              (z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ)) := by ring
    rwa [← hexp]
  have hbal : (z₁ - star z₁ * w ^ 2) * (‖w - z₂‖ : ℂ) +
      (z₂ - star z₂ * w ^ 2) * (‖w - z₁‖ : ℂ) = 0 :=
    (mul_eq_zero.mp hbal_I).resolve_left Complex.I_ne_zero
  exact fujimuraQuartic_root_of_balanced_gradient hz₁ hz₂ hw hbal

/-- For distinct $z_1, z_2 \in \mathbb{B}^2$, any boundary point $w \in \partial\mathbb{B}^2$
attaining $s_{\mathbb{B}^2}(z_1, z_2) = |z_1 - z_2| / (|z_1 - w| + |z_2 - w|)$ is a root of
Fujimura's quartic polynomial. -/
theorem extremal_unitDisk_isRoot_fujimuraQuartic_of_eq {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hne : z₁ ≠ z₂) (hw : w ∈ sphere (0 : ℂ) 1)
    (hext : triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ =
      ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖)) :
    (fujimuraQuartic z₁ z₂).eval w = 0 := by
  apply extremal_unitDisk_isRoot_fujimuraQuartic hz₁ hz₂ hw
  intro u hu
  have hfront : (frontier (ball (0 : ℂ) 1)).Nonempty := by
    rw [frontier_unitDisk]
    exact sphere_unit_nonempty
  have hu_front : u ∈ frontier (ball (0 : ℂ) 1) := by
    rw [frontier_unitDisk]
    exact hu
  have hbdd : BddAbove (Set.range fun v : frontier (ball (0 : ℂ) 1) ↦
      ‖z₁ - z₂‖ / (‖z₁ - (v : ℂ)‖ + ‖(v : ℂ) - z₂‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hv_sph : v ∈ sphere (0 : ℂ) 1 := by rwa [frontier_unitDisk] at hv
    have hv_pos : 0 < ‖z₁ - v‖ + ‖v - z₂‖ := by
      rw [norm_sub_rev v z₂]
      exact focalSum_pos_of_mem_unitDisk hz₁ hz₂ hv_sph
    rw [div_le_one hv_pos]
    exact norm_sub_le_norm_sub_add_norm_sub z₁ v z₂
  have hle_sup : ‖z₁ - z₂‖ / (‖z₁ - u‖ + ‖u - z₂‖) ≤
      triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ := by
    rw [triangularRatioMetric_def hfront]
    exact le_csSup hbdd ⟨⟨u, hu_front⟩, rfl⟩
  rw [hext] at hle_sup
  have hd_pos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr hne
  have hw_pos : 0 < ‖z₁ - w‖ + ‖z₂ - w‖ := focalSum_pos_of_mem_unitDisk hz₁ hz₂ hw
  have hu_pos : 0 < ‖z₁ - u‖ + ‖u - z₂‖ := by
    rw [norm_sub_rev u z₂]
    exact focalSum_pos_of_mem_unitDisk hz₁ hz₂ hu
  have hcross : ‖z₁ - z₂‖ * (‖z₁ - w‖ + ‖z₂ - w‖) ≤ ‖z₁ - z₂‖ * (‖z₁ - u‖ + ‖u - z₂‖) := by
    rw [div_le_div_iff₀ hu_pos hw_pos] at hle_sup
    exact hle_sup
  have hle : ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖u - z₂‖ :=
    le_of_mul_le_mul_left hcross hd_pos
  rwa [norm_sub_rev u z₂] at hle

/-- Formula for $s_{\mathbb{B}^2}(z_1, z_2)$ in terms of a minimizing root
$w \in \partial\mathbb{B}^2$ of Fujimura's quartic polynomial. -/
theorem triangularRatioMetric_unitDisk_eq_of_minimizing_root {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hroot : (fujimuraQuartic z₁ z₂).eval w = 0)
    (hmin : ∀ u ∈ sphere (0 : ℂ) 1, ‖z₁ - w‖ + ‖z₂ - w‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖) :
    triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ =
      ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) := by
  calc triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂
      = ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) :=
        triangularRatioMetric_unitDisk_eq_of_isMinOn hz₁ hz₂ hw hmin
    _ = ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) + ‖(fujimuraQuartic z₁ z₂).eval w‖ := by
        simp [hroot]
    _ = ‖z₁ - z₂‖ / (‖z₁ - w‖ + ‖z₂ - w‖) := by
        simp [hroot]

end Papers.arxiv_2603_25160

end
