module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.SmoothConsistency
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Circular Smooth General Helix and Non-Helical Chordal Sample

Formalization of the chordal-sampling remark in Section 5 (`\label{rem:axis-order}`, cf.
`\label{fig:smooth-consistency}`) of `arXiv:2609.00673`: a uniform chordal sample of a smooth
general helix need not itself be an exact discrete general helix.

On circular helices, uniform chord sampling preserves discrete helicity by rotational symmetry.
To witness the remark sharply, we construct the unit-speed logarithmic-spiral conical helix
$$\gamma(s) = \Bigl(\frac{44}{305}\, s \cos\bigl(\tfrac{60}{11}\log s\bigr),\;
  \frac{44}{305}\, s \sin\bigl(\tfrac{60}{11}\log s\bigr),\; \frac{3}{5}\, s\Bigr),
  \quad s \in (0, \infty),$$
prove that it is $C^\infty$, globally unit-speed on $(0, \infty)$, a non-circular smooth general
helix with $\kappa(s) = 48/(11s)$, $\tau(s) = 36/(11s)$, constant Lancret ratio $\kappa/\tau = 4/3$,
and helical direction $e_3 = (0, 0, 1)$, and prove that its 5-point uniform chord sample at step
$h = 1$ starting at $s_0 = 1$ is a Frenet polygonal curve (`IsFrenetPolygonalCurve`) that admits no
helical direction (`¬ IsDiscreteGeneralHelix`).

-/

@[expose] public section

open Set Filter WithLp
open InnerProductGeometry (curveTangent principalNormal curveBinormal frenetCurvature
  frenetTorsion cross3 isRightHandedFrame3_frenetFrame hasDerivAt_curveTangent
  isGeneralizedHelixOn_iff IsGeneralizedHelixOn)
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section SmoothLogarithmicHelix

/-- Unit-speed non-circular logarithmic-spiral conical helix on `(0, ∞)` with
$\kappa(s) = 48/(11 s)$ and $\tau(s) = 36/(11 s)$ (so $\kappa / \tau = 4 / 3$). -/
noncomputable def noncircularSmoothHelix (s : ℝ) : ℝ³ :=
  toLp 2 ![44 / 305 * s * Real.cos (60 / 11 * Real.log s),
    44 / 305 * s * Real.sin (60 / 11 * Real.log s), 3 / 5 * s]

/-- Definitional unfolding of `noncircularSmoothHelix`. -/
lemma noncircularSmoothHelix_def (s : ℝ) :
    noncircularSmoothHelix s =
      toLp 2 ![44 / 305 * s * Real.cos (60 / 11 * Real.log s),
        44 / 305 * s * Real.sin (60 / 11 * Real.log s), 3 / 5 * s] := rfl

/-- First coordinate of `noncircularSmoothHelix`. -/
@[simp, grind =]
lemma noncircularSmoothHelix_apply_zero (s : ℝ) :
    (noncircularSmoothHelix s).ofLp 0 = 44 / 305 * s * Real.cos (60 / 11 * Real.log s) := rfl

/-- Second coordinate of `noncircularSmoothHelix`. -/
@[simp, grind =]
lemma noncircularSmoothHelix_apply_one (s : ℝ) :
    (noncircularSmoothHelix s).ofLp 1 = 44 / 305 * s * Real.sin (60 / 11 * Real.log s) := rfl

/-- Third coordinate of `noncircularSmoothHelix`. -/
@[simp, grind =]
lemma noncircularSmoothHelix_apply_two (s : ℝ) :
    (noncircularSmoothHelix s).ofLp 2 = 3 / 5 * s := rfl

private lemma inner_toLp_fin3_eq (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_fin3_eq (a b c : ℝ) :
    ‖(toLp 2 ![a, b, c] : ℝ³)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_fin3_eq]; ring

private lemma cross3_toLp_fin3_eq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    cross3 (toLp 2 ![x₁, y₁, z₁]) (toLp 2 ![x₂, y₂, z₂]) =
      toLp 2 ![y₁ * z₂ - z₁ * y₂, z₁ * x₂ - x₁ * z₂, x₁ * y₂ - y₁ * x₂] := by
  ext k; fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
    InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

/-- `noncircularSmoothHelix` is smooth ($C^\infty$) on `(0, ∞)`. -/
theorem contDiffOn_noncircularSmoothHelix {n : WithTop ℕ∞} :
    ContDiffOn ℝ n noncircularSmoothHelix (Ioi 0) := by
  have hlog : ContDiffOn ℝ n (fun s : ℝ ↦ 60 / 11 * Real.log s) (Ioi 0) :=
    contDiffOn_const.mul (Real.contDiffOn_log.mono fun s hs ↦ ne_of_gt hs)
  refine contDiffOn_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact (contDiffOn_const.mul contDiffOn_id).mul (Real.contDiff_cos.comp_contDiffOn hlog)
  · exact (contDiffOn_const.mul contDiffOn_id).mul (Real.contDiff_sin.comp_contDiffOn hlog)
  · exact contDiffOn_const.mul contDiffOn_id

private noncomputable def helixP1 (s : ℝ) : ℝ :=
  -Real.sin (60 / 11 * Real.log s) - 60 / 11 * Real.cos (60 / 11 * Real.log s)

private noncomputable def helixP2 (s : ℝ) : ℝ :=
  Real.cos (60 / 11 * Real.log s) - 60 / 11 * Real.sin (60 / 11 * Real.log s)

private lemma hasDerivAt_helix_angle {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t ↦ 60 / 11 * Real.log t) (60 / 11 * s⁻¹) s :=
  (Real.hasDerivAt_log hs).const_mul (60 / 11)

private lemma hasDerivAt_helixP1 {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt helixP1 (-(60 / 11 * s⁻¹) * helixP2 s) s := by
  have hθ := hasDerivAt_helix_angle hs
  have hs1 := (Real.hasDerivAt_sin _).comp s hθ
  have hc1 := (Real.hasDerivAt_cos _).comp s hθ
  refine (hs1.neg.sub (hc1.const_mul (60 / 11))).congr_deriv ?_
  dsimp only [Function.comp_def, helixP2]; ring

private lemma hasDerivAt_helixP2 {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt helixP2 ((60 / 11 * s⁻¹) * helixP1 s) s := by
  have hθ := hasDerivAt_helix_angle hs
  have hc1 := (Real.hasDerivAt_cos _).comp s hθ
  have hs1 := (Real.hasDerivAt_sin _).comp s hθ
  refine (hc1.sub (hs1.const_mul (60 / 11))).congr_deriv ?_
  dsimp only [Function.comp_def, helixP1]; ring

private lemma hasDerivAt_noncircularSmoothHelix_eq {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt noncircularSmoothHelix
      (toLp 2 ![44 / 305 * helixP2 s, -(44 / 305) * helixP1 s, 3 / 5]) s := by
  have hθ := hasDerivAt_helix_angle hs
  have h0 : HasDerivAt (fun t ↦ 44 / 305 * t * Real.cos (60 / 11 * Real.log t))
      (44 / 305 * helixP2 s) s := by
    refine (((hasDerivAt_id' s).const_mul (44 / 305)).mul
      ((Real.hasDerivAt_cos _).comp s hθ)).congr_deriv ?_
    dsimp only [Function.comp_def, helixP2]; field_simp [hs]; ring
  have h1 : HasDerivAt (fun t ↦ 44 / 305 * t * Real.sin (60 / 11 * Real.log t))
      (-(44 / 305) * helixP1 s) s := by
    refine (((hasDerivAt_id' s).const_mul (44 / 305)).mul
      ((Real.hasDerivAt_sin _).comp s hθ)).congr_deriv ?_
    dsimp only [Function.comp_def, helixP1]; field_simp [hs]; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 / 5 * t) (3 / 5) s := by
    simpa using (hasDerivAt_id' s).const_mul (3 / 5 : ℝ)
  exact (hasDerivAt_vec3 h0 h1 h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma deriv_noncircularSmoothHelix {s : ℝ} (hs : s ≠ 0) :
    deriv noncircularSmoothHelix s =
      toLp 2 ![44 / 305 * helixP2 s, -(44 / 305) * helixP1 s, 3 / 5] :=
  (hasDerivAt_noncircularSmoothHelix_eq hs).deriv

private lemma deriv_noncircularSmoothHelix_eventuallyEq {s : ℝ} (hs : s ∈ Ioi 0) :
    deriv noncircularSmoothHelix =ᶠ[nhds s]
      fun t ↦ toLp 2 ![44 / 305 * helixP2 t, -(44 / 305) * helixP1 t, 3 / 5] := by
  filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
  exact deriv_noncircularSmoothHelix ht.ne'

private lemma hasDerivAt_deriv_noncircularSmoothHelix {s : ℝ} (hs : s ∈ Ioi 0) :
    HasDerivAt (deriv noncircularSmoothHelix)
      (toLp 2 ![48 / (61 * s) * helixP1 s, 48 / (61 * s) * helixP2 s, 0]) s := by
  have hne : s ≠ 0 := hs.ne'
  have h0 : HasDerivAt (fun t ↦ 44 / 305 * helixP2 t) (48 / (61 * s) * helixP1 s) s := by
    refine ((hasDerivAt_helixP2 hne).const_mul (44 / 305)).congr_deriv ?_; field_simp [hne]; ring
  have h1 : HasDerivAt (fun t ↦ -(44 / 305) * helixP1 t) (48 / (61 * s) * helixP2 s) s := by
    refine ((hasDerivAt_helixP1 hne).const_mul (-(44 / 305))).congr_deriv ?_
    field_simp [hne]; ring
  have h2 : HasDerivAt (fun _ : ℝ ↦ (3 / 5 : ℝ)) 0 s := hasDerivAt_const s (3 / 5)
  exact (hasDerivAt_vec3 h0 h1 h2).congr_of_eventuallyEq
    (deriv_noncircularSmoothHelix_eventuallyEq hs)

private lemma deriv_deriv_noncircularSmoothHelix {s : ℝ} (hs : s ∈ Ioi 0) :
    deriv (deriv noncircularSmoothHelix) s =
      toLp 2 ![48 / (61 * s) * helixP1 s, 48 / (61 * s) * helixP2 s, 0] :=
  (hasDerivAt_deriv_noncircularSmoothHelix hs).deriv

private lemma deriv3_noncircularSmoothHelix {s : ℝ} (hs : s ∈ Ioi 0) :
    deriv (deriv (deriv noncircularSmoothHelix)) s =
      toLp 2 ![-(48 / (61 * s ^ 2)) * helixP1 s - 2880 / (671 * s ^ 2) * helixP2 s,
        -(48 / (61 * s ^ 2)) * helixP2 s + 2880 / (671 * s ^ 2) * helixP1 s, 0] := by
  have hev : deriv (deriv noncircularSmoothHelix) =ᶠ[nhds s]
      fun t ↦ toLp 2 ![48 / (61 * t) * helixP1 t, 48 / (61 * t) * helixP2 t, 0] := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact deriv_deriv_noncircularSmoothHelix ht
  have hne : s ≠ 0 := hs.ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ 48 / (61 * t)) (-(48 / (61 * s ^ 2))) s := by
    refine (((hasDerivAt_inv hne).const_mul (48 / 61 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    dsimp only; ring
  have h0 : HasDerivAt (fun t ↦ 48 / (61 * t) * helixP1 t)
      (-(48 / (61 * s ^ 2)) * helixP1 s - 2880 / (671 * s ^ 2) * helixP2 s) s := by
    refine (hinv.mul (hasDerivAt_helixP1 hne)).congr_deriv ?_; field_simp [hne]; ring
  have h1 : HasDerivAt (fun t ↦ 48 / (61 * t) * helixP2 t)
      (-(48 / (61 * s ^ 2)) * helixP2 s + 2880 / (671 * s ^ 2) * helixP1 s) s := by
    refine (hinv.mul (hasDerivAt_helixP2 hne)).congr_deriv ?_; field_simp [hne]; ring
  have h2 := hasDerivAt_const s (0 : ℝ)
  exact ((hasDerivAt_vec3 h0 h1 h2).congr_of_eventuallyEq hev).deriv

private lemma helixP_sq_sum (s : ℝ) :
    helixP1 s ^ 2 + helixP2 s ^ 2 = (61 / 11) ^ 2 := by
  dsimp only [helixP1, helixP2]
  linear_combination (3721 / 121 : ℝ) * Real.sin_sq_add_cos_sq (60 / 11 * Real.log s)

/-- `noncircularSmoothHelix` has unit speed on `(0, ∞)`. -/
theorem norm_deriv_noncircularSmoothHelix {s : ℝ} (hs : s ∈ Ioi 0) :
    ‖deriv noncircularSmoothHelix s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [deriv_noncircularSmoothHelix hs.ne', norm_sq_toLp_fin3_eq, one_pow]
  linear_combination (1936 / 93025 : ℝ) * helixP_sq_sum s

/-- `noncircularSmoothHelix` makes constant angle $\arccos(3/5)$ with $e_3 = (0, 0, 1)$, hence is
a smooth general helix on `(0, ∞)`. -/
theorem isGeneralizedHelixOn_noncircularSmoothHelix :
    IsGeneralizedHelixOn noncircularSmoothHelix (Ioi 0) ∧
      ∀ s ∈ Ioi 0, ⟪curveTangent noncircularSmoothHelix s, toLp 2 ![0, 0, 1]⟫ = 3 / 5 := by
  have he3 : ‖(toLp 2 ![0, 0, (1 : ℝ)] : ℝ³)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_toLp_fin3_eq]; norm_num
  have hc : ∀ s ∈ Ioi 0, ⟪curveTangent noncircularSmoothHelix s, toLp 2 ![0, 0, 1]⟫ = 3 / 5 := by
    intro s hs
    rw [InnerProductGeometry.curveTangent_def, norm_deriv_noncircularSmoothHelix hs, inv_one,
      one_smul, deriv_noncircularSmoothHelix hs.ne', inner_toLp_fin3_eq]
    ring
  exact ⟨isGeneralizedHelixOn_iff.mpr ⟨toLp 2 ![0, 0, 1], he3, 3 / 5, hc⟩, hc⟩

/-- Exact curvature $\kappa(s) = 48/(11s)$ and torsion $\tau(s) = 36/(11s)$ of
`noncircularSmoothHelix` on `(0, ∞)`, showing non-circularity with constant ratio
$\kappa/\tau = 4/3$. -/
theorem frenetCurvature_and_torsion_noncircularSmoothHelix {s : ℝ} (hs : s ∈ Ioi 0) :
    frenetCurvature noncircularSmoothHelix s = 48 / (11 * s) ∧
      frenetTorsion noncircularSmoothHelix s = 36 / (11 * s) ∧
      frenetCurvature noncircularSmoothHelix s /
        frenetTorsion noncircularSmoothHelix s = 4 / 3 := by
  have hspos : 0 < s := hs
  have hγ3 : ContDiffAt ℝ 3 noncircularSmoothHelix s :=
    (contDiffOn_noncircularSmoothHelix (n := 3)).contDiffAt (isOpen_Ioi.mem_nhds hs)
  have hunit_ev : ∀ᶠ t in nhds s, ‖deriv noncircularSmoothHelix t‖ = 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact norm_deriv_noncircularSmoothHelix ht
  have hκ : frenetCurvature noncircularSmoothHelix s = 48 / (11 * s) := by
    rw [InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ3.of_le (by norm_num)) hunit_ev,
      deriv_deriv_noncircularSmoothHelix hs]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_toLp_fin3_eq]
    linear_combination (2304 / (3721 * s ^ 2) : ℝ) * helixP_sq_sum s
  have hκ_pos : 0 < frenetCurvature noncircularSmoothHelix s := by rw [hκ]; positivity
  obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp hκ_pos
  have hW : cross3 (deriv noncircularSmoothHelix s) (deriv (deriv noncircularSmoothHelix) s) =
      toLp 2 ![-(144 / (305 * s)) * helixP2 s,
        144 / (305 * s) * helixP1 s,
        (44 * 48 / (305 * 61 * s)) * (helixP1 s ^ 2 + helixP2 s ^ 2)] := by
    rw [deriv_noncircularSmoothHelix hs.ne', deriv_deriv_noncircularSmoothHelix hs,
      cross3_toLp_fin3_eq]
    congr 1; funext k; fin_cases k <;> simp <;> ring
  have hW_norm_sq : ‖cross3 (deriv noncircularSmoothHelix s)
      (deriv (deriv noncircularSmoothHelix) s)‖ ^ 2 = (48 / (11 * s)) ^ 2 := by
    rw [InnerProductGeometry.cross3_def,
      InnerProductGeometry.norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel,
      norm_deriv_noncircularSmoothHelix hs, one_mul,
      InnerProductGeometry.curveNormalAccel_of_unitSpeed (hγ3.of_le (by norm_num)) hunit_ev,
      ← InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ3.of_le (by norm_num)) hunit_ev, hκ]
  have hτ : frenetTorsion noncircularSmoothHelix s = 36 / (11 * s) := by
    rw [InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div hγ3 hreg hacc,
      ← InnerProductGeometry.cross3_def, hW_norm_sq, hW, deriv3_noncircularSmoothHelix hs,
      inner_toLp_fin3_eq]
    have hnum : (-(144 / (305 * s)) * helixP2 s) *
          (-(48 / (61 * s ^ 2)) * helixP1 s - 2880 / (671 * s ^ 2) * helixP2 s) +
        (144 / (305 * s) * helixP1 s) *
          (-(48 / (61 * s ^ 2)) * helixP2 s + 2880 / (671 * s ^ 2) * helixP1 s) +
        (44 * 48 / (305 * 61 * s) * (helixP1 s ^ 2 + helixP2 s ^ 2)) * 0 =
        36 / (11 * s) * (48 / (11 * s)) ^ 2 := by
      have hp := helixP_sq_sum s
      have hfactor : (-(144 / (305 * s)) * helixP2 s) *
            (-(48 / (61 * s ^ 2)) * helixP1 s - 2880 / (671 * s ^ 2) * helixP2 s) +
          (144 / (305 * s) * helixP1 s) *
            (-(48 / (61 * s ^ 2)) * helixP2 s + 2880 / (671 * s ^ 2) * helixP1 s) +
          (44 * 48 / (305 * 61 * s) * (helixP1 s ^ 2 + helixP2 s ^ 2)) * 0 =
          82944 / (3721 * 11 * s ^ 3) * (helixP1 s ^ 2 + helixP2 s ^ 2) := by
        ring
      rw [hfactor, hp]; ring
    rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 (by positivity))]
  refine ⟨hκ, hτ, ?_⟩
  rw [hκ, hτ]; field_simp [hspos.ne']; norm_num

end SmoothLogarithmicHelix

section ChordSampleCounterexample

/-- Uniform 5-point chord sample `uniformSamplePolygon noncircularSmoothHelix 1 1 4`. -/
noncomputable def noncircularHelixChordSample : Fin 5 → ℝ³ :=
  uniformSamplePolygon noncircularSmoothHelix 1 1 4

private noncomputable def cRat : Fin 5 → ℝ :=
  ![1, -0.80255, 0.95773, 0.28821, -0.79847]

private noncomputable def sRat : Fin 5 → ℝ :=
  ![0, -0.59655, -0.28666, 0.95726, 0.60201]

private noncomputable def pRat (k : Fin 5) : ℝ³ :=
  toLp 2 ![44 / 305 * ((k.1 : ℝ) + 1) * cRat k,
    44 / 305 * ((k.1 : ℝ) + 1) * sRat k, 3 / 5 * ((k.1 : ℝ) + 1)]

private noncomputable def eRat (i : Fin 4) : ℝ³ :=
  pRat i.succ - pRat i.castSucc

private noncomputable def lRat : Fin 4 → ℝ :=
  ![0.7286, 0.883, 0.93764, 0.96172]

private noncomputable def tRat (i : Fin 4) : ℝ³ :=
  (lRat i)⁻¹ • eRat i

private lemma triple_inner_eq_zero_of_orthogonal {a b c U : ℝ³} (hU : U ≠ 0)
    (ha : ⟪a, U⟫ = 0) (hb : ⟪b, U⟫ = 0) (hc : ⟪c, U⟫ = 0) :
    ⟪cross3 a b, c⟫ = 0 := by
  have hid : ⟪cross3 a b, c⟫ • U =
      ⟪a, U⟫ • cross3 b c + ⟪b, U⟫ • cross3 c a + ⟪c, U⟫ • cross3 a b := by
    ext k; fin_cases k
    · change ⟪cross3 a b, c⟫ * U.ofLp 0 =
        ⟪a, U⟫ * (cross3 b c).ofLp 0 + ⟪b, U⟫ * (cross3 c a).ofLp 0 + ⟪c, U⟫ * (cross3 a b).ofLp 0
      simp only [InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
        InnerProductGeometry.cross3_apply_two, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three]; ring
    · change ⟪cross3 a b, c⟫ * U.ofLp 1 =
        ⟪a, U⟫ * (cross3 b c).ofLp 1 + ⟪b, U⟫ * (cross3 c a).ofLp 1 + ⟪c, U⟫ * (cross3 a b).ofLp 1
      simp only [InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
        InnerProductGeometry.cross3_apply_two, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three]; ring
    · change ⟪cross3 a b, c⟫ * U.ofLp 2 =
        ⟪a, U⟫ * (cross3 b c).ofLp 2 + ⟪b, U⟫ * (cross3 c a).ofLp 2 + ⟪c, U⟫ * (cross3 a b).ofLp 2
      simp only [InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
        InnerProductGeometry.cross3_apply_two, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three]; ring
  rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hid
  exact (smul_eq_zero.mp hid).resolve_right hU

private lemma norm_cross3_le (u v : ℝ³) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [InnerProductGeometry.norm_cross3_sq, mul_pow]
  linarith only [sq_nonneg ⟪u, v⟫]

private lemma abs_cos_sub_poly_le {r r₀ δ : ℝ} (hδ : |r - r₀| ≤ δ) (hr₀ : |r₀| ≤ 1) :
    |Real.cos r - (1 - r₀ ^ 2 / 2)| ≤ δ + |r₀| ^ 4 * (5 / 96) := by
  calc |Real.cos r - (1 - r₀ ^ 2 / 2)|
      = |(Real.cos r - Real.cos r₀) + (Real.cos r₀ - (1 - r₀ ^ 2 / 2))| := by ring_nf
    _ ≤ |Real.cos r - Real.cos r₀| + |Real.cos r₀ - (1 - r₀ ^ 2 / 2)| := abs_add_le _ _
    _ ≤ δ + |r₀| ^ 4 * (5 / 96) :=
        add_le_add ((Real.abs_cos_sub_cos_le r r₀).trans hδ) (Real.cos_bound hr₀)

private lemma abs_sin_sub_poly_le {r r₀ δ : ℝ} (hδ : |r - r₀| ≤ δ) (hr₀ : |r₀| ≤ 1) :
    |Real.sin r - (r₀ - r₀ ^ 3 / 6)| ≤ δ + |r₀| ^ 5 / 100 := by
  calc |Real.sin r - (r₀ - r₀ ^ 3 / 6)|
      = |(Real.sin r - Real.sin r₀) + (Real.sin r₀ - (r₀ - r₀ ^ 3 / 6))| := by ring_nf
    _ ≤ |Real.sin r - Real.sin r₀| + |Real.sin r₀ - (r₀ - r₀ ^ 3 / 6)| := abs_add_le _ _
    _ ≤ δ + |r₀| ^ 5 / 100 :=
        add_le_add ((Real.abs_sin_sub_sin_le r r₀).trans hδ) (Real.sin_bound hr₀)

private lemma abs_sqrt2_sub : |√(2 : ℝ) - 1.414213562| < 1e-8 := by
  have hlo : 1.414213562 - 1e-8 < √(2 : ℝ) := by
    refine (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hhi : √(2 : ℝ) < 1.414213562 + 1e-8 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [abs_lt]; constructor <;> linarith

private lemma helix_trig_approx (k : Fin 5) :
    |Real.cos (60 / 11 * Real.log ((k.1 : ℝ) + 1)) - cRat k| ≤ 5e-4 ∧
      |Real.sin (60 / 11 * Real.log ((k.1 : ℝ) + 1)) - sRat k| ≤ 5e-4 := by
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9
  have hl5_hi := Real.log_five_lt_d9
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hs2 := abs_sqrt2_sub
  have hc4 : Real.cos (π / 4) = √2 / 2 := Real.cos_pi_div_four
  have hs4 : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
  fin_cases k
  · norm_num [cRat, sRat]
  · set r := 60 / 11 * Real.log 2 - (π + π / 4)
    have hθ : 60 / 11 * Real.log (((1 : ℕ) : ℝ) + 1) = r + π / 4 + π := by norm_num [r]; ring
    have hr : |r - (-0.14619)| ≤ 1e-5 := by
      rw [abs_le]; constructor <;> [dsimp [r]; dsimp [r]] <;> linarith
    have hcr := abs_cos_sub_poly_le hr (by norm_num : |(-0.14619 : ℝ)| ≤ 1)
    have hsr := abs_sin_sub_poly_le hr (by norm_num : |(-0.14619 : ℝ)| ≤ 1)
    norm_num at hcr hsr
    have hcos : Real.cos (60 / 11 * Real.log (((1 : ℕ) : ℝ) + 1)) =
        -(√2 / 2 * (Real.cos r - Real.sin r)) := by
      rw [hθ, Real.cos_add_pi, Real.cos_add, hc4, hs4]; ring
    have hsin : Real.sin (60 / 11 * Real.log (((1 : ℕ) : ℝ) + 1)) =
        -(√2 / 2 * (Real.cos r + Real.sin r)) := by
      rw [hθ, Real.sin_add_pi, Real.sin_add, hc4, hs4]; ring
    change |Real.cos (60 / 11 * Real.log (((1 : ℕ) : ℝ) + 1)) - (-0.80255)| ≤ 5e-4 ∧
      |Real.sin (60 / 11 * Real.log (((1 : ℕ) : ℝ) + 1)) - (-0.59655)| ≤ 5e-4
    rw [hcos, hsin]
    rw [abs_le] at hcr hsr; rw [abs_lt] at hs2
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  · set r := 60 / 11 * Real.log 3 - 2 * π
    have hθ : 60 / 11 * Real.log (((2 : ℕ) : ℝ) + 1) = r + 2 * π := by norm_num [r]
    have hr : |r - (-0.290754)| ≤ 1e-5 := by
      rw [abs_le]; constructor <;> [dsimp [r]; dsimp [r]] <;> linarith
    have hcr := abs_cos_sub_poly_le hr (by norm_num : |(-0.290754 : ℝ)| ≤ 1)
    have hsr := abs_sin_sub_poly_le hr (by norm_num : |(-0.290754 : ℝ)| ≤ 1)
    norm_num at hcr hsr
    change |Real.cos (60 / 11 * Real.log (((2 : ℕ) : ℝ) + 1)) - 0.95773| ≤ 5e-4 ∧
      |Real.sin (60 / 11 * Real.log (((2 : ℕ) : ℝ) + 1)) - (-0.28666)| ≤ 5e-4
    rw [hθ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [abs_le] at hcr hsr; constructor <;> rw [abs_le] <;> constructor <;> linarith
  · set r := 60 / 11 * Real.log 4 - (2 * π + π / 2)
    have hθ : 60 / 11 * Real.log (((3 : ℕ) : ℝ) + 1) = (r + π / 2) + 2 * π := by
      norm_num [r]; ring
    have hl4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
    have hr : |r - (-0.292376)| ≤ 1e-5 := by
      dsimp [r]; rw [hl4, abs_le]; constructor <;> linarith
    have hcr := abs_cos_sub_poly_le hr (by norm_num : |(-0.292376 : ℝ)| ≤ 1)
    have hsr := abs_sin_sub_poly_le hr (by norm_num : |(-0.292376 : ℝ)| ≤ 1)
    norm_num at hcr hsr
    have hcos : Real.cos (60 / 11 * Real.log (((3 : ℕ) : ℝ) + 1)) = -Real.sin r := by
      rw [hθ, Real.cos_add_two_pi, Real.cos_add_pi_div_two]
    have hsin : Real.sin (60 / 11 * Real.log (((3 : ℕ) : ℝ) + 1)) = Real.cos r := by
      rw [hθ, Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    change |Real.cos (60 / 11 * Real.log (((3 : ℕ) : ℝ) + 1)) - 0.28821| ≤ 5e-4 ∧
      |Real.sin (60 / 11 * Real.log (((3 : ℕ) : ℝ) + 1)) - 0.95726| ≤ 5e-4
    rw [hcos, hsin]
    rw [abs_le] at hcr hsr; constructor <;> rw [abs_le] <;> constructor <;> linarith
  · set r := 60 / 11 * Real.log 5 - (2 * π + (π - π / 4))
    have hθ : 60 / 11 * Real.log (((4 : ℕ) : ℝ) + 1) = (r + (π - π / 4)) + 2 * π := by
      norm_num [r]; ring
    have hr : |r - 0.139372| ≤ 1e-5 := by
      rw [abs_le]; constructor <;> [dsimp [r]; dsimp [r]] <;> linarith
    have hcr := abs_cos_sub_poly_le hr (by norm_num : |(0.139372 : ℝ)| ≤ 1)
    have hsr := abs_sin_sub_poly_le hr (by norm_num : |(0.139372 : ℝ)| ≤ 1)
    norm_num at hcr hsr
    have hcos : Real.cos (60 / 11 * Real.log (((4 : ℕ) : ℝ) + 1)) =
        -(√2 / 2 * (Real.cos r + Real.sin r)) := by
      rw [hθ, Real.cos_add_two_pi, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, hc4, hs4]; ring
    have hsin : Real.sin (60 / 11 * Real.log (((4 : ℕ) : ℝ) + 1)) =
        √2 / 2 * (Real.cos r - Real.sin r) := by
      rw [hθ, Real.sin_add_two_pi, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub, hc4, hs4]; ring
    change |Real.cos (60 / 11 * Real.log (((4 : ℕ) : ℝ) + 1)) - (-0.79847)| ≤ 5e-4 ∧
      |Real.sin (60 / 11 * Real.log (((4 : ℕ) : ℝ) + 1)) - 0.60201| ≤ 5e-4
    rw [hcos, hsin]
    rw [abs_le] at hcr hsr; rw [abs_lt] at hs2
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith

private lemma norm_sub_pRat_le (k : Fin 5) :
    ‖noncircularHelixChordSample k - pRat k‖ ≤ 44 / 305 * ((k.1 : ℝ) + 1) * 1e-3 := by
  have htrig := helix_trig_approx k
  have hk0 : (0 : ℝ) ≤ 44 / 305 * ((k.1 : ℝ) + 1) := by positivity
  have hP : noncircularHelixChordSample k = noncircularSmoothHelix ((k.1 : ℝ) + 1) := by
    simp only [noncircularHelixChordSample, uniformSamplePolygon_apply, mul_one, add_comm]
  rw [hP]
  have hdx : |(noncircularSmoothHelix ((k.1 : ℝ) + 1)).ofLp 0 - (pRat k).ofLp 0| ≤
      44 / 305 * ((k.1 : ℝ) + 1) * 5e-4 := by
    simp only [noncircularSmoothHelix_apply_zero, pRat, ofLp_toLp, Matrix.cons_val_zero,
      ← mul_sub, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left htrig.1 hk0
  have hdy : |(noncircularSmoothHelix ((k.1 : ℝ) + 1)).ofLp 1 - (pRat k).ofLp 1| ≤
      44 / 305 * ((k.1 : ℝ) + 1) * 5e-4 := by
    simp only [noncircularSmoothHelix_apply_one, pRat, ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_zero, ← mul_sub, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left htrig.2 hk0
  have hx2 : (44 / 305 * ((k.1 : ℝ) + 1) * Real.cos (60 / 11 * Real.log ((k.1 : ℝ) + 1)) -
      44 / 305 * ((k.1 : ℝ) + 1) * cRat k) ^ 2 ≤ (44 / 305 * ((k.1 : ℝ) + 1) * 5e-4) ^ 2 := by
    simpa only [noncircularSmoothHelix_apply_zero, pRat, ofLp_toLp, Matrix.cons_val_zero, sq_abs]
      using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdx
  have hy2 : (44 / 305 * ((k.1 : ℝ) + 1) * Real.sin (60 / 11 * Real.log ((k.1 : ℝ) + 1)) -
      44 / 305 * ((k.1 : ℝ) + 1) * sRat k) ^ 2 ≤ (44 / 305 * ((k.1 : ℝ) + 1) * 5e-4) ^ 2 := by
    simpa only [noncircularSmoothHelix_apply_one, pRat, ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_zero, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdy
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, noncircularSmoothHelix_apply_zero, noncircularSmoothHelix_apply_one,
    noncircularSmoothHelix_apply_two, pRat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  calc (44 / 305 * ((k.1 : ℝ) + 1) * Real.cos (60 / 11 * Real.log ((k.1 : ℝ) + 1)) -
          44 / 305 * ((k.1 : ℝ) + 1) * cRat k) ^ 2 +
        (44 / 305 * ((k.1 : ℝ) + 1) * Real.sin (60 / 11 * Real.log ((k.1 : ℝ) + 1)) -
          44 / 305 * ((k.1 : ℝ) + 1) * sRat k) ^ 2
      ≤ (44 / 305 * ((k.1 : ℝ) + 1) * 5e-4) ^ 2 + (44 / 305 * ((k.1 : ℝ) + 1) * 5e-4) ^ 2 :=
        add_le_add hx2 hy2
    _ = (44 / 305 * ((k.1 : ℝ) + 1)) ^ 2 * (5e-7 : ℝ) := by ring
    _ ≤ (44 / 305 * ((k.1 : ℝ) + 1)) ^ 2 * (1e-6 : ℝ) :=
        mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    _ = (44 / 305 * ((k.1 : ℝ) + 1) * 1e-3) ^ 2 := by ring

private lemma norm_eRat_sub_lRat (i : Fin 4) : |‖eRat i‖ - lRat i| ≤ 1e-4 := by
  have hl_pos : 0 ≤ lRat i - 1e-4 := by fin_cases i <;> norm_num [lRat]
  have hi_sq : (lRat i - 1e-4) ^ 2 ≤ ‖eRat i‖ ^ 2 ∧ ‖eRat i‖ ^ 2 ≤ (lRat i + 1e-4) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [eRat, pRat, lRat, cRat, sRat, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      constructor <;> norm_num
  rw [abs_le]; constructor
  · linarith [(sq_le_sq₀ hl_pos (norm_nonneg _)).mp hi_sq.1]
  · linarith [(sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hi_sq.2]

private lemma norm_edgeVec_sub_eRat (i : Fin 4) :
    ‖edgeVec noncircularHelixChordSample i - eRat i‖ ≤ 0.0013 := by
  have h1 := norm_sub_pRat_le i.succ
  have h0 := norm_sub_pRat_le i.castSucc
  rw [edgeVec_def, eRat, show (noncircularHelixChordSample i.succ -
      noncircularHelixChordSample i.castSucc) - (pRat i.succ - pRat i.castSucc) =
      (noncircularHelixChordSample i.succ - pRat i.succ) -
        (noncircularHelixChordSample i.castSucc - pRat i.castSucc) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h0).trans ?_)
  have hi3 : ((i.1 : ℝ) ≤ 3) := by exact_mod_cast Nat.le_of_lt_succ i.2
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  linarith

/-- All four chords of `noncircularHelixChordSample` are nonzero. -/
theorem hasNonzeroEdges_noncircularHelixChordSample :
    HasNonzeroEdges noncircularHelixChordSample := by
  rw [hasNonzeroEdges_iff]; intro i
  have he := norm_edgeVec_sub_eRat i
  have hl := norm_eRat_sub_lRat i
  have hl_lb : 0.7 ≤ lRat i := by fin_cases i <;> norm_num [lRat]
  intro h0
  rw [h0, zero_sub, norm_neg] at he
  rw [abs_le] at hl
  linarith

private lemma norm_unitTangent_sub_tRat (i : Fin 4) :
    ‖unitEdgeTangent noncircularHelixChordSample i - tRat i‖ ≤ 0.004 := by
  have hnz := hasNonzeroEdges_noncircularHelixChordSample
  have hlen : 0 < edgeLength noncircularHelixChordSample i := edgeLength_pos hnz i
  have hl_lb : 0.7 ≤ lRat i := by fin_cases i <;> norm_num [lRat]
  have hl_pos : 0 < lRat i := by linarith
  have he := norm_edgeVec_sub_eRat i
  have hl := norm_eRat_sub_lRat i
  have hlen_sub : |lRat i - edgeLength noncircularHelixChordSample i| ≤ 0.0014 := by
    have hed := abs_norm_sub_norm_le (edgeVec noncircularHelixChordSample i) (eRat i)
    rw [abs_sub_comm] at hl
    rw [edgeLength_def]
    calc |lRat i - ‖edgeVec noncircularHelixChordSample i‖|
        ≤ |lRat i - ‖eRat i‖| + |‖eRat i‖ - ‖edgeVec noncircularHelixChordSample i‖| :=
          abs_sub_le _ _ _
      _ ≤ 1e-4 + 0.0013 := add_le_add hl (by rw [abs_sub_comm]; exact hed.trans he)
      _ = 0.0014 := by norm_num
  have hid : unitEdgeTangent noncircularHelixChordSample i - tRat i =
      (lRat i)⁻¹ • ((edgeVec noncircularHelixChordSample i - eRat i) +
        (lRat i - edgeLength noncircularHelixChordSample i) •
          unitEdgeTangent noncircularHelixChordSample i) := by
    rw [unitEdgeTangent_def, tRat, smul_add, smul_sub, smul_smul, mul_sub,
      inv_mul_cancel₀ hl_pos.ne', sub_smul, one_smul, smul_smul, mul_inv_cancel_right₀ hlen.ne']
    abel
  have hnt : ‖unitEdgeTangent noncircularHelixChordSample i‖ = 1 := norm_unitEdgeTangent hnz i
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl_pos)]
  calc (lRat i)⁻¹ * ‖(edgeVec noncircularHelixChordSample i - eRat i) +
        (lRat i - edgeLength noncircularHelixChordSample i) •
          unitEdgeTangent noncircularHelixChordSample i‖
      ≤ (lRat i)⁻¹ * (‖edgeVec noncircularHelixChordSample i - eRat i‖ +
          |lRat i - edgeLength noncircularHelixChordSample i| *
            ‖unitEdgeTangent noncircularHelixChordSample i‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (0.7)⁻¹ * (0.0013 + 0.0014 * 1) := by
        refine mul_le_mul (inv_anti₀ (by norm_num) hl_lb)
          (add_le_add he (by rw [hnt, mul_one, mul_one]; exact hlen_sub))
          (by positivity) (by positivity)
    _ ≤ 0.004 := by norm_num

/-- `noncircularHelixChordSample` satisfies the discrete Frenet admissibility condition
`IsFrenetPolygonalCurve`. -/
theorem isFrenetPolygonalCurve_noncircularHelixChordSample :
    IsFrenetPolygonalCurve noncircularHelixChordSample := by
  rw [isFrenetPolygonalCurve_iff_abs_inner_lt_one]
  refine ⟨hasNonzeroEdges_noncircularHelixChordSample, fun i ↦ ?_⟩
  have hn0 := norm_unitEdgeTangent hasNonzeroEdges_noncircularHelixChordSample
    (prevEdgeIdx (n := 4) i)
  have hn1 := norm_unitEdgeTangent hasNonzeroEdges_noncircularHelixChordSample
    (currEdgeIdx (n := 4) i)
  have ht0 := norm_unitTangent_sub_tRat (prevEdgeIdx (n := 4) i)
  have ht1 := norm_unitTangent_sub_tRat (currEdgeIdx (n := 4) i)
  have hnt1 : ‖tRat (currEdgeIdx (n := 4) i)‖ ≤ 1.004 := by
    have h := (norm_add_le (tRat (currEdgeIdx (n := 4) i) -
      unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i))
      (unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i)))
    rw [sub_add_cancel, norm_sub_rev, hn1] at h; linarith
  have hdiff : |⟪unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i),
        unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i)⟫ -
      ⟪tRat (prevEdgeIdx (n := 4) i), tRat (currEdgeIdx (n := 4) i)⟫| ≤ 0.01 := by
    rw [show ⟪unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i),
          unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i)⟫ -
        ⟪tRat (prevEdgeIdx (n := 4) i), tRat (currEdgeIdx (n := 4) i)⟫ =
      ⟪unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i) -
          tRat (prevEdgeIdx (n := 4) i),
        tRat (currEdgeIdx (n := 4) i)⟫ +
      ⟪unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i),
        unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i) -
          tRat (currEdgeIdx (n := 4) i)⟫ by
      rw [inner_sub_left, inner_sub_right]; ring]
    calc |⟪_, _⟫ + ⟪_, _⟫|
        ≤ |⟪_, _⟫| + |⟪_, _⟫| := abs_add_le _ _
      _ ≤ ‖unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i) -
            tRat (prevEdgeIdx (n := 4) i)‖ * ‖tRat (currEdgeIdx (n := 4) i)‖ +
          ‖unitEdgeTangent noncircularHelixChordSample (prevEdgeIdx (n := 4) i)‖ *
            ‖unitEdgeTangent noncircularHelixChordSample (currEdgeIdx (n := 4) i) -
              tRat (currEdgeIdx (n := 4) i)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ 0.004 * 1.004 + 1 * 0.004 :=
          add_le_add (mul_le_mul ht0 hnt1 (norm_nonneg _) (by positivity))
            (by rw [hn0]; exact mul_le_mul_of_nonneg_left ht1 zero_le_one)
      _ ≤ 0.01 := by norm_num
  have hrat_bd : |⟪tRat (prevEdgeIdx (n := 4) i), tRat (currEdgeIdx (n := 4) i)⟫| ≤ 0.55 := by
    fin_cases i
    · change |⟪tRat 0, tRat 1⟫| ≤ 0.55
      simp only [tRat, eRat, pRat, lRat, cRat, sRat, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · change |⟪tRat 1, tRat 2⟫| ≤ 0.55
      simp only [tRat, eRat, pRat, lRat, cRat, sRat, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · change |⟪tRat 2, tRat 3⟫| ≤ 0.55
      simp only [tRat, eRat, pRat, lRat, cRat, sRat, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have h1 := (abs_sub_le_iff.mp hdiff).2
  have h2 := (abs_sub_le_iff.mp hdiff).1
  rw [abs_lt]; constructor <;> [linarith [abs_le.mp hrat_bd]; linarith [abs_le.mp hrat_bd]]

private lemma norm_tRat_le (i : Fin 4) : ‖tRat i‖ ≤ 1.004 := by
  have ht := norm_unitTangent_sub_tRat i
  have hn := norm_unitEdgeTangent hasNonzeroEdges_noncircularHelixChordSample i
  have h := norm_add_le (tRat i - unitEdgeTangent noncircularHelixChordSample i)
    (unitEdgeTangent noncircularHelixChordSample i)
  rw [sub_add_cancel, norm_sub_rev, hn] at h; linarith

/-- **Remark `rem:axis-order` (Non-helical chordal sample of a smooth general helix)**: the
uniform chordal sample `noncircularHelixChordSample` of `noncircularSmoothHelix` admits no
helical direction $U \in \mathbb{R}^3$ (`¬ IsDiscreteGeneralHelix`). -/
theorem not_isDiscreteGeneralHelix_noncircularHelixChordSample :
    ¬ IsDiscreteGeneralHelix noncircularHelixChordSample := by
  let T := unitEdgeTangent noncircularHelixChordSample
  let d0 := T 1 - T 0; let d1 := T 2 - T 0; let d2 := T 3 - T 0
  let r0 := tRat 1 - tRat 0; let r1 := tRat 2 - tRat 0; let r2 := tRat 3 - tRat 0
  have hd_norm : ‖d0‖ ≤ 2 ∧ ‖d1‖ ≤ 2 ∧ ‖d2‖ ≤ 2 := by
    have hn := norm_unitEdgeTangent hasNonzeroEdges_noncircularHelixChordSample
    exact ⟨(norm_sub_le _ _).trans (by rw [hn 1, hn 0]; norm_num),
      (norm_sub_le _ _).trans (by rw [hn 2, hn 0]; norm_num),
      (norm_sub_le _ _).trans (by rw [hn 3, hn 0]; norm_num)⟩
  have hr_norm : ‖r0‖ ≤ 2.008 ∧ ‖r1‖ ≤ 2.008 ∧ ‖r2‖ ≤ 2.008 :=
    ⟨(norm_sub_le _ _).trans (add_le_add (norm_tRat_le 1) (norm_tRat_le 0) |>.trans (by norm_num)),
      (norm_sub_le _ _).trans (add_le_add (norm_tRat_le 2) (norm_tRat_le 0) |>.trans (by norm_num)),
      (norm_sub_le _ _).trans (add_le_add (norm_tRat_le 3) (norm_tRat_le 0) |>.trans (by norm_num))⟩
  have hdiff_d : ‖d0 - r0‖ ≤ 0.008 ∧ ‖d1 - r1‖ ≤ 0.008 ∧ ‖d2 - r2‖ ≤ 0.008 := by
    have step (j : Fin 4) :
        ‖(unitEdgeTangent noncircularHelixChordSample j -
            unitEdgeTangent noncircularHelixChordSample 0) - (tRat j - tRat 0)‖ ≤ 0.008 := by
      rw [show (unitEdgeTangent noncircularHelixChordSample j -
            unitEdgeTangent noncircularHelixChordSample 0) - (tRat j - tRat 0) =
          (unitEdgeTangent noncircularHelixChordSample j - tRat j) -
            (unitEdgeTangent noncircularHelixChordSample 0 - tRat 0) by abel]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_unitTangent_sub_tRat j)
        (norm_unitTangent_sub_tRat 0))).trans (by norm_num)
    exact ⟨step 1, step 2, step 3⟩
  have hdet_err : |⟪cross3 d0 d1, d2⟫ - ⟪cross3 r0 r1, r2⟫| ≤ 0.1 := by
    have hsplit : ⟪cross3 d0 d1, d2⟫ - ⟪cross3 r0 r1, r2⟫ =
        ⟪cross3 (d0 - r0) d1, d2⟫ + ⟪cross3 r0 (d1 - r1), d2⟫ + ⟪cross3 r0 r1, d2 - r2⟫ := by
      simp only [InnerProductGeometry.cross3_sub_left, InnerProductGeometry.cross3_sub_right,
        inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have b0 := (abs_real_inner_le_norm (cross3 (d0 - r0) d1) d2).trans
      (mul_le_mul_of_nonneg_right (norm_cross3_le _ _) (norm_nonneg _))
    have b1 := (abs_real_inner_le_norm (cross3 r0 (d1 - r1)) d2).trans
      (mul_le_mul_of_nonneg_right (norm_cross3_le _ _) (norm_nonneg _))
    have b2 := (abs_real_inner_le_norm (cross3 r0 r1) (d2 - r2)).trans
      (mul_le_mul_of_nonneg_right (norm_cross3_le _ _) (norm_nonneg _))
    have e0 : ‖d0 - r0‖ * ‖d1‖ * ‖d2‖ ≤ 0.008 * 2 * 2 :=
      mul_le_mul (mul_le_mul hdiff_d.1 hd_norm.2.1 (norm_nonneg _) (by positivity)) hd_norm.2.2
        (norm_nonneg _) (by positivity)
    have e1 : ‖r0‖ * ‖d1 - r1‖ * ‖d2‖ ≤ 2.008 * 0.008 * 2 :=
      mul_le_mul (mul_le_mul hr_norm.1 hdiff_d.2.1 (norm_nonneg _) (by positivity)) hd_norm.2.2
        (norm_nonneg _) (by positivity)
    have e2 : ‖r0‖ * ‖r1‖ * ‖d2 - r2‖ ≤ 2.008 * 2.008 * 0.008 :=
      mul_le_mul (mul_le_mul hr_norm.1 hr_norm.2.1 (norm_nonneg _) (by positivity)) hdiff_d.2.2
        (norm_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) b2).trans
      (add_le_add (add_le_add (b0.trans e0) (b1.trans e1)) e2 |>.trans (by norm_num)))
  have hrat_det : ⟪cross3 r0 r1, r2⟫ < -0.2 := by
    simp only [r0, r1, r2, tRat, eRat, pRat, lRat, cRat, sRat,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
      InnerProductGeometry.cross3_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdet_ne : ⟪cross3 d0 d1, d2⟫ ≠ 0 := by
    linarith [(abs_sub_le_iff.mp hdet_err).1, hrat_det]
  rintro ⟨U, hU, c, hc⟩
  have hU0 : U ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hU; norm_num at hU
  have hda : ⟪d0, U⟫ = 0 := by dsimp [d0]; rw [inner_sub_left, hc 1, hc 0, sub_self]
  have hdb : ⟪d1, U⟫ = 0 := by dsimp [d1]; rw [inner_sub_left, hc 2, hc 0, sub_self]
  have hdc : ⟪d2, U⟫ = 0 := by dsimp [d2]; rw [inner_sub_left, hc 3, hc 0, sub_self]
  exact hdet_ne (triple_inner_eq_zero_of_orthogonal hU0 hda hdb hdc)

/-- **Remark `rem:axis-order` combined witness**: `noncircularSmoothHelix` is a $C^\infty$
unit-speed non-circular smooth general helix on `(0, ∞)` (with $\kappa(1) \neq \kappa(2)$,
$\tau(1) \neq \tau(2)$, and constant ratio $\kappa/\tau = 4/3$) whose uniform chord sample
`noncircularHelixChordSample` is a valid Frenet polygonal curve (`IsFrenetPolygonalCurve`) that is
not a discrete general helix (`¬ IsDiscreteGeneralHelix`). -/
theorem exists_smoothHelix_with_nonHelix_chordSample :
    ∃ (γ : ℝ → ℝ³),
      ContDiffOn ℝ 6 γ (Ioi 0) ∧
      (∀ s ∈ Ioi 0, ‖deriv γ s‖ = 1) ∧
      IsGeneralizedHelixOn γ (Ioi 0) ∧
      (frenetCurvature γ 1 ≠ frenetCurvature γ 2) ∧
      (frenetTorsion γ 1 ≠ frenetTorsion γ 2) ∧
      (∀ s ∈ Ioi 0, frenetCurvature γ s / frenetTorsion γ s = 4 / 3) ∧
      IsFrenetPolygonalCurve (uniformSamplePolygon γ 1 1 4) ∧
      ¬ IsDiscreteGeneralHelix (uniformSamplePolygon γ 1 1 4) := by
  have h1 := frenetCurvature_and_torsion_noncircularSmoothHelix (s := 1) (by norm_num)
  have h2 := frenetCurvature_and_torsion_noncircularSmoothHelix (s := 2) (by norm_num)
  exact ⟨noncircularSmoothHelix, contDiffOn_noncircularSmoothHelix,
    fun s hs ↦ norm_deriv_noncircularSmoothHelix hs,
    isGeneralizedHelixOn_noncircularSmoothHelix.1,
    by rw [h1.1, h2.1]; norm_num, by rw [h1.2.1, h2.2.1]; norm_num,
    fun s hs ↦ (frenetCurvature_and_torsion_noncircularSmoothHelix hs).2.2,
    isFrenetPolygonalCurve_noncircularHelixChordSample,
    not_isDiscreteGeneralHelix_noncircularHelixChordSample⟩

end ChordSampleCounterexample

end Papers.arxiv_2609_00673
