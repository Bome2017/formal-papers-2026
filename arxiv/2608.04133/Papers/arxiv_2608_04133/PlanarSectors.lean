module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Alexandros I. Papadopoulos,
   Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos,
   "Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing",
   arXiv:2608.04133 (v1), https://arxiv.org/abs/2608.04133. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2608_04133.GeometricStructure

import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Polynomial-Time Planar Sector Partition for SISO Systems (`arXiv:2608.04133v1`, Section 3.3)

Formalizes the two-dimensional SISO specialization of the geometric binary phase characterization
from Section 3.3 and `Fig. 1` of Gkekas et al.,
"Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing"
(`arXiv:2608.04133v1`).

## Main declarations

* `Papers.arxiv_2608_04133.Point2D`, `Papers.arxiv_2608_04133.dirVec2D`,
  `Papers.arxiv_2608_04133.toComplex2D`, `Papers.arxiv_2608_04133.polarAngle`:
  two-dimensional Euclidean plane `ℝ²`, unit direction vectors `(cos θ, sin θ)`, complex
  identification, polar angles via `Complex.arg`, and inner-product cosine reduction
  (`inner_dirVec2D`).
* `Papers.arxiv_2608_04133.mod2Pi`, `Papers.arxiv_2608_04133.orthLine2D`,
  `Papers.arxiv_2608_04133.orthAnglePlus`, `Papers.arxiv_2608_04133.orthAngleMinus`,
  `Papers.arxiv_2608_04133.orthAnglePair`:
  angle reduction modulo `2π` onto `[0, 2π)`, orthogonal lines `{ p | ⟪a, p⟫ = 0 }`, the pair of
  boundary angles `arg(a) ± π / 2 (mod 2π)`, collinearity equivalence (`orthAnglePair_eq_iff_smul`),
  and disjointness for linearly independent pairs (`disjoint_orthAnglePair_of_linearIndependent`).
* `Papers.arxiv_2608_04133.sectorBoundarySet`,
  `Papers.arxiv_2608_04133.card_sectorBoundarySet_le`,
  `Papers.arxiv_2608_04133.card_sectorBoundarySet_eq_two_mul_iff`,
  `Papers.arxiv_2608_04133.sectorBoundarySet_antipodal`,
  `Papers.arxiv_2608_04133.inducedConfig_dirVec2D_eq_on_Ioo`,
  `Papers.arxiv_2608_04133.norm_signedSum_inducedConfig_dirVec2D_add_pi`:
  the union of boundary angles `Θ`, the `2K` upper bound and pairwise linear independence
  criterion for attaining `2K` distinct boundaries, antipodal symmetry of boundaries, constancy of
  induced binary configurations across boundary-free open sectors, and norm invariance under
  antipodal direction shift `θ ↦ θ + π`.
* `Papers.arxiv_2608_04133.fig1Vectors`,
  `Papers.arxiv_2608_04133.card_sectorBoundarySet_fig1Vectors`:
  concrete `K = 3` benchmark from `Fig. 1` yielding `6` distinct boundary angles and sectors.

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`),
  Eqs. (12)–(13), and `\label{alg:plane}`: planar sector partition by orthogonal lines `l_k`,
  boundary angle set `Θ` of size at most `2K` (with equality iff pairwise linearly independent),
  constant induced configurations per open sector, and antipodal reduction to at most `K` sectors.
* `main.tex` (`arXiv:2608.04133v1`), `\label{fig:sectors}`:
  concrete `K = 3` planar vector arrangement with six sectors.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

open scoped InnerProductSpace

/-! ### 2D Euclidean Plane, Unit Directions & Polar Angles -/

/-- Two-dimensional Euclidean plane `ℝ²`. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Unit direction vector `(cos θ, sin θ)` in `Point2D` at polar angle `θ`. -/
noncomputable def dirVec2D (θ : ℝ) : Point2D :=
  !₂[Real.cos θ, Real.sin θ]

theorem dirVec2D_def (θ : ℝ) : dirVec2D θ = !₂[Real.cos θ, Real.sin θ] :=
  rfl

/-- First coordinate of `dirVec2D θ` is `Real.cos θ`. -/
@[simp]
theorem dirVec2D_zero_coord (θ : ℝ) : dirVec2D θ 0 = Real.cos θ :=
  rfl

/-- Second coordinate of `dirVec2D θ` is `Real.sin θ`. -/
@[simp]
theorem dirVec2D_one_coord (θ : ℝ) : dirVec2D θ 1 = Real.sin θ :=
  rfl

/-- Every direction vector `dirVec2D θ` has unit Euclidean norm. -/
theorem norm_dirVec2D (θ : ℝ) : ‖dirVec2D θ‖ = 1 := by
  have hsq : ‖dirVec2D θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [dirVec2D_zero_coord, dirVec2D_one_coord]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (dirVec2D θ)]

/-- Every direction vector `dirVec2D θ` is nonzero. -/
theorem dirVec2D_ne_zero (θ : ℝ) : dirVec2D θ ≠ 0 := by
  intro hz
  have h1 : ‖dirVec2D θ‖ = 1 := norm_dirVec2D θ
  rw [hz, norm_zero] at h1
  norm_num at h1

/-- Shifting the polar angle by `π` negates `dirVec2D θ`. -/
theorem dirVec2D_add_pi (θ : ℝ) : dirVec2D (θ + Real.pi) = -dirVec2D θ := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Shifting the polar angle by `2π` leaves `dirVec2D θ` invariant. -/
theorem dirVec2D_add_two_pi (θ : ℝ) : dirVec2D (θ + 2 * Real.pi) = dirVec2D θ := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Shifting the polar angle by an integer multiple of `2π` leaves `dirVec2D θ` invariant. -/
theorem dirVec2D_add_int_mul_two_pi (θ : ℝ) (n : ℤ) :
    dirVec2D (θ + n * (2 * Real.pi)) = dirVec2D θ := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Canonical identification of `Point2D` with `ℂ` sending `(x, y)` to `x + y * I`. -/
noncomputable def toComplex2D (u : Point2D) : ℂ :=
  (u 0 : ℂ) + (u 1 : ℂ) * Complex.I

theorem toComplex2D_def (u : Point2D) : toComplex2D u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
  rfl

@[simp]
theorem toComplex2D_re (u : Point2D) : (toComplex2D u).re = u 0 := by
  simp [toComplex2D]

@[simp]
theorem toComplex2D_im (u : Point2D) : (toComplex2D u).im = u 1 := by
  simp [toComplex2D]

/-- The Euclidean norm of `toComplex2D u` equals `‖u‖`. -/
theorem norm_toComplex2D (u : Point2D) : ‖toComplex2D u‖ = ‖u‖ := by
  have hsq : ‖toComplex2D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toComplex2D_re, toComplex2D_im,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [sq]
  nlinarith [norm_nonneg (toComplex2D u), norm_nonneg u]

/-- `toComplex2D u = 0` if and only if `u = 0`. -/
theorem toComplex2D_eq_zero_iff (u : Point2D) : toComplex2D u = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, norm_toComplex2D, norm_eq_zero]

/-- Polar angle `arg(u) ∈ (-π, π]` of a planar vector `u : Point2D`. -/
noncomputable def polarAngle (u : Point2D) : ℝ :=
  (toComplex2D u).arg

theorem polarAngle_def (u : Point2D) : polarAngle u = (toComplex2D u).arg :=
  rfl

/-- Polar decomposition `u = ‖u‖ • dirVec2D (polarAngle u)` in `Point2D`. -/
theorem eq_norm_smul_dirVec2D_polarAngle (u : Point2D) :
    u = ‖u‖ • dirVec2D (polarAngle u) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor
  · simp only [PiLp.smul_apply, smul_eq_mul, dirVec2D_zero_coord, polarAngle_def]
    rw [← norm_toComplex2D, Complex.norm_mul_cos_arg, toComplex2D_re]
  · simp only [PiLp.smul_apply, smul_eq_mul, dirVec2D_one_coord, polarAngle_def]
    rw [← norm_toComplex2D, Complex.norm_mul_sin_arg, toComplex2D_im]

/-- Inner product of `a` with `dirVec2D θ` equals `‖a‖ * cos (θ - polarAngle a)`. -/
theorem inner_dirVec2D (a : Point2D) (θ : ℝ) :
    ⟪a, dirVec2D θ⟫_ℝ = ‖a‖ * Real.cos (θ - polarAngle a) := by
  conv_lhs => rw [eq_norm_smul_dirVec2D_polarAngle a]
  rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [dirVec2D_zero_coord, dirVec2D_one_coord, RCLike.inner_apply, conj_trivial]
  rw [Real.cos_sub]

/-- For any nonzero planar direction `v`, `inducedConfig a v` agrees with the configuration
induced by the unit vector at `polarAngle v`. -/
theorem inducedConfig_eq_dirVec2D_polarAngle {K : ℕ} (a : Fin K → Point2D) {v : Point2D}
    (hv : v ≠ 0) :
    inducedConfig a v = inducedConfig a (dirVec2D (polarAngle v)) := by
  conv_lhs => rw [eq_norm_smul_dirVec2D_polarAngle v]
  exact inducedConfig_smul_pos a (dirVec2D (polarAngle v)) (norm_pos_iff.mpr hv)

/-! ### Boundary Angles Modulo `2π` & Orthogonal Lines -/

/-- Principal angle representative in `[0, 2π)` modulo `2π`. -/
noncomputable def mod2Pi (θ : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 θ

theorem mod2Pi_def (θ : ℝ) : mod2Pi θ = toIcoMod Real.two_pi_pos 0 θ :=
  rfl

/-- `mod2Pi θ` always lies in the half-open interval `[0, 2π)`. -/
theorem mod2Pi_mem_Ico (θ : ℝ) : mod2Pi θ ∈ Set.Ico 0 (2 * Real.pi) :=
  toIcoMod_mem_Ico' Real.two_pi_pos θ

/-- Reducing the polar angle modulo `2π` preserves `dirVec2D`. -/
theorem dirVec2D_mod2Pi (θ : ℝ) : dirVec2D (mod2Pi θ) = dirVec2D θ := by
  have hshift : mod2Pi θ + (toIcoDiv Real.two_pi_pos 0 θ : ℝ) * (2 * Real.pi) = θ := by
    simp [mod2Pi_def]
  conv_rhs => rw [← hshift]
  exact (dirVec2D_add_int_mul_two_pi (mod2Pi θ) (toIcoDiv Real.two_pi_pos 0 θ)).symm

/-- Angles already in `[0, 2π)` are fixed by `mod2Pi`. -/
theorem mod2Pi_eq_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : mod2Pi θ = θ :=
  (toIcoMod_eq_iff Real.two_pi_pos).mpr ⟨by simpa using hθ, 0, by simp⟩

/-- Two angles have equal `mod2Pi` representatives iff they differ by an integer multiple of
`2π`. -/
theorem mod2Pi_eq_mod2Pi_iff (θ₁ θ₂ : ℝ) :
    mod2Pi θ₁ = mod2Pi θ₂ ↔ ∃ n : ℤ, θ₂ - θ₁ = n * (2 * Real.pi) := by
  simp only [mod2Pi_def, toIcoMod_eq_toIcoMod, zsmul_eq_mul]

/-- Line through the origin orthogonal to `a : Point2D`. -/
def orthLine2D (a : Point2D) : Set Point2D :=
  { p : Point2D | ⟪a, p⟫_ℝ = 0 }

theorem orthLine2D_def (a : Point2D) : orthLine2D a = { p : Point2D | ⟪a, p⟫_ℝ = 0 } :=
  rfl

@[simp]
theorem mem_orthLine2D_iff (a p : Point2D) : p ∈ orthLine2D a ↔ ⟪a, p⟫_ℝ = 0 :=
  Iff.rfl

/-- First orthogonal boundary angle `arg(a) + π / 2 (mod 2π)` in `[0, 2π)`. -/
noncomputable def orthAnglePlus (a : Point2D) : ℝ :=
  mod2Pi (polarAngle a + Real.pi / 2)

theorem orthAnglePlus_def (a : Point2D) :
    orthAnglePlus a = mod2Pi (polarAngle a + Real.pi / 2) :=
  rfl

/-- Second orthogonal boundary angle `arg(a) - π / 2 (mod 2π)` in `[0, 2π)`. -/
noncomputable def orthAngleMinus (a : Point2D) : ℝ :=
  mod2Pi (polarAngle a - Real.pi / 2)

theorem orthAngleMinus_def (a : Point2D) :
    orthAngleMinus a = mod2Pi (polarAngle a - Real.pi / 2) :=
  rfl

/-- The two antipodal boundary angles in `[0, 2π)` defining the line `orthLine2D a`. -/
noncomputable def orthAnglePair (a : Point2D) : Finset ℝ :=
  {orthAnglePlus a, orthAngleMinus a}

theorem orthAnglePair_def (a : Point2D) :
    orthAnglePair a = {orthAnglePlus a, orthAngleMinus a} :=
  rfl

/-- Every angle in `orthAnglePair a` lies in `[0, 2π)`. -/
theorem mem_Ico_of_mem_orthAnglePair {a : Point2D} {θ : ℝ} (hθ : θ ∈ orthAnglePair a) :
    θ ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl
  · exact mod2Pi_mem_Ico _
  · exact mod2Pi_mem_Ico _

/-- The two orthogonal boundary angles `orthAnglePlus a` and `orthAngleMinus a` are distinct. -/
theorem orthAnglePlus_ne_orthAngleMinus (a : Point2D) :
    orthAnglePlus a ≠ orthAngleMinus a := by
  rw [orthAnglePlus_def, orthAngleMinus_def, ne_eq, mod2Pi_eq_mod2Pi_iff]
  rintro ⟨n, hn⟩
  have hpi : (2 * (n : ℝ) + 1) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.mp hpi with hcoeff | hpi0
  · norm_cast at hcoeff
    omega
  · exact Real.pi_ne_zero hpi0

/-- `orthAnglePair a` always has cardinality `2`. -/
theorem card_orthAnglePair (a : Point2D) : (orthAnglePair a).card = 2 :=
  Finset.card_pair (orthAnglePlus_ne_orthAngleMinus a)

/-- Shifting `orthAnglePlus a` by `π` modulo `2π` gives `orthAngleMinus a`. -/
theorem mod2Pi_orthAnglePlus_add_pi (a : Point2D) :
    mod2Pi (orthAnglePlus a + Real.pi) = orthAngleMinus a := by
  rw [orthAnglePlus_def, orthAngleMinus_def, mod2Pi_eq_mod2Pi_iff]
  have hdiv :
      mod2Pi (polarAngle a + Real.pi / 2) =
        polarAngle a + Real.pi / 2 -
          (toIcoDiv Real.two_pi_pos 0 (polarAngle a + Real.pi / 2) : ℝ) * (2 * Real.pi) := by
    simp [mod2Pi_def]
  refine ⟨toIcoDiv Real.two_pi_pos 0 (polarAngle a + Real.pi / 2) - 1, ?_⟩
  rw [hdiv]
  push_cast
  ring

/-- Shifting `orthAngleMinus a` by `π` modulo `2π` gives `orthAnglePlus a`. -/
theorem mod2Pi_orthAngleMinus_add_pi (a : Point2D) :
    mod2Pi (orthAngleMinus a + Real.pi) = orthAnglePlus a := by
  rw [orthAngleMinus_def, orthAnglePlus_def, mod2Pi_eq_mod2Pi_iff]
  have hdiv :
      mod2Pi (polarAngle a - Real.pi / 2) =
        polarAngle a - Real.pi / 2 -
          (toIcoDiv Real.two_pi_pos 0 (polarAngle a - Real.pi / 2) : ℝ) * (2 * Real.pi) := by
    simp [mod2Pi_def]
  refine ⟨toIcoDiv Real.two_pi_pos 0 (polarAngle a - Real.pi / 2), ?_⟩
  rw [hdiv]
  ring

private theorem cos_eq_zero_iff_mod2Pi_eq {x : ℝ} :
    Real.cos x = 0 ↔ mod2Pi x = Real.pi / 2 ∨ mod2Pi x = 3 * Real.pi / 2 := by
  have hcos : Real.cos (mod2Pi x) = Real.cos x := by
    have hvec := congrArg (fun v ↦ v 0) (dirVec2D_mod2Pi x)
    simpa using hvec
  rw [← hcos]
  have hmem := mod2Pi_mem_Ico x
  generalize hy : mod2Pi x = y at hcos hmem ⊢
  rcases hmem with ⟨hy0, hy2pi⟩
  rcases lt_trichotomy y (Real.pi / 2) with hlt1 | rfl | hgt1
  · have hpos : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt1⟩
    simp [hpos.ne', hlt1.ne, (by linarith [Real.pi_pos] : y ≠ 3 * Real.pi / 2)]
  · simp
  · rcases lt_trichotomy y (3 * Real.pi / 2) with hlt2 | rfl | hgt2
    · have hneg : Real.cos y < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt1 (by linarith)
      simp [hneg.ne, hgt1.ne', hlt2.ne]
    · have h3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
        have heq : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [heq, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      simp [h3pi2]
    · have hshift : Real.cos y = Real.cos (y - 2 * Real.pi) := by
        have heq : y = (y - 2 * Real.pi) + 2 * Real.pi := by ring
        conv_lhs => rw [heq, Real.cos_add_two_pi]
      have hpos : 0 < Real.cos (y - 2 * Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcos_ne : Real.cos y ≠ 0 := hshift ▸ hpos.ne'
      simp [hcos_ne, (by linarith [Real.pi_pos] : y ≠ Real.pi / 2), hgt2.ne']

/-- For nonzero `a` and `θ ∈ [0, 2π)`, `dirVec2D θ` is orthogonal to `a` if and only if
`θ ∈ orthAnglePair a`. -/
theorem inner_dirVec2D_eq_zero_iff_mem_orthAnglePair {a : Point2D} (ha : a ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    ⟪a, dirVec2D θ⟫_ℝ = 0 ↔ θ ∈ orthAnglePair a := by
  have hnorm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [inner_dirVec2D, mul_eq_zero, or_iff_right hnorm_ne, cos_eq_zero_iff_mod2Pi_eq,
    orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton]
  have hdiv :
      mod2Pi (θ - polarAngle a) =
        θ - polarAngle a -
          (toIcoDiv Real.two_pi_pos 0 (θ - polarAngle a) : ℝ) * (2 * Real.pi) := by
    simp [mod2Pi_def]
  constructor
  · rintro (h1 | h2)
    · left
      rw [← mod2Pi_eq_of_mem_Ico hθ, orthAnglePlus_def, mod2Pi_eq_mod2Pi_iff]
      refine ⟨-(toIcoDiv Real.two_pi_pos 0 (θ - polarAngle a)), ?_⟩
      push_cast
      linarith [hdiv]
    · right
      rw [← mod2Pi_eq_of_mem_Ico hθ, orthAngleMinus_def, mod2Pi_eq_mod2Pi_iff]
      refine ⟨-(toIcoDiv Real.two_pi_pos 0 (θ - polarAngle a)) - 1, ?_⟩
      push_cast
      linarith [hdiv]
  · rintro (rfl | rfl)
    · left
      have hplus :
          orthAnglePlus a =
            polarAngle a + Real.pi / 2 -
              (toIcoDiv Real.two_pi_pos 0 (polarAngle a + Real.pi / 2) : ℝ) *
                (2 * Real.pi) := by
        simp [orthAnglePlus_def, mod2Pi_def]
      have hpi2 : mod2Pi (Real.pi / 2) = Real.pi / 2 :=
        mod2Pi_eq_of_mem_Ico ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [← hpi2, mod2Pi_eq_mod2Pi_iff]
      refine ⟨toIcoDiv Real.two_pi_pos 0 (polarAngle a + Real.pi / 2), ?_⟩
      rw [hplus]
      ring
    · right
      have hminus :
          orthAngleMinus a =
            polarAngle a - Real.pi / 2 -
              (toIcoDiv Real.two_pi_pos 0 (polarAngle a - Real.pi / 2) : ℝ) *
                (2 * Real.pi) := by
        simp [orthAngleMinus_def, mod2Pi_def]
      have h3pi2 : mod2Pi (3 * Real.pi / 2) = 3 * Real.pi / 2 :=
        mod2Pi_eq_of_mem_Ico ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [← h3pi2, mod2Pi_eq_mod2Pi_iff]
      refine ⟨toIcoDiv Real.two_pi_pos 0 (polarAngle a - Real.pi / 2) + 1, ?_⟩
      rw [hminus]
      push_cast
      ring

/-- Two nonzero planar vectors share the same orthogonal boundary angle pair if and only if they
are nonzero scalar multiples of one another. -/
theorem orthAnglePair_eq_iff_smul {a₁ a₂ : Point2D} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    orthAnglePair a₁ = orthAnglePair a₂ ↔ ∃ c : ℝ, c ≠ 0 ∧ a₁ = c • a₂ := by
  constructor
  · intro heq
    let θ₀ : ℝ := orthAnglePlus a₁
    have hθ₀_mem₁ : θ₀ ∈ orthAnglePair a₁ := by
      simp [θ₀, orthAnglePair_def]
    have hθ₀_mem₂ : θ₀ ∈ orthAnglePair a₂ := heq ▸ hθ₀_mem₁
    have hθ₀_Ico : θ₀ ∈ Set.Ico 0 (2 * Real.pi) := mem_Ico_of_mem_orthAnglePair hθ₀_mem₁
    have horth₁ : ⟪a₁, dirVec2D θ₀⟫_ℝ = 0 :=
      (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair ha₁ hθ₀_Ico).mpr hθ₀_mem₁
    have horth₂ : ⟪a₂, dirVec2D θ₀⟫_ℝ = 0 :=
      (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair ha₂ hθ₀_Ico).mpr hθ₀_mem₂
    have hcoord₁ : a₁ 0 * Real.cos θ₀ + a₁ 1 * Real.sin θ₀ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, dirVec2D_zero_coord, dirVec2D_one_coord,
        RCLike.inner_apply, conj_trivial] at horth₁
      linarith
    have hcoord₂ : a₂ 0 * Real.cos θ₀ + a₂ 1 * Real.sin θ₀ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, dirVec2D_zero_coord, dirVec2D_one_coord,
        RCLike.inner_apply, conj_trivial] at horth₂
      linarith
    let r₁ : ℝ := -a₁ 0 * Real.sin θ₀ + a₁ 1 * Real.cos θ₀
    let r₂ : ℝ := -a₂ 0 * Real.sin θ₀ + a₂ 1 * Real.cos θ₀
    have hdecomp₁ : a₁ = r₁ • !₂[-Real.sin θ₀, Real.cos θ₀] := by
      apply PiLp.ext
      rw [Fin.forall_fin_two]
      constructor
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, r₁]
        have hcs := Real.cos_sq_add_sin_sq θ₀
        calc
          a₁ 0 = a₁ 0 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) -
              (a₁ 0 * Real.cos θ₀ + a₁ 1 * Real.sin θ₀) * Real.cos θ₀ := by
            rw [hcs, hcoord₁]; ring
          _ = (-a₁ 0 * Real.sin θ₀ + a₁ 1 * Real.cos θ₀) * -Real.sin θ₀ := by ring
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, r₁]
        have hcs := Real.cos_sq_add_sin_sq θ₀
        calc
          a₁ 1 = a₁ 1 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) -
              (a₁ 0 * Real.cos θ₀ + a₁ 1 * Real.sin θ₀) * Real.sin θ₀ := by
            rw [hcs, hcoord₁]; ring
          _ = (-a₁ 0 * Real.sin θ₀ + a₁ 1 * Real.cos θ₀) * Real.cos θ₀ := by ring
    have hdecomp₂ : a₂ = r₂ • !₂[-Real.sin θ₀, Real.cos θ₀] := by
      apply PiLp.ext
      rw [Fin.forall_fin_two]
      constructor
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, r₂]
        have hcs := Real.cos_sq_add_sin_sq θ₀
        calc
          a₂ 0 = a₂ 0 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) -
              (a₂ 0 * Real.cos θ₀ + a₂ 1 * Real.sin θ₀) * Real.cos θ₀ := by
            rw [hcs, hcoord₂]; ring
          _ = (-a₂ 0 * Real.sin θ₀ + a₂ 1 * Real.cos θ₀) * -Real.sin θ₀ := by ring
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, r₂]
        have hcs := Real.cos_sq_add_sin_sq θ₀
        calc
          a₂ 1 = a₂ 1 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) -
              (a₂ 0 * Real.cos θ₀ + a₂ 1 * Real.sin θ₀) * Real.sin θ₀ := by
            rw [hcs, hcoord₂]; ring
          _ = (-a₂ 0 * Real.sin θ₀ + a₂ 1 * Real.cos θ₀) * Real.cos θ₀ := by ring
    have hr₁ : r₁ ≠ 0 := by
      intro hr
      apply ha₁
      rw [hdecomp₁, hr, zero_smul]
    have hr₂ : r₂ ≠ 0 := by
      intro hr
      apply ha₂
      rw [hdecomp₂, hr, zero_smul]
    refine ⟨r₁ / r₂, div_ne_zero hr₁ hr₂, ?_⟩
    rw [hdecomp₁, hdecomp₂, smul_smul, div_mul_cancel₀ _ hr₂]
  · rintro ⟨c, hc, rfl⟩
    ext θ
    constructor
    · intro hθ
      have hIco := mem_Ico_of_mem_orthAnglePair hθ
      have horth := (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair (smul_ne_zero hc ha₂) hIco).mpr hθ
      rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at horth
      exact (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair ha₂ hIco).mp (horth.resolve_left hc)
    · intro hθ
      have hIco := mem_Ico_of_mem_orthAnglePair hθ
      have horth := (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair ha₂ hIco).mpr hθ
      refine (inner_dirVec2D_eq_zero_iff_mem_orthAnglePair (smul_ne_zero hc ha₂) hIco).mp ?_
      rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero]

/-- Two nonzero planar vectors are linearly independent if and only if their orthogonal boundary
angle pairs are disjoint. -/
theorem disjoint_orthAnglePair_iff_linearIndependent {a₁ a₂ : Point2D} (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) :
    Disjoint (orthAnglePair a₁) (orthAnglePair a₂) ↔ LinearIndependent ℝ ![a₁, a₂] := by
  constructor
  · intro hdisj
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have ha_eq : a₁ = (-(g 1 / g 0)) • a₂ := by
        have h1 : g 0 • a₁ = (-g 1) • a₂ := by
          calc
            g 0 • a₁ = g 0 • a₁ + g 1 • a₂ - g 1 • a₂ := by abel
            _ = 0 - g 1 • a₂ := by rw [hg]
            _ = (-g 1) • a₂ := by simp
        calc
          a₁ = (g 0)⁻¹ • (g 0 • a₁) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g 0)⁻¹ • ((-g 1) • a₂) := by rw [h1]
          _ = (-(g 1 / g 0)) • a₂ := by rw [smul_smul]; congr 1; ring
      have hc : -(g 1 / g 0) ≠ 0 := by
        intro hc0
        apply ha₁
        rw [ha_eq, hc0, zero_smul]
      have heq := (orthAnglePair_eq_iff_smul ha₁ ha₂).mpr ⟨-(g 1 / g 0), hc, ha_eq⟩
      have hmem : orthAnglePlus a₁ ∈ orthAnglePair a₁ ∩ orthAnglePair a₂ := by
        rw [← heq, Finset.inter_self]
        simp [orthAnglePair_def]
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_of_mem_inter_left hmem) (Finset.mem_of_mem_inter_right hmem)
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      exact (smul_eq_zero.mp hg).resolve_right ha₂
    intro i
    fin_cases i <;> assumption
  · intro hli
    rw [Finset.disjoint_left]
    intro θ hθ₁ hθ₂
    have hflip_mem₂ : mod2Pi (θ + Real.pi) ∈ orthAnglePair a₂ := by
      rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hθ₂ ⊢
      rcases hθ₂ with rfl | rfl
      · exact Or.inr (mod2Pi_orthAnglePlus_add_pi a₂)
      · exact Or.inl (mod2Pi_orthAngleMinus_add_pi a₂)
    have hsub : orthAnglePair a₁ ⊆ orthAnglePair a₂ := by
      rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hθ₁
      intro ψ hψ
      rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hψ
      rcases hθ₁ with rfl | rfl <;> rcases hψ with rfl | rfl
      · exact hθ₂
      · rwa [← mod2Pi_orthAnglePlus_add_pi a₁]
      · rwa [← mod2Pi_orthAngleMinus_add_pi a₁]
      · exact hθ₂
    have heq : orthAnglePair a₁ = orthAnglePair a₂ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_orthAnglePair, card_orthAnglePair])
    obtain ⟨c, _, ha_eq⟩ := (orthAnglePair_eq_iff_smul ha₁ ha₂).mp heq
    have hrel := Fintype.linearIndependent_iff.mp hli ![1, -c] (by
      rw [Fin.sum_univ_two]
      simp [ha_eq])
    have h10 : (1 : ℝ) = 0 := by simpa using hrel 0
    exact one_ne_zero h10

/-- Linearly independent nonzero planar vectors have disjoint orthogonal boundary angle pairs. -/
theorem disjoint_orthAnglePair_of_linearIndependent {a₁ a₂ : Point2D} (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hli : LinearIndependent ℝ ![a₁, a₂]) :
    Disjoint (orthAnglePair a₁) (orthAnglePair a₂) :=
  (disjoint_orthAnglePair_iff_linearIndependent ha₁ ha₂).mpr hli

/-! ### Sector Boundary Set, Sector Count (`≤ 2K`), Constant-Sign Sectors & Antipodal Symmetry -/

/-- Finite set `Θ ⊆ [0, 2π)` of unique polar boundary angles generated by `a : Fin K → Point2D`. -/
noncomputable def sectorBoundarySet {K : ℕ} (a : Fin K → Point2D) : Finset ℝ :=
  Finset.univ.biUnion fun k ↦ orthAnglePair (a k)

theorem sectorBoundarySet_def {K : ℕ} (a : Fin K → Point2D) :
    sectorBoundarySet a = Finset.univ.biUnion fun k ↦ orthAnglePair (a k) :=
  rfl

@[simp]
theorem mem_sectorBoundarySet_iff {K : ℕ} (a : Fin K → Point2D) (θ : ℝ) :
    θ ∈ sectorBoundarySet a ↔ ∃ k : Fin K, θ ∈ orthAnglePair (a k) := by
  simp [sectorBoundarySet_def]

/-- The number of unique sector boundary angles in `Θ` is at most `2K`. -/
theorem card_sectorBoundarySet_le {K : ℕ} (a : Fin K → Point2D) :
    (sectorBoundarySet a).card ≤ 2 * K := by
  calc
    (sectorBoundarySet a).card ≤ ∑ k : Fin K, (orthAnglePair (a k)).card :=
      Finset.card_biUnion_le
    _ = ∑ _k : Fin K, 2 := Finset.sum_congr rfl fun k _ ↦ card_orthAnglePair (a k)
    _ = 2 * K := by simp [Nat.mul_comm]

private theorem card_biUnion_orthAnglePair_eq_sum_iff {K : ℕ} (a : Fin K → Point2D)
    (s : Finset (Fin K)) :
    (s.biUnion fun k ↦ orthAnglePair (a k)).card = ∑ k ∈ s, (orthAnglePair (a k)).card ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (orthAnglePair (a i)) (orthAnglePair (a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hx]
    have hunion :=
      Finset.card_union_add_card_inter (orthAnglePair (a x)) (s.biUnion fun k ↦ orthAnglePair (a k))
    have hle : (s.biUnion fun k ↦ orthAnglePair (a k)).card ≤ ∑ k ∈ s, (orthAnglePair (a k)).card :=
      Finset.card_biUnion_le
    constructor
    · intro hcard
      have hinter0 :
          (orthAnglePair (a x) ∩ s.biUnion fun k ↦ orthAnglePair (a k)).card = 0 := by
        omega
      have hsub_eq :
          (s.biUnion fun k ↦ orthAnglePair (a k)).card = ∑ k ∈ s, (orthAnglePair (a k)).card := by
        omega
      have hdisj_x :
          Disjoint (orthAnglePair (a x)) (s.biUnion fun k ↦ orthAnglePair (a k)) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
      intro i hi j hj hij
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · exact Finset.disjoint_left.mpr fun θ hθi hθj ↦
          Finset.disjoint_left.mp hdisj_x hθi (Finset.mem_biUnion.mpr ⟨j, hj, hθj⟩)
      · exact Finset.disjoint_left.mpr fun θ hθi hθj ↦
          Finset.disjoint_left.mp hdisj_x hθj (Finset.mem_biUnion.mpr ⟨i, hi, hθi⟩)
      · exact (ih.mp hsub_eq) i hi j hj hij
    · intro hdisj
      have hdisj_x :
          Disjoint (orthAnglePair (a x)) (s.biUnion fun k ↦ orthAnglePair (a k)) := by
        rw [Finset.disjoint_left]
        intro θ hθx hθs
        obtain ⟨j, hj, hθj⟩ := Finset.mem_biUnion.mp hθs
        exact Finset.disjoint_left.mp
          (hdisj x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj)
            (fun hxe ↦ hx (hxe ▸ hj))) hθx hθj
      have hsub_eq :
          (s.biUnion fun k ↦ orthAnglePair (a k)).card = ∑ k ∈ s, (orthAnglePair (a k)).card :=
        ih.mpr fun i hi j hj hij ↦
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      rw [Finset.card_union_of_disjoint hdisj_x, hsub_eq]

/-- For a family of nonzero planar vectors, `Θ` achieves the maximum cardinality `2K` if and
only if the vectors are pairwise linearly independent. -/
theorem card_sectorBoundarySet_eq_two_mul_iff {K : ℕ} {a : Fin K → Point2D}
    (ha : ∀ k, a k ≠ 0) :
    (sectorBoundarySet a).card = 2 * K ↔ Pairwise fun i j ↦ LinearIndependent ℝ ![a i, a j] := by
  have hsum : ∑ k : Fin K, (orthAnglePair (a k)).card = 2 * K := by
    simp [card_orthAnglePair, Nat.mul_comm]
  rw [sectorBoundarySet_def, ← hsum, card_biUnion_orthAnglePair_eq_sum_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ j _ hij ↦ ?_⟩
  · exact (disjoint_orthAnglePair_iff_linearIndependent (ha i) (ha j)).mp
      (h i (Finset.mem_univ i) j (Finset.mem_univ j) hij)
  · exact (disjoint_orthAnglePair_iff_linearIndependent (ha i) (ha j)).mpr (h hij)

/-- The sector boundary set `Θ` is invariant under antipodal angle rotation `θ ↦ θ + π (mod 2π)`. -/
theorem sectorBoundarySet_antipodal {K : ℕ} (a : Fin K → Point2D) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    θ ∈ sectorBoundarySet a ↔ mod2Pi (θ + Real.pi) ∈ sectorBoundarySet a := by
  have hsingle : ∀ b : Point2D, θ ∈ orthAnglePair b ↔ mod2Pi (θ + Real.pi) ∈ orthAnglePair b := by
    intro b
    constructor
    · intro hb
      rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with rfl | rfl
      · exact Or.inr (mod2Pi_orthAnglePlus_add_pi b)
      · exact Or.inl (mod2Pi_orthAngleMinus_add_pi b)
    · intro hb
      have hback : mod2Pi (mod2Pi (θ + Real.pi) + Real.pi) ∈ orthAnglePair b := by
        rw [orthAnglePair_def, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
        rcases hb with h1 | h2
        · rw [h1]
          exact Or.inr (mod2Pi_orthAnglePlus_add_pi b)
        · rw [h2]
          exact Or.inl (mod2Pi_orthAngleMinus_add_pi b)
      have hcancel : mod2Pi (mod2Pi (θ + Real.pi) + Real.pi) = θ := by
        have hmod : mod2Pi (mod2Pi (θ + Real.pi) + Real.pi) = mod2Pi (θ + 2 * Real.pi) := by
          rw [mod2Pi_eq_mod2Pi_iff]
          have hdiv :
              mod2Pi (θ + Real.pi) =
                θ + Real.pi - (toIcoDiv Real.two_pi_pos 0 (θ + Real.pi) : ℝ) * (2 * Real.pi) := by
            simp [mod2Pi_def]
          refine ⟨toIcoDiv Real.two_pi_pos 0 (θ + Real.pi), ?_⟩
          rw [hdiv]
          ring
        rw [hmod, (mod2Pi_eq_mod2Pi_iff (θ + 2 * Real.pi) θ).mpr ⟨-1, by push_cast; ring⟩,
          mod2Pi_eq_of_mem_Ico hθ]
      rwa [hcancel] at hback
  simp only [mem_sectorBoundarySet_iff, hsingle]

/-- On any open angular interval `(α, β)` free of orthogonal boundary angles for all `a k`, the
induced binary configuration `inducedConfig a (dirVec2D θ)` is constant. -/
theorem inducedConfig_dirVec2D_eq_on_Ioo {K : ℕ} (a : Fin K → Point2D) {α β : ℝ}
    (h : ∀ k, ∀ θ ∈ Set.Ioo α β, ⟪a k, dirVec2D θ⟫_ℝ ≠ 0)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ioo α β) (h₂ : θ₂ ∈ Set.Ioo α β) :
    inducedConfig a (dirVec2D θ₁) = inducedConfig a (dirVec2D θ₂) := by
  funext k
  simp only [inducedConfig_apply]
  let f : ℝ → ℝ := fun θ ↦ ⟪a k, dirVec2D θ⟫_ℝ
  have hf_cont : Continuous f := by
    have heq : f = fun θ ↦ Real.cos θ * a k 0 + Real.sin θ * a k 1 := by
      funext θ
      simp [f, PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq]
    fun_prop
  have hne₁ : f θ₁ ≠ 0 := h k θ₁ h₁
  have hne₂ : f θ₂ ≠ 0 := h k θ₂ h₂
  rcases lt_trichotomy (f θ₁) 0 with hneg₁ | heq₁ | hpos₁
  · rcases lt_trichotomy (f θ₂) 0 with hneg₂ | heq₂ | hpos₂
    · rw [realSgn_of_neg hneg₁, realSgn_of_neg hneg₂]
    · exact absurd heq₂ hne₂
    · have hle : θ₁ ≤ θ₂ := by
        by_contra hlt
        have hsub : Set.Icc θ₂ θ₁ ⊆ Set.Ioo α β :=
          (convex_Ioo α β).ordConnected.out h₂ h₁
        obtain ⟨θ₀, hθ₀, hf₀⟩ :=
          intermediate_value_Icc' (le_of_not_ge hlt) hf_cont.continuousOn ⟨hneg₁.le, hpos₂.le⟩
        exact h k θ₀ (hsub hθ₀) hf₀
      have hsub : Set.Icc θ₁ θ₂ ⊆ Set.Ioo α β :=
        (convex_Ioo α β).ordConnected.out h₁ h₂
      obtain ⟨θ₀, hθ₀, hf₀⟩ :=
        intermediate_value_Icc hle hf_cont.continuousOn ⟨hneg₁.le, hpos₂.le⟩
      exact absurd hf₀ (h k θ₀ (hsub hθ₀))
  · exact absurd heq₁ hne₁
  · rcases lt_trichotomy (f θ₂) 0 with hneg₂ | heq₂ | hpos₂
    · have hle : θ₂ ≤ θ₁ := by
        by_contra hlt
        have hsub : Set.Icc θ₁ θ₂ ⊆ Set.Ioo α β :=
          (convex_Ioo α β).ordConnected.out h₁ h₂
        obtain ⟨θ₀, hθ₀, hf₀⟩ :=
          intermediate_value_Icc' (le_of_not_ge hlt) hf_cont.continuousOn ⟨hneg₂.le, hpos₁.le⟩
        exact h k θ₀ (hsub hθ₀) hf₀
      have hsub : Set.Icc θ₂ θ₁ ⊆ Set.Ioo α β :=
        (convex_Ioo α β).ordConnected.out h₂ h₁
      obtain ⟨θ₀, hθ₀, hf₀⟩ :=
        intermediate_value_Icc hle hf_cont.continuousOn ⟨hneg₂.le, hpos₁.le⟩
      exact absurd hf₀ (h k θ₀ (hsub hθ₀))
    · exact absurd heq₂ hne₂
    · rw [realSgn_of_nonneg hpos₁.le, realSgn_of_nonneg hpos₂.le]

/-- Antipodal directions `dirVec2D (θ + π)` and `dirVec2D θ` yield equal signed-sum norms
whenever `dirVec2D θ` is non-orthogonal to every `a k`. -/
theorem norm_signedSum_inducedConfig_dirVec2D_add_pi {K : ℕ} (a : Fin K → Point2D) {θ : ℝ}
    (h : ∀ k, ⟪a k, dirVec2D θ⟫_ℝ ≠ 0) :
    ‖signedSum a (inducedConfig a (dirVec2D (θ + Real.pi)))‖ =
      ‖signedSum a (inducedConfig a (dirVec2D θ))‖ := by
  rw [dirVec2D_add_pi, inducedConfig_neg a h, norm_signedSum_neg]

/-! ### Concrete `K = 3` Planar Benchmark -/

/-- Three planar unit vectors with polar angles `215°` (`43π / 36`), `110°` (`11π / 18`), and
`330°` (`11π / 6`), modeling the `K = 3` sector diagram. -/
noncomputable def fig1Vectors : Fin 3 → Point2D
  | 0 => dirVec2D (43 * Real.pi / 36)
  | 1 => dirVec2D (11 * Real.pi / 18)
  | 2 => dirVec2D (11 * Real.pi / 6)

/-- Every vector in `fig1Vectors` is nonzero. -/
theorem fig1Vectors_ne_zero (k : Fin 3) : fig1Vectors k ≠ 0 := by
  fin_cases k <;> exact dirVec2D_ne_zero _

private theorem linearIndependent_dirVec2D_of_sin_ne_zero {θ₁ θ₂ : ℝ}
    (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    LinearIndependent ℝ ![dirVec2D θ₁, dirVec2D θ₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hc0 : g 0 * Real.cos θ₁ + g 1 * Real.cos θ₂ = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun v ↦ v 0) hg
  have hc1 : g 0 * Real.sin θ₁ + g 1 * Real.sin θ₂ = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun v ↦ v 1) hg
  have hdet0 : g 0 * Real.sin (θ₂ - θ₁) = 0 := by
    rw [Real.sin_sub]
    calc
      g 0 * (Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁)
        = (g 0 * Real.cos θ₁ + g 1 * Real.cos θ₂) * Real.sin θ₂ -
            (g 0 * Real.sin θ₁ + g 1 * Real.sin θ₂) * Real.cos θ₂ := by ring
      _ = 0 := by rw [hc0, hc1]; ring
  have hdet1 : g 1 * Real.sin (θ₂ - θ₁) = 0 := by
    rw [Real.sin_sub]
    calc
      g 1 * (Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁)
        = (g 0 * Real.sin θ₁ + g 1 * Real.sin θ₂) * Real.cos θ₁ -
            (g 0 * Real.cos θ₁ + g 1 * Real.cos θ₂) * Real.sin θ₁ := by ring
      _ = 0 := by rw [hc0, hc1]; ring
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hdet0).resolve_right hsin
  have hg1 : g 1 = 0 := (mul_eq_zero.mp hdet1).resolve_right hsin
  intro i
  fin_cases i <;> assumption

/-- The three vectors in `fig1Vectors` are pairwise linearly independent. -/
theorem fig1Vectors_pairwise_linearIndependent :
    Pairwise fun i j ↦ LinearIndependent ℝ ![fig1Vectors i, fig1Vectors j] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (11 * Real.pi / 18) - (43 * Real.pi / 36) = -(7 * Real.pi / 12) := by ring
    rw [hdiff, Real.sin_neg, neg_ne_zero]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (11 * Real.pi / 6) - (43 * Real.pi / 36) = 23 * Real.pi / 36 := by ring
    rw [hdiff]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (43 * Real.pi / 36) - (11 * Real.pi / 18) = 7 * Real.pi / 12 := by ring
    rw [hdiff]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (11 * Real.pi / 6) - (11 * Real.pi / 18) = 2 * Real.pi / 9 + Real.pi := by ring
    rw [hdiff, Real.sin_add_pi, neg_ne_zero]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (43 * Real.pi / 36) - (11 * Real.pi / 6) = -(23 * Real.pi / 36) := by ring
    rw [hdiff, Real.sin_neg, neg_ne_zero]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  · apply linearIndependent_dirVec2D_of_sin_ne_zero
    have hdiff : (11 * Real.pi / 18) - (11 * Real.pi / 6) = -(2 * Real.pi / 9 + Real.pi) := by ring
    rw [hdiff, Real.sin_neg, Real.sin_add_pi, neg_neg]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

/-- The `K = 3` benchmark `fig1Vectors` produces `6` distinct boundary angles and sectors. -/
theorem card_sectorBoundarySet_fig1Vectors :
    (sectorBoundarySet fig1Vectors).card = 6 := by
  have h := (card_sectorBoundarySet_eq_two_mul_iff fig1Vectors_ne_zero).mpr
    fig1Vectors_pairwise_linearIndependent
  simpa using h

end Papers.arxiv_2608_04133
