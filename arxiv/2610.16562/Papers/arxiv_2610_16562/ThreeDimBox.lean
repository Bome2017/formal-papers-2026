module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Girard, Alain Plagne, "The
   Davenport constant of low-dimensional boxes", arXiv:2610.16562,
   https://arxiv.org/abs/2610.16562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ZeroSum.Steinitz
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Four-Supported Davenport Constants of Three-Dimensional Integer Boxes

Three-dimensional results of Girard and Plagne (`arXiv:2610.16562v1`) on
$\mathsf{D}^{(4)}(\llbracket -m, m \rrbracket^3)$ and $\mathsf{D}(\llbracket -m, m \rrbracket^3)$:
$3 \times 4$ Cramer cofactor kernels and $4 \times 4$ Hadamard simplex determinant bounds; explicit
minimal zero-sum constructions $T(m)$ and cubic lower bounds for $m \ge 2$; discrete Euclidean ball
upper bounds and $\mathsf{D}^{(4)}(\llbracket -m, m \rrbracket^3) \sim 16 m^3$; and the exact
unit-box constant $\mathsf{D}^{(4)}(\llbracket -1, 1 \rrbracket^3) = 10$.

## Main declarations

- `signedMinor3x4`, `sum_signedMinor3x4_smul`, `sum_smul_eq_zero_iff_signedMinor3x4`,
  `borderOnes4x4`, `det_borderOnes4x4`, `sum_natAbs_signedMinor3x4_eq_natAbs_det_borderOnes4x4`,
  `natAbs_det_borderOnes4x4_le_of_mem_intEuclideanBall`,
  `natAbs_det_borderOnes4x4_le_of_mem_intSymmBox`
- `extremalSupp3DOdd`, `extremalMult3DOdd`, `extremalSupp3DEven`, `extremalMult3DEven`,
  `extremalSupp3D`, `extremalMult3D`, `extremalLen3D`, `extremalSeq3D`,
  `isMinimalZeroSumSeq_extremalSeq3D`, `supportDavenportConst_four_intSymmBox_three_ge`,
  `supportDavenportConst_four_intSymmBox_three_ge_of_odd`,
  `supportDavenportConst_four_intSymmBox_three_ge_of_even`,
  `sixteen_cube_sub_le_supportDavenportConst_four`
- `subsetDavenportConst_intSymmBox_three_ge`,
  `eventually_one_sub_mul_sixteen_cube_le_subsetDavenportConst_three`,
  `exists_isLittleO_sixteen_cube_sub_le_subsetDavenportConst_three`,
  `intSymmBox_three_subset_intEuclideanBall_ceil_sqrt_three`,
  `supportDavenportConst_four_intEuclideanBall_three_le`,
  `supportDavenportConst_four_intSymmBox_three_le`,
  `supportDavenportConst_four_intSymmBox_three_isEquivalent`,
  `tendsto_supportDavenportConst_four_intSymmBox_three_div_cube`,
  `supportDavenportConst_four_intSymmBox_three_one`

## Source correspondence

- Unit three-dimensional box (`Davenport_low_dim_boxes.tex`,
  line 205): `supportDavenportConst_four_intSymmBox_three_one`.
- `\label{thmbox3}` (`Davenport_low_dim_boxes.tex`, lines 207–219, 836–1064): `extremalSupp3DOdd`,
  `extremalMult3DOdd`, `extremalSupp3DEven`, `extremalMult3DEven`, `extremalSupp3D`,
  `extremalMult3D`, `extremalLen3D`, `extremalSeq3D`, `extremalLen3D_eq`,
  `range_extremalSeq3D_subset_intSymmBox`, `ncard_range_extremalSeq3D`,
  `isMinimalZeroSumSeq_extremalSeq3D`, `supportDavenportConst_four_intSymmBox_three_ge`,
  `supportDavenportConst_four_intSymmBox_three_ge_of_odd`,
  `supportDavenportConst_four_intSymmBox_three_ge_of_even`,
  `sixteen_cube_sub_le_supportDavenportConst_four`.
- `\label{thmbox3456}` (`Davenport_low_dim_boxes.tex`, lines 223–229):
  `subsetDavenportConst_intSymmBox_three_ge`,
  `eventually_one_sub_mul_sixteen_cube_le_subsetDavenportConst_three`,
  `exists_isLittleO_sixteen_cube_sub_le_subsetDavenportConst_three`.
- `\label{thmbox3bis}` (`Davenport_low_dim_boxes.tex`, lines 136–140, 235–241, 1068–1076):
  `intSymmBox_three_subset_intEuclideanBall_ceil_sqrt_three`,
  `supportDavenportConst_four_intEuclideanBall_three_le`,
  `supportDavenportConst_four_intSymmBox_three_le`,
  `supportDavenportConst_four_intSymmBox_three_isEquivalent`,
  `tendsto_supportDavenportConst_four_intSymmBox_three_div_cube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_16562

open PaperLib PaperLib.Set
open scoped Asymptotics

section CramerAndHadamard

/-- The $i$-th signed $3 \times 3$ minor $(-1)^i \det(s_{j \ne i})$ of `s : Fin 4 → Fin 3 → ℤ`. -/
def signedMinor3x4 (s : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : ℤ :=
  (-1) ^ (i : ℕ) * (Matrix.of (fun r j ↦ s (i.succAbove j) r)).det
theorem signedMinor3x4_def (s : Fin 4 → Fin 3 → ℤ) : signedMinor3x4 s =
    fun i : Fin 4 ↦ (-1) ^ (i : ℕ) * (Matrix.of (fun r j ↦ s (i.succAbove j) r)).det := rfl
@[grind =] theorem signedMinor3x4_apply (s : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    signedMinor3x4 s i = (-1) ^ (i : ℕ) * (Matrix.of (fun r j ↦ s (i.succAbove j) r)).det := rfl
/-- The $4 \times 4$ integer matrix obtained by prepending an all-ones top row to `s`. -/
def borderOnes4x4 (s : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun r j ↦ if h : r.1 = 0 then 1 else s j ⟨r.1 - 1, by omega⟩)
theorem borderOnes4x4_def (s : Fin 4 → Fin 3 → ℤ) :
    borderOnes4x4 s = Matrix.of (fun r j ↦ if h : r.1 = 0 then 1 else s j ⟨r.1 - 1, by omega⟩) :=
  rfl
@[simp, grind =] theorem borderOnes4x4_apply_zero (s : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    borderOnes4x4 s 0 j = 1 := rfl
@[simp, grind =] theorem borderOnes4x4_apply_succ (s : Fin 4 → Fin 3 → ℤ) (r : Fin 3) (j : Fin 4) :
    borderOnes4x4 s r.succ j = s j r := by simp [borderOnes4x4_def]
private def borderRow4x4 (v : Fin 4 → ℤ) (s : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun r j ↦ if h : r.1 = 0 then v j else s j ⟨r.1 - 1, by omega⟩)
private lemma det_borderRow4x4 (v : Fin 4 → ℤ) (s : Fin 4 → Fin 3 → ℤ) :
    (borderRow4x4 v s).det = ∑ i : Fin 4, v i * signedMinor3x4 s i := by
  rw [Matrix.det_succ_row_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (borderRow4x4 v s).submatrix Fin.succ i.succAbove =
      Matrix.of (fun r j ↦ s (i.succAbove j) r) := by ext r j; simp [borderRow4x4]
  change (-1) ^ (i : ℕ) * v i * _ = v i * signedMinor3x4 s i; rw [hsub, signedMinor3x4_apply]; ring
/-- Laplace expansion along row `0` expresses `(borderOnes4x4 s).det` as the minor sum. -/
theorem det_borderOnes4x4 (s : Fin 4 → Fin 3 → ℤ) :
    (borderOnes4x4 s).det = ∑ i : Fin 4, signedMinor3x4 s i := by
  change (borderRow4x4 (fun _ ↦ 1) s).det = _; rw [det_borderRow4x4]; simp
/-- When all four signed $3 \times 3$ minors of `s` have the same non-strict sign, the sum of their
absolute values equals `((borderOnes4x4 s).det).natAbs`. -/
theorem sum_natAbs_signedMinor3x4_eq_natAbs_det_borderOnes4x4 {s : Fin 4 → Fin 3 → ℤ}
    (hsign : (∀ i, 0 ≤ signedMinor3x4 s i) ∨ (∀ i, signedMinor3x4 s i ≤ 0)) :
    ∑ i : Fin 4, (signedMinor3x4 s i).natAbs = ((borderOnes4x4 s).det).natAbs := by
  rw [det_borderOnes4x4]; refine Nat.cast_injective (R := ℤ) ?_; push_cast
  rcases hsign with hpos | hneg
  · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hpos i)]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hpos i)
  · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ ↦ hneg i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonpos (hneg i)
/-- The signed $3 \times 3$ minors of `s` form a syzygy `∑ i, signedMinor3x4 s i • s i = 0`. -/
theorem sum_signedMinor3x4_smul (s : Fin 4 → Fin 3 → ℤ) :
    ∑ i : Fin 4, signedMinor3x4 s i • s i = 0 := by
  ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hdet := Matrix.det_zero_of_row_eq (M := borderRow4x4 (fun j ↦ s j r) s)
    (Fin.succ_ne_zero r).symm (by ext j; simp [borderRow4x4])
  rw [det_borderRow4x4] at hdet; simpa [mul_comm] using hdet
/-- **Cramer's rule for $3 \times 4$ integer matrices**: if `signedMinor3x4 s ≠ 0`, `c` satisfies
`∑ i, c i • s i = 0` iff `c` is rationally proportional to `signedMinor3x4 s`. -/
theorem sum_smul_eq_zero_iff_signedMinor3x4 {s : Fin 4 → Fin 3 → ℤ} (hs : signedMinor3x4 s ≠ 0)
    (c : Fin 4 → ℤ) :
    ∑ i, c i • s i = 0 ↔ ∃ a b : ℤ, a ≠ 0 ∧ ∀ i, a * c i = b * signedMinor3x4 s i := by
  refine ⟨fun hc ↦ ?_, fun ⟨a, b, ha, hab⟩ ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
    let A₀ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun r j ↦ s (i₀.succAbove j) r)
    have hdet_ne : A₀.det ≠ 0 := fun h0 ↦ hi₀ (by simp [signedMinor3x4_apply, A₀, h0])
    let m₀ : ℤ := signedMinor3x4 s i₀; let z : Fin 3 → ℤ :=
      fun j ↦ m₀ * c (i₀.succAbove j) - c i₀ * signedMinor3x4 s (i₀.succAbove j)
    have hmul_eq : ∀ (x : Fin 4 → ℤ), ∑ i, x i • s i = 0 →
        ∀ r : Fin 3, ∑ j : Fin 3, s (i₀.succAbove j) r * x (i₀.succAbove j) = -x i₀ * s i₀ r := by
      intro x hx r; have hxr : ∑ i : Fin 4, x i * s i r = 0 := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hx r
      rw [Fin.sum_univ_succAbove _ i₀] at hxr
      have hcomm : ∑ j : Fin 3, s (i₀.succAbove j) r * x (i₀.succAbove j) =
          ∑ j : Fin 3, x (i₀.succAbove j) * s (i₀.succAbove j) r :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have hAz : A₀.mulVec z = 0 := by
      ext r; change ∑ j : Fin 3, s (i₀.succAbove j) r * z j = 0
      have hexp : ∑ j : Fin 3, s (i₀.succAbove j) r * z j =
          m₀ * (∑ j : Fin 3, s (i₀.succAbove j) r * c (i₀.succAbove j)) -
            c i₀ * (∑ j : Fin 3, s (i₀.succAbove j) r * signedMinor3x4 s (i₀.succAbove j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [z]; ring
      rw [hexp, hmul_eq c hc r, hmul_eq (signedMinor3x4 s) (sum_signedMinor3x4_smul s) r]; ring
    have hdet_z : ∀ j : Fin 3, A₀.det * z j = 0 := fun j ↦ by
      have hmv := congrFun (Matrix.mulVec_mulVec z A₀.adjugate A₀).symm j
      rwa [hAz, Matrix.mulVec_zero, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        at hmv
    refine ⟨m₀, c i₀, hi₀, fun i ↦ ?_⟩; by_cases hii₀ : i = i₀
    · subst hii₀; ring
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hii₀
      have hzj := (mul_eq_zero.mp (hdet_z j)).resolve_left hdet_ne; dsimp [z] at hzj; linarith
  · ext r; have hsr : ∑ i : Fin 4, signedMinor3x4 s i * s i r = 0 := by
      simpa [Finset.sum_apply, smul_eq_mul] using congrFun (sum_signedMinor3x4_smul s) r
    have hmul : a * (∑ i : Fin 4, c i * s i r) = b * ∑ i : Fin 4, signedMinor3x4 s i * s i r := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hab i, mul_assoc]
    rw [hsr, mul_zero] at hmul
    simpa [Finset.sum_apply, smul_eq_mul] using (mul_eq_zero.mp hmul).resolve_left ha
/-- For minimal zero-sum `seqOfMultiplicity s μ` with `∀ i, 1 ≤ μ i` and `signedMinor3x4 s ≠ 0`,
the minor gcd `g` is positive and satisfies `g * ∑ i, μ i = ((borderOnes4x4 s).det).natAbs`. -/
theorem gcd_mul_sum_eq_natAbs_det_borderOnes4x4 {s : Fin 4 → Fin 3 → ℤ} (hs : signedMinor3x4 s ≠ 0)
    {μ : Fin 4 → ℕ} (hμ : ∀ i, 1 ≤ μ i) (hmin : IsMinimalZeroSumSeq (seqOfMultiplicity s μ)) :
    let g : ℕ := (Finset.univ : Finset (Fin 4)).gcd (fun i ↦ (signedMinor3x4 s i).natAbs)
    0 < g ∧ g * ∑ i, μ i = ((borderOnes4x4 s).det).natAbs ∧
      ∑ i, μ i ≤ ((borderOnes4x4 s).det).natAbs := by
  intro g; obtain ⟨hg_pos, hsign_strict, _, _, hmul⟩ :=
    eq_div_gcd_of_isMinimalZeroSumSeq_ratKernel hs (sum_smul_eq_zero_iff_signedMinor3x4 hs) hμ hmin
  have hdet_eq : g * ∑ i, μ i = ((borderOnes4x4 s).det).natAbs := hmul.trans
    (sum_natAbs_signedMinor3x4_eq_natAbs_det_borderOnes4x4
      (hsign_strict.imp (fun h i ↦ (h i).le) (fun h i ↦ (h i).le)))
  exact ⟨hg_pos, hdet_eq, (one_mul (∑ i, μ i)).symm.trans_le
    ((Nat.mul_le_mul_right _ hg_pos).trans_eq hdet_eq)⟩
private noncomputable def scaledBorderCol (c : ℝ) (s : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun r : Fin 4 ↦ if h : r.1 = 0 then c else (s j ⟨r.1 - 1, by omega⟩ : ℝ))
private lemma det_scaledBorderCol (c : ℝ) (s : Fin 4 → Fin 3 → ℤ) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (scaledBorderCol c s) =
      c * ((borderOnes4x4 s).det : ℝ) := by
  rw [Module.Basis.det_apply]
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun r : Fin 4 ↦ if r.1 = 0 then c else 1)
  have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix (scaledBorderCol c s) =
      D * (Int.castRingHom ℝ).mapMatrix (borderOnes4x4 s) := by
    ext r j; rw [Module.Basis.toMatrix_apply, Matrix.diagonal_mul]
    change (if h : r.1 = 0 then c else (s j ⟨r.1 - 1, _⟩ : ℝ)) =
      (if r.1 = 0 then c else 1) * (borderOnes4x4 s r j : ℝ)
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;> simp
  have hD : D.det = c := by rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp
  rw [hM, Matrix.det_mul, hD, ← (Int.castRingHom ℝ).map_det]; rfl
private lemma norm_sq_scaledBorderCol (c : ℝ) (s : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    ‖scaledBorderCol c s j‖ ^ 2 = c ^ 2 + ∑ r : Fin 3, (s j r : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [scaledBorderCol]
private lemma mul_natAbs_det_borderOnes4x4_le_prod_norm (c : ℝ) (hc : 0 ≤ c)
    (s : Fin 4 → Fin 3 → ℤ) :
    c * (((borderOnes4x4 s).det).natAbs : ℝ) ≤ ∏ j : Fin 4, ‖scaledBorderCol c s j‖ := by
  have hhad := OrthonormalBasis.norm_det_le_prod_norm (EuclideanSpace.basisFun (Fin 4) ℝ)
    (scaledBorderCol c s)
  rwa [det_scaledBorderCol, norm_mul, Real.norm_of_nonneg hc, Real.norm_eq_abs,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hhad
private lemma mul_natAbs_det_le_pow_of_sum_sq_le {s : Fin 4 → Fin 3 → ℤ} {c B : ℝ} (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hsq : ∀ j, c ^ 2 + ∑ r : Fin 3, (s j r : ℝ) ^ 2 ≤ B ^ 2) :
    c * (((borderOnes4x4 s).det).natAbs : ℝ) ≤ B ^ 4 :=
  (mul_natAbs_det_borderOnes4x4_le_prod_norm c hc s).trans <|
    (by gcongr with j; exact (abs_le_of_sq_le_sq'
      (by rw [norm_sq_scaledBorderCol]; exact hsq j) hB).2 :
      ∏ j : Fin 4, ‖scaledBorderCol c s j‖ ≤ ∏ _ : Fin 4, B).trans_eq (by simp)
private lemma det_borderOnes4x4_eq_zero_of_eq_zero {s : Fin 4 → Fin 3 → ℤ}
    (hs0 : ∀ j r, s j r = 0) : (borderOnes4x4 s).det = 0 :=
  Matrix.det_zero_of_row_eq (i := (0 : Fin 3).succ) (j := (1 : Fin 3).succ) (by decide)
    (by ext j; rw [borderOnes4x4_apply_succ, borderOnes4x4_apply_succ, hs0, hs0])
/-- **Hadamard simplex determinant bound over the discrete Euclidean ball**. -/
theorem natAbs_det_borderOnes4x4_le_of_mem_intEuclideanBall {s : Fin 4 → Fin 3 → ℤ} {R : ℕ}
    (hs : ∀ j, s j ∈ Set.intEuclideanBall 3 R) :
    (((borderOnes4x4 s).det).natAbs : ℝ) ≤ (16 / (3 * Real.sqrt 3)) * (R : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · simp [det_borderOnes4x4_eq_zero_of_eq_zero fun j r ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun k _ ↦ sq_nonneg (s j k)) (Finset.mem_univ r)).trans
        (by simpa using hs j)) (sq_nonneg _))]
  · have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let c : ℝ := (R : ℝ) / Real.sqrt 3; let B : ℝ := (2 / Real.sqrt 3) * (R : ℝ)
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hR_pos) hsqrt3_pos
    have hprod_le := mul_natAbs_det_le_pow_of_sum_sq_le (s := s) (c := c) (B := B)
      hc_pos.le (by positivity) fun j ↦ by
        have hball : ∑ r : Fin 3, (s j r : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hs j
        have hcB : c ^ 2 + (R : ℝ) ^ 2 = B ^ 2 := by
          dsimp [c, B]; rw [mul_pow, div_pow, div_pow, hsq3]; ring
        linarith
    have hB4 : B ^ 4 = c * ((16 / (3 * Real.sqrt 3)) * (R : ℝ) ^ 3) := by
      dsimp [c, B]; field_simp [hsqrt3_pos.ne']; rw [hsq3]; ring
    exact le_of_mul_le_mul_left (hprod_le.trans_eq hB4) hc_pos
/-- **Hadamard simplex determinant bound over the symmetric integer box**. -/
theorem natAbs_det_borderOnes4x4_le_of_mem_intSymmBox {s : Fin 4 → Fin 3 → ℤ} {m : ℕ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 m) :
    ((borderOnes4x4 s).det).natAbs ≤ 16 * m ^ 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hs0 : ∀ j r, s j r = 0 := fun j r ↦ by obtain ⟨h1, h2⟩ := hs j r; simp at h1 h2; omega
    simp [det_borderOnes4x4_eq_zero_of_eq_zero hs0]
  · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hprod := mul_natAbs_det_le_pow_of_sum_sq_le (s := s) (c := (m : ℝ)) (B := 2 * (m : ℝ))
      hm_real.le (by positivity) fun j ↦ by
        have hcoord : ∀ r : Fin 3, (s j r : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := fun r ↦ by
          obtain ⟨h1, h2⟩ := hs j r
          nlinarith [show -(m : ℝ) ≤ s j r by exact_mod_cast h1,
            show (s j r : ℝ) ≤ m by exact_mod_cast h2]
        rw [Fin.sum_univ_three]; nlinarith [hcoord 0, hcoord 1, hcoord 2]
    have hB4 : (2 * (m : ℝ)) ^ 4 = (m : ℝ) * ((16 * m ^ 3 : ℕ) : ℝ) := by push_cast; ring
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hprod.trans_eq hB4) hm_real)

end CramerAndHadamard

section ExtremalConstruction

/-- The $4$-element support tuple in $\llbracket -m, m \rrbracket^3$ for odd $m$. -/
def extremalSupp3DOdd (m : ℕ) : Fin 4 → Fin 3 → ℤ :=
  ![![-(m : ℤ), -(m : ℤ), -(m : ℤ)], ![-(m : ℤ), (m : ℤ) - 1, (m : ℤ)],
    ![(m : ℤ), -(m : ℤ), (m : ℤ) - 2], ![(m : ℤ) - 1, (m : ℤ), -(m : ℤ)]]
theorem extremalSupp3DOdd_def (m : ℕ) : extremalSupp3DOdd m =
    ![![-(m : ℤ), -(m : ℤ), -(m : ℤ)], ![-(m : ℤ), (m : ℤ) - 1, (m : ℤ)],
      ![(m : ℤ), -(m : ℤ), (m : ℤ) - 2], ![(m : ℤ) - 1, (m : ℤ), -(m : ℤ)]] := rfl
/-- Multiplicity tuple for `extremalSupp3DOdd m`. -/
def extremalMult3DOdd (m : ℕ) : Fin 4 → ℕ :=
  ![4 * m ^ 3 - 8 * m ^ 2 + 5 * m - 2, 4 * m ^ 3 - 2 * m ^ 2 + 2 * m,
    4 * m ^ 3 - 2 * m ^ 2 + m, 4 * m ^ 3 - 4 * m ^ 2 + 2 * m]
theorem extremalMult3DOdd_def (m : ℕ) : extremalMult3DOdd m =
    ![4 * m ^ 3 - 8 * m ^ 2 + 5 * m - 2, 4 * m ^ 3 - 2 * m ^ 2 + 2 * m,
      4 * m ^ 3 - 2 * m ^ 2 + m, 4 * m ^ 3 - 4 * m ^ 2 + 2 * m] := rfl
/-- The $4$-element support tuple in $\llbracket -m, m \rrbracket^3$ for even $m$. -/
def extremalSupp3DEven (m : ℕ) : Fin 4 → Fin 3 → ℤ :=
  ![![-(m : ℤ), -(m : ℤ), -(m : ℤ)], ![-(m : ℤ), (m : ℤ) - 1, (m : ℤ)],
    ![(m : ℤ), -((m : ℤ) - 1), (m : ℤ) - 1], ![(m : ℤ) - 1, (m : ℤ), -(m : ℤ)]]
theorem extremalSupp3DEven_def (m : ℕ) : extremalSupp3DEven m =
    ![![-(m : ℤ), -(m : ℤ), -(m : ℤ)], ![-(m : ℤ), (m : ℤ) - 1, (m : ℤ)],
      ![(m : ℤ), -((m : ℤ) - 1), (m : ℤ) - 1], ![(m : ℤ) - 1, (m : ℤ), -(m : ℤ)]] := rfl
/-- Multiplicity tuple for `extremalSupp3DEven m`. -/
def extremalMult3DEven (m : ℕ) : Fin 4 → ℕ :=
  ![4 * m ^ 3 - 6 * m ^ 2 + 4 * m - 1, 4 * m ^ 3 - 4 * m ^ 2 + 2 * m,
    4 * m ^ 3 - 2 * m ^ 2 + m, 4 * m ^ 3 - 4 * m ^ 2 + m]
theorem extremalMult3DEven_def (m : ℕ) : extremalMult3DEven m =
    ![4 * m ^ 3 - 6 * m ^ 2 + 4 * m - 1, 4 * m ^ 3 - 4 * m ^ 2 + 2 * m,
      4 * m ^ 3 - 2 * m ^ 2 + m, 4 * m ^ 3 - 4 * m ^ 2 + m] := rfl
/-- Unified $4$-element support tuple in $\llbracket -m, m \rrbracket^3$ dispatching on `Odd m`. -/
def extremalSupp3D (m : ℕ) : Fin 4 → Fin 3 → ℤ :=
  if Odd m then extremalSupp3DOdd m else extremalSupp3DEven m
theorem extremalSupp3D_def (m : ℕ) :
    extremalSupp3D m = if Odd m then extremalSupp3DOdd m else extremalSupp3DEven m := rfl
/-- Unified multiplicity tuple for `extremalSupp3D m` dispatching on `Odd m`. -/
def extremalMult3D (m : ℕ) : Fin 4 → ℕ :=
  if Odd m then extremalMult3DOdd m else extremalMult3DEven m
theorem extremalMult3D_def (m : ℕ) :
    extremalMult3D m = if Odd m then extremalMult3DOdd m else extremalMult3DEven m := rfl
/-- Total length `∑ i : Fin 4, extremalMult3D m i` of `extremalSeq3D m`. -/
def extremalLen3D (m : ℕ) : ℕ := ∑ i : Fin 4, extremalMult3D m i
theorem extremalLen3D_def (m : ℕ) : extremalLen3D m = ∑ i : Fin 4, extremalMult3D m i := rfl
/-- The constructed $4$-support sequence $T(m)$ in $\llbracket -m, m \rrbracket^3$. -/
def extremalSeq3D (m : ℕ) : Fin (extremalLen3D m) → Fin 3 → ℤ :=
  seqOfMultiplicity (extremalSupp3D m) (extremalMult3D m)
theorem extremalSeq3D_def (m : ℕ) :
    extremalSeq3D m = seqOfMultiplicity (extremalSupp3D m) (extremalMult3D m) := rfl
private lemma cast_extremalMult3DOdd {m : ℕ} (hm : 2 ≤ m) : (fun i ↦ (extremalMult3DOdd m i : ℤ)) =
      ![4 * (m : ℤ) ^ 3 - 8 * (m : ℤ) ^ 2 + 5 * (m : ℤ) - 2,
        4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 + 2 * (m : ℤ),
        4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 + (m : ℤ),
        4 * (m : ℤ) ^ 3 - 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ)] := by
  have h8 : 8 * m ^ 2 ≤ 4 * m ^ 3 := by nlinarith
  funext i; fin_cases i <;> simp only [extremalMult3DOdd_def, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    [rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h8];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)]] <;> (push_cast; ring)
private lemma cast_extremalMult3DEven {m : ℕ} (hm : 2 ≤ m) :
    (fun i ↦ (extremalMult3DEven m i : ℤ)) = ![4 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 + 4 * (m : ℤ) - 1,
        4 * (m : ℤ) ^ 3 - 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ),
        4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 + (m : ℤ),
        4 * (m : ℤ) ^ 3 - 4 * (m : ℤ) ^ 2 + (m : ℤ)] := by
  have h6 : 6 * m ^ 2 ≤ 4 * m ^ 3 := by nlinarith
  funext i; fin_cases i <;> simp only [extremalMult3DEven_def, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    [rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h6];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)];
     rw [Nat.cast_add, Nat.cast_sub (by nlinarith)]] <;> (push_cast; ring)
private lemma one_le_extremalMult3D {m : ℕ} (hm : 2 ≤ m) (i : Fin 4) : 1 ≤ extremalMult3D m i := by
  refine Nat.cast_le (α := ℤ).mp ?_; rw [Nat.cast_one]
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hm_cube : 2 * (m : ℤ) ^ 2 ≤ (m : ℤ) ^ 3 := by nlinarith [sq_nonneg (m : ℤ)]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rw [extremalMult3D_def]; split_ifs
  · have hc := cast_extremalMult3DOdd hm; rcases hi4 with rfl | rfl | rfl | rfl <;>
      [have h := congrFun hc 0; have h := congrFun hc 1;
       have h := congrFun hc 2; have h := congrFun hc 3] <;>
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; rw [h];
        nlinarith)
  · have hc := cast_extremalMult3DEven hm; rcases hi4 with rfl | rfl | rfl | rfl <;>
      [have h := congrFun hc 0; have h := congrFun hc 1;
       have h := congrFun hc 2; have h := congrFun hc 3] <;>
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; rw [h];
        nlinarith)
/-- For `2 ≤ m`, `signedMinor3x4 (extremalSupp3D m) i = (extremalMult3D m i : ℤ)`. -/
theorem signedMinor3x4_extremalSupp3D {m : ℕ} (hm : 2 ≤ m) (i : Fin 4) :
    signedMinor3x4 (extremalSupp3D m) i = (extremalMult3D m i : ℤ) := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [extremalSupp3D_def, extremalMult3D_def]; split_ifs
  · rw [congrFun (cast_extremalMult3DOdd hm) i, signedMinor3x4_apply, Matrix.det_fin_three]
    fin_cases i <;> (dsimp [Fin.succAbove]; simp [extremalSupp3DOdd_def, h3]; ring)
  · rw [congrFun (cast_extremalMult3DEven hm) i, signedMinor3x4_apply, Matrix.det_fin_three]
    fin_cases i <;> (dsimp [Fin.succAbove]; simp [extremalSupp3DEven_def, h3]; ring)
/-- Explicit polynomial formula for `extremalLen3D m` when `2 ≤ m`. -/
theorem extremalLen3D_eq {m : ℕ} (hm : 2 ≤ m) :
    extremalLen3D m = if Odd m then 16 * m ^ 3 - 16 * m ^ 2 + 10 * m - 2
      else 16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1 := by
  refine Nat.cast_injective (R := ℤ) ?_; have h16 : 16 * m ^ 2 ≤ 16 * m ^ 3 := by nlinarith
  rw [extremalLen3D_def, extremalMult3D_def, Nat.cast_sum]; split_ifs
  · change ∑ i : Fin 4, (fun k ↦ (extremalMult3DOdd m k : ℤ)) i = _
    rw [cast_extremalMult3DOdd hm, Fin.sum_univ_four, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_sub h16]; simp; ring
  · change ∑ i : Fin 4, (fun k ↦ (extremalMult3DEven m k : ℤ)) i = _
    rw [cast_extremalMult3DEven hm, Fin.sum_univ_four, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_sub h16]; simp; ring
/-- For `2 ≤ m`, every term of `extremalSeq3D m` belongs to `Set.intSymmBox 3 m`. -/
theorem range_extremalSeq3D_subset_intSymmBox {m : ℕ} (hm : 2 ≤ m) :
    Set.range (extremalSeq3D m) ⊆ Set.intSymmBox 3 m := by
  refine (range_seqOfMultiplicity_subset _ _).trans fun _ ⟨i, hi⟩ j ↦ ?_
  subst hi; rw [extremalSupp3D_def, Set.mem_Icc]; split_ifs <;> fin_cases i <;> fin_cases j <;>
    simp [extremalSupp3DOdd_def, extremalSupp3DEven_def] <;> omega
/-- For `2 ≤ m`, the support of `extremalSeq3D m` has exact cardinality `4`. -/
theorem ncard_range_extremalSeq3D {m : ℕ} (hm : 2 ≤ m) :
    (Set.range (extremalSeq3D m)).ncard = 4 := by
  refine ncard_range_seqOfMultiplicity ?_ (one_le_extremalMult3D hm)
  intro i₁ i₂ heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  rw [extremalSupp3D_def] at h0 h1; split_ifs at h0 h1 <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [extremalSupp3DOdd_def, extremalSupp3DEven_def] at h0 h1 ⊢ <;> omega
/-- For `2 ≤ m`, the four multiplicities `extremalMult3D m i` have greatest common divisor `1`. -/
theorem gcd_extremalMult3D {m : ℕ} (hm : 2 ≤ m) :
    (Finset.univ : Finset (Fin 4)).gcd (extremalMult3D m) = 1 := by
  let g : ℕ := (Finset.univ : Finset (Fin 4)).gcd (extremalMult3D m)
  have hdvd : ∀ i : Fin 4, (g : ℤ) ∣ (extremalMult3D m i : ℤ) := fun i ↦
    Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  rw [extremalMult3D_def] at hdvd; by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte] at hdvd; have hc := cast_extremalMult3DOdd hm
    have hk0 := congrFun hc 0; have hk1 := congrFun hc 1; have hk2 := congrFun hc 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 hk2
    have hdvd_m : g ∣ m := Int.natCast_dvd_natCast.mp <| by
      rw [show (m : ℤ) = (extremalMult3DOdd m 1 : ℤ) - (extremalMult3DOdd m 2 : ℤ) by
        rw [hk1, hk2]; ring]; exact dvd_sub (hdvd 1) (hdvd 2)
    have h2_int : (g : ℤ) ∣ (2 : ℤ) := by
      rw [show (2 : ℤ) = (4 * (m : ℤ) ^ 2 - 8 * (m : ℤ) + 5) *
          ((extremalMult3DOdd m 1 : ℤ) - (extremalMult3DOdd m 2 : ℤ)) -
          (extremalMult3DOdd m 0 : ℤ) by rw [hk0, hk1, hk2]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub (hdvd 1) (hdvd 2)) _) (hdvd 0)
    rcases (Nat.dvd_prime Nat.prime_two).mp (by simpa using Int.natAbs_dvd_natAbs.mpr h2_int) with
      hg1 | hg2
    · exact hg1
    · rcases hodd with ⟨t, rfl⟩; rw [hg2] at hdvd_m; omega
  · simp only [hodd, ↓reduceIte] at hdvd; have hc := cast_extremalMult3DEven hm
    have hk0 := congrFun hc 0; have hk1 := congrFun hc 1; have hk3 := congrFun hc 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 hk3
    have h1_int : (g : ℤ) ∣ (1 : ℤ) := by
      rw [show (1 : ℤ) = (4 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 4) *
          ((extremalMult3DEven m 1 : ℤ) - (extremalMult3DEven m 3 : ℤ)) -
          (extremalMult3DEven m 0 : ℤ) by rw [hk0, hk1, hk3]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub (hdvd 1) (hdvd 3)) _) (hdvd 0)
    exact Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr h1_int)
/-- For every `m ≥ 2`, `extremalSeq3D m` is a minimal zero-sum sequence in `Fin 3 → ℤ`. -/
theorem isMinimalZeroSumSeq_extremalSeq3D {m : ℕ} (hm : 2 ≤ m) :
    IsMinimalZeroSumSeq (extremalSeq3D m) := by
  let r : Fin 4 → ℤ := fun i ↦ (extremalMult3D m i : ℤ)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ Nat.cast_pos.mpr (one_le_extremalMult3D hm i)
  have hr_eq : signedMinor3x4 (extremalSupp3D m) = r := funext (signedMinor3x4_extremalSupp3D hm)
  have hs_ne : signedMinor3x4 (extremalSupp3D m) ≠ 0 :=
    fun h0 ↦ (hr_pos 0).ne' (congrFun (hr_eq.symm.trans h0) 0)
  have hnat : (fun i ↦ (r i).natAbs) = extremalMult3D m := funext fun _ ↦ Int.natAbs_natCast _
  have hker := sum_smul_eq_zero_iff_signedMinor3x4 hs_ne; rw [hr_eq] at hker
  have hmin := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_ratKernel (v := extremalSupp3D m)
    hr_pos (hnat.symm ▸ gcd_extremalMult3D hm) hker
  rwa [hnat] at hmin
/-- **Four-supported Davenport lower bound for three-dimensional boxes** for `m ≥ 2`. -/
theorem supportDavenportConst_four_intSymmBox_three_ge {m : ℕ} (hm : 2 ≤ m) :
    (if Odd m then 16 * m ^ 3 - 16 * m ^ 2 + 10 * m - 2 else 16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1) ≤
      supportDavenportConst 4 (Set.intSymmBox 3 m) := by
  rw [← extremalLen3D_eq hm]
  have hlen_pos : 1 ≤ extremalLen3D m := by
    rw [extremalLen3D_def, Fin.sum_univ_four]; have := one_le_extremalMult3D hm 0; omega
  exact (isMinimalZeroSumSeq_extremalSeq3D hm).le_supportDavenportConst hlen_pos
    (range_extremalSeq3D_subset_intSymmBox hm) (ncard_range_extremalSeq3D hm)
    (Set.finite_intSymmBox 3 m)
/-- Odd-radius specialization for `m ≥ 2`. -/
theorem supportDavenportConst_four_intSymmBox_three_ge_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    16 * m ^ 3 - 16 * m ^ 2 + 10 * m - 2 ≤ supportDavenportConst 4 (Set.intSymmBox 3 m) := by
  simpa [hodd] using supportDavenportConst_four_intSymmBox_three_ge hm
/-- Even-radius specialization for `m ≥ 2`. -/
theorem supportDavenportConst_four_intSymmBox_three_ge_of_even {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) :
    16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1 ≤ supportDavenportConst 4 (Set.intSymmBox 3 m) := by
  simpa [Nat.not_odd_iff_even.mpr heven] using supportDavenportConst_four_intSymmBox_three_ge hm
/-- Uniform parity-independent lower bound for `m ≥ 2`. -/
theorem sixteen_cube_sub_le_supportDavenportConst_four {m : ℕ} (hm : 2 ≤ m) :
    16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1 ≤ supportDavenportConst 4 (Set.intSymmBox 3 m) := by
  refine le_trans ?_ (supportDavenportConst_four_intSymmBox_three_ge hm)
  have h16 : 16 * m ^ 2 ≤ 16 * m ^ 3 := by nlinarith
  split_ifs <;> omega

end ExtremalConstruction

section SubsetDavenportLowerBounds

/-- **Subset Davenport lower bound for three-dimensional boxes** for `m ≥ 2`. -/
theorem subsetDavenportConst_intSymmBox_three_ge {m : ℕ} (hm : 2 ≤ m) :
    (if Odd m then 16 * m ^ 3 - 16 * m ^ 2 + 10 * m - 2 else 16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1) ≤
      subsetDavenportConst (Set.intSymmBox 3 m) :=
  (supportDavenportConst_four_intSymmBox_three_ge hm).trans
    (supportDavenportConst_le_subsetDavenportConst 4 (Set.finite_intSymmBox 3 m))
private lemma sixteen_cube_sub_sq_le_cast_supportDavenportConst {m : ℕ} (hm : 2 ≤ m) :
    16 * (m : ℝ) ^ 3 - 16 * (m : ℝ) ^ 2 ≤ (supportDavenportConst 4 (Set.intSymmBox 3 m) : ℝ) := by
  have h16 : 16 * m ^ 2 ≤ 16 * m ^ 3 := by nlinarith
  have hcast := Nat.cast_le (α := ℝ).mpr
    ((by omega : 16 * m ^ 3 - 16 * m ^ 2 ≤ 16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1).trans
      (sixteen_cube_sub_le_supportDavenportConst_four hm))
  rwa [Nat.cast_sub h16, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at hcast
private lemma sixteen_sq_isLittleO_sixteen_cube :
    (fun m : ℕ ↦ 16 * (m : ℝ) ^ 2) =o[Filter.atTop] (fun m : ℕ ↦ 16 * (m : ℝ) ^ 3) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Filter.eventually_ge_atTop (⌈1 / c⌉₊ + 1)] with m hm
  have hm_ge : (1 / c : ℝ) ≤ (m : ℝ) :=
    (Nat.le_ceil (1 / c)).trans (by exact_mod_cast le_trans (Nat.le_succ _) hm)
  have h1 : 1 ≤ c * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_ge hc.le; rwa [mul_one_div_cancel hc.ne'] at hmul
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (m : ℝ)]
/-- **Asymptotic $(1 - \varepsilon)$ lower bound** on
`subsetDavenportConst (Set.intSymmBox 3 m)`. -/
theorem eventually_one_sub_mul_sixteen_cube_le_subsetDavenportConst_three {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 - ε) * (16 * (m : ℝ) ^ 3) ≤ (subsetDavenportConst (Set.intSymmBox 3 m) : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (max 2 (⌈1 / ε⌉₊ + 1))] with m hm
  have hge : (1 / ε : ℝ) ≤ (m : ℝ) := (Nat.le_ceil (1 / ε)).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_of_max_le_right hm))
  have h1 : 1 ≤ ε * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hge hε.le; rwa [mul_one_div_cancel hε.ne'] at hmul
  have hlo := (sixteen_cube_sub_sq_le_cast_supportDavenportConst (le_of_max_le_left hm)).trans
    (Nat.cast_le.mpr (supportDavenportConst_le_subsetDavenportConst 4 (Set.finite_intSymmBox 3 m)))
  nlinarith [sq_nonneg (m : ℝ)]
/-- **Little-`o` remainder lower bound** on `subsetDavenportConst (Set.intSymmBox 3 m)`. -/
theorem exists_isLittleO_sixteen_cube_sub_le_subsetDavenportConst_three :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun m : ℕ ↦ 16 * (m : ℝ) ^ 3) ∧
      ∀ m : ℕ, 2 ≤ m → 16 * (m : ℝ) ^ 3 - r m ≤ (subsetDavenportConst (Set.intSymmBox 3 m) : ℝ) :=
  ⟨fun m ↦ 16 * (m : ℝ) ^ 2, sixteen_sq_isLittleO_sixteen_cube, fun m hm ↦
    (sixteen_cube_sub_sq_le_cast_supportDavenportConst hm).trans (Nat.cast_le.mpr
      (supportDavenportConst_le_subsetDavenportConst 4 (Set.finite_intSymmBox 3 m)))⟩

end SubsetDavenportLowerBounds

section UpperBoundsAndAsymptotics

private def cross3Int (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
private lemma det_eq_dot_cross3Int (u v w : Fin 3 → ℤ) :
    (Matrix.of (fun r (j : Fin 3) ↦ (![u, v, w] j) r)).det =
      ∑ r : Fin 3, cross3Int u v r * w r := by
  rw [Matrix.det_fin_three, Fin.sum_univ_three]; dsimp [cross3Int]; ring
private lemma exists_orthogonal_of_signedMinor3x4_eq_zero {s : Fin 4 → Fin 3 → ℤ}
    (hs0 : signedMinor3x4 s = 0) :
    ∃ n : Fin 3 → ℤ, n ≠ 0 ∧ ∀ k : Fin 4, ∑ r : Fin 3, n r * s k r = 0 := by
  have hdet0 : ∀ i : Fin 4, ∑ r : Fin 3,
      cross3Int (s (i.succAbove 0)) (s (i.succAbove 1)) r * s (i.succAbove 2) r = 0 := fun i ↦ by
    have hi : signedMinor3x4 s i = 0 := congrFun hs0 i; rw [signedMinor3x4_apply, mul_eq_zero] at hi
    have hmat : Matrix.of (fun r j ↦ s (i.succAbove j) r) = Matrix.of (fun r (j : Fin 3) ↦
        (![s (i.succAbove 0), s (i.succAbove 1), s (i.succAbove 2)] j) r) := by
      ext r j; fin_cases j <;> rfl
    have hd := hi.resolve_left (pow_ne_zero _ (by decide)); rwa [hmat, det_eq_dot_cross3Int] at hd
  have h0 := hdet0 0; have h1 := hdet0 1; have h2 := hdet0 2; have h3 := hdet0 3
  rw [Fin.sum_univ_three] at h0 h1 h2 h3; dsimp [Fin.succAbove, cross3Int] at h0 h1 h2 h3
  have hcross_orth : ∀ j₁ j₂ k : Fin 4, ∑ r : Fin 3, cross3Int (s j₁) (s j₂) r * s k r = 0 := by
    intro j₁ j₂ k; rw [Fin.sum_univ_three]
    by_cases h1k : j₁ = k
    · subst h1k; dsimp [cross3Int]; ring
    · by_cases h2k : j₂ = k
      · subst h2k; dsimp [cross3Int]; ring
      · by_cases h12 : j₁ = j₂
        · subst h12; dsimp [cross3Int]; ring
        · fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k <;>
            first | contradiction | (dsimp [cross3Int]; linarith)
  by_cases hex_cross : ∃ j₁ j₂ : Fin 4, cross3Int (s j₁) (s j₂) ≠ 0
  · obtain ⟨j₁, j₂, hne⟩ := hex_cross; exact ⟨cross3Int (s j₁) (s j₂), hne, hcross_orth j₁ j₂⟩
  · push Not at hex_cross; by_cases hall0 : ∀ j : Fin 4, s j = 0
    · exact ⟨![1, 0, 0], fun h ↦ by simpa using congrFun h 0, fun k ↦ by simp [hall0 k]⟩
    · push Not at hall0; obtain ⟨j₀, hj₀⟩ := hall0; by_cases h01 : s j₀ 0 ≠ 0 ∨ s j₀ 1 ≠ 0
      · refine ⟨![-s j₀ 1, s j₀ 0, 0], fun h ↦ h01.elim
          (fun hne ↦ hne (by simpa using congrFun h 1))
          (fun hne ↦ hne (by simpa using congrFun h 0)), fun k ↦ ?_⟩
        have hc2 := congrFun (hex_cross j₀ k) 2
        rw [Fin.sum_univ_three]; dsimp [cross3Int] at hc2 ⊢; linarith
      · push Not at h01
        have h2_ne : s j₀ 2 ≠ 0 := fun h20 ↦ hj₀ (funext fun r ↦ by
          fin_cases r <;> [exact h01.1; exact h01.2; exact h20])
        refine ⟨![0, -s j₀ 2, s j₀ 1], fun h ↦ h2_ne (by simpa using congrFun h 1), fun k ↦ ?_⟩
        have hc0 := congrFun (hex_cross j₀ k) 0
        rw [Fin.sum_univ_three]; dsimp [cross3Int] at hc0 ⊢; linarith
private lemma supportDavenportConst_four_cases {X : Set (Fin 3 → ℤ)} (hX : X.Finite) (m : ℕ)
    (hbox : X ⊆ Set.intSymmBox 3 m) {B : ℝ} (hB0 : 0 ≤ B)
    (hrank2 : (subsetDavenportConst (Set.intSymmBox 2 m) : ℝ) ≤ B)
    (hrank3 : ∀ (s : Fin 4 → Fin 3 → ℤ) (μ : Fin 4 → ℕ),
      (∀ j, s j ∈ X) → signedMinor3x4 s ≠ 0 → (∀ i, 1 ≤ μ i) →
      IsMinimalZeroSumSeq (seqOfMultiplicity s μ) → ((∑ i, μ i : ℕ) : ℝ) ≤ B) :
    (supportDavenportConst 4 X : ℝ) ≤ B := by
  set ℓ := supportDavenportConst 4 X; rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · simpa [h0] using hB0
  · obtain ⟨a, haX, hcard, ha⟩ := exists_isMinimalZeroSumSeq_supportDavenportConst hX hpos
    obtain ⟨s, μ, e, _, hrange_s, hμ, ha_eq⟩ := exists_equiv_seqOfMultiplicity_of_ncard_range hcard
    have hcomp : a ∘ e.symm = seqOfMultiplicity s μ := funext fun r ↦ by simp [ha_eq (e.symm r)]
    have hmin_s : IsMinimalZeroSumSeq (seqOfMultiplicity s μ) := by
      rw [← hcomp, isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
      have ha' := isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha
      refine ⟨?_, fun I hI hsum ↦ ?_⟩
      · rw [isZeroSumSeq_iff] at ha' ⊢
        simpa [Function.comp_apply, Equiv.sum_comp e.symm a] using ha'.1
      · have hI' : (I.image e.symm).Nonempty := hI.image _
        have hsum' : ∑ j ∈ I.image e.symm, a j = 0 := by
          rw [Finset.sum_image (fun x _ y _ hxy ↦ e.symm.injective hxy)]
          exact hsum
        have huniv := ha'.2 _ hI' hsum'
        ext i
        simp only [Finset.mem_univ, iff_true]
        have hi : e.symm i ∈ I.image e.symm := huniv ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp hi with ⟨k, hk, hki⟩
        rwa [← e.symm.injective hki]
    by_cases hminor : signedMinor3x4 s = 0
    · obtain ⟨n, hn, horth_s⟩ := exists_orthogonal_of_signedMinor3x4_eq_zero hminor
      have horth_a : ∀ i, ∑ r, n r * a i r = 0 := fun i ↦ by
        obtain ⟨k, hk⟩ : a i ∈ Set.range s := hrange_s.symm ▸ ⟨i, rfl⟩; rw [← hk]; exact horth_s k
      exact (Nat.cast_le.mpr (le_subsetDavenportConst_of_orthogonal_intSymmBox hpos
        (haX.trans hbox) ha hn horth_a)).trans hrank2
    · rw [show ℓ = ∑ i, μ i by simpa using Fintype.card_congr e]
      exact hrank3 s μ (fun j ↦ haX (hrange_s ▸ ⟨j, rfl⟩)) hminor hμ hmin_s
/-- Every point of `Set.intSymmBox 3 m` belongs to `Set.intEuclideanBall 3 ⌈Real.sqrt 3 * m⌉₊`. -/
theorem intSymmBox_three_subset_intEuclideanBall_ceil_sqrt_three (m : ℕ) :
    Set.intSymmBox 3 m ⊆ Set.intEuclideanBall 3 ⌈Real.sqrt 3 * (m : ℝ)⌉₊ := by
  refine Set.intSymmBox_subset_intEuclideanBall_of_le (Nat.cast_le (α := ℝ).mp ?_)
  have hsq := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (Real.sqrt 3 * (m : ℝ))) 2
  have hlhs : ((3 * m ^ 2 : ℕ) : ℝ) = (Real.sqrt 3 * (m : ℝ)) ^ 2 := by
    push_cast; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hlhs]; exact_mod_cast hsq
/-- **Upper bound on $\mathsf{D}^{(4)}(\mathcal{B}^{(3)}_R)$** for every radius `R : ℕ`. -/
theorem supportDavenportConst_four_intEuclideanBall_three_le (R : ℕ) :
    (supportDavenportConst 4 (Set.intEuclideanBall 3 R) : ℝ) ≤
      max ((6 * (R : ℝ) + 1) ^ 2) ((16 / (3 * Real.sqrt 3)) * (R : ℝ) ^ 3) := by
  refine supportDavenportConst_four_cases (Set.finite_intEuclideanBall 3 R) R
    (Set.intEuclideanBall_subset_intSymmBox 3 R) (le_max_of_le_left (sq_nonneg _))
    (le_max_of_le_left (by exact_mod_cast subsetDavenportConst_intSymmBox_le 2 R))
    fun s μ hs hminor hμ hmin ↦ ?_
  obtain ⟨_, _, hsum_le⟩ := gcd_mul_sum_eq_natAbs_det_borderOnes4x4 hminor hμ hmin
  exact le_max_of_le_right ((Nat.cast_le.mpr hsum_le).trans
    (natAbs_det_borderOnes4x4_le_of_mem_intEuclideanBall hs))
/-- **Sharp leading-order box upper bound**: for `m ≥ 3`,
`supportDavenportConst 4 (Set.intSymmBox 3 m) ≤ 16 * m ^ 3`. -/
theorem supportDavenportConst_four_intSymmBox_three_le {m : ℕ} (hm : 3 ≤ m) :
    supportDavenportConst 4 (Set.intSymmBox 3 m) ≤ 16 * m ^ 3 := by
  refine Nat.cast_le (α := ℝ).mp <| supportDavenportConst_four_cases (Set.finite_intSymmBox 3 m) m
    (Set.Subset.refl _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr ((by simpa using subsetDavenportConst_intSymmBox_le 2 m :
      _ ≤ (6 * m + 1) ^ 2).trans (by nlinarith))) fun s μ hs hminor hμ hmin ↦ ?_
  obtain ⟨_, _, hsum_le⟩ := gcd_mul_sum_eq_natAbs_det_borderOnes4x4 hminor hμ hmin
  exact Nat.cast_le.mpr (hsum_le.trans (natAbs_det_borderOnes4x4_le_of_mem_intSymmBox hs))
/-- **Asymptotic equivalence $\mathsf{D}^{(4)}(\llbracket -m, m \rrbracket^3) \sim 16 m^3$**. -/
theorem supportDavenportConst_four_intSymmBox_three_isEquivalent :
    (fun m : ℕ ↦ (supportDavenportConst 4 (Set.intSymmBox 3 m) : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦ 16 * (m : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
    sixteen_sq_isLittleO_sixteen_cube
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  have hlo := sixteen_cube_sub_sq_le_cast_supportDavenportConst (by omega : 2 ≤ m)
  have hhi : (supportDavenportConst 4 (Set.intSymmBox 3 m) : ℝ) ≤ 16 * (m : ℝ) ^ 3 := by
    exact_mod_cast supportDavenportConst_four_intSymmBox_three_le hm
  rw [Pi.sub_apply, one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- **Limit ratio
$\lim_{m \to \infty} \mathsf{D}^{(4)}(\llbracket -m, m \rrbracket^3) / m^3 = 16$**. -/
theorem tendsto_supportDavenportConst_four_intSymmBox_three_div_cube : Filter.Tendsto
      (fun m : ℕ ↦ (supportDavenportConst 4 (Set.intSymmBox 3 m) : ℝ) / (m : ℝ) ^ 3)
      Filter.atTop (nhds 16) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦
      (supportDavenportConst 4 (Set.intSymmBox 3 m) : ℝ) / (16 * (m : ℝ) ^ 3))
      Filter.atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      supportDavenportConst_four_intSymmBox_three_isEquivalent
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm; positivity
  have h16 := h1.const_mul 16; rw [mul_one] at h16; exact h16.congr fun _ ↦ by ring

end UpperBoundsAndAsymptotics

section UnitBoxEvaluations

private def antipodalRep2D : Fin 4 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]
private def antipodalIdx2D (x : Fin 2 → ℤ) : Fin 4 :=
  if x 1 = 0 then 0 else if x 0 = 0 then 1 else if x 0 = x 1 then 2 else 3
private lemma eq_or_neg_antipodalRep2D {x : Fin 2 → ℤ} (hx : x ∈ Set.intSymmBox 2 1) (hne : x ≠ 0) :
    x = antipodalRep2D (antipodalIdx2D x) ∨ x = -antipodalRep2D (antipodalIdx2D x) := by
  obtain ⟨h0a, h0b⟩ := hx 0; obtain ⟨h1a, h1b⟩ := hx 1; simp only [Nat.cast_one] at h0a h0b h1a h1b
  have hne' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! hall; exact hne (funext fun r ↦ by fin_cases r <;> [exact hall.1; exact hall.2])
  have h2 : ∀ {t : Fin 4}, (x 0 = antipodalRep2D t 0 ∧ x 1 = antipodalRep2D t 1) ∨
      (x 0 = -antipodalRep2D t 0 ∧ x 1 = -antipodalRep2D t 1) →
      x = antipodalRep2D t ∨ x = -antipodalRep2D t := fun h ↦
    h.imp (fun ⟨a, b⟩ ↦ funext <| Fin.forall_fin_two.mpr ⟨a, b⟩)
      (fun ⟨a, b⟩ ↦ funext <| Fin.forall_fin_two.mpr ⟨a, b⟩)
  dsimp only [antipodalIdx2D]; split_ifs <;> exact h2 (by simp [antipodalRep2D]; omega)
private lemma exists_short_submultiset_antipodal2D {ε : Fin 4 → ℤ}
    (hε : ∀ t, ε t = -1 ∨ ε t = 1) {c : Fin 4 → ℕ} (hc_len : 5 ≤ ∑ t, c t)
    (hc_sum : ∑ t, c t • (ε t • antipodalRep2D t) = 0) :
    ∃ d : Fin 4 → ℕ, (∀ t, d t ≤ c t) ∧ 1 ≤ ∑ t, d t ∧ ∑ t, d t ≤ 4 ∧
      ∑ t, d t • (ε t • antipodalRep2D t) = 0 := by
  have heq0 : (c 0 : ℤ) * ε 0 + (c 2 : ℤ) * ε 2 + (c 3 : ℤ) * ε 3 = 0 := by
    have h := congrFun hc_sum 0; simp [Fin.sum_univ_four, antipodalRep2D] at h; linarith
  have heq1 : (c 1 : ℤ) * ε 1 + (c 2 : ℤ) * ε 2 - (c 3 : ℤ) * ε 3 = 0 := by
    have h := congrFun hc_sum 1; simp [Fin.sum_univ_four, antipodalRep2D] at h; linarith
  simp only [Fin.sum_univ_four] at hc_len; have hmk : ∀ d0 d1 d2 d3 : ℕ,
      (d0 ≤ c 0 ∧ d1 ≤ c 1 ∧ d2 ≤ c 2 ∧ d3 ≤ c 3 ∧ 1 ≤ d0 + d1 + d2 + d3 ∧ d0 + d1 + d2 + d3 ≤ 4) →
      (d0 : ℤ) * ε 0 + (d2 : ℤ) * ε 2 + (d3 : ℤ) * ε 3 = 0 →
      (d1 : ℤ) * ε 1 + (d2 : ℤ) * ε 2 - (d3 : ℤ) * ε 3 = 0 →
      ∃ d : Fin 4 → ℕ, (∀ t, d t ≤ c t) ∧ 1 ≤ ∑ t, d t ∧ ∑ t, d t ≤ 4 ∧
        ∑ t, d t • (ε t • antipodalRep2D t) = 0 :=
    fun d0 d1 d2 d3 ⟨h0, h1, h2, h3, hp, hle⟩ z0 z1 ↦
      ⟨![d0, d1, d2, d3], fun t ↦ by fin_cases t <;> [exact h0; exact h1; exact h2; exact h3],
        by simpa [Fin.sum_univ_four] using hp, by simpa [Fin.sum_univ_four] using hle,
        funext (Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_four, antipodalRep2D]; linarith,
          by simp [Fin.sum_univ_four, antipodalRep2D]; linarith⟩)⟩
  rcases hε 0 with hε0 | hε0 <;> rcases hε 1 with hε1 | hε1 <;>
    rcases hε 2 with hε2 | hε2 <;> rcases hε 3 with hε3 | hε3
  all_goals
    rw [hε0, hε2, hε3] at heq0; rw [hε1, hε2, hε3] at heq1; by_cases hc3 : c 3 = 0
    · exact hmk 1 1 1 0 (by omega) (by rw [hε0, hε2, hε3]; omega) (by rw [hε1, hε2, hε3]; omega)
    · by_cases hc2 : c 2 = 0
      · exact hmk 1 1 0 1 (by omega) (by rw [hε0, hε2, hε3]; omega) (by rw [hε1, hε2, hε3]; omega)
      · by_cases hc0 : c 0 = 0
        · exact hmk 0 2 1 1 (by omega) (by rw [hε0, hε2, hε3]; omega) (by rw [hε1, hε2, hε3]; omega)
        · by_cases hc1 : c 1 = 0
          · exact hmk 2 0 1 1 (by omega) (by rw [hε0, hε2, hε3]; omega)
              (by rw [hε1, hε2, hε3]; omega)
          · first
            | exact (hmk 1 1 1 0 (by omega) (by rw [hε0, hε2, hε3]; omega)
                (by rw [hε1, hε2, hε3]; omega))
            | exact (hmk 1 1 0 1 (by omega) (by rw [hε0, hε2, hε3]; omega)
                (by rw [hε1, hε2, hε3]; omega))
private lemma subsetDavenportConst_intSymmBox_two_one_aux :
    subsetDavenportConst (Set.intSymmBox 2 1) = 4 := by
  apply le_antisymm
  · rw [subsetDavenportConst_def]
    by_cases hne : ({ℓ : ℕ | 1 ≤ ℓ ∧ ∃ b : Fin ℓ → Fin 2 → ℤ,
        Set.range b ⊆ Set.intSymmBox 2 1 ∧ IsMinimalZeroSumSeq b}).Nonempty
    · refine csSup_le hne fun ℓ ⟨_, b, hbX, hb⟩ ↦ ?_; by_contra! hgt; classical
      have hne0 : ∀ i : Fin ℓ, b i ≠ 0 := hb.ne_zero (by omega)
      have hno_opp : ∀ i j : Fin ℓ, b i + b j ≠ 0 := fun i j hij0 ↦ by
        by_cases hij : i = j
        · subst hij; refine hne0 i (funext fun r ↦ ?_)
          change b i r = 0; have hr := congrFun hij0 r; change b i r + b i r = 0 at hr; omega
        · have hc := congrArg Finset.card
            ((isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb).2 {i, j}
              ⟨i, by simp⟩ (by rw [Finset.sum_pair hij, hij0]))
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hc; omega
      let ε : Fin 4 → ℤ := fun t ↦ if ∃ j : Fin ℓ, b j = -antipodalRep2D t then -1 else 1
      have hε : ∀ t, ε t = -1 ∨ ε t = 1 := fun t ↦ by dsimp only [ε]; split_ifs <;> simp
      let v : Fin 4 → Fin 2 → ℤ := fun t ↦ ε t • antipodalRep2D t
      have hb_eq : ∀ i : Fin ℓ, b i = v (antipodalIdx2D (b i)) := fun i ↦ by
        rcases eq_or_neg_antipodalRep2D (hbX ⟨i, rfl⟩) (hne0 i) with hpos | hneg
        · have hnot : ¬ ∃ j, b j = -antipodalRep2D (antipodalIdx2D (b i)) :=
            fun ⟨j, hj⟩ ↦ hno_opp i j (by rw [hpos, hj, add_neg_cancel])
          by_cases h : ∃ j, b j = -antipodalRep2D (antipodalIdx2D (b i))
          · exact absurd h hnot
          · have hε1 : ε (antipodalIdx2D (b i)) = 1 := by simp [ε, h]
            dsimp only [v]; rw [hε1, one_smul]; exact hpos
        · have hex : ∃ j, b j = -antipodalRep2D (antipodalIdx2D (b i)) := ⟨i, hneg⟩
          have hε1 : ε (antipodalIdx2D (b i)) = -1 := by simp [ε, hex]
          dsimp only [v]; rw [hε1, neg_one_smul]; exact hneg
      let F : Fin 4 → Finset (Fin ℓ) := fun t ↦ {i | antipodalIdx2D (b i) = t}
      have hF_disj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint F :=
        fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hF_union : Finset.univ.biUnion F = Finset.univ := Finset.eq_univ_of_forall fun i ↦
        Finset.mem_biUnion.mpr ⟨antipodalIdx2D (b i), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let c : Fin 4 → ℕ := fun t ↦ (F t).card
      have hc_len : ∑ t, c t = ℓ := by
        dsimp only [c]; rw [← Finset.card_biUnion hF_disj, hF_union, Finset.card_univ,
          Fintype.card_fin]
      have hc_sum : ∑ t, c t • v t = 0 := by
        have htot : ∑ t, ∑ i ∈ F t, b i = ∑ i : Fin ℓ, b i := by
          rw [← Finset.sum_biUnion hF_disj, hF_union]
        have hblk : ∀ t, ∑ i ∈ F t, b i = c t • v t := fun t ↦ by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2 ▸ hb_eq i,
            Finset.sum_const]
        simp_rw [hblk] at htot; exact htot.trans (isZeroSumSeq_iff.mp hb.isZeroSumSeq)
      obtain ⟨d, hd_le, hd_pos, hd_le4, hd_sum⟩ :=
        exists_short_submultiset_antipodal2D hε (hc_len.symm ▸ hgt) hc_sum
      choose D hD_sub hD_card using fun t : Fin 4 ↦ Finset.exists_subset_card_eq (hd_le t)
      have hD_disj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint D :=
        fun t₁ ht₁ t₂ ht₂ htne ↦ (hF_disj ht₁ ht₂ htne).mono (hD_sub t₁) (hD_sub t₂)
      let I : Finset (Fin ℓ) := Finset.univ.biUnion D; have hI_card : I.card = ∑ t, d t :=
        (Finset.card_biUnion hD_disj).trans (Finset.sum_congr rfl fun t _ ↦ hD_card t)
      have hI_sum : ∑ i ∈ I, b i = 0 := by
        rw [Finset.sum_biUnion hD_disj]
        have hDb : ∀ t, ∑ i ∈ D t, b i = d t • v t := fun t ↦ by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hD_sub t hi)).2 ▸ hb_eq i,
            Finset.sum_const, hD_card t]
        simp_rw [hDb]; exact hd_sum
      have hc := congrArg Finset.card ((isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb).2
        I (Finset.card_pos.mp (hI_card ▸ hd_pos)) hI_sum)
      rw [hI_card, Finset.card_univ, Fintype.card_fin] at hc; omega
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  · let v2 : Fin 3 → Fin 2 → ℤ := ![![1, 1], ![1, -1], ![-1, 0]]; let r2 : Fin 3 → ℤ := ![1, 1, 2]
    have hker : ∀ c : Fin 3 → ℤ, ∑ i, c i • v2 i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r2 i := fun c ↦ by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        v2, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨c 0, fun i ↦ by fin_cases i <;> dsimp <;> omega⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; dsimp at ht0 ht1 ht2; omega
    have hmin := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel (v := v2)
      (fun i ↦ by fin_cases i <;> decide) hker
    have hrange : Set.range (seqOfMultiplicity v2 (fun i ↦ (r2 i).natAbs)) ⊆
        Set.intSymmBox 2 1 := (range_seqOfMultiplicity_subset v2 _).trans fun _ ⟨i, hi⟩ j ↦ by
      subst hi; fin_cases i <;> fin_cases j <;> simp [v2]
    exact (by decide : ∑ i : Fin 3, (r2 i).natAbs = 4) ▸
      hmin.le_subsetDavenportConst (by decide) hrange (Set.finite_intSymmBox 2 1)
private def sqNormBorderCol (s : Fin 4 → Fin 3 → ℤ) (j : Fin 4) : ℤ := 1 + ∑ r : Fin 3, (s j r) ^ 2
private lemma sq_le_one_of_mem_intSymmBox_one {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) (j : Fin 4) (r : Fin 3) :
    0 ≤ (s j r) ^ 2 ∧ (s j r) ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := hs j r; simp only [Nat.cast_one] at h1 h2; exact ⟨sq_nonneg _, by nlinarith⟩
private lemma sqNormBorderCol_mem_of_intSymmBox_one {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) (j : Fin 4) :
    0 ≤ sqNormBorderCol s j ∧ sqNormBorderCol s j ≤ 4 := by
  obtain ⟨a0, b0⟩ := sq_le_one_of_mem_intSymmBox_one hs j 0
  obtain ⟨a1, b1⟩ := sq_le_one_of_mem_intSymmBox_one hs j 1
  obtain ⟨a2, b2⟩ := sq_le_one_of_mem_intSymmBox_one hs j 2
  simp only [sqNormBorderCol, Fin.sum_univ_three]; omega
private lemma cast_zmod2_eq_one_of_sqNormBorderCol_eq_four {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) {j : Fin 4} (hj : sqNormBorderCol s j = 4)
    (r : Fin 3) : (s j r : ZMod 2) = 1 := by
  obtain ⟨a0, b0⟩ := sq_le_one_of_mem_intSymmBox_one hs j 0
  obtain ⟨a1, b1⟩ := sq_le_one_of_mem_intSymmBox_one hs j 1
  obtain ⟨a2, b2⟩ := sq_le_one_of_mem_intSymmBox_one hs j 2
  simp only [sqNormBorderCol, Fin.sum_univ_three] at hj
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  rcases sq_eq_one_iff.mp (by rcases hr3 with rfl | rfl | rfl <;> omega : (s j r) ^ 2 = 1) with
    hr1 | hr_neg1
  · simp [hr1]
  · rw [hr_neg1]; decide
private lemma cast_zmod2_borderOnes4x4_eq_one_of_sqNormBorderCol_eq_four {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) {j : Fin 4} (hj : sqNormBorderCol s j = 4)
    (r : Fin 4) : (borderOnes4x4 s r j : ZMod 2) = 1 := by
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
  · simp
  · rw [borderOnes4x4_apply_succ]; exact cast_zmod2_eq_one_of_sqNormBorderCol_eq_four hs hj r'
private lemma det_sq_borderOnes4x4_le_prod_sqNormBorderCol (s : Fin 4 → Fin 3 → ℤ) :
    (borderOnes4x4 s).det ^ 2 ≤ ∏ j : Fin 4, sqNormBorderCol s j := by
  refine Int.cast_le (R := ℝ).mp ?_
  have hhad := mul_natAbs_det_borderOnes4x4_le_prod_norm 1 zero_le_one s; rw [one_mul] at hhad
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hhad 2
  have hlhs : (((borderOnes4x4 s).det.natAbs : ℝ)) ^ 2 = (((borderOnes4x4 s).det ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_pow, ← sq_abs ((borderOnes4x4 s).det : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  have hrhs : (∏ j : Fin 4, ‖scaledBorderCol 1 s j‖) ^ 2 =
      ((∏ j : Fin 4, sqNormBorderCol s j : ℤ) : ℝ) := by
    rw [← Finset.prod_pow, Int.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_sq_scaledBorderCol, one_pow]; simp [sqNormBorderCol]
  rwa [hlhs, hrhs] at hsq
private lemma natAbs_lt_of_sq_lt {z : ℤ} {B : ℕ} (h : z ^ 2 < (B : ℤ) ^ 2) : z.natAbs < B := by
  by_contra! hge; have hc : (B : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast hge
  have hsq : (B : ℤ) ^ 2 ≤ z ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℤ) B, sq_abs z]
  omega
private lemma prod4_lt_121 {a b c d : ℤ} (ha : 0 ≤ a ∧ a ≤ 4) (hb : 0 ≤ b ∧ b ≤ 3)
    (hc : 0 ≤ c ∧ c ≤ 3) (hd : 0 ≤ d ∧ d ≤ 3) : a * b * c * d < 121 := by
  have hab : 0 ≤ a * b ∧ a * b ≤ 12 := ⟨by nlinarith, by nlinarith⟩
  have hcd : c * d ≤ 9 := by nlinarith
  nlinarith
private lemma dvd_two_det_of_col_eq_zmod2 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) {j₁ j₂ : n} (h12 : j₁ ≠ j₂)
    (hcol : ∀ r, (M r j₁ : ZMod 2) = (M r j₂ : ZMod 2)) : (2 : ℤ) ∣ M.det := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd M.det 2).mp ?_
  change (Int.castRingHom (ZMod 2)) M.det = 0
  rw [RingHom.map_det]; exact Matrix.det_zero_of_column_eq h12 hcol
private lemma norm_sq_sub_div_four_smul_le {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ ^ 2 = 4) (hv : ‖v‖ ^ 2 = 3) (huv : 1 ≤ inner ℝ u v ^ 2) :
    ‖v - (inner ℝ u v / 4) • u‖ ^ 2 ≤ 11 / 4 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u v, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hu, hv]; linarith
private lemma alternating_update_sub_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E [⋀^Fin 4]→ₗ[ℝ] ℝ) (w : Fin 4 → E) {j i : Fin 4} (hij : i ≠ j) (c : ℝ) :
    f (Function.update w j (w j - c • w i)) = f w := by
  have hsub : w j - c • w i = w j + (-c) • w i := by rw [neg_smul, sub_eq_add_neg]
  have heq : Function.update w j (w i) i = Function.update w j (w i) j := by simp [hij]
  rw [hsub, f.map_update_add, Function.update_eq_self, f.map_update_smul,
    f.map_eq_zero_of_eq _ heq hij, smul_zero, add_zero]
private lemma odd_dot_borderOnes4x4_of_four_three {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) {j₁ j₃ : Fin 4}
    (h1 : sqNormBorderCol s j₁ = 4) (h3 : sqNormBorderCol s j₃ = 3) :
    1 ≤ inner ℝ (scaledBorderCol 1 s j₁) (scaledBorderCol 1 s j₃) ^ 2 := by
  let d : ℤ := ∑ r : Fin 4, borderOnes4x4 s r j₁ * borderOnes4x4 s r j₃
  have hsq_zmod2 : ∀ x : ZMod 2, x = x ^ 2 := by decide
  have hd_zmod2 : (d : ZMod 2) = 1 := by
    dsimp only [d]; push_cast
    have hsum1 : ∑ r : Fin 4, (borderOnes4x4 s r j₁ : ZMod 2) * (borderOnes4x4 s r j₃ : ZMod 2) =
        ∑ r : Fin 4, ((borderOnes4x4 s r j₃ : ZMod 2) ^ 2) := Finset.sum_congr rfl fun r _ ↦ by
      rw [cast_zmod2_borderOnes4x4_eq_one_of_sqNormBorderCol_eq_four hs h1 r, one_mul, ← hsq_zmod2]
    have hsum2 : ∑ r : Fin 4, ((borderOnes4x4 s r j₃ : ZMod 2) ^ 2) =
        ((sqNormBorderCol s j₃ : ℤ) : ZMod 2) := by rw [Fin.sum_univ_succ]; simp [sqNormBorderCol]
    rw [hsum1, hsum2, h3]; decide
  have hd_sq : (1 : ℤ) ≤ d ^ 2 := by
    have habs : 1 ≤ d.natAbs := Int.natAbs_pos.mpr fun h0 ↦ by simp [h0] at hd_zmod2
    nlinarith [sq_abs d]
  have hinner : inner ℝ (scaledBorderCol 1 s j₁) (scaledBorderCol 1 s j₃) = (d : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]; dsimp only [d]; push_cast
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [scaledBorderCol, mul_comm]
  rw [hinner]; exact_mod_cast hd_sq
private lemma det_sq_le_121_of_two_fours_two_threes {s : Fin 4 → Fin 3 → ℤ}
    (hs : ∀ j, s j ∈ Set.intSymmBox 3 1) {j₁ j₂ j₃ j₄ : Fin 4}
    (h12 : j₁ ≠ j₂) (h34 : j₃ ≠ j₄) (hdisj : ({j₁, j₂} : Finset (Fin 4))ᶜ = {j₃, j₄})
    (hn1 : sqNormBorderCol s j₁ = 4) (hn2 : sqNormBorderCol s j₂ = 4)
    (hn3 : sqNormBorderCol s j₃ = 3) (hn4 : sqNormBorderCol s j₄ = 3) :
    (borderOnes4x4 s).det ^ 2 ≤ 121 := by
  have hj3 := Finset.mem_compl.mp (hdisj.symm ▸ Finset.mem_insert_self j₃ {j₄})
  have hj4 := Finset.mem_compl.mp
    (hdisj.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₄))
  have h13 : j₁ ≠ j₃ := fun h ↦ hj3 (by simp [h]); have h23 : j₂ ≠ j₃ := fun h ↦ hj3 (by simp [h])
  have h14 : j₁ ≠ j₄ := fun h ↦ hj4 (by simp [h]); have h24 : j₂ ≠ j₄ := fun h ↦ hj4 (by simp [h])
  let b := EuclideanSpace.basisFun (Fin 4) ℝ; let w := scaledBorderCol 1 s
  let w₁ := Function.update w j₃ (w j₃ - (inner ℝ (w j₁) (w j₃) / 4) • w j₁)
  let w₂ := Function.update w₁ j₄ (w₁ j₄ - (inner ℝ (w j₂) (w j₄) / 4) • w₁ j₂)
  have hdet_eq : b.toBasis.det w₂ = ((borderOnes4x4 s).det : ℝ) := by
    rw [alternating_update_sub_smul_eq b.toBasis.det w₁ h24,
      alternating_update_sub_smul_eq b.toBasis.det w h13, det_scaledBorderCol, one_mul]
  have hw_sq : ∀ j, ‖w j‖ ^ 2 = (sqNormBorderCol s j : ℝ) := fun j ↦ by
    rw [norm_sq_scaledBorderCol, one_pow]; simp [sqNormBorderCol]
  have hw₂_1 : ‖w₂ j₁‖ ^ 2 = 4 := by simp [w₂, w₁, h14, h13, hw_sq j₁, hn1]
  have hw₂_2 : ‖w₂ j₂‖ ^ 2 = 4 := by simp [w₂, w₁, h24, h23, hw_sq j₂, hn2]
  have hw₂_3 : ‖w₂ j₃‖ ^ 2 ≤ 11 / 4 := by
    rw [show w₂ j₃ = w j₃ - (inner ℝ (w j₁) (w j₃) / 4) • w j₁ by simp [w₂, w₁, h34]]
    exact norm_sq_sub_div_four_smul_le (by rw [hw_sq, hn1]; norm_num)
      (by rw [hw_sq, hn3]; norm_num) (odd_dot_borderOnes4x4_of_four_three hs hn1 hn3)
  have hw₂_4 : ‖w₂ j₄‖ ^ 2 ≤ 11 / 4 := by
    rw [show w₂ j₄ = w j₄ - (inner ℝ (w j₂) (w j₄) / 4) • w j₂ by simp [w₂, w₁, h34.symm, h23]]
    exact norm_sq_sub_div_four_smul_le (by rw [hw_sq, hn2]; norm_num)
      (by rw [hw_sq, hn4]; norm_num) (odd_dot_borderOnes4x4_of_four_three hs hn2 hn4)
  have huniv : (Finset.univ : Finset (Fin 4)) = {j₁, j₂, j₃, j₄} := by
    ext x; by_cases hx : x ∈ ({j₁, j₂} : Finset (Fin 4))
    · simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · have hxc : x ∈ ({j₃, j₄} : Finset (Fin 4)) := hdisj ▸ Finset.mem_compl.mpr hx
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] at hxc ⊢; tauto
  have hprod_le : ∏ j : Fin 4, ‖w₂ j‖ ^ 2 ≤ 121 := by
    rw [huniv, Finset.prod_insert (by simp [h12, h13, h14]),
      Finset.prod_insert (by simp [h23, h24]), Finset.prod_pair h34, hw₂_1, hw₂_2]
    nlinarith [sq_nonneg ‖w₂ j₃‖, sq_nonneg ‖w₂ j₄‖]
  have hhad_sq := pow_le_pow_left₀ (norm_nonneg _) (OrthonormalBasis.norm_det_le_prod_norm b w₂) 2
  rw [hdet_eq, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow] at hhad_sq
  exact Int.cast_le (R := ℝ).mp (by exact_mod_cast hhad_sq.trans hprod_le)
/-- **Unit three-dimensional box $4$-support Davenport constant**:
`supportDavenportConst 4 (Set.intSymmBox 3 1) = 10`. -/
theorem supportDavenportConst_four_intSymmBox_three_one :
    supportDavenportConst 4 (Set.intSymmBox 3 1) = 10 := by
  apply le_antisymm
  · refine Nat.cast_le (α := ℝ).mp (supportDavenportConst_four_cases (Set.finite_intSymmBox 3 1) 1
      (Set.Subset.refl _) (by norm_num)
      (by rw [subsetDavenportConst_intSymmBox_two_one_aux]; norm_num)
      fun s μ hs hminor hμ hmin ↦ Nat.cast_le.mpr ?_)
    obtain ⟨hg_pos, hmul_det, hle_det⟩ := gcd_mul_sum_eq_natAbs_det_borderOnes4x4 hminor hμ hmin
    let C4 : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 ↦ sqNormBorderCol s j = 4)
    have hsq_le4 := sqNormBorderCol_mem_of_intSymmBox_one hs
    have hsq_le3 : ∀ j, j ∉ C4 → sqNormBorderCol s j ≤ 3 := fun j hj ↦ by
      have hne4 : sqNormBorderCol s j ≠ 4 := fun h4 ↦ hj (Finset.mem_filter.mpr ⟨by simp, h4⟩)
      have hb := (hsq_le4 j).2; omega
    have hcard_le4 : C4.card ≤ 4 := (Finset.card_le_univ C4).trans (by simp)
    rcases (by omega : 3 ≤ C4.card ∨ C4.card ≤ 1 ∨ C4.card = 2) with hge3 | hle1 | hc2
    · have hdvd_all : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          2 ∣ (signedMinor3x4 s i).natAbs := fun i _ ↦ by
        let S_i : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 ↦ i.succAbove k ∈ C4)
        have hSi_map : S_i.map i.succAboveEmb = (Finset.univ.map i.succAboveEmb) ∩ C4 := by
          ext x; simp only [S_i, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, Fin.succAboveEmb_apply]
          exact ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩,
            by rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, hk, rfl⟩⟩
        have hSi_card : 2 ≤ S_i.card := by
          have hu := Finset.card_union_add_card_inter (Finset.univ.map i.succAboveEmb) C4
          have hle_u : ((Finset.univ.map i.succAboveEmb) ∪ C4).card ≤ 4 :=
            (Finset.card_le_univ _).trans (by simp)
          have hc_m : (Finset.univ.map i.succAboveEmb).card = 3 := by simp
          rw [← hSi_map, Finset.card_map] at hu; omega
        obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_i.card)
        have hk₁C := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).2).2
        have hk₂C := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).2).2
        have hdvd := dvd_two_det_of_col_eq_zmod2 (Matrix.of (fun r k ↦ s (i.succAbove k) r)) hk12
          fun r ↦ (cast_zmod2_eq_one_of_sqNormBorderCol_eq_four hs hk₁C r).trans
            (cast_zmod2_eq_one_of_sqNormBorderCol_eq_four hs hk₂C r).symm
        exact Int.natCast_dvd.mp (by rw [signedMinor3x4_apply]; exact dvd_mul_of_dvd_right hdvd _)
      have h2_le_g := Nat.le_of_dvd hg_pos (Finset.dvd_gcd hdvd_all)
      have hdet16 := natAbs_det_borderOnes4x4_le_of_mem_intSymmBox hs; nlinarith
    · have hprod108 : ∏ j : Fin 4, sqNormBorderCol s j < (11 : ℤ) ^ 2 := by
        obtain ⟨a0, b0⟩ := hsq_le4 0; obtain ⟨a1, b1⟩ := hsq_le4 1
        obtain ⟨a2, b2⟩ := hsq_le4 2; obtain ⟨a3, b3⟩ := hsq_le4 3
        have hp : ∀ i j : Fin 4, i ≠ j → sqNormBorderCol s i = 4 → sqNormBorderCol s j ≤ 3 :=
          fun i j hij hi ↦ hsq_le3 j fun hj ↦ hij (Finset.card_le_one.mp hle1
            i (Finset.mem_filter.mpr ⟨by simp, hi⟩) j hj)
        rw [Fin.prod_univ_four]; by_cases h0 : sqNormBorderCol s 0 = 4
        · linarith [prod4_lt_121 ⟨a0, b0⟩ ⟨a1, hp 0 1 (by decide) h0⟩
            ⟨a2, hp 0 2 (by decide) h0⟩ ⟨a3, hp 0 3 (by decide) h0⟩]
        · by_cases h1 : sqNormBorderCol s 1 = 4
          · linarith [prod4_lt_121 ⟨a1, b1⟩ ⟨a0, by omega⟩
              ⟨a2, hp 1 2 (by decide) h1⟩ ⟨a3, hp 1 3 (by decide) h1⟩]
          · by_cases h2 : sqNormBorderCol s 2 = 4
            · linarith [prod4_lt_121 ⟨a2, b2⟩ ⟨a0, by omega⟩ ⟨a1, by omega⟩
                ⟨a3, hp 2 3 (by decide) h2⟩]
            · linarith [prod4_lt_121 ⟨a3, b3⟩ ⟨a0, by omega⟩ ⟨a1, by omega⟩ ⟨a2, by omega⟩]
      have hlt11 := natAbs_lt_of_sq_lt (B := 11)
        ((det_sq_borderOnes4x4_le_prod_sqNormBorderCol s).trans_lt hprod108)
      omega
    · obtain ⟨j₁, j₂, h12, hC4_eq⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨j₃, j₄, h34, hC4c_eq⟩ := Finset.card_eq_two.mp
        (show C4ᶜ.card = 2 by rw [Finset.card_compl, Fintype.card_fin, hc2])
      have hn1 := (Finset.mem_filter.mp (show j₁ ∈ C4 by rw [hC4_eq]; simp)).2
      have hn2 := (Finset.mem_filter.mp (show j₂ ∈ C4 by rw [hC4_eq]; simp)).2
      have hn3_le := hsq_le3 j₃ (Finset.mem_compl.mp (show j₃ ∈ C4ᶜ by rw [hC4c_eq]; simp))
      have hn4_le := hsq_le3 j₄ (Finset.mem_compl.mp (show j₄ ∈ C4ᶜ by rw [hC4c_eq]; simp))
      have heven_det : 2 ∣ ((borderOnes4x4 s).det).natAbs := Int.natCast_dvd.mp
        (dvd_two_det_of_col_eq_zmod2 (borderOnes4x4 s) h12 fun r ↦
          (cast_zmod2_borderOnes4x4_eq_one_of_sqNormBorderCol_eq_four hs hn1 r).trans
            (cast_zmod2_borderOnes4x4_eq_one_of_sqNormBorderCol_eq_four hs hn2 r).symm)
      by_cases hboth3 : sqNormBorderCol s j₃ = 3 ∧ sqNormBorderCol s j₄ = 3
      · have hlt12 := natAbs_lt_of_sq_lt (B := 12) ((det_sq_le_121_of_two_fours_two_threes hs
          h12 h34 (hC4_eq ▸ hC4c_eq) hn1 hn2 hboth3.1 hboth3.2).trans_lt (by decide))
        omega
      · have hprod96 : ∏ j : Fin 4, sqNormBorderCol s j < (11 : ℤ) ^ 2 := by
          rw [(Finset.union_compl C4).symm, Finset.prod_union disjoint_compl_right,
            hC4c_eq, hC4_eq, Finset.prod_pair h12, Finset.prod_pair h34, hn1, hn2]
          rcases (by omega : sqNormBorderCol s j₃ ≤ 2 ∨ sqNormBorderCol s j₄ ≤ 2) with h3 | h4 <;>
            nlinarith [(hsq_le4 j₃).1, (hsq_le4 j₄).1]
        have hlt11 := natAbs_lt_of_sq_lt (B := 11)
          ((det_sq_borderOnes4x4_le_prod_sqNormBorderCol s).trans_lt hprod96)
        omega
  · let s1 : Fin 4 → Fin 3 → ℤ := ![![-1, -1, -1], ![-1, 0, 1], ![1, -1, 0], ![1, 1, -1]]
    let r1 : Fin 4 → ℤ := signedMinor3x4 s1
    have hr1_eq : r1 = ![1, 4, 2, 3] := funext fun i ↦ by
      fin_cases i <;>
        (change signedMinor3x4 s1 _ = _; rw [signedMinor3x4_apply, Matrix.det_fin_three]; decide)
    have hr1_pos : ∀ i : Fin 4, 0 < r1 i := fun i ↦ by rw [hr1_eq]; fin_cases i <;> decide
    have hr1_ne : r1 ≠ 0 := fun h0 ↦ (hr1_pos 0).ne' (congrFun h0 0)
    have hgcd1 : (Finset.univ : Finset (Fin 4)).gcd (fun i ↦ (r1 i).natAbs) = 1 :=
      Nat.dvd_one.mp (by simpa [hr1_eq] using
        (Finset.gcd_dvd (f := fun i : Fin 4 ↦ (r1 i).natAbs) (Finset.mem_univ 0)))
    have hmin1 := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_ratKernel (v := s1)
      hr1_pos hgcd1 (sum_smul_eq_zero_iff_signedMinor3x4 hr1_ne)
    have hs1_inj : Function.Injective s1 := fun i₁ i₂ h ↦ by
      have h0 := congrFun h 0; have h1 := congrFun h 1
      fin_cases i₁ <;> fin_cases i₂ <;> simp [s1] at h0 h1 ⊢
    have hcard1 : (Set.range (seqOfMultiplicity s1 (fun i ↦ (r1 i).natAbs))).ncard = 4 :=
      ncard_range_seqOfMultiplicity hs1_inj fun i ↦ by rw [hr1_eq]; fin_cases i <;> decide
    have hrange1 : Set.range (seqOfMultiplicity s1 (fun i ↦ (r1 i).natAbs)) ⊆
        Set.intSymmBox 3 1 := (range_seqOfMultiplicity_subset s1 _).trans fun _ ⟨i, hi⟩ j ↦ by
      subst hi; fin_cases i <;> fin_cases j <;> simp [s1]
    exact (by rw [hr1_eq]; decide : ∑ i : Fin 4, (r1 i).natAbs = 10) ▸
      hmin1.le_supportDavenportConst (by decide) hrange1 hcard1 (Set.finite_intSymmBox 3 1)

end UnitBoxEvaluations

end Papers.arxiv_2610_16562

end
