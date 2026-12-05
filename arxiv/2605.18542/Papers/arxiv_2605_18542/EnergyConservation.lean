module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18542.Defs
public import Papers.arxiv_2605_18542.Optimization
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Field Energy Identities and Exact Total Energy Conservation

This module formalizes the discrete field energy identities and exact total energy conservation
theorems for the non-relativistic and relativistic particle-in-cell (PIC) schemes of Ricketson
and Hu (`arXiv:2605.18542v1`), covering Crank–Nicolson (CN), finite-difference time-domain
(FDTD), pseudo-spectral analytic time-domain (PSATD), and the Appendix C trapezoidal-velocity
variant, under standard Lean axioms.

## Main declarations

- `cn_field_energy_identity`: Discrete Crank–Nicolson electromagnetic energy identity
  (`eq:field_id`).
- `fdtd_field_energy_identity`: Discrete FDTD staggered electromagnetic energy identity
  (`eq:nonstd_energy`).
- `CVec3`, `realToCVec`, `cvecCross`, `psatdModeE`, `psatdModeB`, `psatdModeMeanE`:
  Complex Fourier-mode carriers and PSATD spectral update operators (`eq:PSATD_update`,
  `eq:PSATD_meanfield`).
- `psatd_mode_energy_identity`: Exact mode-by-mode PSATD electromagnetic energy balance.
- `IsScaledDFT`, `dftFin2`, `isScaledDFT_dftFin2`: Parseval-scaled discrete Fourier transform
  predicate and concrete periodic-grid witness.
- `classical_cn_energy_conserved`, `classical_fdtd_energy_conserved`: Exact energy conservation
  for the non-relativistic CN and FDTD schemes.
- `relativistic_cn_energy_conserved`, `relativistic_cn_opt_energy_conserved`,
  `relativistic_fdtd_energy_conserved`, `relativistic_psatd_energy_conserved`,
  `relativistic_alt_energy_conserved`: Exact energy conservation for the relativistic CN, FDTD,
  PSATD, and Appendix C schemes.
- `nondegenerate_relativistic_cn_step_exists`: Jointly satisfiable non-degenerate 2-particle,
  3-cell periodic counter-streaming witness for `relativistic_cn_opt_energy_conserved`.

## Source correspondence

- `main.tex`, Section 2.3 (`eq:PSATD_update`), Section 2.5
  (`eq:EMbasic`, `eq:field_id`, `eq:EMleapfrog`, `eq:nonstd_energy`, `eq:PSATD_meanfield`),
  Section 3 (`eq:EMbasic_relativistic`, `eq:opt_reasoning`, `eq:EM_PSATD_relativistic`), and
  Appendix C (`sec:alt_version`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped InnerProductSpace Matrix RealInnerProductSpace

public section

/-! ### Discrete Crank–Nicolson and FDTD field energy identities -/

/-- Discrete Crank–Nicolson field energy identity (`eq:field_id`): when the discrete curl
operator satisfies integration by parts (`HasDiscreteIBP curl`), the work done by the half-step
electric field $\mathbf{E}_h^{n+1/2}$ on the current $\mathbf{j}_h^{n+1/2}$ equals minus the
one-step increment of the discrete electromagnetic field energy. -/
theorem cn_field_energy_identity {ι_h : Type*} [Fintype ι_h]
    {c dt vol : ℝ} {curl : (ι_h → Vec3) → (ι_h → Vec3)}
    (hIBP : HasDiscreteIBP curl)
    {E_n B_n E_next B_next E_half B_half j_half : ι_h → Vec3}
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hBhalf : B_half = (1 / 2 : ℝ) • (B_n + B_next))
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half - j_half))
    (hB : B_next = B_n - dt • curl E_half) :
    dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        (‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2 - ‖E_n h‖ ^ 2 - c ^ 2 * ‖B_n h‖ ^ 2) := by
  have hIBP_eq := (hasDiscreteIBP_iff curl).mp hIBP B_half E_half
  have hE_inner : ∀ h : ι_h,
      dt * ⟪E_half h, j_half h⟫ =
        -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          dt * c ^ 2 * ⟪E_half h, curl B_half h⟫ := by
    intro h
    have hEh := congr_fun hE h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hEh
    have hj_eq : dt • j_half h = E_n h - E_next h + (dt * c ^ 2) • curl B_half h := by
      calc
        dt • j_half h
            = E_n h - (E_n h + dt • (c ^ 2 • curl B_half h - j_half h)) +
                (dt * c ^ 2) • curl B_half h := by
              rw [smul_sub, smul_smul]; abel
        _ = E_n h - E_next h + (dt * c ^ 2) • curl B_half h := by rw [← hEh]
    have h1 : dt * ⟪E_half h, j_half h⟫ =
        ⟪E_half h, E_n h - E_next h⟫ + dt * c ^ 2 * ⟪E_half h, curl B_half h⟫ := by
      rw [← inner_smul_right, hj_eq, inner_add_right, inner_smul_right]
    have hhalf_h := congr_fun hEhalf h
    simp only [Pi.smul_apply, Pi.add_apply] at hhalf_h
    have h2 : ⟪E_half h, E_n h - E_next h⟫ =
        -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) := by
      rw [hhalf_h, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm (E_next h) (E_n h),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hB_inner : ∀ h : ι_h,
      dt * c ^ 2 * ⟪B_half h, curl E_half h⟫ =
        -(1 / 2 : ℝ) * (c ^ 2 * ‖B_next h‖ ^ 2 - c ^ 2 * ‖B_n h‖ ^ 2) := by
    intro h
    have hBh := congr_fun hB h
    simp only [Pi.sub_apply, Pi.smul_apply] at hBh
    have hcurl_eq : dt • curl E_half h = B_n h - B_next h := by rw [hBh]; abel
    have h1 : dt * ⟪B_half h, curl E_half h⟫ = ⟪B_half h, B_n h - B_next h⟫ := by
      rw [← inner_smul_right, hcurl_eq]
    have hhalf_h := congr_fun hBhalf h
    simp only [Pi.smul_apply, Pi.add_apply] at hhalf_h
    have h2 : ⟪B_half h, B_n h - B_next h⟫ =
        -(1 / 2 : ℝ) * (‖B_next h‖ ^ 2 - ‖B_n h‖ ^ 2) := by
      rw [hhalf_h, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm (B_next h) (B_n h),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    calc
      dt * c ^ 2 * ⟪B_half h, curl E_half h⟫
          = c ^ 2 * (dt * ⟪B_half h, curl E_half h⟫) := by ring
      _ = c ^ 2 * (-(1 / 2 : ℝ) * (‖B_next h‖ ^ 2 - ‖B_n h‖ ^ 2)) := by rw [h1, h2]
      _ = -(1 / 2 : ℝ) * (c ^ 2 * ‖B_next h‖ ^ 2 - c ^ 2 * ‖B_n h‖ ^ 2) := by ring
  calc
    dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫
        = vol * (dt * ∑ h : ι_h, ⟪E_half h, j_half h⟫) := by ring
    _ = vol * ∑ h : ι_h, dt * ⟪E_half h, j_half h⟫ := by rw [Finset.mul_sum]
    _ = vol * ∑ h : ι_h,
          (-(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
            dt * c ^ 2 * ⟪E_half h, curl B_half h⟫) := by
          congr 1; exact Finset.sum_congr rfl fun h _ ↦ hE_inner h
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          dt * c ^ 2 * ∑ h : ι_h, ⟪E_half h, curl B_half h⟫) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          ∑ h : ι_h, dt * c ^ 2 * ⟪B_half h, curl E_half h⟫) := by
          rw [hIBP_eq, Finset.mul_sum]
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          ∑ h : ι_h, -(1 / 2 : ℝ) * (c ^ 2 * ‖B_next h‖ ^ 2 - c ^ 2 * ‖B_n h‖ ^ 2)) := by
          congr 2; exact Finset.sum_congr rfl fun h _ ↦ hB_inner h
    _ = -(vol / 2) * ∑ h : ι_h,
          (‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2 - ‖E_n h‖ ^ 2 - c ^ 2 * ‖B_n h‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_; ring

/-- Discrete FDTD staggered field energy identity (`eq:nonstd_energy`): when the linear discrete
curl operator satisfies integration by parts (`HasDiscreteIBP curl`), the work done by the
half-step electric field $\mathbf{E}_h^{n+1/2}$ equals minus the one-step increment of the
non-standard FDTD electromagnetic energy involving
$c^2 \langle \mathbf{B}_h^{n-1/2}, \mathbf{B}_h^{n+1/2} \rangle$. -/
theorem fdtd_field_energy_identity {ι_h : Type*} [Fintype ι_h]
    {c dt vol : ℝ} {curl : (ι_h → Vec3) → (ι_h → Vec3)}
    (hIBP : HasDiscreteIBP curl)
    (hcurl_add : ∀ F G : ι_h → Vec3, curl (F + G) = curl F + curl G)
    (hcurl_smul : ∀ (a : ℝ) (F : ι_h → Vec3), curl (a • F) = a • curl F)
    {E_n E_next E_half B_half_prev B_half_next B_half_next2 j_half : ι_h → Vec3}
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hB1 : B_half_next = B_half_prev - dt • curl E_n)
    (hB2 : B_half_next2 = B_half_next - dt • curl E_next)
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half_next - j_half)) :
    dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        (‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫ -
          ‖E_n h‖ ^ 2 - c ^ 2 * ⟪B_half_prev h, B_half_next h⟫) := by
  have hIBP_eq := (hasDiscreteIBP_iff curl).mp hIBP B_half_next E_half
  have hcurl_half : curl E_half = (1 / 2 : ℝ) • (curl E_n + curl E_next) := by
    rw [hEhalf, hcurl_smul, hcurl_add]
  have hE_inner : ∀ h : ι_h,
      dt * ⟪E_half h, j_half h⟫ =
        -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          dt * c ^ 2 * ⟪E_half h, curl B_half_next h⟫ := by
    intro h
    have hEh := congr_fun hE h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hEh
    have hj_eq : dt • j_half h = E_n h - E_next h + (dt * c ^ 2) • curl B_half_next h := by
      calc
        dt • j_half h
            = E_n h - (E_n h + dt • (c ^ 2 • curl B_half_next h - j_half h)) +
                (dt * c ^ 2) • curl B_half_next h := by
              rw [smul_sub, smul_smul]; abel
        _ = E_n h - E_next h + (dt * c ^ 2) • curl B_half_next h := by rw [← hEh]
    have h1 : dt * ⟪E_half h, j_half h⟫ =
        ⟪E_half h, E_n h - E_next h⟫ + dt * c ^ 2 * ⟪E_half h, curl B_half_next h⟫ := by
      rw [← inner_smul_right, hj_eq, inner_add_right, inner_smul_right]
    have hhalf_h := congr_fun hEhalf h
    simp only [Pi.smul_apply, Pi.add_apply] at hhalf_h
    have h2 : ⟪E_half h, E_n h - E_next h⟫ =
        -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) := by
      rw [hhalf_h, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm (E_next h) (E_n h),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hB_inner : ∀ h : ι_h,
      dt * c ^ 2 * ⟪B_half_next h, curl E_half h⟫ =
        -(1 / 2 : ℝ) *
          (c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫ -
            c ^ 2 * ⟪B_half_prev h, B_half_next h⟫) := by
    intro h
    have hB1h := congr_fun hB1 h
    have hB2h := congr_fun hB2 h
    have hch := congr_fun hcurl_half h
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at hB1h hB2h hch
    have h1 : dt • curl E_n h = B_half_prev h - B_half_next h := by rw [hB1h]; abel
    have h2 : dt • curl E_next h = B_half_next h - B_half_next2 h := by rw [hB2h]; abel
    have hdt_curl : dt • curl E_half h =
        (1 / 2 : ℝ) • (B_half_prev h - B_half_next2 h) := by
      calc
        dt • curl E_half h
            = dt • ((1 / 2 : ℝ) • (curl E_n h + curl E_next h)) := by rw [hch]
        _ = (1 / 2 : ℝ) • (dt • (curl E_n h + curl E_next h)) := smul_comm _ _ _
        _ = (1 / 2 : ℝ) • ((B_half_prev h - B_half_next h) +
              (B_half_next h - B_half_next2 h)) := by rw [smul_add, h1, h2]
        _ = (1 / 2 : ℝ) • (B_half_prev h - B_half_next2 h) := by congr 1; abel
    have h3 : dt * ⟪B_half_next h, curl E_half h⟫ =
        (1 / 2 : ℝ) *
          (⟪B_half_prev h, B_half_next h⟫ - ⟪B_half_next h, B_half_next2 h⟫) := by
      rw [← inner_smul_right, hdt_curl, inner_smul_right, inner_sub_right,
        real_inner_comm (B_half_next h) (B_half_prev h)]
    calc
      dt * c ^ 2 * ⟪B_half_next h, curl E_half h⟫
          = c ^ 2 * (dt * ⟪B_half_next h, curl E_half h⟫) := by ring
      _ = c ^ 2 * ((1 / 2 : ℝ) *
            (⟪B_half_prev h, B_half_next h⟫ - ⟪B_half_next h, B_half_next2 h⟫)) := by rw [h3]
      _ = -(1 / 2 : ℝ) *
            (c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫ -
              c ^ 2 * ⟪B_half_prev h, B_half_next h⟫) := by ring
  calc
    dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫
        = vol * ∑ h : ι_h, dt * ⟪E_half h, j_half h⟫ := by rw [← Finset.mul_sum]; ring
    _ = vol * ∑ h : ι_h,
          (-(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
            dt * c ^ 2 * ⟪E_half h, curl B_half_next h⟫) := by
          congr 1; exact Finset.sum_congr rfl fun h _ ↦ hE_inner h
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          dt * c ^ 2 * ∑ h : ι_h, ⟪E_half h, curl B_half_next h⟫) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          ∑ h : ι_h, dt * c ^ 2 * ⟪B_half_next h, curl E_half h⟫) := by
          rw [hIBP_eq, Finset.mul_sum]
    _ = vol * (∑ h : ι_h, -(1 / 2 : ℝ) * (‖E_next h‖ ^ 2 - ‖E_n h‖ ^ 2) +
          ∑ h : ι_h, -(1 / 2 : ℝ) *
            (c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫ -
              c ^ 2 * ⟪B_half_prev h, B_half_next h⟫)) := by
          congr 2; exact Finset.sum_congr rfl fun h _ ↦ hB_inner h
    _ = -(vol / 2) * ∑ h : ι_h,
          (‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫ -
            ‖E_n h‖ ^ 2 - c ^ 2 * ⟪B_half_prev h, B_half_next h⟫) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_; ring

/-! ### PSATD Fourier-mode update and exact spectral energy identity -/

/-- Three-dimensional complex Euclidean space $\mathbb{C}^3$ for Fourier-space field modes. -/
abbrev CVec3 : Type := EuclideanSpace ℂ (Fin 3)

/-- Componentwise inclusion $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$. -/
def realToCVec (v : Vec3) : CVec3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ (WithLp.ofLp v i : ℂ))

lemma realToCVec_def (v : Vec3) :
    realToCVec v = WithLp.toLp 2 (fun i : Fin 3 ↦ (WithLp.ofLp v i : ℂ)) := by
  unfold realToCVec; rfl

@[simp]
lemma ofLp_realToCVec (v : Vec3) (i : Fin 3) :
    WithLp.ofLp (realToCVec v) i = (WithLp.ofLp v i : ℂ) := by
  rw [realToCVec_def]

/-- Complex bilinear cross product on `CVec3`, lifted from `crossProduct` on `Fin 3 → ℂ`. -/
def cvecCross (u v : CVec3) : CVec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

lemma cvecCross_def (u v : CVec3) :
    cvecCross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  unfold cvecCross; rfl

@[simp]
lemma ofLp_cvecCross (u v : CVec3) :
    WithLp.ofLp (cvecCross u v) = crossProduct (WithLp.ofLp u) (WithLp.ofLp v) := by
  rw [cvecCross_def]

private lemma cvec_inner_eq (u v : CVec3) :
    ⟪u, v⟫_ℂ = ∑ i : Fin 3, star (WithLp.ofLp u i) * WithLp.ofLp v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change WithLp.ofLp v i * star (WithLp.ofLp u i) = star (WithLp.ofLp u i) * WithLp.ofLp v i
  ring

private lemma inner_realToCVec_eq (u v : Vec3) :
    ⟪realToCVec u, realToCVec v⟫_ℂ = (⟪u, v⟫ : ℂ) := by
  rw [cvec_inner_eq, inner_eq_dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ofLp_realToCVec, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

private lemma inner_realToCVec_self_cvecCross (a : Vec3) (v : CVec3) :
    ⟪realToCVec a, cvecCross (realToCVec a) v⟫_ℂ = 0 := by
  rw [cvec_inner_eq]
  simp only [ofLp_realToCVec, ofLp_cvecCross, Fin.sum_univ_three, crossProduct,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Complex.star_def, Complex.conj_ofReal]
  ring

private lemma cvecCross_realToCVec_cvecCross (a : Vec3) (v : CVec3) :
    cvecCross (realToCVec a) (cvecCross (realToCVec a) v) =
      ⟪realToCVec a, v⟫_ℂ • realToCVec a - ((‖a‖ ^ 2 : ℝ) : ℂ) • v := by
  have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) =
      (WithLp.ofLp a 0 : ℂ) ^ 2 + (WithLp.ofLp a 1 : ℂ) ^ 2 + (WithLp.ofLp a 2 : ℂ) ^ 2 := by
    rw [norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_three]
    push_cast; ring
  apply WithLp.ofLp_injective
  ext i
  rw [cvec_inner_eq]
  simp only [ofLp_cvecCross, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, ofLp_realToCVec, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Complex.star_def, Complex.conj_ofReal, hnorm]
  fin_cases i <;> dsimp <;> ring

private lemma inner_cvecCross_realToCVec_both (a : Vec3) (u v : CVec3) :
    ⟪cvecCross (realToCVec a) u, cvecCross (realToCVec a) v⟫_ℂ =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ - star ⟪realToCVec a, u⟫_ℂ * ⟪realToCVec a, v⟫_ℂ := by
  have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) =
      (WithLp.ofLp a 0 : ℂ) ^ 2 + (WithLp.ofLp a 1 : ℂ) ^ 2 + (WithLp.ofLp a 2 : ℂ) ^ 2 := by
    rw [norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_three]
    push_cast; ring
  rw [cvec_inner_eq, cvec_inner_eq, cvec_inner_eq, cvec_inner_eq]
  simp only [ofLp_cvecCross, ofLp_realToCVec, Fin.sum_univ_three, crossProduct,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Complex.star_def, map_sub, map_add, map_mul, Complex.conj_ofReal, hnorm]
  simp only [← Complex.star_def]
  ring

private lemma cvec_norm_sq_eq_re (u : CVec3) : ‖u‖ ^ 2 = Complex.re ⟪u, u⟫_ℂ := by
  rw [EuclideanSpace.norm_sq_eq, cvec_inner_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private lemma cvec_inner_smul_left (z : ℂ) (u v : CVec3) :
    ⟪z • u, v⟫_ℂ = star z * ⟪u, v⟫_ℂ := by
  rw [cvec_inner_eq, cvec_inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

private lemma cvec_inner_smul_right (z : ℂ) (u v : CVec3) :
    ⟪u, z • v⟫_ℂ = z * ⟪u, v⟫_ℂ := by
  rw [cvec_inner_eq, cvec_inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cvec_inner_add_left (u₁ u₂ v : CVec3) :
    ⟪u₁ + u₂, v⟫_ℂ = ⟪u₁, v⟫_ℂ + ⟪u₂, v⟫_ℂ :=
  inner_add_left u₁ u₂ v

private lemma cvec_inner_sub_left (u₁ u₂ v : CVec3) :
    ⟪u₁ - u₂, v⟫_ℂ = ⟪u₁, v⟫_ℂ - ⟪u₂, v⟫_ℂ :=
  inner_sub_left u₁ u₂ v

private lemma cvec_inner_add_right (u v₁ v₂ : CVec3) :
    ⟪u, v₁ + v₂⟫_ℂ = ⟪u, v₁⟫_ℂ + ⟪u, v₂⟫_ℂ :=
  inner_add_right u v₁ v₂

private lemma cvec_inner_sub_right (u v₁ v₂ : CVec3) :
    ⟪u, v₁ - v₂⟫_ℂ = ⟪u, v₁⟫_ℂ - ⟪u, v₂⟫_ℂ :=
  inner_sub_right u v₁ v₂

private lemma norm_cvecCross_realToCVec_sq (a : Vec3) (v : CVec3) :
    ‖cvecCross (realToCVec a) v‖ ^ 2 =
      ‖a‖ ^ 2 * ‖v‖ ^ 2 - Complex.normSq ⟪realToCVec a, v⟫_ℂ := by
  rw [cvec_norm_sq_eq_re, inner_cvecCross_realToCVec_both, cvec_norm_sq_eq_re v]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- PSATD electric-field Fourier mode update (`eq:PSATD_update`) for wavevector $\mathbf{k}$,
retaining the $k \to 0$ limit $\mathbf{E}^n - \Delta t\,\mathbf{j}$ at $\mathbf{k} = \mathbf{0}$. -/
noncomputable def psatdModeE (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) : CVec3 :=
  if kvec = 0 then
    En - (dt : ℂ) • jh
  else
    let k := ‖kvec‖
    let khat := realToCVec (k⁻¹ • kvec)
    let C := Real.cos (k * c * dt)
    let S := Real.sin (k * c * dt)
    (C : ℂ) • En +
      (Complex.I * (S : ℂ) * (c : ℂ)) • cvecCross khat Bn -
      ((S / (k * c) : ℝ) : ℂ) • jh +
      (((1 - C : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
      (⟪khat, jh⟫_ℂ * ((S / (k * c) - dt : ℝ) : ℂ)) • khat

lemma psatdModeE_def (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) :
    psatdModeE c dt kvec En Bn jh =
      if kvec = 0 then
        En - (dt : ℂ) • jh
      else
        let k := ‖kvec‖
        let khat := realToCVec (k⁻¹ • kvec)
        let C := Real.cos (k * c * dt)
        let S := Real.sin (k * c * dt)
        (C : ℂ) • En +
          (Complex.I * (S : ℂ) * (c : ℂ)) • cvecCross khat Bn -
          ((S / (k * c) : ℝ) : ℂ) • jh +
          (((1 - C : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
          (⟪khat, jh⟫_ℂ * ((S / (k * c) - dt : ℝ) : ℂ)) • khat := by
  unfold psatdModeE; rfl

/-- PSATD magnetic-field Fourier mode update (`eq:PSATD_update`) for wavevector $\mathbf{k}$,
retaining the $k \to 0$ limit $\mathbf{B}^n$ at $\mathbf{k} = \mathbf{0}$. -/
noncomputable def psatdModeB (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) : CVec3 :=
  if kvec = 0 then
    Bn
  else
    let k := ‖kvec‖
    let khat := realToCVec (k⁻¹ • kvec)
    let C := Real.cos (k * c * dt)
    let S := Real.sin (k * c * dt)
    (C : ℂ) • Bn -
      (Complex.I * ((S / c : ℝ) : ℂ)) • cvecCross khat En +
      (Complex.I * (((1 - C) / (k * c ^ 2) : ℝ) : ℂ)) • cvecCross khat jh

lemma psatdModeB_def (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) :
    psatdModeB c dt kvec En Bn jh =
      if kvec = 0 then
        Bn
      else
        let k := ‖kvec‖
        let khat := realToCVec (k⁻¹ • kvec)
        let C := Real.cos (k * c * dt)
        let S := Real.sin (k * c * dt)
        (C : ℂ) • Bn -
          (Complex.I * ((S / c : ℝ) : ℂ)) • cvecCross khat En +
          (Complex.I * (((1 - C) / (k * c ^ 2) : ℝ) : ℂ)) • cvecCross khat jh := by
  unfold psatdModeB; rfl

/-- PSATD time-averaged electric field Fourier mode
$\mathcal{F}[\langle \mathbf{E}_h \rangle_n^{n+1}]$ (`eq:PSATD_meanfield`), retaining the
$k \to 0$ limit $\mathbf{E}^n - \frac{\Delta t}{2}\mathbf{j}$ at $\mathbf{k} = \mathbf{0}$. -/
noncomputable def psatdModeMeanE (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) : CVec3 :=
  if kvec = 0 then
    En - ((dt / 2 : ℝ) : ℂ) • jh
  else
    let k := ‖kvec‖
    let khat := realToCVec (k⁻¹ • kvec)
    let C := Real.cos (k * c * dt)
    let S := Real.sin (k * c * dt)
    ((S / (k * c * dt) : ℝ) : ℂ) • En +
      (Complex.I * (((1 - C) / (k * dt) : ℝ) : ℂ)) • cvecCross khat Bn -
      (((1 - C) / (k ^ 2 * c ^ 2 * dt) : ℝ) : ℂ) • jh +
      (((1 - S / (k * c * dt) : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
      (⟪khat, jh⟫_ℂ * (((1 - C) / (k ^ 2 * c ^ 2 * dt) - dt / 2 : ℝ) : ℂ)) • khat

lemma psatdModeMeanE_def (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3) :
    psatdModeMeanE c dt kvec En Bn jh =
      if kvec = 0 then
        En - ((dt / 2 : ℝ) : ℂ) • jh
      else
        let k := ‖kvec‖
        let khat := realToCVec (k⁻¹ • kvec)
        let C := Real.cos (k * c * dt)
        let S := Real.sin (k * c * dt)
        ((S / (k * c * dt) : ℝ) : ℂ) • En +
          (Complex.I * (((1 - C) / (k * dt) : ℝ) : ℂ)) • cvecCross khat Bn -
          (((1 - C) / (k ^ 2 * c ^ 2 * dt) : ℝ) : ℂ) • jh +
          (((1 - S / (k * c * dt) : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
          (⟪khat, jh⟫_ℂ * (((1 - C) / (k ^ 2 * c ^ 2 * dt) - dt / 2 : ℝ) : ℂ)) • khat := by
  unfold psatdModeMeanE; rfl

/-- The PSATD magnetic-field update preserves the discrete solenoidal constraint
$\mathbf{k} \cdot \widehat{\mathbf{B}} = 0$ (Maxwell's equation $\nabla \cdot \mathbf{B} = 0$). -/
theorem psatdModeB_preserves_divB (c dt : ℝ) (kvec : Vec3) (En Bn jh : CVec3)
    (hdivB : ⟪realToCVec kvec, Bn⟫_ℂ = 0) :
    ⟪realToCVec kvec, psatdModeB c dt kvec En Bn jh⟫_ℂ = 0 := by
  rw [psatdModeB_def]
  split_ifs with hk
  · exact hdivB
  · have hk_ne : ‖kvec‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    have hkvec_eq : realToCVec kvec = ((‖kvec‖ : ℝ) : ℂ) • realToCVec (‖kvec‖⁻¹ • kvec) := by
      apply WithLp.ofLp_injective; ext i
      simp only [ofLp_realToCVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk_ne)]
    rw [hkvec_eq, cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal]
    have hdiv_hat : ⟪realToCVec (‖kvec‖⁻¹ • kvec), Bn⟫_ℂ = 0 := by
      have h0 : ((‖kvec‖ : ℝ) : ℂ) * ⟪realToCVec (‖kvec‖⁻¹ • kvec), Bn⟫_ℂ = 0 := by
        rw [← Complex.conj_ofReal, ← Complex.star_def, ← cvec_inner_smul_left, ← hkvec_eq]
        exact hdivB
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hk_ne)
    rw [cvec_inner_add_right, cvec_inner_sub_right, cvec_inner_smul_right,
      cvec_inner_smul_right, cvec_inner_smul_right, hdiv_hat,
      inner_realToCVec_self_cvecCross, inner_realToCVec_self_cvecCross]
    ring

private lemma norm_sub_smul_sq_cvec (u v : CVec3) (t : ℝ) :
    ‖u - (t : ℂ) • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * Complex.re ⟪u, v⟫_ℂ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), cvec_inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  change ‖u‖ ^ 2 - 2 * Complex.re ((t : ℂ) * ⟪u, v⟫_ℂ) + t ^ 2 * ‖v‖ ^ 2 =
    ‖u‖ ^ 2 - 2 * t * Complex.re ⟪u, v⟫_ℂ + t ^ 2 * ‖v‖ ^ 2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma psatd_nonzero_mode_identity {c dt : ℝ} (hc : c ≠ 0) (hdt : dt ≠ 0)
    {kvec : Vec3} (hk : kvec ≠ 0) (En Bn jh : CVec3)
    (hdivB : ⟪realToCVec kvec, Bn⟫_ℂ = 0) :
    (1 / 2 : ℝ) *
        (‖psatdModeE c dt kvec En Bn jh‖ ^ 2 +
          c ^ 2 * ‖psatdModeB c dt kvec En Bn jh‖ ^ 2 -
          ‖En‖ ^ 2 - c ^ 2 * ‖Bn‖ ^ 2) =
      -dt * Complex.re ⟪psatdModeMeanE c dt kvec En Bn jh, jh⟫_ℂ := by
  have hk_ne : ‖kvec‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  let k : ℝ := ‖kvec‖
  let uhat : Vec3 := k⁻¹ • kvec
  let khat : CVec3 := realToCVec uhat
  let C : ℝ := Real.cos (k * c * dt)
  let S : ℝ := Real.sin (k * c * dt)
  have huhat_norm : ‖uhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hk)),
      inv_mul_cancel₀ hk_ne]
  have huhat_sq : ‖uhat‖ ^ 2 = 1 := by rw [huhat_norm, one_pow]
  have hkhat_inner_self : ⟪khat, khat⟫_ℂ = 1 := by
    dsimp only [khat]
    rw [inner_realToCVec_eq, real_inner_self_eq_norm_sq, huhat_sq, Complex.ofReal_one]
  have hkhat_norm_sq : ‖khat‖ ^ 2 = 1 := by
    rw [cvec_norm_sq_eq_re, hkhat_inner_self, Complex.one_re]
  have hkvec_eq : realToCVec kvec = ((k : ℝ) : ℂ) • khat := by
    apply WithLp.ofLp_injective; ext i
    simp only [khat, uhat, k, ofLp_realToCVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk_ne)]
  have hdiv_hat : ⟪khat, Bn⟫_ℂ = 0 := by
    have h0 : ((k : ℝ) : ℂ) * ⟪khat, Bn⟫_ℂ = 0 := by
      rw [← Complex.conj_ofReal, ← Complex.star_def, ← cvec_inner_smul_left, ← hkvec_eq]
      exact hdivB
    exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hk_ne)
  let el : ℂ := ⟪khat, En⟫_ℂ
  let jl : ℂ := ⟪khat, jh⟫_ℂ
  let Ep : CVec3 := En - el • khat
  let jp : CVec3 := jh - jl • khat
  let Y : CVec3 := (c : ℂ) • cvecCross khat Bn
  have hEp_orth : ⟪khat, Ep⟫_ℂ = 0 := by
    dsimp only [Ep]
    rw [cvec_inner_sub_right, cvec_inner_smul_right, hkhat_inner_self, mul_one, sub_self]
  have hjp_orth : ⟪khat, jp⟫_ℂ = 0 := by
    dsimp only [jp]
    rw [cvec_inner_sub_right, cvec_inner_smul_right, hkhat_inner_self, mul_one, sub_self]
  have hY_orth : ⟪khat, Y⟫_ℂ = 0 := by
    dsimp only [Y, khat]
    rw [cvec_inner_smul_right, inner_realToCVec_self_cvecCross, mul_zero]
  have hcvecCross_Ep : cvecCross khat En = cvecCross khat Ep := by
    apply WithLp.ofLp_injective; ext i
    simp only [Ep, ofLp_cvecCross, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, crossProduct, LinearMap.mk₂_apply]
    fin_cases i <;> dsimp <;> ring
  have hcvecCross_jp : cvecCross khat jh = cvecCross khat jp := by
    apply WithLp.ofLp_injective; ext i
    simp only [jp, ofLp_cvecCross, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, crossProduct, LinearMap.mk₂_apply]
    fin_cases i <;> dsimp <;> ring
  have hY_norm_sq : ‖Y‖ ^ 2 = c ^ 2 * ‖Bn‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_cvecCross_realToCVec_sq, huhat_sq, hdiv_hat, Complex.normSq_zero]
    ring
  have hEn_sq : ‖En‖ ^ 2 = Complex.normSq el + ‖Ep‖ ^ 2 := by
    have hdecomp : En = el • khat + Ep := by simp [Ep]
    have horth : ⟪el • khat, Ep⟫_ℂ = 0 := by
      rw [cvec_inner_smul_left, hEp_orth, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (el • khat) Ep horth
    rw [← hdecomp] at hadd
    have hnorm_el : ‖el • khat‖ ^ 2 = Complex.normSq el := by
      rw [norm_smul, mul_pow, hkhat_norm_sq, mul_one, Complex.sq_norm]
    linarith [show ‖En‖ * ‖En‖ = ‖En‖ ^ 2 by ring,
      show ‖el • khat‖ * ‖el • khat‖ = ‖el • khat‖ ^ 2 by ring,
      show ‖Ep‖ * ‖Ep‖ = ‖Ep‖ ^ 2 by ring]
  have hjh_sq : ‖jh‖ ^ 2 = Complex.normSq jl + ‖jp‖ ^ 2 := by
    have hdecomp : jh = jl • khat + jp := by simp [jp]
    have horth : ⟪jl • khat, jp⟫_ℂ = 0 := by
      rw [cvec_inner_smul_left, hjp_orth, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (jl • khat) jp horth
    rw [← hdecomp] at hadd
    have hnorm_jl : ‖jl • khat‖ ^ 2 = Complex.normSq jl := by
      rw [norm_smul, mul_pow, hkhat_norm_sq, mul_one, Complex.sq_norm]
    linarith [show ‖jh‖ * ‖jh‖ = ‖jh‖ ^ 2 by ring,
      show ‖jl • khat‖ * ‖jl • khat‖ = ‖jl • khat‖ ^ 2 by ring,
      show ‖jp‖ * ‖jp‖ = ‖jp‖ ^ 2 by ring]
  let E1 := psatdModeE c dt kvec En Bn jh
  let B1 := psatdModeB c dt kvec En Bn jh
  let Em := psatdModeMeanE c dt kvec En Bn jh
  let α : ℝ := S / (k * c)
  let β : ℝ := (1 - C) / (k * c)
  have hE1_decomp : E1 = (el - (dt : ℂ) * jl) • khat +
      ((C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp) := by
    have hE1 : E1 = (C : ℂ) • En + (Complex.I * (S : ℂ) * (c : ℂ)) • cvecCross khat Bn -
        ((S / (k * c) : ℝ) : ℂ) • jh + (((1 - C : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
        (⟪khat, jh⟫_ℂ * ((S / (k * c) - dt : ℝ) : ℂ)) • khat := by
      dsimp only [E1]; rw [psatdModeE_def]; split_ifs with h0; · exact (hk h0).elim
      rfl
    apply WithLp.ofLp_injective; ext i
    have h1 := congr_arg (fun w : CVec3 ↦ WithLp.ofLp w i) hE1
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Ep, jp, Y, el, jl, α] at h1 ⊢
    rw [h1]; push_cast; ring
  have hE1_perp_orth :
      ⟪khat, (C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp⟫_ℂ = 0 := by
    have ha : ⟪khat, (C : ℂ) • Ep⟫_ℂ = 0 := by rw [cvec_inner_smul_right, hEp_orth, mul_zero]
    have hb : ⟪khat, (Complex.I * (S : ℂ)) • Y⟫_ℂ = 0 := by
      rw [cvec_inner_smul_right, hY_orth, mul_zero]
    have hc0 : ⟪khat, (α : ℂ) • jp⟫_ℂ = 0 := by rw [cvec_inner_smul_right, hjp_orth, mul_zero]
    rw [cvec_inner_sub_right, cvec_inner_add_right, ha, hb, hc0]; ring
  have hE1_sq : ‖E1‖ ^ 2 =
      Complex.normSq (el - (dt : ℂ) * jl) +
        ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp‖ ^ 2 := by
    have horth : ⟪(el - (dt : ℂ) * jl) • khat,
        (C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp⟫_ℂ = 0 := by
      rw [cvec_inner_smul_left, hE1_perp_orth, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      ((el - (dt : ℂ) * jl) • khat)
      ((C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp) horth
    rw [← hE1_decomp] at hadd
    have hnorm_long : ‖(el - (dt : ℂ) * jl) • khat‖ ^ 2 = Complex.normSq (el - (dt : ℂ) * jl) := by
      rw [norm_smul, mul_pow, hkhat_norm_sq, mul_one, Complex.sq_norm]
    linarith [show ‖E1‖ * ‖E1‖ = ‖E1‖ ^ 2 by ring,
      show ‖(el - (dt : ℂ) * jl) • khat‖ * ‖(el - (dt : ℂ) * jl) • khat‖ =
        ‖(el - (dt : ℂ) * jl) • khat‖ ^ 2 by ring,
      show ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp‖ *
          ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp‖ =
        ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp‖ ^ 2 by ring]
  have hB1_div : ⟪khat, B1⟫_ℂ = 0 := by
    have h0 : ⟪realToCVec kvec, B1⟫_ℂ = 0 := psatdModeB_preserves_divB c dt kvec En Bn jh hdivB
    rw [hkvec_eq, cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hk_ne)
  let Z : CVec3 := (c : ℂ) • cvecCross khat B1
  have hZ_norm_sq : ‖Z‖ ^ 2 = c ^ 2 * ‖B1‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_cvecCross_realToCVec_sq, huhat_sq, hB1_div, Complex.normSq_zero]
    ring
  have hZ_eq : Z = (C : ℂ) • Y + (Complex.I * (S : ℂ)) • Ep -
      (Complex.I * (β : ℂ)) • jp := by
    have hB1 : B1 = (C : ℂ) • Bn - (Complex.I * ((S / c : ℝ) : ℂ)) • cvecCross khat En +
        (Complex.I * (((1 - C) / (k * c ^ 2) : ℝ) : ℂ)) • cvecCross khat jh := by
      dsimp only [B1]; rw [psatdModeB_def]; split_ifs with h0; · exact (hk h0).elim
      rfl
    have hcross_B1 : cvecCross khat B1 =
        (C : ℂ) • cvecCross khat Bn -
          (Complex.I * ((S / c : ℝ) : ℂ)) • cvecCross khat (cvecCross khat Ep) +
          (Complex.I * (((1 - C) / (k * c ^ 2) : ℝ) : ℂ)) •
            cvecCross khat (cvecCross khat jp) := by
      rw [hB1, hcvecCross_Ep, hcvecCross_jp]
      apply WithLp.ofLp_injective; ext i
      simp only [ofLp_cvecCross, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, crossProduct, LinearMap.mk₂_apply]
      fin_cases i <;> dsimp <;> ring
    rw [cvecCross_realToCVec_cvecCross, cvecCross_realToCVec_cvecCross, hEp_orth, hjp_orth,
      huhat_sq] at hcross_B1
    simp only [zero_smul, Complex.ofReal_one, one_smul, zero_sub] at hcross_B1
    apply WithLp.ofLp_injective; ext i
    have h1 := congr_arg (fun w : CVec3 ↦ WithLp.ofLp w i) hcross_B1
    simp only [Z, Y, β, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, WithLp.ofLp_neg, Pi.neg_apply] at h1 ⊢
    rw [h1]
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    push_cast; field_simp [hc_c, hk_c]; ring
  have hEm_decomp : Em = (el - ((dt / 2 : ℝ) : ℂ) * jl) • khat +
      (((α / dt : ℝ) : ℂ) • Ep + (Complex.I * ((β / dt : ℝ) : ℂ)) • Y -
        ((β / (k * c * dt) : ℝ) : ℂ) • jp) := by
    have hEm : Em = ((S / (k * c * dt) : ℝ) : ℂ) • En +
        (Complex.I * (((1 - C) / (k * dt) : ℝ) : ℂ)) • cvecCross khat Bn -
        (((1 - C) / (k ^ 2 * c ^ 2 * dt) : ℝ) : ℂ) • jh +
        (((1 - S / (k * c * dt) : ℝ) : ℂ) * ⟪khat, En⟫_ℂ) • khat +
        (⟪khat, jh⟫_ℂ * (((1 - C) / (k ^ 2 * c ^ 2 * dt) - dt / 2 : ℝ) : ℂ)) • khat := by
      dsimp only [Em]; rw [psatdModeMeanE_def]; split_ifs with h0; · exact (hk h0).elim
      rfl
    apply WithLp.ofLp_injective; ext i
    have h1 := congr_arg (fun w : CVec3 ↦ WithLp.ofLp w i) hEm
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Ep, jp, Y, el, jl, α, β] at h1 ⊢
    rw [h1]
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hdt_c : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
    push_cast
    change ((S : ℂ) / ((k : ℂ) * (c : ℂ) * (dt : ℂ)) * WithLp.ofLp En i +
        Complex.I * ((1 - (C : ℂ)) / ((k : ℂ) * (dt : ℂ))) *
          WithLp.ofLp (cvecCross khat Bn) i -
        (1 - (C : ℂ)) / ((k : ℂ) ^ 2 * (c : ℂ) ^ 2 * (dt : ℂ)) * WithLp.ofLp jh i +
        (1 - (S : ℂ) / ((k : ℂ) * (c : ℂ) * (dt : ℂ))) * ⟪khat, En⟫_ℂ *
          WithLp.ofLp khat i +
        ⟪khat, jh⟫_ℂ * ((1 - (C : ℂ)) / ((k : ℂ) ^ 2 * (c : ℂ) ^ 2 * (dt : ℂ)) -
          (dt : ℂ) / 2) * WithLp.ofLp khat i) =
      (⟪khat, En⟫_ℂ - (dt : ℂ) / 2 * ⟪khat, jh⟫_ℂ) * WithLp.ofLp khat i +
        ((S : ℂ) / ((k : ℂ) * (c : ℂ)) / (dt : ℂ) *
            (WithLp.ofLp En i - ⟪khat, En⟫_ℂ * WithLp.ofLp khat i) +
          Complex.I * ((1 - (C : ℂ)) / ((k : ℂ) * (c : ℂ)) / (dt : ℂ)) *
            ((c : ℂ) * WithLp.ofLp (cvecCross khat Bn) i) -
          (1 - (C : ℂ)) / ((k : ℂ) * (c : ℂ)) / ((k : ℂ) * (c : ℂ) * (dt : ℂ)) *
            (WithLp.ofLp jh i - ⟪khat, jh⟫_ℂ * WithLp.ofLp khat i))
    field_simp [hc_c, hdt_c, hk_c]; ring
  let W1 := (C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y - (α : ℂ) • jp
  have hW1_sq : ‖W1‖ ^ 2 =
      C ^ 2 * ‖Ep‖ ^ 2 + S ^ 2 * ‖Y‖ ^ 2 + α ^ 2 * ‖jp‖ ^ 2 +
        2 * C * S * Complex.re ⟪Ep, Complex.I • Y⟫_ℂ -
        2 * α * C * Complex.re ⟪Ep, jp⟫_ℂ -
        2 * α * S * Complex.re ⟪Complex.I • Y, jp⟫_ℂ := by
    have h1 : ‖W1‖ ^ 2 =
        ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y‖ ^ 2 -
          2 * α * Complex.re ⟪(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y, jp⟫_ℂ +
          α ^ 2 * ‖jp‖ ^ 2 := norm_sub_smul_sq_cvec _ jp α
    have h2 : ‖(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y‖ ^ 2 =
        C ^ 2 * ‖Ep‖ ^ 2 + 2 * C * S * Complex.re ⟪Ep, Complex.I • Y⟫_ℂ +
          S ^ 2 * ‖Y‖ ^ 2 := by
      have hn1 : ‖(C : ℂ) • Ep‖ ^ 2 = C ^ 2 * ‖Ep‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn2 : ‖(Complex.I * (S : ℂ)) • Y‖ ^ 2 = S ^ 2 * ‖Y‖ ^ 2 := by
        rw [norm_smul, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      have hin : ⟪(C : ℂ) • Ep, (Complex.I * (S : ℂ)) • Y⟫_ℂ =
          ((C * S : ℝ) : ℂ) * ⟪Ep, Complex.I • Y⟫_ℂ := by
        rw [cvec_inner_smul_left, cvec_inner_smul_right, cvec_inner_smul_right Complex.I,
          Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [norm_add_sq (𝕜 := ℂ), hn1, hn2]
      have hre : (RCLike.re : ℂ → ℝ) ⟪(C : ℂ) • Ep, (Complex.I * (S : ℂ)) • Y⟫_ℂ =
          Complex.re ⟪(C : ℂ) • Ep, (Complex.I * (S : ℂ)) • Y⟫_ℂ := rfl
      rw [hre, hin]; simp only [Complex.re_ofReal_mul]; ring
    have h3 : ⟪(C : ℂ) • Ep + (Complex.I * (S : ℂ)) • Y, jp⟫_ℂ =
        (C : ℂ) * ⟪Ep, jp⟫_ℂ + (S : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ := by
      rw [cvec_inner_add_left, cvec_inner_smul_left, cvec_inner_smul_left,
        cvec_inner_smul_left Complex.I, Complex.star_def, Complex.conj_ofReal, map_mul,
        Complex.conj_ofReal]; ring
    rw [h1, h2, h3]; simp only [Complex.add_re, Complex.re_ofReal_mul]; ring
  have hZ_sq : ‖Z‖ ^ 2 =
      C ^ 2 * ‖Y‖ ^ 2 + S ^ 2 * ‖Ep‖ ^ 2 + β ^ 2 * ‖jp‖ ^ 2 -
        2 * C * S * Complex.re ⟪Ep, Complex.I • Y⟫_ℂ -
        2 * S * β * Complex.re ⟪Ep, jp⟫_ℂ +
        2 * C * β * Complex.re ⟪Complex.I • Y, jp⟫_ℂ := by
    have h1 : ‖Z‖ ^ 2 =
        ‖(C : ℂ) • Y + (Complex.I * (S : ℂ)) • Ep‖ ^ 2 -
          2 * Complex.re ⟪(C : ℂ) • Y + (Complex.I * (S : ℂ)) • Ep,
            (Complex.I * (β : ℂ)) • jp⟫_ℂ +
          ‖(Complex.I * (β : ℂ)) • jp‖ ^ 2 := by rw [hZ_eq, norm_sub_sq (𝕜 := ℂ)]; rfl
    have h2 : ‖(C : ℂ) • Y + (Complex.I * (S : ℂ)) • Ep‖ ^ 2 =
        C ^ 2 * ‖Y‖ ^ 2 - 2 * C * S * Complex.re ⟪Ep, Complex.I • Y⟫_ℂ +
          S ^ 2 * ‖Ep‖ ^ 2 := by
      have hn1 : ‖(C : ℂ) • Y‖ ^ 2 = C ^ 2 * ‖Y‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn2 : ‖(Complex.I * (S : ℂ)) • Ep‖ ^ 2 = S ^ 2 * ‖Ep‖ ^ 2 := by
        rw [norm_smul, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      have hin : ⟪(C : ℂ) • Y, (Complex.I * (S : ℂ)) • Ep⟫_ℂ =
          -((C * S : ℝ) : ℂ) * star ⟪Ep, Complex.I • Y⟫_ℂ := by
        have hs : (Complex.I * (S : ℂ)) • Ep = (S : ℂ) • (Complex.I • Ep) := by
          rw [mul_comm, mul_smul]
        rw [hs, cvec_inner_smul_left, cvec_inner_smul_right, Complex.star_def,
          Complex.conj_ofReal, ← inner_conj_symm (𝕜 := ℂ)]
        have hIep : ⟪Complex.I • Ep, Y⟫_ℂ = -Complex.I * ⟪Ep, Y⟫_ℂ := by
          rw [cvec_inner_smul_left, Complex.star_def, Complex.conj_I]
        have hIY : ⟪Ep, Complex.I • Y⟫_ℂ = Complex.I * ⟪Ep, Y⟫_ℂ := by
          rw [cvec_inner_smul_right]
        change (C : ℂ) * ((S : ℂ) * (starRingEnd ℂ) ⟪Complex.I • Ep, Y⟫_ℂ) =
          -((C * S : ℝ) : ℂ) * star ⟪Ep, Complex.I • Y⟫_ℂ
        rw [hIep, hIY]; simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I]
        push_cast; ring
      rw [norm_add_sq (𝕜 := ℂ), hn1, hn2]
      have hre : (RCLike.re : ℂ → ℝ) ⟪(C : ℂ) • Y, (Complex.I * (S : ℂ)) • Ep⟫_ℂ =
          Complex.re ⟪(C : ℂ) • Y, (Complex.I * (S : ℂ)) • Ep⟫_ℂ := rfl
      rw [hre, hin]
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
      ring
    have h3 : ⟪(C : ℂ) • Y + (Complex.I * (S : ℂ)) • Ep, (Complex.I * (β : ℂ)) • jp⟫_ℂ =
        -((C * β : ℝ) : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ + ((S * β : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ := by
      have ha : ⟪(C : ℂ) • Y, (Complex.I * (β : ℂ)) • jp⟫_ℂ =
          -((C * β : ℝ) : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ := by
        rw [cvec_inner_smul_left, cvec_inner_smul_right, cvec_inner_smul_left Complex.I,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hb : ⟪(Complex.I * (S : ℂ)) • Ep, (Complex.I * (β : ℂ)) • jp⟫_ℂ =
          ((S * β : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ := by
        rw [cvec_inner_smul_left, cvec_inner_smul_right, Complex.star_def, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        calc
          (-Complex.I * (S : ℂ)) * (Complex.I * (β : ℂ) * ⟪Ep, jp⟫_ℂ)
              = -(Complex.I ^ 2) * ((S : ℂ) * (β : ℂ)) * ⟪Ep, jp⟫_ℂ := by ring
          _ = ((S * β : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ := by rw [Complex.I_sq]; push_cast; ring
      rw [cvec_inner_add_left, ha, hb]
    have h4 : ‖(Complex.I * (β : ℂ)) • jp‖ ^ 2 = β ^ 2 * ‖jp‖ ^ 2 := by
      rw [norm_smul, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, h2, h3, h4]
    simp only [Complex.add_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]; ring
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    dsimp [C, S]; rw [add_comm]; exact Real.sin_sq_add_cos_sq (k * c * dt)
  have hk_c : k * c ≠ 0 := mul_ne_zero hk_ne hc
  have hαβ_sq : α ^ 2 + β ^ 2 = 2 * β / (k * c) := by
    dsimp [α, β]
    calc
      (S / (k * c)) ^ 2 + ((1 - C) / (k * c)) ^ 2
          = (S ^ 2 + C ^ 2 + 1 - 2 * C) / (k * c) ^ 2 := by ring
      _ = 2 * ((1 - C) / (k * c)) / (k * c) := by
            rw [add_comm (S ^ 2) (C ^ 2), hCS]; field_simp [hk_c]; ring
  have hαβ_1 : α * C + S * β = α := by dsimp [α, β]; field_simp [hk_c]; ring
  have hαβ_2 : α * S - C * β = β := by
    dsimp [α, β]
    calc
      (S / (k * c)) * S - C * ((1 - C) / (k * c))
          = (S ^ 2 + C ^ 2 - C) / (k * c) := by ring
      _ = (1 - C) / (k * c) := by rw [add_comm (S ^ 2) (C ^ 2), hCS]
  have hRHS : Complex.re ⟪Em, jh⟫_ℂ =
      Complex.re (star (el - ((dt / 2 : ℝ) : ℂ) * jl) * jl) +
        (α / dt) * Complex.re ⟪Ep, jp⟫_ℂ +
        (β / dt) * Complex.re ⟪Complex.I • Y, jp⟫_ℂ -
        (β / (k * c * dt)) * ‖jp‖ ^ 2 := by
    have hjh_decomp : jh = jl • khat + jp := by simp [jp]
    have hEm_perp_orth :
        ⟪khat, ((α / dt : ℝ) : ℂ) • Ep + (Complex.I * ((β / dt : ℝ) : ℂ)) • Y -
          ((β / (k * c * dt) : ℝ) : ℂ) • jp⟫_ℂ = 0 := by
      have h1 : ⟪khat, ((α / dt : ℝ) : ℂ) • Ep⟫_ℂ = 0 := by
        rw [cvec_inner_smul_right, hEp_orth, mul_zero]
      have h2 : ⟪khat, (Complex.I * ((β / dt : ℝ) : ℂ)) • Y⟫_ℂ = 0 := by
        rw [cvec_inner_smul_right, hY_orth, mul_zero]
      have h3 : ⟪khat, ((β / (k * c * dt) : ℝ) : ℂ) • jp⟫_ℂ = 0 := by
        rw [cvec_inner_smul_right, hjp_orth, mul_zero]
      rw [cvec_inner_sub_right, cvec_inner_add_right, h1, h2, h3]; ring
    have horth1 : ⟪(el - ((dt / 2 : ℝ) : ℂ) * jl) • khat, jp⟫_ℂ = 0 := by
      rw [cvec_inner_smul_left, hjp_orth, mul_zero]
    have horth2 : ⟪((α / dt : ℝ) : ℂ) • Ep + (Complex.I * ((β / dt : ℝ) : ℂ)) • Y -
        ((β / (k * c * dt) : ℝ) : ℂ) • jp, jl • khat⟫_ℂ = 0 := by
      rw [cvec_inner_smul_right, ← inner_conj_symm (𝕜 := ℂ), hEm_perp_orth, map_zero, mul_zero]
    have hin_long : ⟪(el - ((dt / 2 : ℝ) : ℂ) * jl) • khat, jl • khat⟫_ℂ =
        star (el - ((dt / 2 : ℝ) : ℂ) * jl) * jl := by
      rw [cvec_inner_smul_left, cvec_inner_smul_right, hkhat_inner_self, mul_one, mul_comm]
    have hin_perp : ⟪((α / dt : ℝ) : ℂ) • Ep + (Complex.I * ((β / dt : ℝ) : ℂ)) • Y -
        ((β / (k * c * dt) : ℝ) : ℂ) • jp, jp⟫_ℂ =
        ((α / dt : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ + ((β / dt : ℝ) : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ -
          ((β / (k * c * dt) : ℝ) : ℂ) * ⟪jp, jp⟫_ℂ := by
      have h1 : ⟪((α / dt : ℝ) : ℂ) • Ep, jp⟫_ℂ = ((α / dt : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ := by
        rw [cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal]
      have h2 : ⟪(Complex.I * ((β / dt : ℝ) : ℂ)) • Y, jp⟫_ℂ =
          ((β / dt : ℝ) : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ := by
        have hs : (Complex.I * ((β / dt : ℝ) : ℂ)) • Y = ((β / dt : ℝ) : ℂ) • (Complex.I • Y) := by
          rw [mul_comm, mul_smul]
        rw [hs, cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal]
      have h3 : ⟪((β / (k * c * dt) : ℝ) : ℂ) • jp, jp⟫_ℂ =
          ((β / (k * c * dt) : ℝ) : ℂ) * ⟪jp, jp⟫_ℂ := by
        rw [cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal]
      rw [cvec_inner_sub_left, cvec_inner_add_left, h1, h2, h3]
    have htotal : ⟪Em, jh⟫_ℂ =
        star (el - ((dt / 2 : ℝ) : ℂ) * jl) * jl +
          (((α / dt : ℝ) : ℂ) * ⟪Ep, jp⟫_ℂ + ((β / dt : ℝ) : ℂ) * ⟪Complex.I • Y, jp⟫_ℂ -
            ((β / (k * c * dt) : ℝ) : ℂ) * ⟪jp, jp⟫_ℂ) := by
      conv_lhs => rw [hEm_decomp, hjh_decomp]
      rw [cvec_inner_add_left, cvec_inner_add_right, cvec_inner_add_right,
        hin_long, horth1, horth2, hin_perp]; ring
    rw [htotal, cvec_norm_sq_eq_re jp]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hlong_id :
      (1 / 2 : ℝ) * (Complex.normSq (el - (dt : ℂ) * jl) - Complex.normSq el) =
        -dt * Complex.re (star (el - ((dt / 2 : ℝ) : ℂ) * jl) * jl) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  rw [hE1_sq, ← hZ_norm_sq, hEn_sq, ← hY_norm_sq, hW1_sq, hZ_sq, hRHS]
  have htrans :
      (1 / 2 : ℝ) *
          ((C ^ 2 + S ^ 2) * (‖Ep‖ ^ 2 + ‖Y‖ ^ 2) + (α ^ 2 + β ^ 2) * ‖jp‖ ^ 2 -
            2 * (α * C + S * β) * Complex.re ⟪Ep, jp⟫_ℂ -
            2 * (α * S - C * β) * Complex.re ⟪Complex.I • Y, jp⟫_ℂ -
            ‖Ep‖ ^ 2 - ‖Y‖ ^ 2) =
        -dt * ((α / dt) * Complex.re ⟪Ep, jp⟫_ℂ +
          (β / dt) * Complex.re ⟪Complex.I • Y, jp⟫_ℂ -
          (β / (k * c * dt)) * ‖jp‖ ^ 2) := by
    rw [hCS, hαβ_sq, hαβ_1, hαβ_2]
    have h1 : dt * (α / dt) = α := mul_div_cancel₀ α hdt
    have h2 : dt * (β / dt) = β := mul_div_cancel₀ β hdt
    have h3 : dt * (β / (k * c * dt)) = β / (k * c) := by field_simp [hdt, hk_ne, hc]
    calc
      (1 / 2 : ℝ) *
          (1 * (‖Ep‖ ^ 2 + ‖Y‖ ^ 2) + (2 * β / (k * c)) * ‖jp‖ ^ 2 -
            2 * α * Complex.re ⟪Ep, jp⟫_ℂ - 2 * β * Complex.re ⟪Complex.I • Y, jp⟫_ℂ -
            ‖Ep‖ ^ 2 - ‖Y‖ ^ 2)
          = -α * Complex.re ⟪Ep, jp⟫_ℂ - β * Complex.re ⟪Complex.I • Y, jp⟫_ℂ +
              (β / (k * c)) * ‖jp‖ ^ 2 := by ring
      _ = -(dt * (α / dt)) * Complex.re ⟪Ep, jp⟫_ℂ -
            (dt * (β / dt)) * Complex.re ⟪Complex.I • Y, jp⟫_ℂ +
            (dt * (β / (k * c * dt))) * ‖jp‖ ^ 2 := by rw [h1, h2, h3]
      _ = -dt * ((α / dt) * Complex.re ⟪Ep, jp⟫_ℂ +
            (β / dt) * Complex.re ⟪Complex.I • Y, jp⟫_ℂ -
            (β / (k * c * dt)) * ‖jp‖ ^ 2) := by ring
  linarith

/-- Exact mode-by-mode PSATD electromagnetic energy balance (`eq:PSATD_update`,
`eq:PSATD_meanfield`): for every wavevector $\mathbf{k}$ and divergence-free magnetic mode
$\mathbf{k} \cdot \widehat{\mathbf{B}}^n = 0$ (Maxwell's equation $\nabla \cdot \mathbf{B} = 0$),
the one-step spectral energy increment equals
$-\Delta t \mathrm{Re}\langle \mathcal{F}[\langle \mathbf{E}_h \rangle_n^{n+1}],
\mathcal{F}[\mathbf{j}_h] \rangle$. -/
theorem psatd_mode_energy_identity {c dt : ℝ} (hc : c ≠ 0) (hdt : dt ≠ 0)
    (kvec : Vec3) (En Bn jh : CVec3)
    (hdivB : ⟪realToCVec kvec, Bn⟫_ℂ = 0) :
    (1 / 2 : ℝ) *
        (‖psatdModeE c dt kvec En Bn jh‖ ^ 2 +
          c ^ 2 * ‖psatdModeB c dt kvec En Bn jh‖ ^ 2 -
          ‖En‖ ^ 2 - c ^ 2 * ‖Bn‖ ^ 2) =
      -dt * Complex.re ⟪psatdModeMeanE c dt kvec En Bn jh, jh⟫_ℂ := by
  by_cases hk : kvec = 0
  · simp only [psatdModeE_def, psatdModeB_def, psatdModeMeanE_def, hk, ↓reduceIte]
    have hsub_in : ⟪En - ((dt / 2 : ℝ) : ℂ) • jh, jh⟫_ℂ =
        ⟪En, jh⟫_ℂ - ((dt / 2 : ℝ) : ℂ) * ⟪jh, jh⟫_ℂ := by
      rw [cvec_inner_sub_left, cvec_inner_smul_left, Complex.star_def, Complex.conj_ofReal]
    rw [norm_sub_smul_sq_cvec En jh dt, hsub_in, cvec_norm_sq_eq_re jh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; ring
  · exact psatd_nonzero_mode_identity hc hdt hk En Bn jh hdivB

/-- Parseval-scaled discrete Fourier transform predicate relating physical-space inner products
$\sum_h \langle \mathbf{U}_h, \mathbf{V}_h \rangle$ to Fourier-space inner products
$\alpha \sum_{\mathbf{k}} \mathrm{Re} \langle \mathcal{F}[\mathbf{U}]_{\mathbf{k}},
\mathcal{F}[\mathbf{V}]_{\mathbf{k}} \rangle$. -/
def IsScaledDFT {ι_h ι_k : Type*} [Fintype ι_h] [Fintype ι_k]
    (α : ℝ) (F : (ι_h → Vec3) → (ι_k → CVec3)) : Prop :=
  ∀ u v : ι_h → Vec3,
    ∑ h : ι_h, ⟪u h, v h⟫ = α * ∑ k : ι_k, Complex.re ⟪F u k, F v k⟫_ℂ

lemma isScaledDFT_iff {ι_h ι_k : Type*} [Fintype ι_h] [Fintype ι_k]
    (α : ℝ) (F : (ι_h → Vec3) → (ι_k → CVec3)) :
    IsScaledDFT α F ↔
      ∀ u v : ι_h → Vec3,
        ∑ h : ι_h, ⟪u h, v h⟫ = α * ∑ k : ι_k, Complex.re ⟪F u k, F v k⟫_ℂ := by
  unfold IsScaledDFT; rfl

/-- Two-cell periodic discrete Fourier transform on `Fin 2 → Vec3`. -/
def dftFin2 (u : Fin 2 → Vec3) (k : Fin 2) : CVec3 :=
  if k = 0 then realToCVec (u 0 + u 1) else realToCVec (u 0 - u 1)

lemma dftFin2_def (u : Fin 2 → Vec3) (k : Fin 2) :
    dftFin2 u k = if k = 0 then realToCVec (u 0 + u 1) else realToCVec (u 0 - u 1) := by
  unfold dftFin2; rfl

/-- Non-vacuity witness: `dftFin2` satisfies `IsScaledDFT (1 / 2)` on the 2-cell periodic mesh. -/
theorem isScaledDFT_dftFin2 : IsScaledDFT (1 / 2 : ℝ) dftFin2 := by
  rw [isScaledDFT_iff]
  intro u v
  simp only [Fin.sum_univ_two, dftFin2_def, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [inner_realToCVec_eq, inner_realToCVec_eq, Complex.ofReal_re, Complex.ofReal_re,
    inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  ring

/-! ### Exact total discrete energy conservation theorems -/

private lemma energy_balance_of_increments {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {dt vol : ℝ} (hvol : vol ≠ 0) (w : ι_p → ℝ) (v_eff x_half : ι_p → Vec3)
    (xg : ι_h → Vec3) (S : Vec3 → ℝ) (E_eff j_half : ι_h → Vec3)
    (K_n K_next : ι_p → ℝ) (P_n P_next : ι_h → ℝ)
    (hj : j_half = depositCurrent vol w v_eff x_half xg S)
    (hkin : ∑ p : ι_p, (K_next p - K_n p) =
      ∑ p : ι_p, w p * (dt * ⟪v_eff p, interpField E_eff xg S (x_half p)⟫))
    (hfield : dt * vol * ∑ h : ι_h, ⟪E_eff h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h, (P_next h - P_n h)) :
    ∑ p : ι_p, K_next p + (vol / 2) * ∑ h : ι_h, P_next h =
      ∑ p : ι_p, K_n p + (vol / 2) * ∑ h : ι_h, P_n h := by
  have hp2f := dt_vol_sum_inner_current_eq (dt := dt) hvol w v_eff x_half E_eff xg S
  rw [← hj] at hp2f
  have hsum_part : ∑ p : ι_p, w p * (dt * ⟪v_eff p, interpField E_eff xg S (x_half p)⟫) =
      dt * ∑ p : ι_p, w p * ⟪v_eff p, interpField E_eff xg S (x_half p)⟫ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  have hbal : ∑ p : ι_p, (K_next p - K_n p) + (vol / 2) * ∑ h : ι_h, (P_next h - P_n h) = 0 := by
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hbal; linarith

private lemma classical_kinetic_increment_eq {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {dt : ℝ} (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half v_n v_star v_dag v_next : ι_p → Vec3) (E_eff B_eff : ι_h → Vec3)
    (hvdag : ∀ p : ι_p,
      v_dag p = v_n p + dt • (interpField E_eff xg S (x_half p) +
        vecCross (v_star p) (interpField B_eff xg S (x_half p))))
    (hcon : ∀ p : ι_p, ClassicalEnergyConstraint (v_n p) (v_star p) (v_dag p) (v_next p)) :
    ∑ p : ι_p, ((w p / 2) * ‖v_next p‖ ^ 2 - (w p / 2) * ‖v_n p‖ ^ 2) =
      ∑ p : ι_p, w p * (dt * ⟪v_star p, interpField E_eff xg S (x_half p)⟫) := by
  rw [sum_classical_energyConstraint w v_n v_star v_dag v_next hcon]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdiff : v_dag p - v_n p = dt • (interpField E_eff xg S (x_half p) +
      vecCross (v_star p) (interpField B_eff xg S (x_half p))) := by rw [hvdag p]; abel
  rw [hdiff, inner_smul_right, inner_add_right, inner_self_vecCross, add_zero]

private lemma rel_kinetic_increment_eq {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt : ℝ} (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star u_dag u_next : ι_p → Vec3) (E_eff B_eff : ι_h → Vec3)
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_eff xg S (x_half p) +
        vecCross (properToVel c (u_star p)) (interpField B_eff xg S (x_half p))))
    (hcon : ∀ p : ι_p, EnergyConstraint c (u_n p) (u_star p) (u_dag p) (u_next p)) :
    ∑ p : ι_p,
        (w p * c ^ 2 * (lorentzFactor c (u_next p) - 1) -
          w p * c ^ 2 * (lorentzFactor c (u_n p) - 1)) =
      ∑ p : ι_p, w p *
        (dt * ⟪properToVel c (u_star p), interpField E_eff xg S (x_half p)⟫) := by
  have h1 := sum_rel_energyConstraint w u_n u_star u_dag u_next hcon
  have h2 : ∑ p : ι_p,
      (w p * c ^ 2 * (lorentzFactor c (u_next p) - 1) -
        w p * c ^ 2 * (lorentzFactor c (u_n p) - 1)) =
      ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (u_next p) - lorentzFactor c (u_n p)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [h2, h1]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdiff : u_dag p - u_n p = dt • (interpField E_eff xg S (x_half p) +
      vecCross (properToVel c (u_star p)) (interpField B_eff xg S (x_half p))) := by
    rw [hudag p]; abel
  rw [hdiff, inner_smul_right, inner_add_right, inner_self_vecCross, add_zero]

/-- Exact total energy conservation for the non-relativistic Crank–Nicolson PIC scheme
(`eq:EMbasic`, `main.tex:354-418`). -/
theorem classical_cn_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half v_n v_star v_dag v_next : ι_p → Vec3)
    (E_n B_n E_next B_next E_half B_half j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w v_star x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hBhalf : B_half = (1 / 2 : ℝ) • (B_n + B_next))
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half - j_half))
    (hB : B_next = B_n - dt • curl E_half)
    (hvdag : ∀ p : ι_p,
      v_dag p = v_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (v_star p) (interpField B_half xg S (x_half p))))
    (hcon : ∀ p : ι_p, ClassicalEnergyConstraint (v_n p) (v_star p) (v_dag p) (v_next p)) :
    classicalTotalEnergy c vol w v_next E_next B_next =
      classicalTotalEnergy c vol w v_n E_n B_n := by
  have hfield : dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        ((‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) - (‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)) := by
    rw [cn_field_energy_identity hIBP hEhalf hBhalf hE hB]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; ring
  rw [classicalTotalEnergy_def, classicalTotalEnergy_def]
  exact energy_balance_of_increments hvol w v_star x_half xg S E_half j_half
    (fun p ↦ (w p / 2) * ‖v_n p‖ ^ 2) (fun p ↦ (w p / 2) * ‖v_next p‖ ^ 2)
    (fun h ↦ ‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)
    (fun h ↦ ‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) hj
    (classical_kinetic_increment_eq w xg S x_half v_n v_star v_dag v_next E_half B_half hvdag hcon)
    hfield

/-- Exact total energy conservation for the non-relativistic FDTD PIC scheme (`eq:EMleapfrog`,
`eq:nonstd_energy`, `main.tex:422-437`). -/
theorem classical_fdtd_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (hcurl_add : ∀ F G : ι_h → Vec3, curl (F + G) = curl F + curl G)
    (hcurl_smul : ∀ (a : ℝ) (F : ι_h → Vec3), curl (a • F) = a • curl F)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half v_n v_star v_dag v_next : ι_p → Vec3)
    (E_n E_next E_half B_half_prev B_half_next B_half_next2 j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w v_star x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hB1 : B_half_next = B_half_prev - dt • curl E_n)
    (hB2 : B_half_next2 = B_half_next - dt • curl E_next)
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half_next - j_half))
    (hvdag : ∀ p : ι_p,
      v_dag p = v_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (v_star p) (interpField B_half_next xg S (x_half p))))
    (hcon : ∀ p : ι_p, ClassicalEnergyConstraint (v_n p) (v_star p) (v_dag p) (v_next p)) :
    classicalFdtdEnergy c vol w v_next E_next B_half_next B_half_next2 =
      classicalFdtdEnergy c vol w v_n E_n B_half_prev B_half_next := by
  have hfield : dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        ((‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫) -
          (‖E_n h‖ ^ 2 + c ^ 2 * ⟪B_half_prev h, B_half_next h⟫)) := by
    rw [fdtd_field_energy_identity hIBP hcurl_add hcurl_smul hEhalf hB1 hB2 hE]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; ring
  rw [classicalFdtdEnergy_def, classicalFdtdEnergy_def]
  exact energy_balance_of_increments hvol w v_star x_half xg S E_half j_half
    (fun p ↦ (w p / 2) * ‖v_n p‖ ^ 2) (fun p ↦ (w p / 2) * ‖v_next p‖ ^ 2)
    (fun h ↦ ‖E_n h‖ ^ 2 + c ^ 2 * ⟪B_half_prev h, B_half_next h⟫)
    (fun h ↦ ‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫) hj
    (classical_kinetic_increment_eq w xg S x_half v_n v_star v_dag v_next
      E_half B_half_next hvdag hcon)
    hfield

/-- Exact total relativistic energy conservation for the Crank–Nicolson PIC scheme
(`eq:EMbasic_relativistic`, `main.tex:472-510`) whenever every particle satisfies
`EnergyConstraint c (u_n p) (u_star p) (u_dag p) (u_next p)`. -/
theorem relativistic_cn_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star u_dag u_next : ι_p → Vec3)
    (E_n B_n E_next B_next E_half B_half j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w (fun p ↦ properToVel c (u_star p)) x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hBhalf : B_half = (1 / 2 : ℝ) • (B_n + B_next))
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half - j_half))
    (hB : B_next = B_n - dt • curl E_half)
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (properToVel c (u_star p)) (interpField B_half xg S (x_half p))))
    (hcon : ∀ p : ι_p, EnergyConstraint c (u_n p) (u_star p) (u_dag p) (u_next p)) :
    relativisticTotalEnergy c vol w u_next E_next B_next =
      relativisticTotalEnergy c vol w u_n E_n B_n := by
  have hfield : dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        ((‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) - (‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)) := by
    rw [cn_field_energy_identity hIBP hEhalf hBhalf hE hB]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; ring
  rw [relativisticTotalEnergy_def, relativisticTotalEnergy_def]
  exact energy_balance_of_increments hvol w (fun p ↦ properToVel c (u_star p)) x_half xg S
    E_half j_half
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_n p) - 1))
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_next p) - 1))
    (fun h ↦ ‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)
    (fun h ↦ ‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) hj
    (rel_kinetic_increment_eq w xg S x_half u_n u_star u_dag u_next E_half B_half hudag hcon)
    hfield

/-- Exact total relativistic energy conservation for the explicit Crank–Nicolson PIC scheme
using the analytic optimal velocity update $\mathbf{u}_p^{n+1} =
G^r(\mathbf{u}_p^n, \mathbf{u}_p^*, \mathbf{u}_p^\dagger)$ (`eq:EMbasic_relativistic`,
`eq:Gamma_formula`) whenever $0 < c$, $\mathbf{u}_p^\dagger \ne \mathbf{0}$, and
$1 \le \gamma_{\mathrm{target}}$ for every particle. -/
theorem relativistic_cn_opt_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hc : 0 < c) (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star u_dag u_next : ι_p → Vec3)
    (E_n B_n E_next B_next E_half B_half j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w (fun p ↦ properToVel c (u_star p)) x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hBhalf : B_half = (1 / 2 : ℝ) • (B_n + B_next))
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half - j_half))
    (hB : B_next = B_n - dt • curl E_half)
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (properToVel c (u_star p)) (interpField B_half xg S (x_half p))))
    (hudag_ne : ∀ p : ι_p, u_dag p ≠ 0)
    (hfeas : ∀ p : ι_p, 1 ≤ energyTargetGamma c (u_n p) (u_star p) (u_dag p))
    (hopt : ∀ p : ι_p, u_next p = relOptVelocity c (u_n p) (u_star p) (u_dag p)) :
    relativisticTotalEnergy c vol w u_next E_next B_next =
      relativisticTotalEnergy c vol w u_n E_n B_n := by
  refine relativistic_cn_energy_conserved hvol hIBP w xg S x_half u_n u_star u_dag u_next
    E_n B_n E_next B_next E_half B_half j_half hj hEhalf hBhalf hE hB hudag ?_
  intro p; rw [hopt p]; exact relOptVelocity_satisfies_constraint hc (hudag_ne p) (hfeas p)

/-- Exact total relativistic energy conservation for the explicit FDTD PIC scheme
(`eq:EMleapfrog` in Section 3.4, `main.tex:604-616`) with staggered magnetic field energy
`relativisticFdtdEnergy`. -/
theorem relativistic_fdtd_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (hcurl_add : ∀ F G : ι_h → Vec3, curl (F + G) = curl F + curl G)
    (hcurl_smul : ∀ (a : ℝ) (F : ι_h → Vec3), curl (a • F) = a • curl F)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star u_dag u_next : ι_p → Vec3)
    (E_n E_next E_half B_half_prev B_half_next B_half_next2 j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w (fun p ↦ properToVel c (u_star p)) x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hB1 : B_half_next = B_half_prev - dt • curl E_n)
    (hB2 : B_half_next2 = B_half_next - dt • curl E_next)
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half_next - j_half))
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (properToVel c (u_star p)) (interpField B_half_next xg S (x_half p))))
    (hcon : ∀ p : ι_p, EnergyConstraint c (u_n p) (u_star p) (u_dag p) (u_next p)) :
    relativisticFdtdEnergy c vol w u_next E_next B_half_next B_half_next2 =
      relativisticFdtdEnergy c vol w u_n E_n B_half_prev B_half_next := by
  have hfield : dt * vol * ∑ h : ι_h, ⟪E_half h, j_half h⟫ =
      -(vol / 2) * ∑ h : ι_h,
        ((‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫) -
          (‖E_n h‖ ^ 2 + c ^ 2 * ⟪B_half_prev h, B_half_next h⟫)) := by
    rw [fdtd_field_energy_identity hIBP hcurl_add hcurl_smul hEhalf hB1 hB2 hE]
    congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; ring
  rw [relativisticFdtdEnergy_def, relativisticFdtdEnergy_def]
  exact energy_balance_of_increments hvol w (fun p ↦ properToVel c (u_star p)) x_half xg S
    E_half j_half
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_n p) - 1))
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_next p) - 1))
    (fun h ↦ ‖E_n h‖ ^ 2 + c ^ 2 * ⟪B_half_prev h, B_half_next h⟫)
    (fun h ↦ ‖E_next h‖ ^ 2 + c ^ 2 * ⟪B_half_next h, B_half_next2 h⟫) hj
    (rel_kinetic_increment_eq w xg S x_half u_n u_star u_dag u_next E_half B_half_next hudag hcon)
    hfield

/-- Exact total relativistic energy conservation for the explicit PSATD PIC scheme
(`eq:EM_PSATD_relativistic`, `main.tex:619-632`) when the Fourier transform `F` satisfies
Parseval scaling (`IsScaledDFT α F`), the magnetic modes satisfy discrete
$\nabla \cdot \mathbf{B} = 0$, and the particle push uses the time-averaged PSATD electric
field `E_mean` ($\langle \mathbf{E}_h \rangle_n^{n+1}$). -/
theorem relativistic_psatd_energy_conserved {ι_p ι_h ι_k : Type*}
    [Fintype ι_p] [Fintype ι_h] [Fintype ι_k]
    {c dt vol α : ℝ} (hc : c ≠ 0) (hdt : dt ≠ 0) (hvol : vol ≠ 0)
    (kvec : ι_k → Vec3) (F : (ι_h → Vec3) → (ι_k → CVec3))
    (hF : IsScaledDFT α F)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star u_dag u_next : ι_p → Vec3)
    (E_n B_n E_next B_next E_mean B_half j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w (fun p ↦ properToVel c (u_star p)) x_half xg S)
    (hdivB : ∀ k : ι_k, ⟪realToCVec (kvec k), F B_n k⟫_ℂ = 0)
    (hFE : ∀ k : ι_k, F E_next k = psatdModeE c dt (kvec k) (F E_n k) (F B_n k) (F j_half k))
    (hFB : ∀ k : ι_k, F B_next k = psatdModeB c dt (kvec k) (F E_n k) (F B_n k) (F j_half k))
    (hFmean : ∀ k : ι_k,
      F E_mean k = psatdModeMeanE c dt (kvec k) (F E_n k) (F B_n k) (F j_half k))
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_mean xg S (x_half p) +
        vecCross (properToVel c (u_star p)) (interpField B_half xg S (x_half p))))
    (hcon : ∀ p : ι_p, EnergyConstraint c (u_n p) (u_star p) (u_dag p) (u_next p)) :
    relativisticTotalEnergy c vol w u_next E_next B_next =
      relativisticTotalEnergy c vol w u_n E_n B_n := by
  have hnorm_parseval : ∀ U : ι_h → Vec3,
      ∑ h : ι_h, ‖U h‖ ^ 2 = α * ∑ k : ι_k, ‖F U k‖ ^ 2 := by
    intro U
    have hUU := (isScaledDFT_iff α F).mp hF U U
    have hL : ∑ h : ι_h, ⟪U h, U h⟫ = ∑ h : ι_h, ‖U h‖ ^ 2 :=
      Finset.sum_congr rfl fun h _ ↦ real_inner_self_eq_norm_sq (U h)
    have hR : ∑ k : ι_k, Complex.re ⟪F U k, F U k⟫_ℂ = ∑ k : ι_k, ‖F U k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (cvec_norm_sq_eq_re (F U k)).symm
    rw [hL, hR] at hUU; exact hUU
  have hfield_psatd :
      dt * vol * ∑ h : ι_h, ⟪E_mean h, j_half h⟫ =
        -(vol / 2) * ∑ h : ι_h,
          ((‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) - (‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)) := by
    have hEj := (isScaledDFT_iff α F).mp hF E_mean j_half
    have hmode_sum :
        (1 / 2 : ℝ) * ∑ k : ι_k,
            (‖F E_next k‖ ^ 2 + c ^ 2 * ‖F B_next k‖ ^ 2 - ‖F E_n k‖ ^ 2 - c ^ 2 * ‖F B_n k‖ ^ 2) =
          -dt * ∑ k : ι_k, Complex.re ⟪F E_mean k, F j_half k⟫_ℂ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hFE k, hFB k, hFmean k]
      exact psatd_mode_energy_identity hc hdt (kvec k) (F E_n k) (F B_n k) (F j_half k) (hdivB k)
    have hsum_phys :
        ∑ h : ι_h,
            ((‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) - (‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)) =
          α * ∑ k : ι_k,
            (‖F E_next k‖ ^ 2 + c ^ 2 * ‖F B_next k‖ ^ 2 -
              ‖F E_n k‖ ^ 2 - c ^ 2 * ‖F B_n k‖ ^ 2) := by
      have h1 : ∑ h : ι_h,
          ((‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) - (‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)) =
          (∑ h : ι_h, ‖E_next h‖ ^ 2) + c ^ 2 * (∑ h : ι_h, ‖B_next h‖ ^ 2) -
            (∑ h : ι_h, ‖E_n h‖ ^ 2) - c ^ 2 * (∑ h : ι_h, ‖B_n h‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
      have h2 : ∑ k : ι_k,
          (‖F E_next k‖ ^ 2 + c ^ 2 * ‖F B_next k‖ ^ 2 - ‖F E_n k‖ ^ 2 - c ^ 2 * ‖F B_n k‖ ^ 2) =
          (∑ k : ι_k, ‖F E_next k‖ ^ 2) + c ^ 2 * (∑ k : ι_k, ‖F B_next k‖ ^ 2) -
            (∑ k : ι_k, ‖F E_n k‖ ^ 2) - c ^ 2 * (∑ k : ι_k, ‖F B_n k‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [h1, h2, hnorm_parseval E_next, hnorm_parseval B_next, hnorm_parseval E_n,
        hnorm_parseval B_n]; ring
    rw [hEj, hsum_phys]
    calc
      dt * vol * (α * ∑ k : ι_k, Complex.re ⟪F E_mean k, F j_half k⟫_ℂ)
          = -(vol * α) * (-dt * ∑ k : ι_k, Complex.re ⟪F E_mean k, F j_half k⟫_ℂ) := by ring
      _ = -(vol * α) * ((1 / 2 : ℝ) * ∑ k : ι_k,
            (‖F E_next k‖ ^ 2 + c ^ 2 * ‖F B_next k‖ ^ 2 -
              ‖F E_n k‖ ^ 2 - c ^ 2 * ‖F B_n k‖ ^ 2)) := by rw [hmode_sum]
      _ = -(vol / 2) * (α * ∑ k : ι_k,
            (‖F E_next k‖ ^ 2 + c ^ 2 * ‖F B_next k‖ ^ 2 -
              ‖F E_n k‖ ^ 2 - c ^ 2 * ‖F B_n k‖ ^ 2)) := by ring
  rw [relativisticTotalEnergy_def, relativisticTotalEnergy_def]
  exact energy_balance_of_increments hvol w (fun p ↦ properToVel c (u_star p)) x_half xg S
    E_mean j_half
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_n p) - 1))
    (fun p ↦ w p * c ^ 2 * (lorentzFactor c (u_next p) - 1))
    (fun h ↦ ‖E_n h‖ ^ 2 + c ^ 2 * ‖B_n h‖ ^ 2)
    (fun h ↦ ‖E_next h‖ ^ 2 + c ^ 2 * ‖B_next h‖ ^ 2) hj
    (rel_kinetic_increment_eq w xg S x_half u_n u_star u_dag u_next E_mean B_half hudag hcon)
    hfield_psatd

/-- Appendix C trapezoidal-velocity average
$\mathbf{v}_p^* = (\mathbf{u}_p^{**} + \mathbf{u}_p^n) / (\gamma_p^{**} + \gamma_p^n)$
(`sec:alt_version`, `main.tex:950`). -/
noncomputable def altTrapVel (c : ℝ) (un ustar2 : Vec3) : Vec3 :=
  (lorentzFactor c ustar2 + lorentzFactor c un)⁻¹ • (ustar2 + un)

lemma altTrapVel_def (c : ℝ) (un ustar2 : Vec3) :
    altTrapVel c un ustar2 =
      (lorentzFactor c ustar2 + lorentzFactor c un)⁻¹ • (ustar2 + un) := by
  unfold altTrapVel; rfl

/-- The Appendix C trapezoidal-velocity average is strictly subluminal whenever $c > 0$. -/
lemma norm_altTrapVel_lt {c : ℝ} (hc : 0 < c) (un ustar2 : Vec3) :
    ‖altTrapVel c un ustar2‖ < c := by
  have hγ_pos : 0 < lorentzFactor c ustar2 + lorentzFactor c un := by
    linarith [lorentzFactor_pos c ustar2, lorentzFactor_pos c un]
  have h1 : ‖ustar2‖ < lorentzFactor c ustar2 * c := by
    have hlt := norm_properToVel_lt hc ustar2
    rw [properToVel_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lorentzFactor_pos c ustar2)),
      inv_mul_lt_iff₀ (lorentzFactor_pos c ustar2)] at hlt; exact hlt
  have h2 : ‖un‖ < lorentzFactor c un * c := by
    have hlt := norm_properToVel_lt hc un
    rw [properToVel_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lorentzFactor_pos c un)),
      inv_mul_lt_iff₀ (lorentzFactor_pos c un)] at hlt; exact hlt
  rw [altTrapVel_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos),
    inv_mul_lt_iff₀ hγ_pos]
  calc
    ‖ustar2 + un‖ ≤ ‖ustar2‖ + ‖un‖ := norm_add_le ustar2 un
    _ < lorentzFactor c ustar2 * c + lorentzFactor c un * c := add_lt_add h1 h2
    _ = (lorentzFactor c ustar2 + lorentzFactor c un) * c := by ring

/-- Exact total relativistic energy conservation for the Appendix C trapezoidal-velocity scheme
(`sec:alt_version`, `main.tex:948-958`). -/
theorem relativistic_alt_energy_conserved {ι_p ι_h : Type*} [Fintype ι_p] [Fintype ι_h]
    {c dt vol : ℝ} (hc : 0 < c) (hvol : vol ≠ 0)
    {curl : (ι_h → Vec3) → (ι_h → Vec3)} (hIBP : HasDiscreteIBP curl)
    (w : ι_p → ℝ) (xg : ι_h → Vec3) (S : Vec3 → ℝ)
    (x_half u_n u_star2 u_dag u_next : ι_p → Vec3)
    (E_n B_n E_next B_next E_half B_half j_half : ι_h → Vec3)
    (hj : j_half = depositCurrent vol w (fun p ↦ altTrapVel c (u_n p) (u_star2 p)) x_half xg S)
    (hEhalf : E_half = (1 / 2 : ℝ) • (E_n + E_next))
    (hBhalf : B_half = (1 / 2 : ℝ) • (B_n + B_next))
    (hE : E_next = E_n + dt • (c ^ 2 • curl B_half - j_half))
    (hB : B_next = B_n - dt • curl E_half)
    (hudag : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (altTrapVel c (u_n p) (u_star2 p)) (interpField B_half xg S (x_half p))))
    (hcon : ∀ p : ι_p,
      EnergyConstraint c (u_n p) (velToProper c (altTrapVel c (u_n p) (u_star2 p)))
        (u_dag p) (u_next p)) :
    relativisticTotalEnergy c vol w u_next E_next B_next =
      relativisticTotalEnergy c vol w u_n E_n B_n := by
  have hvel_eq : ∀ p : ι_p,
      properToVel c (velToProper c (altTrapVel c (u_n p) (u_star2 p))) =
        altTrapVel c (u_n p) (u_star2 p) := fun p ↦
    properToVel_velToProper hc (norm_altTrapVel_lt hc (u_n p) (u_star2 p))
  have hj' : j_half = depositCurrent vol w
      (fun p ↦ properToVel c (velToProper c (altTrapVel c (u_n p) (u_star2 p))))
      x_half xg S := by rw [hj]; congr 1; ext p; rw [hvel_eq p]
  have hudag' : ∀ p : ι_p,
      u_dag p = u_n p + dt • (interpField E_half xg S (x_half p) +
        vecCross (properToVel c (velToProper c (altTrapVel c (u_n p) (u_star2 p))))
          (interpField B_half xg S (x_half p))) := by
    intro p; rw [hvel_eq p]; exact hudag p
  exact relativistic_cn_energy_conserved hvol hIBP w xg S x_half u_n
    (fun p ↦ velToProper c (altTrapVel c (u_n p) (u_star2 p))) u_dag u_next
    E_n B_n E_next B_next E_half B_half j_half hj' hEhalf hBhalf hE hB hudag' hcon

/-! ### Non-degenerate relativistic Crank–Nicolson step witness -/

private def periodicCurl3 (F : Fin 3 → Vec3) (h : Fin 3) : Vec3 :=
  vecCross (WithLp.toLp 2 ![0, 0, 1]) (F (h + 1) - F (h - 1))

private lemma periodicCurl3_hasDiscreteIBP : HasDiscreteIBP periodicCurl3 := by
  rw [hasDiscreteIBP_iff]
  intro F G
  have hterm : ∀ u v : Vec3,
      ⟪u, vecCross (WithLp.toLp 2 ![0, 0, 1]) v⟫ =
        -⟪v, vecCross (WithLp.toLp 2 ![0, 0, 1]) u⟫ := by
    intro u v
    rw [inner_vecCross_perm u, inner_vecCross_perm v, vecCross_anticomm v u,
      inner_neg_right, neg_neg]
  simp only [Fin.sum_univ_three, periodicCurl3]
  rw [hterm (G 0), hterm (G 1), hterm (G 2)]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) - 1 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) - 1 = 1 from rfl]
  simp only [vecCross_sub_right, inner_sub_left, inner_sub_right]; ring

/-- Jointly satisfiable non-degenerate relativistic Crank–Nicolson PIC step witness on a
2-particle (`Fin 2`), 3-cell (`Fin 3`) periodic mesh with $c = 1$, $\Delta t = 1 / 10$,
$|\mathbf{h}| = 1$, counter-streaming relativistic proper velocities $\mathbf{u}_0^n \ne \mathbf{0}$
and $\mathbf{u}_1^n = -\mathbf{u}_0^n$, nonzero fields $\mathbf{E}^n \ne \mathbf{0}$ and
$\mathbf{B}^n \ne \mathbf{0}$, and exact conservation of `relativisticTotalEnergy`. -/
theorem nondegenerate_relativistic_cn_step_exists :
    ∃ (curl : (Fin 3 → Vec3) → (Fin 3 → Vec3))
      (w : Fin 2 → ℝ) (xg : Fin 3 → Vec3) (S : Vec3 → ℝ)
      (x_half u_n u_star u_dag u_next : Fin 2 → Vec3)
      (E_n B_n E_next B_next E_half B_half j_half : Fin 3 → Vec3),
      HasDiscreteIBP curl ∧
      u_n 0 ≠ 0 ∧ u_n 1 = -u_n 0 ∧
      E_n ≠ 0 ∧ B_n ≠ 0 ∧
      j_half = depositCurrent 1 w (fun p ↦ properToVel 1 (u_star p)) x_half xg S ∧
      E_half = (1 / 2 : ℝ) • (E_n + E_next) ∧
      B_half = (1 / 2 : ℝ) • (B_n + B_next) ∧
      E_next = E_n + (1 / 10 : ℝ) • ((1 : ℝ) ^ 2 • curl B_half - j_half) ∧
      B_next = B_n - (1 / 10 : ℝ) • curl E_half ∧
      (∀ p : Fin 2,
        u_dag p = u_n p + (1 / 10 : ℝ) • (interpField E_half xg S (x_half p) +
          vecCross (properToVel 1 (u_star p)) (interpField B_half xg S (x_half p)))) ∧
      (∀ p : Fin 2, u_dag p ≠ 0) ∧
      (∀ p : Fin 2, 1 ≤ energyTargetGamma 1 (u_n p) (u_star p) (u_dag p)) ∧
      (∀ p : Fin 2, u_next p = relOptVelocity 1 (u_n p) (u_star p) (u_dag p)) ∧
      relativisticTotalEnergy 1 1 w u_next E_next B_next =
        relativisticTotalEnergy 1 1 w u_n E_n B_n := by
  let e1 : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let e2 : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  let e3 : Vec3 := WithLp.toLp 2 ![0, 0, 1]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let xg : Fin 3 → Vec3 := fun _ ↦ 0
  let S : Vec3 → ℝ := fun _ ↦ 1
  let x_half : Fin 2 → Vec3 := fun _ ↦ 0
  let u_n : Fin 2 → Vec3 := fun p ↦ if p = 0 then e1 else -e1
  let u_star : Fin 2 → Vec3 := u_n
  let E_n : Fin 3 → Vec3 := fun _ ↦ e2
  let B_n : Fin 3 → Vec3 := fun _ ↦ e3
  let E_next : Fin 3 → Vec3 := E_n
  let B_next : Fin 3 → Vec3 := B_n
  let E_half : Fin 3 → Vec3 := (1 / 2 : ℝ) • (E_n + E_next)
  let B_half : Fin 3 → Vec3 := (1 / 2 : ℝ) • (B_n + B_next)
  let j_half : Fin 3 → Vec3 := fun _ ↦ 0
  let u_dag : Fin 2 → Vec3 := fun p ↦
    u_n p + (1 / 10 : ℝ) • (interpField E_half xg S (x_half p) +
      vecCross (properToVel 1 (u_star p)) (interpField B_half xg S (x_half p)))
  let u_next : Fin 2 → Vec3 := fun p ↦ relOptVelocity 1 (u_n p) (u_star p) (u_dag p)
  have he1_ne : e1 ≠ 0 := by
    intro h; have h0 := congr_arg (fun v : Vec3 ↦ WithLp.ofLp v 0) h; simp [e1] at h0
  have he2_ne : e2 ≠ 0 := by
    intro h; have h1 := congr_arg (fun v : Vec3 ↦ WithLp.ofLp v 1) h; simp [e2] at h1
  have he3_ne : e3 ≠ 0 := by
    intro h; have h2 := congr_arg (fun v : Vec3 ↦ WithLp.ofLp v 2) h; simp [e3] at h2
  have hun0_ne : u_n 0 ≠ 0 := by simpa [u_n] using he1_ne
  have hun1_eq : u_n 1 = -u_n 0 := by simp [u_n]
  have hEn_ne : E_n ≠ 0 := fun h ↦ he2_ne (congr_fun h 0)
  have hBn_ne : B_n ≠ 0 := fun h ↦ he3_ne (congr_fun h 0)
  have hEhalf_eq : E_half = E_n := by
    ext h i; simp only [E_half, E_next, Pi.smul_apply, Pi.add_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add]; ring
  have hBhalf_eq : B_half = B_n := by
    ext h i; simp only [B_half, B_next, Pi.smul_apply, Pi.add_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add]; ring
  have hj_eq : j_half = depositCurrent 1 w (fun p ↦ properToVel 1 (u_star p)) x_half xg S := by
    ext h
    have hγ_neg : lorentzFactor 1 (-e1) = lorentzFactor 1 e1 := by simp [lorentzFactor_def]
    simp only [j_half, depositCurrent_def, Fin.sum_univ_two, w, S, u_star, u_n, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, inv_one, one_smul, one_mul, properToVel_def,
      hγ_neg, smul_neg, add_neg_cancel]
  have hcurl_E : periodicCurl3 E_half = 0 := by ext h; simp [periodicCurl3, hEhalf_eq, E_n]
  have hcurl_B : periodicCurl3 B_half = 0 := by ext h; simp [periodicCurl3, hBhalf_eq, B_n]
  have hE_upd : E_next = E_n + (1 / 10 : ℝ) • ((1 : ℝ) ^ 2 • periodicCurl3 B_half - j_half) := by
    ext h; simp [E_next, hcurl_B, j_half]
  have hB_upd : B_next = B_n - (1 / 10 : ℝ) • periodicCurl3 E_half := by
    ext h; simp [B_next, hcurl_E]
  have hudag_comp0 : ∀ p : Fin 2, WithLp.ofLp (u_dag p) 0 = WithLp.ofLp (u_n p) 0 := by
    intro p; fin_cases p <;>
      simp [u_dag, interpField_def, hEhalf_eq, hBhalf_eq, E_n, B_n, S,
        properToVel_def, ofLp_vecCross, crossProduct, u_star, u_n, e1, e2, e3]
  have hudag_ne : ∀ p : Fin 2, u_dag p ≠ 0 := by
    intro p hp; have h0 := congr_arg (fun v : Vec3 ↦ WithLp.ofLp v 0) hp
    rw [hudag_comp0 p] at h0; fin_cases p <;> simp [u_n, e1] at h0
  have hfeas : ∀ p : Fin 2, 1 ≤ energyTargetGamma 1 (u_n p) (u_star p) (u_dag p) := by
    intro p; rw [energyTargetGamma_def]
    have horth : ⟪properToVel 1 (u_star p), u_dag p - u_n p⟫ = 0 := by
      have hdiff : u_dag p - u_n p = (1 / 10 : ℝ) • (interpField E_half xg S (x_half p) +
          vecCross (properToVel 1 (u_star p)) (interpField B_half xg S (x_half p))) := by
        simp [u_dag]
      rw [hdiff, inner_smul_right, inner_add_right, inner_self_vecCross, add_zero,
        inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases p <;>
        simp [u_star, u_n, properToVel_def, interpField_def, hEhalf_eq, E_n, S, e1, e2]
    rw [horth, zero_div, add_zero]; exact one_le_lorentzFactor 1 (u_n p)
  refine ⟨periodicCurl3, w, xg, S, x_half, u_n, u_star, u_dag, u_next,
    E_n, B_n, E_next, B_next, E_half, B_half, j_half,
    periodicCurl3_hasDiscreteIBP, hun0_ne, hun1_eq, hEn_ne, hBn_ne,
    hj_eq, rfl, rfl, hE_upd, hB_upd, fun _ ↦ rfl, hudag_ne, hfeas, fun _ ↦ rfl, ?_⟩
  exact relativistic_cn_opt_energy_conserved zero_lt_one one_ne_zero periodicCurl3_hasDiscreteIBP
    w xg S x_half u_n u_star u_dag u_next E_n B_n E_next B_next E_half B_half j_half
    hj_eq rfl rfl hE_upd hB_upd (fun _ ↦ rfl) hudag_ne hfeas (fun _ ↦ rfl)

end

end Papers.arxiv_2605_18542
