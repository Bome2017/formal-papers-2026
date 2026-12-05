module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Češek, Aleš Vavpetič, "A Quadratic
   $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra", arXiv:2606.25697,
   https://arxiv.org/abs/2606.25697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25697.RingTriangulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ring Triangulation: Geometric Continuity, Parabolicity, and Regular $n$-Gon Instantiation

Proofs of interior $C^0$, $G^1$, and $G^2$ continuity across all shared edges and reflection
planes of the three representative patches `\mathbf{p}_1, \mathbf{p}_2, \mathbf{p}_3`, outer-edge
$G^1$/$G^2$ continuity with respect to the great-circle plane through the polygon edge and the
origin, parabolicity (zero Gaussian curvature) on `\Delta_1`, and instantiation at
`c = \cos(\pi / n)` (`n \ge 3`).

## Main declarations

- `Papers.arxiv_2606_25697.ringPatch12_C0_G1`, `Papers.arxiv_2606_25697.ringPatch23_C0_G1`:
  interior $C^0$ and $G^1$ continuity between `\mathbf{p}_1` and `\mathbf{p}_2`, and between
  `\mathbf{p}_2` and `\mathbf{p}_3`.
- `Papers.arxiv_2606_25697.ringPatch2HalfControl`,
  `Papers.arxiv_2606_25697.ringPatch3HalfControl`,
  `Papers.arxiv_2606_25697.ringPatch2_sigma_G1_G2`,
  `Papers.arxiv_2606_25697.ringPatch3_sigma_G1_G2`: $G^1$ and $G^2$ continuity across the
  symmetry plane `\Sigma` inside `\Delta_2` and `\Delta_3`.
- `Papers.arxiv_2606_25697.ringPatch1_outer_edge_G1_G2`: $G^1$ and $G^2$ continuity along the
  outer edge `\mathbf{p}_1(\xi, 0)` with respect to the great-circle plane through the edge
  endpoints and the origin.
- `Papers.arxiv_2606_25697.ringPatch1_dxixi`, `Papers.arxiv_2606_25697.ringPatch1_dxieta`,
  `Papers.arxiv_2606_25697.ringPatch1_detadeta`,
  `Papers.arxiv_2606_25697.ringPatch1_second_partials_fderiv`,
  `Papers.arxiv_2606_25697.ringPatch1_parabolic`: second partial derivatives and identically
  zero Gaussian curvature on `\Delta_1` (`L N - M^2 = 0`).
- `Papers.arxiv_2606_25697.cos_pi_div_mem_Ioo`,
  `Papers.arxiv_2606_25697.ringTriangulation_regular_ngon`: regular $n$-gon instantiation at
  `c = \cos(\pi / n)` (`n \ge 3`).

## Source correspondence

- `Archimedean.tex` (`arXiv:2606.25697`), Section 4
  (`\label{sec:Triangulation}`, lines 350–370) and Table 1 caption (`\label{tab:errors}`,
  line 437).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25697

open scoped RealInnerProductSpace

/-! ### Interior $C^0$, $G^1$, and $G^2$ Continuity Conditions -/

/-- Across the common boundary `\mathbf{p}_1(0, \eta) = \mathbf{p}_2(0, \eta)`, the patches
`\mathbf{p}_1` and `\mathbf{p}_2` join with $C^0$ and $G^1$ continuity with explicit gluing
functions `s_1(\eta) \ne 0` and `t_1(\eta)` for all `\eta \in [0, 1]`. -/
theorem ringPatch12_C0_G1 {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) :
    (∀ η : ℝ, ringPatch1 c r x₁ 0 η = ringPatch2 c r x₁ 0 η) ∧
    ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      s₁ η ≠ 0 ∧
      quadPatch_dxi (ringPatch2Control c r x₁) 0 η =
        s₁ η • quadPatch_dxi (ringPatch1Control c r x₁) 0 η +
        t₁ η • quadPatch_deta (ringPatch1Control c r x₁) 0 η := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, hz, hz0, hD⟩
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hD_pos : 0 < 1 - (1 - c ^ 2) * r ^ 2 := by
    have h1 : (1 - c ^ 2) * r ^ 2 < 1 * 1 := by nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · intro η
    simp [ringPatch1_apply, ringPatch2_apply, quadPatch_apply]
  · let s₁ : ℝ → ℝ := fun η ↦
      (x₁ * (c * x₁ - r) * (1 - (1 - c ^ 2) * r ^ 2)) /
        (r * ((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η)))
    let t₁ : ℝ → ℝ := fun η ↦ (r - 2 * c * x₁) / r - 2 * s₁ η
    refine ⟨s₁, t₁, fun η hη ↦ ?_⟩
    have hη1 : η ≤ 1 := hη.2
    have hlin_pos : 0 < (c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η) := by
      have hcrη : c * r * η ≤ c * r := by nlinarith [mul_pos hc0 hr0]
      have hmono : (1 - c ^ 2) * r ^ 2 * (x₁ - c * r) ≤
          (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hfac : 0 < (c * r - x₁) * (1 - (1 - c ^ 2) * r ^ 2) :=
        mul_pos (by linarith) hD_pos
      linarith
    have hden_ne :
        r * ((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η)) ≠ 0 :=
      mul_ne_zero hr_ne (ne_of_gt hlin_pos)
    refine ⟨?_, ?_⟩
    · dsimp [s₁]
      have hcxr : c * x₁ - r < 0 := by nlinarith
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hx0) (ne_of_lt hcxr)) hD) hden_ne
    · rw [(quadPatch_dxi_deta_eq (ringPatch2Control c r x₁) 0 η).1,
        (quadPatch_dxi_deta_eq (ringPatch1Control c r x₁) 0 η).1,
        (quadPatch_dxi_deta_eq (ringPatch1Control c r x₁) 0 η).2,
        ringPatch2Control_101_eq (le_of_lt hc2)]
      simp only [ringPatch2Control_002, ringPatch2Control_011,
        ringPatch2Control_110, ringPatch1Control_002, ringPatch1Control_101,
        ringPatch1Control_200, ringPatch1Control_011, ringPatch1Control_110,
        ringPatch1Control_020, ringX2_eq, ringY2_eq, ringX3_eq, ringZ1_eq, ringZ3_eq]
      dsimp [t₁, s₁]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      set L : ℝ := (c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η)
      have hL_ne : L ≠ 0 := ne_of_gt hlin_pos
      refine vec3_ext ?_ ?_ ?_
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [hc0, hr_ne, hD, hL_ne]
        dsimp [D, L]
        ring_nf
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [hr_ne, hD, hL_ne]
        dsimp [D, L]
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [hc0, hr_ne, hz0, hD, hL_ne]
        dsimp [D, L]
        ring_nf
        simp only [hs, hz]
        ring

/-- Across the common boundary `\mathbf{p}_2(\eta, 1 - \eta) = \mathbf{p}_3(0, \eta)`, the
patches `\mathbf{p}_2` and `\mathbf{p}_3` join with $C^0$ and $G^1$ continuity with explicit
gluing coefficients `s_1(\eta) \ne 0` and `t_1(\eta)` for all `\eta \in [0, 1]`. -/
theorem ringPatch23_C0_G1 {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) :
    (∀ η : ℝ, ringPatch2 c r x₁ η (1 - η) = ringPatch3 c r x₁ 0 η) ∧
    ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      s₁ η ≠ 0 ∧
      quadPatch_dxi (ringPatch3Control c r x₁) 0 η =
        s₁ η • quadPatch_dxi (ringPatch2Control c r x₁) η (1 - η) +
        t₁ η • (quadPatch_deta (ringPatch2Control c r x₁) η (1 - η) -
          quadPatch_dxi (ringPatch2Control c r x₁) η (1 - η)) := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, _, hz0, _⟩
  have hrcx_pos : 0 < r - c * x₁ := by nlinarith
  have hrcx : r - c * x₁ ≠ 0 := ne_of_gt hrcx_pos
  refine ⟨?_, ?_⟩
  · intro η
    simp only [ringPatch2_apply, ringPatch3_apply, quadPatch_apply,
      ringPatch3Control_002, ringPatch3Control_011, ringPatch3Control_020]
    have hzero : 1 - η - (1 - η) = 0 := by ring
    rw [hzero]
    module
  · let s₁ : ℝ → ℝ := fun _ ↦ c * x₁ / (r - c * x₁)
    let t₁ : ℝ → ℝ := fun _ ↦ -(r - 2 * c * x₁) / (2 * (r - c * x₁))
    refine ⟨s₁, t₁, fun η _ ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · dsimp [s₁]
      exact div_ne_zero (mul_ne_zero (ne_of_gt hc0) (ne_of_gt hx0)) hrcx
    · rw [(quadPatch_dxi_deta_eq (ringPatch3Control c r x₁) 0 η).1,
        (quadPatch_dxi_deta_eq (ringPatch2Control c r x₁) η (1 - η)).1,
        (quadPatch_dxi_deta_eq (ringPatch2Control c r x₁) η (1 - η)).2,
        ringPatch2Control_200_eq (le_of_lt hc2), ringPatch2Control_101_eq (le_of_lt hc2),
        ringPatch3Control_002, ringPatch3Control_011, ringPatch3Control_101,
        ringPatch3Control_110_eq (le_of_lt hc2)]
      simp only [ringPatch2Control_002, ringPatch2Control_011, ringPatch2Control_020,
        ringPatch2Control_110, ringPatch1Control_002, ringPatch1Control_011,
        ringPatch1Control_020, ringX2_eq, ringY2_eq, ringX3_eq, ringX4_eq, ringZ1_eq,
        ringZ3_eq, ringZ4_eq]
      dsimp [s₁, t₁]
      set M : ℝ := r - c * x₁
      refine vec3_ext ?_ ?_ ?_
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [hc0, hrcx]
        dsimp [M]
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [hc0, hrcx]
        dsimp [M]
        ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [hc0, hz0, hrcx]
        dsimp [M]
        ring_nf
        simp only [hs]
        ring

/-- Half-patch control net of `\Delta_2` on the `+\Sigma` side of the symmetry plane `\Sigma`
(reparametrizing `(\xi, \eta) \mapsto \mathbf{p}_2(\xi / 2, \xi / 2 + \eta)` so `\eta = 0` lies
along `\Sigma`). -/
noncomputable def ringPatch2HalfControl (c r x₁ : ℝ) : ℕ × ℕ × ℕ → Vec3
  | (0, 0, 2) => ringPatch2Control c r x₁ (0, 0, 2)
  | (1, 0, 1) =>
      (1 / 2 : ℝ) • (ringPatch2Control c r x₁ (0, 1, 1) + ringPatch2Control c r x₁ (1, 0, 1))
  | (2, 0, 0) =>
      (1 / 4 : ℝ) • (ringPatch2Control c r x₁ (0, 2, 0) +
        (2 : ℝ) • ringPatch2Control c r x₁ (1, 1, 0) + ringPatch2Control c r x₁ (2, 0, 0))
  | (0, 1, 1) => ringPatch2Control c r x₁ (0, 1, 1)
  | (1, 1, 0) =>
      (1 / 2 : ℝ) • (ringPatch2Control c r x₁ (0, 2, 0) + ringPatch2Control c r x₁ (1, 1, 0))
  | (0, 2, 0) => ringPatch2Control c r x₁ (0, 2, 0)
  | _ => 0

/-- Half-patch control net of `\Delta_3` on the `+\Sigma` side of the symmetry plane `\Sigma`
(reparametrizing `(\xi, \eta) \mapsto \mathbf{p}_3(1 - \xi - \eta, \xi / 2)` so `\eta = 0` lies
along `\Sigma`). -/
noncomputable def ringPatch3HalfControl (c r x₁ : ℝ) : ℕ × ℕ × ℕ → Vec3
  | (0, 0, 2) => ringPatch3Control c r x₁ (2, 0, 0)
  | (1, 0, 1) =>
      (1 / 2 : ℝ) • (ringPatch3Control c r x₁ (1, 0, 1) + ringPatch3Control c r x₁ (1, 1, 0))
  | (2, 0, 0) =>
      (1 / 4 : ℝ) • (ringPatch3Control c r x₁ (0, 0, 2) +
        (2 : ℝ) • ringPatch3Control c r x₁ (0, 1, 1) + ringPatch3Control c r x₁ (0, 2, 0))
  | (0, 1, 1) => ringPatch3Control c r x₁ (1, 0, 1)
  | (1, 1, 0) =>
      (1 / 2 : ℝ) • (ringPatch3Control c r x₁ (0, 0, 2) + ringPatch3Control c r x₁ (0, 1, 1))
  | (0, 2, 0) => ringPatch3Control c r x₁ (0, 0, 2)
  | _ => 0

private lemma norm_cross_eq_sq {u₀ u₁ : Vec3} {c lam : ℝ} (hc : c ^ 2 ≤ 1)
    (hcross : cross3 u₀ u₁ = lam • vec3 (Real.sqrt (1 - c ^ 2)) c 0) :
    ‖cross3 u₀ u₁‖ ^ 2 = lam ^ 2 := by
  have hnv : ‖vec3 (Real.sqrt (1 - c ^ 2)) c 0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_coord]; simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination Real.sq_sqrt (sub_nonneg.mpr hc)
  rw [hcross, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnv, mul_one]

private lemma reflectPlane_eq_reflectSigma_of_normal {c : ℝ} (hc : c ^ 2 ≤ 1)
    {P₀ u₀ u₁ : Vec3} (hP₀ : Real.sqrt (1 - c ^ 2) * P₀ 0 + c * P₀ 1 = 0)
    {lam : ℝ} (hlam : lam ≠ 0)
    (hcross : cross3 u₀ u₁ = lam • vec3 (Real.sqrt (1 - c ^ 2)) c 0) (X : Vec3) :
    reflectPlane P₀ u₀ u₁ X = reflectSigma c X := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hP₀' : Real.sqrt (1 - c ^ 2) * P₀.ofLp 0 + c * P₀.ofLp 1 = 0 := hP₀
  rw [reflectPlane_def, orthProjPlane_def, norm_cross_eq_sq hc hcross, hcross]
  refine vec3_ext ?_ ?_ ?_
  · simp only [inner_eq_coord, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, reflectSigma_apply_zero]
    field_simp [hlam2]
    linear_combination (2 * Real.sqrt (1 - c ^ 2)) * hP₀'
  · simp only [inner_eq_coord, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, reflectSigma_apply_one]
    field_simp [hlam2]
    linear_combination (2 * c) * hP₀'
  · simp only [inner_eq_coord, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, reflectSigma_apply_two]
    field_simp [hlam2]
    ring

/-- The patch `\mathbf{p}_2` (split along its symmetry line in `\Sigma`) and its
`\mathcal{R}_\Sigma`-reflected counterpart satisfy `characterisation_mirror_G1_G2` and join with
$G^1$ and $G^2$ continuity along `\eta = 0`. -/
theorem ringPatch2_sigma_G1_G2 {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) :
    let P := ringPatch2HalfControl c r x₁
    let Q := fun idx ↦ reflectSigma c (P idx)
    (∀ ξ η : ℝ, quadPatch P ξ η = ringPatch2 c r x₁ (ξ / 2) (ξ / 2 + η)) ∧
    IsG1ContinuousAlongEtaZero P Q ∧
    IsG2ContinuousAlongEtaZero P Q := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, hz, hz0_ne, _⟩
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let P := ringPatch2HalfControl c r x₁
  let Q := fun idx ↦ reflectSigma c (P idx)
  let lam := r * (1 - c ^ 2) * (r - c * x₁) ^ 2 / (4 * Real.sqrt (1 - r ^ 2))
  have hlam_pos : 0 < lam := by
    have hrcx : 0 < r - c * x₁ := by nlinarith
    have h1c2 : 0 < 1 - c ^ 2 := by linarith
    dsimp [lam]
    positivity
  have hcross :
      cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) =
        (-lam) • vec3 (Real.sqrt (1 - c ^ 2)) c 0 := by
    simp only [P, ringPatch2HalfControl, lam]
    rw [ringPatch2Control_101_eq (le_of_lt hc2), ringPatch2Control_200_eq (le_of_lt hc2)]
    simp only [ringPatch2Control_002, ringPatch2Control_011, ringPatch2Control_020,
      ringPatch2Control_110, ringPatch1Control_002, ringPatch1Control_011,
      ringPatch1Control_020, ringX2_eq, ringY2_eq, ringX3_eq, ringZ1_eq, ringZ3_eq]
    refine vec3_ext ?_ ?_ ?_
    · simp only [cross3_apply_zero, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0, hz0_ne]
      ring_nf
      simp only [hs3, hz]
      ring
    · simp only [cross3_apply_one, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0, hz0_ne]
      ring_nf
      simp only [hs, hz]
      ring
    · simp only [cross3_apply_two, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0]
      ring_nf
  have hnoncol : cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) ≠ 0 := by
    rw [hcross]
    intro h0
    have h0' := congrArg (fun v : Vec3 ↦ v 0) h0
    simp only [smul_vec3, vec3_apply_zero, PiLp.zero_apply, mul_eq_zero, neg_eq_zero] at h0'
    rcases h0' with h | h <;> linarith
  have hnorm_cross := norm_cross_eq_sq (le_of_lt hc2) hcross
  have hP0_sigma : Real.sqrt (1 - c ^ 2) * P (0, 0, 2) 0 + c * P (0, 0, 2) 1 = 0 := by
    simp only [P, ringPatch2HalfControl, ringPatch2Control_002, ringPatch1Control_002,
      vec3_apply_zero, vec3_apply_one]
    ring
  have hmirror : ∀ i j k : ℕ, i + j + k = 2 →
      Q (i, j, k) = reflectPlane (P (0, 0, 2))
        (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) (P (i, j, k)) := fun i j k _ ↦
    (reflectPlane_eq_reflectSigma_of_normal (le_of_lt hc2) hP0_sigma
      (neg_ne_zero.mpr (ne_of_gt hlam_pos)) hcross (P (i, j, k))).symm
  have hdot_v00 :
      ⟪P (0, 1, 1) - P (0, 0, 2),
        cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ =
      (-lam) * (Real.sqrt (1 - c ^ 2) * x₁ / 2) := by
    rw [hcross]
    simp only [P, ringPatch2HalfControl, ringPatch2Control_002, ringPatch2Control_011,
      ringPatch1Control_002, ringPatch1Control_011, ringX2_eq, ringY2_eq,
      inner_eq_coord, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ring
  have hdot_v10 :
      ⟪P (1, 1, 0) - P (1, 0, 1),
        cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ =
      (-lam) * (Real.sqrt (1 - c ^ 2) * x₁ / 2) := by
    rw [hcross]
    simp only [P, ringPatch2HalfControl]
    rw [ringPatch2Control_101_eq (le_of_lt hc2)]
    simp only [ringPatch2Control_011, ringPatch2Control_020, ringPatch2Control_110,
      ringPatch1Control_011, ringPatch1Control_020, ringX2_eq, ringY2_eq, ringX3_eq,
      inner_eq_coord, smul_vec3, vec3_sub, vec3_add, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    field_simp [ne_of_gt hc0]
    ring
  have hhalf01 :
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (1, 1, 0) - P (1, 0, 1),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ := by
    rw [hdot_v00, hdot_v10]
    have hsq : (-lam) * (Real.sqrt (1 - c ^ 2) * x₁ / 2) *
        ((-lam) * (Real.sqrt (1 - c ^ 2) * x₁ / 2)) =
        (lam * (Real.sqrt (1 - c ^ 2) * x₁ / 2)) ^ 2 := by ring
    rw [hsq]; positivity
  have htfae := characterisation_mirror_G1_G2 P Q hnoncol hhalf01 hmirror
  have hcond2 : ∃ α : ℝ,
      orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (0, 1, 1) - P (0, 0, 2)) = α • (P (1, 0, 1) - P (0, 0, 2)) ∧
      orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (1, 1, 0) - P (1, 0, 1)) = α • (P (2, 0, 0) - P (1, 0, 1)) := by
    refine ⟨1, ?_, ?_⟩
    · rw [orthProjPlane_def, hnorm_cross, hdot_v00, hcross]
      simp only [P, ringPatch2HalfControl]
      rw [ringPatch2Control_101_eq (le_of_lt hc2)]
      simp only [ringPatch2Control_002, ringPatch2Control_011,
        ringPatch1Control_002, ringPatch1Control_011, ringX2_eq, ringY2_eq]
      refine vec3_ext ?_ ?_ ?_
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
        simp only [hs]
        ring
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
        simp only [hs]
        ring
    · rw [orthProjPlane_def, hnorm_cross, hdot_v10, hcross]
      simp only [P, ringPatch2HalfControl]
      rw [ringPatch2Control_101_eq (le_of_lt hc2), ringPatch2Control_200_eq (le_of_lt hc2)]
      simp only [ringPatch2Control_011, ringPatch2Control_020, ringPatch2Control_110,
        ringPatch1Control_011, ringPatch1Control_020, ringX2_eq, ringY2_eq, ringX3_eq,
        ringZ1_eq, ringZ3_eq]
      refine vec3_ext ?_ ?_ ?_
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
        simp only [hs]
        ring
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
  refine ⟨fun ξ η ↦ ?_, (htfae.out 2 1).mp hcond2, (htfae.out 2 3).mp hcond2⟩
  simp only [ringPatch2HalfControl, ringPatch2_apply, quadPatch_apply]
  module

/-- The patch `\mathbf{p}_3` (split along its symmetry line in `\Sigma`) and its
`\mathcal{R}_\Sigma`-reflected counterpart satisfy `characterisation_mirror_G1_G2` and join with
$G^1$ and $G^2$ continuity along `\eta = 0`. -/
theorem ringPatch3_sigma_G1_G2 {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x₁) :
    let P := ringPatch3HalfControl c r x₁
    let Q := fun idx ↦ reflectSigma c (P idx)
    (∀ ξ η : ℝ, quadPatch P ξ η = ringPatch3 c r x₁ (1 - ξ - η) (ξ / 2)) ∧
    IsG1ContinuousAlongEtaZero P Q ∧
    IsG2ContinuousAlongEtaZero P Q := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, hz, hz0_ne, _⟩
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let P := ringPatch3HalfControl c r x₁
  let Q := fun idx ↦ reflectSigma c (P idx)
  let lam := c ^ 4 * r * x₁ ^ 2 / (4 * Real.sqrt (1 - r ^ 2))
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hcross :
      cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) =
        lam • vec3 (Real.sqrt (1 - c ^ 2)) c 0 := by
    simp only [P, ringPatch3HalfControl, lam]
    simp only [ringPatch3Control_002, ringPatch3Control_011, ringPatch3Control_020,
      ringPatch3Control_101, ringPatch3Control_200]
    rw [ringPatch2Control_200_eq (le_of_lt hc2), ringPatch3Control_110_eq (le_of_lt hc2)]
    simp only [ringPatch2Control_020, ringPatch2Control_110, ringPatch1Control_020,
      ringX3_eq, ringX4_eq, ringZ1_eq, ringZ3_eq, ringZ4_eq]
    refine vec3_ext ?_ ?_ ?_
    · simp only [cross3_apply_zero, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0, hz0_ne]
      ring_nf
    · simp only [cross3_apply_one, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0, hz0_ne]
      ring_nf
    · simp only [cross3_apply_two, smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      field_simp [ne_of_gt hc0]
      ring_nf
  have hnoncol : cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) ≠ 0 := by
    rw [hcross]
    intro h0
    have h0' := congrArg (fun v : Vec3 ↦ v 0) h0
    simp only [smul_vec3, vec3_apply_zero, PiLp.zero_apply, mul_eq_zero] at h0'
    rcases h0' with h | h <;> linarith
  have hnorm_cross := norm_cross_eq_sq (le_of_lt hc2) hcross
  have hP0_sigma : Real.sqrt (1 - c ^ 2) * P (0, 0, 2) 0 + c * P (0, 0, 2) 1 = 0 := by
    simp [P, ringPatch3HalfControl]
  have hmirror : ∀ i j k : ℕ, i + j + k = 2 →
      Q (i, j, k) = reflectPlane (P (0, 0, 2))
        (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1)) (P (i, j, k)) := fun i j k _ ↦
    (reflectPlane_eq_reflectSigma_of_normal (le_of_lt hc2) hP0_sigma
      (ne_of_gt hlam_pos) hcross (P (i, j, k))).symm
  have hdot_v00 :
      ⟪P (0, 1, 1) - P (0, 0, 2),
        cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ =
      lam * (Real.sqrt (1 - c ^ 2) * x₁ / 2) := by
    rw [hcross]
    simp only [P, ringPatch3HalfControl, ringPatch3Control_101, ringPatch3Control_200,
      ringX4_eq, inner_eq_coord, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    ring
  have hdot_v10 :
      ⟪P (1, 1, 0) - P (1, 0, 1),
        cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ =
      lam * (Real.sqrt (1 - c ^ 2) * x₁ / 2) := by
    rw [hcross]
    simp only [P, ringPatch3HalfControl, ringPatch3Control_002, ringPatch3Control_011,
      ringPatch3Control_101]
    rw [ringPatch3Control_110_eq (le_of_lt hc2)]
    simp only [ringPatch2Control_020, ringPatch2Control_110, ringPatch1Control_020,
      ringX3_eq, ringX4_eq, inner_eq_coord, smul_vec3, vec3_sub, vec3_add, vec3_apply_zero,
      vec3_apply_one, vec3_apply_two]
    field_simp [ne_of_gt hc0]
    ring
  have hhalf01 :
      0 < ⟪P (0, 1, 1) - P (0, 0, 2),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ *
          ⟪P (1, 1, 0) - P (1, 0, 1),
            cross3 (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))⟫ := by
    rw [hdot_v00, hdot_v10]; positivity
  have htfae := characterisation_mirror_G1_G2 P Q hnoncol hhalf01 hmirror
  have hcond2 : ∃ α : ℝ,
      orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (0, 1, 1) - P (0, 0, 2)) = α • (P (1, 0, 1) - P (0, 0, 2)) ∧
      orthProjPlane (P (1, 0, 1) - P (0, 0, 2)) (P (2, 0, 0) - P (1, 0, 1))
        (P (1, 1, 0) - P (1, 0, 1)) = α • (P (2, 0, 0) - P (1, 0, 1)) := by
    refine ⟨1, ?_, ?_⟩
    · rw [orthProjPlane_def, hnorm_cross, hdot_v00, hcross]
      simp only [P, ringPatch3HalfControl, ringPatch3Control_101, ringPatch3Control_200]
      rw [ringPatch3Control_110_eq (le_of_lt hc2)]
      simp only [ringX4_eq]
      refine vec3_ext ?_ ?_ ?_
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
        simp only [hs]
        ring
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [ne_of_gt hlam_pos]
        ring_nf
    · rw [orthProjPlane_def, hnorm_cross, hdot_v10, hcross]
      simp only [P, ringPatch3HalfControl, ringPatch3Control_002, ringPatch3Control_011,
        ringPatch3Control_020, ringPatch3Control_101]
      rw [ringPatch2Control_200_eq (le_of_lt hc2), ringPatch3Control_110_eq (le_of_lt hc2)]
      simp only [ringPatch2Control_020, ringPatch2Control_110, ringPatch1Control_020,
        ringX3_eq, ringX4_eq, ringZ1_eq, ringZ3_eq, ringZ4_eq]
      refine vec3_ext ?_ ?_ ?_
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
        simp only [hs]
        ring
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_one]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
      · simp only [smul_vec3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_two]
        field_simp [ne_of_gt hc0, ne_of_gt hlam_pos]
        ring_nf
  refine ⟨fun ξ η ↦ ?_, (htfae.out 2 1).mp hcond2, (htfae.out 2 3).mp hcond2⟩
  simp only [ringPatch3HalfControl, ringPatch3_apply, quadPatch_apply]
  have h1 : 1 - (1 - ξ - η) - ξ / 2 = ξ / 2 + η := by ring
  rw [h1]
  module

/-- Along `\eta = 0`, `\mathbf{p}_1` and its reflection across the outer edge plane through
`\mathbf{b}^1_{0,0,2}, \mathbf{b}^1_{2,0,0}, 0` join with both $G^1$ and $G^2$ continuity via
`symmetric_patch_G1_iff`. -/
theorem ringPatch1_outer_edge_G1_G2 {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) :
    let P := ringPatch1Control c r x₁
    let u₀ := P (1, 0, 1) - P (0, 0, 2)
    let u₁ := P (2, 0, 0) - P (1, 0, 1)
    let Q := fun idx ↦ reflectPlane (P (0, 0, 2)) u₀ u₁ (P idx)
    IsG1ContinuousAlongEtaZero P Q ∧ IsG2ContinuousAlongEtaZero P Q := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, hz, hz0_ne, hD⟩
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hD_pos : 0 < 1 - (1 - c ^ 2) * r ^ 2 := by
    have h1 : (1 - c ^ 2) * r ^ 2 < 1 * 1 := by nlinarith
    linarith
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  let P := ringPatch1Control c r x₁
  let u₀ := P (1, 0, 1) - P (0, 0, 2)
  let u₁ := P (2, 0, 0) - P (1, 0, 1)
  let Q := fun idx ↦ reflectPlane (P (0, 0, 2)) u₀ u₁ (P idx)
  let mu := 2 * r ^ 3 * Real.sqrt (1 - c ^ 2) ^ 3 / (1 - (1 - c ^ 2) * r ^ 2)
  have hmu_pos : 0 < mu := by dsimp [mu]; positivity
  have hcross : cross3 u₀ u₁ = mu • vec3 (-Real.sqrt (1 - r ^ 2)) 0 (c * r) := by
    simp only [u₀, u₁, P, mu, ringPatch1Control_002, ringPatch1Control_101, ringPatch1Control_200]
    refine vec3_ext ?_ ?_ ?_
    · simp only [cross3_apply_zero, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      field_simp [hD]
      dsimp [D]
      ring_nf
      simp only [hs3]
      ring
    · simp only [cross3_apply_one, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]
      ring
    · simp only [cross3_apply_two, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      field_simp [hD]
      dsimp [D]
      ring_nf
      simp only [hs3]
      ring
  have hnoncol : cross3 u₀ u₁ ≠ 0 := by
    rw [hcross]
    intro h0
    have h0' := congrArg (fun v : Vec3 ↦ v 0) h0
    simp only [smul_vec3, vec3_apply_zero, PiLp.zero_apply, mul_eq_zero] at h0'
    rcases h0' with h | h <;> linarith
  have hdot_v00 : ⟪P (0, 1, 1) - P (0, 0, 2), cross3 u₀ u₁⟫ =
      mu * (((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * x₁) / (2 * Real.sqrt (1 - r ^ 2))) := by
    rw [hcross]
    dsimp only [mu]
    simp only [P, ringPatch1Control_002, ringPatch1Control_011, ringX2_eq, ringY2_eq,
      inner_eq_coord, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hz0_ne, hD]
    ring_nf
    simp only [hs, hz]
    ring
  have hdot_v10 : ⟪P (1, 1, 0) - P (1, 0, 1), cross3 u₀ u₁⟫ =
      mu * (((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * x₁) / (2 * Real.sqrt (1 - r ^ 2))) := by
    rw [hcross]
    dsimp only [mu]
    simp only [P, ringPatch1Control_101, ringPatch1Control_110, ringX2_eq, ringY2_eq,
      inner_eq_coord, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hz0_ne, hD]
    dsimp [D]
    ring_nf
    simp only [hs, hz]
    ring
  have hhalf01 : 0 < ⟪P (0, 1, 1) - P (0, 0, 2), cross3 u₀ u₁⟫ *
      ⟪P (1, 1, 0) - P (1, 0, 1), cross3 u₀ u₁⟫ := by
    have hcrx : 0 < c * r - x₁ := sub_pos.mpr hx1
    have h1c2 : 0 < 1 - c ^ 2 := sub_pos.mpr hc2
    rw [hdot_v00, hdot_v10]; positivity
  have hbisect : ∀ X : Vec3,
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) X =
      vec3 (X 0) (-X 1) (X 2) := by
    intro X
    have hh1 : cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁) =
        (2 * r * Real.sqrt (1 - c ^ 2) * mu) • vec3 (c * r) 0 (Real.sqrt (1 - r ^ 2)) := by
      rw [hcross]
      refine vec3_ext ?_ ?_ ?_ <;>
        · simp only [P, ringPatch1Control_002, ringPatch1Control_200, cross3_apply_zero,
            cross3_apply_one, cross3_apply_two, smul_vec3, PiLp.sub_apply,
            vec3_apply_zero, vec3_apply_one, vec3_apply_two]
          ring
    have hnn : cross3 (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) =
        (-2 * r * Real.sqrt (1 - c ^ 2) * mu ^ 2 * (1 - (1 - c ^ 2) * r ^ 2)) • vec3 0 1 0 := by
      rw [hh1, hcross]
      refine vec3_ext ?_ ?_ ?_
      · simp only [cross3_vec3, smul_vec3, vec3_apply_zero]; ring
      · simp only [cross3_vec3, smul_vec3, vec3_apply_one]
        ring_nf
        simp only [hz]
        ring
      · simp only [cross3_vec3, smul_vec3, vec3_apply_two]; ring
    let lam2 := -2 * r * Real.sqrt (1 - c ^ 2) * mu ^ 2 * (1 - (1 - c ^ 2) * r ^ 2)
    have hlam2_ne : lam2 ≠ 0 := by
      dsimp [lam2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hr0))
        (ne_of_gt hs0)) (pow_ne_zero 2 (ne_of_gt hmu_pos))) hD
    have hnorm2 : ‖cross3 (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁))
        (cross3 u₀ u₁)‖ ^ 2 = lam2 ^ 2 := by
      rw [hnn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hunit : ‖vec3 0 1 0‖ ^ 2 = 1 := by rw [norm_sq_eq_coord]; simp
      rw [hunit, mul_one]
    rw [reflectPlane_def, orthProjPlane_def, hnorm2, hnn]
    refine vec3_ext ?_ ?_ ?_
    · have hD1 : 1 + c ^ 2 * r ^ 2 - r ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
      simp only [P, ringPatch1Control_101, inner_eq_coord, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      dsimp only [lam2]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      field_simp [hlam2_ne, hD]
      dsimp [D]
      ring_nf
      have hinv1 : (1 + c ^ 2 * r ^ 2 - r ^ 2) * (1 + c ^ 2 * r ^ 2 - r ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ hD1
      generalize (1 + c ^ 2 * r ^ 2 - r ^ 2)⁻¹ = invD at hinv1 ⊢
      linear_combination (2 * (1 + c ^ 2 * r ^ 2 - r ^ 2) * X 0 - 2 * c * r) * hinv1
    · simp only [P, ringPatch1Control_101, inner_eq_coord, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      dsimp only [lam2]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      field_simp [hlam2_ne, hD]
      dsimp [D]
      ring_nf
    · have hD3 : 1 - r ^ 2 + r ^ 2 * c ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
      simp only [P, ringPatch1Control_101, inner_eq_coord, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      dsimp only [lam2]
      set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
      field_simp [hlam2_ne, hD]
      dsimp [D]
      ring_nf
      have hinv3 : (1 - r ^ 2 + r ^ 2 * c ^ 2) * (1 - r ^ 2 + r ^ 2 * c ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ hD3
      generalize (1 - r ^ 2 + r ^ 2 * c ^ 2)⁻¹ = invD at hinv3 ⊢
      linear_combination
        (2 * (1 - r ^ 2 + r ^ 2 * c ^ 2) * X 2 - 2 * Real.sqrt (1 - r ^ 2)) * hinv3
  have hsym_mid : u₀ =
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) (P (1, 0, 1)) -
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) (P (2, 0, 0)) := by
    rw [hbisect, hbisect]
    simp only [u₀, P, ringPatch1Control_002, ringPatch1Control_101, ringPatch1Control_200]
    refine vec3_ext ?_ ?_ ?_ <;> simp
  have hsym_leg : P (1, 1, 0) - P (2, 0, 0) =
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) (P (0, 1, 1)) -
      reflectPlane (P (1, 0, 1))
        (cross3 (P (2, 0, 0) - P (0, 0, 2)) (cross3 u₀ u₁)) (cross3 u₀ u₁) (P (0, 0, 2)) := by
    rw [hbisect, hbisect]
    simp only [P, ringPatch1Control_002, ringPatch1Control_200, ringPatch1Control_011,
      ringPatch1Control_110]
    refine vec3_ext ?_ ?_ ?_ <;> simp
  have hG1 : IsG1ContinuousAlongEtaZero P Q := by
    have hD' : 1 - r ^ 2 + r ^ 2 * c ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
    have hs5 : Real.sqrt (1 - c ^ 2) ^ 5 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) ^ 2 := by
      calc
        Real.sqrt (1 - c ^ 2) ^ 5 = Real.sqrt (1 - c ^ 2) * (Real.sqrt (1 - c ^ 2) ^ 2) ^ 2 := by
          ring
        _ = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) ^ 2 := by rw [hs]
    dsimp only [u₀, Q]
    rw [symmetric_patch_G1_iff P _ hnoncol hhalf01 (fun _ _ _ _ ↦ rfl) hsym_mid hsym_leg, hcross]
    simp only [P, ringPatch1Control_002, ringPatch1Control_101, ringPatch1Control_011,
      ringX2_eq, ringY2_eq]
    refine vec3_ext ?_ ?_ ?_
    · simp only [cross3_apply_zero, smul_vec3, vec3_sub, vec3_apply_one, vec3_apply_two,
        PiLp.zero_apply]
      ring
    · dsimp only [mu]
      simp only [cross3_apply_one, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_two,
        PiLp.zero_apply]
      field_simp [hz0_ne]
      apply mul_right_cancel₀ (pow_ne_zero 2 hD)
      simp only [sq, div_eq_mul_inv, add_mul, sub_mul, mul_assoc]
      ring_nf
      simp only [hs3, hs5, hz]
      have hinv_eq : (1 - r ^ 2 + r ^ 2 * c ^ 2) * (1 - r ^ 2 + r ^ 2 * c ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ hD'
      generalize (1 - r ^ 2 + r ^ 2 * c ^ 2)⁻¹ = invD at hinv_eq ⊢
      linear_combination (-r ^ 3 * Real.sqrt (1 - c ^ 2) * (c ^ 2 - 1) *
        (1 - r ^ 2 + r ^ 2 * c ^ 2) ^ 2 * invD) * hinv_eq
    · simp only [cross3_apply_two, smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one,
        PiLp.zero_apply]
      ring
  have htfae := characterisation_mirror_G1_G2 P Q hnoncol hhalf01 (fun _ _ _ _ ↦ rfl)
  exact ⟨hG1, (htfae.out 1 3).mp hG1⟩

/-! ### Parabolicity of `\Delta_1` and Instantiation over Regular $n$-Gons -/

/-- Second partial derivative `\partial_{\xi\xi} \mathbf{p}_1` of `\mathbf{p}_1` on `\Delta_1`. -/
noncomputable def ringPatch1_dxixi (c r x₁ : ℝ) : Vec3 :=
  let P := ringPatch1Control c r x₁
  (2 : ℝ) • ((P (2, 0, 0) - P (1, 0, 1)) - (P (1, 0, 1) - P (0, 0, 2)))

/-- Mixed second partial derivative `\partial_{\xi\eta} \mathbf{p}_1` of `\mathbf{p}_1` on
`\Delta_1`. -/
noncomputable def ringPatch1_dxieta (c r x₁ : ℝ) : Vec3 :=
  let P := ringPatch1Control c r x₁
  (2 : ℝ) • ((P (1, 1, 0) - P (1, 0, 1)) - (P (0, 1, 1) - P (0, 0, 2)))

/-- Second partial derivative `\partial_{\eta\eta} \mathbf{p}_1` of `\mathbf{p}_1` on `\Delta_1`. -/
noncomputable def ringPatch1_detadeta (c r x₁ : ℝ) : Vec3 :=
  let P := ringPatch1Control c r x₁
  (2 : ℝ) • ((P (0, 2, 0) - P (0, 1, 1)) - (P (0, 1, 1) - P (0, 0, 2)))

/-- Fréchet differentiability of the first partial derivatives of `\mathbf{p}_1`, confirming
that `ringPatch1_dxixi`, `ringPatch1_dxieta`, and `ringPatch1_detadeta` are the exact second
partial derivatives of `\mathbf{p}_1`. -/
theorem ringPatch1_second_partials_fderiv (c r x₁ ξ η : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ quadPatch_dxi (ringPatch1Control c r x₁) z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ringPatch1_dxixi c r x₁) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ringPatch1_dxieta c r x₁)) (ξ, η) ∧
    HasFDerivAt (fun z : ℝ × ℝ ↦ quadPatch_deta (ringPatch1Control c r x₁) z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ringPatch1_dxieta c r x₁) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ringPatch1_detadeta c r x₁)) (ξ, η) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_snd
  have haff (u v w : Vec3) :
      HasFDerivAt (fun z : ℝ × ℝ ↦ (2 * (1 - z.1 - z.2)) • u + (2 * z.1) • v + (2 * z.2) • w)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 : ℝ) • (v - u)) +
         (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((2 : ℝ) • (w - u))) (ξ, η) := by
    have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * (1 - z.1 - z.2))
        ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ξ, η) := by
      convert (((hasFDerivAt_const (1 : ℝ) (ξ, η)).sub hfst).sub hsnd).const_mul 2 using 1
      ext <;> simp
    convert ((hlin.smul_const u).add ((hfst.const_mul 2).smul_const v)).add
      ((hsnd.const_mul 2).smul_const w) using 1
    ext <;> (simp; ring)
  have hdxi : (fun z : ℝ × ℝ ↦ quadPatch_dxi (ringPatch1Control c r x₁) z.1 z.2) =
      fun z : ℝ × ℝ ↦
        (2 * (1 - z.1 - z.2)) •
            (ringPatch1Control c r x₁ (1, 0, 1) - ringPatch1Control c r x₁ (0, 0, 2)) +
        (2 * z.1) •
            (ringPatch1Control c r x₁ (2, 0, 0) - ringPatch1Control c r x₁ (1, 0, 1)) +
        (2 * z.2) •
            (ringPatch1Control c r x₁ (1, 1, 0) - ringPatch1Control c r x₁ (0, 1, 1)) :=
    funext fun z ↦ (quadPatch_dxi_deta_eq (ringPatch1Control c r x₁) z.1 z.2).1
  have hdeta : (fun z : ℝ × ℝ ↦ quadPatch_deta (ringPatch1Control c r x₁) z.1 z.2) =
      fun z : ℝ × ℝ ↦
        (2 * (1 - z.1 - z.2)) •
            (ringPatch1Control c r x₁ (0, 1, 1) - ringPatch1Control c r x₁ (0, 0, 2)) +
        (2 * z.1) •
            (ringPatch1Control c r x₁ (1, 1, 0) - ringPatch1Control c r x₁ (1, 0, 1)) +
        (2 * z.2) •
            (ringPatch1Control c r x₁ (0, 2, 0) - ringPatch1Control c r x₁ (0, 1, 1)) :=
    funext fun z ↦ (quadPatch_dxi_deta_eq (ringPatch1Control c r x₁) z.1 z.2).2
  refine ⟨?_, ?_⟩
  · rw [hdxi]
    convert haff _ _ _ using 2 <;>
      simp only [ringPatch1_dxixi, ringPatch1_dxieta]; abel
  · rw [hdeta]
    convert haff _ _ _ using 2 <;>
      simp only [ringPatch1_dxieta, ringPatch1_detadeta]

/-- The patch `\mathbf{p}_1` over `\Delta_1` is developable (parabolic): its second fundamental
form coefficients satisfy `L_0 = 2 M_0 = 4 N_0` with respect to the unnormalized normal
`\mathbf{n}_1`, so `L_0 N_0 - M_0^2 = 0` and `L N - M^2 = 0` identically (zero Gaussian
curvature on `\Delta_1`, Table 1 caption). -/
theorem ringPatch1_parabolic {c r : ℝ}
    (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) (x₁ ξ η : ℝ) :
    let P := ringPatch1Control c r x₁
    let n₁ := cross3 (quadPatch_dxi P ξ η) (quadPatch_deta P ξ η)
    let L₀ := ⟪ringPatch1_dxixi c r x₁, n₁⟫
    let M₀ := ⟪ringPatch1_dxieta c r x₁, n₁⟫
    let N₀ := ⟪ringPatch1_detadeta c r x₁, n₁⟫
    let L := ⟪ringPatch1_dxixi c r x₁, (‖n₁‖⁻¹) • n₁⟫
    let M := ⟪ringPatch1_dxieta c r x₁, (‖n₁‖⁻¹) • n₁⟫
    let N := ⟪ringPatch1_detadeta c r x₁, (‖n₁‖⁻¹) • n₁⟫
    L₀ = 2 * M₀ ∧ M₀ = 2 * N₀ ∧ L₀ * N₀ - M₀ ^ 2 = 0 ∧ L * N - M ^ 2 = 0 := by
  rcases ring_basis_identities hc hr with ⟨hs, hz, hz0, hD⟩
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  dsimp only
  rw [ringPatch1_normal_eq hc hr]
  set lam := (2 * Real.sqrt (1 - c ^ 2) * r) /
    ((1 - (1 - c ^ 2) * r ^ 2) * Real.sqrt (1 - r ^ 2)) *
    ((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η))
  have hL : ⟪ringPatch1_dxixi c r x₁,
      lam • vec3 (c * r) (Real.sqrt (1 - c ^ 2) * r * (η + 2 * ξ - 1))
        (Real.sqrt (1 - r ^ 2))⟫ = -4 * lam * r ^ 2 * (1 - c ^ 2) := by
    simp only [ringPatch1_dxixi, ringPatch1Control_002, ringPatch1Control_101,
      ringPatch1Control_200, inner_eq_coord, smul_vec3, vec3_sub,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hD]
    dsimp [D]
    ring_nf
    simp only [hz]
    ring
  have hM : ⟪ringPatch1_dxieta c r x₁,
      lam • vec3 (c * r) (Real.sqrt (1 - c ^ 2) * r * (η + 2 * ξ - 1))
        (Real.sqrt (1 - r ^ 2))⟫ = -2 * lam * r ^ 2 * (1 - c ^ 2) := by
    dsimp only [lam]
    simp only [ringPatch1_dxieta, ringPatch1Control_002, ringPatch1Control_101,
      ringPatch1Control_011, ringPatch1Control_110, ringX2_eq, ringY2_eq, inner_eq_coord,
      smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hz0, hD]
    dsimp [D]
    ring_nf
    simp only [hz]
    ring
  have hN : ⟪ringPatch1_detadeta c r x₁,
      lam • vec3 (c * r) (Real.sqrt (1 - c ^ 2) * r * (η + 2 * ξ - 1))
        (Real.sqrt (1 - r ^ 2))⟫ = -lam * r ^ 2 * (1 - c ^ 2) := by
    dsimp only [lam]
    simp only [ringPatch1_detadeta, ringPatch1Control_002, ringPatch1Control_011,
      ringPatch1Control_020, ringX2_eq, ringY2_eq, ringZ1_eq, inner_eq_coord,
      smul_vec3, vec3_sub, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs3, hz]
    ring
  rw [hL, hM, hN]
  refine ⟨by ring, by ring, by ring, ?_⟩
  let u := lam • vec3 (c * r) (Real.sqrt (1 - c ^ 2) * r * (η + 2 * ξ - 1))
    (Real.sqrt (1 - r ^ 2))
  have hsc (v : Vec3) (k : ℝ) (hk : ⟪v, u⟫ = k) : ⟪v, (‖u‖⁻¹) • u⟫ = ‖u‖⁻¹ * k := by
    rw [real_inner_smul_right, hk]
  rw [hsc _ _ hL, hsc _ _ hM, hsc _ _ hN]
  ring

/-- For every integer `n \ge 3`, `c = \cos(\pi / n)` lies strictly in `(0, 1)`. -/
theorem cos_pi_div_mem_Ioo {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.cos (Real.pi / n) ∧ Real.cos (Real.pi / n) < 1 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  have hle3 : Real.pi / n ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn3
  refine ⟨Real.cos_pos_of_mem_Ioo
    ⟨by linarith, lt_of_le_of_lt hle3 (by linarith [Real.pi_pos])⟩, ?_⟩
  simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨le_of_lt hpos, by linarith [Real.pi_pos]⟩ hpos

/-- Instantiation of the `3n`-triangle ring triangulation over a regular spherical `n`-gon
(`n \ge 3`, `c = \cos(\pi / n)`): positivity of all eight parameters, non-vanishing normals,
and interior and boundary $C^0$/$G^1$/$G^2$ continuity. -/
theorem ringTriangulation_regular_ngon {n : ℕ} (hn : 3 ≤ n) {r x₁ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x₁) (hx1 : x₁ < Real.cos (Real.pi / n) * r) :
    let c := Real.cos (Real.pi / n)
    (0 < x₁ ∧ 0 < ringZ1 c r x₁ ∧ 0 < ringX2 c r x₁ ∧ 0 < ringY2 c r ∧
      0 < ringX3 c x₁ ∧ 0 < ringZ3 c r x₁ ∧ 0 < ringX4 x₁ ∧ 0 < ringZ4 c r x₁) ∧
    (∀ ξ η : ℝ, (ξ, η) ∈ Polynomial.stdSimplex2D →
      cross3 (quadPatch_dxi (ringPatch1Control c r x₁) ξ η)
          (quadPatch_deta (ringPatch1Control c r x₁) ξ η) ≠ 0 ∧
      cross3 (quadPatch_dxi (ringPatch2Control c r x₁) ξ η)
          (quadPatch_deta (ringPatch2Control c r x₁) ξ η) ≠ 0 ∧
      cross3 (quadPatch_dxi (ringPatch3Control c r x₁) ξ η)
          (quadPatch_deta (ringPatch3Control c r x₁) ξ η) ≠ 0) ∧
    ((∀ η : ℝ, ringPatch1 c r x₁ 0 η = ringPatch2 c r x₁ 0 η) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        s₁ η ≠ 0 ∧
        quadPatch_dxi (ringPatch2Control c r x₁) 0 η =
          s₁ η • quadPatch_dxi (ringPatch1Control c r x₁) 0 η +
          t₁ η • quadPatch_deta (ringPatch1Control c r x₁) 0 η) ∧
    ((∀ η : ℝ, ringPatch2 c r x₁ η (1 - η) = ringPatch3 c r x₁ 0 η) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        s₁ η ≠ 0 ∧
        quadPatch_dxi (ringPatch3Control c r x₁) 0 η =
          s₁ η • quadPatch_dxi (ringPatch2Control c r x₁) η (1 - η) +
          t₁ η • (quadPatch_deta (ringPatch2Control c r x₁) η (1 - η) -
            quadPatch_dxi (ringPatch2Control c r x₁) η (1 - η))) ∧
    (IsG1ContinuousAlongEtaZero (ringPatch1Control c r x₁)
      (fun idx ↦ reflectPlane (ringPatch1Control c r x₁ (0, 0, 2))
        (ringPatch1Control c r x₁ (1, 0, 1) - ringPatch1Control c r x₁ (0, 0, 2))
        (ringPatch1Control c r x₁ (2, 0, 0) - ringPatch1Control c r x₁ (1, 0, 1))
        (ringPatch1Control c r x₁ idx)) ∧
    IsG2ContinuousAlongEtaZero (ringPatch1Control c r x₁)
      (fun idx ↦ reflectPlane (ringPatch1Control c r x₁ (0, 0, 2))
        (ringPatch1Control c r x₁ (1, 0, 1) - ringPatch1Control c r x₁ (0, 0, 2))
        (ringPatch1Control c r x₁ (2, 0, 0) - ringPatch1Control c r x₁ (1, 0, 1))
        (ringPatch1Control c r x₁ idx))) := by
  rcases cos_pi_div_mem_Ioo hn with ⟨hc0, hc1⟩
  exact ⟨ringParams_pos hc0 hc1 hr0 hr1 hx0 hx1,
    fun ξ η hΔ ↦ ringPatch_normals_ne_zero hc0 hc1 hr0 hr1 hx0 hx1 hΔ,
    ringPatch12_C0_G1 hc0 hc1 hr0 hr1 hx0 hx1,
    ringPatch23_C0_G1 hc0 hc1 hr0 hr1 hx0 hx1,
    ringPatch1_outer_edge_G1_G2 hc0 hc1 hr0 hr1 hx0 hx1⟩

end Papers.arxiv_2606_25697
