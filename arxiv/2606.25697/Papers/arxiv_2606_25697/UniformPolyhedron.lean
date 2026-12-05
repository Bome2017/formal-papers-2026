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

public import Papers.arxiv_2606_25697.RingContinuity
public import Papers.arxiv_2606_25697.SphericalCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global $G^1$ Quadratic Spline Approximation over Uniform and Regular-Faced Polyhedra

Assembly of the $3n$-patch quadratic triangular Bézier spline over a regular $n$-gonal face by
rotating the three representative patches `\mathbf{p}_1, \mathbf{p}_2, \mathbf{p}_3` by
`2\pi m / n` (`m = 0, \dots, n - 1`), verification of $C^0$ and $G^1$ continuity across all
$3n$ interior edges (both intra-sector and inter-sector seams), invariance of the outer boundary
curve and normal plane under rigid motions on the unit sphere, global $G^1$ continuity across
shared edges of arbitrary uniform polyhedra and spherical regular-faced Johnson solids, and
concrete instantiations on Platonic, prism/antiprism, and Johnson polyhedra.

## Main declarations

- `Papers.arxiv_2606_25697.outerPolygonVertex`,
  `Papers.arxiv_2606_25697.innerPolygonVertex`,
  `Papers.arxiv_2606_25697.faceSector1Control`,
  `Papers.arxiv_2606_25697.faceSector2Control`,
  `Papers.arxiv_2606_25697.faceSector3Control`: vertices of the outer regular $n$-gon
  `V_1 \cdots V_n`, the rotated inner regular $n$-gon `W_1 \cdots W_n`, and the `3n` sector
  control nets.
- `Papers.arxiv_2606_25697.rotZ_two_pi_div_reflectSigma`: key dihedral symmetry identity
  `\mathrm{rotZ}(2\pi/n)(\mathcal{R}_\Sigma(X)) = (X_0, -X_1, X_2)^T` relating consecutive
  sectors `m` and `m + 1`.
- `Papers.arxiv_2606_25697.faceSector_all_seams_C0_G1`: $C^0$ and $G^1$ continuity across all
  intra-sector and inter-sector interior edges of the `3n`-triangle regular $n$-gon triangulation.
- `Papers.arxiv_2606_25697.outerEdge_mid_control_intrinsic`: intrinsic characterization
  `\mathbf{b}_{1,0,1} = (A + B) / (1 + \langle A, B \rangle)` of every outer boundary curve in
  terms of its unit-sphere endpoints `A, B` alone.
- `Papers.arxiv_2606_25697.polyhedron_shared_edge_C0_G1`: global $C^0$ boundary coincidence and
  $G^1$ tangent-plane continuity across any shared edge between two regular spherical faces of
  arbitrary side counts `n_1, n_2 \ge 3`, circumradii `r_1, r_2 \in (0, 1)`, and free parameters
  `x_{1,1}, x_{1,2}`.
- `Papers.arxiv_2606_25697.cube_shared_edge_G1`,
  `Papers.arxiv_2606_25697.prism_and_gyrobicupola_shared_edge_G1`,
  `Papers.arxiv_2606_25697.exists_cube_shared_edge_G1_witness`: concrete instantiations
  on Platonic solids, regular $n$-gonal prisms/antiprisms, and the elongated square gyrobicupola.

## Source correspondence

- `Archimedean.tex` (`arXiv:2606.25697`), Section 4
  (`\label{sec:Triangulation}`, lines 271–304 and 371–456) and Section 5
  (`\label{sec:Generalisation}`, lines 457–466).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25697

open scoped RealInnerProductSpace

/-! ### Vertices and $3n$ Sector Patches of a Regular $n$-Gonal Face -/

/-- The `m`-th vertex `V_{m+1}` (`m \in \mathbb{N}`) of the outer regular $n$-gon inscribed at
height `\sqrt{1 - r^2}` and radius `r` on the unit sphere. -/
noncomputable def outerPolygonVertex (n : ℕ) (r : ℝ) (m : ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
    (vec3 (r * Real.cos (Real.pi / n)) (-r * Real.sin (Real.pi / n)) (Real.sqrt (1 - r ^ 2)))

/-- The `m`-th vertex `W_{m+1}` (`m \in \mathbb{N}`) of the inner regular $n$-gon rotated by
`\pi / n` at radius `x_1` and height `z_1`. -/
noncomputable def innerPolygonVertex (n : ℕ) (r x₁ : ℝ) (m : ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
    (vec3 x₁ 0 (ringZ1 (Real.cos (Real.pi / n)) r x₁))

/-- Control net of the `m`-th rotated copy of `\Delta_1` (`m = 0, \dots, n - 1`). -/
noncomputable def faceSector1Control (n : ℕ) (r x₁ : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
    (ringPatch1Control (Real.cos (Real.pi / n)) r x₁ idx)

/-- Control net of the `m`-th rotated copy of `\Delta_2` (`m = 0, \dots, n - 1`). -/
noncomputable def faceSector2Control (n : ℕ) (r x₁ : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
    (ringPatch2Control (Real.cos (Real.pi / n)) r x₁ idx)

/-- Control net of the `m`-th rotated copy of `\Delta_3` (`m = 0, \dots, n - 1`). -/
noncomputable def faceSector3Control (n : ℕ) (r x₁ : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) : Vec3 :=
  rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
    (ringPatch3Control (Real.cos (Real.pi / n)) r x₁ idx)

/-- Sector `m` patch `\mathbf{p}_{1,m}(\xi, \eta)` over `V_{m+1} W_{m+1} V_{m+2}`. -/
noncomputable def faceSector1 (n : ℕ) (r x₁ : ℝ) (m : ℕ) (ξ η : ℝ) : Vec3 :=
  quadPatch (faceSector1Control n r x₁ m) ξ η

/-- Sector `m` patch `\mathbf{p}_{2,m}(\xi, \eta)` over `V_{m+1} W_{m+1} W_m`. -/
noncomputable def faceSector2 (n : ℕ) (r x₁ : ℝ) (m : ℕ) (ξ η : ℝ) : Vec3 :=
  quadPatch (faceSector2Control n r x₁ m) ξ η

/-- Sector `m` patch `\mathbf{p}_{3,m}(\xi, \eta)` over `W_{m+1} C W_m`. -/
noncomputable def faceSector3 (n : ℕ) (r x₁ : ℝ) (m : ℕ) (ξ η : ℝ) : Vec3 :=
  quadPatch (faceSector3Control n r x₁ m) ξ η

/-! ### Dihedral Symmetry and Continuity Across All $3n$ Interior Seams -/

private lemma sin_pi_div_eq_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Real.sin (Real.pi / n) = Real.sqrt (1 - Real.cos (Real.pi / n) ^ 2) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  have hle : Real.pi / n ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn3
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / n) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_lt hle (by linarith [Real.pi_pos])))
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
  have hsq : Real.sin (Real.pi / n) ^ 2 = 1 - Real.cos (Real.pi / n) ^ 2 := by linarith
  rw [← hsq, Real.sqrt_sq hsin_nonneg]

/-- Dihedral symmetry identity: for `n \ge 3` and `c = \cos(\pi / n)`, rotating the
`\mathcal{R}_\Sigma`-reflected point by `2\pi / n` around the `z`-axis equals reflection across
the `xz`-plane `\{y = 0\}`. -/
theorem rotZ_two_pi_div_reflectSigma {n : ℕ} (hn : 3 ≤ n) (X : Vec3) :
    rotZ (2 * Real.pi / (n : ℝ)) (reflectSigma (Real.cos (Real.pi / n)) X) =
      vec3 (X 0) (-X 1) (X 2) := by
  have hsin := sin_pi_div_eq_sqrt hn
  have hsin_cos : Real.sin (Real.pi / (n : ℝ)) ^ 2 + Real.cos (Real.pi / (n : ℝ)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
  have h2pi : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by ring
  have hcos2 :
      Real.cos (2 * Real.pi / (n : ℝ)) = 2 * Real.cos (Real.pi / (n : ℝ)) ^ 2 - 1 := by
    rw [h2pi, Real.cos_two_mul]
  have hsin2 :
      Real.sin (2 * Real.pi / (n : ℝ)) =
        2 * Real.sin (Real.pi / (n : ℝ)) * Real.cos (Real.pi / (n : ℝ)) := by
    rw [h2pi, Real.sin_two_mul]
  have hs_sq : Real.sin (Real.pi / (n : ℝ)) ^ 2 = 1 - Real.cos (Real.pi / (n : ℝ)) ^ 2 := by
    linarith
  refine vec3_ext ?_ ?_ rfl
  · simp only [rotZ_apply_zero, reflectSigma_apply_zero, reflectSigma_apply_one,
      vec3_apply_zero, hcos2, hsin2, ← hsin]
    linear_combination (2 * X 0) * hs_sq
  · simp only [rotZ_apply_one, reflectSigma_apply_zero, reflectSigma_apply_one,
      vec3_apply_one, hcos2, hsin2, ← hsin]
    linear_combination
      (-4 * Real.cos (Real.pi / (n : ℝ)) *
        (Real.sin (Real.pi / (n : ℝ)) * X 0 + Real.cos (Real.pi / (n : ℝ)) * X 1)) * hs_sq

private lemma faceSector_rot_succ (n : ℕ) (r x₁ : ℝ) (m : ℕ) (idx : ℕ × ℕ × ℕ) :
    faceSector1Control n r x₁ (m + 1) idx =
      rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
        (rotZ (2 * Real.pi / (n : ℝ))
          (ringPatch1Control (Real.cos (Real.pi / n)) r x₁ idx)) ∧
    faceSector2Control n r x₁ (m + 1) idx =
      rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
        (rotZ (2 * Real.pi / (n : ℝ))
          (ringPatch2Control (Real.cos (Real.pi / n)) r x₁ idx)) ∧
    faceSector3Control n r x₁ (m + 1) idx =
      rotZ (2 * Real.pi * (m : ℝ) / (n : ℝ))
        (rotZ (2 * Real.pi / (n : ℝ))
          (ringPatch3Control (Real.cos (Real.pi / n)) r x₁ idx)) := by
  have hang :
      2 * Real.pi * ((m + 1 : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi * (m : ℝ) / (n : ℝ) + 2 * Real.pi / (n : ℝ) := by
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [faceSector1Control, faceSector2Control, faceSector3Control, hang, rotZ_add]

private lemma rotZ_quadPatch_dxi_deta (θ : ℝ) (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) :
    quadPatch_dxi (fun idx ↦ rotZ θ (P idx)) ξ η = rotZ θ (quadPatch_dxi P ξ η) ∧
    quadPatch_deta (fun idx ↦ rotZ θ (P idx)) ξ η = rotZ θ (quadPatch_deta P ξ η) := by
  rcases quadPatch_dxi_deta_eq (fun idx ↦ rotZ θ (P idx)) ξ η with ⟨h1, h2⟩
  rcases quadPatch_dxi_deta_eq P ξ η with ⟨h1', h2'⟩
  refine ⟨?_, ?_⟩
  · rw [h1, h1']
    simp only [rotZ_add_vec, rotZ_sub_vec, rotZ_smul]
  · rw [h2, h2']
    simp only [rotZ_add_vec, rotZ_sub_vec, rotZ_smul]

private lemma rotZ_neg_vec (θ : ℝ) (v : Vec3) : rotZ θ (-v) = -rotZ θ v := by
  rw [← neg_one_smul ℝ v, rotZ_smul, neg_one_smul]

private noncomputable def reflY (X : Vec3) : Vec3 :=
  vec3 (X 0) (-X 1) (X 2)

private lemma reflY_add (X Y : Vec3) : reflY (X + Y) = reflY X + reflY Y := by
  refine vec3_ext ?_ ?_ ?_
  · simp [reflY]
  · simp [reflY]; ring
  · simp [reflY]

private lemma reflY_sub (X Y : Vec3) : reflY (X - Y) = reflY X - reflY Y := by
  refine vec3_ext ?_ ?_ ?_
  · simp [reflY]
  · simp [reflY]; ring
  · simp [reflY]

private lemma reflY_smul (a : ℝ) (X : Vec3) : reflY (a • X) = a • reflY X := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [reflY]

/-- Complete $C^0$ and $G^1$ continuity across all four seam types of the `3n`-triangle ring
triangulation of a regular `n`-gon (`n \ge 3`, `0 < r < 1`, `0 < x_1 < \cos(\pi/n) r`):
1. Intra-sector seam between `\mathbf{p}_{1,m}` and `\mathbf{p}_{2,m}` along `V_{m+1} W_{m+1}`;
2. Intra-sector seam between `\mathbf{p}_{2,m}` and `\mathbf{p}_{3,m}` along `W_{m+1} W_m`;
3. Inter-sector seam between `\mathbf{p}_{1,m}` and `\mathbf{p}_{2,m+1}` along `V_{m+2} W_{m+1}`;
4. Inter-sector seam between `\mathbf{p}_{3,m}` and `\mathbf{p}_{3,m+1}` along `W_{m+1} C`. -/
theorem faceSector_all_seams_C0_G1 {n : ℕ} (hn : 3 ≤ n) {r x₁ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x₁) (hx1 : x₁ < Real.cos (Real.pi / n) * r)
    (m : ℕ) :
    ((∀ η : ℝ, faceSector1 n r x₁ m 0 η = faceSector2 n r x₁ m 0 η) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        s₁ η ≠ 0 ∧
        quadPatch_dxi (faceSector2Control n r x₁ m) 0 η =
          s₁ η • quadPatch_dxi (faceSector1Control n r x₁ m) 0 η +
          t₁ η • quadPatch_deta (faceSector1Control n r x₁ m) 0 η) ∧
    ((∀ η : ℝ, faceSector2 n r x₁ m η (1 - η) = faceSector3 n r x₁ m 0 η) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        s₁ η ≠ 0 ∧
        quadPatch_dxi (faceSector3Control n r x₁ m) 0 η =
          s₁ η • quadPatch_dxi (faceSector2Control n r x₁ m) η (1 - η) +
          t₁ η • (quadPatch_deta (faceSector2Control n r x₁ m) η (1 - η) -
            quadPatch_dxi (faceSector2Control n r x₁ m) η (1 - η))) ∧
    ((∀ η : ℝ, faceSector1 n r x₁ m (1 - η) η = faceSector2 n r x₁ (m + 1) η 0) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        s₁ η ≠ 0 ∧
        quadPatch_deta (faceSector2Control n r x₁ (m + 1)) η 0 =
          s₁ η • (-quadPatch_dxi (faceSector1Control n r x₁ m) (1 - η) η) +
          t₁ η • (quadPatch_deta (faceSector1Control n r x₁ m) (1 - η) η -
            quadPatch_dxi (faceSector1Control n r x₁ m) (1 - η) η)) ∧
    ((∀ ξ : ℝ, faceSector3 n r x₁ m ξ 0 = faceSector3 n r x₁ (m + 1) ξ (1 - ξ)) ∧
      ∃ s₁ t₁ : ℝ → ℝ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        s₁ ξ ≠ 0 ∧
        -quadPatch_deta (faceSector3Control n r x₁ (m + 1)) ξ (1 - ξ) =
          s₁ ξ • quadPatch_deta (faceSector3Control n r x₁ m) ξ 0 +
          t₁ ξ • quadPatch_dxi (faceSector3Control n r x₁ m) ξ 0) := by
  rcases cos_pi_div_mem_Ioo hn with ⟨hc0, hc1⟩
  have hc2 : Real.cos (Real.pi / n) ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  let c := Real.cos (Real.pi / n)
  let θm := 2 * Real.pi * (m : ℝ) / (n : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ringPatch12_C0_G1 hc0 hc1 hr0 hr1 hx0 hx1 with ⟨hc0_12, s₁, t₁, hg1_12⟩
    refine ⟨fun η ↦ ?_, s₁, t₁, fun η hη ↦ ?_⟩
    · simp only [faceSector1, faceSector2]
      change quadPatch (fun idx ↦ rotZ θm (ringPatch1Control c r x₁ idx)) 0 η =
        quadPatch (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) 0 η
      rw [rotZ_quadPatch, rotZ_quadPatch]
      exact congrArg (rotZ θm) (hc0_12 η)
    · rcases hg1_12 η hη with ⟨hs, heq⟩
      refine ⟨hs, ?_⟩
      change quadPatch_dxi (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) 0 η =
        s₁ η • quadPatch_dxi (fun idx ↦ rotZ θm (ringPatch1Control c r x₁ idx)) 0 η +
        t₁ η • quadPatch_deta (fun idx ↦ rotZ θm (ringPatch1Control c r x₁ idx)) 0 η
      rw [(rotZ_quadPatch_dxi_deta θm _ 0 η).1, (rotZ_quadPatch_dxi_deta θm _ 0 η).1,
        (rotZ_quadPatch_dxi_deta θm _ 0 η).2, heq, rotZ_add_vec, rotZ_smul, rotZ_smul]
  · rcases ringPatch23_C0_G1 hc0 hc1 hr0 hr1 hx0 hx1 with ⟨hc0_23, s₁, t₁, hg1_23⟩
    refine ⟨fun η ↦ ?_, s₁, t₁, fun η hη ↦ ?_⟩
    · simp only [faceSector2, faceSector3]
      change quadPatch (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) η (1 - η) =
        quadPatch (fun idx ↦ rotZ θm (ringPatch3Control c r x₁ idx)) 0 η
      rw [rotZ_quadPatch, rotZ_quadPatch]
      exact congrArg (rotZ θm) (hc0_23 η)
    · rcases hg1_23 η hη with ⟨hs, heq⟩
      refine ⟨hs, ?_⟩
      change quadPatch_dxi (fun idx ↦ rotZ θm (ringPatch3Control c r x₁ idx)) 0 η =
        s₁ η • quadPatch_dxi (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) η (1 - η) +
        t₁ η • (quadPatch_deta (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) η (1 - η) -
          quadPatch_dxi (fun idx ↦ rotZ θm (ringPatch2Control c r x₁ idx)) η (1 - η))
      rw [(rotZ_quadPatch_dxi_deta θm _ 0 η).1, (rotZ_quadPatch_dxi_deta θm _ η (1 - η)).1,
        (rotZ_quadPatch_dxi_deta θm _ η (1 - η)).2, ← rotZ_sub_vec, ← rotZ_smul, ← rotZ_smul,
        ← rotZ_add_vec, heq]
  · let P₁ := ringPatch1Control c r x₁
    let P₂ := ringPatch2Control c r x₁
    have hrot_b2 :
        rotZ (2 * Real.pi / (n : ℝ)) (P₂ (0, 0, 2)) = reflY (P₂ (0, 0, 2)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₂ (1, 0, 1)) = reflY (P₂ (0, 1, 1)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₂ (2, 0, 0)) = reflY (P₂ (0, 2, 0)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₂ (0, 1, 1)) = reflY (P₂ (1, 0, 1)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₂ (1, 1, 0)) = reflY (P₂ (1, 1, 0)) := by
      have h002 : reflectSigma c (P₁ (0, 0, 2)) = P₁ (0, 0, 2) :=
        (reflectSigma_ringPatch_controls (le_of_lt hc2) x₁).1
      have h110 : reflectSigma c (P₂ (1, 1, 0)) = P₂ (1, 1, 0) := by
        have hc_ne : c ≠ 0 := ne_of_gt hc0
        refine vec3_ext ?_ ?_ rfl
        · simp only [P₂, ringPatch2Control_110, reflectSigma_apply_zero, vec3_apply_zero,
            vec3_apply_one]
          field_simp [hc_ne]; ring
        · simp only [P₂, ringPatch2Control_110, reflectSigma_apply_one, vec3_apply_zero,
            vec3_apply_one]
          field_simp [hc_ne]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change rotZ (2 * Real.pi / (n : ℝ)) (P₁ (0, 0, 2)) = reflY (P₁ (0, 0, 2))
        conv_lhs => rw [← h002]
        exact rotZ_two_pi_div_reflectSigma hn (P₁ (0, 0, 2))
      · exact rotZ_two_pi_div_reflectSigma hn (P₁ (0, 1, 1))
      · exact rotZ_two_pi_div_reflectSigma hn (P₁ (0, 2, 0))
      · have h011 : P₂ (0, 1, 1) = reflectSigma c (P₂ (1, 0, 1)) := by
          change ringPatch1Control c r x₁ (0, 1, 1) =
            reflectSigma c (reflectSigma c (ringPatch1Control c r x₁ (0, 1, 1)))
          exact (reflectSigma_involutive (le_of_lt hc2) _).symm
        conv_lhs => rw [h011]
        exact rotZ_two_pi_div_reflectSigma hn (P₂ (1, 0, 1))
      · conv_lhs => rw [← h110]
        exact rotZ_two_pi_div_reflectSigma hn (P₂ (1, 1, 0))
    have hrefl_p1 :
        reflY (P₁ (0, 0, 2)) = P₁ (2, 0, 0) ∧
        reflY (P₁ (1, 0, 1)) = P₁ (1, 0, 1) ∧
        reflY (P₁ (2, 0, 0)) = P₁ (0, 0, 2) ∧
        reflY (P₁ (0, 1, 1)) = P₁ (1, 1, 0) ∧
        reflY (P₁ (1, 1, 0)) = P₁ (0, 1, 1) ∧
        reflY (P₁ (0, 2, 0)) = P₁ (0, 2, 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · refine vec3_ext ?_ ?_ rfl <;>
            simp [reflY, P₁, ringPatch1Control_002, ringPatch1Control_101,
              ringPatch1Control_200, ringPatch1Control_011, ringPatch1Control_110,
              ringPatch1Control_020]
    rcases ringPatch12_C0_G1 hc0 hc1 hr0 hr1 hx0 hx1 with ⟨_, s₁, t₁, hg1_12⟩
    refine ⟨fun η ↦ ?_, s₁, t₁, fun η hη ↦ ?_⟩
    · simp only [faceSector1, faceSector2]
      have hsec1 : faceSector1Control n r x₁ m = fun idx ↦ rotZ θm (P₁ idx) := rfl
      have hsec2 :
          faceSector2Control n r x₁ (m + 1) =
            fun idx ↦ rotZ θm (rotZ (2 * Real.pi / (n : ℝ)) (P₂ idx)) :=
        funext fun idx ↦ (faceSector_rot_succ n r x₁ m idx).2.1
      rw [hsec1, hsec2, rotZ_quadPatch, rotZ_quadPatch]
      refine congrArg (rotZ θm) ?_
      simp only [quadPatch_apply, hrot_b2.1, hrot_b2.2.1, hrot_b2.2.2.1]
      have hp2_0 : P₂ (0, 0, 2) = P₁ (0, 0, 2) := rfl
      have hp2_1 : P₂ (0, 1, 1) = P₁ (0, 1, 1) := rfl
      have hp2_2 : P₂ (0, 2, 0) = P₁ (0, 2, 0) := rfl
      rw [hp2_0, hp2_1, hp2_2, hrefl_p1.1, hrefl_p1.2.2.2.1, hrefl_p1.2.2.2.2.2]
      have h0 : 1 - (1 - η) - η = 0 := by ring
      rw [h0]
      module
    · rcases hg1_12 η hη with ⟨hs, heq⟩
      refine ⟨hs, ?_⟩
      have hconv :
          quadPatch_deta (fun idx ↦ rotZ (2 * Real.pi / (n : ℝ)) (P₂ idx)) η 0 =
            reflY (quadPatch_dxi P₂ 0 η) := by
        rw [(quadPatch_dxi_deta_eq _ η 0).2, (quadPatch_dxi_deta_eq P₂ 0 η).1,
          hrot_b2.1, hrot_b2.2.1, hrot_b2.2.2.2.1, hrot_b2.2.2.2.2]
        simp only [sub_zero, mul_zero, zero_smul, add_zero, ← reflY_sub, ← reflY_smul, ← reflY_add]
      have hconv_d1 :
          reflY (quadPatch_dxi P₁ 0 η) = -quadPatch_dxi P₁ (1 - η) η ∧
          reflY (quadPatch_deta P₁ 0 η) =
            quadPatch_deta P₁ (1 - η) η - quadPatch_dxi P₁ (1 - η) η := by
        rw [(quadPatch_dxi_deta_eq P₁ 0 η).1, (quadPatch_dxi_deta_eq P₁ 0 η).2,
          (quadPatch_dxi_deta_eq P₁ (1 - η) η).1, (quadPatch_dxi_deta_eq P₁ (1 - η) η).2]
        have h0 : 1 - (1 - η) - η = 0 := by ring
        rw [h0]
        simp only [reflY_add, reflY_smul, reflY_sub, hrefl_p1.1, hrefl_p1.2.1, hrefl_p1.2.2.1,
          hrefl_p1.2.2.2.1, hrefl_p1.2.2.2.2.1, hrefl_p1.2.2.2.2.2]
        refine ⟨by module, by module⟩
      have hstep :
          quadPatch_deta (fun idx ↦ rotZ (2 * Real.pi / (n : ℝ)) (P₂ idx)) η 0 =
            s₁ η • (-quadPatch_dxi P₁ (1 - η) η) +
            t₁ η • (quadPatch_deta P₁ (1 - η) η - quadPatch_dxi P₁ (1 - η) η) := by
        rw [hconv, heq, reflY_add, reflY_smul, reflY_smul, hconv_d1.1, hconv_d1.2]
      have hact : ∀ (P : ℕ × ℕ × ℕ → Vec3) (a b : ℝ),
          quadPatch_dxi (fun idx ↦ rotZ θm (P idx)) a b = rotZ θm (quadPatch_dxi P a b) ∧
          quadPatch_deta (fun idx ↦ rotZ θm (P idx)) a b = rotZ θm (quadPatch_deta P a b) :=
        fun P a b ↦ rotZ_quadPatch_dxi_deta θm P a b
      have hsec1 : faceSector1Control n r x₁ m = fun idx ↦ rotZ θm (P₁ idx) := rfl
      have hsec2 :
          faceSector2Control n r x₁ (m + 1) =
            fun idx ↦ rotZ θm (rotZ (2 * Real.pi / (n : ℝ)) (P₂ idx)) :=
        funext fun idx ↦ (faceSector_rot_succ n r x₁ m idx).2.1
      rw [hsec2, hsec1, (hact _ η 0).2, (hact _ (1 - η) η).1, (hact _ (1 - η) η).2,
        ← rotZ_neg_vec, ← rotZ_smul, ← rotZ_sub_vec, ← rotZ_smul, ← rotZ_add_vec, hstep]
  · let P₃ := ringPatch3Control c r x₁
    have hrot_b3 :
        rotZ (2 * Real.pi / (n : ℝ)) (P₃ (0, 1, 1)) = reflY (P₃ (0, 1, 1)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₃ (0, 2, 0)) = reflY (P₃ (0, 0, 2)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₃ (1, 0, 1)) = reflY (P₃ (1, 1, 0)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₃ (1, 1, 0)) = reflY (P₃ (1, 0, 1)) ∧
        rotZ (2 * Real.pi / (n : ℝ)) (P₃ (2, 0, 0)) = reflY (P₃ (2, 0, 0)) := by
      have h011 : reflectSigma c (P₃ (0, 1, 1)) = P₃ (0, 1, 1) := by
        have hc_ne : c ≠ 0 := ne_of_gt hc0
        refine vec3_ext ?_ ?_ rfl
        · simp only [P₃, ringPatch3Control_011, ringPatch2Control_110, reflectSigma_apply_zero,
            vec3_apply_zero, vec3_apply_one]
          field_simp [hc_ne]; ring
        · simp only [P₃, ringPatch3Control_011, ringPatch2Control_110, reflectSigma_apply_one,
            vec3_apply_zero, vec3_apply_one]
          field_simp [hc_ne]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · conv_lhs => rw [← h011]
        exact rotZ_two_pi_div_reflectSigma hn (P₃ (0, 1, 1))
      · exact rotZ_two_pi_div_reflectSigma hn (ringPatch1Control c r x₁ (0, 2, 0))
      · have h101 : P₃ (1, 0, 1) = reflectSigma c (P₃ (1, 1, 0)) := by
          change vec3 (ringX4 x₁) 0 (ringZ4 c r x₁) =
            reflectSigma c (reflectSigma c (vec3 (ringX4 x₁) 0 (ringZ4 c r x₁)))
          exact (reflectSigma_involutive (le_of_lt hc2) _).symm
        conv_lhs => rw [h101]
        exact rotZ_two_pi_div_reflectSigma hn (P₃ (1, 1, 0))
      · exact rotZ_two_pi_div_reflectSigma hn (P₃ (1, 0, 1))
      · simp only [P₃, ringPatch3Control_200, rotZ_vec3, reflY, zero_mul, sub_zero, add_zero,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two, neg_zero]
    have hrefl_bd :
        reflY (P₃ (0, 0, 2)) = P₃ (0, 0, 2) ∧
        reflY (P₃ (1, 0, 1)) = P₃ (1, 0, 1) ∧
        reflY (P₃ (2, 0, 0)) = P₃ (2, 0, 0) := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · refine vec3_ext rfl ?_ rfl
          simp [reflY, P₃, ringPatch3Control_002, ringPatch3Control_101, ringPatch3Control_200,
            ringPatch2Control_020, ringPatch1Control_020]
    refine ⟨fun ξ ↦ ?_, fun _ ↦ -1, fun _ ↦ 4 * (1 - c ^ 2), fun ξ _ ↦ ⟨by norm_num, ?_⟩⟩
    · simp only [faceSector3]
      have hsec3_m : faceSector3Control n r x₁ m = fun idx ↦ rotZ θm (P₃ idx) := rfl
      have hsec3_succ :
          faceSector3Control n r x₁ (m + 1) =
            fun idx ↦ rotZ θm (rotZ (2 * Real.pi / (n : ℝ)) (P₃ idx)) :=
        funext fun idx ↦ (faceSector_rot_succ n r x₁ m idx).2.2
      rw [hsec3_m, hsec3_succ, rotZ_quadPatch, rotZ_quadPatch]
      refine congrArg (rotZ θm) ?_
      simp only [quadPatch_apply, hrot_b3.2.1, hrot_b3.2.2.2.1, hrot_b3.2.2.2.2,
        hrefl_bd.1, hrefl_bd.2.1, hrefl_bd.2.2]
      have h0 : 1 - ξ - (1 - ξ) = 0 := by ring
      rw [h0]
      module
    · have hsec3_m : faceSector3Control n r x₁ m = fun idx ↦ rotZ θm (P₃ idx) := rfl
      have hsec3_succ :
          faceSector3Control n r x₁ (m + 1) =
            fun idx ↦ rotZ θm (rotZ (2 * Real.pi / (n : ℝ)) (P₃ idx)) :=
        funext fun idx ↦ (faceSector_rot_succ n r x₁ m idx).2.2
      rw [hsec3_succ, hsec3_m, (rotZ_quadPatch_dxi_deta θm _ ξ (1 - ξ)).2,
        (rotZ_quadPatch_dxi_deta θm _ ξ 0).2, (rotZ_quadPatch_dxi_deta θm _ ξ 0).1,
        ← rotZ_neg_vec, ← rotZ_smul, ← rotZ_smul, ← rotZ_add_vec]
      refine congrArg (rotZ θm) ?_
      have hneg_lhs :
          -quadPatch_deta (fun idx ↦ rotZ (2 * Real.pi / (n : ℝ)) (P₃ idx)) ξ (1 - ξ) =
            reflY (quadPatch_deta P₃ ξ 0) := by
        rw [(quadPatch_dxi_deta_eq _ ξ (1 - ξ)).2, (quadPatch_dxi_deta_eq P₃ ξ 0).2]
        have h0 : 1 - ξ - (1 - ξ) = 0 := by ring
        rw [h0, hrot_b3.1, hrot_b3.2.1, hrot_b3.2.2.1, hrot_b3.2.2.2.1]
        simp only [reflY_add, reflY_smul, reflY_sub]
        module
      rw [hneg_lhs, (quadPatch_dxi_deta_eq P₃ ξ 0).2, (quadPatch_dxi_deta_eq P₃ ξ 0).1]
      rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨_, _, hz0_ne, _⟩
      simp only [P₃, ringPatch3Control_002, ringPatch3Control_011, ringPatch3Control_101,
        ringPatch3Control_200, ringPatch2Control_020, ringPatch2Control_110,
        ringPatch1Control_020, ringX3_eq, ringX4_eq, ringZ1_eq, ringZ3_eq, ringZ4_eq]
      rw [ringPatch3Control_110_eq (le_of_lt hc2)]
      simp only [ringX4_eq, ringZ4_eq]
      refine vec3_ext ?_ ?_ ?_
      · simp only [reflY, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        ring
      · simp only [reflY, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        field_simp [ne_of_gt hc0]
        ring
      · simp only [reflY, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        field_simp [hz0_ne]
        ring

/-! ### Intrinsic Outer Boundary Curve and Global Polyhedral $G^1$ Gluing -/

/-- Intrinsic representation of the outer boundary control net of sector `m` of any regular
`n`-gon face (`n \ge 3`, `0 < r < 1`) under an orthogonal transformation
`R : Vec3 \simeqₗᵢ[ℝ] Vec3`: the endpoints `A = R(\mathbf{b}_{0,0,2})` and
`B = R(\mathbf{b}_{2,0,0})` lie on the unit sphere `\mathcal{S}`, `1 + \langle A, B \rangle > 0`,
and the middle control point equals `(1 + \langle A, B \rangle)^{-1} (A + B)`, independent of
`n`, `r`, `x_1`, and `R`. -/
theorem outerEdge_mid_control_intrinsic {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (x₁ : ℝ) (m : ℕ) (R : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    let A := R (faceSector1Control n r x₁ m (0, 0, 2))
    let B := R (faceSector1Control n r x₁ m (2, 0, 0))
    A ∈ unitSphere3 ∧
    B ∈ unitSphere3 ∧
    0 < 1 + ⟪A, B⟫ ∧
    R (faceSector1Control n r x₁ m (1, 0, 1)) = (1 / (1 + ⟪A, B⟫)) • (A + B) := by
  rcases cos_pi_div_mem_Ioo hn with ⟨hc0, hc1⟩
  have hc2 : Real.cos (Real.pi / n) ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  rcases ring_basis_identities (le_of_lt hc2) hr2 with ⟨hs, hz, _, hD⟩
  have hD_pos : 0 < 1 - (1 - Real.cos (Real.pi / n) ^ 2) * r ^ 2 := by
    have h1 : (1 - Real.cos (Real.pi / n) ^ 2) * r ^ 2 < 1 * 1 := by nlinarith
    linarith
  let b0 := ringPatch1Control (Real.cos (Real.pi / n)) r x₁ (0, 0, 2)
  let b1 := ringPatch1Control (Real.cos (Real.pi / n)) r x₁ (1, 0, 1)
  let b2 := ringPatch1Control (Real.cos (Real.pi / n)) r x₁ (2, 0, 0)
  have hb0_sph : b0 ∈ unitSphere3 :=
    (ringPatch_sphere_and_tangency (le_of_lt hc2) hr2 x₁).1
  have hb2_sph : b2 ∈ unitSphere3 :=
    (ringPatch_sphere_and_tangency (le_of_lt hc2) hr2 x₁).2.1
  have hb1_eq :
      b1 = (1 / (2 * (1 - (1 - Real.cos (Real.pi / n) ^ 2) * r ^ 2))) • (b0 + b2) :=
    (ringPatch_sphere_and_tangency (le_of_lt hc2) hr2 x₁).2.2.1
  have hdot_b : ⟪b0, b2⟫ = 1 - 2 * (1 - Real.cos (Real.pi / n) ^ 2) * r ^ 2 := by
    simp only [b0, b2, ringPatch1Control_002, ringPatch1Control_200, inner_vec3]
    linear_combination -r ^ 2 * hs + hz
  have h1ab : 1 + ⟪b0, b2⟫ = 2 * (1 - (1 - Real.cos (Real.pi / n) ^ 2) * r ^ 2) := by
    linarith
  let θm := 2 * Real.pi * (m : ℝ) / (n : ℝ)
  have hR_sph : ∀ v : Vec3, v ∈ unitSphere3 → R v ∈ unitSphere3 := by
    intro v hv
    rw [mem_unitSphere3_iff, ← norm_sq_eq_coord, R.norm_map, norm_sq_eq_coord,
      ← mem_unitSphere3_iff]
    exact hv
  have hA_sph : R (rotZ θm b0) ∈ unitSphere3 :=
    hR_sph _ ((rotZ_mem_unitSphere3 θm b0).mpr hb0_sph)
  have hB_sph : R (rotZ θm b2) ∈ unitSphere3 :=
    hR_sph _ ((rotZ_mem_unitSphere3 θm b2).mpr hb2_sph)
  have hdot_AB : ⟪R (rotZ θm b0), R (rotZ θm b2)⟫ = ⟪b0, b2⟫ := by
    rw [R.inner_map_map, rotZ_inner]
  refine ⟨hA_sph, hB_sph, ?_, ?_⟩
  · dsimp only [faceSector1Control]
    rw [hdot_AB]
    linarith
  · dsimp only [faceSector1Control]
    change R (rotZ θm b1) =
      (1 / (1 + ⟪R (rotZ θm b0), R (rotZ θm b2)⟫)) • (R (rotZ θm b0) + R (rotZ θm b2))
    rw [hb1_eq, rotZ_smul, rotZ_add_vec, map_smul, map_add, hdot_AB, h1ab]

/-- Global $C^0$ boundary coincidence and $G^1$ tangent-plane continuity across any shared edge
between two regular spherical faces `(n_1, r_1, x_{1,1})` and `(n_2, r_2, x_{1,2})` oriented by
special orthogonal transformations `R_1, R_2 : Vec3 \simeqₗᵢ[ℝ] Vec3` (`n_1, n_2 \ge 3`,
`0 < r_a < 1`, `0 < x_{1,a} < \cos(\pi / n_a) r_a`) matching the shared edge endpoints
`A = R_1(\mathbf{b}_{0,0,2}^{(1)}) = R_2(\mathbf{b}_{2,0,0}^{(2)})` and
`B = R_1(\mathbf{b}_{2,0,0}^{(1)}) = R_2(\mathbf{b}_{0,0,2}^{(2)})`:
1. The boundary curves coincide identically for all `\xi \in \mathbb{R}`;
2. Along the shared edge `\xi \in [0, 1]`, both unnormalized surface normals are nonzero and
   parallel (`\mathbf{n}_1 \times \mathbf{n}_2 = 0`), establishing $G^1$ continuity across every
   shared edge of any uniform polyhedron or spherical regular-faced Johnson solid. -/
theorem polyhedron_shared_edge_C0_G1
    {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    {r₁ r₂ x₁₁ x₁₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hx₁0 : 0 < x₁₁) (hx₁1 : x₁₁ < Real.cos (Real.pi / n₁) * r₁)
    (hx₂0 : 0 < x₁₂) (hx₂1 : x₁₂ < Real.cos (Real.pi / n₂) * r₂)
    (m₁ m₂ : ℕ) (R₁ R₂ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (hR₁_cross : ∀ u v : Vec3, R₁ (cross3 u v) = cross3 (R₁ u) (R₁ v))
    (hR₂_cross : ∀ u v : Vec3, R₂ (cross3 u v) = cross3 (R₂ u) (R₂ v))
    (hA : R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (0, 0, 2)) =
          R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ (2, 0, 0)))
    (hB : R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (2, 0, 0)) =
          R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ (0, 0, 2))) :
    (∀ ξ : ℝ,
      R₁ (faceSector1 n₁ r₁ x₁₁ m₁ ξ 0) = R₂ (faceSector1 n₂ r₂ x₁₂ m₂ (1 - ξ) 0)) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      let nVec₁ := cross3
        (quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0)
        (quadPatch_deta (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0)
      let nVec₂ := cross3
        (quadPatch_dxi (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
        (quadPatch_deta (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
      nVec₁ ≠ 0 ∧ nVec₂ ≠ 0 ∧ cross3 nVec₁ nVec₂ = 0) := by
  rcases outerEdge_mid_control_intrinsic hn₁ hr₁0 hr₁1 x₁₁ m₁ R₁ with
    ⟨hA_sph, hB_sph, h1ab, hmid₁⟩
  rcases outerEdge_mid_control_intrinsic hn₂ hr₂0 hr₂1 x₁₂ m₂ R₂ with
    ⟨_, _, _, hmid₂⟩
  let A := R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (0, 0, 2))
  let B := R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (2, 0, 0))
  have hmid₁' :
      R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (1, 0, 1)) = (1 / (1 + ⟪A, B⟫)) • (A + B) := hmid₁
  have hmid₂' :
      R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ (1, 0, 1)) = (1 / (1 + ⟪A, B⟫)) • (A + B) := by
    rw [hmid₂, ← hA, ← hB]
    dsimp only [A, B]
    rw [real_inner_comm (R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (2, 0, 0))),
      add_comm (R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ (2, 0, 0)))]
  refine ⟨fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · simp only [faceSector1, quadPatch_eta_zero]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      map_add, map_add, map_smul, map_smul, map_smul,
      hmid₁', hmid₂', ← hA, ← hB]
    have h1 : 1 - (1 - ξ) = ξ := by ring
    rw [h1]
    dsimp only [A, B]
    module
  · dsimp only
    rcases cos_pi_div_mem_Ioo hn₁ with ⟨hc₁0, hc₁1⟩
    rcases cos_pi_div_mem_Ioo hn₂ with ⟨hc₂0, hc₂1⟩
    have hc₁2 : Real.cos (Real.pi / n₁) ^ 2 < 1 := by nlinarith
    have hc₂2 : Real.cos (Real.pi / n₂) ^ 2 < 1 := by nlinarith
    have hr₁2 : r₁ ^ 2 < 1 := by nlinarith
    have hr₂2 : r₂ ^ 2 < 1 := by nlinarith
    let c₁ := Real.cos (Real.pi / n₁)
    let c₂ := Real.cos (Real.pi / n₂)
    let θ₁ := 2 * Real.pi * (m₁ : ℝ) / (n₁ : ℝ)
    let θ₂ := 2 * Real.pi * (m₂ : ℝ) / (n₂ : ℝ)
    have hn₁_ne0 :
        cross3 (quadPatch_dxi (ringPatch1Control c₁ r₁ x₁₁) ξ 0)
          (quadPatch_deta (ringPatch1Control c₁ r₁ x₁₁) ξ 0) ≠ 0 :=
      (ringPatch_normals_ne_zero hc₁0 hc₁1 hr₁0 hr₁1 hx₁0 hx₁1
        (Polynomial.eta_zero_mem_stdSimplex2D_iff.mpr hξ)).1
    have hn₂_ne0 :
        cross3 (quadPatch_dxi (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0)
          (quadPatch_deta (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0) ≠ 0 := by
      have hξ' : 1 - ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hξ.2, by linarith [hξ.1]⟩
      exact (ringPatch_normals_ne_zero hc₂0 hc₂1 hr₂0 hr₂1 hx₂0 hx₂1
        (Polynomial.eta_zero_mem_stdSimplex2D_iff.mpr hξ')).1
    have hmap_n (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (hR : ∀ u v, R (cross3 u v) = cross3 (R u) (R v))
        (θ : ℝ) (P : ℕ × ℕ × ℕ → Vec3) (t : ℝ) :
        cross3 (quadPatch_dxi (fun idx ↦ R (rotZ θ (P idx))) t 0)
            (quadPatch_deta (fun idx ↦ R (rotZ θ (P idx))) t 0) =
          R (rotZ θ (cross3 (quadPatch_dxi P t 0) (quadPatch_deta P t 0))) := by
      have hdxi :
          quadPatch_dxi (fun idx ↦ R (rotZ θ (P idx))) t 0 =
            R (rotZ θ (quadPatch_dxi P t 0)) := by
        rw [(quadPatch_dxi_deta_eq _ t 0).1, (quadPatch_dxi_deta_eq P t 0).1]
        simp only [← map_sub, ← map_smul, ← map_add, ← rotZ_sub_vec, ← rotZ_smul, ← rotZ_add_vec]
      have hdeta :
          quadPatch_deta (fun idx ↦ R (rotZ θ (P idx))) t 0 =
            R (rotZ θ (quadPatch_deta P t 0)) := by
        rw [(quadPatch_dxi_deta_eq _ t 0).2, (quadPatch_dxi_deta_eq P t 0).2]
        simp only [← map_sub, ← map_smul, ← map_add, ← rotZ_sub_vec, ← rotZ_smul, ← rotZ_add_vec]
      rw [hdxi, hdeta, ← hR, ← rotZ_cross3]
    have hnVec₁_eq :
        cross3 (quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0)
          (quadPatch_deta (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0) =
        R₁ (rotZ θ₁ (cross3 (quadPatch_dxi (ringPatch1Control c₁ r₁ x₁₁) ξ 0)
          (quadPatch_deta (ringPatch1Control c₁ r₁ x₁₁) ξ 0))) :=
      hmap_n R₁ hR₁_cross θ₁ _ ξ
    have hnVec₂_eq :
        cross3 (quadPatch_dxi (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
          (quadPatch_deta (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0) =
        R₂ (rotZ θ₂ (cross3 (quadPatch_dxi (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0)
          (quadPatch_deta (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0))) :=
      hmap_n R₂ hR₂_cross θ₂ _ (1 - ξ)
    refine ⟨?_, ?_, ?_⟩
    · rw [hnVec₁_eq]
      intro h0
      apply hn₁_ne0
      have h1 : rotZ θ₁ (cross3 (quadPatch_dxi (ringPatch1Control c₁ r₁ x₁₁) ξ 0)
          (quadPatch_deta (ringPatch1Control c₁ r₁ x₁₁) ξ 0)) = 0 :=
        R₁.injective (h0.trans (map_zero R₁).symm)
      have h2 := congrArg (rotZ (-θ₁)) h1
      rw [← rotZ_add, neg_add_cancel, rotZ_zero, ← vec3_zero, rotZ_vec3] at h2
      simpa [vec3_zero] using h2
    · rw [hnVec₂_eq]
      intro h0
      apply hn₂_ne0
      have h1 : rotZ θ₂ (cross3 (quadPatch_dxi (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0)
          (quadPatch_deta (ringPatch1Control c₂ r₂ x₁₂) (1 - ξ) 0)) = 0 :=
        R₂.injective (h0.trans (map_zero R₂).symm)
      have h2 := congrArg (rotZ (-θ₂)) h1
      rw [← rotZ_add, neg_add_cancel, rotZ_zero, ← vec3_zero, rotZ_vec3] at h2
      simpa [vec3_zero] using h2
    · have hin_plane_1 :
          ∃ a b : ℝ,
            cross3 (quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0)
              (quadPatch_deta (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0) =
            a • A + b • B := by
        rw [hnVec₁_eq, ringPatch1_normal_eq (le_of_lt hc₁2) hr₁2]
        let s := (2 * Real.sqrt (1 - c₁ ^ 2) * r₁) /
          ((1 - (1 - c₁ ^ 2) * r₁ ^ 2) * Real.sqrt (1 - r₁ ^ 2)) *
          ((c₁ * r₁ - x₁₁) + (1 - c₁ ^ 2) * r₁ ^ 2 * (x₁₁ - c₁ * r₁ * 0))
        have hvec_combo :
            vec3 (c₁ * r₁) (Real.sqrt (1 - c₁ ^ 2) * r₁ * (0 + 2 * ξ - 1))
              (Real.sqrt (1 - r₁ ^ 2)) =
            (1 - ξ) • ringPatch1Control c₁ r₁ x₁₁ (0, 0, 2) +
              ξ • ringPatch1Control c₁ r₁ x₁₁ (2, 0, 0) := by
          simp only [ringPatch1Control_002, ringPatch1Control_200]
          refine vec3_ext ?_ ?_ ?_ <;>
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                vec3_apply_zero, vec3_apply_one, vec3_apply_two]
              ring
        refine ⟨s * (1 - ξ), s * ξ, ?_⟩
        change R₁ (rotZ θ₁ (s • vec3 (c₁ * r₁)
          (Real.sqrt (1 - c₁ ^ 2) * r₁ * (0 + 2 * ξ - 1)) (Real.sqrt (1 - r₁ ^ 2)))) =
          (s * (1 - ξ)) • A + (s * ξ) • B
        rw [hvec_combo, rotZ_smul, rotZ_add_vec, rotZ_smul, rotZ_smul,
          map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
        rfl
      have hin_plane_2 :
          ∃ a b : ℝ,
            cross3 (quadPatch_dxi (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
              (quadPatch_deta (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0) =
            a • A + b • B := by
        rw [hnVec₂_eq, ringPatch1_normal_eq (le_of_lt hc₂2) hr₂2]
        let s := (2 * Real.sqrt (1 - c₂ ^ 2) * r₂) /
          ((1 - (1 - c₂ ^ 2) * r₂ ^ 2) * Real.sqrt (1 - r₂ ^ 2)) *
          ((c₂ * r₂ - x₁₂) + (1 - c₂ ^ 2) * r₂ ^ 2 * (x₁₂ - c₂ * r₂ * 0))
        have hvec_combo :
            vec3 (c₂ * r₂) (Real.sqrt (1 - c₂ ^ 2) * r₂ * (0 + 2 * (1 - ξ) - 1))
              (Real.sqrt (1 - r₂ ^ 2)) =
            ξ • ringPatch1Control c₂ r₂ x₁₂ (0, 0, 2) +
              (1 - ξ) • ringPatch1Control c₂ r₂ x₁₂ (2, 0, 0) := by
          simp only [ringPatch1Control_002, ringPatch1Control_200]
          refine vec3_ext ?_ ?_ ?_ <;>
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                vec3_apply_zero, vec3_apply_one, vec3_apply_two]
              ring
        refine ⟨s * (1 - ξ), s * ξ, ?_⟩
        change R₂ (rotZ θ₂ (s • vec3 (c₂ * r₂)
          (Real.sqrt (1 - c₂ ^ 2) * r₂ * (0 + 2 * (1 - ξ) - 1)) (Real.sqrt (1 - r₂ ^ 2)))) =
          (s * (1 - ξ)) • A + (s * ξ) • B
        rw [hvec_combo, rotZ_smul, rotZ_add_vec, rotZ_smul, rotZ_smul,
          map_smul, map_add, map_smul, map_smul]
        have hA2 : R₂ (rotZ θ₂ (ringPatch1Control c₂ r₂ x₁₂ (0, 0, 2))) = B := hB.symm
        have hB2 : R₂ (rotZ θ₂ (ringPatch1Control c₂ r₂ x₁₂ (2, 0, 0))) = A := hA.symm
        rw [hA2, hB2]
        module
      rcases hin_plane_1 with ⟨a₁, b₁, hn1⟩
      rcases hin_plane_2 with ⟨a₂, b₂, hn2⟩
      have horth_diff : ∀ (P : ℕ × ℕ × ℕ → Vec3) (t : ℝ),
          ⟪quadPatch_dxi P t 0,
            cross3 (quadPatch_dxi P t 0) (quadPatch_deta P t 0)⟫ = 0 := fun P t ↦
        inner_cross3_self_left _ _
      have hdxi_eq :
          quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0 =
            ((2 - 4 * ξ) / (1 + ⟪A, B⟫) - 2 * (1 - ξ)) • A +
              ((2 - 4 * ξ) / (1 + ⟪A, B⟫) + 2 * ξ) • B := by
        rw [(quadPatch_dxi_deta_eq _ ξ 0).1]
        simp only [sub_zero, mul_zero, zero_smul, add_zero, hmid₁]
        dsimp only [A, B]
        module
      have hd1 := horth_diff (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ
      have hd2 := horth_diff (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ)
      have hdxi_neg :
          quadPatch_dxi (fun idx ↦ R₂ (faceSector1Control n₂ r₂ x₁₂ m₂ idx)) (1 - ξ) 0 =
            -quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n₁ r₁ x₁₁ m₁ idx)) ξ 0 := by
        rw [(quadPatch_dxi_deta_eq _ (1 - ξ) 0).1, (quadPatch_dxi_deta_eq _ ξ 0).1]
        have h1 : 1 - (1 - ξ) = ξ := by ring
        rw [h1]
        simp only [sub_zero, mul_zero, zero_smul, add_zero, hmid₁, hmid₂']
        dsimp only [A, B]
        rw [← hA, ← hB]
        module
      rw [hn1] at hd1
      rw [hn2] at hd2
      rw [hdxi_neg, inner_neg_left, neg_eq_zero] at hd2
      have hA_norm : ⟪A, A⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_sq_eq_coord]
        exact (mem_unitSphere3_iff A).mp hA_sph
      have hB_norm : ⟪B, B⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_sq_eq_coord]
        exact (mem_unitSphere3_iff B).mp hB_sph
      have hBA : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm A B
      have h1ab_ne : 1 + ⟪A, B⟫ ≠ 0 := ne_of_gt h1ab
      have h_orth_coeff : ∀ (a b : ℝ),
          ⟪((2 - 4 * ξ) / (1 + ⟪A, B⟫) - 2 * (1 - ξ)) • A +
              ((2 - 4 * ξ) / (1 + ⟪A, B⟫) + 2 * ξ) • B,
            a • A + b • B⟫ = 0 →
          (1 - ⟪A, B⟫) * ((1 - ξ) * b - ξ * a) = 0 := by
        intro a b horth
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hA_norm, hB_norm, hBA] at horth
        have hmul := congrArg (fun t ↦ t * (1 + ⟪A, B⟫)) horth
        field_simp [h1ab_ne] at hmul
        have h2p : 2 * (1 + ⟪A, B⟫) * ((1 - ⟪A, B⟫) * ((1 - ξ) * b - ξ * a)) = 0 := by
          linear_combination hmul
        rcases mul_eq_zero.mp h2p with h0 | hres
        · exact absurd h0 (by linarith)
        · exact hres
      rw [hdxi_eq] at hd1 hd2
      have hc1 := h_orth_coeff a₁ b₁ hd1
      have hc2 := h_orth_coeff a₂ b₂ hd2
      rw [hn1, hn2]
      simp only [cross3_add_left, cross3_add_right, smul_cross3, cross3_smul,
        cross3_self, smul_zero, zero_add, add_zero, cross3_anticomm B A,
        smul_neg, smul_smul]
      rw [← neg_smul, ← add_smul, show -(a₂ * b₁) + b₂ * a₁ = a₁ * b₂ - b₁ * a₂ by ring]
      have hdet_zero : (1 - ⟪A, B⟫) * (a₁ * b₂ - b₁ * a₂) = 0 := by
        by_cases hξ1 : ξ = 1
        · subst hξ1
          have h1 := hc1
          have h2 := hc2
          simp only [sub_self, zero_mul, one_mul, zero_sub, mul_neg] at h1 h2
          have ha1 : (1 - ⟪A, B⟫) * a₁ = 0 := by linarith
          have ha2 : (1 - ⟪A, B⟫) * a₂ = 0 := by linarith
          calc
            (1 - ⟪A, B⟫) * (a₁ * b₂ - b₁ * a₂) =
                ((1 - ⟪A, B⟫) * a₁) * b₂ - b₁ * ((1 - ⟪A, B⟫) * a₂) := by ring
            _ = 0 := by rw [ha1, ha2]; ring
        · have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ1)
          have hid :
              ((1 - ⟪A, B⟫) * ((1 - ξ) * b₁ - ξ * a₁)) * a₂ -
              ((1 - ⟪A, B⟫) * ((1 - ξ) * b₂ - ξ * a₂)) * a₁ =
              -(1 - ξ) * ((1 - ⟪A, B⟫) * (a₁ * b₂ - b₁ * a₂)) := by ring
          have h0 : -(1 - ξ) * ((1 - ⟪A, B⟫) * (a₁ * b₂ - b₁ * a₂)) = 0 := by
            rw [← hid, hc1, hc2]; ring
          exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h1ξ)
      by_cases hab1 : 1 - ⟪A, B⟫ = 0
      · have hAB_eq : A = B := by
          have hnorm_sub : ‖A - B‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
              hA_norm, hB_norm, hBA]
            linarith
          have hn0 : ‖A - B‖ = 0 := sq_eq_zero_iff.mp hnorm_sub
          exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
        rw [hAB_eq, cross3_self, smul_zero]
      · have hdet : a₁ * b₂ - b₁ * a₂ = 0 := (mul_eq_zero.mp hdet_zero).resolve_left hab1
        rw [hdet, zero_smul]

/-! ### Concrete Polyhedral Instantiations (Platonic, Prism, and Johnson Solids) -/

/-- Instantiation on the cube (`n_1 = n_2 = 4`, circumradius `r = \sqrt{2 / 3}`): two adjacent
square faces share an edge with $C^0$ and $G^1$ continuity. -/
theorem cube_shared_edge_G1 {x₁₁ x₁₂ : ℝ}
    (hx₁0 : 0 < x₁₁) (hx₁1 : x₁₁ < Real.cos (Real.pi / 4) * Real.sqrt (2 / 3))
    (hx₂0 : 0 < x₁₂) (hx₂1 : x₁₂ < Real.cos (Real.pi / 4) * Real.sqrt (2 / 3))
    (m₁ m₂ : ℕ) (R₁ R₂ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (hR₁_cross : ∀ u v : Vec3, R₁ (cross3 u v) = cross3 (R₁ u) (R₁ v))
    (hR₂_cross : ∀ u v : Vec3, R₂ (cross3 u v) = cross3 (R₂ u) (R₂ v))
    (hA : R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ m₁ (0, 0, 2)) =
          R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ m₂ (2, 0, 0)))
    (hB : R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ m₁ (2, 0, 0)) =
          R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ m₂ (0, 0, 2))) :
    (∀ ξ : ℝ,
      R₁ (faceSector1 4 (Real.sqrt (2 / 3)) x₁₁ m₁ ξ 0) =
        R₂ (faceSector1 4 (Real.sqrt (2 / 3)) x₁₂ m₂ (1 - ξ) 0)) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      let nVec₁ := cross3
        (quadPatch_dxi
          (fun idx ↦ R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ m₁ idx)) ξ 0)
        (quadPatch_deta
          (fun idx ↦ R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ m₁ idx)) ξ 0)
      let nVec₂ := cross3
        (quadPatch_dxi
          (fun idx ↦ R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ m₂ idx)) (1 - ξ) 0)
        (quadPatch_deta
          (fun idx ↦ R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ m₂ idx)) (1 - ξ) 0)
      nVec₁ ≠ 0 ∧ nVec₂ ≠ 0 ∧ cross3 nVec₁ nVec₂ = 0) := by
  have hr0 : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hr1 : Real.sqrt (2 / 3) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact polyhedron_shared_edge_C0_G1 (by norm_num) (by norm_num) hr0 hr1 hr0 hr1
    hx₁0 hx₁1 hx₂0 hx₂1 m₁ m₂ R₁ R₂ hR₁_cross hR₂_cross hA hB

/-- Instantiation on a regular $n$-gonal prism (`n \ge 3`) and on the Johnson solid elongated
square gyrobicupola (`n = 3` triangle and `n = 4` square, Section 5 line 465): any regular
`n`-gon face (`n \ge 3`) and square face (`4`-gon) meeting along a shared spherical edge join
with $C^0$ boundary coincidence and $G^1$ tangent-plane continuity. -/
theorem prism_and_gyrobicupola_shared_edge_G1 {n : ℕ} (hn : 3 ≤ n)
    {r₁ r₂ x₁₁ x₁₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hx₁0 : 0 < x₁₁) (hx₁1 : x₁₁ < Real.cos (Real.pi / n) * r₁)
    (hx₂0 : 0 < x₁₂) (hx₂1 : x₁₂ < Real.cos (Real.pi / 4) * r₂)
    (m₁ m₂ : ℕ) (R₁ R₂ : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (hR₁_cross : ∀ u v : Vec3, R₁ (cross3 u v) = cross3 (R₁ u) (R₁ v))
    (hR₂_cross : ∀ u v : Vec3, R₂ (cross3 u v) = cross3 (R₂ u) (R₂ v))
    (hA : R₁ (faceSector1Control n r₁ x₁₁ m₁ (0, 0, 2)) =
          R₂ (faceSector1Control 4 r₂ x₁₂ m₂ (2, 0, 0)))
    (hB : R₁ (faceSector1Control n r₁ x₁₁ m₁ (2, 0, 0)) =
          R₂ (faceSector1Control 4 r₂ x₁₂ m₂ (0, 0, 2))) :
    (∀ ξ : ℝ,
      R₁ (faceSector1 n r₁ x₁₁ m₁ ξ 0) =
        R₂ (faceSector1 4 r₂ x₁₂ m₂ (1 - ξ) 0)) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      let nVec₁ := cross3
        (quadPatch_dxi (fun idx ↦ R₁ (faceSector1Control n r₁ x₁₁ m₁ idx)) ξ 0)
        (quadPatch_deta (fun idx ↦ R₁ (faceSector1Control n r₁ x₁₁ m₁ idx)) ξ 0)
      let nVec₂ := cross3
        (quadPatch_dxi (fun idx ↦ R₂ (faceSector1Control 4 r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
        (quadPatch_deta (fun idx ↦ R₂ (faceSector1Control 4 r₂ x₁₂ m₂ idx)) (1 - ξ) 0)
      nVec₁ ≠ 0 ∧ nVec₂ ≠ 0 ∧ cross3 nVec₁ nVec₂ = 0) :=
  polyhedron_shared_edge_C0_G1 hn (by norm_num) hr₁0 hr₁1 hr₂0 hr₂1
    hx₁0 hx₁1 hx₂0 hx₂1 m₁ m₂ R₁ R₂ hR₁_cross hR₂_cross hA hB

/-- Non-degenerate intended-domain witness for `cube_shared_edge_G1` (and
`polyhedron_shared_edge_C0_G1`): two adjacent unit-sphere cube faces (`n = 4`, `r = \sqrt{2 / 3}`)
with distinct free parameters `x_{1,1} = 1 / 4` and `x_{1,2} = 1 / 3` satisfy all hypotheses and
conclusions of `cube_shared_edge_G1`. -/
theorem exists_cube_shared_edge_G1_witness :
    ∃ (x₁₁ x₁₂ : ℝ) (R₁ R₂ : Vec3 ≃ₗᵢ[ℝ] Vec3),
      0 < x₁₁ ∧ x₁₁ < Real.cos (Real.pi / 4) * Real.sqrt (2 / 3) ∧
      0 < x₁₂ ∧ x₁₂ < Real.cos (Real.pi / 4) * Real.sqrt (2 / 3) ∧
      (∀ u v : Vec3, R₁ (cross3 u v) = cross3 (R₁ u) (R₁ v)) ∧
      (∀ u v : Vec3, R₂ (cross3 u v) = cross3 (R₂ u) (R₂ v)) ∧
      R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ 0 (0, 0, 2)) =
        R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ 0 (2, 0, 0)) ∧
      R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ 0 (2, 0, 0)) =
        R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ 0 (0, 0, 2)) ∧
      (∀ ξ : ℝ,
        R₁ (faceSector1 4 (Real.sqrt (2 / 3)) x₁₁ 0 ξ 0) =
          R₂ (faceSector1 4 (Real.sqrt (2 / 3)) x₁₂ 0 (1 - ξ) 0)) ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        let nVec₁ := cross3
          (quadPatch_dxi
            (fun idx ↦ R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ 0 idx)) ξ 0)
          (quadPatch_deta
            (fun idx ↦ R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₁ 0 idx)) ξ 0)
        let nVec₂ := cross3
          (quadPatch_dxi
            (fun idx ↦ R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ 0 idx)) (1 - ξ) 0)
          (quadPatch_deta
            (fun idx ↦ R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) x₁₂ 0 idx)) (1 - ξ) 0)
        nVec₁ ≠ 0 ∧ nVec₂ ≠ 0 ∧ cross3 nVec₁ nVec₂ = 0) := by
  let R₁ : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.refl ℝ Vec3
  let e₂ : Vec3 ≃ₗ[ℝ] Vec3 :=
    { toFun := fun v ↦ vec3 (v 2) (-v 1) (v 0)
      invFun := fun v ↦ vec3 (v 2) (-v 1) (v 0)
      map_add' := fun u v ↦ by refine vec3_ext ?_ ?_ ?_ <;> simp; ring
      map_smul' := fun c v ↦ by refine vec3_ext ?_ ?_ ?_ <;> simp
      left_inv := fun v ↦ by refine vec3_ext ?_ ?_ ?_ <;> simp
      right_inv := fun v ↦ by refine vec3_ext ?_ ?_ ?_ <;> simp }
  let R₂ : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
    LinearIsometryEquiv.mk e₂ fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_coord, norm_sq_eq_coord]
      simp [e₂]; ring
  have hR₁_cross : ∀ u v : Vec3, R₁ (cross3 u v) = cross3 (R₁ u) (R₁ v) := fun _ _ ↦ rfl
  have hR₂_cross : ∀ u v : Vec3, R₂ (cross3 u v) = cross3 (R₂ u) (R₂ v) := by
    intro u v
    refine vec3_ext ?_ ?_ ?_
    · simp [R₂, e₂, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
    · simp [R₂, e₂, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    · simp [R₂, e₂, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
  have hcos : Real.cos (Real.pi / (4 : ℕ)) = Real.sqrt 2 / 2 := by
    simp [Real.cos_pi_div_four]
  have hprod : Real.cos (Real.pi / (4 : ℕ)) * Real.sqrt (2 / 3) = Real.sqrt (1 / 3) := by
    rw [hcos, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hx₁₁ : (1 / 4 : ℝ) < Real.cos (Real.pi / (4 : ℕ)) * Real.sqrt (2 / 3) := by
    rw [hprod]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 3 by norm_num),
      Real.sqrt_nonneg (1 / 3 : ℝ)]
  have hx₁₂ : (1 / 3 : ℝ) < Real.cos (Real.pi / (4 : ℕ)) * Real.sqrt (2 / 3) := by
    rw [hprod]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 3 by norm_num),
      Real.sqrt_nonneg (1 / 3 : ℝ)]
  have h1s : 0 ≤ 1 - Real.cos (Real.pi / (4 : ℕ)) ^ 2 := by
    rw [hcos, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_sin :
      Real.sqrt (2 / 3) * Real.sqrt (1 - Real.cos (Real.pi / (4 : ℕ)) ^ 2) =
        Real.sqrt (1 / 3) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt h1s, Real.sq_sqrt (by norm_num),
      hcos, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_z : Real.sqrt (1 - Real.sqrt (2 / 3) ^ 2) = Real.sqrt (1 / 3) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hA : R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) (1 / 4) 0 (0, 0, 2)) =
      R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) (1 / 3) 0 (2, 0, 0)) := by
    dsimp only [faceSector1Control]
    rw [Nat.cast_zero, mul_zero, zero_div, rotZ_zero,
      ringPatch1Control_002, ringPatch1Control_200,
      mul_comm (Real.sqrt (2 / 3)) (Real.cos (Real.pi / (4 : ℕ))),
      neg_mul, hprod, hsqrt_sin, hsqrt_z]
    refine vec3_ext ?_ ?_ ?_ <;> simp [R₁, R₂, e₂]
  have hB : R₁ (faceSector1Control 4 (Real.sqrt (2 / 3)) (1 / 4) 0 (2, 0, 0)) =
      R₂ (faceSector1Control 4 (Real.sqrt (2 / 3)) (1 / 3) 0 (0, 0, 2)) := by
    dsimp only [faceSector1Control]
    rw [Nat.cast_zero, mul_zero, zero_div, rotZ_zero,
      ringPatch1Control_002, ringPatch1Control_200,
      mul_comm (Real.sqrt (2 / 3)) (Real.cos (Real.pi / (4 : ℕ))),
      neg_mul, hprod, hsqrt_sin, hsqrt_z]
    refine vec3_ext ?_ ?_ ?_ <;> simp [R₁, R₂, e₂]
  have hres := cube_shared_edge_G1 (by norm_num) hx₁₁ (by norm_num) hx₁₂ 0 0 R₁ R₂
    hR₁_cross hR₂_cross hA hB
  exact ⟨1 / 4, 1 / 3, R₁, R₂, by norm_num, hx₁₁, by norm_num, hx₁₂,
    hR₁_cross, hR₂_cross, hA, hB, hres.1, hres.2⟩

end Papers.arxiv_2606_25697
