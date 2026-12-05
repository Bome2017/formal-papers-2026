module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josip Tambača, Ninoslav Truhar, "Optimal
   placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework",
   arXiv:2606.17748, https://arxiv.org/abs/2606.17748. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Damped Vibrating String Model and P1 Finite Element Discretization

Continuous string parameters with pointwise viscous dampers and linear (`P1`) finite element
discretization on `[0, L]`, including hat basis functions, piecewise spatial derivatives,
assembled mass, stiffness, and damping matrices, and uniform-mesh tridiagonal reductions.

## Main declarations (`Papers.«arxiv-2606.17748»`)

* String parameters & weak pairings: `HasUniformPositivity`, `massBilinearForm`,
  `stiffnessBilinearForm`, `dampingBilinearForm`.
* P1 mesh, hat basis & piecewise derivatives: `IsValidMesh`, `uniformMeshNode`,
  `isValidMesh_uniformMeshNode`, `hatFun`, `hatFun_continuous`, `hatFun_zero_left`,
  `hatFun_zero_right`, `hatFun_node`, `hatFun_nonneg`, `hatFun_le_one`,
  `hatFun_eq_p1HatFun_uniform`, `hatFunDeriv`, `hasDerivAt_hatFun_left`,
  `hasDerivAt_hatFun_right`, `not_differentiableAt_hatFun_node`.
* FEM system matrices: `localElemMassMatrix`, `localElemStiffnessMatrix`,
  `assembledMassMatrix`, `assembledStiffnessMatrix`, `isSymm_assembledMassMatrix`,
  `isSymm_assembledStiffnessMatrix`, `posDef_assembledMassMatrix`,
  `posDef_assembledStiffnessMatrix`, `reducedUniformMassMatrix`,
  `reducedUniformStiffnessMatrix`, `modalHatVec`, `totalDampingMatrix`,
  `rayleighDampingMatrix`.

## Source correspondence

* `StringZAMM2026.tex`:
  * `\eqref{strong}`–`\eqref{weak}`: `HasUniformPositivity`, `massBilinearForm`,
    `stiffnessBilinearForm`, `dampingBilinearForm`
  * Finite element hat basis (`\label{sec:introduction_preliminaries}`): `IsValidMesh`,
    `hatFun`, `hatFun_eq_p1HatFun_uniform`
  * Remark 1 (`\label{rsmooth}`): `hatFunDeriv`, `hasDerivAt_hatFun_left`,
    `hasDerivAt_hatFun_right`, `not_differentiableAt_hatFun_node`
  * `\eqref{eq:global-M}`–`\eqref{eq:D-total}`: `localElemMassMatrix`,
    `localElemStiffnessMatrix`, `assembledMassMatrix`, `assembledStiffnessMatrix`,
    `posDef_assembledMassMatrix`, `posDef_assembledStiffnessMatrix`,
    `reducedUniformMassMatrix`, `reducedUniformStiffnessMatrix`, `modalHatVec`,
    `totalDampingMatrix`, `rayleighDampingMatrix`
-/

public section

noncomputable section

open Set Matrix MeasureTheory intervalIntegral

namespace Papers.arxiv_2606_17748

/-! ### Continuous String Parameters and Weak Bilinear Pairings -/

/-- Uniform positivity on `[0, L]` for a material coefficient such as `ρ A` or tension `T`. -/
@[expose] def HasUniformPositivity (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) L, α ≤ f x

/-- Definitional unfolding of `HasUniformPositivity`. -/
theorem hasUniformPositivity_def (L : ℝ) (f : ℝ → ℝ) :
    HasUniformPositivity L f ↔ ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) L, α ≤ f x := Iff.rfl

/-- Continuous mass bilinear form `∫_0^L (ρ A)(x) u(x) w(x) dx`. -/
@[expose] def massBilinearForm (L : ℝ) (ρA u w : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ρA x * u x * w x

/-- Definitional unfolding of `massBilinearForm`. -/
theorem massBilinearForm_def (L : ℝ) (ρA u w : ℝ → ℝ) :
    massBilinearForm L ρA u w = ∫ x in (0 : ℝ)..L, ρA x * u x * w x := rfl

/-- Continuous stiffness bilinear form `∫_0^L T(x) u'(x) w'(x) dx`. -/
@[expose] def stiffnessBilinearForm (L : ℝ) (T u' w' : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, T x * u' x * w' x

/-- Definitional unfolding of `stiffnessBilinearForm`. -/
theorem stiffnessBilinearForm_def (L : ℝ) (T u' w' : ℝ → ℝ) :
    stiffnessBilinearForm L T u' w' = ∫ x in (0 : ℝ)..L, T x * u' x * w' x := rfl

/-- Continuous damping bilinear form `∫_0^L c₀(x) u(x) w(x) dx + ∑_k v_k u(p_k) w(p_k)`. -/
@[expose] def dampingBilinearForm {r : ℕ} (L : ℝ) (c₀ : ℝ → ℝ) (p v : Fin r → ℝ)
    (u w : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, c₀ x * u x * w x) + ∑ k : Fin r, v k * u (p k) * w (p k)

/-- Definitional unfolding of `dampingBilinearForm`. -/
theorem dampingBilinearForm_def {r : ℕ} (L : ℝ) (c₀ : ℝ → ℝ) (p v : Fin r → ℝ) (u w : ℝ → ℝ) :
    dampingBilinearForm L c₀ p v u w =
      (∫ x in (0 : ℝ)..L, c₀ x * u x * w x) + ∑ k : Fin r, v k * u (p k) * w (p k) := rfl

/-! ### P1 Finite Element Mesh and Hat Basis Functions -/

/-- A strictly increasing finite element mesh `0 = x_0 < x_1 < ... < x_N = L` on `[0, L]`. -/
structure IsValidMesh (L : ℝ) (N : ℕ) (x : Fin (N + 1) → ℝ) : Prop where
  /-- Left endpoint condition `x_0 = 0`. -/
  left_eq : x 0 = 0
  /-- Right endpoint condition `x_N = L`. -/
  right_eq : x (Fin.last N) = L
  /-- Strict monotonicity of mesh nodes. -/
  strictMono : StrictMono x

/-- Left mesh node `x_i` of interior node `i : Fin n` (corresponding to global index `i + 1`). -/
@[expose] def leftNode {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) : ℝ :=
  x ⟨i.1, by omega⟩

/-- Center mesh node `x_{i+1}` of interior node `i : Fin n`. -/
@[expose] def centerNode {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) : ℝ :=
  x ⟨i.1 + 1, by omega⟩

/-- Right mesh node `x_{i+2}` of interior node `i : Fin n`. -/
@[expose] def rightNode {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) : ℝ :=
  x ⟨i.1 + 2, by omega⟩

private lemma leftNode_lt_centerNode {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    leftNode x i < centerNode x i :=
  hx.strictMono (Fin.mk_lt_mk.mpr (by omega))

private lemma centerNode_lt_rightNode {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    centerNode x i < rightNode x i :=
  hx.strictMono (Fin.mk_lt_mk.mpr (by omega))

private lemma zero_le_leftNode {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    0 ≤ leftNode x i := by
  rw [← hx.left_eq]
  exact hx.strictMono.monotone (Fin.zero_le _)

private lemma zero_lt_centerNode {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    0 < centerNode x i :=
  (zero_le_leftNode hx i).trans_lt (leftNode_lt_centerNode hx i)

private lemma rightNode_le_length {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    rightNode x i ≤ L := by
  rw [← hx.right_eq]
  exact hx.strictMono.monotone (Fin.le_last _)

private lemma centerNode_lt_length {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    centerNode x i < L :=
  (centerNode_lt_rightNode hx i).trans_le (rightNode_le_length hx i)

/-- Uniform mesh node `x_k = k * (L / N)` on `[0, L]`. -/
@[expose] def uniformMeshNode (L : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k.1 : ℝ) * (L / (N : ℝ))

/-- Definitional unfolding of `uniformMeshNode`. -/
theorem uniformMeshNode_def (L : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformMeshNode L N k = (k.1 : ℝ) * (L / (N : ℝ)) := rfl

/-- Uniform mesh nodes form a valid strictly increasing mesh for `L > 0` and `N > 0`. -/
theorem isValidMesh_uniformMeshNode {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    IsValidMesh L N (uniformMeshNode L N) where
  left_eq := by simp [uniformMeshNode]
  right_eq := by
    simp only [uniformMeshNode, Fin.val_last]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0]
  strictMono := fun a b hab ↦ by
    simp only [uniformMeshNode]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (div_pos hL (Nat.cast_pos.mpr hN))

/-- Global linear (`P1`) hat basis function `φ_{i+1}` for interior node `i : Fin n`
(`N = n + 1`). -/
@[expose] def hatFun {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) (p : ℝ) : ℝ :=
  if leftNode x i ≤ p ∧ p ≤ centerNode x i then
    (p - leftNode x i) / (centerNode x i - leftNode x i)
  else if centerNode x i < p ∧ p ≤ rightNode x i then
    (rightNode x i - p) / (rightNode x i - centerNode x i)
  else
    0

/-- Definitional unfolding of `hatFun`. -/
theorem hatFun_def {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) (p : ℝ) :
    hatFun x i p =
      if leftNode x i ≤ p ∧ p ≤ centerNode x i then
        (p - leftNode x i) / (centerNode x i - leftNode x i)
      else if centerNode x i < p ∧ p ≤ rightNode x i then
        (rightNode x i - p) / (rightNode x i - centerNode x i)
      else 0 := rfl

/-- `hatFun x i` vanishes to the left of `x_i`. -/
theorem hatFun_eq_zero_of_le_left {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) {p : ℝ} (hp : p ≤ leftNode x i) :
    hatFun x i p = 0 := by
  have hlc := leftNode_lt_centerNode hx i
  rcases lt_or_eq_of_le hp with hlt | rfl
  · simp [hatFun, not_le.mpr hlt, not_lt.mpr (hlt.trans hlc).le]
  · simp [hatFun, hlc.le]

/-- `hatFun x i` vanishes to the right of `x_{i+2}`. -/
theorem hatFun_eq_zero_of_right_le {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) {p : ℝ} (hp : rightNode x i ≤ p) :
    hatFun x i p = 0 := by
  have hcr := centerNode_lt_rightNode hx i
  rcases lt_or_eq_of_le hp with hlt | rfl
  · simp [hatFun, not_le.mpr (hcr.trans hlt), not_le.mpr hlt]
  · simp [hatFun, not_le.mpr hcr, hcr]

/-- `hatFun x i` vanishes at the left boundary `x = 0`. -/
theorem hatFun_zero_left {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    hatFun x i 0 = 0 :=
  hatFun_eq_zero_of_le_left hx i (zero_le_leftNode hx i)

/-- `hatFun x i` vanishes at the right boundary `x = L`. -/
@[simp]
theorem hatFun_zero_right {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    hatFun x i L = 0 :=
  hatFun_eq_zero_of_right_le hx i (rightNode_le_length hx i)

/-- `hatFun x i` equals `1` at its own interior node `x_{i+1}`. -/
theorem hatFun_centerNode {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    hatFun x i (centerNode x i) = 1 := by
  have hlc := leftNode_lt_centerNode hx i
  simp [hatFun, hlc.le, (sub_pos.mpr hlc).ne']

/-- Interior-node Kronecker delta `φ_{i+1}(x_{j+1}) = δ_{ij}`. -/
theorem hatFun_node {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i j : Fin n) :
    hatFun x i (centerNode x j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact hatFun_centerNode hx i
  · have hi := i.2
    have hj := j.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · apply hatFun_eq_zero_of_right_le hx i
      exact hx.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    · apply hatFun_eq_zero_of_le_left hx i
      exact hx.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))

/-- Nonnegativity `0 ≤ φ_{i+1}(p)` for all `p : ℝ`. -/
theorem hatFun_nonneg {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) (p : ℝ) :
    0 ≤ hatFun x i p := by
  have hlc := leftNode_lt_centerNode hx i
  have hcr := centerNode_lt_rightNode hx i
  simp only [hatFun]
  split_ifs with h1 h2
  · exact div_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr hlc.le)
  · exact div_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr hcr.le)
  · exact le_rfl

/-- Upper bound `φ_{i+1}(p) ≤ 1` for all `p : ℝ`. -/
theorem hatFun_le_one {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) (p : ℝ) :
    hatFun x i p ≤ 1 := by
  have hlc := leftNode_lt_centerNode hx i
  have hcr := centerNode_lt_rightNode hx i
  simp only [hatFun]
  split_ifs with h1 h2
  · rw [div_le_one (sub_pos.mpr hlc)]; linarith [h1.2]
  · rw [div_le_one (sub_pos.mpr hcr)]; linarith [h2.1]
  · exact zero_le_one

/-- Global continuity of each hat basis function `φ_{i+1}` on `ℝ`. -/
theorem hatFun_continuous {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    Continuous (hatFun x i) := by
  have hlc := leftNode_lt_centerNode hx i
  have hcr := centerNode_lt_rightNode hx i
  let fL : ℝ → ℝ := fun p ↦ (p - leftNode x i) / (centerNode x i - leftNode x i)
  let fR : ℝ → ℝ := fun p ↦ (rightNode x i - p) / (rightNode x i - centerNode x i)
  have hfL_cont : Continuous fL := (continuous_id.sub continuous_const).div_const _
  have hfR_cont : Continuous fR := (continuous_const.sub continuous_id).div_const _
  have h_eq_piece : hatFun x i = fun p ↦
      if p ≤ centerNode x i then max 0 (fL p) else max 0 (fR p) := by
    ext p
    by_cases hpc : p ≤ centerNode x i
    · simp only [hpc, ↓reduceIte]
      by_cases hpl : leftNode x i ≤ p
      · have h1 : leftNode x i ≤ p ∧ p ≤ centerNode x i := ⟨hpl, hpc⟩
        simp only [hatFun, fL, h1, and_self, ↓reduceIte]
        exact (max_eq_right (div_nonneg (sub_nonneg.mpr hpl) (sub_nonneg.mpr hlc.le))).symm
      · have hlt : p < leftNode x i := lt_of_not_ge hpl
        rw [hatFun_eq_zero_of_le_left hx i hlt.le]
        exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
          (sub_nonneg.mpr hlc.le))).symm
    · simp only [hpc, ↓reduceIte]
      have hgt_c : centerNode x i < p := lt_of_not_ge hpc
      by_cases hpr : p ≤ rightNode x i
      · have h1 : ¬ (leftNode x i ≤ p ∧ p ≤ centerNode x i) := fun h ↦ hpc h.2
        have h2 : centerNode x i < p ∧ p ≤ rightNode x i := ⟨hgt_c, hpr⟩
        simp only [hatFun, fR, h1, ↓reduceIte, h2, and_self]
        exact (max_eq_right (div_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hcr.le))).symm
      · have hgt_r : rightNode x i < p := lt_of_not_ge hpr
        rw [hatFun_eq_zero_of_right_le hx i hgt_r.le]
        exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt_r.le)
          (sub_nonneg.mpr hcr.le))).symm
  rw [h_eq_piece]
  refine Continuous.if_le (continuous_const.max hfL_cont) (continuous_const.max hfR_cont)
    continuous_id continuous_const fun p hp ↦ ?_
  subst hp
  have h1 : fL (centerNode x i) = 1 := div_self (sub_pos.mpr hlc).ne'
  have h2 : fR (centerNode x i) = 1 := div_self (sub_pos.mpr hcr).ne'
  simp [h1, h2]

/-- On a uniform mesh `x_k = k * (L / (n + 1))`, `hatFun` agrees on `[0, L]` with
`FiniteElement.p1HatFun`. -/
theorem hatFun_eq_p1HatFun_uniform {L : ℝ} (hL : 0 < L) (n : ℕ) (i : Fin n) (p : Icc (0 : ℝ) L) :
    hatFun (uniformMeshNode L (n + 1)) i p.1 =
      FiniteElement.p1HatFun 0 L hL (n + 1) (Nat.succ_pos n) ⟨i.1 + 1, by omega⟩ p := by
  have hh : 0 < FiniteElement.p1Step 0 L (n + 1) := FiniteElement.p1Step_pos hL (Nat.succ_pos n)
  have hstep : FiniteElement.p1Step 0 L (n + 1) = L / ((n + 1 : ℕ) : ℝ) := by
    simp [FiniteElement.p1Step_def]
  have hleft : leftNode (uniformMeshNode L (n + 1)) i =
      centerNode (uniformMeshNode L (n + 1)) i - FiniteElement.p1Step 0 L (n + 1) := by
    simp only [leftNode, centerNode, uniformMeshNode, hstep, Nat.cast_add, Nat.cast_one]
    ring
  have hright : rightNode (uniformMeshNode L (n + 1)) i =
      centerNode (uniformMeshNode L (n + 1)) i + FiniteElement.p1Step 0 L (n + 1) := by
    simp only [rightNode, centerNode, uniformMeshNode, hstep, Nat.cast_add, Nat.cast_one]
    ring
  have hnode : (FiniteElement.p1Node 0 L hL (n + 1) (Nat.succ_pos n) ⟨i.1 + 1, by omega⟩ : ℝ) =
      centerNode (uniformMeshNode L (n + 1)) i := by
    simp [FiniteElement.coe_p1Node, centerNode, uniformMeshNode]
  rw [FiniteElement.p1HatFun_apply, hnode, hatFun_def, hleft, hright]
  set c := centerNode (uniformMeshNode L (n + 1)) i
  set h := FiniteElement.p1Step 0 L (n + 1)
  have hsub1 : c - (c - h) = h := by ring
  have hsub2 : c + h - c = h := by ring
  rw [hsub1, hsub2]
  split_ifs with h1 h2
  · have habs : |p.1 - c| = c - p.1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr h1.2)]; ring
    rw [habs, max_eq_right]
    · field_simp [hh.ne']; ring
    · rw [sub_nonneg, div_le_one hh]; linarith [h1.1]
  · have habs : |p.1 - c| = p.1 - c := abs_of_pos (sub_pos.mpr h2.1)
    rw [habs, max_eq_right]
    · field_simp [hh.ne']; ring
    · rw [sub_nonneg, div_le_one hh]; linarith [h2.2]
  · rw [eq_comm]
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr (by
      rcases lt_or_ge p.1 (c - h) with hlt | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · have hgt : c + h < p.1 :=
          not_le.mp fun hle ↦ h2 ⟨not_le.mp fun hle2 ↦ h1 ⟨hge, hle2⟩, hle⟩
        rw [abs_of_pos (by linarith)]; linarith)))

/-! ### Piecewise Spatial Derivative of Hat Functions (Remark 1) -/

/-- Piecewise constant spatial derivative `φ'_{i+1}(p)` on open mesh intervals (`Remark 1`). -/
@[expose] def hatFunDeriv {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) (p : ℝ) : ℝ :=
  if leftNode x i < p ∧ p < centerNode x i then
    1 / (centerNode x i - leftNode x i)
  else if centerNode x i < p ∧ p < rightNode x i then
    - (1 / (rightNode x i - centerNode x i))
  else
    0

/-- Definitional unfolding of `hatFunDeriv`. -/
theorem hatFunDeriv_def {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) (p : ℝ) :
    hatFunDeriv x i p =
      if leftNode x i < p ∧ p < centerNode x i then
        1 / (centerNode x i - leftNode x i)
      else if centerNode x i < p ∧ p < rightNode x i then
        - (1 / (rightNode x i - centerNode x i))
      else 0 := rfl

/-- On `(x_i, x_{i+1})`, `hatFun x i` is differentiable with derivative `1 / (x_{i+1} - x_i)`. -/
theorem hasDerivAt_hatFun_left {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) {p : ℝ}
    (hp1 : leftNode x i < p) (hp2 : p < centerNode x i) :
    HasDerivAt (hatFun x i) (hatFunDeriv x i p) p := by
  have hval : hatFunDeriv x i p = 1 / (centerNode x i - leftNode x i) := by
    simp [hatFunDeriv, hp1, hp2]
  rw [hval]
  have hev : hatFun x i =ᶠ[nhds p] fun q ↦
      (q - leftNode x i) * (centerNode x i - leftNode x i)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hp1 hp2] with q hq
    simp [hatFun, hq.1.le, hq.2.le, div_eq_mul_inv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa [one_div] using ((hasDerivAt_id p).sub_const (leftNode x i)).mul_const
    (centerNode x i - leftNode x i)⁻¹

/-- On `(x_{i+1}, x_{i+2})`, `hatFun x i` is differentiable with derivative
`- 1 / (x_{i+2} - x_{i+1})`. -/
theorem hasDerivAt_hatFun_right {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) {p : ℝ}
    (hp1 : centerNode x i < p) (hp2 : p < rightNode x i) :
    HasDerivAt (hatFun x i) (hatFunDeriv x i p) p := by
  have hval : hatFunDeriv x i p = - (1 / (rightNode x i - centerNode x i)) := by
    simp [hatFunDeriv, not_lt.mpr hp1.le, hp1, hp2]
  rw [hval]
  have hev : hatFun x i =ᶠ[nhds p] fun q ↦
      (rightNode x i - q) * (rightNode x i - centerNode x i)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hp1 hp2] with q hq
    simp [hatFun, hq.1, hq.2.le, div_eq_mul_inv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd := ((hasDerivAt_const p (rightNode x i)).sub (hasDerivAt_id p)).mul_const
    (rightNode x i - centerNode x i)⁻¹
  simpa [sub_mul, div_eq_mul_inv, neg_div] using hd

/-- Outside `[x_i, x_{i+2}]`, `hatFun x i` has derivative `0`. -/
theorem hasDerivAt_hatFun_outside {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) {p : ℝ}
    (hp : p < leftNode x i ∨ rightNode x i < p) :
    HasDerivAt (hatFun x i) (hatFunDeriv x i p) p := by
  have hlc := leftNode_lt_centerNode hx i
  have hcr := centerNode_lt_rightNode hx i
  rcases hp with hlt | hgt
  · have hval : hatFunDeriv x i p = 0 := by
      simp [hatFunDeriv, not_lt.mpr hlt.le, not_lt.mpr (hlt.trans hlc).le]
    rw [hval]
    have hev : hatFun x i =ᶠ[nhds p] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with q hq
      exact hatFun_eq_zero_of_le_left hx i hq.le
    exact (hasDerivAt_const p 0).congr_of_eventuallyEq hev
  · have hval : hatFunDeriv x i p = 0 := by
      simp [hatFunDeriv, not_lt.mpr (hcr.trans hgt).le, not_lt.mpr hgt.le]
    rw [hval]
    have hev : hatFun x i =ᶠ[nhds p] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with q hq
      exact hatFun_eq_zero_of_right_le hx i hq.le
    exact (hasDerivAt_const p 0).congr_of_eventuallyEq hev

/-- At its interior mesh node `x_{i+1}`, `hatFun x i` is not differentiable (left and right slopes
have opposite signs). -/
theorem not_differentiableAt_hatFun_node {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (i : Fin n) :
    ¬ DifferentiableAt ℝ (hatFun x i) (centerNode x i) := by
  intro hdiff
  have hlc := leftNode_lt_centerNode hx i
  have hcr := centerNode_lt_rightNode hx i
  have hL : HasDerivWithinAt (hatFun x i) (1 / (centerNode x i - leftNode x i))
      (Iic (centerNode x i)) (centerNode x i) := by
    have hev : hatFun x i =ᶠ[nhdsWithin (centerNode x i) (Iic (centerNode x i))] fun q ↦
        (q - leftNode x i) * (centerNode x i - leftNode x i)⁻¹ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlc), self_mem_nhdsWithin] with q hq1 hq2
      simp [hatFun, hq1.le, not_lt.mpr hq2, div_eq_mul_inv]
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev
      (by simp [hatFun, hlc.le, (sub_pos.mpr hlc).ne'])
    simpa [one_div] using (((hasDerivAt_id (centerNode x i)).sub_const
      (leftNode x i)).mul_const (centerNode x i - leftNode x i)⁻¹).hasDerivWithinAt
  have hR : HasDerivWithinAt (hatFun x i) (- (1 / (rightNode x i - centerNode x i)))
      (Ici (centerNode x i)) (centerNode x i) := by
    have hev : hatFun x i =ᶠ[nhdsWithin (centerNode x i) (Ici (centerNode x i))] fun q ↦
        (rightNode x i - q) * (rightNode x i - centerNode x i)⁻¹ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hcr), self_mem_nhdsWithin] with q hq1 hq2
      rcases eq_or_lt_of_le hq2 with rfl | hgt
      · simp only [hatFun, hlc.le, le_rfl, and_self, ↓reduceIte]
        exact (div_self (sub_pos.mpr hlc).ne').trans
          (mul_inv_cancel₀ (sub_pos.mpr hcr).ne').symm
      · simp [hatFun, hgt, hq1.le, div_eq_mul_inv]
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_ hev ?_
    · have hdR := (((hasDerivAt_const (centerNode x i) (rightNode x i)).sub
        (hasDerivAt_id (centerNode x i))).mul_const
        (rightNode x i - centerNode x i)⁻¹).hasDerivWithinAt (s := Ici (centerNode x i))
      simpa [sub_mul, div_eq_mul_inv, neg_div] using hdR
    · simp only [hatFun, hlc.le, le_rfl, and_self, ↓reduceIte]
      exact (div_self (sub_pos.mpr hlc).ne').trans
        (mul_inv_cancel₀ (sub_pos.mpr hcr).ne').symm
  have eqL := (uniqueDiffWithinAt_Iic (centerNode x i)).eq hL hdiff.hasDerivAt.hasDerivWithinAt
  have eqR := (uniqueDiffWithinAt_Ici (centerNode x i)).eq hR hdiff.hasDerivAt.hasDerivWithinAt
  have hval := congrArg (fun f ↦ f (1 : ℝ)) (eqL.trans eqR.symm)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hval
  have hpos : 0 < 1 / (centerNode x i - leftNode x i) := one_div_pos.mpr (sub_pos.mpr hlc)
  have hneg : - (1 / (rightNode x i - centerNode x i)) < 0 :=
    neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hcr))
  linarith

/-! ### Local Element Matrices and Global Assembled System Matrices -/

/-- Local elementary mass matrix `(ρ A h / 6) * [[2, 1], [1, 2]]` for constant `ρ A`
and step `h`. -/
@[expose] def localElemMassMatrix (ρA h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((ρA * h) / 6) • !![2, 1; 1, 2]

/-- Entry formula for `localElemMassMatrix` from integration of barycentric shape functions. -/
theorem localElemMassMatrix_eq_integral (ρA h : ℝ) (i j : Fin 2) :
    localElemMassMatrix ρA h i j =
      ρA * h * ∫ ξ in (0 : ℝ)..1,
        (if i = 0 then 1 - ξ else ξ) * (if j = 0 then 1 - ξ else ξ) := by
  have hint00 : (∫ ξ in (0 : ℝ)..1, (1 - ξ) * (1 - ξ)) = 1 / 3 := by
    have hfun : (fun ξ : ℝ ↦ (1 - ξ) * (1 - ξ)) = fun ξ ↦ 1 - 2 * ξ + ξ ^ 2 := by ext ξ; ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ 2 * ξ) volume 0 1 :=
      intervalIntegrable_id.const_mul 2
    have hi3 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  have hint01 : (∫ ξ in (0 : ℝ)..1, (1 - ξ) * ξ) = 1 / 6 := by
    have hfun : (fun ξ : ℝ ↦ (1 - ξ) * ξ) = fun ξ ↦ ξ - ξ ^ 2 := by ext ξ; ring
    have hi3 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_id hi3, integral_id, integral_pow]
    norm_num
  have hint11 : (∫ ξ in (0 : ℝ)..1, ξ * ξ) = 1 / 3 := by
    have hfun : (fun ξ : ℝ ↦ ξ * ξ) = fun ξ ↦ ξ ^ 2 := by ext ξ; ring
    rw [hfun, integral_pow]
    norm_num
  have hcomm : (∫ ξ in (0 : ℝ)..1, ξ * (1 - ξ)) = ∫ ξ in (0 : ℝ)..1, (1 - ξ) * ξ :=
    intervalIntegral.integral_congr fun ξ _ ↦ by ring
  fin_cases i <;> fin_cases j
  · suffices h : ((ρA * h) / 6) * 2 = ρA * h * ∫ ξ in (0 : ℝ)..1, (1 - ξ) * (1 - ξ) by
      simpa [localElemMassMatrix] using h
    rw [hint00]; ring
  · suffices h : ((ρA * h) / 6) * 1 = ρA * h * ∫ ξ in (0 : ℝ)..1, (1 - ξ) * ξ by
      simpa [localElemMassMatrix] using h
    rw [hint01]; ring
  · suffices h : ((ρA * h) / 6) * 1 = ρA * h * ∫ ξ in (0 : ℝ)..1, ξ * (1 - ξ) by
      simpa [localElemMassMatrix] using h
    rw [hcomm, hint01]; ring
  · suffices h : ((ρA * h) / 6) * 2 = ρA * h * ∫ ξ in (0 : ℝ)..1, ξ * ξ by
      simpa [localElemMassMatrix] using h
    rw [hint11]; ring

/-- Local elementary stiffness matrix `(T / h) * [[1, -1], [-1, 1]]` for constant `T`
and step `h`. -/
@[expose] def localElemStiffnessMatrix (T h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (T / h) • !![1, -1; -1, 1]

/-- Entry formula for `localElemStiffnessMatrix` from integration of barycentric shape function
derivatives. -/
theorem localElemStiffnessMatrix_eq_integral (T h : ℝ) (i j : Fin 2) :
    localElemStiffnessMatrix T h i j =
      (T / h) * ∫ _ξ in (0 : ℝ)..1,
        (if i = 0 then (-1 : ℝ) else 1) * (if j = 0 then (-1 : ℝ) else 1) := by
  fin_cases i <;> fin_cases j <;>
    simp [localElemStiffnessMatrix, intervalIntegral.integral_const]

/-- Global assembled mass matrix `M_{ij} = ∫_0^L (ρ A)(x) φ_i(x) φ_j(x) dx`. -/
@[expose] def assembledMassMatrix {n : ℕ} (L : ℝ) (ρA : ℝ → ℝ) (x : Fin (n + 2) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ massBilinearForm L ρA (hatFun x i) (hatFun x j)

/-- Entrywise formula for `assembledMassMatrix`. -/
@[simp]
theorem assembledMassMatrix_apply {n : ℕ} (L : ℝ) (ρA : ℝ → ℝ) (x : Fin (n + 2) → ℝ)
    (i j : Fin n) :
    assembledMassMatrix L ρA x i j = ∫ t in (0 : ℝ)..L, ρA t * hatFun x i t * hatFun x j t := rfl

/-- Symmetry of the global assembled mass matrix. -/
theorem isSymm_assembledMassMatrix {n : ℕ} (L : ℝ) (ρA : ℝ → ℝ) (x : Fin (n + 2) → ℝ) :
    (assembledMassMatrix L ρA x).IsSymm := by
  ext i j
  simp only [transpose_apply, assembledMassMatrix_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Global assembled stiffness matrix `K_{ij} = ∫_0^L T(x) φ'_i(x) φ'_j(x) dx`. -/
@[expose] def assembledStiffnessMatrix {n : ℕ} (L : ℝ) (T : ℝ → ℝ) (x : Fin (n + 2) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ stiffnessBilinearForm L T (hatFunDeriv x i) (hatFunDeriv x j)

/-- Entrywise formula for `assembledStiffnessMatrix`. -/
@[simp]
theorem assembledStiffnessMatrix_apply {n : ℕ} (L : ℝ) (T : ℝ → ℝ) (x : Fin (n + 2) → ℝ)
    (i j : Fin n) :
    assembledStiffnessMatrix L T x i j =
      ∫ t in (0 : ℝ)..L, T t * hatFunDeriv x i t * hatFunDeriv x j t := rfl

/-- Symmetry of the global assembled stiffness matrix. -/
theorem isSymm_assembledStiffnessMatrix {n : ℕ} (L : ℝ) (T : ℝ → ℝ) (x : Fin (n + 2) → ℝ) :
    (assembledStiffnessMatrix L T x).IsSymm := by
  ext i j
  simp only [transpose_apply, assembledStiffnessMatrix_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have hfun : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by ext t; simp
      rw [hfun]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Quadratic form of `assembledMassMatrix` equals `∫_0^L (ρ A)(t) (∑_i w_i φ_i(t))^2 dt`. -/
theorem dotProduct_assembledMassMatrix_mulVec {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {ρA : ℝ → ℝ} (hρA : ContinuousOn ρA (Icc 0 L)) {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (w : Fin n → ℝ) :
    dotProduct w (assembledMassMatrix L ρA x *ᵥ w) =
      ∫ t in (0 : ℝ)..L, ρA t * (∑ i : Fin n, w i * hatFun x i t) ^ 2 := by
  have hint : ∀ i j : Fin n,
      IntervalIntegrable (fun t ↦ w i * (ρA t * hatFun x i t * hatFun x j t * w j))
        volume 0 L := by
    intro i j
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hL]
    exact continuousOn_const.mul (((hρA.mul (hatFun_continuous hx i).continuousOn).mul
      (hatFun_continuous hx j).continuousOn).mul continuousOn_const)
  have hint_sum : ∀ i : Fin n,
      IntervalIntegrable (fun t ↦ ∑ j : Fin n, w i * (ρA t * hatFun x i t * hatFun x j t * w j))
        volume 0 L := by
    intro i
    have hfun : (fun t ↦ ∑ j : Fin n, w i * (ρA t * hatFun x i t * hatFun x j t * w j)) =
        ∑ j : Fin n, fun t ↦ w i * (ρA t * hatFun x i t * hatFun x j t * w j) := by
      ext t; simp
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  simp only [dotProduct, mulVec, assembledMassMatrix_apply]
  have hswap : (∑ i : Fin n, w i * ∑ j : Fin n,
      (∫ t in (0 : ℝ)..L, ρA t * hatFun x i t * hatFun x j t) * w j) =
      ∫ t in (0 : ℝ)..L, ∑ i : Fin n, ∑ j : Fin n,
        w i * (ρA t * hatFun x i t * hatFun x j t * w j) := by
    rw [intervalIntegral_finset_sum Finset.univ
      (fun i t ↦ ∑ j : Fin n, w i * (ρA t * hatFun x i t * hatFun x j t * w j)) 0 L
      fun i _ ↦ hint_sum i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ
      (fun j t ↦ w i * (ρA t * hatFun x i t * hatFun x j t * w j)) 0 L
      fun j _ ↦ hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  rw [hswap]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive definiteness of `assembledMassMatrix` under uniform positivity of `ρ A`. -/
theorem posDef_assembledMassMatrix {n : ℕ} {L : ℝ} (hL : 0 < L)
    {ρA : ℝ → ℝ} (hρA_cont : ContinuousOn ρA (Icc 0 L))
    (hρA_pos : HasUniformPositivity L ρA) {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) :
    (assembledMassMatrix L ρA x).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : (assembledMassMatrix L ρA x).IsHermitian := isSymm_assembledMassMatrix L ρA x
  refine ⟨hsymm, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_assembledMassMatrix_mulVec hL.le hρA_cont hx w]
  obtain ⟨α, hα, hα_le⟩ := hρA_pos
  have hw0 : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  obtain ⟨i₀, hi₀⟩ := hw0
  let u : ℝ → ℝ := fun t ↦ ∑ i : Fin n, w i * hatFun x i t
  let g : ℝ → ℝ := fun t ↦ ρA t * (u t) ^ 2
  have hu_cont : Continuous u := by
    have hterm : ∀ i : Fin n, Continuous fun t ↦ w i * hatFun x i t := fun i ↦
      continuous_const.mul (hatFun_continuous hx i)
    unfold u
    fun_prop
  have hg_contOn : ContinuousOn g (Icc 0 L) :=
    hρA_cont.mul (hu_cont.continuousOn.pow 2)
  have hg_nonneg : ∀ t ∈ Icc (0 : ℝ) L, 0 ≤ g t := fun t ht ↦
    mul_nonneg (le_trans hα.le (hα_le t ht)) (sq_nonneg _)
  let p₀ : ℝ := centerNode x i₀
  have hp₀_mem : p₀ ∈ Ioo (0 : ℝ) L := ⟨zero_lt_centerNode hx i₀, centerNode_lt_length hx i₀⟩
  have hu_p₀ : u p₀ = w i₀ := by
    simp only [u, p₀, hatFun_node hx]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; simp [hji]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hg_p₀ : 0 < g p₀ := by
    dsimp only [g]
    rw [hu_p₀]
    exact mul_pos (lt_of_lt_of_le hα (hα_le p₀ (Ioo_subset_Icc_self hp₀_mem)))
      (sq_pos_of_ne_zero hi₀)
  have hnhds : ∀ᶠ t in nhds p₀, g p₀ / 2 < g t :=
    (hg_contOn.continuousAt (Icc_mem_nhds hp₀_mem.1 hp₀_mem.2)).eventually
      (Ioi_mem_nhds (half_lt_self hg_p₀))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hnhds
  set η := min (δ / 2) (min p₀ (L - p₀))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (lt_min hp₀_mem.1 (sub_pos.mpr hp₀_mem.2))
  set a := p₀ - η
  set b := p₀ + η
  have ha0 : 0 ≤ a := by
    have : η ≤ p₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hbL : b ≤ L := by
    have : η ≤ L - p₀ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hab : a < b := by linarith
  have hsub_pos : ∀ t ∈ Icc a b, g p₀ / 2 ≤ g t := by
    intro t ht
    have hdist : dist t p₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hηδ : η ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    exact (hδ_ball hdist).le
  have hint_0a : IntervalIntegrable g volume 0 a :=
    (hg_contOn.mono (Icc_subset_Icc_right (hab.le.trans hbL))).intervalIntegrable_of_Icc ha0
  have hint_ab : IntervalIntegrable g volume a b :=
    (hg_contOn.mono (Icc_subset_Icc ha0 hbL)).intervalIntegrable_of_Icc hab.le
  have hint_bL : IntervalIntegrable g volume b L :=
    (hg_contOn.mono (Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable_of_Icc hbL
  have hsplit1 : (∫ t in (0 : ℝ)..L, g t) = (∫ t in (0 : ℝ)..b, g t) + ∫ t in b..L, g t :=
    (integral_add_adjacent_intervals (hint_0a.trans hint_ab) hint_bL).symm
  have hsplit2 : (∫ t in (0 : ℝ)..b, g t) = (∫ t in (0 : ℝ)..a, g t) + ∫ t in a..b, g t :=
    (integral_add_adjacent_intervals hint_0a hint_ab).symm
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, g t :=
    integral_nonneg ha0 fun t ht ↦ hg_nonneg t ⟨ht.1, ht.2.trans (hab.le.trans hbL)⟩
  have h2 : 0 ≤ ∫ t in b..L, g t :=
    integral_nonneg hbL fun t ht ↦ hg_nonneg t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have h3 : 0 < ∫ t in a..b, g t := by
    have hconst : (∫ _ in a..b, g p₀ / 2) ≤ ∫ t in a..b, g t :=
      integral_mono_on hab.le intervalIntegrable_const hint_ab hsub_pos
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (half_pos hg_p₀)) hconst
  linarith

private lemma measurable_hatFunDeriv {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) :
    Measurable (hatFunDeriv x i) := by
  have heq : hatFunDeriv x i =
      (Ioo (leftNode x i) (centerNode x i)).indicator
        (fun _ ↦ 1 / (centerNode x i - leftNode x i)) +
      (Ioo (centerNode x i) (rightNode x i)).indicator
        (fun _ ↦ -(1 / (rightNode x i - centerNode x i))) := by
    ext t
    by_cases h1 : leftNode x i < t ∧ t < centerNode x i
    · have h2 : ¬ (centerNode x i < t ∧ t < rightNode x i) := fun h ↦ not_lt.mpr h1.2.le h.1
      simp only [hatFunDeriv, Pi.add_apply,
        Set.indicator_of_mem (mem_Ioo.mpr h1),
        Set.indicator_of_notMem (mt mem_Ioo.mp h2), add_zero]
      split_ifs
      rfl
    · by_cases h2 : centerNode x i < t ∧ t < rightNode x i
      · simp only [hatFunDeriv, Pi.add_apply,
          Set.indicator_of_notMem (mt mem_Ioo.mp h1),
          Set.indicator_of_mem (mem_Ioo.mpr h2), zero_add]
        split_ifs
        rfl
      · simp only [hatFunDeriv, Pi.add_apply,
          Set.indicator_of_notMem (mt mem_Ioo.mp h1),
          Set.indicator_of_notMem (mt mem_Ioo.mp h2), add_zero]
        split_ifs
        rfl
  rw [heq]
  exact (measurable_const.indicator measurableSet_Ioo).add
    (measurable_const.indicator measurableSet_Ioo)

private lemma norm_hatFunDeriv_le {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) (t : ℝ) :
    ‖hatFunDeriv x i t‖ ≤
      |1 / (centerNode x i - leftNode x i)| + |1 / (rightNode x i - centerNode x i)| := by
  simp only [hatFunDeriv, Real.norm_eq_abs]
  split_ifs
  · linarith [abs_nonneg (1 / (rightNode x i - centerNode x i))]
  · rw [abs_neg]
    linarith [abs_nonneg (1 / (centerNode x i - leftNode x i))]
  · rw [abs_zero]
    positivity

private lemma intervalIntegrable_T_mul_meas_bounded {L : ℝ} (hL : 0 ≤ L)
    {T : ℝ → ℝ} (hT : ContinuousOn T (Icc 0 L)) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hf_bound : ∀ t, ‖f t‖ ≤ B) :
    IntervalIntegrable (fun t ↦ T t * f t) volume 0 L := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hL⟩)
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hf_bound 0)
  have haes : AEStronglyMeasurable (fun t ↦ T t * f t) (volume.restrict (uIoc 0 L)) := by
    have hT_aes : AEStronglyMeasurable T (volume.restrict (uIoc 0 L)) := by
      rw [uIoc_of_le hL]
      exact (hT.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact hT_aes.mul hf_meas.aestronglyMeasurable
  refine (intervalIntegrable_const (c := M * B)).mono_fun haes ?_
  rw [uIoc_of_le hL]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  dsimp only
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hM0, Real.norm_of_nonneg hB]
  exact mul_le_mul (hM t (Ioc_subset_Icc_self ht)) (hf_bound t) (norm_nonneg _) hM0

/-- Quadratic form of `assembledStiffnessMatrix` equals `∫_0^L T(t) (∑_i w_i φ'_i(t))^2 dt`. -/
theorem dotProduct_assembledStiffnessMatrix_mulVec {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {T : ℝ → ℝ} (hT : ContinuousOn T (Icc 0 L)) (x : Fin (n + 2) → ℝ) (w : Fin n → ℝ) :
    dotProduct w (assembledStiffnessMatrix L T x *ᵥ w) =
      ∫ t in (0 : ℝ)..L, T t * (∑ i : Fin n, w i * hatFunDeriv x i t) ^ 2 := by
  let C : Fin n → ℝ := fun k ↦
    |1 / (centerNode x k - leftNode x k)| + |1 / (rightNode x k - centerNode x k)|
  have hint : ∀ i j : Fin n,
      IntervalIntegrable (fun t ↦ w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j))
        volume 0 L := by
    intro i j
    have hrew : (fun t ↦ w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j)) =
        fun t ↦ T t * (w i * (hatFunDeriv x i t * hatFunDeriv x j t * w j)) := by
      ext t; ring
    rw [hrew]
    have hprod_meas :
        Measurable fun t ↦ w i * (hatFunDeriv x i t * hatFunDeriv x j t * w j) := by
      have h1 : Measurable fun t ↦ hatFunDeriv x i t * hatFunDeriv x j t :=
        (measurable_hatFunDeriv x i).mul (measurable_hatFunDeriv x j)
      have h2 : Measurable fun t ↦ hatFunDeriv x i t * hatFunDeriv x j t * w j :=
        h1.mul measurable_const
      exact measurable_const.mul h2
    refine intervalIntegrable_T_mul_meas_bounded hL hT hprod_meas
      (B := ‖w i‖ * (C i * C j * ‖w j‖)) fun t ↦ ?_
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_hatFunDeriv_le x i t) (norm_hatFunDeriv_le x j t)
          (norm_nonneg _) (by positivity))
        (norm_nonneg _))
      (norm_nonneg _)
  have hint_sum : ∀ i : Fin n,
      IntervalIntegrable
        (fun t ↦ ∑ j : Fin n, w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j))
        volume 0 L := by
    intro i
    have hfun :
        (fun t ↦ ∑ j : Fin n, w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j)) =
        ∑ j : Fin n, fun t ↦ w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j) := by
      ext t; simp
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  simp only [dotProduct, mulVec, assembledStiffnessMatrix_apply]
  have hswap : (∑ i : Fin n, w i * ∑ j : Fin n,
      (∫ t in (0 : ℝ)..L, T t * hatFunDeriv x i t * hatFunDeriv x j t) * w j) =
      ∫ t in (0 : ℝ)..L, ∑ i : Fin n, ∑ j : Fin n,
        w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j) := by
    rw [intervalIntegral_finset_sum Finset.univ
      (fun i t ↦ ∑ j : Fin n, w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j)) 0 L
      fun i _ ↦ hint_sum i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ
      (fun j t ↦ w i * (T t * hatFunDeriv x i t * hatFunDeriv x j t * w j)) 0 L
      fun j _ ↦ hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  rw [hswap]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive definiteness of `assembledStiffnessMatrix` under uniform positivity of tension `T`. -/
theorem posDef_assembledStiffnessMatrix {n : ℕ} {L : ℝ} (hL : 0 < L)
    {T : ℝ → ℝ} (hT_cont : ContinuousOn T (Icc 0 L))
    (hT_pos : HasUniformPositivity L T) {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) :
    (assembledStiffnessMatrix L T x).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : (assembledStiffnessMatrix L T x).IsHermitian := isSymm_assembledStiffnessMatrix L T x
  refine ⟨hsymm, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_assembledStiffnessMatrix_mulVec hL.le hT_cont x w]
  obtain ⟨α, hα, hα_le⟩ := hT_pos
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ w i ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw
    ext i
    have hi : i ∉ S := by simp [hempty]
    simpa [S] using hi
  let i₀ : Fin n := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hi₀ : w i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hmin : ∀ i : Fin n, i < i₀ → w i = 0 := by
    intro i hi
    by_contra hwi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
    exact not_lt.mpr (Finset.min'_le S i hiS) hi
  let C : Fin n → ℝ := fun k ↦
    |1 / (centerNode x k - leftNode x k)| + |1 / (rightNode x k - centerNode x k)|
  let f : ℝ → ℝ := fun t ↦ (∑ i : Fin n, w i * hatFunDeriv x i t) ^ 2
  let g : ℝ → ℝ := fun t ↦ T t * f t
  have hf_meas : Measurable f :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_hatFunDeriv x i)).pow_const 2
  have hf_bound : ∀ t : ℝ, ‖f t‖ ≤ (∑ i : Fin n, ‖w i‖ * C i) ^ 2 := by
    intro t
    rw [Real.norm_eq_abs, abs_pow]
    have hsum_le : |∑ i : Fin n, w i * hatFunDeriv x i t| ≤ ∑ i : Fin n, ‖w i‖ * C i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_hatFunDeriv_le x i t) (norm_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
  have hg_int : IntervalIntegrable g volume 0 L :=
    intervalIntegrable_T_mul_meas_bounded hL.le hT_cont hf_meas hf_bound
  have hg_nonneg : ∀ t ∈ Icc (0 : ℝ) L, 0 ≤ g t := fun t ht ↦
    mul_nonneg (le_trans hα.le (hα_le t ht)) (sq_nonneg _)
  let a : ℝ := leftNode x i₀
  let b : ℝ := centerNode x i₀
  have ha0 : 0 ≤ a := zero_le_leftNode hx i₀
  have hab : a < b := leftNode_lt_centerNode hx i₀
  have hbL : b ≤ L := (centerNode_lt_length hx i₀).le
  let c : ℝ := w i₀ / (b - a)
  have hc_ne : c ≠ 0 := div_ne_zero hi₀ (sub_pos.mpr hab).ne'
  have hsum_Ioo : ∀ t ∈ Ioo a b, (∑ i : Fin n, w i * hatFunDeriv x i t) = c := by
    intro t ht
    rw [Finset.sum_eq_single i₀]
    · have hderiv : hatFunDeriv x i₀ t = 1 / (b - a) := by
        simp [hatFunDeriv, a, b, ht.1, ht.2]
      dsimp only [c]
      rw [hderiv]
      ring
    · intro i _ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rw [hmin i (Fin.mk_lt_mk.mpr hlt), zero_mul]
      · have hle_left : b ≤ leftNode x i :=
          hx.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have hderiv : hatFunDeriv x i t = 0 := by
          have ht_lt : t < leftNode x i := lt_of_lt_of_le ht.2 hle_left
          have ht_lt_c : t < centerNode x i := lt_trans ht_lt (leftNode_lt_centerNode hx i)
          simp [hatFunDeriv, not_lt.mpr ht_lt.le, not_lt.mpr ht_lt_c.le]
        rw [hderiv, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hint_0a : IntervalIntegrable g volume 0 a :=
    hg_int.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le hL.le]
      exact Icc_subset_Icc_right (hab.le.trans hbL))
  have hint_ab : IntervalIntegrable g volume a b :=
    hg_int.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le hL.le]
      exact Icc_subset_Icc ha0 hbL)
  have hint_bL : IntervalIntegrable g volume b L :=
    hg_int.mono_set (by
      rw [uIcc_of_le hbL, uIcc_of_le hL.le]
      exact Icc_subset_Icc_left (ha0.trans hab.le))
  have hsplit1 : (∫ t in (0 : ℝ)..L, g t) = (∫ t in (0 : ℝ)..b, g t) + ∫ t in b..L, g t :=
    (integral_add_adjacent_intervals (hint_0a.trans hint_ab) hint_bL).symm
  have hsplit2 : (∫ t in (0 : ℝ)..b, g t) = (∫ t in (0 : ℝ)..a, g t) + ∫ t in a..b, g t :=
    (integral_add_adjacent_intervals hint_0a hint_ab).symm
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, g t :=
    integral_nonneg ha0 fun t ht ↦ hg_nonneg t ⟨ht.1, ht.2.trans (hab.le.trans hbL)⟩
  have h2 : 0 ≤ ∫ t in b..L, g t :=
    integral_nonneg hbL fun t ht ↦ hg_nonneg t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have h3 : 0 < ∫ t in a..b, g t := by
    have hae : ∀ᵐ t ∂volume.restrict (uIoc a b), g t = T t * c ^ 2 := by
      rw [uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
      have hae_oo : ∀ᵐ t ∂volume, t ∈ Ioc a b → t ∈ Ioo a b := by
        have hne : ∀ᵐ t ∂volume, t ≠ b := by
          rw [ae_iff]
          simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
        filter_upwards [hne] with t ht hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      refine hae_oo.mono fun t ht hmem ↦ ?_
      dsimp only [g, f]
      rw [hsum_Ioo t (ht hmem)]
    have heq_ab : (∫ t in a..b, g t) = ∫ t in a..b, T t * c ^ 2 :=
      intervalIntegral.integral_congr_ae (by
        rw [ae_restrict_iff' measurableSet_uIoc] at hae
        exact hae)
    have hT_ab : ContinuousOn T (Icc a b) := hT_cont.mono (Icc_subset_Icc ha0 hbL)
    have hint_Tc : IntervalIntegrable (fun t ↦ T t * c ^ 2) volume a b :=
      (hT_ab.mul continuousOn_const).intervalIntegrable_of_Icc hab.le
    have hconst : (∫ _ in a..b, α * c ^ 2) ≤ ∫ t in a..b, T t * c ^ 2 :=
      integral_mono_on hab.le intervalIntegrable_const hint_Tc fun t ht ↦
        mul_le_mul_of_nonneg_right (hα_le t (Icc_subset_Icc ha0 hbL ht)) (sq_nonneg c)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    rw [heq_ab]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (mul_pos hα (sq_pos_of_ne_zero hc_ne))) hconst
  linarith

/-! ### Uniform-Mesh Tridiagonal Mass & Stiffness Matrices and Pointwise Damping -/

/-- Reduced uniform-mesh mass matrix
`M_red = (ρ A L) * poissonP1Mass n = (ρ A h / 6) * tridiag(1, 4, 1)`. -/
@[expose] def reducedUniformMassMatrix (ρA L : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (ρA * L) • Matrix.poissonP1Mass n

/-- Definitional unfolding of `reducedUniformMassMatrix`. -/
theorem reducedUniformMassMatrix_def (ρA L : ℝ) (n : ℕ) :
    reducedUniformMassMatrix ρA L n = (ρA * L) • Matrix.poissonP1Mass n := rfl

/-- Explicit tridiagonal scaling `M_red = ((ρ A * (L / (n + 1))) / 6) • massTridiag n`. -/
theorem reducedUniformMassMatrix_eq_smul_massTridiag (ρA L : ℝ) (n : ℕ) :
    reducedUniformMassMatrix ρA L n =
      ((ρA * (L / ((n + 1 : ℕ) : ℝ))) / 6) • Matrix.massTridiag n := by
  ext i j
  simp only [reducedUniformMassMatrix, Matrix.smul_apply, Matrix.poissonP1Mass_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn : (1 + (n : ℝ)) ≠ 0 := by positivity
  field_simp [hn]

/-- Symmetry of `reducedUniformMassMatrix`. -/
theorem isSymm_reducedUniformMassMatrix (ρA L : ℝ) (n : ℕ) :
    (reducedUniformMassMatrix ρA L n).IsSymm := by
  rw [reducedUniformMassMatrix_def]
  exact (Matrix.isSymm_poissonP1Mass n).smul _

/-- Positive definiteness of `reducedUniformMassMatrix` for `ρ A > 0` and `L > 0`. -/
theorem posDef_reducedUniformMassMatrix {ρA L : ℝ} (hρA : 0 < ρA) (hL : 0 < L) (n : ℕ) :
    (reducedUniformMassMatrix ρA L n).PosDef := by
  rw [reducedUniformMassMatrix_def]
  exact (Matrix.posDef_poissonP1Mass n).smul (mul_pos hρA hL)

/-- Reduced uniform-mesh stiffness matrix
`K_red = (T / L) * poissonP1Stiffness n = (T / h) * tridiag(-1, 2, -1)`. -/
@[expose] def reducedUniformStiffnessMatrix (T L : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (T / L) • Matrix.poissonP1Stiffness n

/-- Definitional unfolding of `reducedUniformStiffnessMatrix`. -/
theorem reducedUniformStiffnessMatrix_def (T L : ℝ) (n : ℕ) :
    reducedUniformStiffnessMatrix T L n = (T / L) • Matrix.poissonP1Stiffness n := rfl

/-- Explicit tridiagonal scaling `K_red = (T / (L / (n + 1))) • poissonTridiag n`. -/
theorem reducedUniformStiffnessMatrix_eq_smul_poissonTridiag {L : ℝ} (hL : L ≠ 0) (T : ℝ) (n : ℕ) :
    reducedUniformStiffnessMatrix T L n =
      (T / (L / ((n + 1 : ℕ) : ℝ))) • Matrix.poissonTridiag n := by
  ext i j
  simp only [reducedUniformStiffnessMatrix, Matrix.smul_apply, Matrix.poissonP1Stiffness_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hL]

/-- Symmetry of `reducedUniformStiffnessMatrix`. -/
theorem isSymm_reducedUniformStiffnessMatrix (T L : ℝ) (n : ℕ) :
    (reducedUniformStiffnessMatrix T L n).IsSymm := by
  rw [reducedUniformStiffnessMatrix_def]
  exact (Matrix.isSymm_poissonP1Stiffness n).smul _

/-- Positive definiteness of `reducedUniformStiffnessMatrix` for `T > 0` and `L > 0`. -/
theorem posDef_reducedUniformStiffnessMatrix {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (n : ℕ) :
    (reducedUniformStiffnessMatrix T L n).PosDef := by
  rw [reducedUniformStiffnessMatrix_def]
  exact (Matrix.posDef_poissonP1Stiffness n).smul (div_pos hT hL)

/-- Nodal evaluation vector `d̂(p) = [φ_1(p), ..., φ_n(p)]^T` of the `P1` hat basis at `p`. -/
@[expose] def modalHatVec {n : ℕ} (x : Fin (n + 2) → ℝ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ hatFun x i p

/-- Entrywise evaluation of `modalHatVec`. -/
@[simp]
theorem modalHatVec_apply {n : ℕ} (x : Fin (n + 2) → ℝ) (p : ℝ) (i : Fin n) :
    modalHatVec x p i = hatFun x i p := rfl

/-- Derivative vector `d̂'(p) = [φ'_1(p), ..., φ'_n(p)]^T` away from mesh nodes. -/
@[expose] def modalHatDerivVec {n : ℕ} (x : Fin (n + 2) → ℝ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ hatFunDeriv x i p

/-- Entrywise evaluation of `modalHatDerivVec`. -/
@[simp]
theorem modalHatDerivVec_apply {n : ℕ} (x : Fin (n + 2) → ℝ) (p : ℝ) (i : Fin n) :
    modalHatDerivVec x p i = hatFunDeriv x i p := rfl

/-- Total finite element damping matrix `D = D₀ + ∑_{k=1}^r v_k d̂(p_k) d̂(p_k)^T`. -/
@[expose] def totalDampingMatrix {n r : ℕ} (D₀ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  D₀ + ∑ k : Fin r, v k • vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k))

/-- Definitional unfolding of `totalDampingMatrix`. -/
theorem totalDampingMatrix_def {n r : ℕ} (D₀ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) :
    totalDampingMatrix D₀ x p v =
      D₀ + ∑ k : Fin r, v k • vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k)) := rfl

/-- Symmetry of `totalDampingMatrix` whenever internal damping `D₀` is symmetric. -/
theorem isSymm_totalDampingMatrix {n r : ℕ} {D₀ : Matrix (Fin n) (Fin n) ℝ} (hD₀ : D₀.IsSymm)
    (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) :
    (totalDampingMatrix D₀ x p v).IsSymm := by
  ext i j
  simp only [totalDampingMatrix, transpose_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [hD₀.apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mulVec_real {n : ℕ} (u v w : Fin n → ℝ) :
    vecMulVec u v *ᵥ w = dotProduct v w • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `totalDampingMatrix` when `D₀` is positive semidefinite and
all damper viscosities `v_k ≥ 0`. -/
theorem posSemidef_totalDampingMatrix {n r : ℕ} {D₀ : Matrix (Fin n) (Fin n) ℝ}
    (hD₀ : D₀.PosSemidef) (x : Fin (n + 2) → ℝ) (p : Fin r → ℝ) {v : Fin r → ℝ}
    (hv : ∀ k : Fin r, 0 ≤ v k) :
    (totalDampingMatrix D₀ x p v).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hsymm : (totalDampingMatrix D₀ x p v).IsHermitian :=
    isSymm_totalDampingMatrix hD₀.isHermitian x p v
  refine ⟨hsymm, fun w ↦ ?_⟩
  rw [star_trivial, totalDampingMatrix_def, add_mulVec, dotProduct_add]
  have h0 : 0 ≤ dotProduct w (D₀ *ᵥ w) := by
    simpa only [star_trivial] using hD₀.dotProduct_mulVec_nonneg w
  have hsum : 0 ≤ dotProduct w ((∑ k : Fin r, v k •
      vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k))) *ᵥ w) := by
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_real, dotProduct_smul,
      smul_eq_mul, dotProduct_comm, ← sq]
    exact mul_nonneg (hv k) (sq_nonneg _)
  linarith

/-- Positive definiteness of `totalDampingMatrix` when `D₀` is positive definite and `v_k ≥ 0`. -/
theorem posDef_totalDampingMatrix_of_posDef_internal {n r : ℕ} {D₀ : Matrix (Fin n) (Fin n) ℝ}
    (hD₀ : D₀.PosDef) (x : Fin (n + 2) → ℝ) (p : Fin r → ℝ) {v : Fin r → ℝ}
    (hv : ∀ k : Fin r, 0 ≤ v k) :
    (totalDampingMatrix D₀ x p v).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hsymm : (totalDampingMatrix D₀ x p v).IsHermitian :=
    isSymm_totalDampingMatrix hD₀.isHermitian x p v
  refine ⟨hsymm, fun w hw ↦ ?_⟩
  rw [star_trivial, totalDampingMatrix_def, add_mulVec, dotProduct_add]
  have h0 : 0 < dotProduct w (D₀ *ᵥ w) := by
    simpa only [star_trivial] using hD₀.dotProduct_mulVec_pos hw
  have hsum : 0 ≤ dotProduct w ((∑ k : Fin r, v k •
      vecMulVec (modalHatVec x (p k)) (modalHatVec x (p k))) *ᵥ w) := by
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_real, dotProduct_smul,
      smul_eq_mul, dotProduct_comm, ← sq]
    exact mul_nonneg (hv k) (sq_nonneg _)
  linarith

/-- Classical Rayleigh internal damping matrix `D₀ = α_D M + β_D K`. -/
@[expose] def rayleighDampingMatrix {n : ℕ} (αD βD : ℝ) (M K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  αD • M + βD • K

/-- Positive definiteness of Rayleigh internal damping when `M, K` are positive definite,
`α_D, β_D ≥ 0`, and `α_D + β_D > 0`. -/
theorem posDef_rayleighDampingMatrix {n : ℕ} {αD βD : ℝ} (hα : 0 ≤ αD) (hβ : 0 ≤ βD)
    (hsum : 0 < αD + βD) {M K : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    (rayleighDampingMatrix αD βD M K).PosDef := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hβ_pos : 0 < βD := by linarith
    simpa [rayleighDampingMatrix] using hK.smul hβ_pos
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simpa [rayleighDampingMatrix] using hM.smul hα_pos
    · exact (hM.smul hα_pos).add (hK.smul hβ_pos)

end Papers.arxiv_2606_17748

end
