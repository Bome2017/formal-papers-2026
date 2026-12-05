module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2603_26149.DomainDecomposition
public import Papers.arxiv_2603_26149.SubspaceDistance

/-!
# Cell-Centered TPFA Darcy Operators, 2D Mixed Configurations, and Subdomain Witnesses

Formalization under standard Lean axioms of cell-centered finite-volume Two-Point Flux
Approximation (TPFA) Darcy operators with harmonic interface averaging, the 2D Cartesian mixed
Dirichlet–Neumann configurations $\mathcal{C}_1$ and $\mathcal{C}_2$, and genuine overlapping Darcy
subdomain witnesses for the local coarse-space and projector properties in Yucheng Liu, Tak Shing
Au Yeung, Eric T. Chung, and Simon See, *"Graph-Based Meshfree Multi-scale Coarse Space
Approximation for Two-Level Schwarz Methods"* (`arXiv:2603.26149v1`).

## Main declarations

- **Harmonic interface averaging and graph TPFA Darcy operators**: `harmonicTransmissibility`,
  `harmonicTransmissibility_comm`, `harmonicTransmissibility_pos`, `harmonicTransmissibility_self`,
  `harmonicTransmissibility_mem_Icc`, `harmonicTransmissibility_le_two_mul_min`, `tpfaDarcyMatrix`,
  `isSymm_tpfaDarcyMatrix`, `tpfaDarcyMatrix_diag_excess`, `isSymmDiagDominant_tpfaDarcyMatrix`,
  `dotProduct_mulVec_tpfaDarcyMatrix`, `posDef_tpfaDarcyMatrix`,
  `correctedLocalMatrix_tpfaDarcyMatrix_eq`, `posDef_correctedLocalMatrix_tpfaDarcyMatrix`.
- **2D Cartesian grid TPFA Darcy discretizations ($\mathcal{C}_1$ and $\mathcal{C}_2$)**:
  `isGridNeighbor2D`, `tpfaTrans2D`, `tpfaDirichletWeight2DC1`, `tpfaDirichletWeight2DC2`,
  `tpfaDarcy2DC1`, `tpfaDarcy2DC2`, `isSymmDiagDominant_tpfaDarcy2DC1`,
  `isSymmDiagDominant_tpfaDarcy2DC2`, `posDef_tpfaDarcy2DC1`, `posDef_tpfaDarcy2DC2`,
  `submatrix_swap_tpfaDarcy2DC1_eq_tpfaDarcy2DC2`.
- **Genuine TPFA Darcy overlapping subdomain witnesses ($\delta = 1$)**: `darcyTPFAFin5`,
  `darcyPartFin5`, `posDef_darcyTPFAFin5`, `errata_darcySubdomain_weightedSubspaceDist_zero_ne`,
  `darcyContrastFin3`, `darcyContrastPartFin3`, `posDef_darcyContrastFin3`,
  `errata_darcySubdomain_euclidProj_fails_conddep`.

## Source correspondence

- `main.tex`, Sections 2.1 (lines 262–281) and 4.2 (lines 756–806):
  mixed Dirichlet–Neumann Darcy problem, TPFA velocity elimination (`tpfaDarcyMatrix`), harmonic
  interface averaging (`harmonicTransmissibility`), SPD property (`posDef_tpfaDarcyMatrix`), and 2D
  Cartesian configurations $\mathcal{C}_1$ (`tpfaDarcy2DC1`) and $\mathcal{C}_2$ (`tpfaDarcy2DC2`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2603_26149

/-! ### 1. Cell-Centered Finite-Volume TPFA Darcy Operators with Harmonic Averaging -/

section TPFADarcyOperators

/-- Harmonic interface transmissibility $2 \kappa_1 \kappa_2 / (\kappa_1 + \kappa_2)$ for positive
scalar cell permeabilities $\kappa_1, \kappa_2 > 0$, guarded by `0` outside the positive cone. -/
noncomputable def harmonicTransmissibility (κ₁ κ₂ : ℝ) : ℝ :=
  if 0 < κ₁ ∧ 0 < κ₂ then 2 * κ₁ * κ₂ / (κ₁ + κ₂) else 0
/-- Definitional expansion of `harmonicTransmissibility`. -/
theorem harmonicTransmissibility_def (κ₁ κ₂ : ℝ) :
    harmonicTransmissibility κ₁ κ₂ = if 0 < κ₁ ∧ 0 < κ₂ then 2 * κ₁ * κ₂ / (κ₁ + κ₂) else 0 := rfl
/-- Explicit formula `2 * κ₁ * κ₂ / (κ₁ + κ₂)` on positive permeabilities. -/
theorem harmonicTransmissibility_of_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    harmonicTransmissibility κ₁ κ₂ = 2 * κ₁ * κ₂ / (κ₁ + κ₂) := by
  rw [harmonicTransmissibility_def]; simp [h₁, h₂]
/-- Unconditional nonnegativity of `harmonicTransmissibility`. -/
theorem harmonicTransmissibility_nonneg (κ₁ κ₂ : ℝ) : 0 ≤ harmonicTransmissibility κ₁ κ₂ := by
  rw [harmonicTransmissibility_def]
  split_ifs with h <;> [exact (by obtain ⟨h₁, h₂⟩ := h; positivity); exact le_rfl]
/-- Symmetry of harmonic interface transmissibility. -/
theorem harmonicTransmissibility_comm (κ₁ κ₂ : ℝ) :
    harmonicTransmissibility κ₁ κ₂ = harmonicTransmissibility κ₂ κ₁ := by
  by_cases h₁ : 0 < κ₁ <;> by_cases h₂ : 0 < κ₂ <;>
    simp [harmonicTransmissibility_def, h₁, h₂]; ring
/-- Strict positivity of `harmonicTransmissibility` on positive permeabilities. -/
theorem harmonicTransmissibility_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    0 < harmonicTransmissibility κ₁ κ₂ := by rw [harmonicTransmissibility_of_pos h₁ h₂]; positivity
/-- Consistency of harmonic averaging on equal positive permeabilities. -/
@[simp, grind =] theorem harmonicTransmissibility_self {κ : ℝ} (hκ : 0 < κ) :
    harmonicTransmissibility κ κ = κ := by
  rw [harmonicTransmissibility_of_pos hκ hκ]
  have hne : κ + κ ≠ 0 := by linarith
  field_simp [hne]; ring
/-- Lower harmonic-mean bound `min κ₁ κ₂ ≤ harmonicTransmissibility κ₁ κ₂`. -/
theorem min_le_harmonicTransmissibility {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    min κ₁ κ₂ ≤ harmonicTransmissibility κ₁ κ₂ := by
  rw [harmonicTransmissibility_of_pos h₁ h₂, le_div_iff₀ (by linarith : 0 < κ₁ + κ₂)]
  rcases le_total κ₁ κ₂ with hle | hle <;> [rw [min_eq_left hle]; rw [min_eq_right hle]] <;>
    nlinarith
/-- Upper harmonic-mean bound `harmonicTransmissibility κ₁ κ₂ ≤ max κ₁ κ₂`. -/
theorem harmonicTransmissibility_le_max {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    harmonicTransmissibility κ₁ κ₂ ≤ max κ₁ κ₂ := by
  rw [harmonicTransmissibility_of_pos h₁ h₂, div_le_iff₀ (by linarith : 0 < κ₁ + κ₂)]
  rcases le_total κ₁ κ₂ with hle | hle <;> [rw [max_eq_right hle]; rw [max_eq_left hle]] <;>
    nlinarith
/-- Two-sided enclosure `min κ₁ κ₂ ≤ harmonicTransmissibility κ₁ κ₂ ≤ max κ₁ κ₂`. -/
theorem harmonicTransmissibility_mem_Icc {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    min κ₁ κ₂ ≤ harmonicTransmissibility κ₁ κ₂ ∧ harmonicTransmissibility κ₁ κ₂ ≤ max κ₁ κ₂ :=
  ⟨min_le_harmonicTransmissibility h₁ h₂, harmonicTransmissibility_le_max h₁ h₂⟩
/-- High-contrast bottleneck bound `harmonicTransmissibility κ₁ κ₂ ≤ 2 * min κ₁ κ₂`. -/
theorem harmonicTransmissibility_le_two_mul_min {κ₁ κ₂ : ℝ} (h₁ : 0 ≤ κ₁) (h₂ : 0 ≤ κ₂) :
    harmonicTransmissibility κ₁ κ₂ ≤ 2 * min κ₁ κ₂ := by
  rw [harmonicTransmissibility_def]; split_ifs with hpos
  · obtain ⟨hp₁, hp₂⟩ := hpos; rw [div_le_iff₀ (by linarith : 0 < κ₁ + κ₂)]
    rcases le_total κ₁ κ₂ with hle | hle <;> [rw [min_eq_left hle]; rw [min_eq_right hle]] <;>
      nlinarith
  · linarith [le_min h₁ h₂]

/-- Cell-centered finite-volume Two-Point Flux Approximation (TPFA) Darcy stiffness matrix on `V`
with interface transmissibilities `trans` and boundary conductances `dirichletWeight`. -/
def tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (trans : V → V → ℝ) (dirichletWeight : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w ↦
    if v = w then dirichletWeight v + ∑ u ∈ Finset.univ.erase v, trans v u else -trans v w
/-- Definitional expansion of `tpfaDarcyMatrix`. -/
theorem tpfaDarcyMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (trans : V → V → ℝ) (dirichletWeight : V → ℝ) :
    tpfaDarcyMatrix trans dirichletWeight = Matrix.of fun v w ↦
      if v = w then dirichletWeight v + ∑ u ∈ Finset.univ.erase v, trans v u else -trans v w := rfl
/-- Diagonal entry formula for `tpfaDarcyMatrix`. -/
@[simp, grind =] theorem tpfaDarcyMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (trans : V → V → ℝ) (dirichletWeight : V → ℝ) (v : V) :
    tpfaDarcyMatrix trans dirichletWeight v v =
      dirichletWeight v + ∑ u ∈ Finset.univ.erase v, trans v u := by simp [tpfaDarcyMatrix_def]
/-- Off-diagonal entry formula for `tpfaDarcyMatrix`. -/
theorem tpfaDarcyMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (trans : V → V → ℝ) (dirichletWeight : V → ℝ) {v w : V} (h : v ≠ w) :
    tpfaDarcyMatrix trans dirichletWeight v w = -trans v w := by
  rw [tpfaDarcyMatrix_def, Matrix.of_apply]; simp [h]
/-- Symmetry of `tpfaDarcyMatrix` when interface transmissibilities are symmetric. -/
theorem isSymm_tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} (htrans_symm : ∀ u w, trans u w = trans w u)
    (dirichletWeight : V → ℝ) : (tpfaDarcyMatrix trans dirichletWeight).IsSymm := by
  ext v w; rw [Matrix.transpose_apply]; by_cases hvw : w = v
  · subst hvw; rfl
  · rw [tpfaDarcyMatrix_apply_of_ne trans dirichletWeight hvw,
      tpfaDarcyMatrix_apply_of_ne trans dirichletWeight (Ne.symm hvw), htrans_symm]
/-- Exact diagonal excess identity: for nonnegative transmissibilities, the row diagonal excess of
`tpfaDarcyMatrix` at cell `v` equals `dirichletWeight v`. -/
theorem tpfaDarcyMatrix_diag_excess {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} (htrans_nn : ∀ u w, 0 ≤ trans u w) (dirichletWeight : V → ℝ) (v : V) :
    tpfaDarcyMatrix trans dirichletWeight v v -
        ∑ w ∈ Finset.univ.erase v, |tpfaDarcyMatrix trans dirichletWeight v w| =
      dirichletWeight v := by
  rw [tpfaDarcyMatrix_apply_self]
  have hoff : ∑ w ∈ Finset.univ.erase v, |tpfaDarcyMatrix trans dirichletWeight v w| =
      ∑ w ∈ Finset.univ.erase v, trans v w :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [tpfaDarcyMatrix_apply_of_ne trans dirichletWeight (Finset.ne_of_mem_erase hw).symm,
        abs_neg, abs_of_nonneg (htrans_nn v w)]
  rw [hoff]; ring
/-- `tpfaDarcyMatrix` is symmetric diagonally dominant for symmetric nonnegative `trans` and
nonnegative `dirichletWeight`. -/
theorem isSymmDiagDominant_tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} {dirichletWeight : V → ℝ}
    (htrans_symm : ∀ u w, trans u w = trans w u) (htrans_nn : ∀ u w, 0 ≤ trans u w)
    (hdir_nn : ∀ v, 0 ≤ dirichletWeight v) :
    IsSymmDiagDominant (tpfaDarcyMatrix trans dirichletWeight) := by
  rw [isSymmDiagDominant_iff]
  exact ⟨isSymm_tpfaDarcyMatrix htrans_symm dirichletWeight, fun v ↦ by
    linarith [tpfaDarcyMatrix_diag_excess htrans_nn dirichletWeight v, hdir_nn v]⟩
/-- Positive semidefiniteness of `tpfaDarcyMatrix` for symmetric nonnegative transmissibilities and
nonnegative boundary weights. -/
theorem posSemidef_tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} {dirichletWeight : V → ℝ}
    (htrans_symm : ∀ u w, trans u w = trans w u) (htrans_nn : ∀ u w, 0 ≤ trans u w)
    (hdir_nn : ∀ v, 0 ≤ dirichletWeight v) :
    (tpfaDarcyMatrix trans dirichletWeight).PosSemidef :=
  (isSymmDiagDominant_tpfaDarcyMatrix htrans_symm htrans_nn hdir_nn).posSemidef

private lemma sum_erase_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (f : V → ℝ) : ∑ w ∈ Finset.univ.erase v, f w = ∑ w : V, if w ≠ v then f w else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext w; simp [Finset.mem_erase]

/-- **Discrete Darcy flux-energy identity**: for symmetric interface transmissibilities,
$x^\top A x = \sum_v d_v x_v^2 + \frac{1}{2} \sum_v \sum_{w \neq v} t_{vw} (x_v - x_w)^2$. -/
theorem dotProduct_mulVec_tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} (htrans_symm : ∀ u w, trans u w = trans w u)
    (dirichletWeight : V → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (tpfaDarcyMatrix trans dirichletWeight *ᵥ x) =
      ∑ v : V, dirichletWeight v * (x v) ^ 2 +
        (1 / 2 : ℝ) * ∑ v : V, ∑ w ∈ Finset.univ.erase v, trans v w * (x v - x w) ^ 2 := by
  have hexp : ∀ v w : V, trans v w * (x v - x w) ^ 2 =
      trans v w * (x v) ^ 2 - 2 * (x v * (trans v w * x w)) + trans v w * (x w) ^ 2 :=
    fun _ _ ↦ by ring
  have hswap : ∑ v : V, ∑ w ∈ Finset.univ.erase v, trans v w * (x w) ^ 2 =
      ∑ v : V, (∑ w ∈ Finset.univ.erase v, trans v w) * (x v) ^ 2 := by
    simp_rw [sum_erase_eq_sum_ite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwv : v ≠ w <;> [simp [hwv, hwv.symm, htrans_symm w v]; (push Not at hwv; simp [hwv])]
  have hself : ∑ v : V, ∑ w ∈ Finset.univ.erase v, trans v w * (x v) ^ 2 =
      ∑ v : V, (∑ w ∈ Finset.univ.erase v, trans v w) * (x v) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hflux : ∑ v : V, ∑ w ∈ Finset.univ.erase v, trans v w * (x v - x w) ^ 2 =
      2 * ∑ v : V, (∑ w ∈ Finset.univ.erase v, trans v w) * (x v) ^ 2 -
        2 * ∑ v : V, ∑ w ∈ Finset.univ.erase v, x v * (trans v w * x w) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hself, hswap,
      ← Finset.mul_sum]; ring
  have hquad : x ⬝ᵥ (tpfaDarcyMatrix trans dirichletWeight *ᵥ x) =
      ∑ v : V, (dirichletWeight v * (x v) ^ 2 +
        (∑ w ∈ Finset.univ.erase v, trans v w) * (x v) ^ 2 -
        ∑ w ∈ Finset.univ.erase v, x v * (trans v w * x w)) := by
    simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      tpfaDarcyMatrix_apply_self]
    have hoff : ∑ w ∈ Finset.univ.erase v,
        x v * (tpfaDarcyMatrix trans dirichletWeight v w * x w) =
        -∑ w ∈ Finset.univ.erase v, x v * (trans v w * x w) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [tpfaDarcyMatrix_apply_of_ne trans dirichletWeight (Finset.ne_of_mem_erase hw).symm]; ring
    rw [hoff]; ring
  rw [hflux, hquad, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- **Positive definiteness of connected mixed-boundary TPFA Darcy matrices**: when `trans` is
symmetric nonnegative, `dirichletWeight` is nonnegative, and every cell `v : V` can reach some
boundary Dirichlet cell `w` (`0 < dirichletWeight w`) in
`SimpleGraph.fromRel (fun a b ↦ 0 < trans a b)`, `tpfaDarcyMatrix` is positive definite. -/
theorem posDef_tpfaDarcyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} {dirichletWeight : V → ℝ}
    (htrans_symm : ∀ u w, trans u w = trans w u) (htrans_nn : ∀ u w, 0 ≤ trans u w)
    (hdir_nn : ∀ v, 0 ≤ dirichletWeight v)
    (hreach : ∀ v : V, ∃ w : V, 0 < dirichletWeight w ∧
      (SimpleGraph.fromRel (fun a b ↦ 0 < trans a b)).Reachable v w) :
    (tpfaDarcyMatrix trans dirichletWeight).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_tpfaDarcyMatrix htrans_symm dirichletWeight))
    fun x hx ↦ ?_
  rw [star_trivial, dotProduct_mulVec_tpfaDarcyMatrix htrans_symm dirichletWeight x]
  let S_dir := ∑ v : V, dirichletWeight v * (x v) ^ 2
  let S_flux := ∑ v : V, ∑ w ∈ Finset.univ.erase v, trans v w * (x v - x w) ^ 2
  have hdir_sum_nn : 0 ≤ S_dir :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hdir_nn v) (sq_nonneg (x v))
  have hflux_sum_nn : 0 ≤ S_flux := Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (htrans_nn v w) (sq_nonneg (x v - x w))
  refine lt_of_le_of_ne (by linarith) fun hzero ↦ hx ?_
  have hS_dir_zero : S_dir = 0 := by linarith
  have hS_flux_zero : S_flux = 0 := by linarith
  have hdir_term_zero : ∀ w : V, 0 < dirichletWeight w → x w = 0 := fun w hw ↦ by
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ mul_nonneg (hdir_nn v) (sq_nonneg (x v)))).mp hS_dir_zero w (Finset.mem_univ w)
    rcases mul_eq_zero.mp hmul0 with hdw | hsq <;> [linarith; exact sq_eq_zero_iff.mp hsq]
  let G := SimpleGraph.fromRel (fun a b ↦ 0 < trans a b)
  have hadj_eq : ∀ {a b : V}, G.Adj a b → x a = x b := fun {a b} hadj ↦ by
    obtain ⟨hne, hpos_or⟩ := (SimpleGraph.fromRel_adj _ a b).mp hadj
    have hpos : 0 < trans a b := by rcases hpos_or with h | h <;> [exact h; rwa [htrans_symm a b]]
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ Finset.sum_nonneg fun w _ ↦
        mul_nonneg (htrans_nn v w) (sq_nonneg (x v - x w)))).mp hS_flux_zero a (Finset.mem_univ a)
    have hedge0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ ↦ mul_nonneg (htrans_nn a w) (sq_nonneg (x a - x w)))).mp hrow0 b
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)
    rcases mul_eq_zero.mp hedge0 with _ | hsq <;>
      [linarith; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
  have hwalk_eq : ∀ {u w : V}, G.Walk u w → x u = x w := by
    intro u w p; induction p with | nil => rfl | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  ext v; obtain ⟨w, hw_pos, ⟨p⟩⟩ := hreach v; exact (hwalk_eq p).trans (hdir_term_zero w hw_pos)

/-- **Subdomain hereditary identity for TPFA Darcy operators**: for `1 ≤ δ` and nonnegative
transmissibilities, `correctedLocalMatrix` of `tpfaDarcyMatrix` equals `tpfaDarcyMatrix` on
`localFinset` with restricted transmissibilities and restricted global Dirichlet weights. -/
theorem correctedLocalMatrix_tpfaDarcyMatrix_eq {ι V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} (htrans_nn : ∀ u w, 0 ≤ trans u w) (dirichletWeight : V → ℝ)
    (part : ι → Finset V) {δ : ℕ} (hδ : 1 ≤ δ) (i : ι) :
    correctedLocalMatrix (tpfaDarcyMatrix trans dirichletWeight) part δ i =
      tpfaDarcyMatrix (fun u w ↦ trans u.1 w.1) (fun u ↦ dirichletWeight u.1) := by
  ext u w; by_cases huw : u = w
  · subst huw
    have hexcess := correctedLocalMatrix_diag_excess_eq
      (A := tpfaDarcyMatrix trans dirichletWeight) (part := part) hδ u
    rw [tpfaDarcyMatrix_diag_excess htrans_nn dirichletWeight u.1] at hexcess
    have hoff : ∑ z ∈ Finset.univ.erase u,
        |correctedLocalMatrix (tpfaDarcyMatrix trans dirichletWeight) part δ i u z| =
        ∑ z ∈ Finset.univ.erase u, trans u.1 z.1 :=
      Finset.sum_congr rfl fun z hz ↦ by
        have huz : u ≠ z := (Finset.ne_of_mem_erase hz).symm
        rw [correctedLocalMatrix_apply_of_ne _ part δ i huz,
          tpfaDarcyMatrix_apply_of_ne trans dirichletWeight (Subtype.ext_iff.not.mp huz),
          abs_neg, abs_of_nonneg (htrans_nn u.1 z.1)]
    rw [hoff] at hexcess; rw [tpfaDarcyMatrix_apply_self]; linarith
  · rw [correctedLocalMatrix_apply_of_ne _ part δ i huw,
      tpfaDarcyMatrix_apply_of_ne trans dirichletWeight (Subtype.ext_iff.not.mp huw),
      tpfaDarcyMatrix_apply_of_ne _ _ huw]

/-- **Positive definiteness of boundary-touching corrected local Darcy operators**: for `1 ≤ δ`,
if every vertex in `localFinset` reaches a global Dirichlet vertex inside `localFinset` via
positive-transmissibility local edges, `correctedLocalMatrix` is positive definite. -/
theorem posDef_correctedLocalMatrix_tpfaDarcyMatrix {ι V : Type*} [Fintype V] [DecidableEq V]
    {trans : V → V → ℝ} {dirichletWeight : V → ℝ}
    (htrans_symm : ∀ u w, trans u w = trans w u) (htrans_nn : ∀ u w, 0 ≤ trans u w)
    (hdir_nn : ∀ v, 0 ≤ dirichletWeight v) (part : ι → Finset V) {δ : ℕ} (hδ : 1 ≤ δ) (i : ι)
    (hreach : ∀ u : ↥(localFinset (tpfaDarcyMatrix trans dirichletWeight) part δ i),
      ∃ w : ↥(localFinset (tpfaDarcyMatrix trans dirichletWeight) part δ i),
        0 < dirichletWeight w.1 ∧
          (SimpleGraph.fromRel (fun a b :
            ↥(localFinset (tpfaDarcyMatrix trans dirichletWeight) part δ i) ↦
              0 < trans a.1 b.1)).Reachable u w) :
    (correctedLocalMatrix (tpfaDarcyMatrix trans dirichletWeight) part δ i).PosDef := by
  rw [correctedLocalMatrix_tpfaDarcyMatrix_eq htrans_nn dirichletWeight part hδ i]
  exact posDef_tpfaDarcyMatrix (fun u w ↦ htrans_symm u.1 w.1) (fun u w ↦ htrans_nn u.1 w.1)
    (fun u ↦ hdir_nn u.1) hreach

end TPFADarcyOperators

/-! ### 2. 2D Cartesian Grid TPFA Darcy Discretizations ($\mathcal{C}_1$ and $\mathcal{C}_2$) -/

section Darcy2DCartesianConfigurations

/-- Orthogonal nearest-neighbor relation on the 2D Cartesian cell grid `Fin Nx × Fin Ny`. -/
def isGridNeighbor2D {Nx Ny : ℕ} (p q : Fin Nx × Fin Ny) : Prop :=
  |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1
instance instDecidableIsGridNeighbor2D {Nx Ny : ℕ} (p q : Fin Nx × Fin Ny) :
    Decidable (isGridNeighbor2D p q) :=
  inferInstanceAs (Decidable (|(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1))
/-- Definitional expansion of `isGridNeighbor2D`. -/
theorem isGridNeighbor2D_def {Nx Ny : ℕ} (p q : Fin Nx × Fin Ny) :
    isGridNeighbor2D p q ↔ |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 := Iff.rfl
/-- Characterization of `isGridNeighbor2D`. -/
@[simp, grind =] theorem isGridNeighbor2D_iff {Nx Ny : ℕ} (p q : Fin Nx × Fin Ny) :
    isGridNeighbor2D p q ↔ |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 := Iff.rfl
/-- Symmetry of 2D Cartesian grid adjacency. -/
theorem isGridNeighbor2D_comm {Nx Ny : ℕ} (p q : Fin Nx × Fin Ny) :
    isGridNeighbor2D p q ↔ isGridNeighbor2D q p := by
  rw [isGridNeighbor2D_iff, isGridNeighbor2D_iff, abs_sub_comm (p.1 : ℤ), abs_sub_comm (p.2 : ℤ)]
/-- Irreflexivity of 2D Cartesian grid adjacency. -/
theorem not_isGridNeighbor2D_self {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) :
    ¬ isGridNeighbor2D p p := by simp [isGridNeighbor2D_iff]

/-- Harmonic TPFA interface transmissibility on the 2D Cartesian grid `Fin Nx × Fin Ny`. -/
noncomputable def tpfaTrans2D {Nx Ny : ℕ} (κ : Fin Nx → Fin Ny → ℝ) (p q : Fin Nx × Fin Ny) : ℝ :=
  if |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 then
    harmonicTransmissibility (κ p.1 p.2) (κ q.1 q.2) else 0
/-- Definitional expansion of `tpfaTrans2D`. -/
theorem tpfaTrans2D_def {Nx Ny : ℕ} (κ : Fin Nx → Fin Ny → ℝ) (p q : Fin Nx × Fin Ny) :
    tpfaTrans2D κ p q = if |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 then
      harmonicTransmissibility (κ p.1 p.2) (κ q.1 q.2) else 0 := rfl
/-- Symmetry of 2D Cartesian TPFA interface transmissibilities. -/
theorem tpfaTrans2D_comm {Nx Ny : ℕ} (κ : Fin Nx → Fin Ny → ℝ) (p q : Fin Nx × Fin Ny) :
    tpfaTrans2D κ p q = tpfaTrans2D κ q p := by
  rw [tpfaTrans2D_def, tpfaTrans2D_def, abs_sub_comm (p.1 : ℤ), abs_sub_comm (p.2 : ℤ),
    harmonicTransmissibility_comm]
/-- Nonnegativity of `tpfaTrans2D`. -/
theorem tpfaTrans2D_nonneg {Nx Ny : ℕ} (κ : Fin Nx → Fin Ny → ℝ) (p q : Fin Nx × Fin Ny) :
    0 ≤ tpfaTrans2D κ p q := by
  rw [tpfaTrans2D_def]; split_ifs <;> [exact harmonicTransmissibility_nonneg _ _; exact le_rfl]

/-- Boundary Dirichlet conductance for 2D Configuration $\mathcal{C}_1$ ($y$-direction flow). -/
def tpfaDirichletWeight2DC1 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) (p : Fin Nx × Fin Ny) : ℝ :=
  (if p.2.1 = 0 then 2 * κ p.1 p.2 else 0) + (if p.2.1 + 1 = Ny then 2 * κ p.1 p.2 else 0)
/-- Definitional expansion of `tpfaDirichletWeight2DC1`. -/
theorem tpfaDirichletWeight2DC1_def (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) (p : Fin Nx × Fin Ny) :
    tpfaDirichletWeight2DC1 Nx Ny κ p =
      (if p.2.1 = 0 then 2 * κ p.1 p.2 else 0) + (if p.2.1 + 1 = Ny then 2 * κ p.1 p.2 else 0) :=
  rfl
/-- Nonnegativity of `tpfaDirichletWeight2DC1` for nonnegative cell permeabilities. -/
theorem tpfaDirichletWeight2DC1_nonneg {Nx Ny : ℕ} {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 ≤ κ i j) (p : Fin Nx × Fin Ny) : 0 ≤ tpfaDirichletWeight2DC1 Nx Ny κ p := by
  rw [tpfaDirichletWeight2DC1_def]; have h := hκ p.1 p.2; split_ifs <;> linarith

/-- Boundary Dirichlet conductance for 2D Configuration $\mathcal{C}_2$ ($x$-direction flow). -/
def tpfaDirichletWeight2DC2 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) (p : Fin Nx × Fin Ny) : ℝ :=
  (if p.1.1 = 0 then 2 * κ p.1 p.2 else 0) + (if p.1.1 + 1 = Nx then 2 * κ p.1 p.2 else 0)
/-- Definitional expansion of `tpfaDirichletWeight2DC2`. -/
theorem tpfaDirichletWeight2DC2_def (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) (p : Fin Nx × Fin Ny) :
    tpfaDirichletWeight2DC2 Nx Ny κ p =
      (if p.1.1 = 0 then 2 * κ p.1 p.2 else 0) + (if p.1.1 + 1 = Nx then 2 * κ p.1 p.2 else 0) :=
  rfl
/-- Nonnegativity of `tpfaDirichletWeight2DC2` for nonnegative cell permeabilities. -/
theorem tpfaDirichletWeight2DC2_nonneg {Nx Ny : ℕ} {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 ≤ κ i j) (p : Fin Nx × Fin Ny) : 0 ≤ tpfaDirichletWeight2DC2 Nx Ny κ p := by
  rw [tpfaDirichletWeight2DC2_def]; have h := hκ p.1 p.2; split_ifs <;> linarith

/-- 2D Cartesian TPFA Darcy operator under Configuration $\mathcal{C}_1$ ($y$-direction flow). -/
noncomputable def tpfaDarcy2DC1 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  tpfaDarcyMatrix (tpfaTrans2D κ) (tpfaDirichletWeight2DC1 Nx Ny κ)
/-- Definitional expansion of `tpfaDarcy2DC1`. -/
theorem tpfaDarcy2DC1_def (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    tpfaDarcy2DC1 Nx Ny κ = tpfaDarcyMatrix (tpfaTrans2D κ) (tpfaDirichletWeight2DC1 Nx Ny κ) :=
  rfl
/-- 2D Cartesian TPFA Darcy operator under Configuration $\mathcal{C}_2$ ($x$-direction flow). -/
noncomputable def tpfaDarcy2DC2 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  tpfaDarcyMatrix (tpfaTrans2D κ) (tpfaDirichletWeight2DC2 Nx Ny κ)
/-- Definitional expansion of `tpfaDarcy2DC2`. -/
theorem tpfaDarcy2DC2_def (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    tpfaDarcy2DC2 Nx Ny κ = tpfaDarcyMatrix (tpfaTrans2D κ) (tpfaDirichletWeight2DC2 Nx Ny κ) :=
  rfl
/-- Symmetry of `tpfaDarcy2DC1` for any permeability field `κ`. -/
theorem isSymm_tpfaDarcy2DC1 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    (tpfaDarcy2DC1 Nx Ny κ).IsSymm := isSymm_tpfaDarcyMatrix (tpfaTrans2D_comm κ) _
/-- Symmetry of `tpfaDarcy2DC2` for any permeability field `κ`. -/
theorem isSymm_tpfaDarcy2DC2 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    (tpfaDarcy2DC2 Nx Ny κ).IsSymm := isSymm_tpfaDarcyMatrix (tpfaTrans2D_comm κ) _
/-- Symmetric diagonal dominance of `tpfaDarcy2DC1` for nonnegative cell permeabilities. -/
theorem isSymmDiagDominant_tpfaDarcy2DC1 {Nx Ny : ℕ} {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 ≤ κ i j) : IsSymmDiagDominant (tpfaDarcy2DC1 Nx Ny κ) :=
  isSymmDiagDominant_tpfaDarcyMatrix (tpfaTrans2D_comm κ) (tpfaTrans2D_nonneg κ)
    (tpfaDirichletWeight2DC1_nonneg hκ)
/-- Symmetric diagonal dominance of `tpfaDarcy2DC2` for nonnegative cell permeabilities. -/
theorem isSymmDiagDominant_tpfaDarcy2DC2 {Nx Ny : ℕ} {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 ≤ κ i j) : IsSymmDiagDominant (tpfaDarcy2DC2 Nx Ny κ) :=
  isSymmDiagDominant_tpfaDarcyMatrix (tpfaTrans2D_comm κ) (tpfaTrans2D_nonneg κ)
    (tpfaDirichletWeight2DC2_nonneg hκ)

/-- Coordinate-reflection duality identifying Configuration $\mathcal{C}_2$ on `(Nx, Ny, κ)` with
Configuration $\mathcal{C}_1$ on `(Ny, Nx, fun j i ↦ κ i j)` conjugated by `Prod.swap`. -/
theorem submatrix_swap_tpfaDarcy2DC1_eq_tpfaDarcy2DC2 (Nx Ny : ℕ) (κ : Fin Nx → Fin Ny → ℝ) :
    (tpfaDarcy2DC1 Ny Nx (fun j i ↦ κ i j)).submatrix Prod.swap Prod.swap =
      tpfaDarcy2DC2 Nx Ny κ := by
  have htrans_swap : ∀ p q : Fin Nx × Fin Ny,
      tpfaTrans2D (fun j i ↦ κ i j) p.swap q.swap = tpfaTrans2D κ p q := fun p q ↦ by
    rw [tpfaTrans2D_def, tpfaTrans2D_def]
    simp only [Prod.fst_swap, Prod.snd_swap]; rw [add_comm |(p.2 : ℤ) - (q.2 : ℤ)|]
  ext p q; rw [Matrix.submatrix_apply, tpfaDarcy2DC1_def, tpfaDarcy2DC2_def]
  by_cases hpq : p = q
  · subst hpq; rw [tpfaDarcyMatrix_apply_self, tpfaDarcyMatrix_apply_self]
    have hdir : tpfaDirichletWeight2DC1 Ny Nx (fun j i ↦ κ i j) p.swap =
        tpfaDirichletWeight2DC2 Nx Ny κ p := by
      simp [tpfaDirichletWeight2DC1_def, tpfaDirichletWeight2DC2_def]
    have hsum : ∑ u ∈ Finset.univ.erase p.swap, tpfaTrans2D (fun j i ↦ κ i j) p.swap u =
        ∑ w ∈ Finset.univ.erase p, tpfaTrans2D κ p w := by
      simp_rw [sum_erase_eq_sum_ite]; rw [← (Equiv.prodComm (Fin Nx) (Fin Ny)).sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change (if w.swap ≠ p.swap then tpfaTrans2D (fun j i ↦ κ i j) p.swap w.swap else 0) = _
      rw [htrans_swap]
      exact if_congr (Equiv.prodComm (Fin Nx) (Fin Ny)).injective.ne_iff rfl rfl
    rw [hdir, hsum]
  · have hswap_ne : p.swap ≠ q.swap := (Equiv.prodComm (Fin Nx) (Fin Ny)).injective.ne hpq
    rw [tpfaDarcyMatrix_apply_of_ne _ _ hswap_ne, tpfaDarcyMatrix_apply_of_ne _ _ hpq,
      htrans_swap]

/-- **Positive definiteness of `tpfaDarcy2DC1`**: for `1 ≤ Ny` and strictly positive scalar cell
permeabilities `0 < κ i j`, `tpfaDarcy2DC1 Nx Ny κ` is symmetric positive definite. -/
theorem posDef_tpfaDarcy2DC1 {Nx Ny : ℕ} (hNy : 1 ≤ Ny) {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 < κ i j) : (tpfaDarcy2DC1 Nx Ny κ).PosDef := by
  refine posDef_tpfaDarcyMatrix (tpfaTrans2D_comm κ) (tpfaTrans2D_nonneg κ)
    (tpfaDirichletWeight2DC1_nonneg fun i j ↦ (hκ i j).le) fun ⟨ix, ⟨ny, hny⟩⟩ ↦ ?_
  let G := SimpleGraph.fromRel (fun a b : Fin Nx × Fin Ny ↦ 0 < tpfaTrans2D κ a b)
  have hreach_col : ∀ n (hn : n < Ny), G.Reachable (ix, ⟨n, hn⟩) (ix, ⟨0, hNy⟩) := by
    intro n; induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm1; have hm : m < Ny := Nat.lt_of_succ_lt hm1
      have hadj : G.Adj (ix, ⟨m + 1, hm1⟩) (ix, ⟨m, hm⟩) := by
        rw [SimpleGraph.fromRel_adj]
        refine ⟨fun h ↦ by injection h with _ h2; injection h2; omega, Or.inl ?_⟩
        rw [tpfaTrans2D_def]
        have hdist : |(ix : ℤ) - (ix : ℤ)| + |((m + 1 : ℕ) : ℤ) - (m : ℤ)| = 1 := by
          push_cast; rw [sub_self, abs_zero, zero_add, add_sub_cancel_left]; norm_num
        simp only [hdist, ↓reduceIte]
        exact harmonicTransmissibility_pos (hκ ix ⟨m + 1, hm1⟩) (hκ ix ⟨m, hm⟩)
      exact hadj.reachable.trans (ih hm)
  refine ⟨(ix, ⟨0, hNy⟩), ?_, hreach_col ny hny⟩
  rw [tpfaDirichletWeight2DC1_def]
  have h0 := hκ ix ⟨0, hNy⟩; simp only [↓reduceIte]; split_ifs <;> linarith

/-- **Positive definiteness of `tpfaDarcy2DC2`**: for `1 ≤ Nx` and strictly positive scalar cell
permeabilities `0 < κ i j`, `tpfaDarcy2DC2 Nx Ny κ` is symmetric positive definite. -/
theorem posDef_tpfaDarcy2DC2 {Nx Ny : ℕ} (hNx : 1 ≤ Nx) {κ : Fin Nx → Fin Ny → ℝ}
    (hκ : ∀ i j, 0 < κ i j) : (tpfaDarcy2DC2 Nx Ny κ).PosDef := by
  rw [← submatrix_swap_tpfaDarcy2DC1_eq_tpfaDarcy2DC2 Nx Ny κ]
  exact (posDef_tpfaDarcy2DC1 hNx fun j i ↦ hκ i j).submatrix
    (Equiv.prodComm (Fin Nx) (Fin Ny)).injective

end Darcy2DCartesianConfigurations

/-! ### 3. Genuine TPFA Darcy Subdomain Counterexamples for Local Coarse-Space Discrepancies -/

section DarcySubdomainErrataWitnesses

private lemma submatrix_transpose_mul_mul {m n p q : Type*} [Fintype m] [Fintype n] (e : n ≃ m)
    (M : Matrix m p ℝ) (A : Matrix m m ℝ) (N : Matrix m q ℝ) :
    Mᵀ * A * N = (M.submatrix e id)ᵀ * A.submatrix e e * N.submatrix e id := by
  ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; rw [← e.sum_comp]

/-! #### 3.1 Interior Subdomain of 5-Cell 1D TPFA Darcy System (Zero Weighted Distance Witness) -/

/-- Unit nearest-neighbor interface transmissibility on the 5-cell 1D mesh `Fin 5`. -/
def darcyTransFin5 (u w : Fin 5) : ℝ := if |(u : ℤ) - (w : ℤ)| = 1 then 1 else 0
/-- Definitional expansion of `darcyTransFin5`. -/
theorem darcyTransFin5_def (u w : Fin 5) :
    darcyTransFin5 u w = if |(u : ℤ) - (w : ℤ)| = 1 then 1 else 0 := rfl
/-- Endpoint Dirichlet weights on `Fin 5`: `1` at `0` and `4`, `0` at interior cells `1, 2, 3`. -/
def darcyDirichletFin5 (u : Fin 5) : ℝ := if u = 0 ∨ u = 4 then 1 else 0
/-- Definitional expansion of `darcyDirichletFin5`. -/
theorem darcyDirichletFin5_def (u : Fin 5) :
    darcyDirichletFin5 u = if u = 0 ∨ u = 4 then 1 else 0 := rfl
/-- Five-cell 1D TPFA Darcy matrix $\mathrm{tridiag}(-1, 2, -1) \in \mathbb{R}^{5 \times 5}$. -/
def darcyTPFAFin5 : Matrix (Fin 5) (Fin 5) ℝ := tpfaDarcyMatrix darcyTransFin5 darcyDirichletFin5
/-- Definitional expansion of `darcyTPFAFin5`. -/
theorem darcyTPFAFin5_def : darcyTPFAFin5 = tpfaDarcyMatrix darcyTransFin5 darcyDirichletFin5 :=
  rfl

private lemma darcyTransFin5_symm (u w : Fin 5) : darcyTransFin5 u w = darcyTransFin5 w u := by
  rw [darcyTransFin5_def, darcyTransFin5_def, abs_sub_comm]
private lemma darcyTransFin5_nonneg (u w : Fin 5) : 0 ≤ darcyTransFin5 u w := by
  rw [darcyTransFin5_def]; split_ifs <;> norm_num
private lemma darcyDirichletFin5_nonneg (u : Fin 5) : 0 ≤ darcyDirichletFin5 u := by
  rw [darcyDirichletFin5_def]; split_ifs <;> norm_num

/-- `darcyTPFAFin5` is symmetric and diagonally dominant. -/
theorem isSymmDiagDominant_darcyTPFAFin5 : IsSymmDiagDominant darcyTPFAFin5 :=
  isSymmDiagDominant_tpfaDarcyMatrix darcyTransFin5_symm darcyTransFin5_nonneg
    darcyDirichletFin5_nonneg
/-- `darcyTPFAFin5` is symmetric positive definite. -/
theorem posDef_darcyTPFAFin5 : darcyTPFAFin5.PosDef := by
  refine posDef_tpfaDarcyMatrix darcyTransFin5_symm darcyTransFin5_nonneg
    darcyDirichletFin5_nonneg fun v ↦ ⟨0, by simp [darcyDirichletFin5_def], ?_⟩
  let G := SimpleGraph.fromRel (fun a b : Fin 5 ↦ 0 < darcyTransFin5 a b)
  have hstep : ∀ (a b : Fin 5), a ≠ b → |(a : ℤ) - (b : ℤ)| = 1 → G.Adj a b :=
    fun a b hne hd ↦ (SimpleGraph.fromRel_adj _ a b).mpr
      ⟨hne, Or.inl (by rw [darcyTransFin5_def, hd]; norm_num)⟩
  have hr1 : G.Reachable 1 0 := (hstep 1 0 (by decide) (by decide)).reachable
  have hr2 : G.Reachable 2 0 := (hstep 2 1 (by decide) (by decide)).reachable.trans hr1
  have hr3 : G.Reachable 3 0 := (hstep 3 2 (by decide) (by decide)).reachable.trans hr2
  have hr4 : G.Reachable 4 0 := (hstep 4 3 (by decide) (by decide)).reachable.trans hr3
  fin_cases v <;> [exact SimpleGraph.Reachable.refl 0; exact hr1; exact hr2; exact hr3; exact hr4]

/-- Singleton cell partition `darcyPartFin5 i = {i}` of `Fin 5`. -/
def darcyPartFin5 (i : Fin 5) : Finset (Fin 5) := {i}
/-- Definitional expansion of `darcyPartFin5`. -/
theorem darcyPartFin5_def (i : Fin 5) : darcyPartFin5 i = {i} := rfl
/-- `darcyPartFin5` is a disjoint vertex partition of `Fin 5`. -/
theorem isVertexPartition_darcyPartFin5 : IsVertexPartition darcyPartFin5 := by
  rw [isVertexPartition_iff]
  exact ⟨fun i j hij ↦ Finset.disjoint_singleton.mpr hij, fun v ↦ ⟨v, Finset.mem_singleton_self v⟩⟩
/-- For `δ = 1`, the halo of interior subdomain `2` in `darcyTPFAFin5` is `{1, 3}`. -/
theorem haloFinset_darcyTPFAFin5_two : haloFinset darcyTPFAFin5 darcyPartFin5 1 2 = {1, 3} := by
  ext v; rw [mem_haloFinset_one]
  fin_cases v <;>
    simp [darcyPartFin5_def, darcyTPFAFin5_def, tpfaDarcyMatrix_def, darcyTransFin5_def]
/-- For `δ = 1`, the local set of interior subdomain `2` in `darcyTPFAFin5` is `{1, 2, 3}`. -/
theorem localFinset_darcyTPFAFin5_two :
    localFinset darcyTPFAFin5 darcyPartFin5 1 2 = {1, 2, 3} := by
  rw [localFinset_def, haloFinset_darcyTPFAFin5_two, darcyPartFin5_def]; decide

/-- Canonical equivalence `Fin 3 ≃ ↥(localFinset darcyTPFAFin5 darcyPartFin5 1 2)`
mapping `0, 1, 2 ↦ 1, 2, 3`. -/
def darcySubdomainEquivFin3 : Fin 3 ≃ ↥(localFinset darcyTPFAFin5 darcyPartFin5 1 2) where
  toFun
    | 0 => ⟨1, by rw [localFinset_darcyTPFAFin5_two]; decide⟩
    | 1 => ⟨2, by rw [localFinset_darcyTPFAFin5_two]; decide⟩
    | 2 => ⟨3, by rw [localFinset_darcyTPFAFin5_two]; decide⟩
  invFun x := if x.1 = 1 then 0 else if x.1 = 2 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv := fun ⟨v, hv⟩ ↦ by
    have hv' : v ∈ ({1, 2, 3} : Finset (Fin 5)) := localFinset_darcyTPFAFin5_two ▸ hv
    fin_cases v <;> simp at hv' ⊢

private lemma darcySubdomainEquivFin3_coe_zero : (darcySubdomainEquivFin3 0 : Fin 5) = 1 := rfl
private lemma darcySubdomainEquivFin3_coe_one : (darcySubdomainEquivFin3 1 : Fin 5) = 2 := rfl
private lemma darcySubdomainEquivFin3_coe_two : (darcySubdomainEquivFin3 2 : Fin 5) = 3 := rfl

/-- Under `darcySubdomainEquivFin3`, `correctedLocalMatrix darcyTPFAFin5 darcyPartFin5 1 2` is the
3-node Neumann path Laplacian `Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]]`. -/
theorem submatrix_correctedLocalMatrix_darcyTPFAFin5_two :
    (correctedLocalMatrix darcyTPFAFin5 darcyPartFin5 1 2).submatrix
        darcySubdomainEquivFin3 darcySubdomainEquivFin3 =
      Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  have hAt : correctedLocalMatrix darcyTPFAFin5 darcyPartFin5 1 2 =
      tpfaDarcyMatrix (fun u w ↦ darcyTransFin5 u.1 w.1) (fun u ↦ darcyDirichletFin5 u.1) :=
    correctedLocalMatrix_tpfaDarcyMatrix_eq darcyTransFin5_nonneg darcyDirichletFin5
      darcyPartFin5 (by decide : 1 ≤ 1) 2
  have hsum_univ : ∀ f : ↥(localFinset darcyTPFAFin5 darcyPartFin5 1 2) → ℝ,
      ∑ u, f u = f (darcySubdomainEquivFin3 0) + f (darcySubdomainEquivFin3 1) +
        f (darcySubdomainEquivFin3 2) := fun f ↦ by
    rw [← darcySubdomainEquivFin3.sum_comp, Fin.sum_univ_three]
  ext i j; rw [Matrix.submatrix_apply, hAt]; by_cases hij : i = j
  · subst hij; rw [tpfaDarcyMatrix_apply_self, sum_erase_eq_sum_ite, hsum_univ]
    fin_cases i <;>
      simp [darcySubdomainEquivFin3_coe_zero, darcySubdomainEquivFin3_coe_one,
        darcySubdomainEquivFin3_coe_two, darcyDirichletFin5_def, darcyTransFin5_def]; norm_num
  · rw [tpfaDarcyMatrix_apply_of_ne _ _ (darcySubdomainEquivFin3.injective.ne hij)]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      simp [darcySubdomainEquivFin3_coe_zero, darcySubdomainEquivFin3_coe_one,
        darcySubdomainEquivFin3_coe_two, darcyTransFin5_def]

/-- **Genuine TPFA Darcy subdomain witness for zero weighted subspace distance (`δ = 1`)**:
on interior subdomain `i = 2` (`localFinset = {1, 2, 3}`) of `darcyTPFAFin5`, `B₂ = D₂ A₂ D₂` is
positive definite while `Atilde₂` is positive semidefinite with nontrivial kernel and admits
distinct 1D subspaces `X₁ ≠ X₂` with `subspaceBasisDist = 0` and `weightedSubspaceDist = 0`. -/
theorem errata_darcySubdomain_weightedSubspaceDist_zero_ne :
    let V_loc := localFinset darcyTPFAFin5 darcyPartFin5 1
    let B₂ := pouDiag V_loc 2 * localMatrix darcyTPFAFin5 (V_loc 2) * pouDiag V_loc 2
    let Atilde₂ := correctedLocalMatrix darcyTPFAFin5 darcyPartFin5 1 2
    let e := darcySubdomainEquivFin3
    let Y₁ : Matrix ↥(V_loc 2) (Fin 1) ℝ :=
      Matrix.of fun u _ ↦ (1 / Real.sqrt 2) * (![1, 0, -1] (e.symm u))
    let Y₂ : Matrix ↥(V_loc 2) (Fin 1) ℝ :=
      Matrix.of fun u _ ↦ (1 / Real.sqrt 2) * (![2, 1, 0] (e.symm u))
    let X₁ : Submodule ℝ (↥(V_loc 2) → ℝ) := LinearMap.range Y₁.mulVecLin
    let X₂ : Submodule ℝ (↥(V_loc 2) → ℝ) := LinearMap.range Y₂.mulVecLin
    darcyTPFAFin5.PosDef ∧ IsSymmDiagDominant darcyTPFAFin5 ∧
      IsVertexPartition darcyPartFin5 ∧ B₂.PosDef ∧ Atilde₂.PosSemidef ∧
      LinearMap.ker Atilde₂.mulVecLin ≠ ⊥ ∧
      IsWeightedOrthonormalBasis Atilde₂ X₁ Y₁ ∧ IsWeightedOrthonormalBasis Atilde₂ X₂ Y₂ ∧
      subspaceBasisDist Atilde₂ Y₁ Y₂ = 0 ∧ weightedSubspaceDist Atilde₂ X₁ X₂ = 0 ∧ X₁ ≠ X₂ := by
  intro V_loc B₂ Atilde₂ e Y₁ Y₂ X₁ X₂
  obtain ⟨_, hY₁_3, hY₂_3, hbdist_3, _, _⟩ := errata_weightedSubspaceDist_zero_ne_fin_three
  let Atilde3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]]
  let Y₁3 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![1, 0, -1] i)
  let Y₂3 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![2, 1, 0] i)
  have hB₂_pd : B₂.PosDef := posDef_pouDiag_mul_localMatrix_mul_pouDiag posDef_darcyTPFAFin5
    (isVertexPartition_darcyPartFin5.exists_mem_localFinset darcyTPFAFin5 1) 2
  have hAt₂_psd : Atilde₂.PosSemidef :=
    posSemidef_correctedLocalMatrix isSymmDiagDominant_darcyTPFAFin5 (by decide : 1 ≤ 1) 2
  have hAt₂_sub : Atilde₂.submatrix e e = Atilde3 :=
    submatrix_correctedLocalMatrix_darcyTPFAFin5_two
  have hY₁_sub : Y₁.submatrix e id = Y₁3 := by ext i r; simp [Y₁, Y₁3, e.symm_apply_apply]
  have hY₂_sub : Y₂.submatrix e id = Y₂3 := by ext i r; simp [Y₂, Y₂3, e.symm_apply_apply]
  have hY₁_orth : Matrix.IsQOrthonormal Atilde₂ Y₁ := by
    rw [Matrix.isQOrthonormal_def, submatrix_transpose_mul_mul e, hY₁_sub, hAt₂_sub]
    exact (Matrix.isQOrthonormal_def Atilde3 Y₁3).mp hY₁_3.1
  have hY₂_orth : Matrix.IsQOrthonormal Atilde₂ Y₂ := by
    rw [Matrix.isQOrthonormal_def, submatrix_transpose_mul_mul e, hY₂_sub, hAt₂_sub]
    exact (Matrix.isQOrthonormal_def Atilde3 Y₂3).mp hY₂_3.1
  have hbdist : subspaceBasisDist Atilde₂ Y₁ Y₂ = 0 := by
    rw [subspaceBasisDist_def, submatrix_transpose_mul_mul e, hY₁_sub, hY₂_sub, hAt₂_sub,
      ← subspaceBasisDist_def]; exact hbdist_3
  have hwdist : weightedSubspaceDist Atilde₂ X₁ X₂ = 0 := by
    rw [weightedSubspaceDist_eq_subspaceBasisDist hAt₂_psd ⟨hY₁_orth, rfl⟩ ⟨hY₂_orth, rfl⟩, hbdist]
  have hker_ne : LinearMap.ker Atilde₂.mulVecLin ≠ ⊥ := by
    intro hbot; let ones : ↥(V_loc 2) → ℝ := fun _ ↦ 1
    have hmem : ones ∈ LinearMap.ker Atilde₂.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext u; obtain ⟨i, rfl⟩ := e.surjective u
      simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.zero_apply]; rw [← e.sum_comp]
      change ∑ j : Fin 3, (Atilde₂.submatrix e e) i j = 0
      rw [hAt₂_sub, Fin.sum_univ_three]; fin_cases i <;> simp [Atilde3]; norm_num
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℝ).mp (hbot ▸ hmem)) (e 0))
  have hne_X : X₁ ≠ X₂ := by
    intro heq; obtain ⟨c, hc⟩ : Y₂ *ᵥ ![1] ∈ X₁ := heq ▸ ⟨![1], rfl⟩
    have hcoord := congrFun hc (e 1)
    simp only [Matrix.mulVecLin_apply, Y₁, Y₂, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_one, e.symm_apply_apply, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_mul, mul_one] at hcoord
    linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  exact ⟨posDef_darcyTPFAFin5, isSymmDiagDominant_darcyTPFAFin5, isVertexPartition_darcyPartFin5,
    hB₂_pd, hAt₂_psd, hker_ne, ⟨hY₁_orth, rfl⟩, ⟨hY₂_orth, rfl⟩, hbdist, hwdist, hne_X⟩

/-! #### 3.2 High-Contrast 3-Cell TPFA Darcy Subdomain (Euclidean Projector Contrast Blow-Up) -/

/-- Heterogeneous interface transmissibility on `Fin 3`: `1` on `(0, 1)` and `κ` on `(1, 2)`. -/
def darcyContrastTransFin3 (κ : ℝ) (u w : Fin 3) : ℝ :=
  if (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) then 1
  else if (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1) then κ else 0
/-- Definitional expansion of `darcyContrastTransFin3`. -/
theorem darcyContrastTransFin3_def (κ : ℝ) (u w : Fin 3) :
    darcyContrastTransFin3 κ u w =
      if (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) then 1
      else if (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1) then κ else 0 := rfl
/-- Endpoint Dirichlet weights on `Fin 3`: `1` at `0` and `2`, `0` at interior cell `1`. -/
def darcyContrastDirichletFin3 (u : Fin 3) : ℝ := if u = 0 ∨ u = 2 then 1 else 0
/-- Definitional expansion of `darcyContrastDirichletFin3`. -/
theorem darcyContrastDirichletFin3_def (u : Fin 3) :
    darcyContrastDirichletFin3 u = if u = 0 ∨ u = 2 then 1 else 0 := rfl
/-- Three-cell heterogeneous TPFA Darcy matrix parameterized by channel contrast `κ` on `(1, 2)`. -/
def darcyContrastFin3 (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  tpfaDarcyMatrix (darcyContrastTransFin3 κ) darcyContrastDirichletFin3
/-- Definitional expansion of `darcyContrastFin3`. -/
theorem darcyContrastFin3_def (κ : ℝ) :
    darcyContrastFin3 κ = tpfaDarcyMatrix (darcyContrastTransFin3 κ) darcyContrastDirichletFin3 :=
  rfl

private lemma darcyContrastTransFin3_symm (κ : ℝ) (u w : Fin 3) :
    darcyContrastTransFin3 κ u w = darcyContrastTransFin3 κ w u := by
  fin_cases u <;> fin_cases w <;> simp [darcyContrastTransFin3_def]
private lemma darcyContrastTransFin3_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (u w : Fin 3) :
    0 ≤ darcyContrastTransFin3 κ u w := by
  fin_cases u <;> fin_cases w <;> simp [darcyContrastTransFin3_def, hκ]
private lemma darcyContrastDirichletFin3_nonneg (u : Fin 3) :
    0 ≤ darcyContrastDirichletFin3 u := by fin_cases u <;> simp [darcyContrastDirichletFin3_def]

/-- For `0 ≤ κ`, `darcyContrastFin3 κ` is symmetric and diagonally dominant. -/
theorem isSymmDiagDominant_darcyContrastFin3 {κ : ℝ} (hκ : 0 ≤ κ) :
    IsSymmDiagDominant (darcyContrastFin3 κ) :=
  isSymmDiagDominant_tpfaDarcyMatrix (darcyContrastTransFin3_symm κ)
    (darcyContrastTransFin3_nonneg hκ) darcyContrastDirichletFin3_nonneg
/-- For `0 < κ`, `darcyContrastFin3 κ` is symmetric positive definite. -/
theorem posDef_darcyContrastFin3 {κ : ℝ} (hκ : 0 < κ) : (darcyContrastFin3 κ).PosDef := by
  refine posDef_tpfaDarcyMatrix (darcyContrastTransFin3_symm κ)
    (darcyContrastTransFin3_nonneg hκ.le) darcyContrastDirichletFin3_nonneg fun v ↦
      ⟨0, by simp [darcyContrastDirichletFin3_def], ?_⟩
  let G := SimpleGraph.fromRel (fun a b : Fin 3 ↦ 0 < darcyContrastTransFin3 κ a b)
  have hr1 : G.Reachable 1 0 := ((SimpleGraph.fromRel_adj _ 1 0).mpr
    ⟨by decide, Or.inl (by simp [darcyContrastTransFin3_def])⟩).reachable
  have hr2 : G.Reachable 2 0 := ((SimpleGraph.fromRel_adj _ 2 1).mpr
    ⟨by decide, Or.inl (by simp [darcyContrastTransFin3_def, hκ])⟩).reachable.trans hr1
  fin_cases v <;> [exact SimpleGraph.Reachable.refl 0; exact hr1; exact hr2]

/-- Two-subdomain partition `{0}` and `{1, 2}` of `Fin 3`. -/
def darcyContrastPartFin3 : Fin 2 → Finset (Fin 3) | 0 => {0} | 1 => {1, 2}
/-- `darcyContrastPartFin3` is a disjoint vertex partition of `Fin 3`. -/
theorem isVertexPartition_darcyContrastPartFin3 : IsVertexPartition darcyContrastPartFin3 := by
  rw [isVertexPartition_iff]; refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · fin_cases v <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]
/-- For `δ = 1`, the overlapping local set of subdomain `0` in `darcyContrastFin3 κ` is `{0, 1}`. -/
theorem localFinset_darcyContrastFin3_zero (κ : ℝ) :
    localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0 = {0, 1} := by
  have hhalo : haloFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0 = {1} := by
    ext v; rw [mem_haloFinset_one]; fin_cases v <;>
      simp [darcyContrastPartFin3, darcyContrastFin3_def, tpfaDarcyMatrix_def,
        darcyContrastTransFin3_def]
  rw [localFinset_def, hhalo]; decide
/-- For `δ = 1`, the local set of subdomain `1` in `darcyContrastFin3 κ` is `{0, 1, 2}`. -/
theorem localFinset_darcyContrastFin3_one (κ : ℝ) :
    localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 1 = {0, 1, 2} := by
  have hhalo : haloFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 1 = {0} := by
    ext v; rw [mem_haloFinset_one]; fin_cases v <;>
      simp [darcyContrastPartFin3, darcyContrastFin3_def, tpfaDarcyMatrix_def,
        darcyContrastTransFin3_def]
  rw [localFinset_def, hhalo]; decide

/-- Canonical equivalence `Fin 2 ≃ ↥(localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0)`
mapping `0 ↦ 0` and `1 ↦ 1`. -/
def darcyContrastSubdomainEquivFin2 (κ : ℝ) :
    Fin 2 ≃ ↥(localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0) where
  toFun
    | 0 => ⟨0, by rw [localFinset_darcyContrastFin3_zero]; decide⟩
    | 1 => ⟨1, by rw [localFinset_darcyContrastFin3_zero]; decide⟩
  invFun x := if x.1 = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := fun ⟨v, hv⟩ ↦ by
    have hv' : v ∈ ({0, 1} : Finset (Fin 3)) := localFinset_darcyContrastFin3_zero κ ▸ hv
    fin_cases v <;> simp at hv' ⊢

private lemma darcyContrastSubdomainEquivFin2_coe_zero (κ : ℝ) :
    (darcyContrastSubdomainEquivFin2 κ 0 : Fin 3) = 0 := rfl
private lemma darcyContrastSubdomainEquivFin2_coe_one (κ : ℝ) :
    (darcyContrastSubdomainEquivFin2 κ 1 : Fin 3) = 1 := rfl

private lemma coverMult_darcyContrastFin3_of_lt_two (κ : ℝ) {v : Fin 3} (hv : v = 0 ∨ v = 1) :
    coverMult (localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1) v = 2 := by
  have hflt : Finset.univ.filter
      (fun i : Fin 2 ↦ v ∈ localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 i) =
      {0, 1} := by
    ext ⟨n, hn⟩; rw [Finset.mem_filter]; rcases hv with rfl | rfl <;> interval_cases n
    · change _ ∧ (0 : Fin 3) ∈ localFinset _ _ 1 0 ↔ _
      rw [localFinset_darcyContrastFin3_zero]; decide +revert
    · change _ ∧ (0 : Fin 3) ∈ localFinset _ _ 1 1 ↔ _
      rw [localFinset_darcyContrastFin3_one]; decide +revert
    · change _ ∧ (1 : Fin 3) ∈ localFinset _ _ 1 0 ↔ _
      rw [localFinset_darcyContrastFin3_zero]; decide +revert
    · change _ ∧ (1 : Fin 3) ∈ localFinset _ _ 1 1 ↔ _
      rw [localFinset_darcyContrastFin3_one]; decide +revert
  rw [coverMult_def, hflt]; decide

/-- Under `darcyContrastSubdomainEquivFin2 κ`, `B₀ = D₀ A₀ D₀` on subdomain `0` equals
`(1 / 4) • Matrix.of ![![2, -1], ![-1, κ + 1]]`. -/
theorem submatrix_pouLocalMatrix_darcyContrastFin3_zero (κ : ℝ) :
    (pouDiag (localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1) 0 *
        localMatrix (darcyContrastFin3 κ)
          (localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0) *
        pouDiag (localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1) 0).submatrix
      (darcyContrastSubdomainEquivFin2 κ) (darcyContrastSubdomainEquivFin2 κ) =
      (1 / 4 : ℝ) • Matrix.of ![![2, -1], ![-1, κ + 1]] := by
  have hA00 : darcyContrastFin3 κ 0 0 = 2 := by
    rw [darcyContrastFin3_def, tpfaDarcyMatrix_apply_self, sum_erase_eq_sum_ite, Fin.sum_univ_three]
    simp [darcyContrastDirichletFin3_def, darcyContrastTransFin3_def]; norm_num
  have hA01 : darcyContrastFin3 κ 0 1 = -1 := by
    rw [darcyContrastFin3_def, tpfaDarcyMatrix_apply_of_ne _ _ (by decide)]
    simp [darcyContrastTransFin3_def]
  have hA10 : darcyContrastFin3 κ 1 0 = -1 := by
    rw [darcyContrastFin3_def, tpfaDarcyMatrix_apply_of_ne _ _ (by decide)]
    simp [darcyContrastTransFin3_def]
  have hA11 : darcyContrastFin3 κ 1 1 = κ + 1 := by
    rw [darcyContrastFin3_def, tpfaDarcyMatrix_apply_self, sum_erase_eq_sum_ite, Fin.sum_univ_three]
    simp [darcyContrastDirichletFin3_def, darcyContrastTransFin3_def]; ring
  let V_loc := localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1
  let e₀ := darcyContrastSubdomainEquivFin2 κ
  have hpou : ∀ k : Fin 2, (coverMult V_loc (e₀ k).1 : ℝ)⁻¹ = (1 / 2 : ℝ) := fun k ↦ by
    fin_cases k
    · change (coverMult V_loc 0 : ℝ)⁻¹ = 1 / 2
      rw [coverMult_darcyContrastFin3_of_lt_two κ (Or.inl rfl)]; norm_num
    · change (coverMult V_loc 1 : ℝ)⁻¹ = 1 / 2
      rw [coverMult_darcyContrastFin3_of_lt_two κ (Or.inr rfl)]; norm_num
  ext i j
  change (pouDiag V_loc 0 * localMatrix (darcyContrastFin3 κ) (V_loc 0) * pouDiag V_loc 0)
    (e₀ i) (e₀ j) = _
  simp only [pouDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, localMatrix_apply, hpou,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp [e₀, darcyContrastSubdomainEquivFin2_coe_zero, hA00]; norm_num
  · simp [e₀, darcyContrastSubdomainEquivFin2_coe_zero, darcyContrastSubdomainEquivFin2_coe_one,
      hA01]; norm_num
  · simp [e₀, darcyContrastSubdomainEquivFin2_coe_zero, darcyContrastSubdomainEquivFin2_coe_one,
      hA10]; norm_num
  · simp [e₀, darcyContrastSubdomainEquivFin2_coe_one, hA11]; ring

/-- Under `darcyContrastSubdomainEquivFin2 κ`, `correctedLocalMatrix` on subdomain `0` equals
`Matrix.of ![![2, -1], ![-1, 1]]`, completely independent of the exterior channel contrast `κ`. -/
theorem submatrix_correctedLocalMatrix_darcyContrastFin3_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    (correctedLocalMatrix (darcyContrastFin3 κ) darcyContrastPartFin3 1 0).submatrix
        (darcyContrastSubdomainEquivFin2 κ) (darcyContrastSubdomainEquivFin2 κ) =
      Matrix.of ![![2, -1], ![-1, 1]] := by
  let e₀ := darcyContrastSubdomainEquivFin2 κ
  have hAt : correctedLocalMatrix (darcyContrastFin3 κ) darcyContrastPartFin3 1 0 =
      tpfaDarcyMatrix (fun u w ↦ darcyContrastTransFin3 κ u.1 w.1)
        (fun u ↦ darcyContrastDirichletFin3 u.1) :=
    correctedLocalMatrix_tpfaDarcyMatrix_eq (darcyContrastTransFin3_nonneg hκ)
      darcyContrastDirichletFin3 darcyContrastPartFin3 (by decide : 1 ≤ 1) 0
  have hsum2 : ∀ f : ↥(localFinset (darcyContrastFin3 κ) darcyContrastPartFin3 1 0) → ℝ,
      ∑ u, f u = f (e₀ 0) + f (e₀ 1) := fun f ↦ by rw [← e₀.sum_comp, Fin.sum_univ_two]
  ext i j; rw [Matrix.submatrix_apply, hAt]; by_cases hij : i = j
  · subst hij; rw [tpfaDarcyMatrix_apply_self, sum_erase_eq_sum_ite, hsum2]
    fin_cases i <;>
      simp [e₀, darcyContrastSubdomainEquivFin2_coe_zero, darcyContrastSubdomainEquivFin2_coe_one,
        darcyContrastDirichletFin3_def, darcyContrastTransFin3_def]; norm_num
  · rw [tpfaDarcyMatrix_apply_of_ne _ _ (e₀.injective.ne hij)]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      simp [e₀, darcyContrastSubdomainEquivFin2_coe_zero, darcyContrastSubdomainEquivFin2_coe_one,
        darcyContrastTransFin3_def]

private lemma qNormSq_eq_submatrix {m n : Type*} [Fintype m] [Fintype n] (e : n ≃ m)
    (M : Matrix m m ℝ) (w : m → ℝ) :
    Matrix.qNormSq M w = Matrix.qNormSq (M.submatrix e e) (w ∘ e) := by
  simp only [Matrix.qNormSq_def, Matrix.qInner_def, dotProduct, Matrix.mulVec,
    Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; rw [← e.sum_comp]

private lemma qOrthProj_mulVec_comp_equiv {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (e : n ≃ m) (M : Matrix m m ℝ) (T : Matrix m p ℝ) (v : m → ℝ) :
    (Matrix.qOrthProj M T *ᵥ v) ∘ e =
      Matrix.qOrthProj (M.submatrix e e) (T.submatrix e id) *ᵥ (v ∘ e) := by
  ext i; simp only [Function.comp_apply, Matrix.qOrthProj_def, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; rw [← e.sum_comp]

private lemma contrast_fin2_core (κ : ℝ) :
    let B2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • Matrix.of ![![2, -1], ![-1, κ + 1]]
    let At2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1]]
    let T2 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![1, 2] i)
    let u2 : Fin 2 → ℝ := ![2, -1]
    Matrix.IsQOrthonormal At2 T2 ∧
      (∀ v : Fin 2 → ℝ, Matrix.qNormSq B2 (v - Matrix.qOrthProj At2 T2 *ᵥ v) ≤
        (1 / 4 : ℝ) * Matrix.qNormSq At2 v) ∧
      Matrix.qNormSq B2 u2 = (κ + 13) / 4 ∧ (1 / 4 : ℝ) * Matrix.qNormSq At2 u2 = 13 / 4 := by
  intro B2 At2 T2 u2
  have hT2_orth : Matrix.IsQOrthonormal At2 T2 := by
    rw [Matrix.isQOrthonormal_def]; ext r s; fin_cases r; fin_cases s
    simp [At2, T2, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hPI2 : Matrix.qOrthProj At2 T2 = Matrix.of ![![0, (1 / 2 : ℝ)], ![0, 1]] := by
    rw [Matrix.qOrthProj_def]; ext i j; fin_cases j
    · fin_cases i <;>
        (simp only [At2, T2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
         ring)
    · fin_cases i <;>
        (simp only [At2, T2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
         ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  have hbound2 : ∀ v : Fin 2 → ℝ, Matrix.qNormSq B2 (v - Matrix.qOrthProj At2 T2 *ᵥ v) ≤
      (1 / 4 : ℝ) * Matrix.qNormSq At2 v := fun v ↦ by
    rw [hPI2]; simp only [Matrix.qNormSq_def, Matrix.qInner_def, B2, At2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.sub_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (v 1)]
  have hBu2 : Matrix.qNormSq B2 u2 = (κ + 13) / 4 := by
    simp only [Matrix.qNormSq_def, Matrix.qInner_def, B2, u2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hAtu2 : (1 / 4 : ℝ) * Matrix.qNormSq At2 u2 = 13 / 4 := by
    simp [Matrix.qNormSq_def, Matrix.qInner_def, At2, u2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; norm_num
  exact ⟨hT2_orth, hbound2, hBu2, hAtu2⟩

/-- **Genuine high-contrast TPFA Darcy subdomain witness (`δ = 1`) for the coarse-projector
inner-product discrepancy**: for **every** `1 ≤ κ`, on subdomain `0` (`localFinset = {0, 1}`)
of `darcyContrastFin3 κ` partitioned into `{0}` and `{1, 2}`, `B₀ = D₀ A₀ D₀` and `Atilde₀` are
positive definite (`nullComplement B₀ Atilde₀ = ⊥`) and `Matrix.qOrthProj Atilde₀ T₀` achieves
uniform bound `τ = 1 / 4`, whereas `euclidSubspaceProjMat (⊥ ⊔ I₀)` at `u` corresponding to
`(2, -1)` gives `(κ + 13) / 4 > 13 / 4`. -/
theorem errata_darcySubdomain_euclidProj_fails_conddep {κ : ℝ} (hκ : 1 ≤ κ) :
    let A := darcyContrastFin3 κ
    let V_loc := localFinset A darcyContrastPartFin3 1
    let B₀ := pouDiag V_loc 0 * localMatrix A (V_loc 0) * pouDiag V_loc 0
    let Atilde₀ := correctedLocalMatrix A darcyContrastPartFin3 1 0
    let e₀ := darcyContrastSubdomainEquivFin2 κ
    let T₀ : Matrix ↥(V_loc 0) (Fin 1) ℝ :=
      Matrix.of fun x _ ↦ (1 / Real.sqrt 2) * (![1, 2] (e₀.symm x))
    let I₀ : Submodule ℝ (↥(V_loc 0) → ℝ) := LinearMap.range T₀.mulVecLin
    let P_euclid := euclidSubspaceProjMat ((⊥ : Submodule ℝ (↥(V_loc 0) → ℝ)) ⊔ I₀)
    let u : ↥(V_loc 0) → ℝ := fun x ↦ ![2, -1] (e₀.symm x)
    A.PosDef ∧ IsSymmDiagDominant A ∧ IsVertexPartition darcyContrastPartFin3 ∧
      B₀.submatrix e₀ e₀ = (1 / 4 : ℝ) • Matrix.of ![![2, -1], ![-1, κ + 1]] ∧
      Atilde₀.submatrix e₀ e₀ = Matrix.of ![![2, -1], ![-1, 1]] ∧
      B₀.PosDef ∧ Atilde₀.PosDef ∧ nullComplement B₀ Atilde₀ = ⊥ ∧
      I₀ = Submodule.span ℝ {fun x ↦ ![1, 2] (e₀.symm x)} ∧
      IsWeightedOrthonormalBasis Atilde₀ I₀ T₀ ∧
      (∀ v ∈ LinearMap.range Atilde₀.mulVecLin,
        Matrix.qNormSq B₀ (v - Matrix.qOrthProj Atilde₀ T₀ *ᵥ v) ≤
          (1 / 4 : ℝ) * Matrix.qNormSq Atilde₀ v) ∧
      Matrix.qNormSq B₀ (u - P_euclid *ᵥ u) = (κ + 13) / 4 ∧
      (1 / 4 : ℝ) * Matrix.qNormSq Atilde₀ u = 13 / 4 ∧
      (1 / 4 : ℝ) * Matrix.qNormSq Atilde₀ u < Matrix.qNormSq B₀ (u - P_euclid *ᵥ u) := by
  intro A V_loc B₀ Atilde₀ e₀ T₀ I₀ P_euclid u
  have hκ_pos : 0 < κ := by linarith
  have hA_pd : A.PosDef := posDef_darcyContrastFin3 hκ_pos
  have hA_dd : IsSymmDiagDominant A := isSymmDiagDominant_darcyContrastFin3 hκ_pos.le
  have hB₀_sub : B₀.submatrix e₀ e₀ = (1 / 4 : ℝ) • Matrix.of ![![2, -1], ![-1, κ + 1]] :=
    submatrix_pouLocalMatrix_darcyContrastFin3_zero κ
  have hAt₀_sub : Atilde₀.submatrix e₀ e₀ = Matrix.of ![![2, -1], ![-1, 1]] :=
    submatrix_correctedLocalMatrix_darcyContrastFin3_zero hκ_pos.le
  obtain ⟨hT2_orth, hbound2, hBu2, hAtu2⟩ := contrast_fin2_core κ
  let T2 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![1, 2] i)
  have hT₀_sub : T₀.submatrix e₀ id = T2 := by ext i r; simp [T₀, T2, e₀.symm_apply_apply]
  have hu_comp : u ∘ e₀ = ![2, -1] := by ext i; simp [u, e₀.symm_apply_apply]
  have hB₀_pd : B₀.PosDef := posDef_pouDiag_mul_localMatrix_mul_pouDiag hA_pd
    (isVertexPartition_darcyContrastPartFin3.exists_mem_localFinset A 1) 0
  have hAt₀_pd : Atilde₀.PosDef := by
    dsimp only [Atilde₀, A]
    refine posDef_correctedLocalMatrix_tpfaDarcyMatrix (darcyContrastTransFin3_symm κ)
      (darcyContrastTransFin3_nonneg hκ_pos.le) darcyContrastDirichletFin3_nonneg
      darcyContrastPartFin3 (by decide : 1 ≤ 1) 0 fun x ↦ ⟨e₀ 0, ?_, ?_⟩
    · change 0 < darcyContrastDirichletFin3 0; simp [darcyContrastDirichletFin3_def]
    · obtain ⟨k, rfl⟩ := e₀.surjective x; fin_cases k
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨e₀.injective.ne (by decide),
            Or.inl (by change 0 < darcyContrastTransFin3 κ 1 0; simp [darcyContrastTransFin3_def])⟩)
  have hnull : nullComplement B₀ Atilde₀ = ⊥ := by
    rw [nullComplement_eq_ker_of_posDef hB₀_pd, ker_mulVecLin_of_posDef hAt₀_pd]
  have hT₀_orth : Matrix.IsQOrthonormal Atilde₀ T₀ := by
    rw [Matrix.isQOrthonormal_def, submatrix_transpose_mul_mul e₀, hT₀_sub, hAt₀_sub]
    exact (Matrix.isQOrthonormal_def _ T2).mp hT2_orth
  have hI₀_span : I₀ = Submodule.span ℝ {fun x ↦ ![1, 2] (e₀.symm x)} := by
    ext w
    simp only [I₀, LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨(1 / Real.sqrt 2) * c 0, ?_⟩,
      fun ⟨a, ha⟩ ↦ ⟨![Real.sqrt 2 * a], ?_⟩⟩
    · rw [← hc]; ext x
      simp only [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue,
        Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha]; ext x
      simp only [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hrange_bound : ∀ v ∈ LinearMap.range Atilde₀.mulVecLin,
      Matrix.qNormSq B₀ (v - Matrix.qOrthProj Atilde₀ T₀ *ᵥ v) ≤
        (1 / 4 : ℝ) * Matrix.qNormSq Atilde₀ v := fun v _ ↦ by
    rw [qNormSq_eq_submatrix e₀ B₀, qNormSq_eq_submatrix e₀ Atilde₀]
    have hsub_comp : (v - Matrix.qOrthProj Atilde₀ T₀ *ᵥ v) ∘ e₀ =
        (v ∘ e₀) - Matrix.qOrthProj (Atilde₀.submatrix e₀ e₀) (T₀.submatrix e₀ id) *ᵥ (v ∘ e₀) := by
      rw [← qOrthProj_mulVec_comp_equiv]; rfl
    rw [hsub_comp, hB₀_sub, hAt₀_sub, hT₀_sub]; exact hbound2 (v ∘ e₀)
  have hPu : P_euclid *ᵥ u = 0 := by
    dsimp only [P_euclid]
    rw [bot_sup_eq, hI₀_span, ← euclidOrth_iff_euclidSubspaceProjMat_mulVec_eq_zero]
    intro w hw; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp only [dotProduct]; rw [← e₀.sum_comp, Fin.sum_univ_two]; simp [u, e₀.symm_apply_apply]
  have hBu : Matrix.qNormSq B₀ (u - P_euclid *ᵥ u) = (κ + 13) / 4 := by
    rw [hPu, sub_zero, qNormSq_eq_submatrix e₀ B₀, hB₀_sub, hu_comp]; exact hBu2
  have hAtu : (1 / 4 : ℝ) * Matrix.qNormSq Atilde₀ u = 13 / 4 := by
    rw [qNormSq_eq_submatrix e₀ Atilde₀, hAt₀_sub, hu_comp]; exact hAtu2
  exact ⟨hA_pd, hA_dd, isVertexPartition_darcyContrastPartFin3, hB₀_sub, hAt₀_sub, hB₀_pd,
    hAt₀_pd, hnull, hI₀_span, ⟨hT₀_orth, rfl⟩, hrange_bound, hBu, hAtu, by linarith⟩

end DarcySubdomainErrataWitnesses

end Papers.arxiv_2603_26149
