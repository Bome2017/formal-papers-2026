module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.Defs
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Cardinal

/-!
# Local Stencils, Interpolation, and Cardinal Bases (`arXiv:2607.14057`, Section 3)

This module formalizes local stencil characteristic spacings, Conditions 1–2 for conditionally
positive definite polyharmonic spline interpolation, the shifted saddle-point linear system
$S_{k,n,m}$, the local interpolant $s_{k,n,m}[u]$, and the cardinal basis $\psi_{k,n,m,j}$ from
*"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation"*
(`arXiv:2607.14057`).

## Main declarations

* `Papers.arxiv_2607_14057.stencilMaxSpacing`, `stencilMinPosSpacing`, `stencilFillSpacing`:
  characteristic local stencil spacings (`main.tex:263–265`).
* `Papers.arxiv_2607_14057.IsCondition1`, `nat_ceil_div_two_sub_one_eq_div_two`:
  Condition 1 ($\rho$ odd positive, $m \ge \lceil \rho / 2 \rceil - 1 = \rho / 2$).
* `Papers.arxiv_2607_14057.shiftedSaddleMatrix`, `isUnit_shiftedSaddleMatrix_iff`:
  shifted saddle-point system $S_{k,n,m}$ and equivalence with polynomial unisolvence
  (`eq:InterpLinSys`, `eq:interpcond`, `eq:CPD`).
* `Papers.arxiv_2607_14057.localInterp`, `cardinalBasis`, `cardinalRelationship`:
  local polyharmonic interpolant, cardinal representation (`eq:cardinterp`), and cardinal
  saddle-point identity (`eq:cardinalrelationship`).

## Source correspondence

* `main.tex` (`\label{sec:Interpolation}`, L261–326).
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric
open scoped Matrix

/-! ### Local Stencils, Conditions 1–2, Saddle Matrix, and Cardinal Basis -/

section LocalInterpolation

/-- Maximum distance characteristic spacing $\max_{j} \|x_{k,j} - x_k\|_2$ (`main.tex:263`). -/
noncomputable def stencilMaxSpacing {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun j ↦ dist xCenter (xLoc j)) '' Set.univ)

/-- Definitional formula for `stencilMaxSpacing`. -/
theorem stencilMaxSpacing_def {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    stencilMaxSpacing xCenter xLoc = sSup ((fun j ↦ dist xCenter (xLoc j)) '' Set.univ) := by
  rfl

/-- Minimum nonzero distance characteristic spacing
$\min_{j : x_{k,j} \ne x_k} \|x_{k,j} - x_k\|_2$ (`main.tex:263`). -/
noncomputable def stencilMinPosSpacing {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ j : Fin n, xLoc j ≠ xCenter ∧ r = dist xCenter (xLoc j)}

/-- Definitional formula for `stencilMinPosSpacing`. -/
theorem stencilMinPosSpacing_def {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    stencilMinPosSpacing xCenter xLoc =
      sInf {r : ℝ | ∃ j : Fin n, xLoc j ≠ xCenter ∧ r = dist xCenter (xLoc j)} := by
  rfl

/-- Positivity of `stencilMinPosSpacing` whenever at least one stencil node differs from
`xCenter`. -/
theorem stencilMinPosSpacing_pos {d n : ℕ} {xCenter : EuclideanSpace ℝ (Fin d)}
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)} (hne : ∃ j : Fin n, xLoc j ≠ xCenter) :
    0 < stencilMinPosSpacing xCenter xLoc := by
  classical
  let S : Finset ℝ :=
    (Finset.univ.filter fun j : Fin n ↦ xLoc j ≠ xCenter).image fun j ↦ dist xCenter (xLoc j)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨dist xCenter (xLoc j),
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩⟩
  have hset : {r : ℝ | ∃ j : Fin n, xLoc j ≠ xCenter ∧ r = dist xCenter (xLoc j)} =
      (S : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    tauto
  rw [stencilMinPosSpacing_def, hset]
  have hmem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  have heq : sInf (S : Set ℝ) = S.min' hSne :=
    le_antisymm (csInf_le S.finite_toSet.bddBelow hmem)
      (le_csInf hSne fun x hx ↦ Finset.min'_le S x hx)
  rw [heq]
  obtain ⟨j, hj, hdist⟩ := Finset.mem_image.mp hmem
  rw [← hdist]
  exact dist_pos.mpr ((Finset.mem_filter.mp hj).2).symm

/-- Stencil fill-type spacing $\max_j \min_{i \ne j} \|x_{k,i} - x_{k,j}\|_2$ (`main.tex:265`). -/
noncomputable def stencilFillSpacing {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ j : Fin n,
    r = sInf {s : ℝ | ∃ i : Fin n, i ≠ j ∧ s = dist (xLoc i) (xLoc j)}}

/-- Definitional formula for `stencilFillSpacing`. -/
theorem stencilFillSpacing_def {d n : ℕ} (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    stencilFillSpacing xLoc = sSup {r : ℝ | ∃ j : Fin n,
      r = sInf {s : ℝ | ∃ i : Fin n, i ≠ j ∧ s = dist (xLoc i) (xLoc j)}} := by
  rfl

/-- Homogeneity of `stencilMinPosSpacing` under positive radial rescaling
$x_{k,j}(h) = x_k + h v_j$. -/
theorem stencilMinPosSpacing_add_smul {d n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    stencilMinPosSpacing xCenter (fun j ↦ xCenter + h • v j) =
      h * stencilMinPosSpacing 0 v := by
  classical
  have hset :
      {r : ℝ | ∃ j : Fin n, xCenter + h • v j ≠ xCenter ∧
        r = dist xCenter (xCenter + h • v j)} =
        (fun t : ℝ ↦ h * t) '' {t : ℝ | ∃ j : Fin n, v j ≠ 0 ∧ t = dist 0 (v j)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hvj : v j ≠ 0 := fun h0 ↦ hj (by simp [h0])
      refine ⟨dist 0 (v j), ⟨j, hvj, rfl⟩, ?_⟩
      simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hh.le]
    · rintro ⟨t, ⟨j, hvj, rfl⟩, rfl⟩
      refine ⟨j, ?_, ?_⟩
      · intro heq
        apply hvj
        have hs : h • v j = 0 := by simpa using congrArg (· - xCenter) heq
        exact (smul_eq_zero.mp hs).resolve_left hh.ne'
      · simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hh.le]
  rw [stencilMinPosSpacing_def, stencilMinPosSpacing_def, hset]
  let T : Set ℝ := {t : ℝ | ∃ j : Fin n, v j ≠ 0 ∧ t = dist 0 (v j)}
  by_cases hT : T.Nonempty
  · have hfin : T.Finite := by
      refine (Set.finite_range fun j : Fin n ↦ dist 0 (v j)).subset ?_
      rintro t ⟨j, -, rfl⟩
      exact ⟨j, rfl⟩
    let S : Finset ℝ := hfin.toFinset
    have hSne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hT
      exact ⟨t, hfin.mem_toFinset.mpr ht⟩
    have hsInf_eq : sInf T = S.min' hSne := by
      refine le_antisymm (csInf_le hfin.bddBelow (hfin.mem_toFinset.mp (S.min'_mem hSne))) ?_
      exact le_csInf hT fun x hx ↦ S.min'_le x (hfin.mem_toFinset.mpr hx)
    have hmem_sInf : sInf T ∈ T := by
      rw [hsInf_eq]
      exact hfin.mem_toFinset.mp (S.min'_mem hSne)
    refine le_antisymm ?_ ?_
    · exact csInf_le (hfin.image (fun t : ℝ ↦ h * t)).bddBelow ⟨sInf T, hmem_sInf, rfl⟩
    · refine le_csInf (hT.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hfin.bddBelow ht) hh.le
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    change sInf ((fun t : ℝ ↦ h * t) '' T) = h * sInf T
    rw [hT, Set.image_empty, Real.sInf_empty, mul_zero]

/-- **Condition 1 (`main.tex:277, 295`)**: the polyharmonic kernel $\varphi(r) = r^\rho$ has odd
positive integer order $\rho$ and augmentation degree
$m \ge \lceil \rho / 2 \rceil - 1 = \rho / 2$. -/
def IsCondition1 (ρ m : ℕ) : Prop :=
  Odd ρ ∧ 0 < ρ ∧ ρ / 2 ≤ m

/-- Definitional formula for `IsCondition1`. -/
theorem isCondition1_def (ρ m : ℕ) :
    IsCondition1 ρ m ↔ Odd ρ ∧ 0 < ρ ∧ ρ / 2 ≤ m := Iff.rfl

@[simp, grind =]
theorem isCondition1_iff (ρ m : ℕ) :
    IsCondition1 ρ m ↔ Odd ρ ∧ 0 < ρ ∧ ρ / 2 ≤ m := Iff.rfl

/-- Ceiling-degree characterization for odd $\rho$: $\lceil \rho / 2 \rceil - 1 = \rho / 2$. -/
theorem nat_ceil_div_two_sub_one_eq_div_two {ρ : ℕ} (hρ : Odd ρ) :
    Nat.ceil ((ρ : ℝ) / 2) - 1 = ρ / 2 := by
  obtain ⟨k, rfl⟩ := hρ
  have h1 : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + (1 / 2 : ℝ) := by push_cast; ring
  have hceil : Nat.ceil (((2 * k + 1 : ℕ) : ℝ) / 2) = k + 1 := by
    rw [h1, Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    push_cast
    constructor <;> linarith
  rw [hceil]
  omega

/-- The local kernel basis function $\phi_{k,n,j}(\mathbf{x}) = \varphi(\|\mathbf{x} -
\mathbf{x}_{k,j}\|_2)$ (`main.tex:273`). -/
noncomputable def kernelBasis {d : ℕ} (ρ : ℕ)
    (center z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.polyharmonicKernel ρ z center

/-- Definitional formula for `kernelBasis`. -/
theorem kernelBasis_def {d : ℕ} (ρ : ℕ) (center z : EuclideanSpace ℝ (Fin d)) :
    kernelBasis ρ center z = RadialBasis.polyharmonicKernel ρ z center := by rfl

/-- Shifted monomial basis element $\pi_{k,\boldsymbol{\alpha}}(\mathbf{x}) =
(\mathbf{x} - \mathbf{x}_k)^{\boldsymbol{\alpha}}$ (`main.tex:283`). -/
def shiftedMonomial {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.centeredMonomial d xCenter α z

/-- Definitional formula for `shiftedMonomial`. -/
theorem shiftedMonomial_def {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shiftedMonomial xCenter α z = RadialBasis.centeredMonomial d xCenter α z := by rfl

@[simp, grind =]
theorem shiftedMonomial_apply {d : ℕ} (xCenter : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shiftedMonomial xCenter α z = ∏ j : Fin d, (z j - xCenter j) ^ (α j) := by
  rw [shiftedMonomial_def, RadialBasis.centeredMonomial_def, RadialBasis.euclideanMonomial_def]
  rfl

/-- Polynomial unisolvence is invariant under translating stencil nodes by `xCenter`. -/
theorem isPolyUnisolventOn_sub_const {d m n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    RadialBasis.IsPolyUnisolventOn d m (fun j ↦ xLoc j - xCenter) ↔
      RadialBasis.IsPolyUnisolventOn d m xLoc := by
  simpa [sub_eq_add_neg] using
    (RadialBasis.isPolyUnisolventOn_comp_linearEquiv_add (d := d) (deg := m)
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) (-xCenter) (x := xLoc))

/-- Local RBF-kernel block $\Phi_{k,n}$ of `S_{k,n,m}` (`main.tex:311`). -/
noncomputable def shiftedKernelMatrix {d n : ℕ} (ρ : ℕ)
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  RadialBasis.phsKernelMatrix ρ xLoc

/-- Definitional formula for `shiftedKernelMatrix`. -/
theorem shiftedKernelMatrix_def {d n : ℕ} (ρ : ℕ)
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    shiftedKernelMatrix ρ xLoc = RadialBasis.phsKernelMatrix ρ xLoc := by rfl

/-- Shifted polynomial evaluation block $[P_{k,n,m}]_{il} =
(\mathbf{x}_{k,i} - \mathbf{x}_k)^{\boldsymbol{\alpha}_l}$ (`main.tex:311`). -/
noncomputable def shiftedPolyMatrix (d m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin (multiIndexCount d m)) ℝ :=
  Matrix.of fun i l ↦ shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 (xLoc i)

/-- Definitional formula for `shiftedPolyMatrix`. -/
theorem shiftedPolyMatrix_def (d m : ℕ) {n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    shiftedPolyMatrix d m xCenter xLoc =
      Matrix.of fun i l ↦ shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 (xLoc i) := by
  rfl

/-- Partitioned shifted saddle-point matrix $S_{k,n,m}$ (`eq:InterpLinSys`, `main.tex:309`). -/
noncomputable def shiftedSaddleMatrix (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n ⊕ Fin (multiIndexCount d m)) (Fin n ⊕ Fin (multiIndexCount d m)) ℝ :=
  Matrix.fromBlocks (shiftedKernelMatrix ρ xLoc) (shiftedPolyMatrix d m xCenter xLoc)
    (shiftedPolyMatrix d m xCenter xLoc)ᵀ 0

/-- Definitional formula for `shiftedSaddleMatrix`. -/
theorem shiftedSaddleMatrix_def (d ρ m : ℕ) {n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    shiftedSaddleMatrix d ρ m xCenter xLoc =
      Matrix.fromBlocks (shiftedKernelMatrix ρ xLoc) (shiftedPolyMatrix d m xCenter xLoc)
        (shiftedPolyMatrix d m xCenter xLoc)ᵀ 0 := by
  rfl

/-- Equivalence identifying `shiftedSaddleMatrix` with `RadialBasis.phsSaddleMatrix` on the
translated stencil `fun j ↦ xLoc j - xCenter` modulo `gradedMultiIndexEquiv d m`. -/
theorem shiftedSaddleMatrix_eq_reindex (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) :
    shiftedSaddleMatrix d ρ m xCenter xLoc =
      (RadialBasis.phsSaddleMatrix d ρ m (fun j ↦ xLoc j - xCenter)).submatrix
        (Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m))
        (Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m)) := by
  ext a b
  rw [shiftedSaddleMatrix_def, RadialBasis.phsSaddleMatrix_def, Matrix.submatrix_apply]
  cases a <;> cases b <;>
    simp [shiftedKernelMatrix_def, shiftedPolyMatrix_def,
      RadialBasis.polyharmonicKernel_def, RadialBasis.euclideanMonomial_def,
      sub_sub_sub_cancel_right]

/-- Shifted saddle-point existence and uniqueness (`eq:interpcond`, `eq:CPD`, `main.tex:299`):
under Condition 1 and node injectivity, $S_{k,n,m}$ is invertible if and only if $\mathcal{N}_{k,n}$
satisfies Condition 2 (`IsPolyUnisolventOn d m xLoc`). -/
theorem isUnit_shiftedSaddleMatrix_iff {d ρ m n : ℕ} (h1 : IsCondition1 ρ m)
    {xCenter : EuclideanSpace ℝ (Fin d)} {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective xLoc) :
    IsUnit (shiftedSaddleMatrix d ρ m xCenter xLoc) ↔
      RadialBasis.IsPolyUnisolventOn d m xLoc := by
  let e := Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m)
  have hunit_eq : IsUnit (shiftedSaddleMatrix d ρ m xCenter xLoc) ↔
      IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun j ↦ xLoc j - xCenter)) := by
    rw [shiftedSaddleMatrix_eq_reindex, Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self e]
  have hinj_sub : Function.Injective (fun j ↦ xLoc j - xCenter) := fun i j hij ↦
    hinj (sub_left_inj.mp hij)
  rw [hunit_eq,
    RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn h1.2.1 h1.2.2 hinj_sub,
    isPolyUnisolventOn_sub_const]

/-- Local kernel-based interpolant $s_{k,n,m}[u]$ centered at `xCenter` on stencil `xLoc`
(`main.tex:289`). -/
noncomputable def localInterp (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.polyharmonicInterpolant d ρ m (fun j ↦ xLoc j - xCenter)
    (fun w ↦ u (w + xCenter)) (z - xCenter)

/-- Definitional formula for `localInterp`. -/
theorem localInterp_def (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    localInterp d ρ m xCenter xLoc u z =
      RadialBasis.polyharmonicInterpolant d ρ m (fun j ↦ xLoc j - xCenter)
        (fun w ↦ u (w + xCenter)) (z - xCenter) := by rfl

/-- Local cardinal basis function $\psi_{k,n,m,j}(\mathbf{x})$ centered at `xCenter` on stencil
`xLoc` (`eq:cardinterp`, `main.tex:315`). -/
noncomputable def cardinalBasis (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin n) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.phsCardinalBasis d ρ m (fun i ↦ xLoc i - xCenter) j (z - xCenter)

/-- Definitional formula for `cardinalBasis`. -/
theorem cardinalBasis_def (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin n) (z : EuclideanSpace ℝ (Fin d)) :
    cardinalBasis d ρ m xCenter xLoc j z =
      RadialBasis.phsCardinalBasis d ρ m (fun i ↦ xLoc i - xCenter) j (z - xCenter) := by rfl

/-- Cardinal representation of the local interpolant (`eq:cardinterp`, `main.tex:315`):
$s_{k,n,m}[u](\mathbf{x}) = \sum_{j=1}^n \psi_{k,n,m,j}(\mathbf{x}) u(\mathbf{x}_{k,j})$. -/
theorem localInterp_eq_sum_cardinalBasis (d ρ m : ℕ) {n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    localInterp d ρ m xCenter xLoc u z =
      ∑ j : Fin n, cardinalBasis d ρ m xCenter xLoc j z * u (xLoc j) := by
  rw [localInterp_def, RadialBasis.polyharmonicInterpolant_eq_sum_cardinalBasis]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_add_cancel, cardinalBasis_def, mul_comm]

/-- Kronecker-delta cardinal property $\psi_{k,n,m,j}(\mathbf{x}_{k,i}) = \delta_{ij}$
(`main.tex:319`). -/
@[simp]
theorem cardinalBasis_node {d ρ m n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)))
    (i j : Fin n) :
    cardinalBasis d ρ m xCenter xLoc j (xLoc i) = if i = j then 1 else 0 := by
  rw [cardinalBasis_def]
  exact RadialBasis.phsCardinalBasis_node hunit j i

/-- Interpolation conditions $s_{k,n,m}[u](\mathbf{x}_{k,j}) = u(\mathbf{x}_{k,j})$
(`eq:interpcond`, `main.tex:293`). -/
@[simp]
theorem localInterp_node {d ρ m n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin n) :
    localInterp d ρ m xCenter xLoc u (xLoc j) = u (xLoc j) := by
  rw [localInterp_def]
  simpa using RadialBasis.polyharmonicInterpolant_node hunit (fun w ↦ u (w + xCenter)) j

/-- Polynomial reproduction for `localInterp`: if $p \in \Pi_m(\mathbb{R}^d)$, then
$s_{k,n,m}[p] = p$ identically. -/
theorem localInterp_eq_of_mem_euclideanPolySubspace {d ρ m n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace d m)
    (z : EuclideanSpace ℝ (Fin d)) :
    localInterp d ρ m xCenter xLoc p z = p z := by
  have hp_shift : (fun w ↦ p (w + xCenter)) ∈ RadialBasis.euclideanPolySubspace d m :=
    RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp LinearMap.id xCenter
  rw [localInterp_def,
    RadialBasis.polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp_shift
      (z - xCenter),
    sub_add_cancel]

/-- Additivity of `localInterp` in the target function `u`. -/
theorem localInterp_add (d ρ m : ℕ) {n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    localInterp d ρ m xCenter xLoc (fun w ↦ u w + v w) z =
      localInterp d ρ m xCenter xLoc u z + localInterp d ρ m xCenter xLoc v z := by
  simp only [localInterp_eq_sum_cardinalBasis, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `localInterp` in `u`. -/
theorem localInterp_smul (d ρ m : ℕ) {n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    (xLoc : Fin n → EuclideanSpace ℝ (Fin d)) (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    localInterp d ρ m xCenter xLoc (fun w ↦ a * u w) z =
      a * localInterp d ρ m xCenter xLoc u z := by
  simp only [localInterp_eq_sum_cardinalBasis, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Cardinal relationship (`eq:cardinalrelationship`, `main.tex:323`)**: the cardinal basis
functions and their Lagrange multipliers solve
$S_{k,n,m} [\boldsymbol{\psi}_{k,n,m}(\mathbf{x}); \boldsymbol{\xi}_{k,n,m}(\mathbf{x})] =
  [\boldsymbol{\phi}_{k,n}(\mathbf{x}); \boldsymbol{\pi}_{k,m}(\mathbf{x})]$. -/
theorem cardinalRelationship {d ρ m n : ℕ} (xCenter : EuclideanSpace ℝ (Fin d))
    {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (shiftedSaddleMatrix d ρ m xCenter xLoc))
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ (ψ : Fin n → ℝ) (ξ : Fin (multiIndexCount d m) → ℝ),
      shiftedSaddleMatrix d ρ m xCenter xLoc *ᵥ Sum.elim ψ ξ =
        Sum.elim (fun i ↦ kernelBasis ρ (xLoc i) z)
          (fun l ↦ shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 z) ∧
      ∀ j : Fin n, ψ j = cardinalBasis d ρ m xCenter xLoc j z := by
  let S := shiftedSaddleMatrix d ρ m xCenter xLoc
  let rhs : Fin n ⊕ Fin (multiIndexCount d m) → ℝ :=
    Sum.elim (fun i ↦ kernelBasis ρ (xLoc i) z)
      (fun l ↦ shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 z)
  let sol := S⁻¹ *ᵥ rhs
  refine ⟨fun j ↦ sol (Sum.inl j), fun l ↦ sol (Sum.inr l), ?_, fun j ↦ ?_⟩
  · have helim : Sum.elim (fun j ↦ sol (Sum.inl j)) (fun l ↦ sol (Sum.inr l)) = sol := by
      ext k; cases k <;> rfl
    rw [helim]
    dsimp [sol]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · let e := Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m)
    have hunit_phs : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)) := by
      rw [shiftedSaddleMatrix_eq_reindex, Matrix.isUnit_iff_isUnit_det,
        Matrix.det_submatrix_equiv_self e] at hunit
      exact (Matrix.isUnit_iff_isUnit_det _).mpr hunit
    have hmul : S *ᵥ sol = rhs := by
      dsimp [sol]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    have hcard : cardinalBasis d ρ m xCenter xLoc j z =
        ∑ i : Fin n,
          RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j (Sum.inl i) *
            kernelBasis ρ (xLoc i) z +
        ∑ l : Fin (multiIndexCount d m),
          RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j
            (Sum.inr (gradedMultiIndexEquiv d m l)) *
            shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 z := by
      rw [cardinalBasis_def, RadialBasis.phsCardinalBasis_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [kernelBasis_def, RadialBasis.polyharmonicKernel_def, sub_sub_sub_cancel_right]
      · rw [← Equiv.sum_comp (gradedMultiIndexEquiv d m)]
        rfl
    rw [hcard]
    let cvec : Fin n ⊕ Fin (multiIndexCount d m) → ℝ :=
      fun k ↦ RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j (e k)
    have hSc : S *ᵥ cvec = Sum.elim (Pi.single j 1) 0 := by
      have hsub := RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit_phs j
      ext a
      have ha : (S *ᵥ cvec) a =
          (RadialBasis.phsSaddleMatrix d ρ m (fun a ↦ xLoc a - xCenter) *ᵥ
            RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j) (e a) := by
        dsimp [S]
        rw [shiftedSaddleMatrix_eq_reindex]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, cvec]
        exact Equiv.sum_comp e fun y ↦
          RadialBasis.phsSaddleMatrix d ρ m (fun j ↦ xLoc j - xCenter) (e a) y *
            RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j y
      rw [ha, hsub]
      cases a <;> simp [e]
    have hdual : sol ⬝ᵥ (S *ᵥ cvec) = cvec ⬝ᵥ (S *ᵥ sol) := by
      calc
        sol ⬝ᵥ (S *ᵥ cvec) = (sol ᵥ* S) ⬝ᵥ cvec := Matrix.dotProduct_mulVec sol S cvec
        _ = (Sᵀ *ᵥ sol) ⬝ᵥ cvec := by rw [Matrix.mulVec_transpose]
        _ = (S *ᵥ sol) ⬝ᵥ cvec := by
          have hsymm : S.IsSymm := by
            dsimp [S]
            rw [shiftedSaddleMatrix_eq_reindex]
            ext a b
            have hs := RadialBasis.isSymm_phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)
            exact hs.apply (e a) (e b)
          rw [hsymm]
        _ = cvec ⬝ᵥ (S *ᵥ sol) := dotProduct_comm _ _
    rw [hSc, hmul] at hdual
    have hlhs :
        sol ⬝ᵥ Sum.elim (Pi.single j (1 : ℝ)) (0 : Fin (multiIndexCount d m) → ℝ) =
          sol (Sum.inl j) := by
      simp [dotProduct, Pi.single_apply]
    rw [hlhs] at hdual
    simpa [dotProduct, cvec, rhs, e, Fintype.sum_sum_type] using hdual

/-- **Nearest-neighbor ordered stencil (`main.tex:263`)**: `stencilIdx k` injects `Fin n` into
`Fin N` such that the selected points are ordered by nondecreasing Euclidean distance from
`xNodes k`, and every unselected node in `xNodes` is at least as far from `xNodes k` as every
selected node. -/
def IsNearestNeighborStencil {d N n : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) : Prop :=
  Function.Injective (stencilIdx k) ∧
    (∀ i j : Fin n, i < j →
      dist (xNodes k) (xNodes (stencilIdx k i)) ≤ dist (xNodes k) (xNodes (stencilIdx k j))) ∧
    (∀ (i : Fin N) (j : Fin n), i ∉ Set.range (stencilIdx k) →
      dist (xNodes k) (xNodes (stencilIdx k j)) ≤ dist (xNodes k) (xNodes i))

/-- Definitional characterization of `IsNearestNeighborStencil`. -/
theorem isNearestNeighborStencil_def {d N n : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) :
    IsNearestNeighborStencil xNodes stencilIdx k ↔
      Function.Injective (stencilIdx k) ∧
        (∀ i j : Fin n, i < j →
          dist (xNodes k) (xNodes (stencilIdx k i)) ≤
            dist (xNodes k) (xNodes (stencilIdx k j))) ∧
        (∀ (i : Fin N) (j : Fin n), i ∉ Set.range (stencilIdx k) →
          dist (xNodes k) (xNodes (stencilIdx k j)) ≤ dist (xNodes k) (xNodes i)) :=
  Iff.rfl

/-- Characterization of `IsNearestNeighborStencil`. -/
@[simp, grind =]
theorem isNearestNeighborStencil_iff {d N n : ℕ} {xNodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N} :
    IsNearestNeighborStencil xNodes stencilIdx k ↔
      Function.Injective (stencilIdx k) ∧
        (∀ i j : Fin n, i < j →
          dist (xNodes k) (xNodes (stencilIdx k i)) ≤
            dist (xNodes k) (xNodes (stencilIdx k j))) ∧
        (∀ (i : Fin N) (j : Fin n), i ∉ Set.range (stencilIdx k) →
          dist (xNodes k) (xNodes (stencilIdx k j)) ≤ dist (xNodes k) (xNodes i)) :=
  Iff.rfl

/-- In any nonempty nearest-neighbor stencil of distinct nodes, index `0` is the center node `k`
itself (`main.tex:263`). -/
theorem stencilIdx_zero_eq_of_isNearestNeighborStencil {d N n : ℕ} (hn : 0 < n)
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xNodes)
    {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N}
    (hnn : IsNearestNeighborStencil xNodes stencilIdx k) :
    stencilIdx k ⟨0, hn⟩ = k := by
  let j₀ : Fin n := ⟨0, hn⟩
  by_cases hk_mem : k ∈ Set.range (stencilIdx k)
  · obtain ⟨j, hj⟩ := hk_mem
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hlt
    · have hj' : j = j₀ := Fin.ext hj0
      subst hj'
      exact hj
    · have hle := hnn.2.1 j₀ j hlt
      rw [hj, dist_self] at hle
      have hdist0 : dist (xNodes k) (xNodes (stencilIdx k j₀)) = 0 :=
        le_antisymm hle dist_nonneg
      exact hinj (dist_eq_zero.mp hdist0).symm
  · have hle := hnn.2.2 k j₀ hk_mem
    rw [dist_self] at hle
    have hdist0 : dist (xNodes k) (xNodes (stencilIdx k j₀)) = 0 :=
      le_antisymm hle dist_nonneg
    exact hinj (dist_eq_zero.mp hdist0).symm

/-- For a nearest-neighbor stencil with `2 ≤ n` on distinct nodes, the minimum positive spacing
$h_{k,n}$ equals the distance from $\mathbf{x}_k$ to its first non-center neighbor
$\mathbf{x}_{k,1}$ (`main.tex:263`). -/
theorem stencilMinPosSpacing_eq_dist_one_of_isNearestNeighborStencil {d N n : ℕ} (hn : 2 ≤ n)
    {xNodes : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective xNodes)
    {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N}
    (hnn : IsNearestNeighborStencil xNodes stencilIdx k) :
    stencilMinPosSpacing (xNodes k) (fun j ↦ xNodes (stencilIdx k j)) =
      dist (xNodes k) (xNodes (stencilIdx k ⟨1, by omega⟩)) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀ : stencilIdx k j₀ = k :=
    stencilIdx_zero_eq_of_isNearestNeighborStencil (by omega) hinj hnn
  have hj₁_ne : xNodes (stencilIdx k j₁) ≠ xNodes k := by
    intro heq
    have h10 : j₁ = j₀ := hnn.1 ((hinj heq).trans hj₀.symm)
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h10
    omega
  rw [stencilMinPosSpacing_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨j, -, rfl⟩; exact dist_nonneg⟩ ⟨j₁, hj₁_ne, rfl⟩
  · refine le_csInf ⟨dist (xNodes k) (xNodes (stencilIdx k j₁)), ⟨j₁, hj₁_ne, rfl⟩⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    have hj_ne0 : j ≠ j₀ := by
      rintro rfl
      exact hj (by rw [hj₀])
    have h1j : j₁ ≤ j := by
      change 1 ≤ j.1
      have hj0' : j.1 ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
      omega
    rcases eq_or_lt_of_le h1j with rfl | hlt
    · exact le_rfl
    · exact hnn.2.1 j₁ j hlt

/-- **Existence and uniqueness of shifted saddle-point coefficients (`eq:InterpLinSys`,
`eq:interpcond`, `eq:CPD`, `main.tex:299–303`)**: when $S_{k,n,m}$ is invertible, there exist unique
vectors $\boldsymbol{\lambda}_{k,n,m}[u]$ and $\boldsymbol{\gamma}_{k,n,m}[u]$ solving
$S_{k,n,m} [\boldsymbol{\lambda}; \boldsymbol{\gamma}] = [\mathbf{u}_{k,n}; \mathbf{0}]$. -/
theorem existsUnique_shiftedSaddleMatrix_sol {d ρ m n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (hunit : IsUnit (shiftedSaddleMatrix d ρ m xCenter xLoc))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃! sol : Fin n ⊕ Fin (multiIndexCount d m) → ℝ,
      shiftedSaddleMatrix d ρ m xCenter xLoc *ᵥ sol =
        Sum.elim (fun j ↦ u (xLoc j)) (0 : Fin (multiIndexCount d m) → ℝ) := by
  let S := shiftedSaddleMatrix d ρ m xCenter xLoc
  let rhs : Fin n ⊕ Fin (multiIndexCount d m) → ℝ :=
    Sum.elim (fun j ↦ u (xLoc j)) (0 : Fin (multiIndexCount d m) → ℝ)
  refine ⟨S⁻¹ *ᵥ rhs, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
    rw [hy, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Explicit kernel-plus-polynomial expansion of `localInterp` in terms of the unique solution
$(\boldsymbol{\lambda}_{k,n,m}[u], \boldsymbol{\gamma}_{k,n,m}[u])$ to `\eqref{eq:InterpLinSys}`
(`main.tex:289`). -/
theorem localInterp_eq_kernel_add_poly {d ρ m n : ℕ}
    (xCenter : EuclideanSpace ℝ (Fin d)) {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (shiftedSaddleMatrix d ρ m xCenter xLoc))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ (lam : Fin n → ℝ) (gam : Fin (multiIndexCount d m) → ℝ),
      shiftedSaddleMatrix d ρ m xCenter xLoc *ᵥ Sum.elim lam gam =
        Sum.elim (fun j ↦ u (xLoc j)) (0 : Fin (multiIndexCount d m) → ℝ) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        localInterp d ρ m xCenter xLoc u z =
          ∑ j : Fin n, lam j * kernelBasis ρ (xLoc j) z +
            ∑ l : Fin (multiIndexCount d m),
              gam l * shiftedMonomial xCenter (gradedMultiIndexEquiv d m l).1 z := by
  let e := Equiv.sumCongr (Equiv.refl (Fin n)) (gradedMultiIndexEquiv d m)
  have hunit_phs : IsUnit (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter)) := by
    rw [shiftedSaddleMatrix_eq_reindex, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self e] at hunit
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hunit
  let c := RadialBasis.phsCoeffs d ρ m (fun i ↦ xLoc i - xCenter) (fun w ↦ u (w + xCenter))
  let lam : Fin n → ℝ := fun j ↦ c (Sum.inl j)
  let gam : Fin (multiIndexCount d m) → ℝ := fun l ↦ c (Sum.inr (gradedMultiIndexEquiv d m l))
  refine ⟨lam, gam, ?_, fun z ↦ ?_⟩
  · have hmul := RadialBasis.phsSaddleMatrix_mulVec_phsCoeffs hunit_phs (fun w ↦ u (w + xCenter))
    ext a
    have ha : (shiftedSaddleMatrix d ρ m xCenter xLoc *ᵥ Sum.elim lam gam) a =
        (RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter) *ᵥ c) (e a) := by
      rw [shiftedSaddleMatrix_eq_reindex, Matrix.mulVec, dotProduct]
      simp only [Matrix.submatrix_apply]
      have helim : ∀ y : Fin n ⊕ Fin (multiIndexCount d m), Sum.elim lam gam y = c (e y) := by
        rintro (j | l) <;> rfl
      simp_rw [helim]
      exact Equiv.sum_comp e fun y ↦
        RadialBasis.phsSaddleMatrix d ρ m (fun i ↦ xLoc i - xCenter) (e a) y * c y
    rw [ha, hmul]
    cases a with
    | inl j => simp [e]
    | inr l => simp [e]
  · rw [localInterp_def, RadialBasis.polyharmonicInterpolant_def]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [lam, c]
      simp [kernelBasis_def, RadialBasis.polyharmonicKernel_def, sub_sub_sub_cancel_right]
    · rw [← Equiv.sum_comp (gradedMultiIndexEquiv d m)]
      rfl

end LocalInterpolation

end Papers.arxiv_2607_14057
