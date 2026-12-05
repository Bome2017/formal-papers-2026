module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mian Xie, Pedro Navas, Susana López-Querol,
   "An implicit locking-free B-spline Material Point Method for large strain geotechnical
   modelling", arXiv:2609.26104v1, https://arxiv.org/abs/2609.26104v1, DOI:
   https://doi.org/10.1002/nag.3599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# B-Spline Shape Functions, Tensor-Product Gradients, and Connectivity Equivalence for BSMPM

This module formalizes the univariate and 2-D tensor-product B-spline shape functions, analytic
derivatives, particle-to-grid (P2G) and grid-to-particle (G2P) transfers, and connectivity
algorithm equivalences for the B-spline Material Point Method (BSMPM) of Xie, Navas, and
López-Querol (`arXiv:2609.26104`, Section 2.1 and Appendix A):

1. **Univariate B-spline derivatives on `BSpline.basis`**: explicit zero-denominator-guarded
   derivative recursion `BSplineMPM.basisDeriv`, bridge `BSplineMPM.basisDeriv_eq_zBasisDeriv` to
   `BSpline.zBasisDeriv`, interior two-sided and global right analytic derivatives
   (`BSplineMPM.hasDerivAt_basis_of_mem_Ioo`, `BSplineMPM.hasDerivWithinAt_Ici_basis`), compact
   half-open support vanishing, and the partition-of-unity derivative identity
   `BSplineMPM.sum_basisDeriv_eq_zero`.
2. **2-D tensor-product shape functions, gradients, and P2G / G2P interpolation**: row-major
   linearization `BSplineMPM.nodeIdxEquiv` and 1-based display index `BSplineMPM.nodeOneBasedIdx`,
   tensor-product shape functions `BSplineMPM.shapeFun2D` and gradients `BSplineMPM.shapeGrad2D`
   on `EuclideanSpace ℝ (Fin 2)`, nonnegativity, upper bound by `1`, 2-D partition of unity,
   zero-sum gradient identity, exact Fréchet derivative `BSplineMPM.hasFDerivAt_shapeFun2D`,
   G2P displacement interpolation `BSplineMPM.interpDispl` with constant-field reproduction, and
   P2G lumped nodal mass `BSplineMPM.lumpedNodalMass` with global mass conservation and positivity.
3. **Connectivity algorithm equivalence and boundary sharpness**: exact unconditional equivalence
   `BSplineMPM.p2NGlobal_eq_p2NEfficient` between the global non-zero search (`p2NGlobal`) and the
   chopped 1-D product (`p2NEfficient`), active-window containment and open-patch equality
   `BSplineMPM.p2NGlobal_eq_p2NPatch_of_mem_openPatch` with cardinality `(q + 1)^2` (`9` for
   quadratic, `16` for cubic), linearized `[A, B, C]` / `[A, B, C, D]` formulas
   (`BSplineMPM.p2NLinearizedQuad`, `BSplineMPM.p2NLinearizedCubic`), and sharpness witnesses on
   interior and boundary knot lines (`BSplineMPM.exists_interior_knot_card_activeIdx1D_lt`,
   `BSplineMPM.exists_interior_knot_p2NGlobal_ne_p2NLinearizedQuad`,
   `BSplineMPM.exists_boundary_knot_deriv_dropped_by_activeIdx1D`).
4. **Concrete Fig. 1 quadratic benchmark**: open knot vectors `BSplineMPM.fig1KnotX` and
   `BSplineMPM.fig1KnotY`, proofs of `BSpline.IsSimpleOpenKnot`, exact recovery of the 1-based
   internal patch connectivity `{7, 8, 9, 12, 13, 14, 17, 18, 19}` and external patch connectivity
   `{18, 19, 20, 23, 24, 25, 28, 29, 30}`, a Fig. 1 P2G/G2P conservation witness, and a cubic
   open-patch non-vacuity benchmark.

## Main declarations

* `BSplineMPM.basisDeriv`, `BSplineMPM.basisDeriv_eq_zBasisDeriv`,
  `BSplineMPM.hasDerivAt_basis_of_mem_Ioo`, `BSplineMPM.hasDerivWithinAt_Ici_basis`,
  `BSplineMPM.basisDeriv_eq_zero_of_not_mem_Ico`, `BSplineMPM.sum_basisDeriv_eq_zero`
* `BSplineMPM.nodeIdxEquiv`, `BSplineMPM.nodeOneBasedIdx`, `BSplineMPM.shapeFun2D`,
  `BSplineMPM.shapeGradX2D`, `BSplineMPM.shapeGradY2D`, `BSplineMPM.shapeGrad2D`,
  `BSplineMPM.shapeFun2D_nonneg`, `BSplineMPM.shapeFun2D_le_one`,
  `BSplineMPM.sum_shapeFun2D_eq_one`, `BSplineMPM.sum_shapeGrad2D_eq_zero`,
  `BSplineMPM.hasFDerivAt_shapeFun2D`
* `BSplineMPM.interpDispl`, `BSplineMPM.interpDispl_const`, `BSplineMPM.lumpedNodalMass`,
  `BSplineMPM.sum_lumpedNodalMass_eq_sum_mass`, `BSplineMPM.lumpedNodalMass_nonneg`,
  `BSplineMPM.lumpedNodalMass_pos_of_exists`
* `BSplineMPM.activeIdx1D`, `BSplineMPM.p2NGlobal`, `BSplineMPM.p2NEfficient`,
  `BSplineMPM.patchWindow1D`, `BSplineMPM.p2NPatch`, `BSplineMPM.p2NLinearizedQuad`,
  `BSplineMPM.p2NLinearizedCubic`, `BSplineMPM.p2NGlobal_eq_p2NEfficient`,
  `BSplineMPM.activeIdx1D_subset_patchWindow1D`,
  `BSplineMPM.activeIdx1D_eq_patchWindow1D_of_mem_Ioo`,
  `BSplineMPM.p2NGlobal_eq_p2NPatch_of_mem_openPatch`,
  `BSplineMPM.p2NGlobal_image_eq_p2NLinearizedQuad`,
  `BSplineMPM.p2NGlobal_image_eq_p2NLinearizedCubic`
* `BSplineMPM.fig1KnotX`, `BSplineMPM.fig1KnotY`, `BSplineMPM.isSimpleOpenKnot_fig1KnotX`,
  `BSplineMPM.isSimpleOpenKnot_fig1KnotY`, `BSplineMPM.fig1_internalPatch_p2NOneBased`,
  `BSplineMPM.fig1_externalPatch_p2NOneBased`, `BSplineMPM.fig1_internalPatch_p2g_g2p_witness`,
  `BSplineMPM.exists_interior_knot_card_activeIdx1D_lt`,
  `BSplineMPM.exists_interior_knot_p2NGlobal_ne_p2NLinearizedQuad`,
  `BSplineMPM.exists_boundary_knot_deriv_dropped_by_activeIdx1D`,
  `BSplineMPM.exists_cubic_openPatch_benchmark`

## Source correspondence

`NAG-BSMPM.tex`:
* Section 2.1 (`\label{subsec:21}`), Eq. (`\ref{eq1}`): `BSplineMPM.interpDispl`,
  `BSplineMPM.interpDispl_const`, `BSplineMPM.interpDispl_eq_sum_p2NEfficient`.
* Section 2.1 (`\label{subsec:21}`), Eq. (`\ref{eq2}`): `BSplineMPM.lumpedNodalMass`,
  `BSplineMPM.sum_lumpedNodalMass_eq_sum_mass`, `BSplineMPM.lumpedNodalMass_nonneg`,
  `BSplineMPM.lumpedNodalMass_pos_of_exists`.
* Section 2.1 (`\label{subsec:21}`), Eqs. (`\ref{eq3}`–`\ref{eq6}`): reused `BSpline.basis`,
  `BSpline.IsSimpleOpenKnot`, and `BSplineMPM.basisDeriv`,
  `BSplineMPM.hasDerivAt_basis_of_mem_Ioo`, `BSplineMPM.hasDerivWithinAt_Ici_basis`,
  `BSplineMPM.sum_basisDeriv_eq_zero`.
* Section 2.1 (`\label{subsec:21}`, Fig. 1, lines 113–149) and Appendix A (`\label{ap:1}`,
  lines 618–716): `BSplineMPM.nodeIdxEquiv`, `BSplineMPM.nodeOneBasedIdx`, `BSplineMPM.shapeFun2D`,
  `BSplineMPM.shapeGrad2D`, `BSplineMPM.activeIdx1D`, `BSplineMPM.p2NGlobal`,
  `BSplineMPM.p2NEfficient`, `BSplineMPM.patchWindow1D`, `BSplineMPM.p2NPatch`,
  `BSplineMPM.p2NLinearizedQuad`, `BSplineMPM.p2NLinearizedCubic`,
  `BSplineMPM.p2NGlobal_eq_p2NEfficient`, `BSplineMPM.p2NGlobal_eq_p2NPatch_of_mem_openPatch`,
  `BSplineMPM.p2NGlobal_image_eq_p2NLinearizedQuad`,
  `BSplineMPM.p2NGlobal_image_eq_p2NLinearizedCubic`, `BSplineMPM.fig1KnotX`,
  `BSplineMPM.fig1KnotY`, `BSplineMPM.fig1_internalPatch_p2NOneBased`,
  `BSplineMPM.fig1_externalPatch_p2NOneBased`.

-/

@[expose] public section

namespace Papers.arxiv_2609_26104

/-! ### 1. Univariate B-Spline Derivatives and Bridge to `BSpline.zBasisDeriv` -/

/-- Univariate Cox–de Boor B-spline derivative `dN_{i,q}(x) / dx` of degree `q` at index `i` over a
knot sequence `k : ℕ → ℝ`, using explicit `0 / 0 = 0` guards on repeated knots. -/
noncomputable def basisDeriv (k : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | q + 1, i, x =>
      (if k (i + q + 1) = k i then 0
        else ((q + 1 : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x) -
      (if k (i + q + 2) = k (i + 1) then 0
        else ((q + 1 : ℝ) / (k (i + q + 2) - k (i + 1))) * BSpline.basis k q (i + 1) x)

/-- Definitional formula for the degree-`0` B-spline derivative. -/
theorem basisDeriv_zero_def (k : ℕ → ℝ) (i : ℕ) : basisDeriv k 0 i = fun _ ↦ 0 := rfl
/-- Pointwise evaluation of the degree-`0` B-spline derivative. -/
@[simp, grind =]
theorem basisDeriv_zero_apply (k : ℕ → ℝ) (i : ℕ) (x : ℝ) : basisDeriv k 0 i x = 0 := rfl
/-- Explicit derivative recursion for `BSplineMPM.basisDeriv` at positive degree `q + 1`. -/
theorem basisDeriv_succ_apply (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    basisDeriv k (q + 1) i x =
      (if k (i + q + 1) = k i then 0
        else ((q + 1 : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x) -
      (if k (i + q + 2) = k (i + 1) then 0
        else ((q + 1 : ℝ) / (k (i + q + 2) - k (i + 1))) * BSpline.basis k q (i + 1) x) := rfl

private lemma basis_eq_zBasis_toNat (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    BSpline.basis k q i x = BSpline.zBasis (fun j : ℤ ↦ k j.toNat) q ((i : ℤ) + 1) x := by
  have hb := BSpline.zBasis_eq_basis_shift (fun j : ℤ ↦ k j.toNat) 1 q i x
  rw [show (1 : ℤ) + (i : ℤ) = (i : ℤ) + 1 by omega] at hb
  rw [hb]; congr 1; ext r; congr 1; omega

private lemma monotone_knot_toNat {k : ℕ → ℝ} (hk : Monotone k) :
    Monotone (fun j : ℤ ↦ k j.toNat) := fun _ _ hij ↦ hk (by omega)

/-- Bridge identifying `BSplineMPM.basisDeriv` with `BSpline.zBasisDeriv` on the `ℤ`-extended knot
sequence `j ↦ k j.toNat` shifted by `+1`. -/
theorem basisDeriv_eq_zBasisDeriv (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    basisDeriv k (q + 1) i x =
      BSpline.zBasisDeriv (fun j : ℤ ↦ k j.toNat) q ((i : ℤ) + 1) x := by
  rw [basisDeriv_succ_apply, BSpline.zBasisDeriv_apply,
    show (((i : ℤ) + 1) + (q : ℤ)).toNat = i + q + 1 by omega,
    show (((i : ℤ) + 1) - 1).toNat = i by omega,
    show (((i : ℤ) + 1) + (q : ℤ) + 1).toNat = i + q + 2 by omega,
    show ((i : ℤ) + 1).toNat = i + 1 by omega, ← basis_eq_zBasis_toNat k q i x,
    show ((i : ℤ) + 1 + 1) = (((i + 1 : ℕ) : ℤ) + 1) by omega,
    ← basis_eq_zBasis_toNat k q (i + 1) x]
  congr 1 <;> split_ifs with heq <;> simp [heq]

/-- Every degree-`0` B-spline `BSpline.basis k 0 i` has two-sided derivative `0` on any open knot
span `Set.Ioo (k s) (k (s + 1))`. -/
theorem hasDerivAt_basis_zero_of_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) (i : ℕ) {s : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    HasDerivAt (BSpline.basis k 0 i) (basisDeriv k 0 i x) x := by
  have hfn : BSpline.basis k 0 i = BSpline.zBasis (fun j : ℤ ↦ k j.toNat) 0 ((i : ℤ) + 1) :=
    funext fun y ↦ basis_eq_zBasis_toNat k 0 i y
  rw [hfn, basisDeriv_zero_apply]
  refine BSpline.hasDerivAt_zBasis_zero (monotone_knot_toNat hk) ((i : ℤ) + 1)
    (m := (s : ℤ) + 1) ?_
  simpa [show ((s : ℤ) + 1 - 1).toNat = s by omega,
    show ((s : ℤ) + 1).toNat = s + 1 by omega] using hx

/-- **Analytic interior derivative of `BSpline.basis`**: on any open knot span
`Set.Ioo (k s) (k (s + 1))` of a monotone knot sequence `k`, `BSpline.basis k (q + 1) i` is
differentiable at `x` with derivative `BSplineMPM.basisDeriv k (q + 1) i x`. -/
theorem hasDerivAt_basis_of_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) {s : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    HasDerivAt (BSpline.basis k (q + 1) i) (basisDeriv k (q + 1) i x) x := by
  have hfn : BSpline.basis k (q + 1) i =
      BSpline.zBasis (fun j : ℤ ↦ k j.toNat) (q + 1) ((i : ℤ) + 1) :=
    funext fun y ↦ basis_eq_zBasis_toNat k (q + 1) i y
  rw [hfn, basisDeriv_eq_zBasisDeriv]
  refine BSpline.hasDerivAt_zBasis_succ (monotone_knot_toNat hk) q ((i : ℤ) + 1)
    (m := (s : ℤ) + 1) ?_
  simpa [show ((s : ℤ) + 1 - 1).toNat = s by omega,
    show ((s : ℤ) + 1).toNat = s + 1 by omega] using hx

/-- Unified interior `HasDerivAt` statement for `BSpline.basis k q i` at arbitrary degree
`q : ℕ`. -/
theorem hasDerivAt_basis_of_mem_Ioo_nat {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) {s : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    HasDerivAt (BSpline.basis k q i) (basisDeriv k q i x) x := by
  cases q with
  | zero => exact hasDerivAt_basis_zero_of_mem_Ioo hk i hx
  | succ q => exact hasDerivAt_basis_of_mem_Ioo hk q i hx

/-- **Global right derivative of `BSpline.basis`**: on any monotone knot sequence `k`,
`BSpline.basis k (q + 1) i` has right derivative `BSplineMPM.basisDeriv k (q + 1) i x` at every
`x : ℝ`. -/
theorem hasDerivWithinAt_Ici_basis {k : ℕ → ℝ} (hk : Monotone k) (q i : ℕ) (x : ℝ) :
    HasDerivWithinAt (BSpline.basis k (q + 1) i) (basisDeriv k (q + 1) i x) (Set.Ici x) x := by
  have hfn : BSpline.basis k (q + 1) i =
      BSpline.zBasis (fun j : ℤ ↦ k j.toNat) (q + 1) ((i : ℤ) + 1) :=
    funext fun y ↦ basis_eq_zBasis_toNat k (q + 1) i y
  rw [hfn, basisDeriv_eq_zBasisDeriv]
  exact BSpline.hasDerivWithinAt_Ici_zBasis_succ (monotone_knot_toNat hk) q ((i : ℤ) + 1) x

/-- Vanishing of `BSplineMPM.basisDeriv k q i x` outside the half-open support
`Set.Ico (k i) (k (i + q + 1))` on any monotone knot sequence. -/
theorem basisDeriv_eq_zero_of_not_mem_Ico {k : ℕ → ℝ} (hk : Monotone k) {q i : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ico (k i) (k (i + q + 1))) : basisDeriv k q i x = 0 := by
  cases q with
  | zero => exact basisDeriv_zero_apply k i x
  | succ q =>
    rw [basisDeriv_succ_apply]
    have hcases : x < k i ∨ k (i + q + 2) ≤ x := by
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      simpa [Nat.add_assoc] using hx
    rcases hcases with hlt | hle
    · have hb1 := BSpline.basis_eq_zero_of_lt (p := q) hk hlt
      have hb2 := BSpline.basis_eq_zero_of_lt (p := q) hk (lt_of_lt_of_le hlt (hk (Nat.le_succ i)))
      simp [hb1, hb2]
    · have hb1 : BSpline.basis k q i x = 0 :=
        BSpline.basis_eq_zero_of_le hk ((hk (by omega : i + q + 1 ≤ i + q + 2)).trans hle)
      have hb2 : BSpline.basis k q (i + 1) x = 0 :=
        BSpline.basis_eq_zero_of_le hk (by simpa [Nat.add_assoc, Nat.add_left_comm] using hle)
      simp [hb1, hb2]

private noncomputable def derivTerm (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) : ℝ :=
  if k (i + q + 1) = k i then 0
  else ((q + 1 : ℝ) / (k (i + q + 1) - k i)) * BSpline.basis k q i x

private lemma basisDeriv_succ_eq_sub_derivTerm (k : ℕ → ℝ) (q i : ℕ) (x : ℝ) :
    basisDeriv k (q + 1) i x = derivTerm k q i x - derivTerm k q (i + 1) x := by
  rw [basisDeriv_succ_apply, derivTerm, derivTerm]
  simp only [show i + 1 + q + 1 = i + q + 2 by omega]

/-- **Partition-of-unity derivative identity**: on `Set.Ico (k (q + 1)) (k (n + 1))` of a monotone
knot sequence `k` (nonempty when `q + 1 ≤ n`), the B-spline derivatives sum to `0`. -/
theorem sum_basisDeriv_eq_zero {k : ℕ → ℝ} (hk : Monotone k) {q n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (k (q + 1)) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), basisDeriv k (q + 1) i x = 0 := by
  simp_rw [basisDeriv_succ_eq_sub_derivTerm]
  rw [Finset.sum_range_sub' (fun i ↦ derivTerm k q i x) (n + 1)]
  have h0 : BSpline.basis k q 0 x = 0 := BSpline.basis_eq_zero_of_le hk (by simpa using hx.1)
  have hn : BSpline.basis k q (n + 1) x = 0 := BSpline.basis_eq_zero_of_lt hk hx.2
  simp [derivTerm, h0, hn]

private lemma sum_basis_fin_eq_one_of_lt {k : ℕ → ℝ} (hk : Monotone k) {q n : ℕ} (hqn : q < n)
    {x : ℝ} (hx : x ∈ Set.Ico (k q) (k n)) : ∑ i : Fin n, BSpline.basis k q i.val x = 1 := by
  cases n with
  | zero => exact absurd hqn (Nat.not_lt_zero q)
  | succ m => exact BSpline.sum_basis_fin_eq_one hk (Nat.lt_succ_iff.mp hqn) hx

private lemma sum_basisDeriv_fin_eq_zero {k : ℕ → ℝ} (hk : Monotone k) {q n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (k q) (k n)) : ∑ i : Fin n, basisDeriv k q i.val x = 0 := by
  cases q with
  | zero => simp
  | succ q =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ basisDeriv k (q + 1) i x) (m + 1)]
      exact sum_basisDeriv_eq_zero hk hx

/-! ### 2. 2-D Tensor-Product Shape Functions, Gradients, and P2G / G2P Interpolation -/

/-- Zero-based row-major linearization equivalence `Fin nx × Fin ny ≃ Fin (nx * ny)` mapping
`(i, j)` to `i * ny + j`. -/
def nodeIdxEquiv (nx ny : ℕ) : Fin nx × Fin ny ≃ Fin (nx * ny) where
  toFun p :=
    ⟨p.1.val * ny + p.2.val, by
      calc p.1.val * ny + p.2.val < p.1.val * ny + ny := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * ny := (Nat.succ_mul p.1.val ny).symm
        _ ≤ nx * ny := Nat.mul_le_mul_right ny p.1.isLt⟩
  invFun k :=
    have hny : 0 < ny := by
      by_contra h
      have h0 : ny = 0 := Nat.eq_zero_of_not_pos h
      rw [h0, Nat.mul_zero] at k; exact Fin.elim0 k
    (⟨k.val / ny, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm nx ny))⟩,
      ⟨k.val % ny, Nat.mod_lt k.val hny⟩)
  left_inv p := by
    have hny : 0 < ny := Nat.pos_of_ne_zero fun h ↦ by rw [h] at p; exact Fin.elim0 p.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hny, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

/-- Definitional value formula for `BSplineMPM.nodeIdxEquiv`. -/
theorem nodeIdxEquiv_val_def (nx ny : ℕ) (p : Fin nx × Fin ny) :
    (nodeIdxEquiv nx ny p).val = p.1.val * ny + p.2.val := rfl
/-- Pointwise evaluation of `(BSplineMPM.nodeIdxEquiv nx ny p).val`. -/
@[simp, grind =]
theorem nodeIdxEquiv_apply_val (nx ny : ℕ) (p : Fin nx × Fin ny) :
    (nodeIdxEquiv nx ny p).val = p.1.val * ny + p.2.val := rfl
/-- First coordinate of the inverse of `BSplineMPM.nodeIdxEquiv`. -/
@[simp, grind =]
theorem nodeIdxEquiv_symm_fst_val (nx ny : ℕ) (k : Fin (nx * ny)) :
    ((nodeIdxEquiv nx ny).symm k).1.val = k.val / ny := rfl
/-- Second coordinate of the inverse of `BSplineMPM.nodeIdxEquiv`. -/
@[simp, grind =]
theorem nodeIdxEquiv_symm_snd_val (nx ny : ℕ) (k : Fin (nx * ny)) :
    ((nodeIdxEquiv nx ny).symm k).2.val = k.val % ny := rfl

/-- One-based row-major tensor-product grid node index `(i, j) ↦ i * ny + j + 1`. -/
def nodeOneBasedIdx {nx : ℕ} (ny : ℕ) (i : Fin nx) (j : Fin ny) : ℕ := i.val * ny + j.val + 1
/-- Definitional formula for `BSplineMPM.nodeOneBasedIdx`. -/
theorem nodeOneBasedIdx_def {nx : ℕ} (ny : ℕ) (i : Fin nx) (j : Fin ny) :
    nodeOneBasedIdx ny i j = i.val * ny + j.val + 1 := rfl
/-- Pointwise evaluation of `BSplineMPM.nodeOneBasedIdx`. -/
@[simp, grind =]
theorem nodeOneBasedIdx_apply {nx : ℕ} (ny : ℕ) (i : Fin nx) (j : Fin ny) :
    nodeOneBasedIdx ny i j = i.val * ny + j.val + 1 := rfl
/-- Relation between `BSplineMPM.nodeOneBasedIdx` and `BSplineMPM.nodeIdxEquiv`. -/
theorem nodeOneBasedIdx_eq_nodeIdxEquiv_add_one {nx ny : ℕ} (i : Fin nx) (j : Fin ny) :
    nodeOneBasedIdx ny i j = (nodeIdxEquiv nx ny (i, j)).val + 1 := rfl
/-- Image of a node set under 1-based indexing equals the `+1` shift of its 0-based image. -/
theorem image_nodeOneBasedIdx_eq_image_succ {nx ny : ℕ} (S : Finset (Fin nx × Fin ny)) :
    S.image (fun I ↦ nodeOneBasedIdx ny I.1 I.2) =
      (S.image (fun I ↦ (nodeIdxEquiv nx ny I).val)).image (· + 1) := by
  rw [Finset.image_image]; rfl

/-- 2-D tensor-product B-spline shape function `N_{i,q}(x_0) * N_{j,q}(x_1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shapeFun2D (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  BSpline.basis kx q i (x 0) * BSpline.basis ky q j (x 1)
/-- Definitional formula for `BSplineMPM.shapeFun2D`. -/
theorem shapeFun2D_def (kx ky : ℕ → ℝ) (q i j : ℕ) :
    shapeFun2D kx ky q i j = fun x ↦ BSpline.basis kx q i (x 0) * BSpline.basis ky q j (x 1) :=
  rfl
/-- Pointwise evaluation of `BSplineMPM.shapeFun2D`. -/
@[simp, grind =]
theorem shapeFun2D_apply (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeFun2D kx ky q i j x = BSpline.basis kx q i (x 0) * BSpline.basis ky q j (x 1) := rfl

/-- Partial `x`-derivative `dN_{i,q}(x_0)/dx * N_{j,q}(x_1)` of a 2-D tensor-product B-spline shape
function. -/
noncomputable def shapeGradX2D (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  basisDeriv kx q i (x 0) * BSpline.basis ky q j (x 1)
/-- Definitional formula for `BSplineMPM.shapeGradX2D`. -/
theorem shapeGradX2D_def (kx ky : ℕ → ℝ) (q i j : ℕ) :
    shapeGradX2D kx ky q i j = fun x ↦ basisDeriv kx q i (x 0) * BSpline.basis ky q j (x 1) := rfl
/-- Pointwise evaluation of `BSplineMPM.shapeGradX2D`. -/
@[simp, grind =]
theorem shapeGradX2D_apply (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeGradX2D kx ky q i j x = basisDeriv kx q i (x 0) * BSpline.basis ky q j (x 1) := rfl

/-- Partial `y`-derivative `N_{i,q}(x_0) * dN_{j,q}(x_1)/dy` of a 2-D tensor-product B-spline shape
function. -/
noncomputable def shapeGradY2D (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  BSpline.basis kx q i (x 0) * basisDeriv ky q j (x 1)
/-- Definitional formula for `BSplineMPM.shapeGradY2D`. -/
theorem shapeGradY2D_def (kx ky : ℕ → ℝ) (q i j : ℕ) :
    shapeGradY2D kx ky q i j = fun x ↦ BSpline.basis kx q i (x 0) * basisDeriv ky q j (x 1) := rfl
/-- Pointwise evaluation of `BSplineMPM.shapeGradY2D`. -/
@[simp, grind =]
theorem shapeGradY2D_apply (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeGradY2D kx ky q i j x = BSpline.basis kx q i (x 0) * basisDeriv ky q j (x 1) := rfl

/-- 2-D gradient vector `∇ N_{(i,j),q}(x) ∈ EuclideanSpace ℝ (Fin 2)` of a tensor-product B-spline
shape function. -/
noncomputable def shapeGrad2D (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![shapeGradX2D kx ky q i j x, shapeGradY2D kx ky q i j x]
/-- Definitional formula for `BSplineMPM.shapeGrad2D`. -/
theorem shapeGrad2D_def (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeGrad2D kx ky q i j x =
      WithLp.toLp 2 ![shapeGradX2D kx ky q i j x, shapeGradY2D kx ky q i j x] := rfl
/-- First coordinate of `BSplineMPM.shapeGrad2D`. -/
@[simp, grind =]
theorem shapeGrad2D_apply_zero (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeGrad2D kx ky q i j x 0 = shapeGradX2D kx ky q i j x := rfl
/-- Second coordinate of `BSplineMPM.shapeGrad2D`. -/
@[simp, grind =]
theorem shapeGrad2D_apply_one (kx ky : ℕ → ℝ) (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    shapeGrad2D kx ky q i j x 1 = shapeGradY2D kx ky q i j x := rfl

/-- Global nonnegativity of `BSplineMPM.shapeFun2D` on monotone knot sequences. -/
theorem shapeFun2D_nonneg {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ shapeFun2D kx ky q i j x :=
  mul_nonneg (BSpline.basis_nonneg hkx q i (x 0)) (BSpline.basis_nonneg hky q j (x 1))

/-- Global upper bound `≤ 1` for `BSplineMPM.shapeFun2D` on monotone knot sequences. -/
theorem shapeFun2D_le_one {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (q i j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : shapeFun2D kx ky q i j x ≤ 1 :=
  (mul_le_of_le_one_left (BSpline.basis_nonneg hky q j (x 1))
    (BSpline.basis_le_one hkx q i (x 0))).trans (BSpline.basis_le_one hky q j (x 1))

/-- **2-D partition of unity**: on `Set.Ico (kx q) (kx nx) × Set.Ico (ky q) (ky ny)` with `q < nx`
and `q < ny`, the 2-D tensor-product B-spline shape functions sum to `1`. -/
theorem sum_shapeFun2D_eq_one {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    {q nx ny : ℕ} (hqx : q < nx) (hqy : q < ny) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ico (kx q) (kx nx)) (hy : x 1 ∈ Set.Ico (ky q) (ky ny)) :
    ∑ I : Fin nx × Fin ny, shapeFun2D kx ky q I.1.val I.2.val x = 1 := by
  have h := BSpline.sum_tensorBasis_eq_one
    (b₁ := fun (i : Fin nx) (t : ℝ) ↦ BSpline.basis kx q i.val t)
    (b₂ := fun (j : Fin ny) (t : ℝ) ↦ BSpline.basis ky q j.val t) (x := (x 0, x 1))
    (sum_basis_fin_eq_one_of_lt hkx hqx hx) (sum_basis_fin_eq_one_of_lt hky hqy hy)
  simpa [BSpline.tensorBasis_apply, shapeFun2D_apply] using h

/-- **2-D gradient partition of unity**: on `Set.Ico (kx q) (kx nx) × Set.Ico (ky q) (ky ny)`, the
gradients of the 2-D tensor-product B-spline shape functions sum to `0`. -/
theorem sum_shapeGrad2D_eq_zero {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    {q nx ny : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ico (kx q) (kx nx)) (hy : x 1 ∈ Set.Ico (ky q) (ky ny)) :
    ∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x = 0 := by
  ext r
  rw [PiLp.zero_apply]
  have hsum : (∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x) r =
      ∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x r := by
    change (WithLp.addEquiv 2 (Fin 2 → ℝ)
      (∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x)) r = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, shapeGrad2D_apply_zero, shapeGradX2D_apply,
      Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_basisDeriv_fin_eq_zero hkx hx, zero_mul]
  · simp only [Fin.mk_one, Fin.isValue, shapeGrad2D_apply_one, shapeGradY2D_apply,
      Fintype.sum_prod_type, ← Finset.mul_sum, sum_basisDeriv_fin_eq_zero hky hy, mul_zero,
      Finset.sum_const_zero]

/-- **Exact 2-D Fréchet derivative of `BSplineMPM.shapeFun2D`**: on any open 2-D knot patch
`(kx sx, kx (sx + 1)) × (ky sy, ky (sy + 1))`, `shapeFun2D kx ky q i j` is Fréchet differentiable
at `x` with derivative `innerSL ℝ (shapeGrad2D kx ky q i j x)`. -/
theorem hasFDerivAt_shapeFun2D {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (q i j : ℕ) {sx sy : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1))) :
    HasFDerivAt (shapeFun2D kx ky q i j) (innerSL ℝ (shapeGrad2D kx ky q i j x)) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ BSpline.basis kx q i (y 0))
      (basisDeriv kx q i (x 0) • p₀) x :=
    (hasDerivAt_basis_of_mem_Ioo_nat hkx q i hx).comp_hasFDerivAt x p₀.hasFDerivAt
  have hf₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ BSpline.basis ky q j (y 1))
      (basisDeriv ky q j (x 1) • p₁) x :=
    (hasDerivAt_basis_of_mem_Ioo_nat hky q j hy).comp_hasFDerivAt x p₁.hasFDerivAt
  have hmul : HasFDerivAt (shapeFun2D kx ky q i j)
      (BSpline.basis kx q i (x 0) • (basisDeriv ky q j (x 1) • p₁) +
        BSpline.basis ky q j (x 1) • (basisDeriv kx q i (x 0) • p₀)) x := hf₀.mul hf₁
  have hlin : BSpline.basis kx q i (x 0) • (basisDeriv ky q j (x 1) • p₁) +
        BSpline.basis ky q j (x 1) • (basisDeriv kx q i (x 0) • p₀) =
      innerSL ℝ (shapeGrad2D kx ky q i j x) := by
    ext h
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, shapeGrad2D_apply_zero, shapeGrad2D_apply_one, shapeGradX2D_apply,
      shapeGradY2D_apply, add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply]
    ring
  rwa [hlin] at hmul

section G2P

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Grid-to-particle (G2P) incremental displacement interpolation `∑ I, N_{Ip} • Δu_I` over an
arbitrary real module `E`. -/
noncomputable def interpDispl (kx ky : ℕ → ℝ) (q nx ny : ℕ) (Δu : Fin nx × Fin ny → E)
    (x : EuclideanSpace ℝ (Fin 2)) : E :=
  ∑ I : Fin nx × Fin ny, shapeFun2D kx ky q I.1.val I.2.val x • Δu I
/-- Definitional formula for `BSplineMPM.interpDispl`. -/
theorem interpDispl_def (kx ky : ℕ → ℝ) (q nx ny : ℕ) (Δu : Fin nx × Fin ny → E)
    (x : EuclideanSpace ℝ (Fin 2)) :
    interpDispl kx ky q nx ny Δu x =
      ∑ I : Fin nx × Fin ny, shapeFun2D kx ky q I.1.val I.2.val x • Δu I := rfl
/-- Zero nodal displacements interpolate to zero. -/
@[simp, grind =]
theorem interpDispl_zero (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    interpDispl kx ky q nx ny (0 : Fin nx × Fin ny → E) x = 0 := by simp [interpDispl_def]

/-- **Constant-field reproduction (rigid-body translation consistency)**: under the 2-D partition of
unity, `BSplineMPM.interpDispl` reproduces any constant displacement field `v : E`. -/
theorem interpDispl_const {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    {q nx ny : ℕ} (hqx : q < nx) (hqy : q < ny) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ico (kx q) (kx nx)) (hy : x 1 ∈ Set.Ico (ky q) (ky ny)) (v : E) :
    interpDispl kx ky q nx ny (fun _ ↦ v) x = v := by
  rw [interpDispl_def, ← Finset.sum_smul, sum_shapeFun2D_eq_one hkx hky hqx hqy hx hy, one_smul]

end G2P

section P2G

variable {ι : Type*} [Fintype ι]

/-- Particle-to-grid (P2G) diagonal lumped nodal mass `m_I = ∑ p, N_{Ip} * m_p` accumulated at
tensor-product grid node `(i, j)` from material points indexed by `ι`. -/
noncomputable def lumpedNodalMass (kx ky : ℕ → ℝ) (q : ℕ)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (mass : ι → ℝ) (i j : ℕ) : ℝ :=
  ∑ p : ι, shapeFun2D kx ky q i j (pos p) * mass p
/-- Definitional formula for `BSplineMPM.lumpedNodalMass`. -/
theorem lumpedNodalMass_def (kx ky : ℕ → ℝ) (q : ℕ) (pos : ι → EuclideanSpace ℝ (Fin 2))
    (mass : ι → ℝ) (i j : ℕ) :
    lumpedNodalMass kx ky q pos mass i j = ∑ p : ι, shapeFun2D kx ky q i j (pos p) * mass p := rfl
/-- Zero material-point masses yield zero lumped nodal mass. -/
@[simp, grind =]
theorem lumpedNodalMass_zero_mass (kx ky : ℕ → ℝ) (q : ℕ) (pos : ι → EuclideanSpace ℝ (Fin 2))
    (i j : ℕ) : lumpedNodalMass kx ky q pos 0 i j = 0 := by simp [lumpedNodalMass_def]

/-- **Exact global mass conservation**: when every material point lies in the active parametric
domain `Set.Ico (kx q) (kx nx) × Set.Ico (ky q) (ky ny)`, the sum of lumped nodal masses equals the
total material-point mass. -/
theorem sum_lumpedNodalMass_eq_sum_mass {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    {q nx ny : ℕ} (hqx : q < nx) (hqy : q < ny) (pos : ι → EuclideanSpace ℝ (Fin 2))
    (mass : ι → ℝ)
    (hpos : ∀ p, pos p 0 ∈ Set.Ico (kx q) (kx nx) ∧ pos p 1 ∈ Set.Ico (ky q) (ky ny)) :
    ∑ I : Fin nx × Fin ny, lumpedNodalMass kx ky q pos mass I.1.val I.2.val = ∑ p : ι, mass p := by
  simp_rw [lumpedNodalMass_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, sum_shapeFun2D_eq_one hkx hky hqx hqy (hpos p).1 (hpos p).2, one_mul]

/-- Nonnegativity of lumped nodal mass when all material-point masses are nonnegative. -/
theorem lumpedNodalMass_nonneg {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky) (q : ℕ)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) {mass : ι → ℝ} (hmass : ∀ p, 0 ≤ mass p) (i j : ℕ) :
    0 ≤ lumpedNodalMass kx ky q pos mass i j :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (shapeFun2D_nonneg hkx hky q i j (pos p)) (hmass p)

/-- Strict positivity of lumped nodal mass whenever masses are nonnegative and at least one
positive-mass particle has strictly positive shape-function value at node `(i, j)`. -/
theorem lumpedNodalMass_pos_of_exists {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (q : ℕ) (pos : ι → EuclideanSpace ℝ (Fin 2)) {mass : ι → ℝ} (hmass : ∀ p, 0 ≤ mass p)
    {i j : ℕ} (hex : ∃ p, 0 < shapeFun2D kx ky q i j (pos p) ∧ 0 < mass p) :
    0 < lumpedNodalMass kx ky q pos mass i j := by
  obtain ⟨p, hshape, hmp⟩ := hex
  exact Finset.sum_pos'
    (fun r _ ↦ mul_nonneg (shapeFun2D_nonneg hkx hky q i j (pos r)) (hmass r))
    ⟨p, Finset.mem_univ p, mul_pos hshape hmp⟩

end P2G

/-! ### 3. Connectivity Algorithms: Global-Find, Chopped-1D, Patch-by-Patch, and Linearized -/

/-- Set of 1-D active basis indices `{i : Fin n | BSpline.basis k q i.val x ≠ 0}`. -/
noncomputable def activeIdx1D (k : ℕ → ℝ) (q n : ℕ) (x : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ BSpline.basis k q i.val x ≠ 0
/-- Definitional formula for `BSplineMPM.activeIdx1D`. -/
theorem activeIdx1D_def (k : ℕ → ℝ) (q n : ℕ) (x : ℝ) :
    activeIdx1D k q n x = Finset.univ.filter fun i : Fin n ↦ BSpline.basis k q i.val x ≠ 0 := rfl
/-- Membership characterization for `BSplineMPM.activeIdx1D`. -/
@[simp, grind =]
theorem mem_activeIdx1D (k : ℕ → ℝ) (q n : ℕ) (x : ℝ) (i : Fin n) :
    i ∈ activeIdx1D k q n x ↔ BSpline.basis k q i.val x ≠ 0 := by simp [activeIdx1D_def]

/-- Global 2-D non-zero connectivity set `{I : Fin nx × Fin ny | shapeFun2D ... I x ≠ 0}`. -/
noncomputable def p2NGlobal (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Finset (Fin nx × Fin ny) :=
  Finset.univ.filter fun I : Fin nx × Fin ny ↦ shapeFun2D kx ky q I.1.val I.2.val x ≠ 0
/-- Definitional formula for `BSplineMPM.p2NGlobal`. -/
theorem p2NGlobal_def (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    p2NGlobal kx ky q nx ny x =
      Finset.univ.filter fun I : Fin nx × Fin ny ↦ shapeFun2D kx ky q I.1.val I.2.val x ≠ 0 :=
  rfl
/-- Membership characterization for `BSplineMPM.p2NGlobal`. -/
@[simp, grind =]
theorem mem_p2NGlobal (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (I : Fin nx × Fin ny) :
    I ∈ p2NGlobal kx ky q nx ny x ↔ shapeFun2D kx ky q I.1.val I.2.val x ≠ 0 := by
  simp [p2NGlobal_def]

/-- Efficient chopped 1-D Cartesian-product connectivity set `activeIdx1D_x ×ˢ activeIdx1D_y`. -/
noncomputable def p2NEfficient (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Finset (Fin nx × Fin ny) :=
  activeIdx1D kx q nx (x 0) ×ˢ activeIdx1D ky q ny (x 1)
/-- Definitional formula for `BSplineMPM.p2NEfficient`. -/
theorem p2NEfficient_def (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    p2NEfficient kx ky q nx ny x = activeIdx1D kx q nx (x 0) ×ˢ activeIdx1D ky q ny (x 1) := rfl
/-- Membership characterization for `BSplineMPM.p2NEfficient`. -/
@[simp, grind =]
theorem mem_p2NEfficient (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (I : Fin nx × Fin ny) :
    I ∈ p2NEfficient kx ky q nx ny x ↔
      I.1 ∈ activeIdx1D kx q nx (x 0) ∧ I.2 ∈ activeIdx1D ky q ny (x 1) := by
  simp [p2NEfficient_def]

/-- Conventional 1-D patch connectivity window `{i : Fin n | s - q ≤ i.val ∧ i.val ≤ s}`. -/
def patchWindow1D (q n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ s - q ≤ i.val ∧ i.val ≤ s
/-- Definitional formula for `BSplineMPM.patchWindow1D`. -/
theorem patchWindow1D_def (q n s : ℕ) :
    patchWindow1D q n s = Finset.univ.filter fun i : Fin n ↦ s - q ≤ i.val ∧ i.val ≤ s := rfl
/-- Membership characterization for `BSplineMPM.patchWindow1D`. -/
@[simp, grind =]
theorem mem_patchWindow1D (q n s : ℕ) (i : Fin n) :
    i ∈ patchWindow1D q n s ↔ s - q ≤ i.val ∧ i.val ≤ s := by simp [patchWindow1D_def]

/-- Conventional 2-D patch-by-patch connectivity set `patchWindow1D_x ×ˢ patchWindow1D_y`. -/
def p2NPatch (q nx ny sx sy : ℕ) : Finset (Fin nx × Fin ny) :=
  patchWindow1D q nx sx ×ˢ patchWindow1D q ny sy
/-- Definitional formula for `BSplineMPM.p2NPatch`. -/
theorem p2NPatch_def (q nx ny sx sy : ℕ) :
    p2NPatch q nx ny sx sy = patchWindow1D q nx sx ×ˢ patchWindow1D q ny sy := rfl
/-- Membership characterization for `BSplineMPM.p2NPatch`. -/
@[simp, grind =]
theorem mem_p2NPatch (q nx ny sx sy : ℕ) (I : Fin nx × Fin ny) :
    I ∈ p2NPatch q nx ny sx sy ↔
      I.1 ∈ patchWindow1D q nx sx ∧ I.2 ∈ patchWindow1D q ny sy := by simp [p2NPatch_def]

/-- Zero-based linearized connectivity set `[A, B, C]` for quadratic (`q = 2`) 2-D BSMPM with
`A = {i₀ * ny + j | j ∈ idy}`, `B = A + ny`, and `C = B + ny`. -/
def p2NLinearizedQuad (ny i₀ : ℕ) (idy : Finset (Fin ny)) : Finset ℕ :=
  let A := idy.image fun j : Fin ny ↦ i₀ * ny + j.val
  let B := A.image (· + ny)
  let C := B.image (· + ny)
  A ∪ B ∪ C
/-- Definitional formula for `BSplineMPM.p2NLinearizedQuad`. -/
theorem p2NLinearizedQuad_def (ny i₀ : ℕ) (idy : Finset (Fin ny)) :
    p2NLinearizedQuad ny i₀ idy =
      let A := idy.image fun j : Fin ny ↦ i₀ * ny + j.val
      let B := A.image (· + ny)
      let C := B.image (· + ny)
      A ∪ B ∪ C := rfl
/-- Membership characterization for `BSplineMPM.p2NLinearizedQuad`. -/
@[simp, grind =]
theorem mem_p2NLinearizedQuad (ny i₀ : ℕ) (idy : Finset (Fin ny)) (k : ℕ) :
    k ∈ p2NLinearizedQuad ny i₀ idy ↔ ∃ r < 3, ∃ j ∈ idy, (i₀ + r) * ny + j.val = k := by
  simp only [p2NLinearizedQuad_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | ⟨a, ⟨j, hj, rfl⟩, rfl⟩) | ⟨b, ⟨a, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨0, by decide, j, hj, by ring⟩
    · exact ⟨1, by decide, j, hj, by ring⟩
    · exact ⟨2, by decide, j, hj, by ring⟩
  · rintro ⟨r, hr, j, hj, rfl⟩
    interval_cases r
    · exact Or.inl (Or.inl ⟨j, hj, by ring⟩)
    · exact Or.inl (Or.inr ⟨i₀ * ny + j.val, ⟨j, hj, rfl⟩, by ring⟩)
    · exact Or.inr ⟨i₀ * ny + j.val + ny, ⟨i₀ * ny + j.val, ⟨j, hj, rfl⟩, rfl⟩, by ring⟩

/-- Zero-based linearized connectivity set `[A, B, C, D]` for cubic (`q = 3`) 2-D BSMPM with
`A = {i₀ * ny + j | j ∈ idy}`, `B = A + ny`, `C = B + ny`, and `D = C + ny`. -/
def p2NLinearizedCubic (ny i₀ : ℕ) (idy : Finset (Fin ny)) : Finset ℕ :=
  let A := idy.image fun j : Fin ny ↦ i₀ * ny + j.val
  let B := A.image (· + ny)
  let C := B.image (· + ny)
  let D := C.image (· + ny)
  A ∪ B ∪ C ∪ D
/-- Definitional formula for `BSplineMPM.p2NLinearizedCubic`. -/
theorem p2NLinearizedCubic_def (ny i₀ : ℕ) (idy : Finset (Fin ny)) :
    p2NLinearizedCubic ny i₀ idy =
      let A := idy.image fun j : Fin ny ↦ i₀ * ny + j.val
      let B := A.image (· + ny)
      let C := B.image (· + ny)
      let D := C.image (· + ny)
      A ∪ B ∪ C ∪ D := rfl
/-- Membership characterization for `BSplineMPM.p2NLinearizedCubic`. -/
@[simp, grind =]
theorem mem_p2NLinearizedCubic (ny i₀ : ℕ) (idy : Finset (Fin ny)) (k : ℕ) :
    k ∈ p2NLinearizedCubic ny i₀ idy ↔ ∃ r < 4, ∃ j ∈ idy, (i₀ + r) * ny + j.val = k := by
  simp only [p2NLinearizedCubic_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (((⟨j, hj, rfl⟩ | ⟨a, ⟨j, hj, rfl⟩, rfl⟩) | ⟨b, ⟨a, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩) |
      ⟨c, ⟨b, ⟨a, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨0, by decide, j, hj, by ring⟩
    · exact ⟨1, by decide, j, hj, by ring⟩
    · exact ⟨2, by decide, j, hj, by ring⟩
    · exact ⟨3, by decide, j, hj, by ring⟩
  · rintro ⟨r, hr, j, hj, rfl⟩
    interval_cases r
    · exact Or.inl (Or.inl (Or.inl ⟨j, hj, by ring⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i₀ * ny + j.val, ⟨j, hj, rfl⟩, by ring⟩))
    · exact Or.inl (Or.inr ⟨i₀ * ny + j.val + ny, ⟨i₀ * ny + j.val, ⟨j, hj, rfl⟩, rfl⟩, by ring⟩)
    · exact Or.inr ⟨i₀ * ny + j.val + ny + ny,
        ⟨i₀ * ny + j.val + ny, ⟨i₀ * ny + j.val, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩, by ring⟩

/-- **Unconditional equivalence of global-find and chopped-1D connectivity**: for arbitrary knot
sequences, polynomial degree, grid dimensions, and evaluation point `x`, `p2NGlobal` coincides
identically with `p2NEfficient`. -/
theorem p2NGlobal_eq_p2NEfficient (kx ky : ℕ → ℝ) (q nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    p2NGlobal kx ky q nx ny x = p2NEfficient kx ky q nx ny x := by
  ext ⟨i, j⟩; simp

/-- Summing `BSplineMPM.shapeFun2D` over `BSplineMPM.p2NEfficient` equals the full tensor-product
grid sum unconditionally. -/
theorem sum_p2NEfficient_shapeFun2D_eq_sum (kx ky : ℕ → ℝ) (q nx ny : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ I ∈ p2NEfficient kx ky q nx ny x, shapeFun2D kx ky q I.1.val I.2.val x =
      ∑ I : Fin nx × Fin ny, shapeFun2D kx ky q I.1.val I.2.val x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_
  rw [← p2NGlobal_eq_p2NEfficient, mem_p2NGlobal, not_not] at hnot; exact hnot

/-- G2P displacement interpolation `BSplineMPM.interpDispl` restricts identically to the chopped-1D
connectivity set `BSplineMPM.p2NEfficient`. -/
theorem interpDispl_eq_sum_p2NEfficient {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (kx ky : ℕ → ℝ) (q nx ny : ℕ) (Δu : Fin nx × Fin ny → E) (x : EuclideanSpace ℝ (Fin 2)) :
    interpDispl kx ky q nx ny Δu x =
      ∑ I ∈ p2NEfficient kx ky q nx ny x, shapeFun2D kx ky q I.1.val I.2.val x • Δu I := by
  rw [interpDispl_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_
  rw [← p2NGlobal_eq_p2NEfficient, mem_p2NGlobal, not_not] at hnot; rw [hnot, zero_smul]

/-- On any monotone knot sequence, every active 1-D basis index at `x ∈ Set.Ico (k s) (k (s + 1))`
lies in `BSplineMPM.patchWindow1D q n s`. -/
theorem activeIdx1D_subset_patchWindow1D {k : ℕ → ℝ} (hk : Monotone k) (q n s : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (k s) (k (s + 1))) : activeIdx1D k q n x ⊆ patchWindow1D q n s := by
  intro i hi
  rw [mem_activeIdx1D] at hi
  have hmem := BSpline.mem_Ico_of_basis_ne_zero hk hi
  have hle : i.val ≤ s := Nat.lt_succ_iff.mp (hk.reflect_lt (hmem.1.trans_lt hx.2))
  have hge : s < i.val + q + 1 := hk.reflect_lt (hx.1.trans_lt hmem.2)
  rw [mem_patchWindow1D]; exact ⟨by omega, hle⟩

/-- Exact cardinality `q + 1` of `BSplineMPM.patchWindow1D q n s` when `q ≤ s < n`. -/
theorem card_patchWindow1D {q n s : ℕ} (hqs : q ≤ s) (hsn : s < n) :
    (patchWindow1D q n s).card = q + 1 := by
  have hbij : (patchWindow1D q n s).card = (Finset.univ : Finset (Fin (q + 1))).card := by
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.val - (s - q), by rw [mem_patchWindow1D] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rw [mem_patchWindow1D] at hi₁ hi₂
        have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext (by omega))
      (fun r _ ↦ ⟨⟨s - q + r.val, by omega⟩, by rw [mem_patchWindow1D]; dsimp only; omega,
        Fin.ext (by dsimp only; omega)⟩)
  simpa using hbij

/-- Nonemptiness of `BSplineMPM.patchWindow1D q n s` when `q ≤ s < n`. -/
theorem patchWindow1D_nonempty {q n s : ℕ} (hqs : q ≤ s) (hsn : s < n) :
    (patchWindow1D q n s).Nonempty :=
  ⟨⟨s - q, by omega⟩, by rw [mem_patchWindow1D]; dsimp only; omega⟩

/-- The minimum element of `BSplineMPM.patchWindow1D q n s` for `q ≤ s < n` has value `s - q`. -/
theorem min'_patchWindow1D {q n s : ℕ} (hqs : q ≤ s) (hsn : s < n) :
    ((patchWindow1D q n s).min' (patchWindow1D_nonempty hqs hsn)).val = s - q :=
  le_antisymm
    (Finset.min'_le (patchWindow1D q n s) ⟨s - q, by omega⟩
      (by rw [mem_patchWindow1D]; dsimp only; omega))
    ((mem_patchWindow1D q n s _).mp (Finset.min'_mem _ _)).1

/-- On any monotone knot sequence and open knot span `x ∈ Set.Ioo (k s) (k (s + 1))`,
`BSplineMPM.activeIdx1D` equals `BSplineMPM.patchWindow1D`. -/
theorem activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone {k : ℕ → ℝ} (hk : Monotone k)
    (q n s : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    activeIdx1D k q n x = patchWindow1D q n s := by
  refine Finset.Subset.antisymm (activeIdx1D_subset_patchWindow1D hk q n s ⟨hx.1.le, hx.2⟩) ?_
  intro i hi
  rw [mem_patchWindow1D] at hi; rw [mem_activeIdx1D]
  exact ne_of_gt (BSpline.basis_pos_on_Ioo_of_monotone hk
    ⟨(hk hi.2).trans_lt hx.1, hx.2.trans_le (hk (by omega))⟩)

/-- Nonemptiness of `BSplineMPM.activeIdx1D k q n x` on any open span `Set.Ioo (k s) (k (s + 1))`
with `q ≤ s < n`. -/
theorem activeIdx1D_nonempty_of_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) {q n s : ℕ}
    (hqs : q ≤ s) (hsn : s < n) {x : ℝ} (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    (activeIdx1D k q n x).Nonempty := by
  rw [activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hk q n s hx]
  exact patchWindow1D_nonempty hqs hsn

/-- **1-D active-window equality on a simple open knot sequence**: for
`BSpline.IsSimpleOpenKnot k q m a b`, an active span `q ≤ s < BSpline.numBasis q m`, and any
interior point `x ∈ Set.Ioo (k s) (k (s + 1))`, `activeIdx1D` equals `patchWindow1D` and has exact
cardinality `q + 1`. -/
theorem activeIdx1D_eq_patchWindow1D_of_mem_Ioo {k : ℕ → ℝ} {q m s : ℕ} {a b x : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k q m a b) (hqs : q ≤ s) (hsn : s < BSpline.numBasis q m)
    (hx : x ∈ Set.Ioo (k s) (k (s + 1))) :
    activeIdx1D k q (BSpline.numBasis q m) x = patchWindow1D q (BSpline.numBasis q m) s ∧
      (activeIdx1D k q (BSpline.numBasis q m) x).card = q + 1 := by
  have heq := activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hk.monotone q
    (BSpline.numBasis q m) s hx
  exact ⟨heq, heq.symm ▸ card_patchWindow1D hqs hsn⟩

/-- Summing `BSplineMPM.shapeGrad2D` over `BSplineMPM.p2NPatch` equals the full tensor-product
grid sum on the entire half-open knot patch `[kx sx, kx (sx + 1)) × [ky sy, ky (sy + 1))`. -/
theorem sum_p2NPatch_shapeGrad2D_eq_sum {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (q nx ny sx sy : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ico (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ico (ky sy) (ky (sy + 1))) :
    ∑ I ∈ p2NPatch q nx ny sx sy, shapeGrad2D kx ky q I.1.val I.2.val x =
      ∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_
  rw [mem_p2NPatch, not_and_or] at hnot
  ext r; rw [PiLp.zero_apply]
  rcases hnot with hx_out | hy_out
  · have hnotMem : x 0 ∉ Set.Ico (kx I.1.val) (kx (I.1.val + q + 1)) := fun hmem ↦ hx_out <| by
      rw [mem_patchWindow1D]
      exact ⟨by have := hkx.reflect_lt (hx.1.trans_lt hmem.2); omega,
        Nat.lt_succ_iff.mp (hkx.reflect_lt (hmem.1.trans_lt hx.2))⟩
    have hb0 := BSpline.basis_eq_zero_of_notMem hkx hnotMem
    have hd0 := basisDeriv_eq_zero_of_not_mem_Ico hkx hnotMem
    fin_cases r <;> simp [hb0, hd0]
  · have hnotMem : x 1 ∉ Set.Ico (ky I.2.val) (ky (I.2.val + q + 1)) := fun hmem ↦ hy_out <| by
      rw [mem_patchWindow1D]
      exact ⟨by have := hky.reflect_lt (hy.1.trans_lt hmem.2); omega,
        Nat.lt_succ_iff.mp (hky.reflect_lt (hmem.1.trans_lt hy.2))⟩
    have hb1 := BSpline.basis_eq_zero_of_notMem hky hnotMem
    have hd1 := basisDeriv_eq_zero_of_not_mem_Ico hky hnotMem
    fin_cases r <;> simp [hb1, hd1]

/-- On any open 2-D knot patch `(kx sx, kx (sx + 1)) × (ky sy, ky (sy + 1))`, summing
`BSplineMPM.shapeGrad2D` over `BSplineMPM.p2NEfficient` equals the global gradient sum. -/
theorem sum_p2NEfficient_shapeGrad2D_eq_sum_of_mem_openPatch {kx ky : ℕ → ℝ}
    (hkx : Monotone kx) (hky : Monotone ky) (q nx ny sx sy : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1))) :
    ∑ I ∈ p2NEfficient kx ky q nx ny x, shapeGrad2D kx ky q I.1.val I.2.val x =
      ∑ I : Fin nx × Fin ny, shapeGrad2D kx ky q I.1.val I.2.val x := by
  have heq : p2NEfficient kx ky q nx ny x = p2NPatch q nx ny sx sy := by
    rw [p2NEfficient_def, p2NPatch_def,
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hkx q nx sx hx,
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hky q ny sy hy]
  rw [heq]
  exact sum_p2NPatch_shapeGrad2D_eq_sum hkx hky q nx ny sx sy ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩

/-- **Main 2-D connectivity equivalence on open patches**: on any open 2-D patch interior of two
simple open knot sequences `kx`, `ky` of degree `q`, the global-find set `p2NGlobal`, the
chopped-1D product `p2NEfficient`, and the patch-by-patch set `p2NPatch` all coincide and have
exact cardinality `(q + 1) ^ 2`. -/
theorem p2NGlobal_eq_p2NPatch_of_mem_openPatch {kx ky : ℕ → ℝ} {q mx my sx sy : ℕ}
    {ax bx ay by_ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hkx : BSpline.IsSimpleOpenKnot kx q mx ax bx)
    (hky : BSpline.IsSimpleOpenKnot ky q my ay by_)
    (hsx_lo : q ≤ sx) (hsx_hi : sx < BSpline.numBasis q mx)
    (hsy_lo : q ≤ sy) (hsy_hi : sy < BSpline.numBasis q my)
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1)))
    (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1))) :
    p2NGlobal kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x =
        p2NEfficient kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x ∧
      p2NEfficient kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x =
        p2NPatch q (BSpline.numBasis q mx) (BSpline.numBasis q my) sx sy ∧
      (p2NGlobal kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x).card = (q + 1) ^ 2 := by
  have hx1 := activeIdx1D_eq_patchWindow1D_of_mem_Ioo hkx hsx_lo hsx_hi hx
  have hy1 := activeIdx1D_eq_patchWindow1D_of_mem_Ioo hky hsy_lo hsy_hi hy
  have hge := p2NGlobal_eq_p2NEfficient kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x
  have hep : p2NEfficient kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x =
      p2NPatch q (BSpline.numBasis q mx) (BSpline.numBasis q my) sx sy := by
    rw [p2NEfficient_def, p2NPatch_def, hx1.1, hy1.1]
  have hcard :
      (p2NGlobal kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x).card = (q + 1) ^ 2 := by
    rw [hge, p2NEfficient_def, Finset.card_product, hx1.2, hy1.2, sq]
  exact ⟨hge, hep, hcard⟩

private lemma min'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : s.min' hs = t.min' ht := by subst h; rfl

private lemma mem_image_p2NGlobal_iff_window {kx ky : ℕ → ℝ} {q mx my sx sy : ℕ}
    {ax bx ay by_ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hkx : BSpline.IsSimpleOpenKnot kx q mx ax bx)
    (hky : BSpline.IsSimpleOpenKnot ky q my ay by_)
    (hsx_lo : q ≤ sx) (hsx_hi : sx < BSpline.numBasis q mx)
    (hsy_lo : q ≤ sy) (hsy_hi : sy < BSpline.numBasis q my)
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1)))
    (k : ℕ) :
    k ∈ (p2NGlobal kx ky q (BSpline.numBasis q mx) (BSpline.numBasis q my) x).image
        (fun I ↦ (nodeIdxEquiv (BSpline.numBasis q mx) (BSpline.numBasis q my) I).val) ↔
      ∃ r < q + 1, ∃ j ∈ activeIdx1D ky q (BSpline.numBasis q my) (x 1),
        (((activeIdx1D kx q (BSpline.numBasis q mx) (x 0)).min'
          (activeIdx1D_nonempty_of_mem_Ioo hkx.monotone hsx_lo hsx_hi hx)).val + r) *
          BSpline.numBasis q my + j.val = k := by
  have hx1 := (activeIdx1D_eq_patchWindow1D_of_mem_Ioo hkx hsx_lo hsx_hi hx).1
  have hmain := p2NGlobal_eq_p2NPatch_of_mem_openPatch hkx hky hsx_lo hsx_hi hsy_lo hsy_hi hx hy
  have hmin : ((activeIdx1D kx q (BSpline.numBasis q mx) (x 0)).min'
      (activeIdx1D_nonempty_of_mem_Ioo hkx.monotone hsx_lo hsx_hi hx)).val = sx - q := by
    rw [min'_eq_of_eq hx1 _ (patchWindow1D_nonempty hsx_lo hsx_hi),
      min'_patchWindow1D hsx_lo hsx_hi]
  rw [Finset.mem_image, hmin]
  constructor
  · rintro ⟨⟨i, j⟩, hmem, rfl⟩
    rw [hmain.1, mem_p2NEfficient, hx1, mem_patchWindow1D] at hmem; dsimp only at hmem
    refine ⟨i.val - (sx - q), by omega, j, hmem.2, ?_⟩
    rw [nodeIdxEquiv_apply_val]; dsimp only
    rw [show sx - q + (i.val - (sx - q)) = i.val by omega]
  · rintro ⟨r, hr, j, hj, rfl⟩
    refine ⟨(⟨sx - q + r, by omega⟩, j), ?_, by simp⟩
    rw [hmain.1, mem_p2NEfficient, hx1, mem_patchWindow1D]; dsimp only
    exact ⟨⟨by omega, by omega⟩, hj⟩

/-- Quadratic (`q = 2`) specialization of the linearized connectivity formula: on every open 2-D
patch interior, the row-major linearized `p2NGlobal` index set equals `p2NLinearizedQuad` (`[A, B,
C]`) computed from the first active `x`-index and `activeIdx1D` in `y`, with cardinality `9`. -/
theorem p2NGlobal_image_eq_p2NLinearizedQuad {kx ky : ℕ → ℝ} {mx my sx sy : ℕ}
    {ax bx ay by_ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hkx : BSpline.IsSimpleOpenKnot kx 2 mx ax bx)
    (hky : BSpline.IsSimpleOpenKnot ky 2 my ay by_)
    (hsx_lo : 2 ≤ sx) (hsx_hi : sx < BSpline.numBasis 2 mx)
    (hsy_lo : 2 ≤ sy) (hsy_hi : sy < BSpline.numBasis 2 my)
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1))) :
    (p2NGlobal kx ky 2 (BSpline.numBasis 2 mx) (BSpline.numBasis 2 my) x).image
        (fun I ↦ (nodeIdxEquiv (BSpline.numBasis 2 mx) (BSpline.numBasis 2 my) I).val) =
      p2NLinearizedQuad (BSpline.numBasis 2 my)
        ((activeIdx1D kx 2 (BSpline.numBasis 2 mx) (x 0)).min'
          (activeIdx1D_nonempty_of_mem_Ioo hkx.monotone hsx_lo hsx_hi hx)).val
        (activeIdx1D ky 2 (BSpline.numBasis 2 my) (x 1)) ∧
      (p2NGlobal kx ky 2 (BSpline.numBasis 2 mx) (BSpline.numBasis 2 my) x).card = 9 := by
  have hmain := p2NGlobal_eq_p2NPatch_of_mem_openPatch hkx hky hsx_lo hsx_hi hsy_lo hsy_hi hx hy
  refine ⟨Finset.ext fun k ↦ ?_, by simpa using hmain.2.2⟩
  rw [mem_image_p2NGlobal_iff_window hkx hky hsx_lo hsx_hi hsy_lo hsy_hi hx hy,
    mem_p2NLinearizedQuad]

/-- Cubic (`q = 3`) specialization of the linearized connectivity formula: on every open 2-D patch
interior, the row-major linearized `p2NGlobal` index set equals `p2NLinearizedCubic` (`[A, B, C,
D]`) computed from the first active `x`-index and `activeIdx1D` in `y`, with cardinality `16`. -/
theorem p2NGlobal_image_eq_p2NLinearizedCubic {kx ky : ℕ → ℝ} {mx my sx sy : ℕ}
    {ax bx ay by_ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hkx : BSpline.IsSimpleOpenKnot kx 3 mx ax bx)
    (hky : BSpline.IsSimpleOpenKnot ky 3 my ay by_)
    (hsx_lo : 3 ≤ sx) (hsx_hi : sx < BSpline.numBasis 3 mx)
    (hsy_lo : 3 ≤ sy) (hsy_hi : sy < BSpline.numBasis 3 my)
    (hx : x 0 ∈ Set.Ioo (kx sx) (kx (sx + 1))) (hy : x 1 ∈ Set.Ioo (ky sy) (ky (sy + 1))) :
    (p2NGlobal kx ky 3 (BSpline.numBasis 3 mx) (BSpline.numBasis 3 my) x).image
        (fun I ↦ (nodeIdxEquiv (BSpline.numBasis 3 mx) (BSpline.numBasis 3 my) I).val) =
      p2NLinearizedCubic (BSpline.numBasis 3 my)
        ((activeIdx1D kx 3 (BSpline.numBasis 3 mx) (x 0)).min'
          (activeIdx1D_nonempty_of_mem_Ioo hkx.monotone hsx_lo hsx_hi hx)).val
        (activeIdx1D ky 3 (BSpline.numBasis 3 my) (x 1)) ∧
      (p2NGlobal kx ky 3 (BSpline.numBasis 3 mx) (BSpline.numBasis 3 my) x).card = 16 := by
  have hmain := p2NGlobal_eq_p2NPatch_of_mem_openPatch hkx hky hsx_lo hsx_hi hsy_lo hsy_hi hx hy
  refine ⟨Finset.ext fun k ↦ ?_, by simpa using hmain.2.2⟩
  rw [mem_image_p2NGlobal_iff_window hkx hky hsx_lo hsx_hi hsy_lo hsy_hi hx hy,
    mem_p2NLinearizedCubic]

/-! ### 4. Concrete Fig. 1 Quadratic Benchmark and Boundary Sharpness Witnesses -/

/-- Global quadratic open knot vector `{0, 0, 0, 1, 2, 3, 4, 4, 4}` in the `x`-direction
(`q = 2`, `m = 9`, `nx = 6` basis functions, `4` unit spans on `[0, 4]`). -/
def fig1KnotX (j : ℕ) : ℝ := if j ≤ 2 then 0 else if 6 ≤ j then 4 else ((j - 2 : ℕ) : ℝ)
/-- Definitional formula for `BSplineMPM.fig1KnotX`. -/
theorem fig1KnotX_def :
    fig1KnotX = fun j ↦ if j ≤ 2 then 0 else if 6 ≤ j then 4 else ((j - 2 : ℕ) : ℝ) := rfl
/-- Pointwise evaluation of `BSplineMPM.fig1KnotX`. -/
@[simp, grind =]
theorem fig1KnotX_apply (j : ℕ) :
    fig1KnotX j = if j ≤ 2 then 0 else if 6 ≤ j then 4 else ((j - 2 : ℕ) : ℝ) := rfl

/-- Global quadratic open knot vector `{0, 0, 0, 1, 2, 3, 3, 3}` in the `y`-direction
(`q = 2`, `m = 8`, `ny = 5` basis functions, `3` unit spans on `[0, 3]`). -/
def fig1KnotY (j : ℕ) : ℝ := if j ≤ 2 then 0 else if 5 ≤ j then 3 else ((j - 2 : ℕ) : ℝ)
/-- Definitional formula for `BSplineMPM.fig1KnotY`. -/
theorem fig1KnotY_def :
    fig1KnotY = fun j ↦ if j ≤ 2 then 0 else if 5 ≤ j then 3 else ((j - 2 : ℕ) : ℝ) := rfl
/-- Pointwise evaluation of `BSplineMPM.fig1KnotY`. -/
@[simp, grind =]
theorem fig1KnotY_apply (j : ℕ) :
    fig1KnotY j = if j ≤ 2 then 0 else if 5 ≤ j then 3 else ((j - 2 : ℕ) : ℝ) := rfl

private lemma isSimpleOpenKnot_unitClamped (q d : ℕ) (hd : 0 < d) :
    BSpline.IsSimpleOpenKnot
      (fun j ↦ if j ≤ q then 0 else if q + d ≤ j then (d : ℝ) else ((j - q : ℕ) : ℝ))
      q (2 * q + d + 1) 0 (d : ℝ) := by
  rw [BSpline.isSimpleOpenKnot_iff]
  have htop : 2 * q + d + 1 - q - 1 = q + d := by omega
  refine ⟨by omega, by exact_mod_cast hd, ?_, fun j hj ↦ by simp [hj], ?_, ?_⟩
  · intro i j hij; dsimp only; split_ifs
    · exact le_rfl
    · exact_mod_cast Nat.zero_le d
    · exact_mod_cast Nat.zero_le (j - q)
    · omega
    · exact le_rfl
    · omega
    · omega
    · exact_mod_cast (by omega : i - q ≤ d)
    · exact_mod_cast (by omega : i - q ≤ j - q)
  · intro i hi j hj hij; rw [htop, Set.mem_Icc] at hi hj; dsimp only; split_ifs
    · omega
    · exact_mod_cast hd
    · exact_mod_cast (by omega : 0 < j - q)
    · omega
    · omega
    · omega
    · omega
    · exact_mod_cast (by omega : i - q < d)
    · exact_mod_cast (by omega : i - q < j - q)
  · intro j hj; rw [htop] at hj; simp [show ¬ j ≤ q by omega, hj]

/-- `BSplineMPM.fig1KnotX` is a quadratic simple open knot sequence on `[0, 4]` with `m = 9`
(`BSpline.numBasis 2 9 = 6`). -/
theorem isSimpleOpenKnot_fig1KnotX : BSpline.IsSimpleOpenKnot fig1KnotX 2 9 0 4 := by
  simpa [fig1KnotX_def] using isSimpleOpenKnot_unitClamped 2 4 (by decide)

/-- `BSplineMPM.fig1KnotY` is a quadratic simple open knot sequence on `[0, 3]` with `m = 8`
(`BSpline.numBasis 2 8 = 5`). -/
theorem isSimpleOpenKnot_fig1KnotY : BSpline.IsSimpleOpenKnot fig1KnotY 2 8 0 3 := by
  simpa [fig1KnotY_def] using isSimpleOpenKnot_unitClamped 2 3 (by decide)

/-- **Internal hatched patch benchmark**: for `x_int = (3 / 2, 3 / 2)` inside `(1, 2) × (1, 2)` on
`fig1KnotX × fig1KnotY`, the 1-based linearized `p2NGlobal` connectivity set equals
`{7, 8, 9, 12, 13, 14, 17, 18, 19}` identically. -/
theorem fig1_internalPatch_p2NOneBased :
    let x_int : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
    (p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_int).image (fun I ↦ nodeOneBasedIdx 5 I.1 I.2) =
      {7, 8, 9, 12, 13, 14, 17, 18, 19} := by
  intro x_int
  have hp : p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_int = p2NPatch 2 6 5 3 3 := by
    rw [p2NGlobal_eq_p2NEfficient, p2NEfficient_def, p2NPatch_def,
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone isSimpleOpenKnot_fig1KnotX.monotone
        2 6 3 (by simp [x_int, fig1KnotX_apply]; norm_num),
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone isSimpleOpenKnot_fig1KnotY.monotone
        2 5 3 (by simp [x_int, fig1KnotY_apply]; norm_num)]
  rw [hp]; decide

/-- **External hatched patch benchmark**: for `x_ext = (7 / 2, 5 / 2)` inside `(3, 4) × (2, 3)` on
`fig1KnotX × fig1KnotY`, the 1-based linearized `p2NGlobal` connectivity set equals
`{18, 19, 20, 23, 24, 25, 28, 29, 30}` identically. -/
theorem fig1_externalPatch_p2NOneBased :
    let x_ext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(7 / 2 : ℝ), 5 / 2]
    (p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_ext).image (fun I ↦ nodeOneBasedIdx 5 I.1 I.2) =
      {18, 19, 20, 23, 24, 25, 28, 29, 30} := by
  intro x_ext
  have hp : p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_ext = p2NPatch 2 6 5 5 4 := by
    rw [p2NGlobal_eq_p2NEfficient, p2NEfficient_def, p2NPatch_def,
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone isSimpleOpenKnot_fig1KnotX.monotone
        2 6 5 (by simp [x_ext, fig1KnotX_apply]; norm_num),
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone isSimpleOpenKnot_fig1KnotY.monotone
        2 5 4 (by simp [x_ext, fig1KnotY_apply]; norm_num)]
  rw [hp]; decide

/-- **Joint P2G / G2P conservation witness on the `4 × 3` quadratic open-knot grid**: for four
unit-mass material points inside the internal patch `(1, 2) × (1, 2)`, lumped nodal mass conserves
total mass `4`, the gradients sum to `0`, and G2P interpolation reproduces any constant displacement
vector. -/
theorem fig1_internalPatch_p2g_g2p_witness (v : EuclideanSpace ℝ (Fin 2)) :
    let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(5 / 4 : ℝ), 5 / 4], WithLp.toLp 2 ![(7 / 4 : ℝ), 5 / 4],
        WithLp.toLp 2 ![(5 / 4 : ℝ), 7 / 4], WithLp.toLp 2 ![(7 / 4 : ℝ), 7 / 4]]
    (∑ I : Fin 6 × Fin 5, lumpedNodalMass fig1KnotX fig1KnotY 2 pos (fun _ ↦ 1) I.1.val I.2.val =
        4) ∧
      (interpDispl fig1KnotX fig1KnotY 2 6 5 (fun _ ↦ v) (pos 0) = v) ∧
      (∑ I : Fin 6 × Fin 5, shapeGrad2D fig1KnotX fig1KnotY 2 I.1.val I.2.val (pos 0) = 0) := by
  intro pos
  have hpos : ∀ p : Fin 4,
      pos p 0 ∈ Set.Ico (fig1KnotX 2) (fig1KnotX 6) ∧
      pos p 1 ∈ Set.Ico (fig1KnotY 2) (fig1KnotY 5) := fun p ↦ by
    fin_cases p <;> simp [pos, fig1KnotX_apply, fig1KnotY_apply] <;> norm_num
  have hmass := sum_lumpedNodalMass_eq_sum_mass isSimpleOpenKnot_fig1KnotX.monotone
    isSimpleOpenKnot_fig1KnotY.monotone (q := 2) (nx := 6) (ny := 5) (by decide) (by decide)
    pos (fun _ ↦ 1) hpos
  exact ⟨by simpa using hmass,
    interpDispl_const isSimpleOpenKnot_fig1KnotX.monotone isSimpleOpenKnot_fig1KnotY.monotone
      (by decide) (by decide) (hpos 0).1 (hpos 0).2 v,
    sum_shapeGrad2D_eq_zero isSimpleOpenKnot_fig1KnotX.monotone isSimpleOpenKnot_fig1KnotY.monotone
      (hpos 0).1 (hpos 0).2⟩

private lemma fig1KnotX_activeIdx1D_at_one :
    activeIdx1D fig1KnotX 2 6 1 = {⟨1, by decide⟩, ⟨2, by decide⟩} ∧
      BSpline.basis fig1KnotX 2 0 1 = 0 ∧ BSpline.basis fig1KnotX 2 3 1 = 0 := by
  have hk_mono := isSimpleOpenKnot_fig1KnotX.monotone
  have hb0_1 : BSpline.basis fig1KnotX 0 1 1 = 0 := by simp [BSpline.basis_zero_apply]
  have hb0_2 : BSpline.basis fig1KnotX 0 2 1 = 0 := by simp [BSpline.basis_zero_apply]
  have hb0_3 : BSpline.basis fig1KnotX 0 3 1 = 1 := by simp [BSpline.basis_zero_apply]
  have hb0_4 : BSpline.basis fig1KnotX 0 4 1 = 0 := by simp [BSpline.basis_zero_apply]
  have hb0_5 : BSpline.basis fig1KnotX 0 5 1 = 0 := by simp [BSpline.basis_zero_apply]
  have hb1_1 : BSpline.basis fig1KnotX 1 1 1 = 0 := by
    rw [BSpline.basis_succ_apply, hb0_1, hb0_2]; simp
  have hb1_2 : BSpline.basis fig1KnotX 1 2 1 = 1 := by
    rw [BSpline.basis_succ_apply, hb0_2, hb0_3]; simp [fig1KnotX_apply]; norm_num
  have hb1_3 : BSpline.basis fig1KnotX 1 3 1 = 0 := by
    rw [BSpline.basis_succ_apply, hb0_3, hb0_4]; simp [fig1KnotX_apply]
  have hb1_4 : BSpline.basis fig1KnotX 1 4 1 = 0 := by
    rw [BSpline.basis_succ_apply, hb0_4, hb0_5]; simp
  have hb2_0 : BSpline.basis fig1KnotX 2 0 1 = 0 :=
    BSpline.basis_eq_zero_of_le hk_mono (by simp [fig1KnotX_apply])
  have hb2_1 : BSpline.basis fig1KnotX 2 1 1 = 1 / 2 := by
    rw [BSpline.basis_succ_apply, hb1_1, hb1_2]; simp [fig1KnotX_apply]; norm_num
  have hb2_2 : BSpline.basis fig1KnotX 2 2 1 = 1 / 2 := by
    rw [BSpline.basis_succ_apply, hb1_2, hb1_3]; simp [fig1KnotX_apply]
  have hb2_3 : BSpline.basis fig1KnotX 2 3 1 = 0 := by
    rw [BSpline.basis_succ_apply, hb1_3, hb1_4]; simp
  have hb2_4 : BSpline.basis fig1KnotX 2 4 1 = 0 :=
    BSpline.basis_eq_zero_of_lt hk_mono (by simp [fig1KnotX_apply])
  have hb2_5 : BSpline.basis fig1KnotX 2 5 1 = 0 :=
    BSpline.basis_eq_zero_of_lt hk_mono (by simp [fig1KnotX_apply])
  refine ⟨?_, hb2_0, hb2_3⟩
  ext i
  rw [mem_activeIdx1D, Finset.mem_insert, Finset.mem_singleton]
  fin_cases i <;> simp [hb2_0, hb2_1, hb2_2, hb2_3, hb2_4, hb2_5]

/-- **Sharpness / interior-knot erratum witness**: on the quadratic simple open knot vector
`BSplineMPM.fig1KnotX` (`q = 2`, `m = 9`, `nx = 6`), at the strictly interior knot
`x = fig1KnotX 3 = 1`, both `N_{0,2}(1) = 0` and `N_{3,2}(1) = 0`, so `activeIdx1D` drops to
cardinality `2 < 3 = q + 1`. -/
theorem exists_interior_knot_card_activeIdx1D_lt :
    ∃ x ∈ Set.Ioo (0 : ℝ) 4,
      BSpline.basis fig1KnotX 2 0 x = 0 ∧ BSpline.basis fig1KnotX 2 3 x = 0 ∧
      activeIdx1D fig1KnotX 2 6 x = {⟨1, by decide⟩, ⟨2, by decide⟩} ∧
      (activeIdx1D fig1KnotX 2 6 x).card < 2 + 1 := by
  obtain ⟨hact, hb0, hb3⟩ := fig1KnotX_activeIdx1D_at_one
  refine ⟨1, ⟨by norm_num, by norm_num⟩, hb0, hb3, hact, ?_⟩
  rw [hact]; decide

/-- **2-D interior-knot mismatch witness**: at the interior knot-line point `(1, 3 / 2)` on
`fig1KnotX × fig1KnotY`, `p2NGlobal` has cardinality `6` while `p2NLinearizedQuad` (`[A, B, C]`)
has cardinality `9`, so the linearized `[A, B, C]` formula does not equal `p2NGlobal` on interior
knot lines. -/
theorem exists_interior_knot_p2NGlobal_ne_p2NLinearizedQuad :
    let x_knot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 3 / 2]
    ∃ hne : (activeIdx1D fig1KnotX 2 6 (x_knot 0)).Nonempty,
      (p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_knot).card = 6 ∧
      (p2NLinearizedQuad 5 ((activeIdx1D fig1KnotX 2 6 (x_knot 0)).min' hne).val
        (activeIdx1D fig1KnotY 2 5 (x_knot 1))).card = 9 ∧
      (p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_knot).image
        (fun I ↦ (nodeIdxEquiv 6 5 I).val) ≠
        p2NLinearizedQuad 5 ((activeIdx1D fig1KnotX 2 6 (x_knot 0)).min' hne).val
          (activeIdx1D fig1KnotY 2 5 (x_knot 1)) := by
  intro x_knot
  have hx0 : activeIdx1D fig1KnotX 2 6 (x_knot 0) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    simpa [x_knot] using fig1KnotX_activeIdx1D_at_one.1
  have hy1 : activeIdx1D fig1KnotY 2 5 (x_knot 1) = patchWindow1D 2 5 3 :=
    activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone isSimpleOpenKnot_fig1KnotY.monotone 2 5 3
      (by simp [x_knot, fig1KnotY_apply]; norm_num)
  have hne : (activeIdx1D fig1KnotX 2 6 (x_knot 0)).Nonempty := by
    rw [hx0]; exact ⟨⟨1, by decide⟩, by simp⟩
  have hcard_glob : (p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_knot).card = 6 := by
    rw [p2NGlobal_eq_p2NEfficient, p2NEfficient_def, Finset.card_product, hx0, hy1]; decide
  have hmin : ((activeIdx1D fig1KnotX 2 6 (x_knot 0)).min' hne).val = 1 := by
    rw [min'_eq_of_eq hx0 hne ⟨⟨1, by decide⟩, by simp⟩]; decide
  have hcard_lin : (p2NLinearizedQuad 5
      ((activeIdx1D fig1KnotX 2 6 (x_knot 0)).min' hne).val
      (activeIdx1D fig1KnotY 2 5 (x_knot 1))).card = 9 := by rw [hmin, hy1]; decide
  refine ⟨hne, hcard_glob, hcard_lin, fun heq ↦ ?_⟩
  have hcard_img : ((p2NGlobal fig1KnotX fig1KnotY 2 6 5 x_knot).image
      (fun I ↦ (nodeIdxEquiv 6 5 I).val)).card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (nodeIdxEquiv 6 5).injective (Fin.ext h)),
      hcard_glob]
  rw [heq, hcard_lin] at hcard_img; omega

/-- **Clamped-boundary derivative sharpness witness**: at the left boundary `x = 0` of
`BSplineMPM.fig1KnotX`, `BSpline.basis fig1KnotX 2 1 0 = 0` (so index `1 ∉ activeIdx1D`), yet
`BSplineMPM.basisDeriv fig1KnotX 2 1 0 = 2 ≠ 0`, demonstrating why chopping derivatives by
`activeIdx1D` requires an open patch interior. -/
theorem exists_boundary_knot_deriv_dropped_by_activeIdx1D :
    (⟨1, by decide⟩ : Fin 6) ∉ activeIdx1D fig1KnotX 2 6 0 ∧
      BSpline.basis fig1KnotX 2 1 0 = 0 ∧ basisDeriv fig1KnotX 2 1 0 = 2 := by
  have hb0_1 : BSpline.basis fig1KnotX 0 1 0 = 0 := by simp [BSpline.basis_zero_apply]
  have hb0_2 : BSpline.basis fig1KnotX 0 2 0 = 1 := by simp [BSpline.basis_zero_apply]
  have hb0_3 : BSpline.basis fig1KnotX 0 3 0 = 0 := by simp [BSpline.basis_zero_apply]
  have hb1_1 : BSpline.basis fig1KnotX 1 1 0 = 1 := by
    rw [BSpline.basis_succ_apply, hb0_1, hb0_2]; simp [fig1KnotX_apply]
  have hb1_2 : BSpline.basis fig1KnotX 1 2 0 = 0 := by
    rw [BSpline.basis_succ_apply, hb0_2, hb0_3]; simp [fig1KnotX_apply]
  have hb2_1 : BSpline.basis fig1KnotX 2 1 0 = 0 := by
    rw [BSpline.basis_succ_apply, hb1_1, hb1_2]; simp [fig1KnotX_apply]
  have hd2_1 : basisDeriv fig1KnotX 2 1 0 = 2 := by
    rw [basisDeriv_succ_apply, hb1_1, hb1_2]; simp [fig1KnotX_apply]; norm_num
  exact ⟨by simp [hb2_1], hb2_1, hd2_1⟩

/-- **Cubic (`q = 3`) open-patch benchmark witness**: non-vacuity witness confirming that a pair
of cubic simple open knot vectors (`m = 10`, `n = 6` basis functions, `3` spans on `[0, 3]`)
jointly satisfies `p2NGlobal_image_eq_p2NLinearizedCubic` with exact cardinality `16` and exact
2-D partition of unity and zero-sum gradient identities. -/
theorem exists_cubic_openPatch_benchmark :
    let k : ℕ → ℝ := fun j ↦ if j ≤ 3 then 0 else if 6 ≤ j then 3 else ((j - 3 : ℕ) : ℝ)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
    BSpline.IsSimpleOpenKnot k 3 10 0 3 ∧ (p2NGlobal k k 3 6 6 x).card = 16 ∧
      (∑ I : Fin 6 × Fin 6, shapeFun2D k k 3 I.1.val I.2.val x = 1) ∧
      (∑ I : Fin 6 × Fin 6, shapeGrad2D k k 3 I.1.val I.2.val x = 0) := by
  intro k x
  have hk : BSpline.IsSimpleOpenKnot k 3 10 0 3 := by
    simpa [k] using isSimpleOpenKnot_unitClamped 3 3 (by decide)
  have hcard : (p2NGlobal k k 3 6 6 x).card = 16 := by
    rw [p2NGlobal_eq_p2NEfficient, p2NEfficient_def, Finset.card_product,
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hk.monotone 3 6 4
        (by simp [x, k]; norm_num),
      activeIdx1D_eq_patchWindow1D_of_mem_Ioo_of_monotone hk.monotone 3 6 4
        (by simp [x, k]; norm_num),
      card_patchWindow1D (by decide) (by decide)]
  have hx_dom : x 0 ∈ Set.Ico (k 3) (k 6) := by simp [x, k]; norm_num
  have hy_dom : x 1 ∈ Set.Ico (k 3) (k 6) := by simp [x, k]; norm_num
  exact ⟨hk, hcard,
    sum_shapeFun2D_eq_one hk.monotone hk.monotone (by decide) (by decide) hx_dom hy_dom,
    sum_shapeGrad2D_eq_zero hk.monotone hk.monotone hx_dom hy_dom⟩

end Papers.arxiv_2609_26104
