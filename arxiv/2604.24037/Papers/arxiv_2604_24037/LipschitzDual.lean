module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzFree.LipZero
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_24037.SpectralCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Lipschitz Dual Space, Lipschitz Dual Operator, and Riesz Spectral Decomposition

This module formalizes:
1. The Lipschitz dual space `LipDualSpace D o` (`LipZeroMap D o ℝ`) and completeness/closedness
   of pointed self-map subspaces (`lipZero_completeSpace`, `lipZeroSelfMaps_isClosed`).
2. The Lipschitz dual operator `lipDualOp`, its exact operator norm `‖lipDualOp o hT‖ = lubLip D T`,
   and Theorem 5.1 (`opSpectralRadius (lipDualOp o hT) = lipNumber D T`).
3. Riesz spectral decomposition of `A.complexify` and complementary subspace norm decay
   (Section 3.3 / Lemma 3).
4. Appendix B.2 non-compactness counterexample (`not_isCompactOperator_lipDualOp_id_Icc`) and
   sharp corrected Arzelà–Ascoli compactness into `C(D, ℝ)`
   (`isCompactOperator_toContinuousMap_comp_lipDualOp`).

## Main declarations

- `Papers.«arxiv-2604.24037».LipDualSpace`, `Papers.«arxiv-2604.24037».lipDualOp`,
  `Papers.«arxiv-2604.24037».norm_lipDualOp_eq`,
  `Papers.«arxiv-2604.24037».opSpectralRadius_lipDualOp_eq`: Lipschitz dual operator and
  its exact spectral radius identity.
- `Papers.«arxiv-2604.24037».rieszProjection_spectral_decomposition`,
  `Papers.«arxiv-2604.24037».tendsto_pow_sub_projection_of_opSpectralRadius_lt_one`:
  Riesz spectral splitting and complementary convergence.
- `Papers.«arxiv-2604.24037».not_isCompactOperator_lipDualOp_id_Icc`,
  `Papers.«arxiv-2604.24037».isCompactOperator_toContinuousMap_comp_lipDualOp`:
  Appendix B.2 non-compactness counterexample and corrected compactness into `C(D, ℝ)`.

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- Section 3.3.2–3.3.3 (`\label{lemmas}`, `\label{dess}`, `\label{des}`, `\label{props}`,
  `\label{lemma5}`): `LipDualSpace`, `lipDualOp`, `opSpectralRadius_lipDualOp_eq`,
  `rieszProjection_spectral_decomposition`.
- Appendix B.2 (`\label{dual}`): `not_isCompactOperator_lipDualOp_id_Icc`,
  `isCompactOperator_toContinuousMap_comp_lipDualOp`.
-/

@[expose] public section

open Filter Metric Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2604_24037

section LipDual

/-- For a subset `D` of a pseudometric space `M` with basepoint `o : D`, the Banach space
`LipZeroMap D o ℝ` is complete. -/
theorem lipZero_completeSpace {M : Type*} [PseudoMetricSpace M] (D : Set M) (o : D) :
    CompleteSpace (LipZeroMap D o ℝ) :=
  inferInstance

/-- Subset of pointed maps in `LipZeroMap E o E` mapping a closed subset `D` into `D`,
which is closed in `LipZeroMap E o E`. -/
theorem lipZeroSelfMaps_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_closed : IsClosed D) (o : E) :
    IsClosed { f : LipZeroMap E o E | MapsTo (f : E → E) D D } := by
  have heq : { f : LipZeroMap E o E | MapsTo (f : E → E) D D } =
      ⋂ x ∈ D, (LipZeroMap.eval (o := o) (X := E) x) ⁻¹' D := by
    ext f
    simp [MapsTo]
  rw [heq]
  exact isClosed_biInter fun x _ ↦ hD_closed.preimage (LipZeroMap.eval x).continuous

/-- Subset of pointed Lipschitz maps `f : LipZeroMap D o E` mapping `D` into `D`
(`∀ x : D, f x ∈ D`), which is closed (hence complete) in the Banach space `LipZeroMap D o E`
whenever `D` is closed. -/
theorem lipZeroSelfMapsD_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_closed : IsClosed D) (o : D) :
    IsClosed { f : LipZeroMap D o E | ∀ x : D, f x ∈ D } := by
  have heq : { f : LipZeroMap D o E | ∀ x : D, f x ∈ D } =
      ⋂ x : D, (LipZeroMap.eval (o := o) (X := E) x) ⁻¹' D := by
    ext f; simp
  rw [heq]
  exact isClosed_iInter fun x ↦ hD_closed.preimage (LipZeroMap.eval x).continuous

/-- **The Lipschitz dual space `D_L^*`**, defined canonically as the real Banach space
`LipZeroMap D o ℝ` of real-valued Lipschitz functions on the pointed domain `(D, o)` vanishing
at the distinguished basepoint `o ∈ D` (with the optimal Lipschitz norm `‖φ‖ = L_D(φ)`). -/
abbrev LipDualSpace {M : Type*} [PseudoMetricSpace M] (D : Set M) (o : D) : Type _ :=
  LipZeroMap D o ℝ

/-- Distance recovery from the unit ball of `LipDualSpace D o`:
for every `x : D`, `dist x o = sSup { |f x| | f ∈ D_L^*, ‖f‖ ≤ 1 }`. -/
theorem dist_eq_sSup_lipDual {M : Type*} [PseudoMetricSpace M] {D : Set M}
    (o x : D) :
    dist x o = sSup { r : ℝ | ∃ f : LipDualSpace D o, ‖f‖ ≤ 1 ∧ r = |f x| } := by
  let S : Set ℝ := { r : ℝ | ∃ f : LipDualSpace D o, ‖f‖ ≤ 1 ∧ r = |f x| }
  let φ : LipDualSpace D o := LipZeroMap.distSubSMul (o := o) o (1 : ℝ)
  have hφ_norm : ‖φ‖ ≤ 1 := by
    simpa using LipZeroMap.norm_distSubSMul_le (o := o) o (1 : ℝ)
  have hφ_apply : |φ x| = dist x o := by
    simp [φ, LipZeroMap.distSubSMul_apply, abs_of_nonneg dist_nonneg]
  have hS_ne : S.Nonempty := ⟨dist x o, φ, hφ_norm, hφ_apply.symm⟩
  have hupper : ∀ r ∈ S, r ≤ dist x o := by
    rintro r ⟨f, hf, rfl⟩
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * dist x o := f.norm_apply_le x
      _ ≤ 1 * dist x o := mul_le_mul_of_nonneg_right hf dist_nonneg
      _ = dist x o := one_mul _
  exact le_antisymm (le_csSup ⟨dist x o, hupper⟩ ⟨φ, hφ_norm, hφ_apply.symm⟩)
    (csSup_le hS_ne hupper)

/-- **Pointwise norm recovery on `D` (`0 ∈ D`) via `LipDualSpace`**:
for any `x : D` in a subset `D` of a seminormed space containing `0`,
`‖x.1‖ = sSup { |f x| | f ∈ D_L^*, ‖f‖ ≤ 1 }`. -/
theorem norm_point_eq_sSup_lipDual {E : Type*} [SeminormedAddCommGroup E]
    {D : Set E} (h0 : (0 : E) ∈ D) (x : D) :
    ‖x.1‖ = sSup { r : ℝ | ∃ f : LipDualSpace D ⟨0, h0⟩, ‖f‖ ≤ 1 ∧ r = |f x| } := by
  simpa [Subtype.dist_eq, dist_zero_right] using dist_eq_sSup_lipDual ⟨0, h0⟩ x

/-- Norm recovery formula on `LipDualSpace D o`:
`‖φ‖ = sSup { |φ x - φ y| / dist x y | x, y : D, x ≠ y }` when `D` is a nontrivial subset of
a metric space `M`. -/
theorem norm_eq_sSup_lipDual {M : Type*} [MetricSpace M] {D : Set M} (hD : D.Nontrivial)
    (o : D) (φ : LipDualSpace D o) :
    ‖φ‖ = sSup { r : ℝ | ∃ x y : D, x ≠ y ∧ r = |φ x - φ y| / dist x y } := by
  let S : Set ℝ := { r : ℝ | ∃ x y : D, x ≠ y ∧ r = |φ x - φ y| / dist x y }
  have : Nontrivial D := hD.coe_sort
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne D
  have hS_ne : S.Nonempty := ⟨|φ x₀ - φ y₀| / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖φ‖, ?_⟩
    rintro r ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (by
      simpa only [Real.norm_eq_abs] using φ.norm_sub_apply_le x y)
  refine le_antisymm ?_ ?_
  · refine (φ.norm_le_iff (le_trans (div_nonneg (abs_nonneg _) dist_nonneg)
      (le_csSup hS_bdd ⟨x₀, y₀, hne₀, rfl⟩))).mpr fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simpa only [Real.norm_eq_abs] using
        (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup hS_bdd ⟨x, y, hxy, rfl⟩)
  · refine csSup_le hS_ne ?_
    rintro r ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (by
      simpa only [Real.norm_eq_abs] using φ.norm_sub_apply_le x y)

/-- **The Lipschitz dual operator `T_L^* : D_L^* →L[ℝ] D_L^*`** associated with a Lipschitz
self-map `T` on `D`, defined by `(T_L^* φ)(x) = φ(T x) - φ(T o)` (which reduces to `φ(T x)`
whenever `T o = o`). -/
noncomputable def lipDualOp {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) :
    LipDualSpace D o →L[ℝ] LipDualSpace D o :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        LipZeroMap.mkOfIsLipschitz
          (fun x : D ↦ φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T o.1, hT.1 o.2⟩)
          (Metric.isLipschitz_iff_exists_real.mpr ⟨‖φ‖ * lubLip D T,
            mul_nonneg (norm_nonneg φ) (lubLip_nonneg D T), fun x y ↦ by
              rw [dist_eq_norm, sub_sub_sub_cancel_right]
              calc ‖φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T y.1, hT.1 y.2⟩‖
                  ≤ ‖φ‖ * dist (⟨T x.1, hT.1 x.2⟩ : D) ⟨T y.1, hT.1 y.2⟩ :=
                    φ.norm_sub_apply_le _ _
                _ ≤ ‖φ‖ * (lubLip D T * dist x y) := by
                    gcongr
                    simpa only [Subtype.dist_eq] using
                      dist_le_lubLip_mul_dist hT.2 x.2 y.2
                _ = (‖φ‖ * lubLip D T) * dist x y := (mul_assoc _ _ _).symm⟩)
          (sub_self _)
      map_add' := fun φ ψ ↦ by ext x; simp; ring
      map_smul' := fun c φ ↦ by ext x; simp; ring }
    (lubLip D T)
    (fun φ ↦ by
      refine ((LipZeroMap.norm_le_iff (mul_nonneg (lubLip_nonneg D T) (norm_nonneg φ))).mpr
        fun x y ↦ ?_)
      change ‖(φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T o.1, hT.1 o.2⟩) -
          (φ ⟨T y.1, hT.1 y.2⟩ - φ ⟨T o.1, hT.1 o.2⟩)‖ ≤ lubLip D T * ‖φ‖ * dist x y
      rw [sub_sub_sub_cancel_right]
      calc ‖φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T y.1, hT.1 y.2⟩‖
          ≤ ‖φ‖ * dist (⟨T x.1, hT.1 x.2⟩ : D) ⟨T y.1, hT.1 y.2⟩ := φ.norm_sub_apply_le _ _
        _ ≤ ‖φ‖ * (lubLip D T * dist x y) := by
            gcongr; simpa only [Subtype.dist_eq] using dist_le_lubLip_mul_dist hT.2 x.2 y.2
        _ = lubLip D T * ‖φ‖ * dist x y := by ring)

@[simp]
lemma lipDualOp_apply {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (φ : LipDualSpace D o) (x : D) :
    lipDualOp o hT φ x = φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T o.1, hT.1 o.2⟩ :=
  rfl

/-- When `T o.1 = o.1`, `lipDualOp o hT φ x = φ ⟨T x.1, hT.1 x.2⟩`. -/
theorem lipDualOp_apply_of_fixedPt {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (ho : T o.1 = o.1) (φ : LipDualSpace D o)
    (x : D) :
    lipDualOp o hT φ x = φ ⟨T x.1, hT.1 x.2⟩ := by
  have ho' : (⟨T o.1, hT.1 o.2⟩ : D) = o := Subtype.ext ho
  simp [lipDualOp_apply, ho']

/-- Power formula for `lipDualOp`: `((lipDualOp o hT) ^ n) φ x = φ(T^n x) - φ(T^n o)`. -/
theorem lipDualOp_pow_apply {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (n : ℕ) (φ : LipDualSpace D o) (x : D) :
    ((lipDualOp o hT ^ n) φ) x = φ ⟨T^[n] x.1, hT.1.iterate n x.2⟩ -
      φ ⟨T^[n] o.1, hT.1.iterate n o.2⟩ := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, lipDualOp_apply,
      ih ⟨T x.1, hT.1 x.2⟩, ih ⟨T o.1, hT.1 o.2⟩]
    simp only [← Function.iterate_succ_apply]
    ring

/-- **Exact operator norm of `lipDualOp`**: `‖lipDualOp o hT‖ = lubLip D T`. -/
theorem norm_lipDualOp_eq {M : Type*} [MetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) :
    ‖lipDualOp o hT‖ = lubLip D T := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (lubLip_nonneg D T) _) ?_
  refine lubLip_le_of_forall (norm_nonneg _) fun x hx y hy ↦ ?_
  let yD : D := ⟨T y, hT.1 hy⟩
  let xD : D := ⟨T x, hT.1 hx⟩
  let φ : LipDualSpace D o := LipZeroMap.distSubSMul (o := o) yD (1 : ℝ)
  have hφ_norm : ‖φ‖ ≤ 1 := by
    simpa using LipZeroMap.norm_distSubSMul_le (o := o) yD (1 : ℝ)
  have hdiff : |lipDualOp o hT φ ⟨x, hx⟩ - lipDualOp o hT φ ⟨y, hy⟩| = dist (T x) (T y) := by
    simp only [lipDualOp_apply, sub_sub_sub_cancel_right, φ, LipZeroMap.distSubSMul_apply,
      smul_eq_mul, mul_one, yD, dist_self]
    rw [sub_zero, abs_of_nonneg dist_nonneg, Subtype.dist_eq]
  calc dist (T x) (T y)
      = ‖lipDualOp o hT φ ⟨x, hx⟩ - lipDualOp o hT φ ⟨y, hy⟩‖ := by
        rw [Real.norm_eq_abs, hdiff]
    _ ≤ ‖lipDualOp o hT φ‖ * dist (⟨x, hx⟩ : D) ⟨y, hy⟩ :=
        (lipDualOp o hT φ).norm_sub_apply_le _ _
    _ ≤ (‖lipDualOp o hT‖ * ‖φ‖) * dist x y := by
        rw [Subtype.dist_eq]
        exact mul_le_mul_of_nonneg_right ((lipDualOp o hT).le_opNorm φ) dist_nonneg
    _ ≤ (‖lipDualOp o hT‖ * 1) * dist x y := by
        gcongr
    _ = ‖lipDualOp o hT‖ * dist x y := by rw [mul_one]

/-- **Exact norm of powers of `lipDualOp`**: `‖(lipDualOp o hT) ^ n‖ = lubLip D (T^[n])`. -/
theorem norm_lipDualOp_pow_eq {M : Type*} [MetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) (n : ℕ) :
    ‖lipDualOp o hT ^ n‖ = lubLip D (T^[n]) := by
  have heq : lipDualOp o hT ^ n = lipDualOp o (hT.iterate n) := by
    ext φ x
    simp [lipDualOp_pow_apply, lipDualOp_apply]
  rw [heq, norm_lipDualOp_eq o (hT.iterate n)]

/-- **Theorem 5.1 (Spectral radius of the Lipschitz dual equals the Lip number)**:
`opSpectralRadius (lipDualOp o hT) = lipNumber D T`. -/
theorem opSpectralRadius_lipDualOp_eq {M : Type*} [MetricSpace M] {D : Set M} (o : D)
    {T : M → M} (hT : IsLipschitzSelfMap D T) :
    opSpectralRadius (lipDualOp o hT) = lipNumber D T := by
  rw [opSpectralRadius_def, lipNumber_def]
  congr 1
  ext n
  rw [norm_lipDualOp_pow_eq]

/-- **Riesz spectral decomposition for complexified bounded operators (Section 3.3 / Lemma 3)**:
given a real Banach space `E`, a bounded operator `A : E →L[ℝ] E`, and a spectral cycle `C` for
`A_ℂ.toLinearMap.toPMap ⊤` isolating a compact clopen spectral component `W`, `E_ℂ` splits as
`M ⊕ N` where `M = range P` and `N = ker P` are closed `A_ℂ`-invariant subspaces, `σ(A_ℂ|_M) = W`,
and `σ(A_ℂ|_N) = σ(A_ℂ) \ W`. -/
theorem rieszProjection_spectral_decomposition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hC : ((A.complexify : TauCeti.Complexification E →L[ℂ]
      TauCeti.Complexification E).toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    let A_op := (A.complexify : TauCeti.Complexification E →L[ℂ]
      TauCeti.Complexification E).toLinearMap.toPMap ⊤
    let P := A_op.rieszProjection C
    IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) ∧
      _root_.IsClosed (LinearMap.range P.toLinearMap : Set (TauCeti.Complexification E)) ∧
      _root_.IsClosed (LinearMap.ker P.toLinearMap : Set (TauCeti.Complexification E)) ∧
      _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hC) = W ∧
      (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).spectrum =
        _root_.spectrum ℂ A.complexify \ W := by
  refine ⟨LinearPMap.isCompl_range_ker_rieszProjection hC,
    LinearPMap.isClosed_range_rieszProjection hC,
    LinearPMap.isClosed_ker_rieszProjection _ C,
    LinearPMap.spectrum_spectralPartOnRange hC, ?_⟩
  rw [LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]

/-- If `A` commutes with `P`, then `ker P` is `A`-invariant. -/
theorem mem_ker_of_comm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A P : E →L[ℂ] E} (hcomm : A * P = P * A) {x : E} (hx : x ∈ LinearMap.ker P.toLinearMap) :
    A x ∈ LinearMap.ker P.toLinearMap := by
  rw [LinearMap.mem_ker] at hx ⊢
  change (P * A) x = 0
  rw [← hcomm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  change A (P.toLinearMap x) = 0
  rw [hx, map_zero]

/-- **Lemma 3 (Convergence on the complementary subspace `1 - P`)**:
if `A : E →L[ℂ] E` is a bounded operator on a complex normed space `E`, `P : E →L[ℂ] E` is a
bounded projection (`P * P = P`) commuting with `A` (`A * P = P * A`), and the restriction of `A`
to `N = ker P` has spectral radius strictly less than `1`, then `‖A ^ n * (1 - P)‖ → 0` as
`n → ∞`. -/
theorem tendsto_pow_sub_projection_of_opSpectralRadius_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A P : E →L[ℂ] E) (hP : P * P = P) (hcomm : A * P = P * A)
    (hN_rho : opSpectralRadius
      ((A.comp (LinearMap.ker P.toLinearMap).subtypeL).codRestrict
        (LinearMap.ker P.toLinearMap)
        (fun x ↦ mem_ker_of_comm_mul hcomm x.2)) < 1) :
    Tendsto (fun n : ℕ ↦ ‖A ^ n * (1 - P)‖) atTop (𝓝 0) := by
  let N := LinearMap.ker P.toLinearMap
  let A_N : N →L[ℂ] N := (A.comp N.subtypeL).codRestrict N fun x ↦ mem_ker_of_comm_mul hcomm x.2
  let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    have hPx : P (P x) = P x := DFunLike.congr_fun hP x
    rw [P.map_sub, hPx, sub_self]
  have hpow : ∀ n : ℕ, ∀ x : E, (A ^ n * (1 - P)) x = (A_N ^ n) (Q_N x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rfl
  have hnorm_le : ∀ n : ℕ, ‖A ^ n * (1 - P)‖ ≤ ‖A_N ^ n‖ * ‖1 - P‖ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun x ↦ ?_
    rw [hpow n x]
    have hQN : ‖Q_N x‖ = ‖(1 - P) x‖ := rfl
    calc ‖((A_N ^ n) (Q_N x) : E)‖
        = ‖(A_N ^ n) (Q_N x)‖ := rfl
      _ ≤ ‖A_N ^ n‖ * ‖Q_N x‖ := (A_N ^ n).le_opNorm _
      _ = ‖A_N ^ n‖ * ‖(1 - P) x‖ := by rw [hQN]
      _ ≤ ‖A_N ^ n‖ * (‖1 - P‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((1 - P).le_opNorm x) (norm_nonneg _)
      _ = (‖A_N ^ n‖ * ‖1 - P‖) * ‖x‖ := (mul_assoc _ _ _).symm
  have htend_AN : Tendsto (fun n : ℕ ↦ ‖A_N ^ n‖) atTop (𝓝 0) :=
    tendsto_norm_pow_zero_of_opSpectralRadius_lt_one A_N hN_rho
  have htend_rhs : Tendsto (fun n : ℕ ↦ ‖A_N ^ n‖ * ‖1 - P‖) atTop (𝓝 (0 * ‖1 - P‖)) :=
    htend_AN.mul_const _
  rw [zero_mul] at htend_rhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun n ↦ norm_nonneg _) hnorm_le

/-- **Erratum counterexample for Appendix B.2**: for the identity map `T = id` on the compact
domain `D = [-1, 1]` with basepoint `o = 0`, `lipDualOp o (id) = ContinuousLinearMap.id`, which
is NOT a compact operator on `D_L^* = Lip_0([-1, 1], ℝ)` because `Lip_0([-1, 1], ℝ)` is
infinite-dimensional. -/
theorem not_isCompactOperator_lipDualOp_id_Icc :
    let D : Set ℝ := Icc (-1) 1
    let o : D := ⟨0, mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let hid : IsLipschitzSelfMap D id := ⟨mapsTo_id D, ⟨1, LipschitzWith.id.lipschitzOnWith⟩⟩
    ¬ IsCompactOperator (lipDualOp o hid) := by
  intro D o hid hcomp
  have hid_eq : (lipDualOp o hid : LipDualSpace D o → LipDualSpace D o) = _root_.id := by
    ext1 φ
    ext x
    simp [lipDualOp_apply]
  rw [hid_eq] at hcomp
  have : FiniteDimensional ℝ (LipDualSpace D o) := FiniteDimensional.of_isCompactOperator_id hcomp
  let m : ℕ := Module.finrank ℝ (LipDualSpace D o) + 1
  let p : Fin m → LipDualSpace D o := fun k ↦
    LipZeroMap.mkOfIsLipschitz (fun x : D ↦ x.1 ^ (k.1 + 1)) (by
      rw [Metric.isLipschitz_iff_exists_real]
      refine ⟨(k.1 + 1 : ℝ), by positivity, fun x y ↦ ?_⟩
      let K : ℝ≥0 := (k.1 + 1 : ℕ)
      have hlip : LipschitzOnWith K (fun t : ℝ ↦ t ^ (k.1 + 1)) D := by
        refine (convex_Icc (-1 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
          (fun t _ ↦ (hasDerivAt_pow (k.1 + 1) t).differentiableAt) fun t ht ↦ ?_
        rw [(hasDerivAt_pow (k.1 + 1) t).deriv]
        change ‖((k.1 + 1 : ℕ) : ℝ) * t ^ (k.1 + 1 - 1)‖ ≤ (K : ℝ)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.add_sub_cancel]
        rw [mem_Icc] at ht
        have habs : |t| ≤ 1 := abs_le.mpr ht
        have hpow_le : |t| ^ k.1 ≤ 1 := pow_le_one₀ (abs_nonneg t) habs
        have hk_nn : (0 : ℝ) ≤ (k.1 + 1 : ℕ) := Nat.cast_nonneg _
        rw [abs_of_nonneg hk_nn]
        have hmul : ((k.1 + 1 : ℕ) : ℝ) * |t| ^ k.1 ≤ ((k.1 + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le hk_nn
        simpa [K] using hmul
      have hlip_le : dist (x.1 ^ (k.1 + 1)) (y.1 ^ (k.1 + 1)) ≤ (K : ℝ) * dist x y := by
        simpa only [Subtype.dist_eq] using hlip.dist_le_mul x.1 x.2 y.1 y.2
      simpa [K] using hlip_le) (by
        simp [o, zero_pow (Nat.succ_ne_zero k.1)])
  have hli : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    let poly : Polynomial ℝ := ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)
    have hpoly_zero : ∀ t ∈ Icc (-1 : ℝ) 1, poly.eval t = 0 := fun t ht ↦ by
      have hpt : LipZeroMap.eval (o := o) (X := ℝ) ⟨t, ht⟩ (∑ i : Fin m, c i • p i) =
          LipZeroMap.eval (o := o) (X := ℝ) ⟨t, ht⟩ (0 : LipDualSpace D o) :=
        congrArg (LipZeroMap.eval (o := o) (X := ℝ) ⟨t, ht⟩) hc
      rw [map_sum, map_zero] at hpt
      have heval : poly.eval t = ∑ i : Fin m, c i * t ^ (i.1 + 1) := by
        dsimp [poly]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      rw [heval]
      simpa [LipZeroMap.eval_apply, smul_eq_mul, p] using hpt
    have hinf_roots : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hpoly_eq : poly = 0 := by
      by_contra hp0
      have hsub : (Icc (-1 : ℝ) 1) ⊆ (poly.roots.toFinset : Set ℝ) := fun t ht ↦ by
        simp [Polynomial.mem_roots hp0, hpoly_zero t ht]
      exact hinf_roots ((poly.roots.toFinset.finite_toSet).subset hsub)
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (k.1 + 1)) hpoly_eq
    have hlcoeff : poly.coeff (k.1 + 1) =
        ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1)).coeff (k.1 + 1) := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      rfl
    rw [hlcoeff, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa only [Polynomial.coeff_C_mul_X_pow, ite_true] using hcoeff
    · intro j _ hjk
      have hne : j.1 + 1 ≠ k.1 + 1 := by intro h; exact hjk (Fin.ext (by omega))
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right fun heq ↦ absurd heq hne.symm
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hcard : Fintype.card (Fin m) ≤ Module.finrank ℝ (LipDualSpace D o) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- **Sharp corrected compactness theorem (Arzelà–Ascoli)**: for any compact subset `D : Set M`
with basepoint `o : D`, the canonical embedding `LipDualSpace D o →L[ℝ] C(D, ℝ)` is bounded. -/
noncomputable def lipDualToContinuousMap {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D)
    [CompactSpace D] :
    LipDualSpace D o →L[ℝ] C(D, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨φ, φ.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (sSup (range fun x : D ↦ dist x o) + 1)
    (fun φ ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by
        have hnn : 0 ≤ sSup (range fun x : D ↦ dist x o) :=
          Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ dist_nonneg
        linarith) (norm_nonneg φ))]
      intro x
      change ‖φ x‖ ≤ (sSup (range fun y : D ↦ dist y o) + 1) * ‖φ‖
      have hbdd : BddAbove (range fun y : D ↦ dist y o) := by
        obtain ⟨R, hR⟩ := (isCompact_univ (X := D)).isBounded.subset_closedBall o
        refine ⟨R, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact mem_closedBall.mp (hR (mem_univ y))
      have hdist : dist x o ≤ sSup (range fun y : D ↦ dist y o) :=
        le_csSup hbdd ⟨x, rfl⟩
      calc ‖φ x‖
          ≤ ‖φ‖ * dist x o := φ.norm_apply_le x
        _ ≤ ‖φ‖ * (sSup (range fun y : D ↦ dist y o) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg φ)
        _ = (sSup (range fun y : D ↦ dist y o) + 1) * ‖φ‖ := mul_comm _ _)

/-- **Corrected compactness theorem for `lipDualOp` into `C(D, ℝ)`**:
when `D` is compact (`[CompactSpace D]`), `lipDualToContinuousMap o ∘L lipDualOp o hT` is a
compact linear operator from `LipDualSpace D o` to `C(D, ℝ)`. -/
theorem isCompactOperator_toContinuousMap_comp_lipDualOp
    {M : Type*} [PseudoMetricSpace M] {D : Set M} (o : D) [CompactSpace D]
    {T : M → M} (hT : IsLipschitzSelfMap D T) :
    IsCompactOperator (lipDualToContinuousMap o ∘L lipDualOp o hT) := by
  have : Nonempty D := ⟨o⟩
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((lipDualToContinuousMap o ∘L lipDualOp o hT : LipDualSpace D o →L[ℝ] C(D, ℝ)) :
      LipDualSpace D o →ₗ[ℝ] C(D, ℝ)) one_pos).2 ?_
  let F : LipDualSpace D o →L[ℝ] C(D, ℝ) := lipDualToContinuousMap o ∘L lipDualOp o hT
  let ι := ContinuousMap.isometryEquivBoundedOfCompact (α := D) (β := ℝ)
  let A : Set (D →ᵇ ℝ) := ι '' (F '' closedBall 0 1)
  have h_eq : closure (⇑(F : LipDualSpace D o →ₗ[ℝ] C(D, ℝ)) '' closedBall 0 1) =
      ι.symm '' closure A := by
    have himg := ι.symm.toHomeomorph.image_closure A
    change ι.symm '' closure A = closure (ι.symm '' A) at himg
    rw [himg]
    congr 1
    ext f
    simp only [A, mem_image]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨ι (F φ), ⟨F φ, ⟨φ, hφ, rfl⟩, rfl⟩, ι.symm_apply_apply _⟩
    · rintro ⟨_, ⟨g, ⟨φ, hφ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨φ, hφ, ι.symm_apply_apply _⟩
  rw [h_eq]
  refine IsCompact.image ?_ ι.symm.continuous
  obtain ⟨R, hR⟩ := (isCompact_univ (X := D)).isBounded.subset_closedBall o
  let B := max (R * lubLip D T) 0
  have hA_compact : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) B)
      (isCompact_closedBall 0 B) A ?_ ?_
    · rintro _ x ⟨f, ⟨φ, hφ, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hφ1 : ‖φ‖ ≤ 1 := mem_closedBall_zero_iff.mp hφ
      have hfx : ι (F φ) x = lipDualOp o hT φ x := rfl
      rw [hfx, lipDualOp_apply]
      calc ‖φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T o.1, hT.1 o.2⟩‖
          ≤ ‖φ‖ * dist (⟨T x.1, hT.1 x.2⟩ : D) ⟨T o.1, hT.1 o.2⟩ := φ.norm_sub_apply_le _ _
        _ ≤ 1 * (lubLip D T * dist x o) := by
            refine mul_le_mul hφ1 ?_ dist_nonneg zero_le_one
            simpa only [Subtype.dist_eq] using dist_le_lubLip_mul_dist hT.2 x.2 o.2
        _ ≤ 1 * (lubLip D T * R) := by
            gcongr
            · exact lubLip_nonneg D T
            · exact mem_closedBall.mp (hR (mem_univ x))
        _ ≤ B := by
            rw [one_mul, mul_comm]
            exact le_max_left _ _
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ lubLip D T * t) ?_ _ ?_
      · simpa only [mul_zero] using (continuous_const_mul (lubLip D T)).tendsto 0
      · rintro x y ⟨_, f, ⟨φ, hφ, rfl⟩, rfl⟩
        have hφ1 : ‖φ‖ ≤ 1 := mem_closedBall_zero_iff.mp hφ
        change dist (lipDualOp o hT φ x) (lipDualOp o hT φ y) ≤ lubLip D T * dist x y
        rw [lipDualOp_apply, lipDualOp_apply, dist_eq_norm, sub_sub_sub_cancel_right]
        calc ‖φ ⟨T x.1, hT.1 x.2⟩ - φ ⟨T y.1, hT.1 y.2⟩‖
            ≤ ‖φ‖ * dist (⟨T x.1, hT.1 x.2⟩ : D) ⟨T y.1, hT.1 y.2⟩ := φ.norm_sub_apply_le _ _
          _ ≤ 1 * (lubLip D T * dist x y) := by
              refine mul_le_mul hφ1 ?_ dist_nonneg zero_le_one
              simpa only [Subtype.dist_eq] using dist_le_lubLip_mul_dist hT.2 x.2 y.2
          _ = lubLip D T * dist x y := one_mul _
  exact hA_compact

end LipDual

end Papers.arxiv_2604_24037
