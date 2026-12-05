module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Core Definitions for K-Identities and Scattering Equations

Core bilinear-form carriers, worldsheet rational functions, scattering equations, K-vectors,
off-shell K-identity expressions, saddle-point potentials, and projective-line coordinates for
`arXiv:2608.28311v2`.

## Main declarations

- `Papers.arxiv_2608_28311.lorentzBilinReal`: real Minkowski bilinear form from
  `TauCeti.lorentzForm`.
- `Papers.arxiv_2608_28311.minkowskiBilin`: Minkowski bilinear form on `𝕜 × (ι → 𝕜)` over any
  field `𝕜`.
- `Papers.arxiv_2608_28311.kVec`, `Papers.arxiv_2608_28311.dkVec`,
  `Papers.arxiv_2608_28311.dkVecIter`: coordinate-dependent K-vectors and their coordinate
  derivatives.
- `Papers.arxiv_2608_28311.scatteringEq`: scattering equation function `ℰ_j = k_j · K_j`.
- `Papers.arxiv_2608_28311.kIdentityLHS`: K-identity expression `K_j · K_j + 2 k_j · ∂_j K_j`.
- `Papers.arxiv_2608_28311.kFun`, `Papers.arxiv_2608_28311.kReg`,
  `Papers.arxiv_2608_28311.gFun`: worldsheet meromorphic functions `K(z)`, its regular part
  around `z_j`, and `G(z)`.
- `Papers.arxiv_2608_28311.saddlePotential`, `Papers.arxiv_2608_28311.saddlePotentialOrdered`,
  `Papers.arxiv_2608_28311.saddlePotentialGF`: real saddle-point potential functions.
- `Papers.arxiv_2608_28311.affineCoord`: finite affine coordinate extraction on `OnePoint 𝕜`
  under `OnePoint.instGLAction` / `OnePoint.instMulActionPSL`.

## Source correspondence

Corresponds to definitions in Sections 2–6 (`DK_identity_fixed__1_.tex` in
`arXiv:2608.28311`, equations `\ref{f}`, `\ref{kj}`, `\ref{spt}`, `\ref{g}`,
`\ref{k}`, `\ref{p}`, and Section 3/6 display equations) for `arXiv:2608.28311v2`.

## Formalization notes

None in the core definitions of this file; see `Papers/arxiv_2608_28311/README.md`
(`## Formalization Notes`) for statement discrepancies resolved in later sections.
-/

public section

namespace Papers.arxiv_2608_28311

open scoped InnerProductSpace OnePoint

section MinkowskiForms

/-- Real Minkowski bilinear form with mostly-plus signature `(-, +, ..., +)` obtained from
`TauCeti.lorentzForm`. -/
noncomputable def lorentzBilinReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm ℝ (ℝ × E) :=
  TauCeti.lorentzForm.toBilinForm

@[simp]
theorem lorentzBilinReal_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : ℝ × E) :
    lorentzBilinReal E p q = ⟪p.2, q.2⟫_ℝ - p.1 * q.1 := by
  simp only [lorentzBilinReal, ContinuousLinearMap.toBilinForm_apply]
  exact TauCeti.lorentzForm_apply p q

/-- Symmetry of `lorentzBilinReal`. -/
theorem lorentzBilinReal_isSymm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (lorentzBilinReal E).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro p q
  simp [real_inner_comm, mul_comm]

/-- Minkowski bilinear form with signature `(-, +, ..., +)` on `𝕜 × (ι → 𝕜)` over any field
`𝕜`. -/
def minkowskiBilin (𝕜 : Type*) [Field 𝕜] (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm 𝕜 (𝕜 × (ι → 𝕜)) :=
  LinearMap.mk₂ 𝕜 (fun p q ↦ (∑ i, p.2 i * q.2 i) - p.1 * q.1)
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have h : (∑ i : ι, p.2 i * (c * q.2 i)) = c * ∑ i : ι, p.2 i * q.2 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h]
      ring)

@[simp]
theorem minkowskiBilin_apply {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]
    (p q : 𝕜 × (ι → 𝕜)) :
    minkowskiBilin 𝕜 ι p q = (∑ i, p.2 i * q.2 i) - p.1 * q.1 := by
  simp [minkowskiBilin]

/-- Symmetry of `minkowskiBilin`. -/
theorem minkowskiBilin_isSymm (𝕜 : Type*) [Field 𝕜] (ι : Type*) [Fintype ι] :
    (minkowskiBilin 𝕜 ι).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro p q
  simp only [minkowskiBilin_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact mul_comm _ _

/-- Agreement of `minkowskiBilin` over `ℝ` with `TauCeti.lorentzForm`-backed `lorentzBilinReal`
on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem minkowskiBilin_real_eq_lorentzBilinReal {d : ℕ}
    (p q : ℝ × EuclideanSpace ℝ (Fin d)) :
    minkowskiBilin ℝ (Fin d) (p.1, ⇑p.2) (q.1, ⇑q.2) =
      lorentzBilinReal (EuclideanSpace ℝ (Fin d)) p q := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

end MinkowskiForms

section ScatteringDefinitions

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Pairwise kinematic invariant `k_i · k_j` with respect to a bilinear form `B`. -/
def mandelstam (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (i j : Fin n) : 𝕜 :=
  B (k i) (k j)

@[simp]
theorem mandelstam_apply (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (i j : Fin n) :
    mandelstam B k i j = B (k i) (k j) := by
  rw [mandelstam]

/-- Symmetry of `mandelstam` when `B` is symmetric. -/
theorem mandelstam_comm {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V)
    (i j : Fin n) : mandelstam B k i j = mandelstam B k j i :=
  hB.eq (k i) (k j)

/-- Coordinate-dependent vector `K_j(x_1, ..., x_n) = -∑_{i ≠ j} k_i / (x_i - x_j)`. -/
def kVec (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) : V :=
  -∑ i with i ≠ j, (x i - x j)⁻¹ • k i

theorem kVec_def (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    kVec k x j = -∑ i with i ≠ j, (x i - x j)⁻¹ • k i := by
  rw [kVec]

/-- Equivalent form `K_j(x) = ∑_{i ≠ j} k_i / (x_j - x_i)`. -/
theorem kVec_eq_sum_sub (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    kVec k x j = ∑ i with i ≠ j, (x j - x i)⁻¹ • k i := by
  rw [kVec_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, ← inv_neg, neg_sub]

/-- First coordinate derivative `∂_j K_j = -∑_{i ≠ j} k_i / (x_i - x_j)^2`. -/
def dkVec (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) : V :=
  -∑ i with i ≠ j, ((x i - x j) ^ 2)⁻¹ • k i

theorem dkVec_def (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    dkVec k x j = -∑ i with i ≠ j, ((x i - x j) ^ 2)⁻¹ • k i := by
  rw [dkVec]

/-- Equivalent form `∂_j K_j = -∑_{i ≠ j} k_i / (x_j - x_i)^2`. -/
theorem dkVec_eq_sum_sub_sq (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    dkVec k x j = -∑ i with i ≠ j, ((x j - x i) ^ 2)⁻¹ • k i := by
  rw [dkVec_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_sq_comm]

/-- Higher coordinate derivative `∂_j^r K_j = (-1)^r r! ∑_{i ≠ j} k_i / (x_j - x_i)^{r + 1}`. -/
def dkVecIter (r : ℕ) (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) : V :=
  ((-1 : 𝕜) ^ r * (r.factorial : 𝕜)) • ∑ i with i ≠ j, ((x j - x i) ^ (r + 1))⁻¹ • k i

theorem dkVecIter_def (r : ℕ) (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    dkVecIter r k x j =
      ((-1 : 𝕜) ^ r * (r.factorial : 𝕜)) •
        ∑ i with i ≠ j, ((x j - x i) ^ (r + 1))⁻¹ • k i := by
  rw [dkVecIter]

/-- Zero-th iterated derivative agrees with `kVec`. -/
theorem dkVecIter_zero (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    dkVecIter 0 k x j = kVec k x j := by
  rw [dkVecIter_def, kVec_eq_sum_sub]
  simp

/-- First iterated derivative agrees with `dkVec`. -/
theorem dkVecIter_one (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    dkVecIter 1 k x j = dkVec k x j := by
  rw [dkVecIter_def, dkVec_eq_sum_sub_sq]
  simp [pow_one]

/-- Scattering equation function `ℰ_j = k_j · K_j = -∑_{i ≠ j} k_{ij} / (x_i - x_j)`. -/
def scatteringEq (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    𝕜 :=
  B (k j) (kVec k x j)

theorem scatteringEq_def (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (x : Fin n → 𝕜)
    (j : Fin n) : scatteringEq B k x j = B (k j) (kVec k x j) := by
  rw [scatteringEq]

/-- Explicit sum representation `ℰ_j = -∑_{i ≠ j} k_{ij} / (x_i - x_j)` for symmetric `B`. -/
theorem scatteringEq_eq_sum {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V)
    (x : Fin n → 𝕜) (j : Fin n) :
    scatteringEq B k x j = -∑ i with i ≠ j, mandelstam B k i j / (x i - x j) := by
  rw [scatteringEq_def, kVec_def, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, mandelstam_comm hB, mandelstam_apply, div_eq_inv_mul]

/-- Equivalent sum representation `ℰ_j = ∑_{i ≠ j} k_{ji} / (x_j - x_i)`. -/
theorem scatteringEq_eq_sum_sub (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (x : Fin n → 𝕜)
    (j : Fin n) :
    scatteringEq B k x j = ∑ i with i ≠ j, mandelstam B k j i / (x j - x i) := by
  rw [scatteringEq_def, kVec_eq_sum_sub, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, mandelstam_apply, div_eq_inv_mul]

/-- Left-hand side `I_j = K_j · K_j + 2 k_j · ∂_j K_j` of the K-identity. -/
def kIdentityLHS (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (x : Fin n → 𝕜) (j : Fin n) :
    𝕜 :=
  B (kVec k x j) (kVec k x j) + 2 * B (k j) (dkVec k x j)

theorem kIdentityLHS_def (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (x : Fin n → 𝕜)
    (j : Fin n) :
    kIdentityLHS B k x j = B (kVec k x j) (kVec k x j) + 2 * B (k j) (dkVec k x j) := by
  rw [kIdentityLHS]

/-- Worldsheet meromorphic vector function `K(w) = ∑_{i=1}^n k_i / (w - z_i)`. -/
def kFun (k : Fin n → V) (z : Fin n → 𝕜) (w : 𝕜) : V :=
  ∑ i, (w - z i)⁻¹ • k i

theorem kFun_def (k : Fin n → V) (z : Fin n → 𝕜) (w : 𝕜) :
    kFun k z w = ∑ i, (w - z i)⁻¹ • k i := by
  rw [kFun]

/-- Regular part `K_reg(w) = ∑_{i ≠ j} k_i / (w - z_i)` of `K(w)` at `w = z_j`. -/
def kReg (k : Fin n → V) (z : Fin n → 𝕜) (j : Fin n) (w : 𝕜) : V :=
  ∑ i with i ≠ j, (w - z i)⁻¹ • k i

theorem kReg_def (k : Fin n → V) (z : Fin n → 𝕜) (j : Fin n) (w : 𝕜) :
    kReg k z j w = ∑ i with i ≠ j, (w - z i)⁻¹ • k i := by
  rw [kReg]

/-- Evaluating the regular part at `w = z_j` recovers `K_j`. -/
theorem kReg_at_pole (k : Fin n → V) (z : Fin n → 𝕜) (j : Fin n) :
    kReg k z j (z j) = kVec k z j := by
  rw [kReg_def, kVec_eq_sum_sub]

/-- Splitting `K(w)` into its pole term at `z_j` and its regular part `kReg k z j w`. -/
theorem kFun_eq_pole_add_kReg (k : Fin n → V) (z : Fin n → 𝕜) (j : Fin n) (w : 𝕜) :
    kFun k z w = (w - z j)⁻¹ • k j + kReg k z j w := by
  rw [kFun_def, kReg_def,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (w - z i)⁻¹ • k i) (Finset.mem_univ j),
    Finset.filter_ne']

/-- Scalar generating function `G(w) = ∑_{i=1}^n 2 ℰ_i / (w - z_i)`. -/
def gFun (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (w : 𝕜) : 𝕜 :=
  ∑ i, (2 * scatteringEq B k z i) / (w - z i)

theorem gFun_def (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (w : 𝕜) :
    gFun B k z w = ∑ i, (2 * scatteringEq B k z i) / (w - z i) := by
  rw [gFun]

/-- Off-shell coefficient matrix `M_{k i} = (x_i - x_k)⁻¹` for `i ≠ k`, `0` on the diagonal. -/
def offShellMatrix (x : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun k i ↦ if i = k then 0 else (x i - x k)⁻¹

@[simp]
theorem offShellMatrix_apply (x : Fin n → 𝕜) (k i : Fin n) :
    offShellMatrix x k i = if i = k then 0 else (x i - x k)⁻¹ := by
  rw [offShellMatrix, Matrix.of_apply]

end ScatteringDefinitions

section OnePointChart

/-- Finite affine coordinate of a non-infinite point `p : OnePoint 𝕜` (`p ≠ ∞`). -/
def affineCoord {𝕜 : Type*} (p : OnePoint 𝕜) (hp : p ≠ ∞) : 𝕜 :=
  match p with
  | (x : 𝕜) => x
  | ∞ => absurd rfl hp

@[simp]
theorem affineCoord_coe {𝕜 : Type*} (x : 𝕜)
    (hx : (x : OnePoint 𝕜) ≠ ∞ := OnePoint.coe_ne_infty x) :
    affineCoord (x : OnePoint 𝕜) hx = x := by
  simp [affineCoord]

theorem coe_affineCoord {𝕜 : Type*} (p : OnePoint 𝕜) (hp : p ≠ ∞) :
    ((affineCoord p hp : 𝕜) : OnePoint 𝕜) = p := by
  revert hp
  induction p using OnePoint.rec with
  | infty => intro hp; exact absurd rfl hp
  | coe x => intro hx; simp [affineCoord]

/-- Fractional linear formula for the affine coordinate of `g • (z : OnePoint 𝕜)` when finite. -/
theorem affineCoord_gl2_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] (g : GL (Fin 2) 𝕜) (z : 𝕜)
    (hz : g • (z : OnePoint 𝕜) ≠ ∞) :
    affineCoord (g • (z : OnePoint 𝕜)) hz =
      (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  have hden : g 1 0 * z + g 1 1 ≠ 0 := OnePoint.smul_some_eq_infty_iff.not.mp hz
  apply OnePoint.coe_injective
  rw [coe_affineCoord, OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hden]

/-- Recovering nonvanishing denominator and fractional linear value from
`(z' : OnePoint 𝕜) = g • (z : OnePoint 𝕜)`. -/
theorem eq_div_of_coe_eq_gl2_smul {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    {g : GL (Fin 2) 𝕜} {z z' : 𝕜} (hz' : (z' : OnePoint 𝕜) = g • (z : OnePoint 𝕜)) :
    g 1 0 * z + g 1 1 ≠ 0 ∧ z' = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  have hne : g • (z : OnePoint 𝕜) ≠ ∞ := hz' ▸ OnePoint.coe_ne_infty z'
  have hden := OnePoint.smul_some_eq_infty_iff.not.mp hne
  refine ⟨hden, OnePoint.coe_injective ?_⟩
  rw [hz', OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hden]

end OnePointChart

section RealPotentials

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Kinematic normalization scale `Λ = -k_1 · k_2` (0-indexed as `k 0` and `k 1`). -/
def saddleLambda {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V) (hn : 2 ≤ n) : ℝ :=
  -B (k ⟨0, by omega⟩) (k ⟨1, by omega⟩)

theorem saddleLambda_def {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V) (hn : 2 ≤ n) :
    saddleLambda B k hn = -B (k ⟨0, by omega⟩) (k ⟨1, by omega⟩) := by
  rw [saddleLambda]

/-- Real Koba–Nielsen saddle-point potential `f(x) = -∑_{i > j} (k_i · k_j / Λ) log |x_i - x_j|`
valid for arbitrary pairwise-distinct real worldsheet points. -/
noncomputable def saddlePotential {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, ∑ j ∈ Finset.Iio i,
    (B (k i) (k j) / saddleLambda B k hn) * Real.log |x i - x j|

theorem saddlePotential_def {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) :
    saddlePotential B k hn x =
      -∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        (B (k i) (k j) / saddleLambda B k hn) * Real.log |x i - x j| := by
  rw [saddlePotential]

/-- Ordered saddle-point potential `f(x) = -∑_{i > j} (k_i · k_j / Λ) log (x_i - x_j)`. -/
noncomputable def saddlePotentialOrdered {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, ∑ j ∈ Finset.Iio i,
    (B (k i) (k j) / saddleLambda B k hn) * Real.log (x i - x j)

theorem saddlePotentialOrdered_def {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) :
    saddlePotentialOrdered B k hn x =
      -∑ i : Fin n, ∑ j ∈ Finset.Iio i,
        (B (k i) (k j) / saddleLambda B k hn) * Real.log (x i - x j) := by
  rw [saddlePotentialOrdered]

/-- On strictly increasing coordinates `x`, `saddlePotentialOrdered` coincides with
`saddlePotential`. -/
theorem saddlePotentialOrdered_eq_saddlePotential {n : ℕ} (B : LinearMap.BilinForm ℝ V)
    (k : Fin n → V) (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    saddlePotentialOrdered B k hn x = saddlePotential B k hn x := by
  rw [saddlePotentialOrdered_def, saddlePotential_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j < i := Finset.mem_Iio.mp hj
  rw [abs_of_pos (sub_pos.mpr (hx hji))]

/-- Gauge-fixed real saddle-point potential obtained by sending the last coordinate `x_{n-1}` to
infinity (summing over pairs `j < i < n - 1`). -/
noncomputable def saddlePotentialGF {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) : ℝ :=
  -∑ i ∈ Finset.Iio (⟨n - 1, by omega⟩ : Fin n), ∑ j ∈ Finset.Iio i,
    (B (k i) (k j) / saddleLambda B k hn) * Real.log |x i - x j|

theorem saddlePotentialGF_def {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V)
    (hn : 2 ≤ n) (x : Fin n → ℝ) :
    saddlePotentialGF B k hn x =
      -∑ i ∈ Finset.Iio (⟨n - 1, by omega⟩ : Fin n), ∑ j ∈ Finset.Iio i,
        (B (k i) (k j) / saddleLambda B k hn) * Real.log |x i - x j| := by
  rw [saddlePotentialGF]

end RealPotentials

end Papers.arxiv_2608_28311
