module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayoub Ghriss, Sourav Chakraborty,
   "Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones",
   arXiv:2607.17419 (v1), https://arxiv.org/abs/2607.17419. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ConstructiveFrames
public import PaperLib.Geometry.SpherePacking.WelchRankin
public import PaperLib.Optimization.Conic.SymmetricCone
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.Optimization.Conic.SymmetricKronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.NormNum.Prime

/-!
# Cone-Restricted Sphere Packing, PSD Exponential Capacity, Haar Optimality, and Explicit Frames

This module formalizes the cone-restricted interference and `ε`-capacity theory, the orthant Welch
and equiangular tight frame ceilings, the Lorentz extreme-ray Rankin wall, the one-sided
spherical-cap measure bound and positive semidefinite (PSD) rank-one exponential packing guarantee,
Haar-average interference optimality of rank-one PSD atoms, and the deterministic mutually unbiased
basis (MUB) and DeVore sparse polynomial dictionaries from `arXiv:2607.17419v1` under standard Lean
axioms:

1. **Cone interference and `ε`-capacity**: `interference` (`μ(K, T)`) with finite-dimensional
   compactness attainment on nonzero proper cones, `ℕ∞`-valued `epsCapacity` (`C_ε(K)`), finite
   `ℕ`-valued `epsCapacityNat` for `0 ≤ ε < 1`, and exact duality `interference K T ≤ ε ↔
   T ≤ epsCapacityNat K ε`.
2. **Welch bound, orthant capacity ceiling, and ETF / Gerzon characterization**: coordinate-ray
   orthogonality `interference (ProperCone.nonnegOrthant (Fin d)) T = 0` for `T ≤ d`, the Welch
   lower bound for both `ℝ^d` (`⊤`) and `ℝ_+^d` (`d < T`), the inverted Welch ceiling
   `T ≤ d * (1 - ε ^ 2) / (1 - d * ε ^ 2)` for `ε < 1 / √d`, equality characterization via
   `InnerProductGeometry.IsRealETF` (`2 ≤ d < T`), and Gerzon's ceiling `T ≤ d * (d + 1) / 2`.
3. **Lorentz extreme-ray Rankin wall**: normalized boundary lift `unitLorentzRay`, exact kernel
   `(1 + ⟪y₁, y₂⟫) / 2`, the strict `ε < 1 / 2` cardinality wall `N ≤ min d (1 + 1 / (1 - 2 * ε))`,
   and the `ε = 1 / 2` cross-polytope boundary `N ≤ 2 * (d - 1)`.
4. **One-sided spherical-cap bound and PSD rank-one packing**: `spherical_cap_measure_le`,
   symmetric ambient dimension `p * (p + 1) / 2`, rank-one characterization of unit-Frobenius PSD
   extreme rays, Frobenius squaring `⟪outerSelf u, outerSelf v⟫ = ⟪u, v⟫ ^ 2`, greedy spherical-cap
   exponential lower bound
   `(1 / 2) * (1 - ε) ^ (-(p - 1) / 2) ≤ epsCapacityNat (psdCone (Fin p)) ε`,
   below-floor Welch ceiling for `ε < 1 / p`, positive-definite interior perturbation convergence
   `⟪perturbedRankOne η u, perturbedRankOne η v⟫ → ⟪u, v⟫ ^ 2` as `η → 0⁺`, and higher even-order
   symmetric tensor features `symEvenTensorFeature` with kernel `⟪u, v⟫ ^ (2 * r) ≥ 0` and ambient
   dimension `(p + 2 * r - 1).choose (2 * r)`.
5. **Haar-average optimality of rank-one PSD atoms**: orthogonal conjugation `conjOrthogonal` on
   `Matrix.SymmFrobenius (Fin p)`, nonnegative spectral expansion of `⟪A, B⟫`, exact Haar integral
   `∫ U, ⟪A, conjOrthogonal U B⟫ ∂haarProb = tr(A) * tr(B) / p` over `O(p)`, lower bound `1 / p`,
   and rank-one equality characterization.
6. **Constructive MUB and DeVore dictionaries and `T = 10^5` dimension verifications**: realified
   prime-power MUB dictionaries in `ℝ^{2s}`, DeVore sparse nonnegative dictionaries in `ℝ_+^{s²}`,
   and concrete `T = 10^5` verifications at target coherences `0.05` and `0.20`.

## Main declarations

- `Papers.arxiv_2607_17419.interference`, `Papers.arxiv_2607_17419.epsCapacity`,
  `Papers.arxiv_2607_17419.epsCapacityNat`,
  `Papers.arxiv_2607_17419.exists_unitConeConfig_eq_interference`,
  `Papers.arxiv_2607_17419.interference_le_iff_le_epsCapacityNat`.
- `Papers.arxiv_2607_17419.welch_orthant_and_sphere`,
  `Papers.arxiv_2607_17419.welch_eq_iff_isRealETF_and_gerzon`.
- `Papers.arxiv_2607_17419.unitLorentzRay`, `Papers.arxiv_2607_17419.lorentz_rankin_wall`,
  `Papers.arxiv_2607_17419.lorentz_half_cross_polytope_le`.
- `Papers.arxiv_2607_17419.spherical_cap_measure_le`,
  `Papers.arxiv_2607_17419.psdAmbientDim_eq`, `Papers.arxiv_2607_17419.psdExtremeRay_unit_iff`,
  `Papers.arxiv_2607_17419.psd_rankOne_packing`,
  `Papers.arxiv_2607_17419.psd_rankOne_welch_card_le`,
  `Papers.arxiv_2607_17419.perturbedRankOne`,
  `Papers.arxiv_2607_17419.tendsto_inner_perturbedRankOne`,
  `Papers.arxiv_2607_17419.symEvenTensorFeature`,
  `Papers.arxiv_2607_17419.inner_symEvenTensorFeature`,
  `Papers.arxiv_2607_17419.symEvenTensor_ambient_finrank`.
- `Papers.arxiv_2607_17419.conjOrthogonal`,
  `Papers.arxiv_2607_17419.haar_integral_inner_conjOrthogonal`,
  `Papers.arxiv_2607_17419.psd_haar_interference_ge_and_eq_iff`.
- `Papers.arxiv_2607_17419.mub_real_packing`, `Papers.arxiv_2607_17419.devore_sparse_packing`,
  `Papers.arxiv_2607_17419.constructive_capacity_benchmarks_100k`.

## Source correspondence

Formalizes `arXiv:2607.17419v1`:
- `sections/03_expressivity.tex`:
  `interference`, `exists_unitConeConfig_eq_interference`, `epsCapacity`, `epsCapacityNat`,
  `coe_epsCapacityNat_eq_epsCapacity`, `epsCapacity_eq_sSup_interference`,
  `interference_le_iff_le_epsCapacityNat`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`: `interference_nonnegOrthant_eq_zero`,
  `welch_lower_bound_top`, `welch_lower_bound_nonnegOrthant`, `welch_epsCapacityNat_le`,
  `welch_orthant_and_sphere`, `welch_eq_iff_isRealETF_and_gerzon`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`: `lorentzAmbientDim_eq`,
  `unitLorentzRay`,
  `inner_unitLorentzRay`, `isFaceOf_secondOrderCone_unit_iff`, `lorentz_rankin_wall`,
  `lorentz_half_cross_polytope_le`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`:
  `spherical_cap_measure_le`, `psdAmbientDim_eq`, `psdExtremeRay_unit_iff`, `inner_outerSelf_sq`,
  `mutualCoherence_outerSelf_le_iff`, `psd_epsCapacityNat_ge`, `psd_rankOne_packing`,
  `psd_rankOne_welch_card_le`, `idSymm`, `perturbedRankOne`, `perturbedRankOne_mem_interior`,
  `tendsto_inner_perturbedRankOne`, `symEvenTensorFeature`, `inner_symEvenTensorFeature`,
  `symEvenTensor_ambient_finrank`.
- `sections/99_appendix.tex`:
  `conjOrthogonal`, `norm_conjOrthogonal`, `conjOrthogonal_mem_psdCone`, `psd_spectral_inner_eq`,
  `haar_integral_inner_conjOrthogonal`, `psd_haar_interference_ge_and_eq_iff`,
  `psd_haar_interference_eq_iff_rank_one`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`: `mub_real_packing`,
  `devore_sparse_packing`,
  `welch_dim_lower_bounds_100k`, `mub_benchmarks_100k`, `devore_benchmarks_100k`,
  `constructive_capacity_benchmarks_100k`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17419

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped ENNReal RealInnerProductSpace Topology Matrix

/-! ### 1. Cone Interference `μ(K, T)` and `ε`-Capacity `C_ε(K)` -/

section InterferenceAndCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Worst-case pairwise interference `μ(K, T)` over `T`-point unit-norm configurations in a proper
cone `K ⊆ E`. -/
noncomputable def interference (K : ProperCone ℝ E) (T : ℕ) : ℝ :=
  InnerProductGeometry.coneMutualCoherence (K : Set E) T

/-- Definitional expansion of `interference`. -/
theorem interference_def (K : ProperCone ℝ E) (T : ℕ) :
    interference K T = InnerProductGeometry.coneMutualCoherence (K : Set E) T := rfl

/-- Cone interference `interference K T` is always nonnegative. -/
theorem interference_nonneg (K : ProperCone ℝ E) (T : ℕ) : 0 ≤ interference K T :=
  InnerProductGeometry.coneMutualCoherence_nonneg (K : Set E) T

/-- Every `T`-point unit-norm configuration in `K` has mutual coherence at least
`interference K T`. -/
theorem interference_le_of_isUnitConeConfig {K : ProperCone ℝ E} {T : ℕ} {u : Fin T → E}
    (hu : InnerProductGeometry.IsUnitConeConfig (K : Set E) u) :
    interference K T ≤ InnerProductGeometry.mutualCoherence u :=
  InnerProductGeometry.coneMutualCoherence_le_of_isUnitConeConfig hu

private lemma cone_inter_unitSphere_nonempty {K : ProperCone ℝ E} (hK : K ≠ ⊥) :
    ((K : Set E) ∩ Metric.sphere (0 : E) 1).Nonempty := by
  have hex : ∃ x ∈ K, x ≠ 0 := by
    by_contra! hall
    apply hK
    ext x
    exact ⟨fun hx ↦ hall x hx, fun hx ↦ by rw [show x = 0 from hx]; exact K.zero_mem⟩
  obtain ⟨x, hxK, hx0⟩ := hex
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x, K.smul_mem hxK (inv_nonneg.mpr hnorm.le), ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
    inv_mul_cancel₀ hnorm.ne']

/-- In a finite-dimensional real inner product space, `interference K T` is attained as a minimum
on `{u : Fin T → E | IsUnitConeConfig (K : Set E) u}` whenever `K ≠ ⊥`. -/
theorem exists_unitConeConfig_eq_interference [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (hK : K ≠ ⊥) (T : ℕ) :
    ∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
      InnerProductGeometry.mutualCoherence u = interference K T :=
  InnerProductGeometry.exists_isUnitConeConfig_mutualCoherence_eq K.isClosed
    (cone_inter_unitSphere_nonempty hK) T

/-- In finite dimensions with `K ≠ ⊥`, a `T`-point unit configuration in `K` of mutual coherence at
most `ε` exists if and only if `interference K T ≤ ε`. -/
theorem exists_unitConeConfig_le_iff_interference_le [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (hK : K ≠ ⊥) (T : ℕ) (ε : ℝ) :
    (∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
      InnerProductGeometry.mutualCoherence u ≤ ε) ↔ interference K T ≤ ε :=
  InnerProductGeometry.exists_isUnitConeConfig_mutualCoherence_le_iff K.isClosed
    (cone_inter_unitSphere_nonempty hK) T ε

/-- Monotonicity of `interference K T` in `T` on any nonzero proper cone in finite dimensions. -/
theorem interference_mono [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K ≠ ⊥) {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) : interference K T₁ ≤ interference K T₂ := by
  obtain ⟨u, hu, heq⟩ := exists_unitConeConfig_eq_interference hK T₂
  exact (interference_le_of_isUnitConeConfig (u := u ∘ Fin.castLE hT)
    (fun i ↦ hu (Fin.castLE hT i))).trans
    ((InnerProductGeometry.mutualCoherence_comp_injective (Fin.castLE_injective hT) u).trans_eq heq)

/-- The `ℕ∞`-valued `ε`-capacity `C_ε(K)` of a proper cone `K ⊆ E`. -/
noncomputable def epsCapacity (K : ProperCone ℝ E) (ε : ℝ) : ℕ∞ :=
  InnerProductGeometry.coneEpsCapacity (K : Set E) ε

/-- Definitional expansion of `epsCapacity`. -/
theorem epsCapacity_def (K : ProperCone ℝ E) (ε : ℝ) :
    epsCapacity K ε = InnerProductGeometry.coneEpsCapacity (K : Set E) ε := rfl

/-- In finite dimensions with `K ≠ ⊥`, `epsCapacity K ε` coincides with
`sSup ((Nat.cast : ℕ → ℕ∞) '' {T : ℕ | interference K T ≤ ε})`. -/
theorem epsCapacity_eq_sSup_interference [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (hK : K ≠ ⊥) (ε : ℝ) :
    epsCapacity K ε = sSup ((Nat.cast : ℕ → ℕ∞) '' {T : ℕ | interference K T ≤ ε}) := by
  rw [epsCapacity_def, InnerProductGeometry.coneEpsCapacity_def]
  congr 2
  ext T
  exact exists_unitConeConfig_le_iff_interference_le hK T ε

/-- The `ℕ`-valued `ε`-capacity of a proper cone `K ⊆ E`, defined as the supremum of admissible
unit-configuration cardinalities `T` with mutual coherence at most `ε`. -/
noncomputable def epsCapacityNat (K : ProperCone ℝ E) (ε : ℝ) : ℕ :=
  sSup {T : ℕ | ∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
    InnerProductGeometry.mutualCoherence u ≤ ε}

/-- Definitional expansion of `epsCapacityNat`. -/
theorem epsCapacityNat_def (K : ProperCone ℝ E) (ε : ℝ) :
    epsCapacityNat K ε =
      sSup {T : ℕ | ∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
        InnerProductGeometry.mutualCoherence u ≤ ε} := rfl

/-- In finite dimensions for `0 ≤ ε < 1`, `epsCapacityNat K ε` casts to `epsCapacity K ε` in `ℕ∞`.
-/
theorem coe_epsCapacityNat_eq_epsCapacity [FiniteDimensional ℝ E] (K : ProperCone ℝ E) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((epsCapacityNat K ε : ℕ) : ℕ∞) = epsCapacity K ε := by
  let S : Set ℕ := {T : ℕ | ∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
    InnerProductGeometry.mutualCoherence u ≤ ε}
  have hbdd : BddAbove S :=
    InnerProductGeometry.bddAbove_isUnitConeConfig_mutualCoherence_le (K : Set E) hε1
  have hmem : sSup S ∈ S := Nat.sSup_mem ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hε0]⟩ hbdd
  rw [epsCapacityNat_def, epsCapacity_def, InnerProductGeometry.coneEpsCapacity_def]
  refine le_antisymm (le_sSup ⟨sSup S, hmem, rfl⟩) (sSup_le ?_)
  rintro _ ⟨T, hT, rfl⟩
  exact Nat.cast_le.mpr (le_csSup hbdd hT)

/-- Any `T`-point unit configuration in `K` with mutual coherence at most `ε` (`ε < 1`) certifies
`T ≤ epsCapacityNat K ε` in finite dimensions. -/
theorem le_epsCapacityNat_of_isUnitConeConfig [FiniteDimensional ℝ E] {K : ProperCone ℝ E} {T : ℕ}
    {u : Fin T → E} {ε : ℝ} (hε1 : ε < 1)
    (hu : InnerProductGeometry.IsUnitConeConfig (K : Set E) u)
    (hcoh : InnerProductGeometry.mutualCoherence u ≤ ε) :
    T ≤ epsCapacityNat K ε :=
  le_csSup (InnerProductGeometry.bddAbove_isUnitConeConfig_mutualCoherence_le (K : Set E) hε1)
    ⟨u, hu, hcoh⟩

/-- Exact duality between `interference` and `epsCapacityNat` for `0 ≤ ε < 1` on any nonzero proper
cone `K` in finite dimensions: `interference K T ≤ ε ↔ T ≤ epsCapacityNat K ε`. -/
theorem interference_le_iff_le_epsCapacityNat [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (hK : K ≠ ⊥) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (T : ℕ) :
    interference K T ≤ ε ↔ T ≤ epsCapacityNat K ε := by
  rw [interference_def, ← InnerProductGeometry.le_coneEpsCapacity_iff_coneMutualCoherence_le
    K.isClosed (cone_inter_unitSphere_nonempty hK) hε0 hε1 T, ← epsCapacity_def,
    ← coe_epsCapacityNat_eq_epsCapacity K hε0 hε1, Nat.cast_le]

/-- When `0 ≤ ε < 1` in finite dimensions, `epsCapacityNat K ε` is achieved by an actual unit
configuration in `K` of mutual coherence at most `ε`. -/
theorem exists_unitConeConfig_epsCapacityNat [FiniteDimensional ℝ E] (K : ProperCone ℝ E) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ u : Fin (epsCapacityNat K ε) → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
      InnerProductGeometry.mutualCoherence u ≤ ε := by
  let S : Set ℕ := {T : ℕ | ∃ u : Fin T → E, InnerProductGeometry.IsUnitConeConfig (K : Set E) u ∧
    InnerProductGeometry.mutualCoherence u ≤ ε}
  have hmem : sSup S ∈ S := Nat.sSup_mem ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hε0]⟩
    (InnerProductGeometry.bddAbove_isUnitConeConfig_mutualCoherence_le (K : Set E) hε1)
  rw [epsCapacityNat_def]
  exact hmem

end InterferenceAndCapacity

/-! ### 2. Welch Bound, Orthant Capacity Ceiling, and ETF / Gerzon Consequences -/

section WelchAndOrthant

private lemma top_properCone_ne_bot {d : ℕ} (hd : 1 ≤ d) :
    (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊥ := by
  intro hbot
  have hmem : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈
      (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) := trivial
  rw [hbot] at hmem
  have h0 : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) = 0 := hmem
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, by omega⟩) h0
  simp at h1

private lemma nonnegOrthant_ne_bot {d : ℕ} (hd : 1 ≤ d) :
    ProperCone.nonnegOrthant (Fin d) ≠ ⊥ := by
  intro hbot
  have hmem : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈
      ProperCone.nonnegOrthant (Fin d) := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i
    by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
  rw [hbot] at hmem
  have h0 : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) = 0 := hmem
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, by omega⟩) h0
  simp at h1

/-- Coordinate-ray orthogonality in the nonnegative orthant: for `T ≤ d`, `T` standard basis rays
give zero interference in both `ProperCone.nonnegOrthant (Fin d)` and `ℝ^d`. -/
theorem interference_nonnegOrthant_eq_zero {d T : ℕ} (hTd : T ≤ d) :
    interference (ProperCone.nonnegOrthant (Fin d)) T = 0 ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) T = 0 := by
  have horth : interference (ProperCone.nonnegOrthant (Fin d)) T = 0 :=
    InnerProductGeometry.coneMutualCoherence_nonnegOrthant_eq_zero hTd
  refine ⟨horth, le_antisymm ?_ (interference_nonneg _ _)⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hT0 : T = 0 := by omega
    subst hT0
    exact (interference_le_of_isUnitConeConfig (u := Fin.elim0) (fun i ↦ i.elim0)).trans_eq
      (InnerProductGeometry.mutualCoherence_of_le_one (by omega) _)
  · obtain ⟨u, hu, heq⟩ := exists_unitConeConfig_eq_interference (nonnegOrthant_ne_bot hd) T
    exact (interference_le_of_isUnitConeConfig (fun i ↦ ⟨trivial, (hu i).2⟩)).trans_eq
      (heq.trans horth)

/-- Welch lower bound on squared sphere interference `interference ⊤ T ^ 2` for `1 ≤ d < T`. -/
theorem welch_lower_bound_top {d T : ℕ} (hd : 1 ≤ d) (hdT : d < T) :
    ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ≤
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) T ^ 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  simpa [interference_def, hfin] using
    InnerProductGeometry.welch_bound_coneMutualCoherence
      (cone_inter_unitSphere_nonempty (top_properCone_ne_bot hd))
      (hfin.symm ▸ hd) (hfin.symm ▸ hdT)

/-- Welch lower bound on squared orthant interference `interference (nonnegOrthant (Fin d)) T ^ 2`
for `1 ≤ d < T`. -/
theorem welch_lower_bound_nonnegOrthant {d T : ℕ} (hd : 1 ≤ d) (hdT : d < T) :
    ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ≤
      interference (ProperCone.nonnegOrthant (Fin d)) T ^ 2 :=
  InnerProductGeometry.welch_bound_coneMutualCoherence_nonnegOrthant hd hdT

/-- Inverted Welch cardinality ceiling for unit vectors and orthant/sphere `ε`-capacities when
`1 ≤ d`, `0 ≤ ε`, and `ε < 1 / √d`. -/
theorem welch_epsCapacityNat_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / √(d : ℝ)) :
    (∀ (T : ℕ) (u : Fin T → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖u i‖ = 1) → InnerProductGeometry.mutualCoherence u ≤ ε →
          (T : ℝ) ≤ (d : ℝ) * (1 - ε ^ 2) / (1 - (d : ℝ) * ε ^ 2)) ∧
      (epsCapacityNat (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) ε : ℝ) ≤
        (d : ℝ) * (1 - ε ^ 2) / (1 - (d : ℝ) * ε ^ 2) ∧
      (epsCapacityNat (ProperCone.nonnegOrthant (Fin d)) ε : ℝ) ≤
        (d : ℝ) * (1 - ε ^ 2) / (1 - (d : ℝ) * ε ^ 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcard : ∀ (T : ℕ) (u : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) → InnerProductGeometry.mutualCoherence u ≤ ε →
        (T : ℝ) ≤ (d : ℝ) * (1 - ε ^ 2) / (1 - (d : ℝ) * ε ^ 2) := fun T u hu hcoh ↦ by
    simpa [hfin] using InnerProductGeometry.welch_card_le_of_lt_inv_sqrt
      (E := EuclideanSpace ℝ (Fin d)) (hfin.symm ▸ hd) (hfin.symm ▸ hε) hu hcoh
  have hε1 : ε < 1 := by
    have hsqrt_ge : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    exact hε.trans_le (div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg _))
  obtain ⟨uTop, huTop, hcohTop⟩ :=
    exists_unitConeConfig_epsCapacityNat (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) hε0 hε1
  obtain ⟨uOrth, huOrth, hcohOrth⟩ :=
    exists_unitConeConfig_epsCapacityNat (ProperCone.nonnegOrthant (Fin d)) hε0 hε1
  exact ⟨hcard, hcard _ uTop huTop.norm_eq_one hcohTop,
    hcard _ uOrth huOrth.norm_eq_one hcohOrth⟩

/-- Combined Welch bound and orthant interference characterization: zero interference for `T ≤ d`,
squared interference floor `(T - d) / (d * (T - 1))` for `d < T`, and capacity ceiling
`d * (1 - ε ^ 2) / (1 - d * ε ^ 2)` for `0 ≤ ε < 1 / √d`. -/
theorem welch_orthant_and_sphere {d : ℕ} (hd : 1 ≤ d) :
    (∀ T ≤ d, interference (ProperCone.nonnegOrthant (Fin d)) T = 0) ∧
      (∀ T > d, ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ≤
        interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) T ^ 2 ∧
        ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ≤
          interference (ProperCone.nonnegOrthant (Fin d)) T ^ 2) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 / √(d : ℝ) →
        (epsCapacityNat (ProperCone.nonnegOrthant (Fin d)) ε : ℝ) ≤
          (d : ℝ) * (1 - ε ^ 2) / (1 - (d : ℝ) * ε ^ 2)) :=
  ⟨fun _ hTd ↦ (interference_nonnegOrthant_eq_zero hTd).1,
    fun _ hdT ↦ ⟨welch_lower_bound_top hd hdT, welch_lower_bound_nonnegOrthant hd hdT⟩,
    fun _ hε0 hε ↦ (welch_epsCapacityNat_le hd hε0 hε).2.2⟩

/-- Equality in the real Welch bound for `2 ≤ d < T` holds if and only if `u` is a real equiangular
tight frame (`InnerProductGeometry.IsRealETF`), and every real ETF satisfies Gerzon's bound
`T ≤ d * (d + 1) / 2`. -/
theorem welch_eq_iff_isRealETF_and_gerzon {d T : ℕ} (hd : 2 ≤ d) (hdT : d < T)
    {u : Fin T → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1) :
    (InnerProductGeometry.mutualCoherence u ^ 2 =
        ((T : ℝ) - (d : ℝ)) / ((d : ℝ) * ((T : ℝ) - 1)) ↔
      InnerProductGeometry.IsRealETF u) ∧
      (InnerProductGeometry.IsRealETF u → T ≤ d * (d + 1) / 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨?_, fun hetf ↦ ?_⟩
  · simpa [hfin] using InnerProductGeometry.welch_eq_iff_isRealETF
      (E := EuclideanSpace ℝ (Fin d)) (hfin.symm ▸ hd) (hfin.symm ▸ hdT) hu
  · simpa [hfin] using
      InnerProductGeometry.card_le_choose_of_isRealEquiangular hetf.isRealEquiangular

end WelchAndOrthant

/-! ### 3. Lorentz Extreme-Ray Rankin Wall -/

section LorentzRankinWall

/-- Ambient dimension of the Lorentz cone carrier `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))`
equals `d` for `1 ≤ d`. -/
theorem lorentzAmbientDim_eq {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

/-- Normalized extreme-ray lift `2^{-1/2} (1, y)` from the spatial sphere `S^{m - 1}` into the
boundary of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))`. -/
noncomputable def unitLorentzRay {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (1 / √2, (1 / √2 : ℝ) • y)

/-- Definitional formula for `unitLorentzRay`. -/
theorem unitLorentzRay_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    unitLorentzRay y = WithLp.toLp 2 (1 / √2, (1 / √2 : ℝ) • y) := rfl

/-- For `‖y‖ = 1`, `unitLorentzRay y` has unit Euclidean norm and generates an extreme ray of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))`. -/
theorem unitLorentzRay_norm_and_isFaceOf {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ = 1) :
    ‖unitLorentzRay y‖ = 1 ∧
      (PointedCone.hull ℝ ({unitLorentzRay y} : Set _)).IsFaceOf
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).toPointedCone := by
  have hsnd : ‖(unitLorentzRay y).snd‖ = 1 / √2 := by
    change ‖(1 / √2 : ℝ) • y‖ = 1 / √2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hy, mul_one]
  have hnorm_sq : ‖unitLorentzRay y‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hsnd]
    change ‖(1 / √2 : ℝ)‖ ^ 2 + (1 / √2) ^ 2 = 1
    rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    ring
  have hnorm : ‖unitLorentzRay y‖ = 1 := (sq_eq_one_iff.mp hnorm_sq).resolve_right
    (by linarith [norm_nonneg (unitLorentzRay y)])
  have hmem : unitLorentzRay y ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m)) := by
    rw [ProperCone.mem_secondOrderCone_iff, hsnd]
    exact le_rfl
  have hne : unitLorentzRay y ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  exact ⟨hnorm, ProperCone.isFaceOf_secondOrderCone_of_norm_eq hmem hne hsnd⟩

/-- Inner-product kernel formula `⟪unitLorentzRay y₁, unitLorentzRay y₂⟫ = (1 + ⟪y₁, y₂⟫) / 2`. -/
@[grind =]
theorem inner_unitLorentzRay {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪unitLorentzRay y₁, unitLorentzRay y₂⟫ = (1 + ⟪y₁, y₂⟫) / 2 := by
  rw [unitLorentzRay_def, unitLorentzRay_def, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, real_inner_smul_left, real_inner_smul_right]
  have hsq : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  linear_combination (1 + ⟪y₁, y₂⟫) * hsq

/-- For `1 ≤ m`, the unit-norm extreme-ray generators of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))` are precisely `unitLorentzRay y` for unit
vectors `y : EuclideanSpace ℝ (Fin m)`. -/
theorem isFaceOf_secondOrderCone_unit_iff {m : ℕ} (hm : 1 ≤ m)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} :
    (‖z‖ = 1 ∧ (PointedCone.hull ℝ ({z} : Set _)).IsFaceOf
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).toPointedCone) ↔
      ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 ∧ z = unitLorentzRay y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨fun ⟨hz_norm, hface⟩ ↦ ?_, fun ⟨y, hy, hzy⟩ ↦ hzy ▸ unitLorentzRay_norm_and_isFaceOf hy⟩
  have hz_mem : z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m)) :=
    hface.le (Submodule.subset_span (Set.mem_singleton z))
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  have heq := ProperCone.norm_snd_eq_fst_of_isFaceOf_secondOrderCone hz_mem hz0 hface
  have hnn := ProperCone.fst_nonneg_of_mem_secondOrderCone hz_mem
  have hsq : ‖z‖ ^ 2 = 1 := by rw [hz_norm, one_pow]
  rw [WithLp.prod_norm_sq_eq_of_L2, heq, Real.norm_eq_abs, sq_abs] at hsq
  have hfst : z.fst = 1 / √2 := (sq_eq_sq₀ hnn (by positivity)).mp <| by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
  refine ⟨(√2 : ℝ) • z.snd, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), heq, hfst]
    exact mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'
  · refine (WithLp.equiv 2 _).injective (Prod.ext hfst ?_)
    change z.snd = (1 / √2 : ℝ) • (√2 : ℝ) • z.snd
    rw [smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne', one_smul]

/-- Lorentz extreme-ray Rankin wall: for `1 ≤ d` and `ε ∈ [0, 1 / 2)`, any `N` unit vectors on the
extreme rays of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (d - 1)))` with pairwise
interference at most `ε` satisfy `(N : ℝ) ≤ min d (1 + 1 / (1 - 2 * ε))`. -/
theorem lorentz_rankin_wall {d N : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) (1 / 2))
    {ψ : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    (hnorm : ∀ i : Fin N, ‖ψ i‖ = 1)
    (hface : ∀ i : Fin N, (PointedCone.hull ℝ ({ψ i} : Set _)).IsFaceOf
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (d - 1)))).toPointedCone)
    (hcoh : InnerProductGeometry.mutualCoherence ψ ≤ ε) :
    (N : ℝ) ≤ min (d : ℝ) (1 + 1 / (1 - 2 * ε)) := by
  have hle := InnerProductGeometry.lorentz_extremeRay_card_le hε.2 hnorm hface hcoh
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) : ℝ) + 1 = (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast Nat.sub_add_cancel hd
  rwa [hdim] at hle

private lemma lorentz_cross_polytope_aux {m N : ℕ} (hm : 1 ≤ m)
    {ψ : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    (hnorm : ∀ i : Fin N, ‖ψ i‖ = 1)
    (hface : ∀ i : Fin N, (PointedCone.hull ℝ ({ψ i} : Set _)).IsFaceOf
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).toPointedCone)
    (hcoh : InnerProductGeometry.mutualCoherence ψ ≤ 1 / 2) :
    N ≤ 2 * m := by
  choose y hy_norm hy_eq using fun i ↦
    (isFaceOf_secondOrderCone_unit_iff hm).mp ⟨hnorm i, hface i⟩
  have hy_nonpos : ∀ i j : Fin N, i ≠ j → ⟪y i, y j⟫ ≤ 0 := fun i j hij ↦ by
    have hle : ⟪ψ i, ψ j⟫ ≤ 1 / 2 :=
      (InnerProductGeometry.inner_le_mutualCoherence ψ hij).trans hcoh
    rw [hy_eq i, hy_eq j, inner_unitLorentzRay] at hle
    linarith
  have hcard := InnerProductGeometry.rankin_nonpos_bound hy_norm hy_nonpos
  rwa [finrank_euclideanSpace_fin] at hcard

/-- Boundary `ε = 1 / 2` cross-polytope ceiling for Lorentz extreme rays: for `2 ≤ d`, any `N` unit
extreme-ray generators of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (d - 1)))` with
`mutualCoherence ψ ≤ 1 / 2` satisfy `N ≤ 2 * (d - 1)`, and `2 * (d - 1)` is attained by lifting the
spatial cross-polytope `{± e_k}`. -/
theorem lorentz_half_cross_polytope_le {d : ℕ} (hd : 2 ≤ d) :
    (∀ (N : ℕ) (ψ : Fin N → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ i, ‖ψ i‖ = 1) →
        (∀ i, (PointedCone.hull ℝ ({ψ i} : Set _)).IsFaceOf
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (d - 1)))).toPointedCone) →
        InnerProductGeometry.mutualCoherence ψ ≤ 1 / 2 → N ≤ 2 * (d - 1)) ∧
      ∃ ψ : Fin (2 * (d - 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
        (∀ i, ‖ψ i‖ = 1) ∧
        (∀ i, (PointedCone.hull ℝ ({ψ i} : Set _)).IsFaceOf
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (d - 1)))).toPointedCone) ∧
        InnerProductGeometry.mutualCoherence ψ ≤ 1 / 2 := by
  refine ⟨fun N ψ hnorm hface hcoh ↦ lorentz_cross_polytope_aux (by omega) hnorm hface hcoh, ?_⟩
  set m : ℕ := d - 1
  let y : Fin (2 * m) → EuclideanSpace ℝ (Fin m) := fun k ↦
    let p := finProdFinEquiv.symm k
    if p.1 = 0 then EuclideanSpace.single p.2 1 else -EuclideanSpace.single p.2 1
  have hy_norm : ∀ k : Fin (2 * m), ‖y k‖ = 1 := fun k ↦ by
    dsimp only [y]
    have h1 : ∀ j : Fin m, ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 :=
      fun j ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_single_left]
        simp
    split_ifs <;> simp [h1]
  refine ⟨fun k ↦ unitLorentzRay (y k), fun k ↦ (unitLorentzRay_norm_and_isFaceOf (hy_norm k)).1,
    fun k ↦ (unitLorentzRay_norm_and_isFaceOf (hy_norm k)).2, ?_⟩
  rw [InnerProductGeometry.mutualCoherence_le_iff (by norm_num)]
  intro i j hij
  rw [inner_unitLorentzRay]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hy_ij : ⟪y i, y j⟫ = 0 ∨ ⟪y i, y j⟫ = -1 := by
    dsimp only [y]
    set pi := finProdFinEquiv.symm i
    set pj := finProdFinEquiv.symm j
    have hpne : pi ≠ pj := finProdFinEquiv.symm.injective.ne hij
    by_cases hidx : pi.2 = pj.2
    · right
      have hb : pi.1 ≠ pj.1 := fun h1 ↦ hpne (Prod.ext h1 hidx)
      rcases pi with ⟨bi, idx_i⟩
      rcases pj with ⟨bj, idx_j⟩
      dsimp at hidx hb
      subst hidx
      fin_cases bi <;> fin_cases bj
      · exact False.elim (hb rfl)
      · simp [h10]
      · simp [h10]
      · exact False.elim (hb rfl)
    · left
      split_ifs <;> simp [EuclideanSpace.inner_single_left, Ne.symm hidx]
  rcases hy_ij with h0 | hm1
  · rw [h0]; norm_num
  · rw [hm1]; norm_num

end LorentzRankinWall

/-! ### 4. One-Sided Spherical-Cap Bound and PSD Rank-One Exponential Packing -/

section PsdRankOnePacking

/-- One-sided spherical-cap measure bound on `S^{p - 1}`: for `2 ≤ p`, unit `e`, and `a ∈ [0, 1]`,
the normalized uniform sphere measure of `{u | a ≤ ⟪u, e⟫}` is at most
`(1 - a ^ 2) ^ ((p - 1) / 2)`. -/
theorem spherical_cap_measure_le {p : ℕ} (hp : 2 ≤ p) {e : EuclideanSpace ℝ (Fin p)}
    (he : ‖e‖ = 1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 |
          a ≤ ⟪(u : EuclideanSpace ℝ (Fin p)), e⟫}).toReal ≤
      (1 - a ^ 2) ^ (((p : ℝ) - 1) / 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  rw [← Metric.closedSphericalCap_def]
  simpa [hfin] using InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_le
    (E := EuclideanSpace ℝ (Fin p)) (hfin.symm ▸ hp) he ha

/-- Symmetric ambient dimension `Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2`.
-/
theorem psdAmbientDim_eq (p : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2 :=
  (Matrix.SymmFrobenius.svecLinearEquiv p).finrank_eq.trans
    ((Module.finrank_fintype_fun_eq_card ℝ).trans (Matrix.card_upperTriIdx p))

/-- Unit-Frobenius extreme-ray generators of `ProperCone.psdCone (Fin p)` are precisely the
rank-one outer products `Matrix.SymmFrobenius.outerSelf u` with `‖u‖ = 1`. -/
theorem psdExtremeRay_unit_iff {p : ℕ} {X : Matrix.SymmFrobenius (Fin p)} :
    (‖X‖ = 1 ∧ (PointedCone.hull ℝ ({X} : Set _)).IsFaceOf
        (ProperCone.psdCone (Fin p)).toPointedCone) ↔
      ∃ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 ∧ X = Matrix.SymmFrobenius.outerSelf u := by
  refine ⟨fun ⟨hX, hface⟩ ↦ (ProperCone.isFaceOf_psdCone_iff_of_norm_eq_one hX).mp hface, ?_⟩
  rintro ⟨u, hu, rfl⟩
  have hX : ‖Matrix.SymmFrobenius.outerSelf u‖ = 1 := by
    rw [Matrix.SymmFrobenius.norm_outerSelf, hu, one_pow]
  exact ⟨hX, (ProperCone.isFaceOf_psdCone_iff_of_norm_eq_one hX).mpr ⟨u, hu, rfl⟩⟩

/-- Frobenius inner product of rank-one outer products equals the squared Euclidean inner product.
-/
theorem inner_outerSelf_sq {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫ = ⟪u, v⟫ ^ 2 :=
  ProperCone.inner_outerSelf_outerSelf u v

/-- Equivalence between PSD rank-one mutual coherence `≤ ε` and vector mutual coherence `≤ √ε` for
`0 ≤ ε`. -/
theorem mutualCoherence_outerSelf_le_iff {p T : ℕ} {u : Fin T → EuclideanSpace ℝ (Fin p)}
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    InnerProductGeometry.mutualCoherence (fun i ↦ Matrix.SymmFrobenius.outerSelf (u i)) ≤ ε ↔
      InnerProductGeometry.mutualCoherence u ≤ √ε := by
  rw [InnerProductGeometry.mutualCoherence_le_iff hε0,
    InnerProductGeometry.mutualCoherence_le_iff (Real.sqrt_nonneg ε)]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [inner_outerSelf_sq, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [Real.sq_sqrt hε0] at hsq⟩

/-- Greedy spherical-cap exponential lower bound on the `ε`-capacity of `ProperCone.psdCone (Fin p)`
for `2 ≤ p` and `0 ≤ ε < 1`. -/
theorem psd_epsCapacityNat_ge {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (1 / 2 : ℝ) * (1 - ε) ^ (-(((p : ℝ) - 1) / 2)) ≤
      (epsCapacityNat (ProperCone.psdCone (Fin p)) ε : ℝ) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  obtain ⟨m, u, hu_norm, hu_coh, hm_ge⟩ :=
    InnerProductGeometry.exists_antipodal_spherical_code_card_ge
      (E := EuclideanSpace ℝ (Fin p)) (hfin.symm ▸ hp) hε0 hε1
  rw [hfin] at hm_ge
  let X : Fin m → Matrix.SymmFrobenius (Fin p) := fun i ↦ Matrix.SymmFrobenius.outerSelf (u i)
  have hX_cfg : InnerProductGeometry.IsUnitConeConfig (ProperCone.psdCone (Fin p) : Set _) X :=
    fun i ↦ ⟨ProperCone.outerSelf_mem_psdCone (u i), by
      rw [Matrix.SymmFrobenius.norm_outerSelf, hu_norm i, one_pow]⟩
  have hX_coh : InnerProductGeometry.mutualCoherence X ≤ ε :=
    (mutualCoherence_outerSelf_le_iff hε0).mpr hu_coh
  have hm_le : m ≤ epsCapacityNat (ProperCone.psdCone (Fin p)) ε :=
    le_epsCapacityNat_of_isUnitConeConfig hε1 hX_cfg hX_coh
  exact hm_ge.trans (Nat.cast_le.mpr hm_le)

/-- PSD rank-one packing theorem: ambient dimension `p * (p + 1) / 2`, rank-one characterization of
unit-Frobenius extreme rays, squared inner-product identity, `√ε` coherence equivalence, and
exponential capacity lower bound `(1 / 2) * (1 - ε) ^ (-(p - 1) / 2)` for `2 ≤ p` and `0 ≤ ε < 1`.
-/
theorem psd_rankOne_packing {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2 ∧
      (∀ X : Matrix.SymmFrobenius (Fin p),
        (‖X‖ = 1 ∧ (PointedCone.hull ℝ ({X} : Set _)).IsFaceOf
            (ProperCone.psdCone (Fin p)).toPointedCone) ↔
          ∃ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 ∧ X = Matrix.SymmFrobenius.outerSelf u) ∧
      (∀ u v : EuclideanSpace ℝ (Fin p),
        ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫ = ⟪u, v⟫ ^ 2) ∧
      (∀ (T : ℕ) (u : Fin T → EuclideanSpace ℝ (Fin p)),
        InnerProductGeometry.mutualCoherence (fun i ↦ Matrix.SymmFrobenius.outerSelf (u i)) ≤ ε ↔
          InnerProductGeometry.mutualCoherence u ≤ √ε) ∧
      (1 / 2 : ℝ) * (1 - ε) ^ (-(((p : ℝ) - 1) / 2)) ≤
        (epsCapacityNat (ProperCone.psdCone (Fin p)) ε : ℝ) :=
  ⟨psdAmbientDim_eq p, fun _ ↦ psdExtremeRay_unit_iff, inner_outerSelf_sq,
    fun _ _ ↦ mutualCoherence_outerSelf_le_iff hε0, psd_epsCapacityNat_ge hp hε0 hε1⟩

/-- Below-floor Welch ceiling for rank-one PSD features: when `1 ≤ p` and `0 ≤ ε < 1 / p`, any `T`
unit vectors `u : Fin T → EuclideanSpace ℝ (Fin p)` with rank-one PSD mutual coherence at most `ε`
satisfy `(T : ℝ) ≤ p * (1 - ε) / (1 - p * ε)`. -/
theorem psd_rankOne_welch_card_le {p T : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (p : ℝ)) {u : Fin T → EuclideanSpace ℝ (Fin p)} (hu : ∀ i, ‖u i‖ = 1)
    (hcoh : InnerProductGeometry.mutualCoherence
      (fun i ↦ Matrix.SymmFrobenius.outerSelf (u i)) ≤ ε) :
    (T : ℝ) ≤ (p : ℝ) * (1 - ε) / (1 - (p : ℝ) * ε) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_coh : InnerProductGeometry.mutualCoherence u ≤ √ε :=
    (mutualCoherence_outerSelf_le_iff hε0).mp hcoh
  have hpε : (p : ℝ) * (√ε) ^ 2 < 1 := by
    rw [Real.sq_sqrt hε0, mul_comm]
    exact (lt_div_iff₀ hp_pos).mp hε
  have hle := InnerProductGeometry.welch_card_le_of_mutualCoherence_le
    (E := EuclideanSpace ℝ (Fin p)) (hfin.symm ▸ hp) (hfin.symm ▸ hpε) hu hu_coh
  rwa [hfin, Real.sq_sqrt hε0] at hle

/-- Symmetric `p × p` identity matrix as an element of `Matrix.SymmFrobenius (Fin p)`. -/
def idSymm (p : ℕ) : Matrix.SymmFrobenius (Fin p) :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin p) (Fin p) ℝ) Matrix.isSymm_one

/-- Underlying matrix of `idSymm p` is `1`. -/
@[simp, grind =]
theorem toMatrix_idSymm (p : ℕ) : (idSymm p).toMatrix = 1 := rfl

/-- Unit-normalized interior-perturbed rank-one PSD atom
`ψ_η(u) = ‖outerSelf u + η • I‖_F⁻¹ • (outerSelf u + η • I)`. -/
noncomputable def perturbedRankOne {p : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    Matrix.SymmFrobenius (Fin p) :=
  ‖Matrix.SymmFrobenius.outerSelf u + η • idSymm p‖⁻¹ •
    (Matrix.SymmFrobenius.outerSelf u + η • idSymm p)

/-- Definitional formula for `perturbedRankOne`. -/
theorem perturbedRankOne_def {p : ℕ} (η : ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    perturbedRankOne η u =
      ‖Matrix.SymmFrobenius.outerSelf u + η • idSymm p‖⁻¹ •
        (Matrix.SymmFrobenius.outerSelf u + η • idSymm p) := rfl

/-- For `0 < η` and `1 ≤ p`, `outerSelf u + η • idSymm p` and its unit-normalized ray
`perturbedRankOne η u` both lie in `interior (ProperCone.psdCone (Fin p))`. -/
theorem perturbedRankOne_mem_interior {p : ℕ} (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p))
    {η : ℝ} (hη : 0 < η) :
    Matrix.SymmFrobenius.outerSelf u + η • idSymm p ∈
        interior (ProperCone.psdCone (Fin p) : Set _) ∧
      perturbedRankOne η u ∈ interior (ProperCone.psdCone (Fin p) : Set _) ∧
      ‖perturbedRankOne η u‖ = 1 := by
  let M : Matrix.SymmFrobenius (Fin p) := Matrix.SymmFrobenius.outerSelf u + η • idSymm p
  have hM_pd : M.toMatrix.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos M.isHermitian_toMatrix fun x hx ↦ ?_
    have hpsd := (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf u).dotProduct_mulVec_nonneg x
    have hx_pos : 0 < star x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
        by_contra! hall; exact hx (funext hall)
      simp only [dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simp only [M, map_add, map_smul, toMatrix_idSymm, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_pos hη hx_pos]
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have hpos := hM_pd.dotProduct_mulVec_pos (x := Pi.single ⟨0, by omega⟩ (1 : ℝ))
      (fun h ↦ by simpa using congrFun h ⟨0, by omega⟩)
    rw [h0, map_zero, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM_ne
  refine ⟨ProperCone.mem_interior_psdCone_iff.mpr hM_pd, ?_, ?_⟩
  · rw [perturbedRankOne_def, ProperCone.mem_interior_psdCone_iff, map_smul]
    exact hM_pd.smul (inv_pos.mpr hnorm_pos)
  · rw [perturbedRankOne_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    exact inv_mul_cancel₀ hnorm_pos.ne'

/-- As `η → 0⁺`, the Frobenius inner product of `perturbedRankOne η u` and `perturbedRankOne η v`
for unit vectors `u, v` converges to `⟪u, v⟫ ^ 2`. -/
theorem tendsto_inner_perturbedRankOne {p : ℕ} {u v : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun η : ℝ ↦ ⟪perturbedRankOne η u, perturbedRankOne η v⟫)
      (nhdsWithin 0 (Ioi 0)) (nhds (⟪u, v⟫ ^ 2)) := by
  have hcont_ray : ∀ {w : EuclideanSpace ℝ (Fin p)}, ‖w‖ = 1 →
      ContinuousAt (fun η : ℝ ↦ perturbedRankOne η w) 0 := fun {w} hw ↦ by
    have hlin : Continuous (fun η : ℝ ↦ Matrix.SymmFrobenius.outerSelf w + η • idSymm p) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_norm : ‖Matrix.SymmFrobenius.outerSelf w + (0 : ℝ) • idSymm p‖ ≠ 0 := by
      rw [zero_smul, add_zero, Matrix.SymmFrobenius.norm_outerSelf, hw, one_pow]
      exact one_ne_zero
    exact (hlin.norm.continuousAt.inv₀ h0_norm).smul hlin.continuousAt
  have h0_val : ∀ {w : EuclideanSpace ℝ (Fin p)}, ‖w‖ = 1 →
      perturbedRankOne 0 w = Matrix.SymmFrobenius.outerSelf w := fun {w} hw ↦ by
    rw [perturbedRankOne_def, zero_smul, add_zero, Matrix.SymmFrobenius.norm_outerSelf, hw,
      one_pow, inv_one, one_smul]
  have hcont : ContinuousAt (fun η : ℝ ↦ ⟪perturbedRankOne η u, perturbedRankOne η v⟫) 0 :=
    (hcont_ray hu).inner (hcont_ray hv)
  have target_eq : ⟪perturbedRankOne 0 u, perturbedRankOne 0 v⟫ = ⟪u, v⟫ ^ 2 := by
    rw [h0_val hu, h0_val hv, inner_outerSelf_sq]
  exact target_eq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Symmetric `(2 * r)`-order tensor feature map `ψ_{2r}(u)` in the symmetric tensor space
`EuclideanSpace ℝ (Sym (Fin p) (2 * r))`, weighted by the square root of the ordered-tuple
multiplicity so that `⟪ψ_{2r}(u), ψ_{2r}(v)⟫ = ⟪u, v⟫ ^ (2 * r)`. -/
noncomputable def symEvenTensorFeature {p : ℕ} (r : ℕ) (u : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Sym (Fin p) (2 * r)) :=
  WithLp.toLp 2 fun s : Sym (Fin p) (2 * r) ↦
    Real.sqrt ((Finset.univ.filter fun idx : Fin (2 * r) → Fin p ↦
      (List.ofFn idx : Multiset (Fin p)) = s.1).card : ℝ) *
      (s.1.map fun a ↦ u a).prod

/-- **Higher Even-Order Symmetric Tensor Kernel**: for all `u, v ∈ ℝ^p`,
`⟪symEvenTensorFeature r u, symEvenTensorFeature r v⟫ = ⟪u, v⟫ ^ (2 * r)`. -/
theorem inner_symEvenTensorFeature {p : ℕ} (r : ℕ) (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪symEvenTensorFeature r u, symEvenTensorFeature r v⟫ = ⟪u, v⟫ ^ (2 * r) := by
  let q : (Fin (2 * r) → Fin p) → Sym (Fin p) (2 * r) :=
    fun idx ↦ ⟨(List.ofFn idx : Multiset (Fin p)), by simp⟩
  rw [PiLp.inner_apply]
  have hterm : ∀ s : Sym (Fin p) (2 * r),
      ⟪symEvenTensorFeature r u s, symEvenTensorFeature r v s⟫ =
        ∑ idx ∈ Finset.univ.filter (fun idx ↦ q idx = s),
          ∏ k : Fin (2 * r), u (idx k) * v (idx k) := fun s ↦ by
    have hfilt : (Finset.univ.filter fun idx : Fin (2 * r) → Fin p ↦
        (List.ofFn idx : Multiset (Fin p)) = s.1) =
        Finset.univ.filter (fun idx ↦ q idx = s) := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ Sym.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp only [symEvenTensorFeature, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, hfilt]
    let c := (Finset.univ.filter fun idx ↦ q idx = s).card
    have hmul : (Real.sqrt (c : ℝ) * (s.1.map fun a ↦ v a).prod) *
          (Real.sqrt (c : ℝ) * (s.1.map fun a ↦ u a).prod) =
        (c : ℝ) * ((s.1.map fun a ↦ u a).prod * (s.1.map fun a ↦ v a).prod) := by
      calc (Real.sqrt (c : ℝ) * (s.1.map fun a ↦ v a).prod) *
          (Real.sqrt (c : ℝ) * (s.1.map fun a ↦ u a).prod)
        _ = (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) *
            ((s.1.map fun a ↦ u a).prod * (s.1.map fun a ↦ v a).prod) := by ring
        _ = (c : ℝ) * ((s.1.map fun a ↦ u a).prod * (s.1.map fun a ↦ v a).prod) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg c)]
    rw [hmul, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [Finset.mem_filter] at hidx
    have hs1 : s.1 = (List.ofFn idx : Multiset (Fin p)) := congrArg Subtype.val hidx.2.symm
    rw [hs1]; simp [List.prod_ofFn, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun idx _ ↦ Finset.mem_univ (q idx))]
  have hpow : ⟪u, v⟫ ^ (2 * r) = (∑ a : Fin p, u a * v a) ^ (2 * r) := by
    congr 1; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  rw [hpow, Fintype.sum_pow]

/-- Even-order symmetric tensor features have nonnegative pairwise inner products
`⟪symEvenTensorFeature r u, symEvenTensorFeature r v⟫ ≥ 0` and Euclidean norm `‖u‖ ^ (2 * r)`. -/
theorem inner_symEvenTensorFeature_nonneg_and_norm {p : ℕ} (r : ℕ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪symEvenTensorFeature r u, symEvenTensorFeature r v⟫ ∧
      ‖symEvenTensorFeature r u‖ = ‖u‖ ^ (2 * r) := by
  refine ⟨by rw [inner_symEvenTensorFeature, pow_mul]; exact pow_nonneg (sq_nonneg _) r, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _), ← real_inner_self_eq_norm_sq,
    inner_symEvenTensorFeature, real_inner_self_eq_norm_sq]
  ring

/-- **Symmetric Ambient Dimension of Even-Order Tensor Features**: for `1 ≤ p` and `r : ℕ`, the
symmetric `(2 * r)`-order tensor space `EuclideanSpace ℝ (Sym (Fin p) (2 * r))` has real dimension
`(p + 2 * r - 1).choose (2 * r)` (with `1 ≤ p + 2 * r` ensuring non-truncated subtraction). -/
theorem symEvenTensor_ambient_finrank {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    1 ≤ p + 2 * r ∧
      Fintype.card (Sym (Fin p) (2 * r)) = (p + 2 * r - 1).choose (2 * r) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Sym (Fin p) (2 * r))) =
        (p + 2 * r - 1).choose (2 * r) := by
  have hcard : Fintype.card (Sym (Fin p) (2 * r)) = (p + 2 * r - 1).choose (2 * r) := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  exact ⟨by omega, hcard, (finrank_euclideanSpace (𝕜 := ℝ)).trans hcard⟩

end PsdRankOnePacking

/-! ### 5. Rank-One PSD Atoms Uniquely Minimize Haar-Average Interference -/

section HaarRankOneOptimality

/-- Orthogonal conjugation `U B Uᵀ` of a symmetric matrix `B : Matrix.SymmFrobenius (Fin p)` by
`U : Matrix.unitaryGroup (Fin p) ℝ`. -/
def conjOrthogonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (B : Matrix.SymmFrobenius (Fin p)) : Matrix.SymmFrobenius (Fin p) :=
  Matrix.SymmFrobenius.ofIsSymm
    ((U : Matrix (Fin p) (Fin p) ℝ) * B.toMatrix * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ) <| by
      change ((U : Matrix (Fin p) (Fin p) ℝ) * B.toMatrix * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        B.transpose_toMatrix, Matrix.mul_assoc]

/-- Definitional formula for `conjOrthogonal`. -/
theorem conjOrthogonal_def {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (B : Matrix.SymmFrobenius (Fin p)) :
    (conjOrthogonal U B).toMatrix =
      (U : Matrix (Fin p) (Fin p) ℝ) * B.toMatrix * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ := rfl

/-- Underlying matrix of `conjOrthogonal U B`. -/
@[simp, grind =]
theorem toMatrix_conjOrthogonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (B : Matrix.SymmFrobenius (Fin p)) :
    (conjOrthogonal U B).toMatrix =
      (U : Matrix (Fin p) (Fin p) ℝ) * B.toMatrix * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ := rfl

/-- `conjOrthogonal U` maps `0` to `0`. -/
@[simp]
theorem conjOrthogonal_zero {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ) :
    conjOrthogonal U 0 = 0 := by
  ext i j
  simp

/-- Additivity of `conjOrthogonal U` in `B`. -/
@[simp]
theorem conjOrthogonal_add {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (B₁ B₂ : Matrix.SymmFrobenius (Fin p)) :
    conjOrthogonal U (B₁ + B₂) = conjOrthogonal U B₁ + conjOrthogonal U B₂ := by
  ext i j
  simp [Matrix.mul_add, Matrix.add_mul]

/-- Real-scalar linearity of `conjOrthogonal U` in `B`. -/
@[simp]
theorem conjOrthogonal_smul {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ) (c : ℝ)
    (B : Matrix.SymmFrobenius (Fin p)) :
    conjOrthogonal U (c • B) = c • conjOrthogonal U B := by
  ext i j
  simp

private lemma conjOrthogonal_sum {ι : Type*} {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (s : Finset ι) (f : ι → Matrix.SymmFrobenius (Fin p)) :
    conjOrthogonal U (∑ x ∈ s, f x) = ∑ x ∈ s, conjOrthogonal U (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjOrthogonal_add, ih]

/-- Orthogonal conjugation transports `outerSelf v` to `outerSelf (U *ᵥ v)`. -/
theorem conjOrthogonal_outerSelf {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    conjOrthogonal U (Matrix.SymmFrobenius.outerSelf v) =
      Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp)) := by
  ext i j
  simp only [toMatrix_conjOrthogonal, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Orthogonal conjugation preserves `ProperCone.psdCone (Fin p)`. -/
theorem conjOrthogonal_mem_psdCone {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    {B : Matrix.SymmFrobenius (Fin p)} (hB : B ∈ ProperCone.psdCone (Fin p)) :
    conjOrthogonal U B ∈ ProperCone.psdCone (Fin p) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_conjOrthogonal]
  have hct : ((U : Matrix (Fin p) (Fin p) ℝ)ᵀ)ᴴ = (U : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  simpa only [hct, Matrix.mul_assoc] using
    hB.conjTranspose_mul_mul_same ((U : Matrix (Fin p) (Fin p) ℝ)ᵀ)

/-- Orthogonal conjugation preserves the Frobenius norm on `Matrix.SymmFrobenius (Fin p)`. -/
@[simp]
theorem norm_conjOrthogonal {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (B : Matrix.SymmFrobenius (Fin p)) :
    ‖conjOrthogonal U B‖ = ‖B‖ := by
  have hUtU : (U : Matrix (Fin p) (Fin p) ℝ)ᵀ * (U : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hsq : ‖conjOrthogonal U B‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.norm_sq_eq_trace_sq,
      toMatrix_conjOrthogonal]
    calc ((U.1 * B.toMatrix * U.1ᵀ) * (U.1 * B.toMatrix * U.1ᵀ)).trace
      _ = (U.1 * B.toMatrix * (U.1ᵀ * U.1) * B.toMatrix * U.1ᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((U.1 * (B.toMatrix * B.toMatrix)) * U.1ᵀ).trace := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U.1ᵀ * U.1 * (B.toMatrix * B.toMatrix)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (B.toMatrix * B.toMatrix).trace := by rw [hUtU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Spectral rank-one outer-product decomposition of any symmetric matrix `A`. -/
theorem spectral_sum_outerSelf {p : ℕ} (A : Matrix.SymmFrobenius (Fin p)) :
    A = ∑ r : Fin p, A.isHermitian_toMatrix.eigenvalues r •
      Matrix.SymmFrobenius.outerSelf (A.isHermitian_toMatrix.eigenvectorBasis r) := by
  let hA := A.isHermitian_toMatrix
  have hmat := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hmat
  ext i j
  have hspec := congrFun (congrFun hmat i) j
  rw [Matrix.mul_apply] at hspec
  simp only [Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] at hspec
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul]
  exact hspec.trans (Finset.sum_congr rfl fun r _ ↦ by ring)

/-- Nonnegative spectral expansion of `⟪A, B⟫` along any eigen-decompositions
`A = ∑ r, a r • outerSelf (u r)` and `B = ∑ s, b s • outerSelf (v s)` with `a r ≥ 0`, `b s ≥ 0`. -/
theorem psd_spectral_inner_eq {p : ℕ} {A B : Matrix.SymmFrobenius (Fin p)} {a b : Fin p → ℝ}
    {u v : Fin p → EuclideanSpace ℝ (Fin p)} (ha : ∀ r, 0 ≤ a r) (hb : ∀ s, 0 ≤ b s)
    (hA : A = ∑ r : Fin p, a r • Matrix.SymmFrobenius.outerSelf (u r))
    (hB : B = ∑ s : Fin p, b s • Matrix.SymmFrobenius.outerSelf (v s)) :
    ⟪A, B⟫ = (∑ r : Fin p, ∑ s : Fin p, a r * b s * ⟪u r, v s⟫ ^ 2) ∧ 0 ≤ ⟪A, B⟫ := by
  have heq : ⟪A, B⟫ = ∑ r : Fin p, ∑ s : Fin p, a r * b s * ⟪u r, v s⟫ ^ 2 := by
    rw [hA, hB, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_outerSelf_sq, mul_assoc]
  refine ⟨heq, heq.symm ▸ Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (ha r) (hb s)) (sq_nonneg _)⟩

private lemma exists_orthogonal_mulVec_single {p : ℕ} (s : Fin p) {v : EuclideanSpace ℝ (Fin p)}
    (hv : ‖v‖ = 1) :
    ∃ R : Matrix.unitaryGroup (Fin p) ℝ,
      (R : Matrix (Fin p) (Fin p) ℝ) *ᵥ (Pi.single s (1 : ℝ)) = v.ofLp := by
  let e : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single s 1
  have he : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_left]
    simp [e]
  by_cases hve : v = e
  · refine ⟨1, ?_⟩
    rw [hve, Submonoid.coe_one, Matrix.one_mulVec]
    simp [e]
  · let d : EuclideanSpace ℝ (Fin p) := v - e
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hve
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    have hdot_d : d.ofLp ⬝ᵥ d.ofLp = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    have hde : d.ofLp ⬝ᵥ e.ofLp = -(‖d‖ ^ 2 / 2) := by
      have hsub := norm_sub_sq_real v e
      rw [hv, he, one_pow] at hsub
      have hin : ⟪d, e⟫ = ⟪v, e⟫ - 1 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow]
      have hdp : d.ofLp ⬝ᵥ e.ofLp = ⟪d, e⟫ := by
        rw [PiLp.inner_apply]
        simp [dotProduct, mul_comm]
      linarith
    set c : ℝ := 2 / ‖d‖ ^ 2
    let H : Matrix (Fin p) (Fin p) ℝ := 1 - c • Matrix.vecMulVec d.ofLp d.ofLp
    have hH_symm : Hᵀ = H := by
      dsimp only [H]
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      congr 2
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    have hvv : Matrix.vecMulVec d.ofLp d.ofLp * Matrix.vecMulVec d.ofLp d.ofLp =
        (‖d‖ ^ 2) • Matrix.vecMulVec d.ofLp d.ofLp := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, ← hdot_d,
        dotProduct]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hHH : H * H = 1 := by
      have hc : -2 * c + c ^ 2 * ‖d‖ ^ 2 = 0 := by
        dsimp only [c]; field_simp [hd_sq_pos.ne']; ring
      calc H * H
        _ = 1 - (2 * c) • Matrix.vecMulVec d.ofLp d.ofLp +
              (c ^ 2) • (Matrix.vecMulVec d.ofLp d.ofLp * Matrix.vecMulVec d.ofLp d.ofLp) := by
            simp only [H, sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul]
            ext i j; simp; ring
        _ = 1 + (-2 * c + c ^ 2 * ‖d‖ ^ 2) • Matrix.vecMulVec d.ofLp d.ofLp := by
            rw [hvv, smul_smul]; ext i j; simp; ring
        _ = 1 := by rw [hc, zero_smul, add_zero]
    have hunit : H ∈ Matrix.unitaryGroup (Fin p) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, hH_symm]
      exact hHH
    refine ⟨⟨H, hunit⟩, ?_⟩
    have hmv : Matrix.vecMulVec d.ofLp d.ofLp *ᵥ e.ofLp = (d.ofLp ⬝ᵥ e.ofLp) • d.ofLp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hce : c * (d.ofLp ⬝ᵥ e.ofLp) = -1 := by
      rw [hde]; dsimp only [c]; field_simp [hd_sq_pos.ne']
    have he_ofLp : Pi.single s (1 : ℝ) = e.ofLp := by simp [e]
    rw [he_ofLp]
    change (1 - c • Matrix.vecMulVec d.ofLp d.ofLp) *ᵥ e.ofLp = v.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmv, smul_smul, hce]
    ext i
    simp [d]

private lemma integrable_inner_outerSelf_conjOrthogonal {p : ℕ}
    (u v : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
      ⟪Matrix.SymmFrobenius.outerSelf u,
        conjOrthogonal U (Matrix.SymmFrobenius.outerSelf v)⟫)
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ)) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
      ⟪Matrix.SymmFrobenius.outerSelf u,
        conjOrthogonal U (Matrix.SymmFrobenius.outerSelf v)⟫) := by
    have hmul : Continuous (fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
        WithLp.toLp 2 ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp <| continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun j _ ↦ ?_
        have hij : Continuous (fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
            (U : Matrix (Fin p) (Fin p) ℝ) i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
        exact hij.mul continuous_const
    have heq : (fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
        ⟪Matrix.SymmFrobenius.outerSelf u,
          conjOrthogonal U (Matrix.SymmFrobenius.outerSelf v)⟫) =
        fun U : Matrix.unitaryGroup (Fin p) ℝ ↦
          ⟪u, WithLp.toLp 2 ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp)⟫ ^ 2 := by
      ext U; rw [conjOrthogonal_outerSelf, inner_outerSelf_sq]
    exact heq ▸ (continuous_const.inner hmul).pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma haar_integral_inner_outerSelf_unit {p : ℕ} (hp : 1 ≤ p)
    {u v : EuclideanSpace ℝ (Fin p)} (hv : ‖v‖ = 1) :
    ∫ U : Matrix.unitaryGroup (Fin p) ℝ,
      ⟪Matrix.SymmFrobenius.outerSelf u,
        conjOrthogonal U (Matrix.SymmFrobenius.outerSelf v)⟫
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ) = ‖u‖ ^ 2 / (p : ℝ) := by
  let G := Matrix.unitaryGroup (Fin p) ℝ
  let μ := TauCeti.haarProb G
  let f (w : Fin p → ℝ) (U : G) : ℝ :=
    ⟪u, WithLp.toLp 2 ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ w)⟫ ^ 2
  have hf_eq : ∀ w : EuclideanSpace ℝ (Fin p), f w.ofLp = fun U : G ↦
      ⟪Matrix.SymmFrobenius.outerSelf u, conjOrthogonal U (Matrix.SymmFrobenius.outerSelf w)⟫ :=
    fun w ↦ funext fun U ↦ by dsimp only [f]; rw [conjOrthogonal_outerSelf, inner_outerSelf_sq]
  have hf_int : ∀ s : Fin p, Integrable (f (Pi.single s 1)) μ := fun s ↦ by
    have hs : Pi.single s (1 : ℝ) = (EuclideanSpace.single s (1 : ℝ)).ofLp := by simp
    rw [hs, hf_eq]
    exact integrable_inner_outerSelf_conjOrthogonal u _
  have hcol_eq : ∀ s : Fin p, ∫ U : G, f (Pi.single s 1) U ∂μ = ∫ U : G, f v.ofLp U ∂μ :=
    fun s ↦ by
      obtain ⟨R, hR⟩ := exists_orthogonal_mulVec_single s hv
      have hcomp : (fun U : G ↦ f (Pi.single s 1) (U * R)) = f v.ofLp := by
        ext U
        simp only [f, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hR]
      rw [← hcomp, MeasureTheory.integral_mul_right_eq_self (f (Pi.single s 1)) R]
  have hparseval : ∀ U : G, (∑ s : Fin p, f (Pi.single s 1) U) = ‖u‖ ^ 2 := fun U ↦ by
    have hterm : ∀ s : Fin p,
        f (Pi.single s 1) U = (((U : Matrix (Fin p) (Fin p) ℝ)ᵀ *ᵥ u.ofLp) s) ^ 2 := fun s ↦ by
      dsimp only [f]
      rw [PiLp.inner_apply]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm]
    have hUUt : (U : Matrix (Fin p) (Fin p) ℝ) * (U : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
    have hdp : ((U : Matrix (Fin p) (Fin p) ℝ)ᵀ *ᵥ u.ofLp) ⬝ᵥ
        ((U : Matrix (Fin p) (Fin p) ℝ)ᵀ *ᵥ u.ofLp) = u.ofLp ⬝ᵥ u.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUt,
        Matrix.one_mulVec]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [dotProduct, sq] using hdp
  have hsum_int : (∑ s : Fin p, ∫ U : G, f (Pi.single s 1) U ∂μ) = ‖u‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ fun s _ ↦ hf_int s]
    simp_rw [hparseval]
    simp [μ]
  simp_rw [hcol_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_int
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hf_eq v]
  exact eq_div_of_mul_eq hp_ne (by linarith)

/-- Exact Haar integral over `O(p)`: for `1 ≤ p` and any `A, B : Matrix.SymmFrobenius (Fin p)`,
`∫ U, ⟪A, conjOrthogonal U B⟫ ∂haarProb = A.toMatrix.trace * B.toMatrix.trace / p`. -/
theorem haar_integral_inner_conjOrthogonal {p : ℕ} (hp : 1 ≤ p)
    (A B : Matrix.SymmFrobenius (Fin p)) :
    ∫ U : Matrix.unitaryGroup (Fin p) ℝ, ⟪A, conjOrthogonal U B⟫
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ) =
      A.toMatrix.trace * B.toMatrix.trace / (p : ℝ) := by
  let G := Matrix.unitaryGroup (Fin p) ℝ
  let μ := TauCeti.haarProb G
  let hA := A.isHermitian_toMatrix
  let hB := B.isHermitian_toMatrix
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  let u := hA.eigenvectorBasis
  let v := hB.eigenvectorBasis
  have hu_norm : ∀ r : Fin p, ‖u r‖ = 1 := u.orthonormal.1
  have hv_norm : ∀ s : Fin p, ‖v s‖ = 1 := v.orthonormal.1
  let term (r s : Fin p) (U : G) : ℝ :=
    (a r * b s) * ⟪Matrix.SymmFrobenius.outerSelf (u r),
      conjOrthogonal U (Matrix.SymmFrobenius.outerSelf (v s))⟫
  have hterm_int : ∀ r s : Fin p, Integrable (term r s) μ := fun r s ↦
    (integrable_inner_outerSelf_conjOrthogonal (u r) (v s)).const_mul (a r * b s)
  have hexp : (fun U : G ↦ ⟪A, conjOrthogonal U B⟫) =
      fun U : G ↦ ∑ r : Fin p, ∑ s : Fin p, term r s U := by
    ext U
    conv_lhs => rw [spectral_sum_outerSelf A, spectral_sum_outerSelf B]
    rw [conjOrthogonal_sum, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [conjOrthogonal_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  have hterm_val : ∀ r s : Fin p, ∫ U : G, term r s U ∂μ = a r * b s * (1 / (p : ℝ)) :=
    fun r s ↦ by
      dsimp only [term]
      rw [integral_const_mul, haar_integral_inner_outerSelf_unit hp (hv_norm s), hu_norm r, one_pow]
  have htrA : A.toMatrix.trace = ∑ r : Fin p, a r := by
    simpa using hA.trace_eq_sum_eigenvalues
  have htrB : B.toMatrix.trace = ∑ s : Fin p, b s := by
    simpa using hB.trace_eq_sum_eigenvalues
  change ∫ U : G, ⟪A, conjOrthogonal U B⟫ ∂μ = A.toMatrix.trace * B.toMatrix.trace / (p : ℝ)
  rw [hexp, integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hterm_int r s]
  have hrow : ∀ r : Fin p, (∫ U : G, (∑ s : Fin p, term r s U) ∂μ) =
      ∑ s : Fin p, a r * b s * (1 / (p : ℝ)) := fun r ↦ by
    rw [integral_finsetSum Finset.univ fun s _ ↦ hterm_int r s]
    exact Finset.sum_congr rfl fun s _ ↦ hterm_val r s
  simp_rw [hrow]
  calc (∑ r : Fin p, ∑ s : Fin p, a r * b s * (1 / (p : ℝ)))
    _ = ∑ r : Fin p, (a r * ∑ s : Fin p, b s) * (1 / (p : ℝ)) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ((∑ r : Fin p, a r) * (∑ s : Fin p, b s)) * (1 / (p : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = A.toMatrix.trace * B.toMatrix.trace / (p : ℝ) := by
        rw [← htrA, ← htrB, mul_one_div]

private lemma psd_unit_trace_ge_one_and_eq_iff {p : ℕ} {A : Matrix.SymmFrobenius (Fin p)}
    (hA_psd : A ∈ ProperCone.psdCone (Fin p)) (hA_norm : ‖A‖ = 1) :
    1 ≤ A.toMatrix.trace ∧
      (A.toMatrix.trace = 1 ↔
        ∃ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 ∧ A = Matrix.SymmFrobenius.outerSelf u) ∧
      (A.toMatrix.trace = 1 ↔ A.toMatrix.rank = 1) := by
  let hA := A.isHermitian_toMatrix
  let a := hA.eigenvalues
  let u := hA.eigenvectorBasis
  have ha_nn : ∀ r : Fin p, 0 ≤ a r := fun r ↦
    (ProperCone.mem_psdCone_iff.mp hA_psd).eigenvalues_nonneg r
  have htr : A.toMatrix.trace = ∑ r : Fin p, a r := by
    simpa using hA.trace_eq_sum_eigenvalues
  have hsq_sum : ∑ r : Fin p, a r ^ 2 = 1 := by
    have h1 : ⟪A, A⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hA_norm, one_pow]
    rw [(psd_spectral_inner_eq ha_nn ha_nn (spectral_sum_outerSelf A)
      (spectral_sum_outerSelf A)).1] at h1
    have hdiag : ∀ r : Fin p, (∑ s : Fin p, a r * a s * ⟪u r, u s⟫ ^ 2) = a r ^ 2 := fun r ↦ by
      rw [Finset.sum_eq_single r]
      · rw [real_inner_self_eq_norm_sq, u.orthonormal.1 r, one_pow, one_pow, mul_one, sq]
      · intro s _ hsr
        rw [u.orthonormal.2 hsr.symm, zero_pow two_ne_zero, mul_zero]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    change (∑ r : Fin p, ∑ s : Fin p, a r * a s * ⟪u r, u s⟫ ^ 2) = 1 at h1
    simpa only [hdiag] using h1
  have htr_sq : A.toMatrix.trace ^ 2 =
      1 + ∑ r : Fin p, ∑ s ∈ Finset.univ.erase r, a r * a s := by
    rw [htr, sq, Finset.sum_mul]
    have hsplit : ∀ r : Fin p, a r * (∑ s : Fin p, a s) =
        a r ^ 2 + ∑ s ∈ Finset.univ.erase r, a r * a s := fun r ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), sq]
    simp_rw [hsplit, Finset.sum_add_distrib, hsq_sum]
  have hoff_nn : ∀ r : Fin p, 0 ≤ ∑ s ∈ Finset.univ.erase r, a r * a s := fun r ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (ha_nn r) (ha_nn s)
  have htr_nn : 0 ≤ A.toMatrix.trace := htr ▸ Finset.sum_nonneg fun r _ ↦ ha_nn r
  have htr_ge : 1 ≤ A.toMatrix.trace := by
    have hsq_ge : 1 ^ 2 ≤ A.toMatrix.trace ^ 2 := by
      have hsum_nn : 0 ≤ ∑ r : Fin p, ∑ s ∈ Finset.univ.erase r, a r * a s :=
        Finset.sum_nonneg fun r _ ↦ hoff_nn r
      linarith
    exact (sq_le_sq₀ zero_le_one htr_nn).mp hsq_ge
  have htr1_iff_off : A.toMatrix.trace = 1 ↔ ∀ r s : Fin p, r ≠ s → a r * a s = 0 := by
    have hsq1 : A.toMatrix.trace = 1 ↔ A.toMatrix.trace ^ 2 = 1 :=
      ⟨fun h ↦ by rw [h, one_pow], fun h ↦
        (sq_eq_one_iff.mp h).resolve_right (by linarith)⟩
    rw [hsq1, htr_sq]
    refine ⟨fun h r s hrs ↦ ?_, fun hall ↦ ?_⟩
    · have h0 : (∑ r : Fin p, ∑ s ∈ Finset.univ.erase r, a r * a s) = 0 := by linarith
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hoff_nn i).mp h0 r
        (Finset.mem_univ r)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (ha_nn r) (ha_nn j)).mp hr0 s
        (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
    · have h0 : (∑ r : Fin p, ∑ s ∈ Finset.univ.erase r, a r * a s) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s hs ↦
          hall r s (Finset.ne_of_mem_erase hs).symm
      linarith
  have hex_nz : ∃ r₀ : Fin p, a r₀ ≠ 0 := by
    by_contra! hall
    have : (∑ r : Fin p, a r ^ 2) = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
    linarith
  refine ⟨htr_ge, ⟨fun htr1 ↦ ?_, ?_⟩, ⟨fun htr1 ↦ ?_, fun hrank1 ↦ ?_⟩⟩
  · have hoff := htr1_iff_off.mp htr1
    obtain ⟨r₀, hr₀⟩ := hex_nz
    have hzero : ∀ s : Fin p, s ≠ r₀ → a s = 0 := fun s hsr ↦
      (mul_eq_zero.mp (hoff r₀ s hsr.symm)).resolve_left hr₀
    have har₀ : a r₀ = 1 := by
      have h1 : a r₀ ^ 2 = 1 := by
        rw [← hsq_sum, Finset.sum_eq_single r₀]
        · intro s _ hsr; simp [hzero s hsr]
        · intro h; exact (h (Finset.mem_univ r₀)).elim
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [ha_nn r₀])
    refine ⟨u r₀, u.orthonormal.1 r₀, ?_⟩
    rw [spectral_sum_outerSelf A, Finset.sum_eq_single r₀]
    · change a r₀ • Matrix.SymmFrobenius.outerSelf (u r₀) = _
      rw [har₀, one_smul]
    · intro s _ hsr
      change a s • Matrix.SymmFrobenius.outerSelf (u s) = 0
      rw [hzero s hsr, zero_smul]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  · rintro ⟨w, hw, rfl⟩
    have hsq : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.trace, Real.norm_eq_abs, sq_abs, sq] using hsq
  · have hoff := htr1_iff_off.mp htr1
    obtain ⟨r₀, hr₀⟩ := hex_nz
    have hzero : ∀ s : Fin p, s ≠ r₀ → a s = 0 := fun s hsr ↦
      (mul_eq_zero.mp (hoff r₀ s hsr.symm)).resolve_left hr₀
    rw [hA.rank_eq_card_non_zero_eigs]
    have huniq : Unique {r : Fin p // a r ≠ 0} :=
      { default := ⟨r₀, hr₀⟩
        uniq := fun ⟨s, hs⟩ ↦ Subtype.ext (by_contra fun hne ↦ hs (hzero s hne)) }
    exact Fintype.card_unique
  · rw [hA.rank_eq_card_non_zero_eigs] at hrank1
    refine htr1_iff_off.mpr fun r s hrs ↦ ?_
    by_contra hmul
    have hr : a r ≠ 0 := left_ne_zero_of_mul hmul
    have hs : a s ≠ 0 := right_ne_zero_of_mul hmul
    have hsub := Fintype.card_le_one_iff.mp hrank1.le ⟨r, hr⟩ ⟨s, hs⟩
    exact hrs (congrArg Subtype.val hsub)

/-- Rank-one PSD atoms uniquely minimize Haar-average Frobenius interference over `O(p)`: for
`1 ≤ p` and unit-Frobenius `A, B ∈ ProperCone.psdCone (Fin p)`, the Haar-expected overlap equals
`tr(A) * tr(B) / p ≥ 1 / p`, with equality `1 / p` if and only if both `A` and `B` are rank-one
outer products. -/
theorem psd_haar_interference_ge_and_eq_iff {p : ℕ} (hp : 1 ≤ p)
    {A B : Matrix.SymmFrobenius (Fin p)}
    (hA_psd : A ∈ ProperCone.psdCone (Fin p)) (hB_psd : B ∈ ProperCone.psdCone (Fin p))
    (hA_norm : ‖A‖ = 1) (hB_norm : ‖B‖ = 1) :
    ∫ U : Matrix.unitaryGroup (Fin p) ℝ, ⟪A, conjOrthogonal U B⟫
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ) =
        A.toMatrix.trace * B.toMatrix.trace / (p : ℝ) ∧
      1 / (p : ℝ) ≤ A.toMatrix.trace * B.toMatrix.trace / (p : ℝ) ∧
      ((∫ U : Matrix.unitaryGroup (Fin p) ℝ, ⟪A, conjOrthogonal U B⟫
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ) = 1 / (p : ℝ)) ↔
        (∃ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 ∧ A = Matrix.SymmFrobenius.outerSelf u) ∧
          (∃ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 ∧ B = Matrix.SymmFrobenius.outerSelf v)) := by
  have hint := haar_integral_inner_conjOrthogonal hp A B
  obtain ⟨htrA_ge, htrA_outer, _⟩ := psd_unit_trace_ge_one_and_eq_iff hA_psd hA_norm
  obtain ⟨htrB_ge, htrB_outer, _⟩ := psd_unit_trace_ge_one_and_eq_iff hB_psd hB_norm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_ge : 1 ≤ A.toMatrix.trace * B.toMatrix.trace := by nlinarith
  refine ⟨hint, div_le_div_of_nonneg_right hprod_ge hp_pos.le, ?_⟩
  rw [hint, div_eq_div_iff hp_pos.ne' hp_pos.ne', ← htrA_outer, ← htrB_outer]
  refine ⟨fun hmul ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ring⟩
  have hprod1 : A.toMatrix.trace * B.toMatrix.trace = 1 := by
    have := congrArg (· / (p : ℝ)) hmul
    field_simp [hp_pos.ne'] at this
    exact this
  exact ⟨by nlinarith, by nlinarith⟩

/-- Matrix-rank formulation of Haar-average interference equality: for `1 ≤ p` and unit-Frobenius
`A, B ∈ ProperCone.psdCone (Fin p)`, the Haar-expected overlap equals `1 / p` if and only if
`A.toMatrix.rank = 1` and `B.toMatrix.rank = 1`. -/
theorem psd_haar_interference_eq_iff_rank_one {p : ℕ} (hp : 1 ≤ p)
    {A B : Matrix.SymmFrobenius (Fin p)}
    (hA_psd : A ∈ ProperCone.psdCone (Fin p)) (hB_psd : B ∈ ProperCone.psdCone (Fin p))
    (hA_norm : ‖A‖ = 1) (hB_norm : ‖B‖ = 1) :
    (∫ U : Matrix.unitaryGroup (Fin p) ℝ, ⟪A, conjOrthogonal U B⟫
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin p) ℝ) = 1 / (p : ℝ)) ↔
      A.toMatrix.rank = 1 ∧ B.toMatrix.rank = 1 := by
  obtain ⟨_, htrA_outer, htrA_rank⟩ := psd_unit_trace_ge_one_and_eq_iff hA_psd hA_norm
  obtain ⟨_, htrB_outer, htrB_rank⟩ := psd_unit_trace_ge_one_and_eq_iff hB_psd hB_norm
  rw [(psd_haar_interference_ge_and_eq_iff hp hA_psd hB_psd hA_norm hB_norm).2.2,
    ← htrA_outer, ← htrB_outer, htrA_rank, htrB_rank]

end HaarRankOneOptimality

/-! ### 6. Constructive MUB and DeVore Dictionaries and `T = 10^5` Benchmarks -/

section ConstructiveDictionaries

/-- Realified mutually unbiased basis dictionary: for any prime power `s`, there exist `s * (s + 1)`
unit vectors in `EuclideanSpace ℝ (Fin (2 * s))` with mutual coherence at most
`1 / √s = √(2 / (2 * s))`, certifying `interference ⊤ (s * (s + 1)) ≤ 1 / √s`. -/
theorem mub_real_packing {s : ℕ} (hs : IsPrimePow s) :
    (∃ v : Fin (s * (s + 1)) → EuclideanSpace ℝ (Fin (2 * s)),
        (∀ i, ‖v i‖ = 1) ∧
        InnerProductGeometry.mutualCoherence v ≤ 1 / √(s : ℝ)) ∧
      1 / √(s : ℝ) = √(2 / (2 * (s : ℝ))) ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin (2 * s)))) (s * (s + 1)) ≤
        1 / √(s : ℝ) := by
  obtain ⟨v, hnorm, hinner, hrad⟩ :=
    InnerProductGeometry.exists_mub_real_dictionary_of_isPrimePow hs
  have hcoh : InnerProductGeometry.mutualCoherence v ≤ 1 / √(s : ℝ) :=
    (InnerProductGeometry.mutualCoherence_le_iff (by positivity)).mpr hinner
  refine ⟨⟨v, hnorm, hcoh⟩, hrad, ?_⟩
  exact (interference_le_of_isUnitConeConfig fun i ↦ ⟨trivial, hnorm i⟩).trans hcoh

/-- DeVore sparse polynomial dictionary in the nonnegative orthant: for any prime power `s` and
`r < s`, `InnerProductGeometry.devoreDictionary hs r` consists of `s ^ (r + 1)` unit vectors in
`ProperCone.nonnegOrthant (Fin (s ^ 2))` of exact support size `s` and mutual coherence at most
`r / s`, certifying `interference (nonnegOrthant (Fin (s ^ 2))) (s ^ (r + 1)) ≤ r / s`. -/
theorem devore_sparse_packing {s r : ℕ} (hs : IsPrimePow s) (hr : r < s) :
    (∃ v : Fin (s ^ (r + 1)) → EuclideanSpace ℝ (Fin (s ^ 2)),
        InnerProductGeometry.IsUnitConeConfig
          (ProperCone.nonnegOrthant (Fin (s ^ 2)) : Set _) v ∧
        (∀ i, (Finset.univ.filter fun k ↦ v i k ≠ 0).card = s) ∧
        InnerProductGeometry.mutualCoherence v ≤ (r : ℝ) / (s : ℝ)) ∧
      interference (ProperCone.nonnegOrthant (Fin (s ^ 2))) (s ^ (r + 1)) ≤
        (r : ℝ) / (s : ℝ) ∧
      s ^ (r + 1) ≤
        epsCapacityNat (ProperCone.nonnegOrthant (Fin (s ^ 2))) ((r : ℝ) / (s : ℝ)) := by
  let v := InnerProductGeometry.devoreDictionary hs r
  have hv_cfg : InnerProductGeometry.IsUnitConeConfig
      (ProperCone.nonnegOrthant (Fin (s ^ 2)) : Set _) v := fun i ↦
    ⟨ProperCone.mem_nonnegOrthant_iff.mpr (InnerProductGeometry.devoreDictionary_nonneg hs r i),
      InnerProductGeometry.norm_devoreDictionary hs r i⟩
  have hv_sp : ∀ i, (Finset.univ.filter fun k ↦ v i k ≠ 0).card = s :=
    InnerProductGeometry.card_support_devoreDictionary hs r
  have hv_coh : InnerProductGeometry.mutualCoherence v ≤ (r : ℝ) / (s : ℝ) :=
    (InnerProductGeometry.mutualCoherence_le_iff (by positivity)).mpr fun _ _ hij ↦
      InnerProductGeometry.abs_inner_devoreDictionary_le hs r hij
  have hlt1 : (r : ℝ) / (s : ℝ) < 1 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
    exact (div_lt_one hs_pos).mpr (Nat.cast_lt.mpr hr)
  exact ⟨⟨v, hv_cfg, hv_sp, hv_coh⟩,
    (interference_le_of_isUnitConeConfig hv_cfg).trans hv_coh,
    le_epsCapacityNat_of_isUnitConeConfig hlt1 hv_cfg hv_coh⟩

/-- Welch dimension lower bounds at `T = 10 ^ 5`: achieving sphere interference at most `0.05`
requires `399 ≤ d`, and achieving sphere interference at most `0.20` requires `25 ≤ d`, with both
thresholds sharp for the Welch inequality. -/
theorem welch_dim_lower_bounds_100k :
    (∀ d : ℕ, 1 ≤ d →
        interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (10 ^ 5) ≤ (0.05 : ℝ) →
          399 ≤ d) ∧
      ((10 ^ 5 : ℝ) - 399) / (399 * ((10 ^ 5 : ℝ) - 1)) ≤ (0.05 : ℝ) ^ 2 ∧
      (∀ d : ℕ, 1 ≤ d →
        interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (10 ^ 5) ≤ (0.20 : ℝ) →
          25 ≤ d) ∧
      ((10 ^ 5 : ℝ) - 25) / (25 * ((10 ^ 5 : ℝ) - 1)) ≤ (0.20 : ℝ) ^ 2 := by
  refine ⟨fun d hd hle ↦ ?_, by norm_num, fun d hd hle ↦ ?_, by norm_num⟩
  · by_contra hlt
    have hd_le : (d : ℝ) ≤ 398 := by exact_mod_cast (by omega : d ≤ 398)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw := (welch_lower_bound_top hd (by omega : d < 10 ^ 5)).trans
      (pow_le_pow_left₀ (interference_nonneg _ _) hle 2)
    have hmul := (div_le_iff₀ (mul_pos hd_pos (by norm_num))).mp hw
    norm_num at hmul
    linarith
  · by_contra hlt
    have hd_le : (d : ℝ) ≤ 24 := by exact_mod_cast (by omega : d ≤ 24)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw := (welch_lower_bound_top hd (by omega : d < 10 ^ 5)).trans
      (pow_le_pow_left₀ (interference_nonneg _ _) hle 2)
    have hmul := (div_le_iff₀ (mul_pos hd_pos (by norm_num))).mp hw
    norm_num at hmul
    linarith

/-- Concrete `T = 10 ^ 5` MUB dictionary verifications at `s = 401` (`d = 802`, `μ ≤ 0.05`) and
`s = 317` (`d = 634`, `μ ≤ 0.20`). -/
theorem mub_benchmarks_100k :
    Nat.Prime 401 ∧ 10 ^ 5 ≤ 401 * (401 + 1) ∧ 1 / √(401 : ℝ) ≤ (0.05 : ℝ) ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 802))) (10 ^ 5) ≤ (0.05 : ℝ) ∧
      Nat.Prime 317 ∧ 10 ^ 5 ≤ 317 * (317 + 1) ∧ 1 / √(317 : ℝ) ≤ (0.20 : ℝ) ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 634))) (10 ^ 5) ≤ (0.20 : ℝ) := by
  have hp401 : Nat.Prime 401 := by norm_num
  have hp317 : Nat.Prime 317 := by norm_num
  have hrt401 : 1 / √(401 : ℝ) ≤ (0.05 : ℝ) := by
    have h20 : (20 : ℝ) ≤ √(401 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (one_div_le_one_div (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr h20 |>.trans_eq
      (by norm_num)
  have hrt317 : 1 / √(317 : ℝ) ≤ (0.20 : ℝ) := by
    have h5 : (5 : ℝ) ≤ √(317 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (one_div_le_one_div (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr h5 |>.trans_eq
      (by norm_num)
  have hmub401 : interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 802))) (10 ^ 5) ≤
      (0.05 : ℝ) := by
    have hbase : interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin (2 * 401))))
        (401 * (401 + 1)) ≤ 1 / √(401 : ℝ) := (mub_real_packing hp401.isPrimePow).2.2
    exact (interference_mono (top_properCone_ne_bot (by norm_num))
      (by norm_num : 10 ^ 5 ≤ 401 * (401 + 1))).trans (hbase.trans hrt401)
  have hmub317 : interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 634))) (10 ^ 5) ≤
      (0.20 : ℝ) := by
    have hbase : interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin (2 * 317))))
        (317 * (317 + 1)) ≤ 1 / √(317 : ℝ) := (mub_real_packing hp317.isPrimePow).2.2
    exact (interference_mono (top_properCone_ne_bot (by norm_num))
      (by norm_num : 10 ^ 5 ≤ 317 * (317 + 1))).trans (hbase.trans hrt317)
  exact ⟨hp401, by norm_num, hrt401, hmub401, hp317, by norm_num, hrt317, hmub317⟩

/-- Concrete `T = 10 ^ 5` DeVore orthant dictionary verifications at `s = 47, r = 2` (`d = 2209`,
`μ ≤ 0.05`) and `s = 19, r = 3` (`d = 361`, `μ ≤ 0.20`). -/
theorem devore_benchmarks_100k :
    Nat.Prime 47 ∧ 10 ^ 5 ≤ 47 ^ (2 + 1) ∧ (2 : ℝ) / 47 ≤ (0.05 : ℝ) ∧
      interference (ProperCone.nonnegOrthant (Fin 2209)) (10 ^ 5) ≤ (0.05 : ℝ) ∧
      Nat.Prime 19 ∧ 10 ^ 5 ≤ 19 ^ (3 + 1) ∧ (3 : ℝ) / 19 ≤ (0.20 : ℝ) ∧
      interference (ProperCone.nonnegOrthant (Fin 361)) (10 ^ 5) ≤ (0.20 : ℝ) := by
  have hp47 : Nat.Prime 47 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hdev47 : interference (ProperCone.nonnegOrthant (Fin 2209)) (10 ^ 5) ≤ (0.05 : ℝ) := by
    have hbase : interference (ProperCone.nonnegOrthant (Fin (47 ^ 2))) (47 ^ (2 + 1)) ≤
        (2 : ℝ) / 47 := (devore_sparse_packing hp47.isPrimePow (by norm_num : 2 < 47)).2.1
    exact (interference_mono (nonnegOrthant_ne_bot (by norm_num))
      (by norm_num : 10 ^ 5 ≤ 47 ^ (2 + 1))).trans (hbase.trans (by norm_num))
  have hdev19 : interference (ProperCone.nonnegOrthant (Fin 361)) (10 ^ 5) ≤ (0.20 : ℝ) := by
    have hbase : interference (ProperCone.nonnegOrthant (Fin (19 ^ 2))) (19 ^ (3 + 1)) ≤
        (3 : ℝ) / 19 := (devore_sparse_packing hp19.isPrimePow (by norm_num : 3 < 19)).2.1
    exact (interference_mono (nonnegOrthant_ne_bot (by norm_num))
      (by norm_num : 10 ^ 5 ≤ 19 ^ (3 + 1))).trans (hbase.trans (by norm_num))
  exact ⟨hp47, by norm_num, by norm_num, hdev47, hp19, by norm_num, by norm_num, hdev19⟩

/-- Combined summary of the `T = 10 ^ 5` constructive capacity benchmarks across the Welch bound,
MUB realification dictionaries (`d = 802` and `d = 634`), and DeVore sparse orthant dictionaries
(`d = 2209` and `d = 361`). -/
theorem constructive_capacity_benchmarks_100k :
    (∀ d : ℕ, 1 ≤ d →
        interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (10 ^ 5) ≤ (0.05 : ℝ) →
          399 ≤ d) ∧
      (∀ d : ℕ, 1 ≤ d →
        interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (10 ^ 5) ≤ (0.20 : ℝ) →
          25 ≤ d) ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 802))) (10 ^ 5) ≤ (0.05 : ℝ) ∧
      interference (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 634))) (10 ^ 5) ≤ (0.20 : ℝ) ∧
      interference (ProperCone.nonnegOrthant (Fin 2209)) (10 ^ 5) ≤ (0.05 : ℝ) ∧
      interference (ProperCone.nonnegOrthant (Fin 361)) (10 ^ 5) ≤ (0.20 : ℝ) :=
  ⟨welch_dim_lower_bounds_100k.1, welch_dim_lower_bounds_100k.2.2.1, mub_benchmarks_100k.2.2.2.1,
    mub_benchmarks_100k.2.2.2.2.2.2.2, devore_benchmarks_100k.2.2.2.1,
    devore_benchmarks_100k.2.2.2.2.2.2.2⟩

end ConstructiveDictionaries

end Papers.arxiv_2607_17419
