module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.StateSeminorm
public import Papers.arxiv_2610_06755.VectorRigidity
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.OrthogonalGroup

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Approximate Clifford Relations and Unitary Product Error Bounds

Formalizes the first part of Section 5.2 of Kulpe,
Malavolta, Schmidt, and Walter (`arXiv:2610.06755v1`), plus the Haar sphere and orthonormal-pair
marginals used in Sections 5.2–5.3, under standard Lean axioms (`unitary_prod_error_le`,
`average_anticommutation_bound`, `average_consistency_bound`, `approx_linearity_bound`,
`linExt_approx_error`, `exists_common_linear_map`).

## Source correspondence & errata
* `self-testing.tex`: Lemmas 5.2 (55–91), 5.3 (93–127),
  5.4 (135–197), and 5.5 (254–284). Source discrepancies: None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace Kronecker ComplexOrder

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
private abbrev EucR (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EucC (ι : Type*) := EuclideanSpace ℂ ι
private abbrev OrthG (n : ℕ) := orthogonalGroup (Fin n) ℝ
private abbrev SOrthG (n : ℕ) := specialOrthogonalGroup (Fin n) ℝ
private noncomputable abbrev haarOrth (n : ℕ) := TauCeti.haarProb (OrthG n)

/-! ### 1. Orthogonal Actions, Haar Sphere Marginals, and Orthonormal Pairs -/
section OrthogonalAndMarginals
variable {n : ℕ}
/-- The linear isometric equivalence of `ℝ^n` induced by `Q ∈ O(n)`. -/
noncomputable def orthLinearIsometry (Q : orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := UnitaryGroup.toLinearIsometryEquiv Q
@[simp, grind =] theorem orthLinearIsometry_apply (Q : orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthLinearIsometry Q x = toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x := by
  rw [orthLinearIsometry, UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
@[simp, grind =] theorem orthLinearIsometry_one :
    orthLinearIsometry (1 : orthogonalGroup (Fin n) ℝ) = LinearIsometryEquiv.refl ℝ _ :=
  map_one UnitaryGroup.toLinearIsometryEquiv
theorem orthLinearIsometry_mul_apply (Q₁ Q₂ : orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthLinearIsometry (Q₁ * Q₂) x = orthLinearIsometry Q₁ (orthLinearIsometry Q₂ x) :=
  UnitaryGroup.toLinearIsometryEquiv_mul_apply Q₁ Q₂ x
theorem orthLinearIsometry_inv_apply (Q : orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : orthLinearIsometry Q⁻¹ x = (orthLinearIsometry Q).symm x :=
  UnitaryGroup.toLinearIsometryEquiv_inv_apply Q x
/-- Action of `Q ∈ O(n)` on the unit sphere `Sphere n`. -/
noncomputable def orthActSphere (Q : orthogonalGroup (Fin n) ℝ) (x : Sphere n) : Sphere n :=
  orthLinearIsometry Q • x
@[simp, grind =] theorem coe_orthActSphere (Q : orthogonalGroup (Fin n) ℝ) (x : Sphere n) :
    (orthActSphere Q x : EuclideanSpace ℝ (Fin n)) =
      toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) := by
  rw [orthActSphere, LinearIsometryEquiv.coe_smul_unitSphere, orthLinearIsometry_apply]
@[simp, grind =] theorem orthActSphere_one (x : Sphere n) : orthActSphere 1 x = x := by ext; simp
@[simp, grind =] theorem orthActSphere_mul (Q₁ Q₂ : orthogonalGroup (Fin n) ℝ) (x : Sphere n) :
    orthActSphere (Q₁ * Q₂) x = orthActSphere Q₁ (orthActSphere Q₂ x) := by
  ext1; simpa only [coe_orthActSphere, ← orthLinearIsometry_apply] using
    orthLinearIsometry_mul_apply Q₁ Q₂ x
@[fun_prop] theorem continuous_orthActSphere :
    Continuous (fun p : orthogonalGroup (Fin n) ℝ × Sphere n ↦ orthActSphere p.1 p.2) :=
  UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere
@[fun_prop] theorem measurable_orthActSphere :
    Measurable (fun p : orthogonalGroup (Fin n) ℝ × Sphere n ↦ orthActSphere p.1 p.2) :=
  continuous_orthActSphere.measurable
/-- Inclusion of `SO(n)` into `O(n)`. -/
def specialOrthToOrth (R : specialOrthogonalGroup (Fin n) ℝ) : orthogonalGroup (Fin n) ℝ :=
  ⟨(R : Matrix (Fin n) (Fin n) ℝ), (mem_specialOrthogonalGroup_iff.mp R.2).1⟩
@[simp, grind =] theorem coe_specialOrthToOrth (R : specialOrthogonalGroup (Fin n) ℝ) :
    (specialOrthToOrth R : Matrix (Fin n) (Fin n) ℝ) = (R : Matrix (Fin n) (Fin n) ℝ) := rfl
@[fun_prop] theorem continuous_specialOrthToOrth : Continuous (specialOrthToOrth (n := n)) :=
  continuous_subtype_val.subtype_mk _
/-- Action of `R ∈ SO(n)` on the unit sphere `Sphere n`. -/
noncomputable def specialOrthActSphere (R : specialOrthogonalGroup (Fin n) ℝ) (x : Sphere n) :
    Sphere n := orthActSphere (specialOrthToOrth R) x
@[simp, grind =] theorem coe_specialOrthActSphere (R : specialOrthogonalGroup (Fin n) ℝ)
    (x : Sphere n) : (specialOrthActSphere R x : EuclideanSpace ℝ (Fin n)) =
      toEuclideanLin (R : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) := by
  simp [specialOrthActSphere]
@[simp, grind =] theorem specialOrthActSphere_one (x : Sphere n) :
    specialOrthActSphere 1 x = x := by ext; simp
@[simp, grind =] theorem specialOrthActSphere_mul (R₁ R₂ : specialOrthogonalGroup (Fin n) ℝ)
    (x : Sphere n) : specialOrthActSphere (R₁ * R₂) x =
      specialOrthActSphere R₁ (specialOrthActSphere R₂ x) :=
  orthActSphere_mul (specialOrthToOrth R₁) (specialOrthToOrth R₂) x
@[fun_prop] theorem continuous_specialOrthActSphere : Continuous (fun p :
    specialOrthogonalGroup (Fin n) ℝ × Sphere n ↦ specialOrthActSphere p.1 p.2) :=
  continuous_orthActSphere.comp ((continuous_specialOrthToOrth.comp continuous_fst).prodMk
    continuous_snd)
@[fun_prop] theorem measurable_specialOrthActSphere : Measurable (fun p :
    specialOrthogonalGroup (Fin n) ℝ × Sphere n ↦ specialOrthActSphere p.1 p.2) :=
  continuous_specialOrthActSphere.measurable
/-- The `i`-th column `q_i = Q e_i` of `Q ∈ O(n)`, viewed as a point on `Sphere n`. -/
noncomputable def orthBasisVec (Q : orthogonalGroup (Fin n) ℝ) (i : Fin n) : Sphere n :=
  orthActSphere Q ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
@[simp, grind =] theorem coe_orthBasisVec (Q : orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (orthBasisVec Q i : EuclideanSpace ℝ (Fin n)) = toEuclideanLin
      (Q : Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace.single i (1 : ℝ)) := by simp [orthBasisVec]
@[fun_prop] theorem continuous_orthBasisVec (i : Fin n) :
    Continuous (fun Q : orthogonalGroup (Fin n) ℝ ↦ orthBasisVec Q i) :=
  continuous_orthActSphere.comp (continuous_id.prodMk continuous_const)
@[fun_prop] theorem measurable_orthBasisVec (i : Fin n) :
    Measurable (fun Q : orthogonalGroup (Fin n) ℝ ↦ orthBasisVec Q i) :=
  (continuous_orthBasisVec i).measurable
private lemma sum_coord_smul_single (w : EucR n) :
    ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) = w := by
  ext j; simp only [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]; simp
/-- Orthonormality of the basis vectors `(orthBasisVec Q i)_{i : Fin n}` of `Q ∈ O(n)`. -/
theorem orthBasisVec_inner (Q : orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    ⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)),
      (orthBasisVec Q j : EuclideanSpace ℝ (Fin n))⟫_ℝ = if i = j then 1 else 0 := by
  rw [coe_orthBasisVec, coe_orthBasisVec, ← orthLinearIsometry_apply, ← orthLinearIsometry_apply,
    (orthLinearIsometry Q).inner_map_map, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]
/-- Expansion of any vector `v ∈ ℝ^n` in the orthonormal basis `(orthBasisVec Q i)_i`. -/
theorem orthBasisVec_sum_inner_smul (Q : orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n, ⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)),
      v⟫_ℝ • (orthBasisVec Q i : EuclideanSpace ℝ (Fin n)) = v := by
  let w : EucR n := (orthLinearIsometry Q).symm v
  have hv : v = orthLinearIsometry Q w := ((orthLinearIsometry Q).apply_symm_apply v).symm
  have hcoord (i : Fin n) : ⟪(orthBasisVec Q i : EucR n), v⟫_ℝ = w i := by
    rw [coe_orthBasisVec, ← orthLinearIsometry_apply, hv, (orthLinearIsometry Q).inner_map_map,
      EuclideanSpace.inner_single_left]; simp
  simp_rw [hcoord, coe_orthBasisVec, ← orthLinearIsometry_apply, ← map_smul, ← map_sum,
    sum_coord_smul_single, ← hv]
/-- Parseval identity for the orthonormal basis `(orthBasisVec Q i)_i`. -/
theorem orthBasisVec_sum_inner_mul_inner (Q : orthogonalGroup (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n, ⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)),
      u⟫_ℝ * ⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = ⟪u, v⟫_ℝ := by
  conv_rhs => rw [← orthBasisVec_sum_inner_smul Q u]
  rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
/-- Transitivity of `O(n)` on `Sphere n` via a Householder reflection. -/
theorem exists_orthActSphere_eq (u x : Sphere n) :
    ∃ H : orthogonalGroup (Fin n) ℝ, orthActSphere H u = x := by
  let v : EucR n := (u : EucR n) - (x : EucR n)
  refine ⟨⟨householder v, householder_mem_unitaryGroup v⟩, Subtype.ext ?_⟩
  have horth : ⟪v, (u : EucR n) + (x : EucR n)⟫_ℝ = 0 := by
    dsimp [v]; rw [inner_add_right, inner_sub_left, inner_sub_left, inner_coe_sphere_self,
      inner_coe_sphere_self, real_inner_comm (x : EucR n)]; ring
  have hsum : (householder v).toEuclideanLin ((2 : ℝ) • (u : EucR n)) = (2 : ℝ) • (x : EucR n) := by
    rw [show (2 : ℝ) • (u : EucR n) = v + ((u : EucR n) + (x : EucR n)) by dsimp [v]; module,
      map_add, householder_toEuclideanLin_self v, householder_toEuclideanLin_of_inner_eq_zero horth]
    dsimp [v]; module
  rw [coe_orthActSphere, map_smul] at *
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hsum
private lemma sOrthAct_rot {u x : Sphere n} (h : x ≠ -u) :
    specialOrthActSphere (TauCeti.sphereRotation u x) u = x := by
  ext i; rw [coe_specialOrthActSphere, toLpLin_apply, WithLp.ofLp_toLp]
  exact congrFun (TauCeti.sphereRotation_mulVec h) i
/-- Transitivity of `SO(n)` on `Sphere n` for `n ≥ 2`. -/
theorem exists_specialOrthActSphere_eq (hn : 2 ≤ n) (u x : Sphere n) :
    ∃ R : specialOrthogonalGroup (Fin n) ℝ, specialOrthActSphere R u = x := by
  by_cases h : x ≠ -u; · exact ⟨TauCeti.sphereRotation u x, sOrthAct_rot h⟩
  push Not at h; obtain ⟨H, hHu⟩ := exists_orthActSphere_eq
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩ u
  let w : Sphere n := orthBasisVec H ⟨1, by omega⟩
  have hwu : ⟪(w : EucR n), (u : EucR n)⟫_ℝ = 0 := by
    rw [show u = orthBasisVec H ⟨0, by omega⟩ from hHu.symm, orthBasisVec_inner]; simp
  have hw_ne : w ≠ -u := fun hweq ↦ by
    have h1 : ⟪(w : EucR n), (u : EucR n)⟫_ℝ = -1 := by
      rw [hweq]; change ⟪-(u : EucR n), _⟫_ℝ = -1; rw [inner_neg_left, inner_coe_sphere_self]
    linarith
  have hx_ne : x ≠ -w := fun hxeq ↦ by
    have huw := neg_injective ((congrArg Subtype.val h).symm.trans (congrArg Subtype.val hxeq))
    linarith [show ⟪(w : EucR n), (u : EucR n)⟫_ℝ = 1 by rw [← huw, inner_coe_sphere_self]]
  exact ⟨TauCeti.sphereRotation w x * TauCeti.sphereRotation u w, by
    rw [specialOrthActSphere_mul, sOrthAct_rot hw_ne, sOrthAct_rot hx_ne]⟩
private lemma haar_map_act_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (hn : 1 ≤ n) (e : G → EucR n ≃ₗᵢ[ℝ] EucR n)
    (act : G → Sphere n → Sphere n) (hact : ∀ g x, (act g x : EucR n) = e g (x : EucR n))
    (hmeas : Measurable (fun p : G × Sphere n ↦ act p.1 p.2))
    (hmul : ∀ (g₁ g₂ : G) (x : Sphere n), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (htrans : ∀ u x : Sphere n, ∃ g : G, act g u = x) (u : Sphere n) :
    (TauCeti.haarProb G).map (fun g : G ↦ act g u) = sigmaMeasure n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have hact_l (x : Sphere n) : Measurable (fun g : G ↦ act g x) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  ext s hs; let f : Sphere n → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hcx (x : Sphere n) : (∫⁻ g : G, f (act g u) ∂TauCeti.haarProb G) =
      ∫⁻ g : G, f (act g x) ∂TauCeti.haarProb G := by
    obtain ⟨h, rfl⟩ := htrans u x; exact ((measurePreserving_mul_right (TauCeti.haarProb G)
      h).lintegral_comp (hf.comp (hact_l u))).symm.trans
      (lintegral_congr fun _ ↦ by dsimp; rw [hmul])
  have hgi (g : G) : (∫⁻ x : Sphere n, f (act g x) ∂sigmaMeasure n) = sigmaMeasure n s := by
    have hφ : Measurable (act g) := hmeas.comp (measurable_const.prodMk measurable_id)
    have hmap : (sigmaMeasure n).map (act g) = sigmaMeasure n :=
      (show act g = Subtype.map (e g) (fun y hy ↦ by simpa using hy) from
        funext fun x ↦ Subtype.ext (hact g x)) ▸ (e g).map_uniformSphereMeasure
    exact (lintegral_map hf hφ (μ := sigmaMeasure n)).symm.trans
      (by rw [hmap, lintegral_indicator_one hs])
  calc ((TauCeti.haarProb G).map (fun g : G ↦ act g u)) s
      = ∫⁻ _ : Sphere n, (∫⁻ g : G, f (act g u) ∂TauCeti.haarProb G) ∂sigmaMeasure n := by
          rw [← lintegral_indicator_one hs, lintegral_map hf (hact_l u), lintegral_const,
            measure_univ, mul_one]
    _ = ∫⁻ g : G, (∫⁻ x : Sphere n, f (act g x) ∂sigmaMeasure n) ∂TauCeti.haarProb G :=
          (lintegral_congr hcx).trans
            (lintegral_lintegral_swap (hf.comp (hmeas.comp measurable_swap)).aemeasurable)
    _ = sigmaMeasure n s := by rw [lintegral_congr hgi, lintegral_const, measure_univ, mul_one]
/-- Pushing forward `haarProb O(n)` along `Q ↦ Q u` at `u ∈ S^{n-1}` (`n ≥ 1`) gives `σ_n`. -/
theorem haarProb_map_orthActSphere (hn : 1 ≤ n) (u : Sphere n) :
    (TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)).map (fun Q ↦ orthActSphere Q u) =
      sigmaMeasure n := haar_map_act_eq hn orthLinearIsometry orthActSphere (fun _ _ ↦ by simp)
  measurable_orthActSphere orthActSphere_mul exists_orthActSphere_eq u
/-- Each basis column `orthBasisVec Q i` of a Haar-random `Q ∈ O(n)` has law `sigmaMeasure n`. -/
theorem haarProb_map_orthBasisVec (i : Fin n) :
    (TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)).map (fun Q ↦ orthBasisVec Q i) =
      sigmaMeasure n :=
  haarProb_map_orthActSphere (Nat.one_le_of_lt i.isLt) ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
/-- Pushing forward `haarProb SO(n)` along `R ↦ R u` at `u ∈ S^{n-1}` (`n ≥ 2`) gives `σ_n`. -/
theorem haarProb_map_specialOrthActSphere (hn : 2 ≤ n) (u : Sphere n) :
    (TauCeti.haarProb (specialOrthogonalGroup (Fin n) ℝ)).map (fun R ↦ specialOrthActSphere R u) =
      sigmaMeasure n := haar_map_act_eq (by omega)
  (fun R ↦ orthLinearIsometry (specialOrthToOrth R)) specialOrthActSphere (fun _ _ ↦ by simp)
  measurable_specialOrthActSphere specialOrthActSphere_mul (exists_specialOrthActSphere_eq hn) u
/-- The space of ordered orthonormal pairs `(x, y)` of unit vectors in `ℝ^n`. -/
abbrev OrthoPair (n : ℕ) : Type := {p : Sphere n × Sphere n //
  ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0}
/-- The ordered orthonormal pair `(q_0, q_1)` formed by the first two columns of `Q ∈ O(n)`. -/
noncomputable def orthoPairOfBasis (hn : 2 ≤ n) (Q : orthogonalGroup (Fin n) ℝ) : OrthoPair n :=
  ⟨(orthBasisVec Q ⟨0, by omega⟩, orthBasisVec Q ⟨1, by omega⟩), by rw [orthBasisVec_inner]; simp⟩
@[simp, grind =] theorem orthoPairOfBasis_fst (hn : 2 ≤ n) (Q : orthogonalGroup (Fin n) ℝ) :
    (orthoPairOfBasis hn Q).1.1 = orthBasisVec Q ⟨0, by omega⟩ := rfl
@[simp, grind =] theorem orthoPairOfBasis_snd (hn : 2 ≤ n) (Q : orthogonalGroup (Fin n) ℝ) :
    (orthoPairOfBasis hn Q).1.2 = orthBasisVec Q ⟨1, by omega⟩ := rfl
@[fun_prop] theorem continuous_orthoPairOfBasis (hn : 2 ≤ n) :
    Continuous (orthoPairOfBasis (n := n) hn) :=
  ((continuous_orthBasisVec _).prodMk (continuous_orthBasisVec _)).subtype_mk _
@[fun_prop] theorem measurable_orthoPairOfBasis (hn : 2 ≤ n) :
    Measurable (orthoPairOfBasis (n := n) hn) := (continuous_orthoPairOfBasis hn).measurable
/-- The Haar-induced probability distribution on `OrthoPair n` for `n ≥ 2`. -/
noncomputable def orthoPairMeasure (n : ℕ) (hn : 2 ≤ n) : Measure (OrthoPair n) :=
  (TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)).map (orthoPairOfBasis hn)
/-- `orthoPairMeasure n hn` is a probability measure. -/
instance isProbabilityMeasure_orthoPairMeasure (hn : 2 ≤ n) :
    IsProbabilityMeasure (orthoPairMeasure n hn) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_orthoPairOfBasis hn).aemeasurable).mpr
    inferInstance
/-- For any distinct indices `i ≠ j` in `Fin n` (`n ≥ 2`), `(orthBasisVec Q i, orthBasisVec Q j)`
under `Q ∼ haarProb O(n)` has law `orthoPairMeasure n hn`. -/
theorem haarProb_map_orthoPair (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)).map (fun Q ↦ (⟨(orthBasisVec Q i,
      orthBasisVec Q j), by rw [orthBasisVec_inner]; simp [hij]⟩ : OrthoPair n)) =
      orthoPairMeasure n hn := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let τ₁ := Equiv.swap i₀ i; have hτ₁0 : τ₁ i₀ = i := Equiv.swap_apply_left i₀ i
  have hτ₁1 : τ₁ i₁ ≠ i := hτ₁0 ▸ τ₁.injective.ne hi₀₁.symm
  let σ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i₁) j * τ₁
  have hσ0 : σ i₀ = i := (Equiv.Perm.mul_apply _ _ _).trans
    (hτ₁0 ▸ Equiv.swap_apply_of_ne_of_ne hτ₁1.symm hij)
  have hσ1 : σ i₁ = j := Equiv.swap_apply_left (τ₁ i₁) j
  let P : OrthG n := ⟨(σ⁻¹).permMatrix ℝ, permMatrix_mem_orthogonalGroup ℝ σ⁻¹⟩
  have hP_col (k : Fin n) (Q : OrthG n) : orthBasisVec (Q * P) k = orthBasisVec Q (σ k) := by
    have hPk : orthActSphere P ⟨EuclideanSpace.single k 1, by simp⟩ =
        ⟨EuclideanSpace.single (σ k) 1, by simp⟩ := by
      ext m; simp [coe_orthActSphere, toLpLin_apply, P, PiLp.single_apply, Equiv.symm_apply_eq]
    rw [orthBasisVec, orthActSphere_mul, hPk, ← orthBasisVec]
  have hcomp : (fun Q : OrthG n ↦ (⟨(orthBasisVec Q i, orthBasisVec Q j), by
      rw [orthBasisVec_inner]; simp [hij]⟩ : OrthoPair n)) = orthoPairOfBasis hn ∘ (· * P) := by
    ext Q : 1; apply Subtype.ext; ext <;> simp [orthoPairOfBasis, hP_col, i₀, i₁, hσ0, hσ1]
  have hmp := measurePreserving_mul_right (haarOrth n) P
  rw [hcomp, ← Measure.map_map (measurable_orthoPairOfBasis hn) hmp.measurable, hmp.map_eq,
    orthoPairMeasure]
/-- The first component `x` of `(x, y) ∼ orthoPairMeasure n hn` has marginal `sigmaMeasure n`. -/
theorem orthoPairMeasure_map_fst (hn : 2 ≤ n) :
    (orthoPairMeasure n hn).map (fun p : OrthoPair n ↦ p.1.1) = sigmaMeasure n :=
  (Measure.map_map (by fun_prop) (measurable_orthoPairOfBasis hn)).trans
    (haarProb_map_orthBasisVec ⟨0, by omega⟩)
/-- The second component `y` of `(x, y) ∼ orthoPairMeasure n hn` has marginal `sigmaMeasure n`. -/
theorem orthoPairMeasure_map_snd (hn : 2 ≤ n) :
    (orthoPairMeasure n hn).map (fun p : OrthoPair n ↦ p.1.2) = sigmaMeasure n :=
  (Measure.map_map (by fun_prop) (measurable_orthoPairOfBasis hn)).trans
    (haarProb_map_orthBasisVec ⟨1, by omega⟩)
/-- Normalized diagonal sum `(x + y) / √2 ∈ S^{n-1}` of an orthonormal pair `p = (x, y)`. -/
noncomputable def orthoPairDiagSum (p : OrthoPair n) : Sphere n :=
  ⟨(1 / Real.sqrt 2 : ℝ) • ((p.1.1 : EuclideanSpace ℝ (Fin n)) +
      (p.1.2 : EuclideanSpace ℝ (Fin n))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖(p.1.1 : EucR n) + (p.1.2 : EucR n)‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, norm_coe_sphere, norm_coe_sphere, p.2]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg (_ + _)), hsq, one_div,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩
@[simp, grind =] theorem coe_orthoPairDiagSum (p : OrthoPair n) :
    (orthoPairDiagSum p : EuclideanSpace ℝ (Fin n)) = (1 / Real.sqrt 2 : ℝ) •
      ((p.1.1 : EuclideanSpace ℝ (Fin n)) + (p.1.2 : EuclideanSpace ℝ (Fin n))) := rfl
@[fun_prop] theorem continuous_orthoPairDiagSum : Continuous (orthoPairDiagSum (n := n)) :=
  Continuous.subtype_mk (by fun_prop) _
@[fun_prop] theorem measurable_orthoPairDiagSum : Measurable (orthoPairDiagSum (n := n)) :=
  continuous_orthoPairDiagSum.measurable
/-- For `(x, y) ∼ orthoPairMeasure n hn`, `(x + y) / √2` has marginal `sigmaMeasure n`. -/
theorem orthoPairMeasure_map_diagSum (hn : 2 ≤ n) :
    (orthoPairMeasure n hn).map orthoPairDiagSum = sigmaMeasure n := by
  let p₀ : OrthoPair n := orthoPairOfBasis hn 1
  have hcomp : orthoPairDiagSum ∘ orthoPairOfBasis hn =
      fun Q : OrthG n ↦ orthActSphere Q (orthoPairDiagSum p₀) := by
    ext Q i; simp [orthoPairDiagSum, p₀, orthoPairOfBasis, map_smul, map_add]
  rw [orthoPairMeasure, Measure.map_map measurable_orthoPairDiagSum
    (measurable_orthoPairOfBasis hn), hcomp]
  exact haarProb_map_orthActSphere (by omega) (orthoPairDiagSum p₀)
end OrthogonalAndMarginals

/-! ### 2. Common Real-Linear Approximation (Lemma 5.2) -/
section CommonLinearMap

private lemma int_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
private lemma int_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] {v : Ω → EucC ι} (hv : Measurable v) (C : ℝ) (hC : ∀ ω, ‖v ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := int_bdd ((continuous_norm.measurable.comp hv).pow_const 2)
  (C ^ 2) fun ω ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
private lemma int_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : Measurable f) (hmap : μ.map f = ν) {g : Ω' → ℝ}
    (hg : Integrable g ν) : Integrable (fun ω ↦ g (f ω)) μ ∧ (∫ ω, g (f ω) ∂μ) = ∫ y, g y ∂ν :=
  have hg' : Integrable g (μ.map f) := hmap.symm ▸ hg
  ⟨(integrable_map_measure hg'.aestronglyMeasurable hf.aemeasurable).mp hg',
    (integral_map hf.aemeasurable hg'.aestronglyMeasurable).symm.trans (by rw [hmap])⟩
private lemma eLin_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (M : Matrix ι ι ℂ)
    (v : EucC ι) : toEuclideanLin (c • M) v = c • toEuclideanLin M v := by
  ext; simp [toLpLin_apply, mulVec, dotProduct, Finset.mul_sum]
private lemma eLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) (v : EucC ι) :
    toEuclideanLin (M * N) v = toEuclideanLin M (toEuclideanLin N v) := by
  ext; simp [toLpLin_apply, mulVec_mulVec]
private lemma sub_kron {l m p q : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext; simp [sub_mul]
private lemma kron_sub {l m p q : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix p q ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by ext; simp [mul_sub]
private lemma meas_kron {Ω m n p q : Type*} [MeasurableSpace Ω] {A : Ω → Matrix m n ℂ}
    {B : Ω → Matrix p q ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω ⊗ₖ B ω) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ hA.eval_matrix.mul hB.eval_matrix
private lemma meas_eLin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℂ} (hM : Measurable M) (ψ : EucC ι) :
    Measurable (fun ω ↦ toEuclideanLin (M ω) ψ) :=
  (show (fun ω ↦ toEuclideanLin (M ω) ψ) = fun ω ↦ toEuclideanCLM (𝕜 := ℂ) (M ω) ψ from
    funext fun _ ↦ by ext; rw [toEuclideanCLM_apply]) ▸ ((ContinuousLinearMap.apply ℂ _
      ψ).continuous.comp Matrix.continuous_toEuclideanCLM).measurable.comp hM
private lemma meas_aVec {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) :
    Measurable S.aliceVec := meas_eLin (meas_kron S.measurable_A measurable_const) S.ψ
private lemma meas_bVec {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) :
    Measurable S.bobVec := meas_eLin (meas_kron measurable_const S.measurable_B) S.ψ
private noncomputable def mCol {n : ℕ} {ι : Type*} [Fintype ι] (u : Sphere n → EucC ι)
    (i : Fin n) : EucC ι := ∫ x : Sphere n, ((x : EucR n) i : ℂ) • u x ∂sigmaMeasure n
private lemma abs_coord_le {n : ℕ} (x : Sphere n) (i : Fin n) : |(x : EucR n) i| ≤ 1 := by
  simpa only [Real.norm_eq_abs, norm_coe_sphere] using PiLp.norm_apply_le (x : EucR n) i
private lemma re_in_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by rw [← inner_conj_symm v u, Complex.conj_re]
private lemma re_in_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simp [sq]
private lemma re_in_mCol {n : ℕ} {ι : Type*} [Fintype ι] {u : Sphere n → EucC ι}
    (hu_meas : Measurable u) (hu_le : ∀ x, ‖u x‖ ≤ 1) (i : Fin n) (w : EucC ι) :
    (⟪mCol u i, w⟫_ℂ).re = ∫ x : Sphere n, (x : EucR n) i * (⟪u x, w⟫_ℂ).re ∂sigmaMeasure n := by
  have hint : Integrable (fun x : Sphere n ↦ ((x : EucR n) i : ℂ) • u x) (sigmaMeasure n) :=
    Integrable.of_bound (((Complex.continuous_ofReal.measurable.comp
      (by fun_prop)).smul hu_meas).aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg ((x : EucR n) i),
          abs_coord_le x i, norm_nonneg (u x), hu_le x])
  let φ : EucC ι →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
  rw [← re_in_symm w (mCol u i)]; change φ (mCol u i) = _; rw [mCol, ← φ.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (⟪w, ((x : EucR n) i : ℂ) • u x⟫_ℂ).re = _
  rw [inner_smul_right, ← Complex.real_smul, Complex.smul_re, smul_eq_mul, re_in_symm w (u x)]
private lemma eps_opt_re_inner_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n hn).IsEpsOptimalQuantum ε S) :
    (1 - ε) / (n : ℝ) ≤ ∑ i : Fin n, (⟪mCol S.aliceVec i, mCol S.bobVec i⟫_ℂ).re := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have hbias : (grothendieckGame n hn).quantumBias S =
      (∑ i : Fin n, (⟪mCol S.aliceVec i, mCol S.bobVec i⟫_ℂ).re) / zConst n := by
    rw [grothendieckGame_quantumBias_eq]
    have hexp (p : Sphere n × Sphere n) : (⟪(p.1 : EucR n), (p.2 : EucR n)⟫_ℝ / zConst n) *
        S.corr p.1 p.2 = (∑ i : Fin n, ((p.1 : EucR n) i * (p.2 : EucR n) i) * S.corr p.1 p.2) /
          zConst n := by
      rw [PiLp.inner_apply, div_mul_eq_mul_div, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm ((p.2 : EucR n) i)]
    simp_rw [hexp]; rw [integral_div]; congr 1
    have hint (i : Fin n) : Integrable (fun p : Sphere n × Sphere n ↦ ((p.1 : EucR n) i *
        (p.2 : EucR n) i) * S.corr p.1 p.2) ((sigmaMeasure n).prod (sigmaMeasure n)) :=
      int_bdd (by fun_prop) 1 fun p ↦ by
        rw [abs_mul, abs_mul]; nlinarith [abs_nonneg ((p.1 : EucR n) i),
          abs_nonneg ((p.2 : EucR n) i), abs_coord_le p.1 i, abs_coord_le p.2 i,
          abs_nonneg (S.corr p.1 p.2), S.abs_corr_le_one p.1 p.2,
          mul_nonneg (abs_nonneg ((p.1 : EucR n) i)) (abs_nonneg ((p.2 : EucR n) i))]
    rw [integral_finsetSum _ fun i _ ↦ hint i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_prod _ (hint i)]
    have hinner_y (x : Sphere n) : (∫ y : Sphere n, ((x : EucR n) i * (y : EucR n) i) *
        S.corr x y ∂sigmaMeasure n) = (x : EucR n) i * (⟪S.aliceVec x, mCol S.bobVec i⟫_ℂ).re := by
      simp_rw [show ∀ y : Sphere n, ((x : EucR n) i * (y : EucR n) i) * S.corr x y =
          (x : EucR n) i * ((y : EucR n) i * (⟪S.bobVec y, S.aliceVec x⟫_ℂ).re) from fun y ↦ by
        rw [S.corr_eq_re_inner_aliceVec_bobVec, re_in_symm (S.aliceVec x)]; ring]
      rw [integral_const_mul, ← re_in_mCol (meas_bVec S) (fun y ↦ (S.norm_bobVec y).le) i _,
        re_in_symm]
    simp_rw [hinner_y]
    exact (re_in_mCol (meas_aVec S) (fun x ↦ (S.norm_aliceVec x).le) i (mCol S.bobVec i)).symm
  rw [XORGame.isEpsOptimalQuantum_iff, grothendieckGame_optQuantumBias hn, hbias] at hopt
  have hz_pos : 0 < zConst n := zConst_pos hn; have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hopt hz_pos.le
  have hlhs : (1 - ε) * (1 / ((n : ℝ) * zConst n)) * zConst n = (1 - ε) / (n : ℝ) := by
    field_simp [hn_ne, hz_pos.ne']
  linarith [div_mul_cancel₀ (∑ i : Fin n, (⟪mCol S.aliceVec i, mCol S.bobVec i⟫_ℂ).re) hz_pos.ne']
private lemma int_sub_orth_sq {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι] {u : Sphere n → EucC ι}
    (hu_meas : Measurable u) (hu_norm : ∀ x, ‖u x‖ = 1) (q : Fin n → Sphere n)
    (hq : ∀ i j : Fin n, ⟪(q i : EucR n), (q j : EucR n)⟫_ℝ = if i = j then 1 else 0)
    (c : Fin n → EucC ι) :
    (∫ x : Sphere n, ‖u x - ∑ i : Fin n, (⟪(q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • c i‖ ^ 2
        ∂sigmaMeasure n) = 1 + (1 / (n : ℝ)) * (∑ i : Fin n, ‖c i‖ ^ 2) -
          2 * ∑ i : Fin n, ∑ j : Fin n, (q i : EucR n) j * (⟪mCol u j, c i⟫_ℂ).re := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  let g : Sphere n → EucC ι := fun x ↦ ∑ i : Fin n, (⟪(q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • c i
  have hgsq_pt (x : Sphere n) : ‖g x‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (⟪(q i : EucR n),
      (x : EucR n)⟫_ℝ * ⟪(q j : EucR n), (x : EucR n)⟫_ℝ) * (⟪c i, c j⟫_ℂ).re := by
    rw [← re_in_self (g x), show g x = ∑ i : Fin n, (⟪(q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • c i
        from rfl, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.real_smul, Complex.smul_re,
      smul_eq_mul]
  have hint_gij (i j : Fin n) : Integrable (fun x : Sphere n ↦ (⟪(q i : EucR n), (x : EucR n)⟫_ℝ *
      ⟪(q j : EucR n), (x : EucR n)⟫_ℝ) * (⟪c i, c j⟫_ℂ).re) (sigmaMeasure n) :=
    integrable_continuous_sphere (by fun_prop)
  have hgsq : (∫ x : Sphere n, ‖g x‖ ^ 2 ∂sigmaMeasure n) = (1 / (n : ℝ)) * ∑ i, ‖c i‖ ^ 2 := by
    simp_rw [hgsq_pt]; rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_gij i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ hint_gij i j]
    trans (∑ j : Fin n, (∫ x : Sphere n, ⟪(q i : EucR n), (x : EucR n)⟫_ℝ *
      ⟪(q j : EucR n), (x : EucR n)⟫_ℝ ∂sigmaMeasure n) * (⟪c i, c j⟫_ℂ).re)
    · exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    · simp_rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
        finrank_euclideanSpace_fin, hq]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp only [↓reduceIte, re_in_self]
  have hexp (x : Sphere n) : ‖u x - g x‖ ^ 2 = (1 + ‖g x‖ ^ 2) - 2 * ∑ i : Fin n, ∑ j : Fin n,
      (q i : EucR n) j * ((x : EucR n) j * (⟪u x, c i⟫_ℂ).re) := by
    rw [norm_sub_sq (𝕜 := ℂ), hu_norm x, one_pow]
    have hre : RCLike.re ⟪u x, g x⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n,
        (q i : EucR n) j * ((x : EucR n) j * (⟪u x, c i⟫_ℂ).re) := by
      change (⟪u x, ∑ i : Fin n, (⟪(q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • c i⟫_ℂ).re = _
      rw [inner_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, ← Complex.real_smul, Complex.smul_re, smul_eq_mul, PiLp.inner_apply,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hre]; ring
  have hint_ij (i j : Fin n) : Integrable (fun x : Sphere n ↦ (q i : EucR n) j *
      ((x : EucR n) j * (⟪u x, c i⟫_ℂ).re)) (sigmaMeasure n) := int_bdd (measurable_const.mul
    ((by fun_prop : Measurable fun x : Sphere n ↦ (x : EucR n) j).mul ((Complex.continuous_re.comp
      (continuous_id.inner continuous_const)).measurable.comp hu_meas))) ‖c i‖ fun x ↦ by
    have h1 : |(⟪u x, c i⟫_ℂ).re| ≤ ‖c i‖ := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [hu_norm x]; simp))
    have h2 : |(q i : EucR n) j| * |(x : EucR n) j| ≤ 1 := by
      nlinarith [abs_coord_le (q i) j, abs_coord_le x j,
        abs_nonneg ((q i : EucR n) j), abs_nonneg ((x : EucR n) j)]
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint_g2 : Integrable (fun x : Sphere n ↦ ‖g x‖ ^ 2) (sigmaMeasure n) :=
    integrable_continuous_sphere (by fun_prop)
  have hint12 : Integrable (fun x : Sphere n ↦ 1 + ‖g x‖ ^ 2) (sigmaMeasure n) :=
    (integrable_const (1 : ℝ)).add hint_g2
  change (∫ x : Sphere n, ‖u x - g x‖ ^ 2 ∂sigmaMeasure n) = _; simp_rw [hexp]
  rw [integral_sub hint12 ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hint_ij i j).const_mul 2), integral_add (integrable_const (1 : ℝ)) hint_g2, integral_const,
    probReal_univ, one_smul, hgsq, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, re_in_mCol hu_meas (fun x ↦ (hu_norm x).le) j (c i)]
private lemma int_sub_lin_sq {n : ℕ} {ι : Type*} [Fintype ι] {u : Sphere n → EucC ι}
    (hu_meas : Measurable u) (hu_norm : ∀ x, ‖u x‖ = 1) (L : EucR n →ₗ[ℝ] EucC ι) :
    Integrable (fun x : Sphere n ↦ ‖u x - L (x : EucR n)‖ ^ 2) (sigmaMeasure n) := int_norm_sq
  (hu_meas.sub (L.continuous_of_finiteDimensional.measurable.comp measurable_subtype_coe))
  (1 + ∑ i : Fin n, ‖L (EuclideanSpace.single i 1)‖) fun x ↦ (norm_sub_le _ _).trans <| by
    rw [hu_norm x]; refine add_le_add_right ?_ 1
    conv_lhs => rw [← sum_coord_smul_single (x : EucR n), map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_coord_le x i)
/-- For `n ≥ 1` and any `ε`-optimal quantum strategy `S = (A, B, |ψ⟩)` for `G_n`, there exists a
real-linear map `L : ℝ^n → ℋ_A ⊗ ℋ_B` whose average squared Euclidean distance to Alice's and
Bob's local action vectors is at most `2 ε`. -/
theorem exists_common_linear_map {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n hn).IsEpsOptimalQuantum ε S) :
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (dA × dB),
      (∫ x : Sphere n, (‖S.aliceVec x - L (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ‖S.bobVec x - L (x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ∂sigmaMeasure n) ≤ 2 * ε := by
  let Ta := mCol S.aliceVec; let Tb := mCol S.bobVec
  let c : Fin n → EucC (dA × dB) := fun i ↦ ((n : ℝ) / 2) • (Ta i + Tb i)
  let L : EucR n →ₗ[ℝ] EucC (dA × dB) :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • c i
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_smul, Finset.smul_sum] }
  refine ⟨L, ?_⟩; let q₀ : Fin n → Sphere n := fun i ↦ ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
  have hstd_orth (i j : Fin n) : ⟪(q₀ i : EucR n), (q₀ j : EucR n)⟫_ℝ = if i = j then 1 else 0 := by
    suffices h : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 by
      simpa [q₀, EuclideanSpace.single] using h
    exact if_congr eq_comm rfl rfl
  have hL_eq (x : Sphere n) : L (x : EucR n) =
      ∑ i : Fin n, (⟪(q₀ i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • c i := by
    dsimp [L, q₀]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.inner_single_left]; simp [← Complex.coe_smul]
  rw [integral_add (int_sub_lin_sq (meas_aVec S) S.norm_aliceVec L)
    (int_sub_lin_sq (meas_bVec S) S.norm_bobVec L)]
  simp_rw [hL_eq]; rw [int_sub_orth_sq hn (meas_aVec S) S.norm_aliceVec q₀ hstd_orth c,
    int_sub_orth_sq hn (meas_bVec S) S.norm_bobVec q₀ hstd_orth c]
  have hstd_sum (u : Sphere n → EucC (dA × dB)) (i : Fin n) : (∑ j : Fin n,
      (q₀ i : EucR n) j * (⟪mCol u j, c i⟫_ℂ).re) = (⟪mCol u i, c i⟫_ℂ).re := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [q₀, EuclideanSpace.single, hji.symm])
      (by simp)]; simp [q₀, EuclideanSpace.single]
  simp_rw [hstd_sum]; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Sc := ∑ i : Fin n, ‖c i‖ ^ 2; let ST := ∑ i : Fin n, ‖Ta i + Tb i‖ ^ 2
  have hsum_n : Sc = ((n : ℝ) / 2) ^ 2 * ST := by
    dsimp [Sc, ST, c]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hsum_in : (∑ i : Fin n, (⟪Ta i, c i⟫_ℂ).re) + (∑ i : Fin n, (⟪Tb i, c i⟫_ℂ).re) =
      ((n : ℝ) / 2) * ST := by
    dsimp [ST]; rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl
      fun i _ ↦ ?_; have hre := congrArg Complex.re (inner_add_left (Ta i) (Tb i) (c i)).symm
    rw [Complex.add_re] at hre; rw [hre]; dsimp [c]; rw [← Complex.coe_smul, inner_smul_right,
      ← Complex.real_smul, Complex.smul_re, smul_eq_mul, re_in_self]
  have hsum_par : 4 * (∑ i : Fin n, (⟪Ta i, Tb i⟫_ℂ).re) ≤ ST := by
    dsimp [ST]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := norm_add_sq (𝕜 := ℂ) (Ta i) (Tb i); have h2 := norm_sub_sq (𝕜 := ℂ) (Ta i) (Tb i)
    change 4 * RCLike.re ⟪Ta i, Tb i⟫_ℂ ≤ ‖Ta i + Tb i‖ ^ 2; linarith [sq_nonneg ‖Ta i - Tb i‖]
  have hneps : 1 - ε ≤ (n : ℝ) * ∑ i : Fin n, (⟪Ta i, Tb i⟫_ℂ).re := by
    have hmul := mul_le_mul_of_nonneg_left (eps_opt_re_inner_ge hn hopt) hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
  change (1 + 1 / (n : ℝ) * Sc - 2 * ∑ i, (⟪Ta i, c i⟫_ℂ).re) +
    (1 + 1 / (n : ℝ) * Sc - 2 * ∑ i, (⟪Tb i, c i⟫_ℂ).re) ≤ 2 * ε
  have hcomb : (1 + 1 / (n : ℝ) * Sc - 2 * ∑ i, (⟪Ta i, c i⟫_ℂ).re) +
      (1 + 1 / (n : ℝ) * Sc - 2 * ∑ i, (⟪Tb i, c i⟫_ℂ).re) = 2 - ((n : ℝ) / 2) * ST := by
    rw [show (1 + 1 / (n : ℝ) * Sc - 2 * ∑ i, (⟪Ta i, c i⟫_ℂ).re) + (1 + 1 / (n : ℝ) * Sc -
        2 * ∑ i, (⟪Tb i, c i⟫_ℂ).re) = 2 + (2 / (n : ℝ)) * Sc - 2 * ((∑ i, (⟪Ta i, c i⟫_ℂ).re) +
        ∑ i, (⟪Tb i, c i⟫_ℂ).re) by ring, hsum_n, hsum_in]
    field_simp [hn_pos.ne']; ring
  rw [hcomb]; nlinarith
end CommonLinearMap

/-! ### 3. Orthonormal-Basis Linear Extensions and Approximation Error (Lemma 5.3) -/
section LinearExtensions
variable {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
/-- Linear extension `Ã_Q(x) = ∑_i ⟨q_i, x⟩ A(q_i)` of Alice's observables along `Q ∈ O(n)`. -/
noncomputable def linExtA (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix dA dA ℂ :=
  ∑ i : Fin n, (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ) • S.A (orthBasisVec Q i)
theorem linExtA_def (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : linExtA S Q x =
      ∑ i : Fin n, (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ) •
        S.A (orthBasisVec Q i) := rfl
/-- Linear extension `B̃_Q(y) = ∑_{i=1}^n ⟨q_i, y⟩ B(q_i)` of Bob's observables along `Q ∈ O(n)`. -/
noncomputable def linExtB (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : Matrix dB dB ℂ :=
  ∑ i : Fin n, (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)), y⟫_ℝ : ℂ) • S.B (orthBasisVec Q i)
theorem linExtB_def (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : linExtB S Q y =
      ∑ i : Fin n, (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)), y⟫_ℝ : ℂ) •
        S.B (orthBasisVec Q i) := rfl
@[grind =] theorem linExtA_orthBasisVec (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    linExtA S Q (orthBasisVec Q j : EuclideanSpace ℝ (Fin n)) = S.A (orthBasisVec Q j) := by
  rw [linExtA, Finset.sum_eq_single j (fun i _ hij ↦ by rw [orthBasisVec_inner]; simp [hij])
    (by simp), orthBasisVec_inner]; simp
@[grind =] theorem linExtB_orthBasisVec (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (Q : orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    linExtB S Q (orthBasisVec Q j : EuclideanSpace ℝ (Fin n)) = S.B (orthBasisVec Q j) := by
  rw [linExtB, Finset.sum_eq_single j (fun i _ hij ↦ by rw [orthBasisVec_inner]; simp [hij])
    (by simp), orthBasisVec_inner]; simp
private lemma haar_mCol {ι : Type*} [Fintype ι] {u : Sphere n → EucC ι} (hu_meas : Measurable u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (i j : Fin n) : Integrable (fun Q : OrthG n ↦
      (orthBasisVec Q i : EucR n) j * (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re) (haarOrth n) ∧
    (∫ Q : OrthG n, (orthBasisVec Q i : EucR n) j *
        (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re ∂haarOrth n) = ‖mCol u j‖ ^ 2 := by
  let f : Sphere n → ℝ := fun y ↦ (y : EucR n) j * (⟪u y, mCol u j⟫_ℂ).re
  have hf_int : Integrable f (sigmaMeasure n) := int_bdd ((by fun_prop : Measurable fun y :
      Sphere n ↦ (y : EucR n) j).mul ((Complex.continuous_re.comp
      (continuous_id.inner continuous_const)).measurable.comp hu_meas)) ‖mCol u j‖ fun y ↦ by
    have h1 : |(⟪u y, mCol u j⟫_ℂ).re| ≤ ‖mCol u j‖ := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [hu_norm]; simp))
    rw [abs_mul]; exact (mul_le_mul (abs_coord_le y j) h1 (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  obtain ⟨hint, hval⟩ := int_map_eq (measurable_orthBasisVec i) (haarProb_map_orthBasisVec i) hf_int
  have hcongr : (fun Q : OrthG n ↦ f (orthBasisVec Q i)) = fun Q ↦
      (orthBasisVec Q i : EucR n) j * (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re :=
    funext fun _ ↦ by dsimp [f]; rw [re_in_symm]
  rw [hcongr] at hint hval; refine ⟨hint, hval.trans ?_⟩
  rw [← re_in_mCol hu_meas (fun x ↦ (hu_norm x).le) j (mCol u j), re_in_self]
private noncomputable def linExtVec {ι : Type*} (u : Sphere n → EucC ι) (Q : OrthG n)
    (x : EucR n) : EucC ι :=
  ∑ i : Fin n, (⟪(orthBasisVec Q i : EucR n), x⟫_ℝ : ℂ) • u (orthBasisVec Q i)
private lemma haar_linExt_eq (hn : 1 ≤ n) {ι : Type*} [Fintype ι] {u : Sphere n → EucC ι}
    (hu_meas : Measurable u) (hu_norm : ∀ x, ‖u x‖ = 1) : (∀ Q : OrthG n, Integrable
      (fun x : Sphere n ↦ ‖u x - linExtVec u Q (x : EucR n)‖ ^ 2) (sigmaMeasure n)) ∧
    Integrable (fun Q : OrthG n ↦ ∫ x : Sphere n, ‖u x - linExtVec u Q (x : EucR n)‖ ^ 2
        ∂sigmaMeasure n) (haarOrth n) ∧ (∫ Q : OrthG n, (∫ x : Sphere n,
        ‖u x - linExtVec u Q (x : EucR n)‖ ^ 2 ∂sigmaMeasure n) ∂haarOrth n) =
      2 - 2 * (n : ℝ) * ∑ j : Fin n, ‖mCol u j‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_x (Q : OrthG n) : Integrable (fun x : Sphere n ↦
      ‖u x - linExtVec u Q (x : EucR n)‖ ^ 2) (sigmaMeasure n) :=
    int_norm_sq (hu_meas.sub (by simp_rw [linExtVec]; fun_prop)) (1 + (n : ℝ)) fun x ↦ by
      have h1 (i : Fin n) : ‖(⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) •
          u (orthBasisVec Q i)‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
        exact abs_inner_coe_sphere_le_one (orthBasisVec Q i) x
      have hle : ‖linExtVec u Q (x : EucR n)‖ ≤ (n : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by simp))
      linarith [hle, norm_sub_le (u x) (linExtVec u Q (x : EucR n)), hu_norm x]
  have hQ (Q : OrthG n) : (∫ x : Sphere n, ‖u x - linExtVec u Q (x : EucR n)‖ ^ 2 ∂sigmaMeasure n) =
      2 - 2 * ∑ i : Fin n, ∑ j : Fin n,
        (orthBasisVec Q i : EucR n) j * (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re := by
    simp_rw [linExtVec]; rw [int_sub_orth_sq hn hu_meas hu_norm (orthBasisVec Q)
      (orthBasisVec_inner Q)]; simp_rw [hu_norm, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_mul_cancel hn_ne]; ring
  have hh := fun i j ↦ haar_mCol hu_meas hu_norm i j
  have hint_sum : Integrable (fun Q : OrthG n ↦ ∑ i : Fin n, ∑ j : Fin n,
      (orthBasisVec Q i : EucR n) j * (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re) (haarOrth n) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hh i j).1
  refine ⟨hint_x, ((integrable_const 2).sub (hint_sum.const_mul 2)).congr
    (ae_of_all _ fun Q ↦ (hQ Q).symm), ?_⟩
  simp_rw [hQ]; rw [integral_sub (integrable_const 2) (hint_sum.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hh i j).1]
  have hval : (∑ i : Fin n, ∫ Q : OrthG n, ∑ j : Fin n, (orthBasisVec Q i : EucR n) j *
      (⟪mCol u j, u (orthBasisVec Q i)⟫_ℂ).re ∂haarOrth n) =
      (n : ℝ) * ∑ j : Fin n, ‖mCol u j‖ ^ 2 := by
    trans (∑ _i : Fin n, ∑ j : Fin n, ‖mCol u j‖ ^ 2)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum _ fun j _ ↦ (hh i j).1]
      exact Finset.sum_congr rfl fun j _ ↦ (hh i j).2
    · simp
  rw [hval, mul_assoc]
/-- Averaged over `Q ∈ O(n)` and `x ∼ σ_n`, the orthonormal-basis linear extensions `linExtA S Q`
and `linExtB S Q` of an `ε`-optimal quantum strategy `S` approximate `S.A` and `S.B` in the
reduced-state seminorms within `4 ε`. -/
theorem linExt_approx_error (hn : 1 ≤ n) {ε : ℝ} {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n hn).IsEpsOptimalQuantum ε S) :
    (∫ Q : orthogonalGroup (Fin n) ℝ, (∫ x : Sphere n, (stateSeminormSq (reducedStateA S.ψ)
        (S.A x - linExtA S Q (x : EuclideanSpace ℝ (Fin n))) + stateSeminormSq (reducedStateB S.ψ)
        (S.B x - linExtB S Q (x : EuclideanSpace ℝ (Fin n)))) ∂sigmaMeasure n)
      ∂TauCeti.haarProb (orthogonalGroup (Fin n) ℝ)) ≤ 4 * ε := by
  have ha := haar_linExt_eq hn (meas_aVec S) S.norm_aliceVec
  have hb := haar_linExt_eq hn (meas_bVec S) S.norm_bobVec
  have hQ_eq (Q : OrthG n) : (∫ x : Sphere n, (stateSeminormSq (reducedStateA S.ψ)
      (S.A x - linExtA S Q (x : EucR n)) + stateSeminormSq (reducedStateB S.ψ)
      (S.B x - linExtB S Q (x : EucR n))) ∂sigmaMeasure n) = (∫ x : Sphere n,
      ‖S.aliceVec x - linExtVec S.aliceVec Q (x : EucR n)‖ ^ 2 ∂sigmaMeasure n) +
      (∫ x : Sphere n, ‖S.bobVec x - linExtVec S.bobVec Q (x : EucR n)‖ ^ 2 ∂sigmaMeasure n) := by
    simp_rw [show ∀ x : Sphere n, stateSeminormSq (reducedStateA S.ψ)
        (S.A x - linExtA S Q (x : EucR n)) =
        ‖S.aliceVec x - linExtVec S.aliceVec Q (x : EucR n)‖ ^ 2 from fun x ↦ by
      rw [stateSeminormSq_reducedStateA]; congr 2; rw [linExtVec, linExtA, sub_kron,
        show (∑ i : Fin n, (⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) •
          S.A (orthBasisVec Q i)) ⊗ₖ (1 : Matrix dB dB ℂ) = ∑ i : Fin n, (⟪(orthBasisVec Q i :
          EucR n), (x : EucR n)⟫_ℝ : ℂ) • (S.A (orthBasisVec Q i) ⊗ₖ 1) from by
          ext; simp [Matrix.sum_apply, Finset.sum_mul, mul_assoc]]
      simp_rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, eLin_smul]
      simp_rw [← S.aliceVec_def],
      show ∀ x : Sphere n, stateSeminormSq (reducedStateB S.ψ) (S.B x - linExtB S Q (x : EucR n)) =
        ‖S.bobVec x - linExtVec S.bobVec Q (x : EucR n)‖ ^ 2 from fun x ↦ by
      rw [stateSeminormSq_reducedStateB]; congr 2; rw [linExtVec, linExtB, kron_sub,
        show (1 : Matrix dA dA ℂ) ⊗ₖ (∑ i : Fin n, (⟪(orthBasisVec Q i : EucR n),
          (x : EucR n)⟫_ℝ : ℂ) • S.B (orthBasisVec Q i)) = ∑ i : Fin n, (⟪(orthBasisVec Q i :
          EucR n), (x : EucR n)⟫_ℝ : ℂ) • ((1 : Matrix dA dA ℂ) ⊗ₖ S.B (orthBasisVec Q i)) from by
          ext; simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]]
      simp_rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, eLin_smul]
      simp_rw [← S.bobVec_def]]; exact integral_add (ha.1 Q) (hb.1 Q)
  simp_rw [hQ_eq]; rw [integral_add ha.2.1 hb.2.1, ha.2.2, hb.2.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneps : 1 - ε ≤ (n : ℝ) * ∑ j : Fin n, (⟪mCol S.aliceVec j, mCol S.bobVec j⟫_ℂ).re := by
    have hmul := mul_le_mul_of_nonneg_left (eps_opt_re_inner_ge hn hopt) hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
  have hsq_ge : 2 * (∑ j : Fin n, (⟪mCol S.aliceVec j, mCol S.bobVec j⟫_ℂ).re) ≤
      (∑ j : Fin n, ‖mCol S.aliceVec j‖ ^ 2) + ∑ j : Fin n, ‖mCol S.bobVec j‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 := norm_sub_sq (𝕜 := ℂ) (mCol S.aliceVec j) (mCol S.bobVec j)
    change 2 * RCLike.re ⟪mCol S.aliceVec j, mCol S.bobVec j⟫_ℂ ≤ _
    linarith [sq_nonneg ‖mCol S.aliceVec j - mCol S.bobVec j‖]
  nlinarith
end LinearExtensions

/-! ### 4. Averaged Consistency and Anticommutation Bounds (Lemma 5.4) -/
section AverageCliffordRelations
/-- The anticommutator `{M, N} = M N + N M` of two square matrices. -/
def anticomm {d α : Type*} [Fintype d] [Mul α] [AddCommMonoid α] (M N : Matrix d d α) :
    Matrix d d α := M * N + N * M
theorem anticomm_def {d α : Type*} [Fintype d] [Mul α] [AddCommMonoid α] (M N : Matrix d d α) :
    anticomm M N = M * N + N * M := rfl
theorem anticomm_comm {d α : Type*} [Fintype d] [Mul α] [AddCommMonoid α] (M N : Matrix d d α) :
    anticomm M N = anticomm N M := add_comm (M * N) (N * M)
variable {n : ℕ} {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
private noncomputable abbrev halfSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
private lemma int_cons_sq (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) :
    Integrable (fun x : Sphere n ↦ ‖toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2) (sigmaMeasure n) :=
  (show (fun x : Sphere n ↦ ‖toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2) = fun x : Sphere n ↦
      ‖S.aliceVec x - S.bobVec x‖ ^ 2 from funext fun _ ↦ by
    rw [map_sub, LinearMap.sub_apply, ← S.aliceVec_def, ← S.bobVec_def]) ▸
    int_norm_sq ((meas_aVec S).sub (meas_bVec S)) 2 fun x ↦
      (norm_sub_le _ _).trans (by rw [S.norm_aliceVec, S.norm_bobVec]; norm_num)
/-- Averaged consistency bound: for `n ≥ 1` and any `ε`-optimal quantum
strategy `S` for `G_n`, `𝔼_{x ∼ σ_n} ‖(A(x) ⊗ I - I ⊗ B(x)) |ψ⟩‖^2 ≤ 4 ε`. -/
theorem average_consistency_bound (hn : 1 ≤ n) {ε : ℝ}
    {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n hn).IsEpsOptimalQuantum ε S) : (∫ x : Sphere n, ‖toEuclideanLin
      (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) - (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2 ∂sigmaMeasure n) ≤
      4 * ε := by
  obtain ⟨L, hL⟩ := exists_common_linear_map hn hopt
  have hintL := (int_sub_lin_sq (meas_aVec S) S.norm_aliceVec L).add
    (int_sub_lin_sq (meas_bVec S) S.norm_bobVec L)
  have hpt (x : Sphere n) : ‖toEuclideanLin (S.A x ⊗ₖ (1 : Matrix dB dB ℂ) -
      (1 : Matrix dA dA ℂ) ⊗ₖ S.B x) S.ψ‖ ^ 2 ≤
      2 * (‖S.aliceVec x - L (x : EucR n)‖ ^ 2 + ‖S.bobVec x - L (x : EucR n)‖ ^ 2) := by
    rw [map_sub, LinearMap.sub_apply, ← S.aliceVec_def, ← S.bobVec_def]
    let u := S.aliceVec x - L (x : EucR n); let v := S.bobVec x - L (x : EucR n)
    rw [show S.aliceVec x - S.bobVec x = u - v by dsimp [u, v]; abel]
    linarith [norm_sub_sq (𝕜 := ℂ) u v, norm_add_sq (𝕜 := ℂ) u v, sq_nonneg ‖u + v‖]
  refine (integral_mono (int_cons_sq S) (hintL.const_mul 2) hpt).trans ?_
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring)
private noncomputable def diagErrA (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (p : OrthoPair n) : Matrix dA dA ℂ :=
  S.A (orthoPairDiagSum p) - halfSqrt2 • (S.A p.1.1 + S.A p.1.2)
private noncomputable def diagErrB (S : QuantumStrategy (Sphere n) (Sphere n) dA dB)
    (p : OrthoPair n) : Matrix dB dB ℂ :=
  S.B (orthoPairDiagSum p) - halfSqrt2 • (S.B p.1.1 + S.B p.1.2)
private lemma diag_lin_vec_eq (S : QuantumStrategy (Sphere n) (Sphere n) dA dB) (p : OrthoPair n) :
    stateSeminormSq (reducedStateA S.ψ) (diagErrA S p) =
      ‖S.aliceVec (orthoPairDiagSum p) - halfSqrt2 • (S.aliceVec p.1.1 + S.aliceVec p.1.2)‖ ^ 2 ∧
    stateSeminormSq (reducedStateB S.ψ) (diagErrB S p) =
      ‖S.bobVec (orthoPairDiagSum p) - halfSqrt2 • (S.bobVec p.1.1 + S.bobVec p.1.2)‖ ^ 2 :=
  ⟨by rw [stateSeminormSq_reducedStateA, diagErrA]; congr 2; rw [sub_kron, smul_kronecker,
      add_kronecker, map_sub, LinearMap.sub_apply, eLin_smul, map_add, LinearMap.add_apply,
      ← S.aliceVec_def, ← S.aliceVec_def, ← S.aliceVec_def],
   by rw [stateSeminormSq_reducedStateB, diagErrB]; congr 2; rw [kron_sub, kronecker_smul,
      kronecker_add, map_sub, LinearMap.sub_apply, eLin_smul, map_add, LinearMap.add_apply,
      ← S.bobVec_def, ← S.bobVec_def, ← S.bobVec_def]⟩
private lemma diag_lin_int_and_bound (hn : 2 ≤ n) {ε : ℝ}
    {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n (by omega)).IsEpsOptimalQuantum ε S) :
    Integrable (fun p : OrthoPair n ↦ stateSeminormSq (reducedStateA S.ψ) (diagErrA S p) +
        stateSeminormSq (reducedStateB S.ψ) (diagErrB S p)) (orthoPairMeasure n hn) ∧
    (∫ p : OrthoPair n, (stateSeminormSq (reducedStateA S.ψ) (diagErrA S p) +
        stateSeminormSq (reducedStateB S.ψ) (diagErrB S p)) ∂orthoPairMeasure n hn) ≤ 12 * ε := by
  obtain ⟨L, hL⟩ := exists_common_linear_map (by omega) hopt; let μ := orthoPairMeasure n hn
  let g : Sphere n → ℝ := fun u ↦ ‖S.aliceVec u - L u‖ ^ 2 + ‖S.bobVec u - L u‖ ^ 2
  have hint_g : Integrable g (sigmaMeasure n) :=
    (int_sub_lin_sq (meas_aVec S) S.norm_aliceVec L).add
      (int_sub_lin_sq (meas_bVec S) S.norm_bobVec L)
  have hvec3 (u v w : EucC (dA × dB)) :
      ‖u - halfSqrt2 • (v + w)‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + (3 / 2) * ‖v‖ ^ 2 + (3 / 2) * ‖w‖ ^ 2 := by
    let v' := -(halfSqrt2 • v); let w' := -(halfSqrt2 • w)
    have htri : ‖u + v' + w'‖ ≤ ‖u‖ + ‖v'‖ + ‖w'‖ := by
      linarith [norm_add_le (u + v') w', norm_add_le u v']
    have hscale (q : EucC (dA × dB)) : ‖-(halfSqrt2 • q)‖ ^ 2 = (1 / 2) * ‖q‖ ^ 2 := by
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [show u - halfSqrt2 • (v + w) = u + v' + w' by dsimp [v', w']; rw [smul_add]; abel]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u‖ - ‖v'‖),
      sq_nonneg (‖u‖ - ‖w'‖), sq_nonneg (‖v'‖ - ‖w'‖), hscale v, hscale w]
  have hpt (p : OrthoPair n) : stateSeminormSq (reducedStateA S.ψ) (diagErrA S p) +
      stateSeminormSq (reducedStateB S.ψ) (diagErrB S p) ≤
        3 * g (orthoPairDiagSum p) + (3 / 2) * g p.1.1 + (3 / 2) * g p.1.2 := by
    have hLz : L (orthoPairDiagSum p : EucR n) = halfSqrt2 • (L p.1.1 + L p.1.2) := by
      rw [coe_orthoPairDiagSum, map_smul, map_add, Complex.coe_smul]
    have hshift (u : Sphere n → EucC (dA × dB)) : u (orthoPairDiagSum p) - halfSqrt2 • (u p.1.1 +
        u p.1.2) = (u (orthoPairDiagSum p) - L (orthoPairDiagSum p : EucR n)) -
          halfSqrt2 • ((u p.1.1 - L p.1.1) + (u p.1.2 - L p.1.2)) := by rw [hLz]; module
    rw [(diag_lin_vec_eq S p).1, (diag_lin_vec_eq S p).2, hshift S.aliceVec, hshift S.bobVec]
    dsimp only [g]; linarith [hvec3 (S.aliceVec (orthoPairDiagSum p) - L (orthoPairDiagSum p :
      EucR n)) (S.aliceVec p.1.1 - L p.1.1) (S.aliceVec p.1.2 - L p.1.2), hvec3 (S.bobVec
      (orthoPairDiagSum p) - L (orthoPairDiagSum p : EucR n)) (S.bobVec p.1.1 - L p.1.1)
      (S.bobVec p.1.2 - L p.1.2)]
  have hm1 : Measurable (fun p : OrthoPair n ↦ p.1.1) := by fun_prop
  have hm2 : Measurable (fun p : OrthoPair n ↦ p.1.2) := by fun_prop
  have hz := int_map_eq measurable_orthoPairDiagSum (orthoPairMeasure_map_diagSum hn) hint_g
  have hx := int_map_eq hm1 (orthoPairMeasure_map_fst hn) hint_g
  have hy := int_map_eq hm2 (orthoPairMeasure_map_snd hn) hint_g
  have hzx : Integrable (fun p : OrthoPair n ↦ 3 * g (orthoPairDiagSum p) + (3 / 2) * g p.1.1) μ :=
    (hz.1.const_mul 3).add (hx.1.const_mul (3 / 2))
  have hzxy : Integrable (fun p : OrthoPair n ↦ 3 * g (orthoPairDiagSum p) + (3 / 2) * g p.1.1 +
      (3 / 2) * g p.1.2) μ := hzx.add (hy.1.const_mul (3 / 2))
  have hmu {u : Sphere n → EucC (dA × dB)} (hu : Measurable u) : Measurable (fun p : OrthoPair n ↦
      ‖u (orthoPairDiagSum p) - halfSqrt2 • (u p.1.1 + u p.1.2)‖ ^ 2) :=
    (continuous_norm.measurable.comp ((hu.comp measurable_orthoPairDiagSum).sub
      (((hu.comp hm1).add (hu.comp hm2)).const_smul halfSqrt2))).pow_const 2
  have hmeas_lhs : Measurable (fun p : OrthoPair n ↦ stateSeminormSq (reducedStateA S.ψ)
      (diagErrA S p) + stateSeminormSq (reducedStateB S.ψ) (diagErrB S p)) :=
    (funext fun p ↦ by rw [(diag_lin_vec_eq S p).1, (diag_lin_vec_eq S p).2] :
      (fun p : OrthoPair n ↦ stateSeminormSq (reducedStateA S.ψ) (diagErrA S p) +
        stateSeminormSq (reducedStateB S.ψ) (diagErrB S p)) = fun p ↦ ‖S.aliceVec
          (orthoPairDiagSum p) - halfSqrt2 • (S.aliceVec p.1.1 + S.aliceVec p.1.2)‖ ^ 2 +
          ‖S.bobVec (orthoPairDiagSum p) - halfSqrt2 • (S.bobVec p.1.1 + S.bobVec p.1.2)‖ ^ 2) ▸
      (hmu (meas_aVec S)).add (hmu (meas_bVec S))
  have hint_lhs := hzxy.mono' hmeas_lhs.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (stateSeminormSq_nonneg
      (posSemidef_reducedStateA S.ψ) _) (stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _))]
    exact hpt p)
  have hrhs_eq : (∫ p : OrthoPair n, (3 * g (orthoPairDiagSum p) + (3 / 2) * g p.1.1 +
      (3 / 2) * g p.1.2) ∂μ) = 6 * ∫ u : Sphere n, g u ∂sigmaMeasure n := by
    rw [integral_add hzx (hy.1.const_mul (3 / 2)), integral_add (hz.1.const_mul 3)
      (hx.1.const_mul (3 / 2)), integral_const_mul, integral_const_mul, integral_const_mul,
      hz.2, hx.2, hy.2]; ring
  exact ⟨hint_lhs, (integral_mono hint_lhs hzxy hpt).trans
    (hrhs_eq.trans_le ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring)))⟩
/-- Approximate diagonal linearity bound: for `n ≥ 2` and any
`ε`-optimal quantum strategy `S` for `G_n`, averaging over `(x, y) ∼ orthoPairMeasure n hn` with
`z = (x + y) / √2` gives
`𝔼_{x ⊥ y} (‖A(z) - (A(x) + A(y))/√2‖_{ρ_A}^2 + ‖B(z) - (B(x) + B(y))/√2‖_{ρ_B}^2) ≤ 12 ε`. -/
theorem approx_linearity_bound (hn : 2 ≤ n) {ε : ℝ}
    {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n (by omega)).IsEpsOptimalQuantum ε S) :
    (∫ p : OrthoPair n, (stateSeminormSq (reducedStateA S.ψ)
        (S.A (orthoPairDiagSum p) - ((1 / Real.sqrt 2 : ℝ) : ℂ) • (S.A p.1.1 + S.A p.1.2)) +
      stateSeminormSq (reducedStateB S.ψ)
        (S.B (orthoPairDiagSum p) - ((1 / Real.sqrt 2 : ℝ) : ℂ) • (S.B p.1.1 + S.B p.1.2)))
      ∂orthoPairMeasure n hn) ≤ 12 * ε := (diag_lin_int_and_bound hn hopt).2
private lemma norm_eLin_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hH : M.IsHermitian) (hsq : M * M = 1) (v : EucC ι) : ‖toEuclideanLin M v‖ = ‖v‖ := by
  have hmul : toEuclideanLin M (toEuclideanLin M v) = v := by
    ext; simp [toLpLin_apply, mulVec_mulVec, hsq]
  have hinner := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) M)
    (toEuclideanLin M v) v
  rw [Matrix.adjoint_toEuclideanCLM, hH.eq, toEuclideanCLM_apply, toEuclideanCLM_apply,
    hmul] at hinner
  have hle1 : ‖toEuclideanLin M v‖ ^ 2 = ‖v‖ ^ 2 := by rw [← re_in_self, ← re_in_self, hinner]
  nlinarith [norm_nonneg (toEuclideanLin M v), norm_nonneg v]
private lemma sq_sum5_cs (a b c d e : ℝ) :
    (2 * Real.sqrt 2 * a + 2 * b + 2 * c + 2 * d + 2 * e) ^ 2 ≤
      24 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [sq_nonneg (2 * a - 2 * Real.sqrt 2 * b), sq_nonneg (2 * a - 2 * Real.sqrt 2 * c),
    sq_nonneg (2 * a - 2 * Real.sqrt 2 * d), sq_nonneg (2 * a - 2 * Real.sqrt 2 * e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]
private lemma meas_anticomm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {f g : Ω → Matrix ι ι ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ anticomm (f ω) (g ω)) := Measurable.of_eval fun _ ↦
  Measurable.of_eval fun _ ↦ (hf.mul hg).eval_matrix.add (hg.mul hf).eval_matrix
private lemma ac_pt_sq_le {d : Type*} [Fintype d] {α β dx dy dz : ℝ}
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) {T : Matrix d d ℂ}
    (hT : stateSeminorm ρ T ≤ 2 * Real.sqrt 2 * α + 2 * β + 2 * dx + 2 * dy + 2 * dz) :
    stateSeminormSq ρ T ≤ 24 * (α ^ 2 + β ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2) := by
  rw [← stateSeminorm_sq hρ]; exact (pow_le_pow_left₀ (stateSeminorm_nonneg _ _) hT 2).trans
    (sq_sum5_cs _ _ _ _ _)
/-- Averaged anticommutation bound: for `n ≥ 2` and any
`ε`-optimal quantum strategy `S` for `G_n`, averaging over `(x, y) ∼ orthoPairMeasure n hn` gives
`𝔼_{x ⊥ y} (‖{A(x), A(y)}‖_{ρ_A}^2 + ‖{B(x), B(y)}‖_{ρ_B}^2) ≤ 1152 ε`. -/
theorem average_anticommutation_bound (hn : 2 ≤ n) {ε : ℝ}
    {S : QuantumStrategy (Sphere n) (Sphere n) dA dB}
    (hopt : (grothendieckGame n (by omega)).IsEpsOptimalQuantum ε S) :
    (∫ p : OrthoPair n, (stateSeminormSq (reducedStateA S.ψ) (anticomm (S.A p.1.1) (S.A p.1.2)) +
        stateSeminormSq (reducedStateB S.ψ) (anticomm (S.B p.1.1) (S.B p.1.2)))
      ∂orthoPairMeasure n hn) ≤ 1152 * ε := by
  let μ := orthoPairMeasure n hn; let IA : Matrix dA dA ℂ := 1; let IB : Matrix dB dB ℂ := 1
  let ev (M : Matrix (dA × dB) (dA × dB) ℂ) : ℝ := ‖toEuclideanLin M S.ψ‖
  let D (u : Sphere n) : Matrix (dA × dB) (dA × dB) ℂ := S.A u ⊗ₖ IB - IA ⊗ₖ S.B u
  let δ : Sphere n → ℝ := fun u ↦ ev (D u)
  let α : OrthoPair n → ℝ := fun p ↦ stateSeminorm (reducedStateA S.ψ) (diagErrA S p)
  let β : OrthoPair n → ℝ := fun p ↦ stateSeminorm (reducedStateB S.ψ) (diagErrB S p)
  have hunitA (u : Sphere n) (v : EucC (dA × dB)) : ‖toEuclideanLin (S.A u ⊗ₖ IB) v‖ = ‖v‖ :=
    norm_eLin_inv (by simp [IB, IsHermitian, conjTranspose_kronecker, (S.isHermitian_A u).eq])
      (by simp [IB, ← mul_kronecker_mul, S.sq_A u]) v
  have hunitB (u : Sphere n) (v : EucC (dA × dB)) : ‖toEuclideanLin (IA ⊗ₖ S.B u) v‖ = ‖v‖ :=
    norm_eLin_inv (by simp [IA, IsHermitian, conjTranspose_kronecker, (S.isHermitian_B u).eq])
      (by simp [IA, ← mul_kronecker_mul, S.sq_B u]) v
  have hev_add (M N) : ev (M + N) ≤ ev M + ev N := by simpa [ev, map_add] using norm_add_le _ _
  have hev_sub (M N) : ev (M - N) ≤ ev M + ev N := by simpa [ev, map_sub] using norm_sub_le _ _
  have hev_A (u : Sphere n) (M) : ev ((S.A u ⊗ₖ IB) * M) = ev M := by
    dsimp [ev]; rw [eLin_mul, hunitA]
  have hev_B (u : Sphere n) (M) : ev ((IA ⊗ₖ S.B u) * M) = ev M := by
    dsimp [ev]; rw [eLin_mul, hunitB]
  have hac_pt (p : OrthoPair n) : stateSeminormSq (reducedStateA S.ψ)
      (anticomm (S.A p.1.1) (S.A p.1.2)) + stateSeminormSq (reducedStateB S.ψ)
      (anticomm (S.B p.1.1) (S.B p.1.2)) ≤ 48 * ((α p ^ 2 + β p ^ 2) + δ p.1.1 ^ 2 +
      δ p.1.2 ^ 2 + δ (orthoPairDiagSum p) ^ 2) := by
    let x := p.1.1; let y := p.1.2; let z := orthoPairDiagSum p
    let SA := halfSqrt2 • (S.A x + S.A y); let SB := halfSqrt2 • (S.B x + S.B y)
    let Mxy := S.A x ⊗ₖ S.B y + S.A y ⊗ₖ S.B x
    have hsqA_kron (u : Sphere n) : (S.A u ⊗ₖ IB) * D u = 1 - S.A u ⊗ₖ S.B u := by
      dsimp only [D, IA, IB]; simp only [Matrix.mul_sub, ← mul_kronecker_mul, S.sq_A u,
        Matrix.mul_one, Matrix.one_mul, one_kronecker_one]
    have hac3 : ev (SA ⊗ₖ SB - 1) ≤ Real.sqrt 2 * α p + β p + δ z := by
      have hid3 : SA ⊗ₖ SB - (1 : Matrix (dA × dB) (dA × dB) ℂ) = ((IA ⊗ₖ SB) * ((SA - S.A z) ⊗ₖ
          IB) + (S.A z ⊗ₖ IB) * (IA ⊗ₖ (SB - S.B z))) - (S.A z ⊗ₖ IB) * D z := by
        rw [hsqA_kron z, ← mul_kronecker_mul, ← mul_kronecker_mul]; dsimp only [IA, IB]
        simp only [Matrix.one_mul, Matrix.mul_one, sub_kron, kron_sub]; abel
      have ht1 : ev ((IA ⊗ₖ SB) * ((SA - S.A z) ⊗ₖ IB)) ≤ Real.sqrt 2 * α p := by
        let w := toEuclideanLin ((SA - S.A z) ⊗ₖ IB) S.ψ
        have hw : ‖w‖ = α p := by
          dsimp [w, α, diagErrA, SA, x, y, z, IB]
          rw [← stateSeminorm_reducedStateA, ← stateSeminorm_neg, neg_sub]
        dsimp [ev]; rw [eLin_mul]; change ‖toEuclideanLin (IA ⊗ₖ SB) w‖ ≤ _
        rw [show IA ⊗ₖ SB = halfSqrt2 • (IA ⊗ₖ S.B x + IA ⊗ₖ S.B y) by
            dsimp [SB]; rw [kronecker_smul, kronecker_add], eLin_smul, map_add,
          LinearMap.add_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htri : ‖toEuclideanLin (IA ⊗ₖ S.B x) w + toEuclideanLin (IA ⊗ₖ S.B y) w‖ ≤ 2 * α p :=
          (norm_add_le _ _).trans_eq (by rw [hunitB x w, hunitB y w, hw]; ring)
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / Real.sqrt 2)
        nlinarith [show (1 / Real.sqrt 2) * (2 * α p) = Real.sqrt 2 * α p by
          have hs0 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]]
      have ht2 : ev ((S.A z ⊗ₖ IB) * (IA ⊗ₖ (SB - S.B z))) = β p := by
        rw [hev_A z]; dsimp [ev, β, diagErrB, SB, x, y, z, IA]
        rw [← stateSeminorm_reducedStateB, ← stateSeminorm_neg, neg_sub]
      rw [hid3]; linarith [hev_sub ((IA ⊗ₖ SB) * ((SA - S.A z) ⊗ₖ IB) + (S.A z ⊗ₖ IB) *
        (IA ⊗ₖ (SB - S.B z))) ((S.A z ⊗ₖ IB) * D z), hev_add ((IA ⊗ₖ SB) * ((SA - S.A z) ⊗ₖ IB))
        ((S.A z ⊗ₖ IB) * (IA ⊗ₖ (SB - S.B z))), hev_A z (D z)]
    have hac2 : ev Mxy ≤ 2 * Real.sqrt 2 * α p + 2 * β p + δ x + δ y + 2 * δ z := by
      have hid2 : Mxy = (2 : ℂ) • (SA ⊗ₖ SB - 1) + (S.A x ⊗ₖ IB) * D x + (S.A y ⊗ₖ IB) * D y := by
        have h2c : (2 : ℂ) * halfSqrt2 * halfSqrt2 = 1 := by
          dsimp [halfSqrt2]; push_cast; have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs0]; exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
        have h2SA : (2 : ℂ) • (SA ⊗ₖ SB) = S.A x ⊗ₖ S.B x + S.A x ⊗ₖ S.B y + S.A y ⊗ₖ S.B x +
            S.A y ⊗ₖ S.B y := by dsimp only [SA, SB]; rw [smul_kronecker, kronecker_smul, smul_smul,
              smul_smul, h2c, one_smul, add_kronecker, kronecker_add, kronecker_add]; abel
        dsimp [Mxy]; rw [smul_sub, h2SA, two_smul ℂ (1 : Matrix (dA × dB) (dA × dB) ℂ),
          hsqA_kron x, hsqA_kron y]; abel
      rw [hid2]; linarith [hev_add ((2 : ℂ) • (SA ⊗ₖ SB - 1) + (S.A x ⊗ₖ IB) * D x)
        ((S.A y ⊗ₖ IB) * D y), hev_add ((2 : ℂ) • (SA ⊗ₖ SB - 1)) ((S.A x ⊗ₖ IB) * D x),
        hev_A x (D x), hev_A y (D y), show ev ((2 : ℂ) • (SA ⊗ₖ SB - 1)) = 2 * ev (SA ⊗ₖ SB - 1)
          from by dsimp [ev]; rw [eLin_smul, norm_smul]; norm_num]
    have hsqA_le := ac_pt_sq_le (posSemidef_reducedStateA S.ψ)
      (α := α p) (β := β p) (dx := δ x) (dy := δ y) (dz := δ z) (by
      rw [stateSeminorm_reducedStateA]; change ev (anticomm (S.A x) (S.A y) ⊗ₖ IB) ≤ _
      rw [show anticomm (S.A x) (S.A y) ⊗ₖ IB = Mxy + (S.A x ⊗ₖ IB) * D y + (S.A y ⊗ₖ IB) * D x
        from by dsimp only [Mxy, D, IA, IB]; simp only [anticomm, add_kronecker, Matrix.mul_sub,
          ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; abel]
      linarith [hev_add (Mxy + (S.A x ⊗ₖ IB) * D y) ((S.A y ⊗ₖ IB) * D x),
        hev_add Mxy ((S.A x ⊗ₖ IB) * D y), hev_A x (D y), hev_A y (D x)])
    have hsqB_le := ac_pt_sq_le (posSemidef_reducedStateB S.ψ)
      (α := α p) (β := β p) (dx := δ x) (dy := δ y) (dz := δ z) (by
      rw [stateSeminorm_reducedStateB]; change ev (IA ⊗ₖ anticomm (S.B x) (S.B y)) ≤ _
      rw [show IA ⊗ₖ anticomm (S.B x) (S.B y) = Mxy - (IA ⊗ₖ S.B x) * D y - (IA ⊗ₖ S.B y) * D x
        from by dsimp only [Mxy, D, IA, IB]; simp only [anticomm, kronecker_add, Matrix.mul_sub,
          ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; abel]
      linarith [hev_sub (Mxy - (IA ⊗ₖ S.B x) * D y) ((IA ⊗ₖ S.B y) * D x),
        hev_sub Mxy ((IA ⊗ₖ S.B x) * D y), hev_B x (D y), hev_B y (D x)])
    linarith
  have hm1 : Measurable (fun p : OrthoPair n ↦ p.1.1) := by fun_prop
  have hm2 : Measurable (fun p : OrthoPair n ↦ p.1.2) := by fun_prop
  have hδx := int_map_eq hm1 (orthoPairMeasure_map_fst hn) (int_cons_sq S)
  have hδy := int_map_eq hm2 (orthoPairMeasure_map_snd hn) (int_cons_sq S)
  have hδz := int_map_eq measurable_orthoPairDiagSum (orthoPairMeasure_map_diagSum hn)
    (int_cons_sq S)
  have hdl := diag_lin_int_and_bound hn hopt
  have hαβ_eq : (fun p : OrthoPair n ↦ α p ^ 2 + β p ^ 2) = fun p ↦ stateSeminormSq
      (reducedStateA S.ψ) (diagErrA S p) + stateSeminormSq (reducedStateB S.ψ) (diagErrB S p) :=
    funext fun _ ↦ by dsimp [α, β]; rw [stateSeminorm_sq (posSemidef_reducedStateA S.ψ),
      stateSeminorm_sq (posSemidef_reducedStateB S.ψ)]
  have hint_αβ : Integrable (fun p : OrthoPair n ↦ α p ^ 2 + β p ^ 2) μ := hαβ_eq.symm ▸ hdl.1
  have hs1 : Integrable (fun p : OrthoPair n ↦ (α p ^ 2 + β p ^ 2) + δ p.1.1 ^ 2) μ :=
    hint_αβ.add hδx.1
  have hs2 : Integrable (fun p : OrthoPair n ↦ (α p ^ 2 + β p ^ 2) + δ p.1.1 ^ 2 + δ p.1.2 ^ 2)
      μ := hs1.add hδy.1
  have hs3 : Integrable (fun p : OrthoPair n ↦ (α p ^ 2 + β p ^ 2) + δ p.1.1 ^ 2 + δ p.1.2 ^ 2 +
      δ (orthoPairDiagSum p) ^ 2) μ := hs2.add hδz.1
  have hmeas : Measurable (fun p : OrthoPair n ↦ stateSeminormSq (reducedStateA S.ψ)
      (anticomm (S.A p.1.1) (S.A p.1.2)) +
      stateSeminormSq (reducedStateB S.ψ) (anticomm (S.B p.1.1) (S.B p.1.2))) := by
    simp_rw [stateSeminormSq_reducedStateA, stateSeminormSq_reducedStateB]
    exact ((continuous_norm.measurable.comp (meas_eLin (meas_kron (meas_anticomm
      (S.measurable_A.comp hm1) (S.measurable_A.comp hm2)) measurable_const) S.ψ)).pow_const
      2).add ((continuous_norm.measurable.comp (meas_eLin (meas_kron measurable_const
        (meas_anticomm (S.measurable_B.comp hm1) (S.measurable_B.comp hm2))) S.ψ)).pow_const 2)
  have hint_lhs := (hs3.const_mul 48).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (stateSeminormSq_nonneg
      (posSemidef_reducedStateA S.ψ) _) (stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _))]
    exact hac_pt p)
  have hlin_int : (∫ p : OrthoPair n, (α p ^ 2 + β p ^ 2) ∂μ) ≤ 12 * ε := hαβ_eq ▸ hdl.2
  have hcons := average_consistency_bound (by omega) hopt
  have hrhs_eq : (∫ p : OrthoPair n, 48 * ((α p ^ 2 + β p ^ 2) + δ p.1.1 ^ 2 + δ p.1.2 ^ 2 +
      δ (orthoPairDiagSum p) ^ 2) ∂μ) = 48 * ((∫ p : OrthoPair n, (α p ^ 2 + β p ^ 2) ∂μ) +
      3 * ∫ u : Sphere n, δ u ^ 2 ∂sigmaMeasure n) := by
    rw [integral_const_mul, integral_add hs2 hδz.1, integral_add hs1 hδy.1,
      integral_add hint_αβ hδx.1, hδx.2, hδy.2, hδz.2]; ring
  refine (integral_mono hint_lhs (hs3.const_mul 48) hac_pt).trans (hrhs_eq.trans_le ?_); linarith
end AverageCliffordRelations

/-! ### 5. Average Squared Error of Unitary Products (Lemma 5.5) -/
section UnitaryProdError
variable {d : Type*} [Fintype d] [DecidableEq d]
private noncomputable abbrev boolProd {k : ℕ} (R : Fin k → Matrix d d ℂ) (a : Fin k → Bool) :
    Matrix d d ℂ := (List.ofFn fun j : Fin k ↦ if a j then R j else 1).prod
private noncomputable abbrev projProd {k : ℕ} (R : Fin k → Matrix d d ℂ) : Matrix d d ℂ :=
  (List.ofFn fun j : Fin k ↦ (2⁻¹ : ℂ) • (1 + R j)).prod
private lemma proj_in_sub_zero {M : Matrix d d ℂ} (hH : M.IsHermitian) (hsq : M * M = 1)
    (u w : EucC d) : ⟪toEuclideanLin ((2⁻¹ : ℂ) • (1 + M)) u,
      toEuclideanLin (1 - (2⁻¹ : ℂ) • (1 + M)) w⟫_ℂ = 0 := by
  let Q : Matrix d d ℂ := (2⁻¹ : ℂ) • (1 + M)
  have hQH : Q.IsHermitian := by
    dsimp [Q]; rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hH.eq]
    norm_num
  have hQ2 : Q * Q = Q := by
    dsimp [Q]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]; ext; simp; ring
  have hadj := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) Q) u
    (toEuclideanLin (1 - Q) w)
  rw [toEuclideanCLM_apply, Matrix.adjoint_toEuclideanCLM, hQH.eq, toEuclideanCLM_apply,
    ← eLin_mul] at hadj
  change ⟪toEuclideanLin Q u, toEuclideanLin (1 - Q) w⟫_ℂ = 0
  rw [← hadj, show Q * (1 - Q) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hQ2, sub_self],
    map_zero, LinearMap.zero_apply, inner_zero_right]
private lemma norm_projMat_sq_le {M : Matrix d d ℂ} (hH : M.IsHermitian) (hsq : M * M = 1)
    (u : EucC d) : ‖toEuclideanLin ((2⁻¹ : ℂ) • (1 + M)) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let Q : Matrix d d ℂ := (2⁻¹ : ℂ) • (1 + M)
  have hpyth : ‖u‖ ^ 2 = ‖toEuclideanLin Q u‖ ^ 2 + ‖toEuclideanLin (1 - Q) u‖ ^ 2 := by
    conv_lhs => rw [show u = toEuclideanLin Q u + toEuclideanLin (1 - Q) u by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, toLpLin_one, LinearMap.id_apply]]
    rw [norm_add_sq (𝕜 := ℂ), proj_in_sub_zero hH hsq u u]; simp
  change ‖toEuclideanLin Q u‖ ^ 2 ≤ ‖u‖ ^ 2; linarith [sq_nonneg ‖toEuclideanLin (1 - Q) u‖]
private lemma norm_two_sub_proj_le : ∀ {k : ℕ} {R : Fin k → Matrix d d ℂ},
    (∀ j, (R j).IsHermitian) → (∀ j, R j * R j = 1) → ∀ φ : EucC d,
    ‖(2 : ℝ) • φ - toEuclideanLin (projProd R) φ‖ ^ 2 ≤
      ‖φ‖ ^ 2 + ∑ j : Fin k, ‖toEuclideanLin (R j - 1) φ‖ ^ 2
  | 0, _, _, _, φ => by simp [projProd, show (2 : ℝ) • φ - φ = φ by module]
  | k + 1, R, hH, hsq, φ => by
      let Q₀ : Matrix d d ℂ := (2⁻¹ : ℂ) • (1 + R 0)
      let v₁ := toEuclideanLin (projProd fun j : Fin k ↦ R j.succ) φ
      rw [projProd, List.ofFn_succ, List.prod_cons, eLin_mul]
      change ‖(2 : ℝ) • φ - toEuclideanLin Q₀ v₁‖ ^ 2 ≤ _
      have hdecomp : (2 : ℝ) • φ - toEuclideanLin Q₀ v₁ =
          toEuclideanLin Q₀ ((2 : ℝ) • φ - v₁) + toEuclideanLin (1 - Q₀) ((2 : ℝ) • φ) := by
        rw [map_sub, map_sub, LinearMap.sub_apply, toLpLin_one, LinearMap.id_apply]; abel
      have hpyth : ‖(2 : ℝ) • φ - toEuclideanLin Q₀ v₁‖ ^ 2 = ‖toEuclideanLin Q₀ ((2 : ℝ) • φ -
          v₁)‖ ^ 2 + ‖toEuclideanLin (1 - Q₀) ((2 : ℝ) • φ)‖ ^ 2 := by
        rw [hdecomp, norm_add_sq (𝕜 := ℂ), proj_in_sub_zero (hH 0) (hsq 0) _ _]; simp
      have hterm2 : ‖toEuclideanLin (1 - Q₀) ((2 : ℝ) • φ)‖ ^ 2 =
          ‖toEuclideanLin (R 0 - 1) φ‖ ^ 2 := by
        have hmat : (2 : ℂ) • (1 - Q₀) = -(R 0 - 1) := by dsimp [Q₀]; ext; simp; ring
        rw [show toEuclideanLin (1 - Q₀) ((2 : ℝ) • φ) = -toEuclideanLin (R 0 - 1) φ from by
          rw [← Complex.coe_smul, map_smul, ← eLin_smul]; push_cast; rw [hmat, map_neg]; rfl,
          norm_neg]
      have hcontr : ‖toEuclideanLin Q₀ ((2 : ℝ) • φ - v₁)‖ ^ 2 ≤ ‖(2 : ℝ) • φ - v₁‖ ^ 2 :=
        norm_projMat_sq_le (hH 0) (hsq 0) ((2 : ℝ) • φ - v₁)
      have hih : ‖(2 : ℝ) • φ - v₁‖ ^ 2 ≤ ‖φ‖ ^ 2 +
          ∑ j : Fin k, ‖toEuclideanLin (R j.succ - 1) φ‖ ^ 2 :=
        norm_two_sub_proj_le (fun j ↦ hH j.succ) (fun j ↦ hsq j.succ) φ
      rw [hpyth, hterm2, Fin.sum_univ_succ]; linarith
private lemma avg_bool_eq_proj : ∀ (k : ℕ) (R : Fin k → Matrix d d ℂ),
    ((2 ^ k : ℝ)⁻¹ : ℂ) • (∑ a : Fin k → Bool, boolProd R a) = projProd R
  | 0, _ => by simp [boolProd, projProd]
  | k + 1, R => by
      have hsum : (∑ a : Fin (k + 1) → Bool, boolProd R a) =
          (1 + R 0) * ∑ a' : Fin k → Bool, boolProd (fun j : Fin k ↦ R j.succ) a' := by
        rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp]; simp only
          [Fintype.sum_prod_type, boolProd, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ, List.prod_cons, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
          ← Finset.mul_sum, ← Matrix.add_mul, add_comm (R 0) 1]
      rw [hsum, show ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ) * ((2 ^ k : ℝ)⁻¹ : ℂ) by push_cast; ring,
        mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, avg_bool_eq_proj k (fun j ↦ R j.succ)]
      simp [projProd, List.ofFn_succ]
private lemma norm_bool_prod_eq : ∀ {k : ℕ} {R : Fin k → Matrix d d ℂ},
    (∀ j, (R j).IsHermitian) → (∀ j, R j * R j = 1) →
    ∀ (a : Fin k → Bool) (φ : EucC d), ‖toEuclideanLin (boolProd R a) φ‖ = ‖φ‖
  | 0, _, _, _, _, φ => by simp [boolProd]
  | k + 1, R, hH, hsq, a, φ => by
      rw [boolProd, List.ofFn_succ, List.prod_cons, eLin_mul]
      have h0 (v : EucC d) : ‖toEuclideanLin (if a 0 then R 0 else 1) v‖ = ‖v‖ := by
        cases a 0; · simp
        · exact norm_eLin_inv (hH 0) (hsq 0) v
      rw [h0]; exact norm_bool_prod_eq (fun j ↦ hH j.succ) (fun j ↦ hsq j.succ) (fun j ↦ a j.succ) φ
/-- Subadditivity of average squared unitary-product error: for
Hermitian involutions `R_1, ..., R_k` and a unit vector `φ`, the uniform average over
`a ∈ {0, 1}^k` of `‖(R_1^{a_1} ⋯ R_k^{a_k} - I) φ‖^2` is at most `∑_{j=1}^k ‖(R_j - I) φ‖^2`. -/
theorem unitary_prod_error_le {k : ℕ} {R : Fin k → Matrix d d ℂ} (hH : ∀ j, (R j).IsHermitian)
    (hsq : ∀ j, R j * R j = 1) {φ : EuclideanSpace ℂ d} (hφ : ‖φ‖ = 1) : (2 ^ k : ℝ)⁻¹ * ∑ a :
      Fin k → Bool, ‖toEuclideanLin ((List.ofFn fun j : Fin k ↦ if a j then R j else 1).prod - 1)
      φ‖ ^ 2 ≤ ∑ j : Fin k, ‖toEuclideanLin (R j - 1) φ‖ ^ 2 := by
  change (2 ^ k : ℝ)⁻¹ * ∑ a : Fin k → Bool, ‖toEuclideanLin (boolProd R a - 1) φ‖ ^ 2 ≤ _
  let v₁ : EucC d := toEuclideanLin (projProd R) φ; let r : ℝ := (2 ^ k : ℝ)⁻¹
  have hterm (a : Fin k → Bool) : ‖toEuclideanLin (boolProd R a - 1) φ‖ ^ 2 =
      2 - 2 * (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re := by
    rw [map_sub, LinearMap.sub_apply, toLpLin_one, LinearMap.id_apply, norm_sub_sq (𝕜 := ℂ),
      norm_bool_prod_eq hH hsq a φ, hφ, one_pow, show RCLike.re ⟪toEuclideanLin (boolProd R a) φ,
        φ⟫_ℂ = (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re from re_in_symm _ φ]; ring
  have hv₁_eq : (r : ℂ) • (∑ a : Fin k → Bool, toEuclideanLin (boolProd R a) φ) = v₁ := by
    rw [show (r : ℂ) = ((2 ^ k : ℝ)⁻¹ : ℂ) by dsimp [r]; push_cast; rfl, ← LinearMap.sum_apply,
      ← map_sum, ← eLin_smul, avg_bool_eq_proj k R]
  have havg : r * ∑ a : Fin k → Bool, (2 - 2 * (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re) =
      2 - 2 * (⟪φ, v₁⟫_ℂ).re := by
    have hcard : (∑ _a : Fin k → Bool, (2 : ℝ)) = 2 * (2 ^ k : ℝ) := by simp [mul_comm]
    have hpos : (2 ^ k : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, hcard, ← Finset.mul_sum, mul_sub,
      show r * (2 * (2 ^ k : ℝ)) = 2 by dsimp [r]; field_simp [hpos],
      show r * (2 * ∑ a : Fin k → Bool, (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re) =
        2 * (r * ∑ a : Fin k → Bool, (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re) by ring,
      show r * (∑ a : Fin k → Bool, (⟪φ, toEuclideanLin (boolProd R a) φ⟫_ℂ).re) =
        (⟪φ, v₁⟫_ℂ).re from by rw [← hv₁_eq, inner_smul_right, inner_sum, ← Complex.real_smul,
          Complex.smul_re, smul_eq_mul, Complex.re_sum]]
  have hv_bound : ‖(2 : ℝ) • φ - v₁‖ ^ 2 ≤ 1 + ∑ j : Fin k, ‖toEuclideanLin (R j - 1) φ‖ ^ 2 :=
    by have h := norm_two_sub_proj_le hH hsq φ; rwa [hφ, one_pow] at h
  have h2φ : ‖(2 : ℝ) • φ - v₁‖ ^ 2 = 4 - 4 * (⟪φ, v₁⟫_ℂ).re + ‖v₁‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Real.norm_of_nonneg (by norm_num), hφ, mul_one,
      ← Complex.coe_smul, inner_smul_left]; simp; ring
  have h1φ : ‖φ - v₁‖ ^ 2 = 1 - 2 * (⟪φ, v₁⟫_ℂ).re + ‖v₁‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hφ, one_pow]; rfl
  simp_rw [hterm]; change r * _ ≤ _; rw [havg]; linarith [sq_nonneg ‖φ - v₁‖]
end UnitaryProdError

end Papers.arxiv_2610_06755
