module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungbae Chun, "The Geometric Cost of
   Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks", arXiv:2603.27432
   (v1), https://arxiv.org/abs/2603.27432v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27432.NormalizationGeometry
public import Papers.arxiv_2603_27432.SymmetrySpace
public import Papers.arxiv_2603_27432.RankManifold
public import Papers.arxiv_2603_27432.RLCTReduction
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Main Entrypoint, Symmetry-Type Matching, and Concrete Non-Vacuity Witnesses

This module completes the formalization of Sungbae Chun, *"The Geometric Cost of Normalization:
Affine Bounds on the Bayesian Complexity of Neural Networks"* (`arXiv:2603.27432v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Simplex-bias substitution duality (`Section 2.3`, `prop:simplex_duality`)**:
   explicit characterization `mem_affineSymmetrySpace_openSimplex_iff` of the affine symmetry space
   on `openSimplex d` as rank-one all-ones shifts `(c ⊗ 𝟏, -c)` and invariance
   `simplexBiasSubstitutionInvariant` under `(W, b) ↦ (W + c 𝟏ᵀ, b - c)`.
2. **Symmetry-type matching principle (`Section 2.6`, Remark)**:
   exact linear and affine span dimensions of a general hyperplane `affineHyperplane n c`
   (`finrank_vectorSpan_affineHyperplane`, `finrank_span_affineHyperplane`) and the dichotomy
   `hyperplane_symmetry_type_matching` between strictly linear layers (`c = 0` iff symmetry-coupled)
   and affine layers (always symmetry-coupled of dimension `m`).
3. **Orthogonal projection covariance and joint non-vacuity (`Section 3`, `Section 5`)**:
   explicit construction `spanProjectionMatrix ℳ` proving `IsNonDegenerateOnSpan ℳ Sigma` is
   jointly inhabited for every data manifold `ℳ ⊆ ℝ^d`, together with concrete instantiations at
   the benchmark dimensions `d = 5, m = 4` (`nonVacuous_layerNorm_d5_m4`,
   `nonVacuous_rmsNorm_d5_m4`, `nonVacuous_simplex_duality_d5_m4`, `nonVacuous_gaussianBump_d5_m4`,
   and `nonVacuous_rank_and_constrained_d5_m4`).
-/

public section

namespace Papers.arxiv_2603_27432

open ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Manifold Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Simplex-Bias Substitution Duality (`prop:simplex_duality`) -/

section SimplexSubstitutionDuality

/-- The rank-one `m × d` matrix `c 𝟏ᵀ` whose `i`-th row is constantly `c i` (`Section 2.3`,
`Proposition 1(ii)`). -/
def rankOneAllOnes (m d : ℕ) (c : Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i _ ↦ c i

/-- Definitional expansion of `rankOneAllOnes`. -/
lemma rankOneAllOnes_def (m d : ℕ) (c : Fin m → ℝ) :
    rankOneAllOnes m d c = Matrix.of fun i _ ↦ c i := by
  unfold rankOneAllOnes
  rfl

/-- Entry `(i, j)` of `rankOneAllOnes m d c`. -/
@[simp]
lemma rankOneAllOnes_apply (m d : ℕ) (c : Fin m → ℝ) (i : Fin m) (j : Fin d) :
    rankOneAllOnes m d c i j = c i := by
  unfold rankOneAllOnes
  rfl

/-- Multiplying `rankOneAllOnes m d c` by any vector summing to `1` yields `c` (`Section 2.3`). -/
theorem rankOneAllOnes_mulVec_of_sum_eq_one {m d : ℕ} (c : Fin m → ℝ) {x : Fin d → ℝ}
    (hx : ∑ j : Fin d, x j = 1) :
    (rankOneAllOnes m d c).mulVec x = c := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneAllOnes_apply, ← Finset.mul_sum, hx, mul_one]

/-- Under `x ∈ openSimplex d`, the affine substitution `(W, b) ↦ (W + c 𝟏ᵀ, b - c)` leaves
`W *ᵥ x + b` invariant and `(c 𝟏ᵀ, -c)` lies in `affineSymmetrySpace m (openSimplex d)`
(`Section 2.3`, `Proposition 1(ii)`). -/
theorem simplexBiasSubstitutionInvariant {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (b c : Fin m → ℝ) {x : Fin d → ℝ} (hx : x ∈ openSimplex d) :
    (W + rankOneAllOnes m d c).mulVec x + (b - c) = W.mulVec x + b ∧
      (rankOneAllOnes m d c, -c) ∈ affineSymmetrySpace m (openSimplex d) := by
  rw [mem_openSimplex_iff] at hx
  rw [mem_affineSymmetrySpace_iff]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Matrix.add_mulVec, rankOneAllOnes_mulVec_of_sum_eq_one c hx.2]
    abel
  · rw [mem_openSimplex_iff] at hy
    simp [rankOneAllOnes_mulVec_of_sum_eq_one c hy.2]

/-- For `0 < d`, `affineSymmetrySpace m (openSimplex d)` consists precisely of the pairs
`(c 𝟏ᵀ, -c)` as `c` ranges over `ℝ^m` (`Section 2.3`, `Proposition 1(ii)`). -/
theorem mem_affineSymmetrySpace_openSimplex_iff {m d : ℕ} (hd : 0 < d)
    {U : Matrix (Fin m) (Fin d) ℝ} {c' : Fin m → ℝ} :
    (U, c') ∈ affineSymmetrySpace m (openSimplex d) ↔
      ∃ c : Fin m → ℝ, U = rankOneAllOnes m d c ∧ c' = -c := by
  rw [mem_affineSymmetrySpace_iff]
  refine ⟨fun hU ↦ ?_, ?_⟩
  · let c : Fin m → ℝ := -c'
    have hc' : c' = -c := (neg_neg c').symm
    have hUy : ∀ y ∈ openSimplex d, U.mulVec y = c := by
      intro y hy
      have h0 := hU y hy
      rw [hc', add_neg_eq_zero] at h0
      exact h0
    have hspan_act : ∀ z ∈ Submodule.span ℝ (openSimplex d),
        U.mulVec z = (∑ j : Fin d, z j) • c := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        have hy' := (mem_openSimplex_iff y).mp hy
        rw [hUy y hy, hy'.2, one_smul]
      | zero =>
        simp
      | add u v _ _ ihu ihv =>
        rw [Matrix.mulVec_add, ihu, ihv, ← add_smul]
        congr 1
        exact (Finset.sum_add_distrib).symm
      | smul a u _ ihu =>
        rw [Matrix.mulVec_smul, ihu, smul_smul]
        congr 1
        simp [Finset.mul_sum]
    refine ⟨c, ?_, hc'⟩
    ext i j
    have hmem : (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ Submodule.span ℝ (openSimplex d) := by
      rw [span_openSimplex_eq_top hd]
      trivial
    have hsingle := congr_fun (hspan_act _ hmem) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, rankOneAllOnes_apply] using hsingle
  · rintro ⟨c, rfl, rfl⟩ x hx
    have hx' := (mem_openSimplex_iff x).mp hx
    simp [rankOneAllOnes_mulVec_of_sum_eq_one c hx'.2]

end SimplexSubstitutionDuality

/-! ### 2. Symmetry-Type Matching Principle (`Section 2.6`, Remark) -/

section SymmetryTypeMatching

/-- The affine hyperplane `{x ∈ ℝ^d | n ⬝ᵥ x = c}` (`Section 2.6`, Remark). -/
def affineHyperplane {d : ℕ} (n : Fin d → ℝ) (c : ℝ) : Set (Fin d → ℝ) :=
  {x | dotProduct n x = c}

/-- Definitional expansion of `affineHyperplane`. -/
lemma affineHyperplane_def {d : ℕ} (n : Fin d → ℝ) (c : ℝ) :
    affineHyperplane n c = {x | dotProduct n x = c} := by
  unfold affineHyperplane
  rfl

/-- Membership characterization for `affineHyperplane`. -/
@[simp]
lemma mem_affineHyperplane_iff {d : ℕ} {n : Fin d → ℝ} {c : ℝ} {x : Fin d → ℝ} :
    x ∈ affineHyperplane n c ↔ dotProduct n x = c := by
  unfold affineHyperplane
  exact Iff.rfl

private noncomputable def dotNormalLinearMap {d : ℕ} (n : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct n x
  map_add' _ _ := dotProduct_add n _ _
  map_smul' a x := by
    simp only [RingHom.id_apply, dotProduct_smul, smul_eq_mul]

private lemma finrank_ker_dotNormalLinearMap {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dotNormalLinearMap n)) = d - 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
  have hrange : LinearMap.range (dotNormalLinearMap n) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / n i₀) • Pi.single i₀ 1, ?_⟩
    simp only [dotNormalLinearMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul,
      dotProduct_single, mul_one, smul_eq_mul]
    exact div_mul_cancel₀ r hi₀
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotNormalLinearMap n)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  omega

/-- Every hyperplane `{x ∈ ℝ^d | n ⬝ᵥ x = c}` with `n ≠ 0` is nonempty (`Section 2.6`). -/
theorem nonempty_affineHyperplane {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) (c : ℝ) :
    (affineHyperplane n c).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
  refine ⟨(c / n i₀) • Pi.single i₀ 1, ?_⟩
  rw [mem_affineHyperplane_iff]
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  exact div_mul_cancel₀ c hi₀

/-- The affine direction `vectorSpan ℝ (affineHyperplane n c)` has dimension `d - 1` for every
`n ≠ 0` and every offset `c` (`Section 2.6`, Remark). -/
theorem finrank_vectorSpan_affineHyperplane {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) (c : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (affineHyperplane n c)) = d - 1 := by
  obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplane hn c
  rw [mem_affineHyperplane_iff] at hx₀
  have hvspan : vectorSpan ℝ (affineHyperplane n c) = LinearMap.ker (dotNormalLinearMap n) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mem_affineHyperplane_iff] at hx hy
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [vsub_eq_sub, map_sub]
      change dotProduct n x - dotProduct n y = 0
      rw [hx, hy, sub_self]
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hnv : dotProduct n v = 0 := hv
      have hx₀v : x₀ + v ∈ affineHyperplane n c := by
        rw [mem_affineHyperplane_iff, dotProduct_add, hx₀, hnv, add_zero]
      have hmem : (x₀ + v) -ᵥ x₀ ∈ vectorSpan ℝ (affineHyperplane n c) := by
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨x₀ + v, hx₀v, x₀, (mem_affineHyperplane_iff).mpr hx₀, rfl⟩
      simpa [vsub_eq_sub] using hmem
  rw [hvspan, finrank_ker_dotNormalLinearMap hn]

/-- The linear span of `affineHyperplane n c` (`n ≠ 0`) has dimension `d - 1` when `c = 0` and
full dimension `d` when `c ≠ 0` (`Section 2.6`, Remark). -/
theorem finrank_span_affineHyperplane {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) (c : ℝ) :
    (c = 0 → Module.finrank ℝ (Submodule.span ℝ (affineHyperplane n c)) = d - 1) ∧
      (c ≠ 0 → Module.finrank ℝ (Submodule.span ℝ (affineHyperplane n c)) = d) := by
  refine ⟨fun hc0 ↦ ?_, fun hcne ↦ ?_⟩
  · subst hc0
    have hset : affineHyperplane n 0 =
        (LinearMap.ker (dotNormalLinearMap n) : Set (Fin d → ℝ)) := by
      ext x
      rfl
    rw [hset, Submodule.span_eq, finrank_ker_dotNormalLinearMap hn]
  · obtain ⟨x₀, hx₀⟩ := nonempty_affineHyperplane hn c
    have hx₀_dot : dotProduct n x₀ = c := (mem_affineHyperplane_iff).mp hx₀
    have htop : Submodule.span ℝ (affineHyperplane n c) = ⊤ := by
      have hker_le : LinearMap.ker (dotNormalLinearMap n) ≤
          Submodule.span ℝ (affineHyperplane n c) := by
        intro v hv
        rw [LinearMap.mem_ker] at hv
        have hnv : dotProduct n v = 0 := hv
        have hx₀v : x₀ + v ∈ affineHyperplane n c := by
          rw [mem_affineHyperplane_iff, dotProduct_add, hx₀_dot, hnv, add_zero]
        have hsub := Submodule.sub_mem (Submodule.span ℝ (affineHyperplane n c))
          (Submodule.subset_span hx₀v) (Submodule.subset_span hx₀)
        simpa using hsub
      have hx₀_not_ker : x₀ ∉ LinearMap.ker (dotNormalLinearMap n) := by
        rw [LinearMap.mem_ker]
        change dotProduct n x₀ ≠ 0
        rw [hx₀_dot]
        exact hcne
      have hsup : LinearMap.ker (dotNormalLinearMap n) ⊔ Submodule.span ℝ {x₀} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Submodule.finrank_sup_span_singleton hx₀_not_ker,
          finrank_ker_dotNormalLinearMap hn, Module.finrank_fin_fun]
        obtain ⟨i₀, _⟩ := Function.ne_iff.mp hn
        have hd_pos : 0 < d := Fin.pos i₀
        omega
      rw [eq_top_iff, ← hsup]
      exact sup_le hker_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span hx₀)))
    rw [htop, finrank_top, Module.finrank_fin_fun]

/-- **Symmetry-type matching principle (`Section 2.6`, Remark)**: on a hyperplane
`{x | n ⬝ᵥ x = c}` (`n ≠ 0`), a strictly linear layer admits a nontrivial symmetry space (of
dimension `m`) iff `c = 0`, whereas an affine layer always admits an `m`-dimensional affine
symmetry space. -/
theorem hyperplane_symmetry_type_matching {m d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) (c : ℝ) :
    (c = 0 → Module.finrank ℝ (symmetrySpace m (affineHyperplane n c)) = m) ∧
      (c ≠ 0 → Module.finrank ℝ (symmetrySpace m (affineHyperplane n c)) = 0) ∧
      Module.finrank ℝ (affineSymmetrySpace m (affineHyperplane n c)) = m := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hn
  have hd_pos : 0 < d := Fin.pos i₀
  obtain ⟨hlin0, hlin_ne⟩ := finrank_span_affineHyperplane hn c
  refine ⟨fun hc0 ↦ ?_, fun hcne ↦ ?_, ?_⟩
  · rw [finrank_symmetrySpace, hlin0 hc0]
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub, mul_one]
  · rw [finrank_symmetrySpace, hlin_ne hcne, Nat.sub_self, mul_zero]
  · rw [finrank_affineSymmetrySpace m _ (nonempty_affineHyperplane hn c),
      finrank_vectorSpan_affineHyperplane hn c]
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub, mul_one]

end SymmetryTypeMatching

/-! ### 3. Orthogonal Projection Covariance and Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def spanSubmoduleLp {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.map ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm :
    (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (Submodule.span ℝ ℳ)

private noncomputable def spanOrthonormalVec {d : ℕ} (ℳ : Set (Fin d → ℝ))
    (k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ))) : Fin d → ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ((stdOrthonormalBasis ℝ (spanSubmoduleLp ℳ) k).1)

private lemma spanOrthonormalVec_mem_span {d : ℕ} (ℳ : Set (Fin d → ℝ))
    (k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ))) :
    spanOrthonormalVec ℳ k ∈ Submodule.span ℝ ℳ := by
  rcases Submodule.mem_map.mp (stdOrthonormalBasis ℝ (spanSubmoduleLp ℳ) k).2 with ⟨y, hy, hy_eq⟩
  have heq : spanOrthonormalVec ℳ k = y := by
    dsimp [spanOrthonormalVec]
    rw [← hy_eq]
    exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).apply_symm_apply y
  rwa [heq]

/-- Orthogonal projection matrix onto `Submodule.span ℝ ℳ` in `ℝ^d`, providing a canonical
symmetric second-moment matrix non-degenerate on `Submodule.span ℝ ℳ` and vanishing on its
orthogonal complement (`Section 2.4`, `Theorem 1`). -/
noncomputable def spanProjectionMatrix {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ)),
      spanOrthonormalVec ℳ k i * spanOrthonormalVec ℳ k j

private lemma spanProjectionMatrix_mulVec {d : ℕ} (ℳ : Set (Fin d → ℝ)) (v : Fin d → ℝ) :
    (spanProjectionMatrix ℳ).mulVec v =
      ∑ k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ)),
        dotProduct (spanOrthonormalVec ℳ k) v • spanOrthonormalVec ℳ k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, spanProjectionMatrix, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For every subset `ℳ ⊆ ℝ^d`, `spanProjectionMatrix ℳ` satisfies `IsNonDegenerateOnSpan ℳ`. -/
theorem isNonDegenerateOnSpan_spanProjectionMatrix {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    IsNonDegenerateOnSpan ℳ (spanProjectionMatrix ℳ) := by
  rw [isNonDegenerateOnSpan_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, spanProjectionMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · intro u hu
    have hu_span : ∀ y ∈ Submodule.span ℝ ℳ, dotProduct u y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hu x hx
      | zero => exact dotProduct_zero u
      | add a b _ _ iha ihb => rw [dotProduct_add, iha, ihb, add_zero]
      | smul c a _ iha => rw [dotProduct_smul, iha, smul_zero]
    rw [spanProjectionMatrix_mulVec]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [dotProduct_comm, hu_span _ (spanOrthonormalVec_mem_span ℳ k), zero_smul]
  · intro v hv hv0
    have hquad : dotProduct v ((spanProjectionMatrix ℳ).mulVec v) =
        ∑ k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ)),
          (dotProduct (spanOrthonormalVec ℳ k) v) ^ 2 := by
      rw [spanProjectionMatrix_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (spanOrthonormalVec ℳ k) v, sq]
    rw [hquad]
    have hnonneg : 0 ≤ ∑ k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ)),
        (dotProduct (spanOrthonormalVec ℳ k) v) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun hzero ↦ hv0 ?_
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hzero.symm
    let eLp := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    let b := stdOrthonormalBasis ℝ (spanSubmoduleLp ℳ)
    let w : spanSubmoduleLp ℳ := ⟨eLp.symm v, Submodule.mem_map_of_mem hv⟩
    have hw0 : w = 0 := by
      rw [← b.sum_repr w]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_sq := hall0 k (Finset.mem_univ k)
      have hk_dot : dotProduct (spanOrthonormalVec ℳ k) v = 0 := sq_eq_zero_iff.mp hk_sq
      have hrepr : b.repr w k = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hb_of : (b k : EuclideanSpace ℝ (Fin d)).ofLp = spanOrthonormalVec ℳ k := rfl
        have hw_of : (w : EuclideanSpace ℝ (Fin d)).ofLp = v := rfl
        rw [hb_of, hw_of, dotProduct_comm, hk_dot]
      simp [hrepr]
    have hv_lp : eLp.symm v = 0 := congrArg Subtype.val hw0
    exact (LinearEquiv.map_eq_zero_iff eLp.symm).mp hv_lp

/-- Definitional expansion of `spanProjectionMatrix`. -/
lemma spanProjectionMatrix_def {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    spanProjectionMatrix ℳ =
      Matrix.of fun i j ↦
        ∑ k : Fin (Module.finrank ℝ (Submodule.map
            ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm :
              (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
            (Submodule.span ℝ ℳ))),
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
            ((stdOrthonormalBasis ℝ (Submodule.map
              ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm :
                (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
              (Submodule.span ℝ ℳ)) k).1) i *
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
            ((stdOrthonormalBasis ℝ (Submodule.map
              ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm :
                (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
              (Submodule.span ℝ ℳ)) k).1) j := by
  unfold spanProjectionMatrix spanSubmoduleLp spanOrthonormalVec
  rfl

/-- `spanProjectionMatrix ℳ` is symmetric. -/
theorem spanProjectionMatrix_isSymm {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    (spanProjectionMatrix ℳ).IsSymm :=
  (isNonDegenerateOnSpan_iff.mp (isNonDegenerateOnSpan_spanProjectionMatrix ℳ)).1

/-- `spanProjectionMatrix ℳ` fixes every vector in `Submodule.span ℝ ℳ`. -/
theorem spanProjectionMatrix_mulVec_of_mem_span {d : ℕ} {ℳ : Set (Fin d → ℝ)} {v : Fin d → ℝ}
    (hv : v ∈ Submodule.span ℝ ℳ) :
    (spanProjectionMatrix ℳ).mulVec v = v := by
  let eLp := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let b := stdOrthonormalBasis ℝ (spanSubmoduleLp ℳ)
  let w : spanSubmoduleLp ℳ := ⟨eLp.symm v, Submodule.mem_map_of_mem hv⟩
  have hsum : ∑ k : Fin (Module.finrank ℝ (spanSubmoduleLp ℳ)),
      dotProduct (spanOrthonormalVec ℳ k) v • (b k : EuclideanSpace ℝ (Fin d)) = w.1 := by
    have hrepr := congrArg (spanSubmoduleLp ℳ).subtype (b.sum_repr w)
    rw [map_sum] at hrepr
    refine Eq.trans ?_ hrepr
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : b.repr w k = dotProduct (spanOrthonormalVec ℳ k) v := by
      rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hb_of : (b k : EuclideanSpace ℝ (Fin d)).ofLp = spanOrthonormalVec ℳ k := rfl
      have hw_of : (w : EuclideanSpace ℝ (Fin d)).ofLp = v := rfl
      rw [hb_of, hw_of, dotProduct_comm]
    rw [hk]
    rfl
  rw [spanProjectionMatrix_mulVec]
  have hmap := congrArg eLp hsum
  simp only [map_sum, map_smul] at hmap
  exact hmap

/-- `spanProjectionMatrix ℳ` annihilates every vector orthogonal to `ℳ`. -/
theorem spanProjectionMatrix_mulVec_of_orth {d : ℕ} {ℳ : Set (Fin d → ℝ)} {u : Fin d → ℝ}
    (hu : ∀ x ∈ ℳ, dotProduct u x = 0) :
    (spanProjectionMatrix ℳ).mulVec u = 0 :=
  (isNonDegenerateOnSpan_iff.mp (isNonDegenerateOnSpan_spanProjectionMatrix ℳ)).2.1 u hu

/-- Concrete joint non-vacuity witness for `LayerNorm` at the benchmark dimensions `d = 5, m = 4`
(`Section 2.4`, `Section 5.1`): `Δλ = m / 2 = 2`. -/
theorem nonVacuous_layerNorm_d5_m4 (W_star : Matrix (Fin 4) (Fin 5) ℝ) :
    ∃ (Sigma₀ Sigma : Matrix (Fin 5) (Fin 5) ℝ),
      IsNonDegenerateOnSpan Set.univ Sigma₀ ∧
      IsNonDegenerateOnSpan (layerNormSphere 5) Sigma ∧
      W_star ∈ zeroLossManifold W_star (layerNormSphere 5) ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star)) = 2 := by
  have hW : W_star ∈ zeroLossManifold W_star (layerNormSphere 5) :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  refine ⟨fullRankCovariance 5, spanProjectionMatrix (layerNormSphere 5),
    isNonDegenerateOnSpan_fullRank Submodule.span_univ,
    isNonDegenerateOnSpan_spanProjectionMatrix (layerNormSphere 5), hW, ?_⟩
  rw [llcDrop_layerNorm (by omega : 2 ≤ 5)
    (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
    (isNonDegenerateOnSpan_spanProjectionMatrix (layerNormSphere 5))
    W_star hW]
  norm_num

/-- Concrete joint non-vacuity witness for `RMSNorm` at `d = 5, m = 4` (`Section 5.2`):
`Δλ = 0`. -/
theorem nonVacuous_rmsNorm_d5_m4 (W_star : Matrix (Fin 4) (Fin 5) ℝ) :
    ∃ (Sigma₀ Sigma : Matrix (Fin 5) (Fin 5) ℝ),
      IsNonDegenerateOnSpan Set.univ Sigma₀ ∧
      IsNonDegenerateOnSpan (rmsNormSphere 5) Sigma ∧
      W_star ∈ zeroLossManifold W_star (rmsNormSphere 5) ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star)) = 0 := by
  have hW : W_star ∈ zeroLossManifold W_star (rmsNormSphere 5) :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  refine ⟨fullRankCovariance 5, fullRankCovariance 5,
    isNonDegenerateOnSpan_fullRank Submodule.span_univ,
    isNonDegenerateOnSpan_fullRank (span_rmsNormSphere_eq_top (by omega : 0 < 5)), hW, ?_⟩
  exact llcDrop_rmsNorm (by omega : 0 < 5)
    (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
    (isNonDegenerateOnSpan_fullRank (span_rmsNormSphere_eq_top (by omega : 0 < 5)))
    W_star hW

/-- Concrete joint non-vacuity witness for Simplex-Bias Duality at `d = 5, m = 4`
(`Section 2.3`, `Section 5.3`): strictly linear `Δλ = 0` vs. affine `Δλ = 2`. -/
theorem nonVacuous_simplex_duality_d5_m4
    (W_star : Matrix (Fin 4) (Fin 5) ℝ) (b_star : Fin 4 → ℝ) :
    ∃ (Sigma₀ Sigma : Matrix (Fin 5) (Fin 5) ℝ)
      (Sigma₀_tilde Sigma_tilde : Matrix (Fin 6) (Fin 6) ℝ),
      IsNonDegenerateOnSpan Set.univ Sigma₀ ∧
      IsNonDegenerateOnSpan (openSimplex 5) Sigma ∧
      IsNonDegenerateOnSpan Set.univ Sigma₀_tilde ∧
      IsNonDegenerateOnSpan (homogLiftSet (openSimplex 5)) Sigma_tilde ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star)) = 0 ∧
      rlctDrop
        (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma₀_tilde W_star b_star
            ((affineCoordEquiv 4 5).symm z).1 ((affineCoordEquiv 4 5).symm z).2)
          (affineCoordEquiv 4 5 (W_star, b_star)))
        (localRLCT (fun z ↦ affineExpectedSquaredLoss Sigma_tilde W_star b_star
            ((affineCoordEquiv 4 5).symm z).1 ((affineCoordEquiv 4 5).symm z).2)
          (affineCoordEquiv 4 5 (W_star, b_star))) = 2 := by
  have hW : W_star ∈ zeroLossManifold W_star (openSimplex 5) :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  refine ⟨fullRankCovariance 5, fullRankCovariance 5,
    fullRankCovariance 6, spanProjectionMatrix (homogLiftSet (openSimplex 5)),
    isNonDegenerateOnSpan_fullRank Submodule.span_univ,
    isNonDegenerateOnSpan_fullRank (span_openSimplex_eq_top (by omega : 0 < 5)),
    isNonDegenerateOnSpan_fullRank Submodule.span_univ,
    isNonDegenerateOnSpan_spanProjectionMatrix (homogLiftSet (openSimplex 5)),
    ?_, ?_⟩
  · exact simplexBiasDuality_linear (by omega : 0 < 5)
      (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
      (isNonDegenerateOnSpan_fullRank (span_openSimplex_eq_top (by omega : 0 < 5)))
      W_star hW
  · rw [(simplexBiasDuality_affine (by omega : 0 < 5)
      (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
      (isNonDegenerateOnSpan_spanProjectionMatrix (homogLiftSet (openSimplex 5)))
      W_star b_star (fun _ _ ↦ rfl)).2]
    norm_num

/-- Concrete joint non-vacuity witness for the binary curvature threshold on `gaussianBumpSet`
at `d = 5, m = 4, α = 1 / 10` (`Section 3`): `A = 0 → Δλ = 2` and `A = 1 → Δλ = 0`. -/
theorem nonVacuous_gaussianBump_d5_m4 (W_star : Matrix (Fin 4) (Fin 5) ℝ) :
    (∃ (Sigma₀ Sigma : Matrix (Fin 5) (Fin 5) ℝ),
      IsNonDegenerateOnSpan Set.univ Sigma₀ ∧
      IsNonDegenerateOnSpan (gaussianBumpSet 5 0 (1 / 10)) Sigma ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star)) = 2) ∧
    (∃ (Sigma₀ Sigma : Matrix (Fin 5) (Fin 5) ℝ),
      IsNonDegenerateOnSpan Set.univ Sigma₀ ∧
      IsNonDegenerateOnSpan (gaussianBumpSet 5 1 (1 / 10)) Sigma ∧
      rlctDrop
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma₀ W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star))
        (localRLCT (fun z ↦ expectedSquaredLoss Sigma W_star ((matrixCoordEquiv 4 5).symm z))
          (matrixCoordEquiv 4 5 W_star)) = 0) := by
  have hW0 : W_star ∈ zeroLossManifold W_star (gaussianBumpSet 5 0 (1 / 10)) :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  have hW1 : W_star ∈ zeroLossManifold W_star (gaussianBumpSet 5 1 (1 / 10)) :=
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · refine ⟨fullRankCovariance 5, spanProjectionMatrix (gaussianBumpSet 5 0 (1 / 10)),
      isNonDegenerateOnSpan_fullRank Submodule.span_univ,
      isNonDegenerateOnSpan_spanProjectionMatrix (gaussianBumpSet 5 0 (1 / 10)), ?_⟩
    rw [(gaussianBump_binary_rlct_threshold (k := 4) (by omega : 1 ≤ 4)
      (A := 0) (α := 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
      (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
      (isNonDegenerateOnSpan_spanProjectionMatrix (gaussianBumpSet 5 0 (1 / 10)))
      W_star hW0).1 rfl]
    norm_num
  · refine ⟨fullRankCovariance 5, spanProjectionMatrix (gaussianBumpSet 5 1 (1 / 10)),
      isNonDegenerateOnSpan_fullRank Submodule.span_univ,
      isNonDegenerateOnSpan_spanProjectionMatrix (gaussianBumpSet 5 1 (1 / 10)), ?_⟩
    exact (gaussianBump_binary_rlct_threshold (k := 4) (by omega : 1 ≤ 4)
      (A := 1) (α := 1 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
      (isNonDegenerateOnSpan_fullRank Submodule.span_univ)
      (isNonDegenerateOnSpan_spanProjectionMatrix (gaussianBumpSet 5 1 (1 / 10)))
      W_star hW1).2 one_ne_zero

/-- Concrete non-vacuity witness for `rankSet` (`m = 4, d = 5, r = 2`, smooth submanifold of
dimension `14` and codimension `6`) and `constrainedWeightSet` on `layerNormSphere 5`
(`m = 4, d = 5, r = 1`, smooth submanifold of dimension `4`) (`Section 2.5`). -/
theorem nonVacuous_rank_and_constrained_d5_m4 :
    (∃ A : Matrix (Fin 4) (Fin 5) ℝ, A ∈ rankSet 4 5 2) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin 4) (Fin 5) ℝ) ⊤ 14 (rankSet 4 5 2) ∧
      (∃ W : Matrix (Fin 4) (Fin 5) ℝ, W ∈ constrainedWeightSet 4 (layerNormSphere 5) 1) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin 4) (Fin 5) ℝ) ⊤ 4
        (constrainedWeightSet 4 (layerNormSphere 5) 1) := by
  let A₀ : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ if i.1 < 2 ∧ i.1 = j.1 then 1 else 0
  have hcolA : ∀ j : Fin 5,
      A₀.col j = if hj : j.1 < 2 then Pi.single ⟨j.1, by omega⟩ 1 else 0 := by
    intro j
    ext i
    fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.col]
  have hA₀ : A₀ ∈ rankSet 4 5 2 := by
    rw [mem_rankSet_iff, Matrix.rank_eq_finrank_span_cols]
    have hcols : Submodule.span ℝ (Set.range A₀.col) =
        Submodule.span ℝ ({Pi.single (0 : Fin 4) (1 : ℝ), Pi.single (1 : Fin 4) (1 : ℝ)} :
          Set (Fin 4 → ℝ)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [hcolA j]
        fin_cases j
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · simp
        · simp
        · simp
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · exact Submodule.subset_span ⟨0, by rw [hcolA 0]; simp⟩
        · exact Submodule.subset_span ⟨1, by rw [hcolA 1]; simp⟩
    rw [hcols]
    have hpair : ({Pi.single (0 : Fin 4) (1 : ℝ), Pi.single (1 : Fin 4) (1 : ℝ)} :
        Set (Fin 4 → ℝ)) = Set.range ![Pi.single (0 : Fin 4) (1 : ℝ),
          Pi.single (1 : Fin 4) (1 : ℝ)] := by
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hpair]
    refine finrank_span_eq_card ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    fin_cases k
    · simpa [Fin.sum_univ_two, Pi.single_apply] using congr_fun hg 0
    · simpa [Fin.sum_univ_two, Pi.single_apply] using congr_fun hg 1
  let W₀ : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hcolW : ∀ j : Fin 5, W₀.col j = Pi.single (0 : Fin 4) 1 := by
    intro j
    ext i
    fin_cases i <;> simp [W₀, Matrix.col]
  have hW₀ : W₀ ∈ constrainedWeightSet 4 (layerNormSphere 5) 1 := by
    rw [mem_constrainedWeightSet_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.rank_eq_finrank_span_cols]
      have hcols : Submodule.span ℝ (Set.range W₀.col) =
          Submodule.span ℝ ({Pi.single (0 : Fin 4) (1 : ℝ)} : Set (Fin 4 → ℝ)) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          rw [hcolW j]
          exact Submodule.subset_span rfl
        · rw [Submodule.span_le]
          rintro v rfl
          exact Submodule.subset_span ⟨0, hcolW 0⟩
      rw [hcols, finrank_span_singleton]
      intro h0
      simpa using congr_fun h0 0
    · intro x hx
      rw [mem_layerNormSphere_iff] at hx
      ext i
      fin_cases i
      · simp [W₀, Matrix.mulVec, dotProduct, hx.1]
      · simp [W₀, Matrix.mulVec, dotProduct]
      · simp [W₀, Matrix.mulVec, dotProduct]
      · simp [W₀, Matrix.mulVec, dotProduct]
  have hsub_rank : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin 4) (Fin 5) ℝ) ⊤ 14
      (rankSet 4 5 2) := by
    simpa using isEmbeddedSubmanifold_rankSet (m := 4) (d := 5) (r := 2) (by omega) (by omega)
  have hsub_constr : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin 4) (Fin 5) ℝ) ⊤ 4
      (constrainedWeightSet 4 (layerNormSphere 5) 1) := by
    have h := isEmbeddedSubmanifold_constrainedWeightSet (m := 4) (d := 5) (r := 1)
      (layerNormSphere 5) (by omega) (by rw [finrank_span_layerNormSphere (by omega)])
    rw [finrank_span_layerNormSphere (by omega)] at h
    exact h
  exact ⟨⟨A₀, hA₀⟩, hsub_rank, ⟨W₀, hW₀⟩, hsub_constr⟩

private lemma coordVar_pos_of_ne {m : ℕ} {u : Fin m → ℝ} {i j : Fin m} (hij : u i ≠ u j) :
    0 < NeuralNetwork.coordVar u := by
  have hm : 0 < m := Fin.pos i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [NeuralNetwork.coordVar_def]
  refine div_pos ?_ hm_pos
  have hne : u i - NeuralNetwork.coordMean u ≠ 0 ∨ u j - NeuralNetwork.coordMean u ≠ 0 := by
    by_contra h
    push Not at h
    exact hij (by linarith)
  rcases hne with hi | hj
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k - NeuralNetwork.coordMean u))
        (Finset.mem_univ i))
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k - NeuralNetwork.coordMean u))
        (Finset.mem_univ j))

/-- Joint non-vacuity witness for all hypotheses of `PostLayerNormSmuggledBiasConjecture` at
`d = 5, m = 4` (`Section 2.3`, `Section 4.6`). -/
theorem nonVacuous_postLayerNorm_hypotheses_d5_m4 :
    ∃ (W_star : Matrix (Fin 4) (Fin 5) ℝ) (μ : MeasureTheory.Measure (Fin 5 → ℝ)),
      MeasureTheory.IsProbabilityMeasure μ ∧ μ (openSimplex 5)ᶜ = 0 ∧
      IsNonDegenerateOnSpan (openSimplex 5) (secondMomentMatrix μ) ∧
      W_star.rank = min 4 5 ∧
      (∀ᵐ x ∂μ, 0 < NeuralNetwork.coordVar (W_star.mulVec x)) ∧
      (∀ᵐ x ∂(stdGaussianMeasure 5), 0 < NeuralNetwork.coordVar (W_star.mulVec x)) := by
  let W_star : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (i.1 + 1 : ℝ) else 0
  let p (k : Fin 5) : Fin 5 → ℝ := fun j ↦ (1 / 10 : ℝ) + if j = k then (1 / 2 : ℝ) else 0
  let μ₀ : MeasureTheory.Measure (Fin 5 → ℝ) := ∑ k : Fin 5, MeasureTheory.Measure.dirac (p k)
  let μ : MeasureTheory.Measure (Fin 5 → ℝ) := (1 / 5 : ℝ≥0∞) • μ₀
  have hp_mem : ∀ k : Fin 5, p k ∈ openSimplex 5 := by
    intro k
    rw [mem_openSimplex_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [p]
      split_ifs <;> norm_num
    · fin_cases k <;> simp [p, Fin.sum_univ_five] <;> norm_num
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : μ Set.univ = (1 / 5 : ℝ≥0∞) * (5 : ℝ≥0∞) := by
      simp [μ, μ₀]
    rw [huniv]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hrange_null : μ (Set.range p)ᶜ = 0 := by
    have hmeas : MeasurableSet (Set.range p)ᶜ := (Set.finite_range p).measurableSet.compl
    have hdirac : ∀ k : Fin 5, MeasureTheory.Measure.dirac (p k) (Set.range p)ᶜ = 0 := by
      intro k
      rw [MeasureTheory.Measure.dirac_apply' (p k) hmeas]
      simp [Set.mem_range]
    simp [μ, μ₀, hdirac]
  have hsupp : μ (openSimplex 5)ᶜ = 0 := by
    have hsub : (openSimplex 5)ᶜ ⊆ (Set.range p)ᶜ := by
      intro x hx hmem
      rcases hmem with ⟨k, rfl⟩
      exact hx (hp_mem k)
    exact MeasureTheory.measure_mono_null hsub hrange_null
  have hint : ∀ (i j : Fin 5) (k : Fin 5),
      MeasureTheory.Integrable (fun x : Fin 5 → ℝ ↦ x i * x j)
        (MeasureTheory.Measure.dirac (p k)) := fun i j k ↦
    MeasureTheory.integrable_dirac eNorm_lt_top
  have hsecond : ∀ i j : Fin 5,
      (secondMomentMatrix μ) i j = (1 / 5 : ℝ) * ∑ k : Fin 5, p k i * p k j := by
    intro i j
    rw [secondMomentMatrix_def]
    simp only [Matrix.of_apply, μ, μ₀]
    have hint_sum : ∀ k : Fin 5,
        MeasureTheory.Integrable (fun x : Fin 5 → ℝ ↦ x i * x j)
          (MeasureTheory.Measure.dirac (p k)) := fun k ↦ hint i j k
    have hadd : ∫ x : Fin 5 → ℝ, x i * x j ∂(∑ k : Fin 5, MeasureTheory.Measure.dirac (p k)) =
        ∑ k : Fin 5, p k i * p k j := by
      have hc : Continuous (fun x : Fin 5 → ℝ ↦ x i * x j) := by fun_prop
      have hsm : MeasureTheory.StronglyMeasurable (fun x : Fin 5 → ℝ ↦ x i * x j) :=
        hc.stronglyMeasurable
      rw [Fin.sum_univ_five,
        MeasureTheory.integral_add_measure
          ((((hint_sum 0).add_measure (hint_sum 1)).add_measure (hint_sum 2)).add_measure
            (hint_sum 3)) (hint_sum 4),
        MeasureTheory.integral_add_measure
          (((hint_sum 0).add_measure (hint_sum 1)).add_measure (hint_sum 2)) (hint_sum 3),
        MeasureTheory.integral_add_measure
          ((hint_sum 0).add_measure (hint_sum 1)) (hint_sum 2),
        MeasureTheory.integral_add_measure (hint_sum 0) (hint_sum 1)]
      simp only [MeasureTheory.integral_dirac' _ _ hsm, Fin.sum_univ_five]
    rw [MeasureTheory.integral_smul_measure, hadd]
    simp [smul_eq_mul]
  have hnd : IsNonDegenerateOnSpan (openSimplex 5) (secondMomentMatrix μ) := by
    rw [isNonDegenerateOnSpan_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.transpose_apply, secondMomentMatrix_def]
      simp only [Matrix.of_apply, mul_comm]
    · intro u hu
      have hu0 : u = 0 := by
        have hspan : ∀ y ∈ Submodule.span ℝ (openSimplex 5), dotProduct u y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem x hx => exact hu x hx
          | zero => exact dotProduct_zero u
          | add a b _ _ iha ihb => rw [dotProduct_add, iha, ihb, add_zero]
          | smul c a _ iha => rw [dotProduct_smul, iha, smul_zero]
        rw [span_openSimplex_eq_top (by omega : 0 < 5)] at hspan
        ext i
        simpa [dotProduct, Pi.single_apply] using hspan (Pi.single i 1) trivial
      simp [hu0]
    · intro v _ hv0
      have hquad : dotProduct v ((secondMomentMatrix μ).mulVec v) =
          (1 / 5 : ℝ) * ∑ k : Fin 5, (dotProduct v (p k)) ^ 2 := by
        calc
          dotProduct v ((secondMomentMatrix μ).mulVec v)
            = ∑ i : Fin 5, v i * ∑ j : Fin 5, (secondMomentMatrix μ) i j * v j := rfl
          _ = ∑ i : Fin 5, v i * ∑ j : Fin 5,
                ((1 / 5 : ℝ) * ∑ k : Fin 5, p k i * p k j) * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsecond i j]
          _ = (1 / 5 : ℝ) * ∑ k : Fin 5, (dotProduct v (p k)) ^ 2 := by
              simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      rw [hquad]
      have hsum_nn : 0 ≤ ∑ k : Fin 5, (dotProduct v (p k)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum_pos : 0 < ∑ k : Fin 5, (dotProduct v (p k)) ^ 2 := by
        refine lt_of_le_of_ne hsum_nn fun hzero ↦ hv0 ?_
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm
        have hdot : ∀ k : Fin 5, dotProduct v (p k) = 0 := fun k ↦
          sq_eq_zero_iff.mp (hall0 k (Finset.mem_univ k))
        have hval : ∀ k : Fin 5, v k = -(1 / 5 : ℝ) * ∑ j : Fin 5, v j := by
          intro k
          have hk := hdot k
          have hcalc : dotProduct v (p k) =
              (1 / 10 : ℝ) * ∑ j : Fin 5, v j + (1 / 2 : ℝ) * v k := by
            simp only [dotProduct, p, mul_add, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
              ← Finset.sum_mul]
            ring
          linarith
        have hsum_v : ∑ j : Fin 5, v j = 0 := by
          have hs : ∑ k : Fin 5, v k = ∑ k : Fin 5, (-(1 / 5 : ℝ) * ∑ j : Fin 5, v j) :=
            Finset.sum_congr rfl fun k _ ↦ hval k
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
          linarith
        ext k
        rw [hval k, hsum_v, mul_zero]
        rfl
      positivity
  have hrank : W_star.rank = min 4 5 := by
    have hspan : Submodule.span ℝ (Set.range W_star.col) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin 4, (v i / (i.1 + 1 : ℝ)) • W_star.col i.castSucc := by
        ext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, W_star, Matrix.of_apply,
          Fin.val_castSucc]
        fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num
      rw [hv]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, rfl⟩)
    rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]
    norm_num
  have hvar_μ : ∀ᵐ x ∂μ, 0 < NeuralNetwork.coordVar (W_star.mulVec x) := by
    rw [MeasureTheory.ae_iff]
    have hsub : {x : Fin 5 → ℝ | ¬ 0 < NeuralNetwork.coordVar (W_star.mulVec x)} ⊆
        (Set.range p)ᶜ := by
      intro x hx hmem
      rcases hmem with ⟨k, rfl⟩
      apply hx
      refine coordVar_pos_of_ne (i := (0 : Fin 4)) (j := (1 : Fin 4)) ?_
      fin_cases k <;> simp [W_star, p, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    exact MeasureTheory.measure_mono_null hsub hrange_null
  have hvar_gauss : ∀ᵐ x ∂(stdGaussianMeasure 5),
      0 < NeuralNetwork.coordVar (W_star.mulVec x) := by
    rw [MeasureTheory.ae_iff]
    have hsub : {x : Fin 5 → ℝ | ¬ 0 < NeuralNetwork.coordVar (W_star.mulVec x)} ⊆
        {x : Fin 5 → ℝ | x 0 = 2 * x 1} := by
      intro x hx
      by_contra hne
      apply hx
      refine coordVar_pos_of_ne (i := (0 : Fin 4)) (j := (1 : Fin 4)) ?_
      intro heq
      apply hne
      simp only [W_star, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_five] at heq
      norm_num at heq
      exact heq
    refine MeasureTheory.measure_mono_null hsub ?_
    rw [stdGaussianMeasure_def]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 5 ↦ ProbabilityTheory.gaussianReal 0 1) 0
    let S : Set (ℝ × (Fin 4 → ℝ)) := {q | q.1 = 2 * q.2 0}
    have hS_eq : S = (fun q : ℝ × (Fin 4 → ℝ) ↦ q.1 - 2 * q.2 0) ⁻¹' {0} := by
      ext q
      simp [S, sub_eq_zero]
    have hS_cont : Continuous (fun q : ℝ × (Fin 4 → ℝ) ↦ q.1 - 2 * q.2 0) := by fun_prop
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      exact hS_cont.measurable (measurableSet_singleton 0)
    have hpre : e ⁻¹' S = {x : Fin 5 → ℝ | x 0 = 2 * x 1} := by
      ext x
      simp [e, S, MeasurableEquiv.piFinSuccAbove]
      rfl
    rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet,
      MeasureTheory.Measure.prod_apply_symm hS_meas]
    have hslice_zero : ∀ y : Fin 4 → ℝ,
        ProbabilityTheory.gaussianReal 0 1 ((fun x ↦ (x, y)) ⁻¹' S) = 0 := by
      intro y
      have hslice : (fun a ↦ (a, y)) ⁻¹' S = ({2 * y 0} : Set ℝ) := by
        ext a
        simp [S]
      rw [hslice]
      exact (ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1)
        one_ne_zero).measure_singleton (2 * y 0)
    simp_rw [hslice_zero]
    simp
  exact ⟨W_star, μ, hprob, hsupp, hnd, hrank, hvar_μ, hvar_gauss⟩

/-- Concrete `L = 2` multi-layer witness inhabiting `WrLLCSingleLayerReductionHypothesis` and
instantiating `wrLLC_layerwise_additivity` with layer 0 on `layerNormSphere 5` (`m₀ = 4`,
`Δλ₀ = 2`) and layer 1 on `rmsNormSphere 5` (`m₁ = 4`, `Δλ₁ = 0`), giving total drop `2`. -/
theorem nonVacuous_wrLLC_layerwise_additivity_L2
    (W_star : (l : Fin 2) → Matrix (Fin 4) (Fin 5) ℝ) :
    ∃ (ℳ : (l : Fin 2) → Set (Fin 5 → ℝ))
      (Sigma₀ Sigma : (l : Fin 2) → Matrix (Fin 5) (Fin 5) ℝ)
      (W₀ : (l : Fin 2) → Matrix (Fin 4) (Fin 5) ℝ)
      (lossFrozen : (l : Fin 2) → Matrix (Fin 4) (Fin 5) ℝ → ℝ),
      (∀ l : Fin 2, IsNonDegenerateOnSpan Set.univ (Sigma₀ l)) ∧
      (∀ l : Fin 2, IsNonDegenerateOnSpan (ℳ l) (Sigma l)) ∧
      (∀ l : Fin 2, W₀ l ∈ zeroLossManifold (W_star l) (ℳ l)) ∧
      WrLLCSingleLayerReductionHypothesis ℳ Sigma W_star W₀ lossFrozen ∧
      (∑ l : Fin 2,
        rlctDrop
          (localRLCT (fun z ↦
              expectedSquaredLoss (Sigma₀ l) (W_star l) ((matrixCoordEquiv 4 5).symm z))
            (matrixCoordEquiv 4 5 (W_star l)))
          (localRLCT (fun z ↦ lossFrozen l ((matrixCoordEquiv 4 5).symm z))
            (matrixCoordEquiv 4 5 (W₀ l)))) = 2 := by
  let ℳ : (l : Fin 2) → Set (Fin 5 → ℝ) := ![layerNormSphere 5, rmsNormSphere 5]
  let Sigma₀ : (l : Fin 2) → Matrix (Fin 5) (Fin 5) ℝ := fun _ ↦ fullRankCovariance 5
  let Sigma : (l : Fin 2) → Matrix (Fin 5) (Fin 5) ℝ :=
    ![spanProjectionMatrix (layerNormSphere 5), fullRankCovariance 5]
  let lossFrozen : (l : Fin 2) → Matrix (Fin 4) (Fin 5) ℝ → ℝ :=
    fun l W ↦ expectedSquaredLoss (Sigma l) (W_star l) W
  have hSigma₀ : ∀ l : Fin 2, IsNonDegenerateOnSpan Set.univ (Sigma₀ l) := fun _ ↦
    isNonDegenerateOnSpan_fullRank Submodule.span_univ
  have hSigma : ∀ l : Fin 2, IsNonDegenerateOnSpan (ℳ l) (Sigma l) := fun l ↦ by
    fin_cases l
    · exact isNonDegenerateOnSpan_spanProjectionMatrix (layerNormSphere 5)
    · exact isNonDegenerateOnSpan_fullRank (span_rmsNormSphere_eq_top (by omega : 0 < 5))
  have hW₀ : ∀ l : Fin 2, W_star l ∈ zeroLossManifold (W_star l) (ℳ l) := fun _ ↦
    mem_zeroLossManifold_iff.mpr fun _ _ ↦ rfl
  have h_conj : WrLLCSingleLayerReductionHypothesis ℳ Sigma W_star W_star lossFrozen :=
    wrLLCSingleLayerReductionHypothesis_iff.mpr fun _ _ _ ↦ rfl
  have hadd := (wrLLC_layerwise_additivity hSigma₀ hSigma W_star W_star hW₀ lossFrozen h_conj).2
  refine ⟨ℳ, Sigma₀, Sigma, W_star, lossFrozen, hSigma₀, hSigma, hW₀, h_conj, ?_⟩
  have hfr0 : Module.finrank ℝ (Submodule.span ℝ (ℳ 0)) = 4 := by
    change Module.finrank ℝ (Submodule.span ℝ (layerNormSphere 5)) = 4
    rw [finrank_span_layerNormSphere (by omega : 2 ≤ 5)]
  have hfr1 : Module.finrank ℝ (Submodule.span ℝ (ℳ 1)) = 5 := by
    change Module.finrank ℝ (Submodule.span ℝ (rmsNormSphere 5)) = 5
    exact finrank_span_rmsNormSphere (by omega : 0 < 5)
  rw [hadd, Fin.sum_univ_two, hfr0, hfr1]
  norm_num

/-- Concrete point-membership witnesses for the Section 3 hypersurfaces (`paraboloidSet`,
`hyperboloidSet`, `saddleSet`, `gaussianBumpSet`) and a nontrivial `W₀ ≠ W_star` in
`zeroLossManifold W_star (gaussianBumpSet 2 0 1)`. -/
theorem nonVacuous_curvatureHypersurfaces_membership :
    (0 : Fin 2 → ℝ) ∈ paraboloidSet 2 ∧
    (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ hyperboloidSet 2 ∧
    (0 : Fin 5 → ℝ) ∈ saddleSet ∧
    (0 : Fin 2 → ℝ) ∈ gaussianBumpSet 2 0 1 ∧
    ∃ W₀ : Matrix (Fin 1) (Fin 2) ℝ,
      W₀ ≠ 0 ∧ W₀ ∈ zeroLossManifold (0 : Matrix (Fin 1) (Fin 2) ℝ) (gaussianBumpSet 2 0 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_paraboloidSet_succ_iff]
    simp
  · rw [mem_hyperboloidSet_succ_iff]
    simp
  · rw [mem_saddleSet_iff]
    norm_num
  · rw [mem_gaussianBumpSet_succ_iff]
    simp
  · refine ⟨Matrix.of ![![0, 1]], ?_, ?_⟩
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp at h01
    · rw [mem_zeroLossManifold_iff]
      intro x hx
      rw [mem_gaussianBumpSet_succ_iff] at hx
      ext i
      fin_cases i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, Fin.sum_univ_two]
      simpa using hx

end NonVacuityWitnesses

end Papers.arxiv_2603_27432

end
