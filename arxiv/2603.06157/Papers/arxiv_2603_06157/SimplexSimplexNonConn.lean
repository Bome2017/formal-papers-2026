module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.SimplexSimplex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Superstructure 2-Plane Non-Connection and Backward-Time Blowup

Proves the superstructure non-connection and non-heteroclinic obstructions in the invariant
coordinate 2-planes `{X_l = 0 | l ≠ j, k}` for `simplexSimplexAdaptedVF` (`thm:simplex_simplex`
and Section 3.5 of *Design of Hierarchical Excitable Networks*, `arXiv:2603.06157v2`).

## Main declarations

* `subProj_subNetwork_ne_zero`: every point `z ∈ subNetwork ... k` has nonzero `k`-th
  substructure block `subProj z k ≠ 0`.
* `simplexSimplexAdaptedVF_no_super_slice_conn`: for `j ≠ k` with `a j j = 0`, `a j k < 0`,
  `0 < Φ`, there exists `δ₀ > 0` such that no trajectory initialized in `{X_l = 0 | l ≠ j, k}`
  within `δ₀` of `subNetwork ... j` has non-empty `ω`-limit inside `subNetwork ... k`.
* `simplexSimplexAdaptedVF_not_heteroclinic_of_super_tendsto`: whenever `(trajOmegaLimit J γ)` is
  non-empty and contained in `subNetwork ... k` (`0 < ε < 2`, `0 < Ω`) and
  `Tendsto (fun t ↦ superProj (γ t)) atBot (𝓝 (basisVec j))` (`j ≠ k`), at least one
  `k`-substructure coordinate blows up in backward time and `trajAlphaLimit J γ = ∅`.
* `mapClusterPt_shift_atTop_iff`: time-translation invariance of `MapClusterPt` at `atTop`.
* `simplexSimplexAdaptedVF_not_heteroclinic_in_twoPlane`: inside `{X_l = 0 | l ≠ j, k}` (`j ≠ k`,
  `a j j = a k k = 0`, `a j k ≠ 0`, `a k j < 0` when `0 < a j k`), no trajectory can satisfy both
  `∅ ≠ α(γ) ⊆ subNetwork ... j` and `∅ ≠ ω(γ) ⊆ subNetwork ... k`.

## Source correspondence

* `paper1_revision.tex:300-360` (`thm:simplex_simplex`: non-connection in `{X_l = 0 | l ≠ j, k}`
  and non-heteroclinic `α(X) = ∅` argument).
* `paper1_revision.tex:389-405` (`\eqref{eq:simplex_simplex_adapted}`, time-scale parameters
  `Φ, Ψ, Ω`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section NonConnectionAndNonHeteroclinic

/-- Continuous linear map projecting `HierSpace N n` onto `EuclideanSpace ℝ (Fin N)`. -/
private noncomputable def superProjCLM' (N : ℕ) (n : Fin N → ℕ) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := superProj
      map_add' := fun x y ↦ by ext l; simp
      map_smul' := fun r x ↦ by ext l; simp }

/-- Continuous linear map projecting `HierSpace N n` onto `EuclideanSpace ℝ (Fin (n k))`. -/
private noncomputable def subProjCLM' {N : ℕ} (n : Fin N → ℕ) (k : Fin N) :
    HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin (n k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ subProj x k
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }

/-- Dropping coordinates makes `superProj` `1`-Lipschitz:
`dist (superProj x) (superProj y) ≤ dist x y`. -/
private lemma dist_superProj_le {N : ℕ} {n : Fin N → ℕ} (x y : HierSpace N n) :
    dist (superProj x) (superProj y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp [superProj_apply]

/-- Every point `z ∈ subNetwork a α ε Φ Ψ Ω k` has nonzero `k`-th substructure projection
`subProj z k ≠ 0`, because `sliceEmbed k 0` is an equilibrium outside
`{sliceEmbed k (basisVec i)}`. -/
theorem subProj_subNetwork_ne_zero {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε : ℝ} (hε : 0 < ε) (Φ Ψ Ω : ℝ) {k : Fin N} {z : HierSpace N n}
    (hz : z ∈ subNetwork a α ε Φ Ψ Ω k) : subProj z k ≠ 0 := by
  intro hsub0
  have hz' := mem_subNetwork_iff.mp hz
  rcases hz'.1 with ⟨y, rfl⟩
  have hy0 : y = 0 := by simpa using hsub0
  subst hy0
  rcases hz'.2 with ⟨i, hi⟩ | ⟨J₀, γ₀, _, i₂, hmax₀, h0₀, -, -, ho_ne, ho_sub⟩
  · have hcoord := congrArg (fun v : HierSpace N n ↦ v (Sum.inr ⟨k, i⟩)) hi
    simp at hcoord
  · have heq0 : IsEquilibrium (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) (sliceEmbed k 0) := by
      rw [isEquilibrium_iff, simplexSimplexAdaptedVF_sliceEmbed ha]
      ext idx
      rcases idx with l | ⟨l, m⟩
      · simp
      · by_cases hlk : l = k
        · subst hlk
          simp [simplexVF_apply]
        · simp [hlk]
    have hconst := isMaximalIntegralCurve_const heq0
    have hcont := simplexSimplexAdaptedVF_contDiff a α hε Φ Ψ Ω (m := 1)
    have huniq := maximalIntegralCurve_unique_of_contDiff hcont hmax₀ hconst h0₀
    have hω_sub :
        trajOmegaLimit J₀ γ₀ = {sliceEmbed k (0 : EuclideanSpace ℝ (Fin (n k)))} := by
      rw [huniq.1, trajOmegaLimit_of_Ici_subset (subset_univ _)]
      ext w
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
      constructor
      · intro hw
        by_contra hne
        obtain ⟨U, V, hUo, hVo, hwU, hcV, hdisj⟩ := t2_separation hne
        have hfreq := (mapClusterPt_iff_frequently.mp hw) U (hUo.mem_nhds hwU)
        obtain ⟨t, ht⟩ := hfreq.exists
        have heq : γ₀ t = sliceEmbed k 0 := huniq.2 (huniq.1.symm ▸ mem_univ t)
        exact hdisj.notMem_of_mem_left ht (heq ▸ hcV)
      · rintro rfl
        have htend : Tendsto γ₀ atTop (𝓝 (sliceEmbed k 0)) :=
          tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t ↦
            (huniq.2 (huniq.1.symm ▸ mem_univ t)).symm)
        exact htend.mapClusterPt
    rcases ho_ne with ⟨w, hw⟩
    have hw1 : w = sliceEmbed k 0 := by rw [hω_sub, mem_singleton_iff] at hw; exact hw
    have hw2 := ho_sub hw
    rw [subEqSet_def, mem_singleton_iff] at hw2
    have hcoord := congrArg (fun v : HierSpace N n ↦ v (Sum.inr ⟨k, i₂⟩)) (hw1.symm.trans hw2)
    simp at hcoord

/-- Continuous image of a trajectory cluster point under a continuous map. -/
private lemma mapClusterPt_comp_continuous {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {L : Filter ℝ} {γ : ℝ → E} {z : E} (g : E → F) (hg : Continuous g)
    (hz : MapClusterPt z L γ) : MapClusterPt (g z) L (fun t ↦ g (γ t)) := by
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro V hV
  exact hz (g ⁻¹' V) (hg.continuousAt.preimage_mem_nhds hV)

/-- Fréchet derivative of `simplexVF a` at `basisVec j` (`a j j = 0`): its linear part maps `h`
to `-2 * h j` in coordinate `j` and `a j l * h l` in coordinates `l ≠ j`. -/
private lemma simplexVF_hasFDerivAt_basisVec {N : ℕ} {a : Matrix (Fin N) (Fin N) ℝ} (j : Fin N)
    (hjj : a j j = 0) :
    let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun h ↦ WithLp.toLp 2 fun l ↦ if l = j then -2 * h j else a j l * h l
          map_add' := fun h₁ h₂ ↦ by
            ext l; simp only [PiLp.add_apply]; split_ifs <;> ring
          map_smul' := fun r h ↦ by
            ext l; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    HasFDerivAt (simplexVF a) A (basisVec j) := by
  intro A
  let x₀ : EuclideanSpace ℝ (Fin N) := basisVec j
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hg_deriv : HasFDerivAt g (-(2 • innerSL ℝ x₀)) x₀ := by
    have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) (2 • innerSL ℝ x₀) x₀ := by
      have hid := (hasFDerivAt_id x₀).inner ℝ (hasFDerivAt_id x₀)
      refine (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
      · exact (real_inner_self_eq_norm_sq x).symm
      · ext v
        simp [innerSL_apply_apply, real_inner_comm, two_smul]
    simpa [g] using hn.const_sub 1
  have hsum_deriv : ∀ l : Fin N,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ m : Fin N, a m l * (x m) ^ 2)
        (∑ m : Fin N, (2 * a m l * x₀ m) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m)) x₀ := by
    intro l
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hcoord : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x m)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m) x₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m).hasFDerivAt
    have hsq := (hcoord.pow 2).const_mul (a m l)
    refine hsq.congr_fderiv ?_
    ext v
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hf_coord : ∀ l : Fin N,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ simplexVF a x l)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).comp A) x₀ := by
    intro l
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x l)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l) x₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).hasFDerivAt
    have hfac : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin N) ↦
          1 - ‖x‖ ^ 2 + ∑ m : Fin N, a m l * (x m) ^ 2)
        (-(2 • innerSL ℝ x₀) + ∑ m : Fin N, (2 * a m l * x₀ m) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m)) x₀ :=
      hg_deriv.add (hsum_deriv l)
    have hprod := hproj.mul hfac
    have hfac_val : 1 - ‖x₀‖ ^ 2 + ∑ m : Fin N, a m l * (x₀ m) ^ 2 =
        if l = j then 0 else a j l := by
      have hnsq : ‖x₀‖ ^ 2 = 1 := norm_sq_basisVec j
      have hsm : ∑ m : Fin N, a m l * (x₀ m) ^ 2 = a j l := by
        rw [Finset.sum_eq_single j]
        · simp [x₀]
        · intro m _ hmj; simp [x₀, hmj]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      rw [hnsq, sub_self, zero_add, hsm]
      by_cases hlj : l = j
      · subst hlj; simp [hjj]
      · simp [hlj]
    refine hprod.congr_fderiv ?_
    ext v
    have hsum_v : (∑ m : Fin N, 2 * a m l * (if m = j then (1 : ℝ) else 0) * v m) =
        2 * a j l * v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [hmj]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    have hinner : innerSL ℝ x₀ v = v j := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, x₀, basisVec_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [hmj]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, x₀, basisVec_apply, PiLp.proj_apply]
    rw [hinner, nsmul_eq_mul]
    push_cast
    change (if l = j then (1 : ℝ) else 0) *
        (-(2 * v j) + ∑ m : Fin N, 2 * a m l * (if m = j then (1 : ℝ) else 0) * v m) +
        (1 - ‖basisVec j‖ ^ 2 +
          ∑ m : Fin N, a m l * (if m = j then (1 : ℝ) else 0) ^ 2) * v l =
      (A v) l
    have hfac_eq : 1 - ‖basisVec j‖ ^ 2 +
        ∑ m : Fin N, a m l * (if m = j then (1 : ℝ) else 0) ^ 2 =
        if l = j then 0 else a j l := by simpa [x₀] using hfac_val
    have hAv : (A v) l = if l = j then -2 * v j else a j l * v l := rfl
    rw [hsum_v, hfac_eq, hAv]
    by_cases hlj : l = j
    · subst hlj; simp [hjj]
    · simp [hlj]
  have hf_pi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ fun l ↦ simplexVF a x l)
      (ContinuousLinearMap.pi fun l ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).comp A) x₀ :=
    hasFDerivAt_pi.mpr hf_coord
  have hf_equiv :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x₀ hf_pi
  refine hf_equiv.congr_fderiv ?_
  ext v l
  simp [ContinuousLinearMap.comp_apply]

/-- **2-plane superstructure non-connection (`paper1_revision.tex:351`)**:
for `j ≠ k` with `a j j = 0` and `a j k < 0` (`0 < Φ`), there exists `δ₀ > 0` such that
any maximal trajectory `γ` of `simplexSimplexAdaptedVF` initialized in the superstructure 2-plane
`{X_l = 0 | l ≠ j, k}` within `δ₀` of `subNetwork ... j` satisfies
`superProj (γ t) → basisVec j` exponentially for `t ≥ 0` and therefore cannot satisfy
`(trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subNetwork ... k`. -/
theorem simplexSimplexAdaptedVF_no_super_slice_conn {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    (ε : ℝ) {Φ : ℝ} (Ψ Ω : ℝ) (hΦ : 0 < Φ) {j k : Fin N} (hjk : j ≠ k) (hjk_neg : a j k < 0) :
    ∃ δ₀ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ →
      (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
      γ 0 ∈ Metric.thickening δ₀ (subNetwork a α ε Φ Ψ Ω j) →
      ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω k) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    { carrier := {X | ∀ l, l ≠ j → l ≠ k → X l = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy l hlj hlk ↦ by simp [hx l hlj hlk, hy l hlj hlk]
      smul_mem' := fun r x hx l hlj hlk ↦ by simp [hx l hlj hlk] }
  let A₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h ↦ WithLp.toLp 2 fun l ↦ if l = j then -2 * h j else a j l * h l
        map_add' := fun h₁ h₂ ↦ by ext l; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun r h ↦ by
          ext l; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := Φ • A₀
  have hvA : HasFDerivAt (fun X : EuclideanSpace ℝ (Fin N) ↦ Φ • simplexVF a X) A (basisVec j) :=
    (simplexVF_hasFDerivAt_basisVec j (ha_diag j)).const_smul Φ
  have hv0 : Φ • simplexVF a (basisVec j) = 0 := by
    rw [simplexVF_basisVec ha_diag j, smul_zero]
  let c : ℝ := Φ * min 2 (-a j k)
  have hc : 0 < c := mul_pos hΦ (lt_min (by norm_num) (neg_pos.mpr hjk_neg))
  have hneg : ∀ h ∈ V, inner ℝ (A h) h ≤ -c * ‖h‖ ^ 2 := by
    intro h hh
    have hnorm : ‖h‖ ^ 2 = (h j) ^ 2 + (h k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ l : Fin N, ‖h l‖ ^ 2 =
          (if l = j then (h j) ^ 2 else 0) + (if l = k then (h k) ^ 2 else 0) := by
        intro l
        by_cases hlj : l = j
        · subst hlj; simp [hjk]
        · by_cases hlk : l = k
          · subst hlk; simp [hlj]
          · simp [hlj, hlk, hh l hlj hlk]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hinner : inner ℝ (A h) h = Φ * (-2 * (h j) ^ 2 + a j k * (h k) ^ 2) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      have hterm : ∀ l : Fin N, h l * (A h) l =
          (if l = j then Φ * (-2 * (h j) ^ 2) else 0) +
            (if l = k then Φ * (a j k * (h k) ^ 2) else 0) := by
        intro l
        by_cases hlj : l = j
        · subst hlj
          simp only [A, A₀, smul_apply, PiLp.smul_apply, smul_eq_mul,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            hjk, add_zero]
          ring
        · by_cases hlk : l = k
          · subst hlk
            simp only [A, A₀, smul_apply, PiLp.smul_apply, smul_eq_mul,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hlj,
              ↓reduceIte, zero_add]
            ring
          · simp only [A, A₀, smul_apply, PiLp.smul_apply, smul_eq_mul,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hlj, hlk,
              ↓reduceIte, add_zero]
            rw [hh l hlj hlk]
            ring
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hinner, hnorm]
    have hc1 : min 2 (-a j k) ≤ 2 := min_le_left _ _
    have hc2 : min 2 (-a j k) ≤ -a j k := min_le_right _ _
    have hquad : -2 * (h j) ^ 2 + a j k * (h k) ^ 2 ≤
        -(min 2 (-a j k)) * ((h j) ^ 2 + (h k) ^ 2) := by
      nlinarith [sq_nonneg (h j), sq_nonneg (h k)]
    have hmul := mul_le_mul_of_nonneg_left hquad hΦ.le
    linarith [show -(Φ * min 2 (-a j k)) * ((h j) ^ 2 + (h k) ^ 2) =
      Φ * (-(min 2 (-a j k)) * ((h j) ^ 2 + (h k) ^ 2)) by ring]
  obtain ⟨δ₁, hδ₁, hexp⟩ :=
    expConv_of_hasFDerivAt_negDef_of_solution (xbar := basisVec j) hc hv0 hvA hneg
  let δ₀ : ℝ := min δ₁ (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (by norm_num)
  refine ⟨δ₀, hδ₀, fun J γ hmax hplane hthick ⟨hne, hsub⟩ ↦ ?_⟩
  rcases hne with ⟨z, hz⟩
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at hz
    classical
    simp [hnot] at hz
  have hsuper_ic := superProj_isIntegralCurve hmax.1
  have hzero : ∀ l, l ≠ j → l ≠ k → ∀ t ∈ J, superProj (γ t) l = 0 := by
    intro l hlj hlk t ht
    simpa [superProj_apply] using simplexSimplexAdaptedVF_super_coord_zero ε Φ Ψ Ω hmax.1
      (hplane l hlj hlk) t ht
  have h0V : superProj (γ 0) - basisVec j ∈ V := by
    intro l hlj hlk
    simp [hplane l hlj hlk, hlj]
  have hV_Ici : ∀ t ∈ Ici (0 : ℝ), superProj (γ t) - basisVec j ∈ V := by
    intro t ht l hlj hlk
    have hzt := hzero l hlj hlk t (hIci ht)
    simp only [PiLp.sub_apply, basisVec_apply, hlj, ↓reduceIte, sub_zero]
    exact hzt
  have hderiv_Ici : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ superProj (γ r)) (Φ • simplexVF a (superProj (γ t)))
        (Ici 0) t := fun t ht ↦ (hsuper_ic.2.2.2 t (hIci ht)).hasDerivWithinAt
  have h0_lt : ‖superProj (γ 0) - basisVec j‖ < δ₁ := by
    rw [Metric.mem_thickening_iff] at hthick
    rcases hthick with ⟨w, hw, hdw⟩
    rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω j hw with ⟨y, rfl⟩
    have hsup_w : superProj (sliceEmbed j y) = basisVec j := superProj_sliceEmbed j y
    have hdist_le : dist (superProj (γ 0)) (basisVec j) ≤ dist (γ 0) (sliceEmbed j y) := by
      rw [← hsup_w]
      exact dist_superProj_le (γ 0) (sliceEmbed j y)
    rw [← dist_eq_norm]
    exact hdist_le.trans_lt (hdw.trans_le (min_le_left _ _))
  have hdecay := hexp (fun t ↦ superProj (γ t)) h0V h0_lt hV_Ici hderiv_Ici
  have hz_k : superProj z = basisVec k := by
    rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω k (hsub hz) with ⟨y, hy⟩
    rw [← hy, superProj_sliceEmbed]
  rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
  have hz_sup : MapClusterPt (basisVec k) atTop (fun t ↦ superProj (γ t)) := by
    rw [← hz_k]
    exact mapClusterPt_comp_continuous superProj (superProjCLM' N n).continuous hz
  have hfreq := (mapClusterPt_iff_frequently.mp hz_sup) (Metric.ball (basisVec k) (1 / 4))
    (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨t, ht_ball, ht0⟩ := (hfreq.and_eventually (eventually_ge_atTop (0 : ℝ))).exists
  have hexp_le : Real.exp (-(c / 2) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0
  have hdist_j : dist (superProj (γ t)) (basisVec j) < 1 / 2 := by
    rw [dist_eq_norm]
    have h1 := hdecay t ht0
    have h2 : ‖superProj (γ 0) - basisVec j‖ * Real.exp (-(c / 2) * t) ≤
        ‖superProj (γ 0) - basisVec j‖ := by
      simpa using mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    have h3 : ‖superProj (γ 0) - basisVec j‖ < 1 / 2 := by
      rw [Metric.mem_thickening_iff] at hthick
      rcases hthick with ⟨w, hw, hdw⟩
      rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω j hw with ⟨y, rfl⟩
      have hdist_le : dist (superProj (γ 0)) (basisVec j) ≤ dist (γ 0) (sliceEmbed j y) := by
        rw [← superProj_sliceEmbed j y]
        exact dist_superProj_le (γ 0) (sliceEmbed j y)
      rw [← dist_eq_norm]
      exact hdist_le.trans_lt (hdw.trans_le (min_le_right _ _))
    exact (h1.trans h2).trans_lt h3
  have hdist_jk : dist (basisVec j) (basisVec k) < 1 := by
    calc dist (basisVec j) (basisVec k) ≤
          dist (basisVec j) (superProj (γ t)) + dist (superProj (γ t)) (basisVec k) :=
          dist_triangle _ _ _
      _ < 1 / 2 + 1 / 4 :=
          add_lt_add (by rw [dist_comm]; exact hdist_j) (Metric.mem_ball.mp ht_ball)
      _ < 1 := by norm_num
  have hsq : dist (basisVec j) (basisVec k) ^ 2 < 1 ^ 2 :=
    sq_lt_sq' (by linarith [dist_nonneg (x := basisVec j) (y := basisVec k)]) hdist_jk
  rw [dist_eq_norm, norm_sq_basisVec_sub_basisVec hjk] at hsq
  norm_num at hsq

/-- **Backward-time blowup and empty `α`-limit (`paper1_revision.tex:353-358`)**:
for any integral curve `(J, γ)` of `simplexSimplexAdaptedVF a α ε Φ Ψ Ω` (`0 < ε < 2`,
`0 < Ω`, `a l l = 0`) whose `ω`-limit is non-empty and contained in `subNetwork ... k`, if
`superProj (γ t) → basisVec j` (`j ≠ k`) as `t → -∞`, then some `k`-th substructure coordinate
`γ 0 (Sum.inr ⟨k, m₀⟩)` is nonzero, `|γ t (Sum.inr ⟨k, m₀⟩)| → ∞` as `t → -∞`, and hence
`trajAlphaLimit J γ = ∅`. -/
theorem simplexSimplexAdaptedVF_not_heteroclinic_of_super_tendsto {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΩ : 0 < Ω) {j k : Fin N} (hjk : j ≠ k)
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ)
    (hω_ne : (trajOmegaLimit J γ).Nonempty) (hω_sub : trajOmegaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω k)
    (hsuper_bot : Iic (0 : ℝ) ⊆ J → Tendsto (fun t ↦ superProj (γ t)) atBot (𝓝 (basisVec j))) :
    trajAlphaLimit J γ = ∅ := by
  classical
  by_cases hIic : Iic (0 : ℝ) ⊆ J
  · have hbot := hsuper_bot hIic
    have hIci : Ici (0 : ℝ) ⊆ J := by
      by_contra hnot
      rw [trajOmegaLimit_def] at hω_ne
      simp [hnot] at hω_ne
    have h_nz : ∃ m₀ : Fin (n k), γ 0 (Sum.inr ⟨k, m₀⟩) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_all : ∀ m : Fin (n k), ∀ t ∈ J, γ t (Sum.inr ⟨k, m⟩) = 0 := fun m t ht ↦
        simplexSimplexAdaptedVF_sub_coord_zero hε0 Φ Ψ Ω hγ (hall m) t ht
      rcases hω_ne with ⟨z, hz⟩
      have hz_sub : z ∈ subNetwork a α ε Φ Ψ Ω k := hω_sub hz
      rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      have hz_proj : MapClusterPt (subProj z k) atTop (fun t ↦ subProj (γ t) k) :=
        mapClusterPt_comp_continuous (fun x ↦ subProj x k) (subProjCLM' n k).continuous hz
      have hzero_sub : ∀ t ∈ Ici (0 : ℝ), subProj (γ t) k = 0 := by
        intro t ht
        ext m
        exact hzero_all m t (hIci ht)
      have hsub_tend : Tendsto (fun t ↦ subProj (γ t) k) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
          (hzero_sub t ht).symm)
      have hz0 : subProj z k = 0 := by
        by_contra hne
        obtain ⟨U, V, hUo, hVo, hzU, h0V, hdisj⟩ := t2_separation hne
        have hfreq := (mapClusterPt_iff_frequently.mp hz_proj) U (hUo.mem_nhds hzU)
        have hev := hsub_tend.eventually (hVo.mem_nhds h0V)
        obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
        exact hdisj.notMem_of_mem_left htU htV
      exact subProj_subNetwork_ne_zero ha_diag α hε0 Φ Ψ Ω hz_sub hz0
    obtain ⟨m₀, hm₀⟩ := h_nz
    have hdist_bot : Tendsto (fun t ↦ ‖superProj (γ t) - basisVec k‖ ^ 2) atBot
        (𝓝 (‖basisVec j - basisVec k‖ ^ 2)) :=
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        hbot
    rw [norm_sq_basisVec_sub_basisVec hjk] at hdist_bot
    have hev := hdist_bot.eventually (Ioi_mem_nhds hε2)
    rw [eventually_atBot] at hev
    obtain ⟨T₀, hT₀⟩ := hev
    let tstar : ℝ := min T₀ 0
    have htstar_le0 : tstar ≤ 0 := min_le_right _ _
    have htstar_J : tstar ∈ J := hIic htstar_le0
    let u : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨k, m₀⟩)
    have hu_nz : ∀ t ∈ J, u t ≠ 0 := fun t ht hu0 ↦ by
      have hzero_u : ∀ s ∈ J, u s = 0 := by
        have hcont : ContinuousOn γ J := fun s hs ↦ (hγ.2.2.2 s hs).continuousAt.continuousWithinAt
        have hsuper_cont : ContinuousOn (fun s ↦ superProj (γ s)) J :=
          (superProj_contDiff (m := 1)).continuous.comp_continuousOn hcont
        have hsub_cont : ContinuousOn (fun s ↦ subProj (γ s) k) J :=
          (subProj_contDiff (m := 1) k).continuous.comp_continuousOn hcont
        let g : ℝ → ℝ := fun s ↦
          Ψ * (1 - ‖subProj (γ s) k‖ ^ 2 +
            ∑ m : Fin (n k), α k m m₀ * (subProj (γ s) k m) ^ 2) *
            subBumpFn ε k (superProj (γ s)) - Ω * (1 - subBumpFn ε k (superProj (γ s)))
        have hb_cont : ContinuousOn (fun s ↦ subBumpFn ε k (superProj (γ s))) J :=
          (subBumpFn_contDiff (m := 1) hε0 k).continuous.comp_continuousOn hsuper_cont
        have hg_cont : ContinuousOn g J := by
          refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_const.sub hb_cont))
          refine ContinuousOn.mul ?_ hb_cont
          refine continuousOn_const.mul ((continuousOn_const.sub
            ((continuous_norm.pow 2).comp_continuousOn hsub_cont)).add ?_)
          refine continuousOn_finsetSum Finset.univ fun m _ ↦ continuousOn_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n k)) m).continuous.comp_continuousOn
              hsub_cont).pow 2)
        let J' : Set ℝ := (fun r ↦ t + r) ⁻¹' J
        have hJ'_ord : J'.OrdConnected := ⟨fun a ha b hb x hx ↦
          hγ.2.1.out ha hb ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        have hderiv' : ∀ r ∈ J', HasDerivAt (fun q ↦ u (t + q)) (g (t + r) * u (t + r)) r := by
          intro r hr
          have hd := (hasDerivAt_id' r).const_add t
          have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
            (Sum.inr (⟨k, m₀⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt (t + r)
            (hγ.2.2.2 (t + r) hr)
          have hc := hp.comp r hd
          refine hc.congr_deriv ?_
          change simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ (t + r)) (Sum.inr ⟨k, m₀⟩) * 1 =
            g (t + r) * u (t + r)
          simp only [simplexSimplexAdaptedVF_inr, simplexVF_apply, subProj_apply, g, u]
          ring
        have hall := eq_zero_of_hasDerivAt_eq_mul hJ'_ord (by simpa [J'] using ht)
          (hg_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦ hr)
          hderiv' (by simpa using hu0)
        intro s hs
        have hmem : s - t ∈ J' := by simpa [J'] using hs
        simpa using hall (s - t) hmem
      exact hm₀ (hzero_u 0 hγ.2.2.1)
    have hu_tstar_ne : u tstar ≠ 0 := hu_nz tstar htstar_J
    have hu_deriv : ∀ t ≤ tstar, HasDerivAt u (-Ω * u t) t := by
      intro t ht
      have ht_le0 : t ≤ 0 := ht.trans htstar_le0
      have ht_T0 : t ≤ T₀ := ht.trans (min_le_left _ _)
      have hnorm_ge : ε ≤ ‖superProj (γ t) - basisVec k‖ ^ 2 := (hT₀ t ht_T0).le
      have hbump0 : subBumpFn ε k (superProj (γ t)) = 0 :=
        subBumpFn_eq_zero_of_le_sq_norm hε0 k hnorm_ge
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨k, m₀⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt t
        (hγ.2.2.2 t (hIic ht_le0))
      refine hp.congr_deriv ?_
      change simplexSimplexAdaptedVF a α ε Φ Ψ Ω (γ t) (Sum.inr ⟨k, m₀⟩) = -Ω * u t
      simp only [simplexSimplexAdaptedVF_inr, hbump0, mul_zero, sub_zero, mul_one, zero_sub, u]
      ring
    have hu_formula : ∀ t ≤ tstar, u t = u tstar * Real.exp (Ω * (tstar - t)) := by
      intro t ht
      have hconst : ∀ s ∈ Icc t tstar,
          HasDerivAt (fun r ↦ u r * Real.exp (Ω * r)) 0 s := by
        intro s hs
        have he1 : HasDerivAt (fun r : ℝ ↦ Ω * r) Ω s := by
          simpa using (hasDerivAt_id' s).const_mul Ω
        have he2 : HasDerivAt (fun r : ℝ ↦ Real.exp (Ω * r)) (Real.exp (Ω * s) * Ω) s :=
          he1.exp
        have hprod := (hu_deriv s hs.2).mul he2
        refine hprod.congr_deriv ?_
        ring
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · have hd_eq : ∀ r ∈ Icc t tstar, HasDerivWithinAt (fun r ↦ u r * Real.exp (Ω * r)) 0
            (Icc t tstar) r := fun r hr ↦ (hconst r hr).hasDerivWithinAt
        have hcc := (convex_Icc t tstar).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (f := fun r ↦ u r * Real.exp (Ω * r))
          (fun r hr ↦ (hd_eq r hr).differentiableWithinAt)
          (fun r hr ↦ by
            have hf := (hd_eq r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt r hr)
            simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
          ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
        calc u t = (u t * Real.exp (Ω * t)) * Real.exp (-(Ω * t)) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = (u tstar * Real.exp (Ω * tstar)) * Real.exp (-(Ω * t)) := by rw [hcc]
          _ = u tstar * Real.exp (Ω * (tstar - t)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hnorm_tend : Tendsto (fun t ↦ |u t|) atBot atTop := by
      have hlin : Tendsto (fun t : ℝ ↦ Ω * (tstar - t)) atBot atTop := by
        have hsub : Tendsto (fun t : ℝ ↦ tstar - t) atBot atTop :=
          tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
        exact Tendsto.const_mul_atTop hΩ hsub
      have hexp : Tendsto (fun t : ℝ ↦ |u tstar| * Real.exp (Ω * (tstar - t))) atBot atTop :=
        (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop (abs_pos.mpr hu_tstar_ne)
      refine hexp.congr' ?_
      filter_upwards [eventually_le_atBot tstar] with t ht
      rw [hu_formula t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [trajAlphaLimit_of_Iic_subset hIic]
    ext z
    simp only [mem_omegaLimit_singleton_iff_mapClusterPt, mem_empty_iff_false, iff_false]
    intro hz
    have hev_big := hnorm_tend.eventually (eventually_gt_atTop (|z (Sum.inr ⟨k, m₀⟩)| + 1))
    have hfreq := (mapClusterPt_iff_frequently.mp hz) (Metric.ball z 1)
      (Metric.ball_mem_nhds z one_pos)
    obtain ⟨t, ht_big, ht_ball⟩ := (hev_big.and_frequently hfreq).exists
    have hcoord_le : |u t - z (Sum.inr ⟨k, m₀⟩)| ≤ dist (γ t) z := by
      have h1 : |u t - z (Sum.inr ⟨k, m₀⟩)| = ‖(γ t - z) (Sum.inr ⟨k, m₀⟩)‖ := rfl
      rw [h1, dist_eq_norm]
      exact PiLp.norm_apply_le (γ t - z) (Sum.inr ⟨k, m₀⟩)
    have hlt1 : |u t - z (Sum.inr ⟨k, m₀⟩)| < 1 := hcoord_le.trans_lt (Metric.mem_ball.mp ht_ball)
    have htri : |u t| ≤ |u t - z (Sum.inr ⟨k, m₀⟩)| + |z (Sum.inr ⟨k, m₀⟩)| := by
      simpa [sub_add_cancel] using abs_add_le (u t - z (Sum.inr ⟨k, m₀⟩)) (z (Sum.inr ⟨k, m₀⟩))
    linarith
  · rw [trajAlphaLimit_def]
    simp [hIic]

/-- **2D backward superstructure convergence from `α`-limit (`paper1_revision.tex:355`)**:
if `X : ℝ → EuclideanSpace ℝ (Fin N)` solves `X' = Φ • simplexVF a X` on `J ⊇ Iic 0`
inside the 2-plane `{X_l = 0 | l ≠ j, k}` with `j ≠ k`, `a j j = 0`, `a k k = 0`, `0 < a j k`,
`a k j < 0`, `0 < Φ`, and `basisVec j` is a cluster point of `X` at `atBot`, then
`Tendsto X atBot (𝓝 (basisVec j))`. -/
private lemma superProj_tendsto_atBot_of_twoPlane {N : ℕ} {j k : Fin N}
    {a : Matrix (Fin N) (Fin N) ℝ} (hjj : a j j = 0) (hkk : a k k = 0)
    (hjk : j ≠ k) (hp : 0 < a j k) (hq_neg : a k j < 0) {Φ : ℝ} (hΦ : 0 < Φ)
    {J : Set ℝ} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    (hX_ic : IsIntegralCurve (fun v ↦ Φ • simplexVF a v) J X)
    (hIic : Iic (0 : ℝ) ⊆ J)
    (hplane : ∀ l, l ≠ j → l ≠ k → ∀ t ∈ J, X t l = 0)
    (hbot_cl : MapClusterPt (basisVec j) atBot X) :
    Tendsto X atBot (𝓝 (basisVec j)) := by
  let p : ℝ := a j k
  let q : ℝ := -a k j
  have hq : 0 < q := neg_pos.mpr hq_neg
  have hX_cont : ContinuousOn X J := fun t ht ↦
    (hX_ic.2.2.2 t ht).continuousAt.continuousWithinAt
  let coeffFn : Fin N → ℝ → ℝ := fun l t ↦
    Φ * (1 - ‖X t‖ ^ 2 + ∑ m : Fin N, a m l * (X t m) ^ 2)
  have hcoeff_cont : ∀ l : Fin N, ContinuousOn (coeffFn l) J := fun l ↦ by
    refine continuousOn_const.mul ((continuousOn_const.sub
      ((continuous_norm.pow 2).comp_continuousOn hX_cont)).add ?_)
    refine continuousOn_finsetSum Finset.univ fun m _ ↦ continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) m).continuous.comp_continuousOn hX_cont).pow 2)
  have hcoord_deriv : ∀ l : Fin N, ∀ t ∈ J,
      HasDerivAt (fun r ↦ X r l) (coeffFn l t * X t l) t := fun l t ht ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) l).hasFDerivAt.comp_hasDerivAt t
      (hX_ic.2.2.2 t ht)
    refine hd.congr_deriv ?_
    change Φ * simplexVF a (X t) l = coeffFn l t * X t l
    simp only [simplexVF_apply, coeffFn]
    ring
  have hX_unsc :
      IsIntegralCurve (simplexVF a) ((fun t ↦ Φ⁻¹ * t) ⁻¹' J) (fun t ↦ X (Φ⁻¹ * t)) :=
    isIntegralCurve_unscale hX_ic hΦ
  have hXj_nz : X 0 j ≠ 0 := by
    intro h0
    have hz : ∀ t ∈ J, X t j = 0 := by
      have hall := simplexVF_coord_zero hX_unsc (by simpa using h0)
      intro t ht
      have ht' : Φ * t ∈ (fun r ↦ Φ⁻¹ * r) ⁻¹' J := by
        change Φ⁻¹ * (Φ * t) ∈ J
        rwa [← mul_assoc, inv_mul_cancel₀ hΦ.ne', one_mul]
      have res := hall (Φ * t) ht'
      rwa [← mul_assoc, inv_mul_cancel₀ hΦ.ne', one_mul] at res
    have hproj := mapClusterPt_comp_continuous
      (fun v : EuclideanSpace ℝ (Fin N) ↦ v j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous hbot_cl
    have htend : Tendsto (fun t ↦ X t j) atBot (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_le_atBot (0 : ℝ) |>.mono fun t ht ↦
        (hz t (hIic ht)).symm)
    have heq : (basisVec j j : ℝ) = 0 := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, h1U, h0V, hdisj⟩ := t2_separation hne
      have hfreq := (mapClusterPt_iff_frequently.mp hproj) U (hUo.mem_nhds h1U)
      have hev := htend.eventually (hVo.mem_nhds h0V)
      obtain ⟨t, htV, htU⟩ := (hev.and_frequently hfreq).exists
      exact hdisj.notMem_of_mem_left htU htV
    simp at heq
  have hXj0_pos : 0 < X 0 j := by
    rcases lt_or_gt_of_ne hXj_nz with hneg | hpos
    · exfalso
      have hneg_all : ∀ t ∈ J, 0 < -X t j :=
        pos_of_hasDerivAt_eq_mul hX_ic.2.1 hX_ic.2.2.1 (hcoeff_cont j)
          (fun t ht ↦ by
            have hd := (hcoord_deriv j t ht).neg
            convert hd using 1
            ring)
          (neg_pos.mpr hneg)
      have hproj := mapClusterPt_comp_continuous
        (fun v : EuclideanSpace ℝ (Fin N) ↦ v j)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous hbot_cl
      have hfreq := (mapClusterPt_iff_frequently.mp hproj) (Ioi (0 : ℝ))
        (Ioi_mem_nhds (by simp))
      obtain ⟨t, ht_pos, ht_le⟩ := (hfreq.and_eventually (eventually_le_atBot (0 : ℝ))).exists
      have hneg_t := hneg_all t (hIic ht_le)
      linarith [show (0 : ℝ) < X t j from ht_pos]
    · exact hpos
  have hXj_pos : ∀ t ∈ J, 0 < X t j :=
    pos_of_hasDerivAt_eq_mul hX_ic.2.1 hX_ic.2.2.1 (hcoeff_cont j)
      (fun t ht ↦ hcoord_deriv j t ht) hXj0_pos
  let u : ℝ → ℝ := fun t ↦ (X t j) ^ 2
  let v : ℝ → ℝ := fun t ↦ (X t k) ^ 2
  have hu_pos : ∀ t ∈ J, 0 < u t := fun t ht ↦ sq_pos_of_pos (hXj_pos t ht)
  have hnorm_uv : ∀ t ∈ J, ‖X t‖ ^ 2 = u t + v t := by
    intro t ht
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ m : Fin N, ‖X t m‖ ^ 2 =
        (if m = j then u t else 0) + (if m = k then v t else 0) := by
      intro m
      by_cases hmj : m = j
      · subst hmj; simp [u, hjk]
      · by_cases hmk : m = k
        · subst hmk; simp [v, hmj]
        · simp [hmj, hmk, hplane m hmj hmk t ht]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_j : ∀ t ∈ J, ∑ m : Fin N, a m j * (X t m) ^ 2 = -q * v t := by
    intro t ht
    have hterm : ∀ m : Fin N, a m j * (X t m) ^ 2 = if m = k then -q * v t else 0 := by
      intro m
      by_cases hmk : m = k
      · subst hmk; simp [q, v]
      · by_cases hmj : m = j
        · subst hmj; simp [hjj, hmk]
        · simp [hmk, hplane m hmj hmk t ht]
    simp [hterm]
  have hsum_k : ∀ t ∈ J, ∑ m : Fin N, a m k * (X t m) ^ 2 = p * u t := by
    intro t ht
    have hterm : ∀ m : Fin N, a m k * (X t m) ^ 2 = if m = j then p * u t else 0 := by
      intro m
      by_cases hmj : m = j
      · subst hmj; simp [p, u]
      · by_cases hmk : m = k
        · subst hmk; simp [hkk, hmj]
        · simp [hmj, hplane m hmj hmk t ht]
    simp [hterm]
  have hu_deriv : ∀ t ∈ J,
      HasDerivAt u (2 * Φ * u t * (1 - u t - (1 + q) * v t)) t := fun t ht ↦ by
    have hd := (hcoord_deriv j t ht).pow 2
    refine hd.congr_deriv ?_
    have h1 := hnorm_uv t ht
    have h2 := hsum_j t ht
    dsimp only [coeffFn, u] at *
    rw [h1, h2]
    ring
  have hv_deriv : ∀ t ∈ J,
      HasDerivAt v (2 * Φ * v t * (1 + (p - 1) * u t - v t)) t := fun t ht ↦ by
    have hd := (hcoord_deriv k t ht).pow 2
    refine hd.congr_deriv ?_
    have h1 := hnorm_uv t ht
    have h2 := hsum_k t ht
    dsimp only [coeffFn, v] at *
    rw [h1, h2]
    ring
  let r : ℝ → ℝ := fun t ↦ v t / u t
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr_tend : Tendsto r atBot (𝓝 0) := by
    by_cases hXk0 : X 0 k = 0
    · have hz : ∀ t ∈ J, X t k = 0 := by
        have hall := simplexVF_coord_zero hX_unsc (by simpa using hXk0)
        intro t ht
        have ht' : Φ * t ∈ (fun s ↦ Φ⁻¹ * s) ⁻¹' J := by
          change Φ⁻¹ * (Φ * t) ∈ J
          rwa [← mul_assoc, inv_mul_cancel₀ hΦ.ne', one_mul]
        have res := hall (Φ * t) ht'
        rwa [← mul_assoc, inv_mul_cancel₀ hΦ.ne', one_mul] at res
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      simp [r, v, hz t (hIic ht)]
    · have hXk_nz : ∀ t ∈ J, X t k ≠ 0 := by
        intro t ht htk0
        let J' : Set ℝ := (fun s ↦ t + s) ⁻¹' J
        have hJ'_ord : J'.OrdConnected := ⟨fun a ha b hb x hx ↦
          hX_ic.2.1.out ha hb ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        have hderiv' : ∀ s ∈ J',
            HasDerivAt (fun s' ↦ X (t + s') k) (coeffFn k (t + s) * X (t + s) k) s := by
          intro s hs
          have hc := (hcoord_deriv k (t + s) hs).comp s ((hasDerivAt_id' s).const_add t)
          simpa [Function.comp_def, mul_one] using hc
        have hg' : ContinuousOn (fun s ↦ coeffFn k (t + s)) J' :=
          (hcoeff_cont k).comp (continuous_const.add continuous_id).continuousOn fun _ h ↦ h
        have hall := eq_zero_of_hasDerivAt_eq_mul hJ'_ord (by simpa [J'] using ht) hg' hderiv'
          (by simpa using htk0)
        have h0_mem : -t ∈ J' := by simpa [J'] using hX_ic.2.2.1
        exact hXk0 (by simpa using hall (-t) h0_mem)
      have hv_pos : ∀ t ∈ J, 0 < v t := fun t ht ↦ sq_pos_of_ne_zero (hXk_nz t ht)
      have hr_deriv : ∀ t ∈ J,
          HasDerivAt r (2 * Φ * r t * (p * u t + q * v t)) t := fun t ht ↦ by
        have hd := (hv_deriv t ht).div (hu_deriv t ht) (hu_pos t ht).ne'
        refine hd.congr_deriv ?_
        have hu_ne : u t ≠ 0 := (hu_pos t ht).ne'
        dsimp only [r]
        field_simp [hu_ne]
        ring
      have hr_mono : StrictMonoOn r (Iic 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Iic 0) ?_ ?_
        · intro t ht
          exact (hr_deriv t (hIic ht)).continuousAt.continuousWithinAt
        · intro t ht
          have htJ : t ∈ J := hIic (interior_subset ht)
          rw [(hr_deriv t htJ).deriv]
          have hr_pos : 0 < r t := div_pos (hv_pos t htJ) (hu_pos t htJ)
          have hu_p := hu_pos t htJ
          have hv_p := hv_pos t htJ
          positivity
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let U : Set (EuclideanSpace ℝ (Fin N)) :=
        {w | 0 < w j ∧ (w k) ^ 2 / (w j) ^ 2 < δ}
      have hU_open : IsOpen U := by
        have h1 : IsOpen {w : EuclideanSpace ℝ (Fin N) | 0 < w j} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous
        have h2 : IsOpen {w : EuclideanSpace ℝ (Fin N) | 0 < w j ∧ (w k) ^ 2 / (w j) ^ 2 < δ} := by
          refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
          have hj_cont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x j) w :=
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.continuousAt
          have hk_cont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x k) w :=
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).continuous.continuousAt
          have hq_cont : ContinuousAt
              (fun x : EuclideanSpace ℝ (Fin N) ↦ (x k) ^ 2 / (x j) ^ 2) w :=
            (hk_cont.pow 2).div (hj_cont.pow 2) (sq_pos_of_pos hw.1).ne'
          exact (hj_cont.eventually (Ioi_mem_nhds hw.1)).and
            (hq_cont.eventually (Iio_mem_nhds hw.2))
        exact h2
      have hU_mem : basisVec j ∈ U := by
        refine ⟨by simp, ?_⟩
        simp [hjk.symm, hδ]
      have hfreq := (mapClusterPt_iff_frequently.mp hbot_cl) U (hU_open.mem_nhds hU_mem)
      obtain ⟨T, hTU, hT0⟩ := (hfreq.and_eventually (eventually_le_atBot (0 : ℝ))).exists
      rw [eventually_atBot]
      refine ⟨T, fun t ht ↦ ?_⟩
      have hrt_le : r t ≤ r T := hr_mono.monotoneOn (ht.trans hT0) hT0 ht
      have hrT_lt : r T < δ := hTU.2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nn t)]
      exact hrt_le.trans_lt hrT_lt
  have hu_tend : Tendsto u atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε₀ hε₀
    let ε : ℝ := min ε₀ (1 / 2)
    have hε : 0 < ε := lt_min hε₀ (by norm_num)
    have hε_half : ε ≤ 1 / 2 := min_le_right _ _
    have hqr_tend : Tendsto (fun t ↦ (1 + q) * r t) atBot (𝓝 0) := by
      simpa using hr_tend.const_mul (1 + q)
    have hev_qr := hqr_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hev_qr.and (eventually_le_atBot (0 : ℝ)))
    have hbot_u : ∀ s : ℝ, ∃ t₀ < s, |u t₀ - 1| < ε / 2 := by
      intro s
      have hu_cont : Continuous (fun w : EuclideanSpace ℝ (Fin N) ↦ (w j) ^ 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous).pow 2
      have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin N) | |(w j) ^ 2 - 1| < ε / 2} :=
        isOpen_lt ((hu_cont.sub continuous_const).abs) continuous_const
      have hU_mem : basisVec j ∈ {w : EuclideanSpace ℝ (Fin N) | |(w j) ^ 2 - 1| < ε / 2} := by
        simp [half_pos hε]
      have hfreq := (mapClusterPt_iff_frequently.mp hbot_cl) _ (hU_open.mem_nhds hU_mem)
      obtain ⟨t₀, ht₀U, ht₀_lt⟩ := (hfreq.and_eventually (eventually_lt_atBot s)).exists
      exact ⟨t₀, ht₀_lt, ht₀U⟩
    rw [eventually_atBot]
    refine ⟨T₀, fun s hs ↦ ?_⟩
    have hqr_le : ∀ t ≤ T₀, (1 + q) * r t ≤ ε / 2 := fun t ht ↦ (hT₀ t ht).1
    have hT0_le0 : T₀ ≤ 0 := (hT₀ T₀ le_rfl).2
    have hhi : u s < 1 + ε := by
      by_contra hge
      push Not at hge
      obtain ⟨t₀, ht₀_lt, ht₀_near⟩ := hbot_u s
      have hut₀_lt : u t₀ < 1 + ε / 2 := by linarith [(abs_lt.mp ht₀_near).2]
      let S : Set ℝ := {t ∈ Icc t₀ s | u t ≤ 1 + ε / 2}
      have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_lt.le⟩, hut₀_lt.le⟩
      have hu_cont_Icc : ContinuousOn u (Icc t₀ s) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp_continuousOn
          (hX_cont.mono (fun _ (ht : _ ∈ Icc t₀ s) ↦
            hIic (ht.2.trans (hs.trans hT0_le0))))).pow 2
      have hS_closed : IsClosed S :=
        hu_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let tstar := sSup S
      have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne ⟨s, fun _ ht ↦ ht.1.2⟩
      have htstar_lt : tstar < s := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
        have := heq ▸ htstar_mem.2
        linarith
      have hu_on : ContinuousOn u (Icc tstar s) :=
        hu_cont_Icc.mono (Icc_subset_Icc_left htstar_mem.1.1)
      have hu_deriv_on : ∀ t ∈ Ioo tstar s,
          HasDerivAt u (2 * Φ * u t * (1 - u t - (1 + q) * v t)) t := fun t ht ↦
        hu_deriv t (hIic (ht.2.le.trans (hs.trans hT0_le0)))
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope u _ htstar_lt hu_on hu_deriv_on
      have hξ_nmem : ξ ∉ S := fun hmem ↦
        not_le_of_gt hξ.1 (le_csSup ⟨s, fun _ ht ↦ ht.1.2⟩ hmem)
      have hξ_in : ξ ∈ Icc t₀ s := ⟨htstar_mem.1.1.trans hξ.1.le, hξ.2.le⟩
      have hξ_gt : 1 + ε / 2 < u ξ := by
        by_contra hle
        exact hξ_nmem ⟨hξ_in, not_lt.mp hle⟩
      have hξ_le0 : ξ ≤ 0 := hξ.2.le.trans (hs.trans hT0_le0)
      have hξ_leT : ξ ≤ T₀ := hξ.2.le.trans hs
      have huξ_pos : 0 < u ξ := hu_pos ξ (hIic hξ_le0)
      have hv_eq : v ξ = r ξ * u ξ := by
        dsimp only [r]
        field_simp [huξ_pos.ne']
      have hfac : 1 - u ξ - (1 + q) * v ξ < 0 := by
        have h1 : 1 + (1 + q) * r ξ ≥ 1 := by
          have := mul_nonneg (by positivity : 0 ≤ 1 + q) (hr_nn ξ)
          linarith
        have h2 : u ξ * (1 + (1 + q) * r ξ) > 1 := by nlinarith
        rw [hv_eq]
        linarith
      have hderiv_neg : 2 * Φ * u ξ * (1 - u ξ - (1 + q) * v ξ) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hfac
      have hslope_pos : 0 < (u s - u tstar) / (s - tstar) :=
        div_pos (by linarith [htstar_mem.2]) (sub_pos.mpr htstar_lt)
      linarith
    have hlo : 1 - ε < u s := by
      by_contra hle
      push Not at hle
      obtain ⟨t₀, ht₀_lt, ht₀_near⟩ := hbot_u s
      have hut₀_gt : 1 - ε / 2 < u t₀ := by linarith [(abs_lt.mp ht₀_near).1]
      let S : Set ℝ := {t ∈ Icc t₀ s | 1 - ε / 2 ≤ u t}
      have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀_lt.le⟩, hut₀_gt.le⟩
      have hu_cont_Icc : ContinuousOn u (Icc t₀ s) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp_continuousOn
          (hX_cont.mono (fun _ (ht : _ ∈ Icc t₀ s) ↦
            hIic (ht.2.trans (hs.trans hT0_le0))))).pow 2
      have hS_closed : IsClosed S :=
        hu_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tstar := sSup S
      have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne ⟨s, fun _ ht ↦ ht.1.2⟩
      have htstar_lt : tstar < s := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
        have := heq ▸ htstar_mem.2
        linarith
      have hu_on : ContinuousOn u (Icc tstar s) :=
        hu_cont_Icc.mono (Icc_subset_Icc_left htstar_mem.1.1)
      have hu_deriv_on : ∀ t ∈ Ioo tstar s,
          HasDerivAt u (2 * Φ * u t * (1 - u t - (1 + q) * v t)) t := fun t ht ↦
        hu_deriv t (hIic (ht.2.le.trans (hs.trans hT0_le0)))
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope u _ htstar_lt hu_on hu_deriv_on
      have hξ_nmem : ξ ∉ S := fun hmem ↦
        not_le_of_gt hξ.1 (le_csSup ⟨s, fun _ ht ↦ ht.1.2⟩ hmem)
      have hξ_in : ξ ∈ Icc t₀ s := ⟨htstar_mem.1.1.trans hξ.1.le, hξ.2.le⟩
      have hξ_lt : u ξ < 1 - ε / 2 := by
        by_contra hge'
        exact hξ_nmem ⟨hξ_in, not_lt.mp hge'⟩
      have hξ_le0 : ξ ≤ 0 := hξ.2.le.trans (hs.trans hT0_le0)
      have hξ_leT : ξ ≤ T₀ := hξ.2.le.trans hs
      have huξ_pos : 0 < u ξ := hu_pos ξ (hIic hξ_le0)
      have hv_eq : v ξ = r ξ * u ξ := by
        dsimp only [r]
        field_simp [huξ_pos.ne']
      have hfac : 0 < 1 - u ξ - (1 + q) * v ξ := by
        have hqr := hqr_le ξ hξ_leT
        have h1 : 1 + (1 + q) * r ξ ≤ 1 + ε / 2 := by linarith
        have h2 : u ξ * (1 + (1 + q) * r ξ) ≤ (1 - ε / 2) * (1 + ε / 2) :=
          mul_le_mul hξ_lt.le h1 (by positivity) (by linarith)
        have h3 : (1 - ε / 2) * (1 + ε / 2) = 1 - ε ^ 2 / 4 := by ring
        have h4 : 0 < ε ^ 2 / 4 := by positivity
        rw [hv_eq]
        linarith
      have hderiv_pos : 0 < 2 * Φ * u ξ * (1 - u ξ - (1 + q) * v ξ) := by positivity
      have hslope_neg : (u s - u tstar) / (s - tstar) < 0 :=
        div_neg_of_neg_of_pos (by linarith [htstar_mem.2]) (sub_pos.mpr htstar_lt)
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left ε₀ (1 / 2)]
  have hv_tend : Tendsto v atBot (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ r t * u t) atBot (𝓝 (0 * 1)) := hr_tend.mul hu_tend
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hu_ne : u t ≠ 0 := (hu_pos t (hIic ht)).ne'
    dsimp only [r]
    field_simp [hu_ne]
  have hpi : Tendsto (fun t l ↦ X t l) atBot (𝓝 (fun l ↦ basisVec j l)) := by
    rw [tendsto_pi_nhds]
    intro l
    by_cases hlj : l = j
    · subst hlj
      have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atBot (𝓝 (Real.sqrt 1)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hu_tend
      rw [Real.sqrt_one] at hsqrt
      have hsim : (fun t ↦ Real.sqrt (u t)) =ᶠ[atBot] (fun t ↦ X t l) := by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        exact Real.sqrt_sq (hXj_pos t (hIic ht)).le
      simpa using hsqrt.congr' hsim
    · by_cases hlk : l = k
      · subst hlk
        have hsqrt : Tendsto (fun t ↦ Real.sqrt (v t)) atBot (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hv_tend
        rw [Real.sqrt_zero] at hsqrt
        have habs : Tendsto (fun t ↦ |X t l|) atBot (𝓝 0) :=
          hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (X t l)
        have hzero : Tendsto (fun t ↦ X t l) atBot (𝓝 0) := by
          rw [Metric.tendsto_nhds] at habs ⊢
          intro ε hε
          filter_upwards [habs ε hε] with t ht
          simpa [Real.dist_eq, abs_abs] using ht
        simpa [hlj] using hzero
      · have hz : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
        have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atBot] (fun t ↦ X t l) := by
          filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
          exact (hplane l hlj hlk t (hIic ht)).symm
        simpa [hlj] using hz.congr' hev
  exact (@PiLp.continuous_toLp 2 (Fin N) (fun _ ↦ ℝ) _).continuousAt.tendsto.comp hpi

/-- Time-translation by `s` leaves `omegaLimit atTop` invariant. -/
theorem mapClusterPt_shift_atTop_iff {E : Type*} [TopologicalSpace E]
    (γ : ℝ → E) (s : ℝ) (w : E) :
    MapClusterPt w atTop (fun t ↦ γ (s + t)) ↔ MapClusterPt w atTop γ := by
  have hshift : Tendsto (fun t : ℝ ↦ s + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_id
  have hshift_inv : Tendsto (fun t : ℝ ↦ t - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  simp only [mapClusterPt_iff_frequently, Filter.Frequently]
  constructor
  · intro hw U hU hev
    exact hw U hU (hshift.eventually hev)
  · intro hw U hU hev
    exact hw U hU ((hshift_inv.eventually hev).mono fun t ht ↦ by
      have h1 : γ (s + (t - s)) ∉ U := ht
      rwa [add_sub_cancel] at h1)

/-- **Non-existence of heteroclinic connections in the invariant 2-plane
(`paper1_revision.tex:351-358`)**:
for any distinct `j ≠ k` with `a j j = a k k = 0`, `a j k ≠ 0`, `0 < a j k → a k j < 0`,
`0 < ε < 2`, and `0 < Φ, Ω`, no maximal integral curve `γ` of `simplexSimplexAdaptedVF` initialized
in `{X_l = 0 | l ≠ j, k}` can satisfy both `∅ ≠ α(γ) ⊆ subNetwork ... j` and
`∅ ≠ ω(γ) ⊆ subNetwork ... k`. -/
theorem simplexSimplexAdaptedVF_not_heteroclinic_in_twoPlane {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha_diag : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ)
    {ε Φ Ψ Ω : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    {j k : Fin N} (hjk : j ≠ k) (hneg_of_pos : 0 < a j k → a k j < 0) (hjk_ne : a j k ≠ 0) :
    ∀ J γ, IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J γ →
      (∀ l, l ≠ j → l ≠ k → γ 0 (Sum.inl l) = 0) →
      ¬ ((trajAlphaLimit J γ).Nonempty ∧ trajAlphaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω j ∧
        (trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ subNetwork a α ε Φ Ψ Ω k) := by
  intro J γ hmax hplane ⟨ha_ne, ha_sub, ho_ne, ho_sub⟩
  have hIic : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajAlphaLimit_def] at ha_ne
    classical
    simp [hnot] at ha_ne
  have hIci : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot
    rw [trajOmegaLimit_def] at ho_ne
    classical
    simp [hnot] at ho_ne
  have hJ_univ : J = univ := by
    ext t
    refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
    rcases le_total 0 t with ht | ht
    · exact hIci ht
    · exact hIic ht
  rcases lt_or_gt_of_ne hjk_ne with hjk_neg | hjk_pos
  · obtain ⟨δ₀, hδ₀, hno⟩ :=
      simplexSimplexAdaptedVF_no_super_slice_conn ha_diag α ε Ψ Ω hΦ hjk hjk_neg
    rcases ha_ne with ⟨z, hz⟩
    have hz_sub : z ∈ subNetwork a α ε Φ Ψ Ω j := ha_sub hz
    rw [trajAlphaLimit_of_Iic_subset hIic, mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    have hfreq := (mapClusterPt_iff_frequently.mp hz) (Metric.ball z δ₀)
      (Metric.ball_mem_nhds z hδ₀)
    obtain ⟨s, hs_ball⟩ := hfreq.exists
    have hsJ : s ∈ J := hJ_univ.symm ▸ mem_univ s
    have hcont := simplexSimplexAdaptedVF_contDiff a α hε0 Φ Ψ Ω (m := 1)
    let J' : Set ℝ := (fun t ↦ s + t) ⁻¹' J
    let γ' : ℝ → HierSpace N n := fun t ↦ γ (s + t)
    have hmax' : IsMaximalIntegralCurve (simplexSimplexAdaptedVF a α ε Φ Ψ Ω) J' γ' :=
      isMaximalIntegralCurve_shift hcont hmax hsJ
    have hplane' : ∀ l, l ≠ j → l ≠ k → γ' 0 (Sum.inl l) = 0 := by
      intro l hlj hlk
      simpa [γ'] using simplexSimplexAdaptedVF_super_coord_zero ε Φ Ψ Ω hmax.1
        (hplane l hlj hlk) s hsJ
    have hthick' : γ' 0 ∈ Metric.thickening δ₀ (subNetwork a α ε Φ Ψ Ω j) := by
      rw [Metric.mem_thickening_iff]
      exact ⟨z, hz_sub, by simpa [γ'] using Metric.mem_ball.mp hs_ball⟩
    have hJ'_univ : J' = univ := by simp [J', hJ_univ]
    have hIci' : Ici (0 : ℝ) ⊆ J' := hJ'_univ.symm ▸ subset_univ _
    have hom_eq : trajOmegaLimit J' γ' = trajOmegaLimit J γ := by
      rw [trajOmegaLimit_of_Ici_subset hIci', trajOmegaLimit_of_Ici_subset hIci]
      ext w
      simp only [mem_omegaLimit_singleton_iff_mapClusterPt, γ']
      exact mapClusterPt_shift_atTop_iff γ s w
    exact hno J' γ' hmax' hplane' hthick' ⟨hom_eq ▸ ho_ne, hom_eq ▸ ho_sub⟩
  · have hsuper_bot : Iic (0 : ℝ) ⊆ J →
        Tendsto (fun t ↦ superProj (γ t)) atBot (𝓝 (basisVec j)) := by
      intro hIic'
      have hsuper_ic := superProj_isIntegralCurve hmax.1
      have hsuper_plane : ∀ l, l ≠ j → l ≠ k → ∀ t ∈ J, superProj (γ t) l = 0 := by
        intro l hlj hlk t ht
        simpa [superProj_apply] using
          simplexSimplexAdaptedVF_super_coord_zero ε Φ Ψ Ω hmax.1 (hplane l hlj hlk) t ht
      rcases ha_ne with ⟨z, hz⟩
      have hz_j : superProj z = basisVec j := by
        rcases subNetwork_subset_affineSlice a α ε Φ Ψ Ω j (ha_sub hz) with ⟨y, hy⟩
        rw [← hy, superProj_sliceEmbed]
      rw [trajAlphaLimit_of_Iic_subset hIic', mem_omegaLimit_singleton_iff_mapClusterPt] at hz
      have hbot_cl : MapClusterPt (basisVec j) atBot (fun t ↦ superProj (γ t)) := by
        rw [← hz_j]
        exact mapClusterPt_comp_continuous superProj (superProjCLM' N n).continuous hz
      exact superProj_tendsto_atBot_of_twoPlane (ha_diag j) (ha_diag k) hjk hjk_pos
        (hneg_of_pos hjk_pos) hΦ hsuper_ic hIic' hsuper_plane hbot_cl
    have hemp := simplexSimplexAdaptedVF_not_heteroclinic_of_super_tendsto ha_diag α hε0 hε2 hΩ
      hjk hmax.1 ho_ne ho_sub hsuper_bot
    rw [hemp] at ha_ne
    exact ha_ne.ne_empty rfl

end NonConnectionAndNonHeteroclinic

end Papers.arxiv_2603_06157
