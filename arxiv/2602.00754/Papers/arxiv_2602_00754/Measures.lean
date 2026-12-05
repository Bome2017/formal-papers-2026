module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Sai Soumya
   Nalli, Manaswi Paraashar, Karthikeya Polisetty, Jayalal Sarma, Nitin Saurabh, "Bounds for
   Hardness Condensation in the Query Model", arXiv:2602.00754,
   https://arxiv.org/abs/2602.00754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Certificate
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Computability.DecisionTree.Sensitivity
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.Midrijanis
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
public import CslibFrontier.Computability.QueryComplexity.Relations
public import CslibFrontier.Computability.QueryComplexity.Restriction
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Measures, Relations, and Restriction Monotonicity

This module formalizes the core query-complexity definitions and preliminary inequalities from
Section 2 (`sec:prelims`) of arXiv:2602.00754 ("Bounds for Hardness Condensation in the Query
Model"), building directly on the canonical carriers in `Cslib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2602_00754.IsFractionalBlockWeight`,
  `Papers.arxiv_2602_00754.fractionalBlockSensitivityAt`,
  `Papers.arxiv_2602_00754.fractionalBlockSensitivity`: fractional block sensitivity (`defi:fbs`).
* `Papers.arxiv_2602_00754.ZeroErrorComputes`,
  `Papers.arxiv_2602_00754.zeroErrorRandComplexity`: zero-error (Las Vegas) randomized decision
  tree complexity `R₀(f)` (`defi:rdt`).
* `Papers.arxiv_2602_00754.compose`: disjoint Boolean function composition `f ∘ g`
  (`defi:composition`).

## Main results

* `Papers.arxiv_2602_00754.s_bs_fbs_cert_relations`: `s(f) ≤ bs(f) ≤ fbs(f) ≤ C(f) ≤ bs(f) s(f)`
  (`lem:s-bs-c-relation`).
* `Papers.arxiv_2602_00754.randomizedComplexity_le_zeroErrorRandComplexity` and
  `Papers.arxiv_2602_00754.zeroErrorRandComplexity_le_complexity`: `R(f) ≤ R₀(f) ≤ D(f)`
  (part of `fact:q-r-d-relations`).
* Restriction monotonicity (`M(f|_ρ) ≤ M(f)`) for `s`, `bs`, `fbs`, `C`, `deg`, `adeg`, `λ`,
  `R`, and `R₀`.
-/

public section

open scoped NNReal
open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

/-! ### Restriction helpers -/

section RestrictionHelpers

variable {n : ℕ}

/-- Flipping a block after filling a restriction equals flipping the free coordinates of the block
on the filled input. -/
theorem fill_flipBlock (ρ : BitString.PartialAssignment (Fin n)) (B : Block n) (z : BitString n) :
    ρ.fill (flipBlock B z) = flipBlock (B ∩ ρ.free) (ρ.fill z) := by
  funext i
  by_cases hρ : ρ i = none
  · have hfree : i ∈ ρ.free := PartialAssignment.mem_free.mpr hρ
    by_cases hiB : i ∈ B
    · rw [PartialAssignment.fill_of_eq_none hρ, flipBlock_apply_of_mem hiB,
        flipBlock_apply_of_mem (mem_inter.mpr ⟨hiB, hfree⟩),
        PartialAssignment.fill_of_eq_none hρ]
    · rw [PartialAssignment.fill_of_eq_none hρ, flipBlock_apply_of_notMem hiB,
        flipBlock_apply_of_notMem (fun h ↦ hiB (mem_inter.mp h).1),
        PartialAssignment.fill_of_eq_none hρ]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hρ
    have hnot : i ∉ ρ.free := by simp [PartialAssignment.mem_free, hb]
    rw [PartialAssignment.fill_of_eq_some hb,
      flipBlock_apply_of_notMem (fun h ↦ hnot (mem_inter.mp h).2),
      PartialAssignment.fill_of_eq_some hb]

/-- A block is sensitive for `f ∘ ρ.fill` at `z` iff its free part is sensitive for `f` at
`ρ.fill z`. -/
theorem isSensitiveBlock_comp_fill_iff (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) (z : BitString n) (B : Block n) :
    IsSensitiveBlock (f ∘ ρ.fill) z B ↔ IsSensitiveBlock f (ρ.fill z) (B ∩ ρ.free) := by
  change f (ρ.fill (flipBlock B z)) ≠ f (ρ.fill z) ↔
    f (flipBlock (B ∩ ρ.free) (ρ.fill z)) ≠ f (ρ.fill z)
  rw [fill_flipBlock]

/-- A coordinate is sensitive for `f ∘ ρ.fill` at `z` iff it is free in `ρ` and sensitive for `f`
at `ρ.fill z`. -/
theorem isSensitiveCoord_comp_fill_iff (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) (z : BitString n) (i : Fin n) :
    IsSensitiveCoord (f ∘ ρ.fill) z i ↔ i ∈ ρ.free ∧ IsSensitiveCoord f (ρ.fill z) i := by
  change f (ρ.fill (Function.update z i (!z i))) ≠ f (ρ.fill z) ↔
    i ∈ ρ.free ∧ f (Function.update (ρ.fill z) i (!ρ.fill z i)) ≠ f (ρ.fill z)
  by_cases hi : i ∈ ρ.free
  · have hnone : ρ i = none := PartialAssignment.mem_free.mp hi
    rw [PartialAssignment.fill_update_of_eq_none hnone,
      PartialAssignment.fill_of_eq_none hnone]
    simp [hi]
  · have hne : ρ i ≠ none := fun h ↦ hi (PartialAssignment.mem_free.mpr h)
    rw [PartialAssignment.fill_update_of_ne_none hne]
    simp [hi]

/-- Filling by `ρ` agrees with piecewise replacement on `ρ.support`. -/
theorem fill_eq_piecewise_support (ρ : BitString.PartialAssignment (Fin n)) (x : BitString n) :
    ρ.fill x = ρ.support.piecewise (ρ.fill (fun _ ↦ false)) x := by
  funext i
  by_cases hi : i ∈ ρ.support
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (PartialAssignment.mem_support.mp hi)
    simp [hi, PartialAssignment.fill_of_eq_some hb]
  · have hnone : ρ i = none := by
      cases h : ρ i with
      | none => rfl
      | some b => exact absurd (PartialAssignment.mem_support.mpr (by simp [h])) hi
    simp [hi, PartialAssignment.fill_of_eq_none hnone]

/-- Restricting does not increase sensitivity. -/
theorem sensitivity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    sensitivity (f ∘ ρ.fill) ≤ sensitivity f := by
  refine Finset.sup_le fun z _ ↦ ?_
  have hsub : sensitiveCoords (f ∘ ρ.fill) z ⊆ sensitiveCoords f (ρ.fill z) := fun i hi ↦ by
    rw [mem_sensitiveCoords, isSensitiveCoord_comp_fill_iff] at hi
    exact mem_sensitiveCoords.mpr hi.2
  exact (card_le_card hsub).trans (sensitivityAt_le_sensitivity f (ρ.fill z))

/-- Restricting does not increase block sensitivity. -/
theorem blockSensitivity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    blockSensitivity (f ∘ ρ.fill) ≤ blockSensitivity f := by
  refine Finset.sup_le fun z _ ↦ Finset.sup_le fun F hF ↦ ?_
  rw [mem_sensitiveFamilies] at hF
  have hinj : Set.InjOn (fun B : Block n ↦ B ∩ ρ.free) (F : Set (Block n)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hsens : IsSensitiveBlock f (ρ.fill z) (B₁ ∩ ρ.free) :=
      (isSensitiveBlock_comp_fill_iff f ρ z B₁).mp (hF.1 B₁ hB₁)
    obtain ⟨i, hi⟩ := hsens.nonempty
    dsimp only at heq
    have hi2 : i ∈ B₂ ∩ ρ.free := heq ▸ hi
    exact disjoint_left.mp (hF.2 hB₁ hB₂ hne) (mem_inter.mp hi).1 (mem_inter.mp hi2).1
  have hF' : IsSensitiveFamily f (ρ.fill z) (F.image (fun B ↦ B ∩ ρ.free)) := by
    refine ⟨fun B' hB' ↦ ?_, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
      exact (isSensitiveBlock_comp_fill_iff f ρ z B).mp (hF.1 B hB)
    · rw [coe_image]
      exact hF.2.image_of_le fun _ ↦ inter_subset_left
  calc
    #F = #(F.image (fun B ↦ B ∩ ρ.free)) := (card_image_of_injOn hinj).symm
    _ ≤ blockSensitivityAt f (ρ.fill z) := card_le_blockSensitivityAt hF'
    _ ≤ blockSensitivity f := blockSensitivityAt_le_blockSensitivity f _

/-- Restricting does not increase certificate complexity. -/
theorem certificateComplexity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    certificateComplexity (f ∘ ρ.fill) ≤ certificateComplexity f := by
  have heq : (f ∘ ρ.fill) = fun y ↦ f (ρ.support.piecewise (ρ.fill (fun _ ↦ false)) y) := by
    funext y
    exact congrArg f (fill_eq_piecewise_support ρ y)
  rw [heq]
  refine Finset.sup_le fun z _ ↦ ?_
  obtain ⟨T, hT, hTcard⟩ := exists_isCertificate_card_eq f
    (ρ.support.piecewise (ρ.fill (fun _ ↦ false)) z)
  calc
    certificateComplexityAt (fun y ↦ f (ρ.support.piecewise (ρ.fill (fun _ ↦ false)) y)) z
        ≤ #(T \ ρ.support) := certificateComplexityAt_le hT.restrict
    _ ≤ #T := card_le_card sdiff_subset
    _ = certificateComplexityAt f _ := hTcard
    _ ≤ certificateComplexity f := certificateComplexityAt_le_certificateComplexity f _

/-- Restricting preserves low-degree membership. -/
theorem comp_fill_mem_lowDegree {p : BitString n → ℝ} {D : ℕ} (hp : p ∈ lowDegree ℝ (Fin n) D)
    (ρ : BitString.PartialAssignment (Fin n)) :
    (fun x ↦ p (ρ.fill x)) ∈ lowDegree ℝ (Fin n) D := by
  refine comp_mem_lowDegree (φ := ρ.fill) (fun i ↦ ?_) hp
  cases h : ρ i with
  | none =>
    have hfun : (fun x : BitString n ↦ bitVal ℝ (ρ.fill x i)) = fun x ↦ bitVal ℝ (x i) :=
      funext fun x ↦ by simp [PartialAssignment.fill_of_eq_none h]
    rw [hfun]
    exact bitVal_mem_lowDegree i
  | some b =>
    have hfun : (fun x : BitString n ↦ bitVal ℝ (ρ.fill x i)) = fun _ ↦ bitVal ℝ b :=
      funext fun x ↦ by simp [PartialAssignment.fill_of_eq_some h]
    rw [hfun]
    exact const_mem_lowDegree 1 _

/-- Restricting does not increase exact degree. -/
theorem degree_comp_fill_le (f : BooleanFunction n) (ρ : BitString.PartialAssignment (Fin n)) :
    degree (f ∘ ρ.fill) ≤ degree f :=
  degree_le_iff_mem_lowDegree.mpr (comp_fill_mem_lowDegree (mem_lowDegree_totalDegree _) ρ)

/-- Restricting does not increase approximate degree. -/
theorem approxDegree_comp_fill_le (ε : ℝ≥0) (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    approxDegree ε (f ∘ ρ.fill) ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact approxDegree_le_of_mem_lowDegree (comp_fill_mem_lowDegree hp ρ)
    fun x ↦ hpf (ρ.fill x)

/-- The Euclidean operator norm of the adjacency matrix of the sensitivity graph is bounded above
by `spectralSensitivity f` (via the real spectral theorem and
`le_spectralSensitivity_of_le_sum`). -/
private theorem opNorm_adjMatrix_sensitivityGraph_le (f : BooleanFunction n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)‖ ≤
      spectralSensitivity f := by
  let M : Matrix (BitString n) (BitString n) ℝ := (sensitivityGraph f).adjMatrix ℝ
  have hM : M.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (sensitivityGraph f).isSymm_adjMatrix
  let b := hM.eigenvectorBasis
  have heig (k : BitString n) : |hM.eigenvalues k| ≤ spectralSensitivity f := by
    let v : BitString n → ℝ := fun x ↦ |(b k).ofLp x|
    have hv : 0 ≤ v := fun x ↦ abs_nonneg _
    have hv0 : v ≠ 0 := fun h ↦ by
      have h0 : b k = 0 := by
        ext x
        have := congrFun h x
        simpa [v] using this
      have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
      rw [h0, norm_zero] at h1
      norm_num at h1
    refine le_spectralSensitivity_of_le_sum hv hv0 fun x ↦ ?_
    have hmul := congrFun (hM.mulVec_eigenvectorBasis k) x
    rw [adjMatrix_sensitivityGraph_mulVec_apply] at hmul
    calc
      |hM.eigenvalues k| * v x = |hM.eigenvalues k * (b k).ofLp x| := (abs_mul _ _).symm
      _ = |∑ i ∈ sensitiveCoords f x, (b k).ofLp (Function.update x i (!x i))| := by
            rw [show hM.eigenvalues k * (b k).ofLp x =
              (hM.eigenvalues k • (hM.eigenvectorBasis k).ofLp) x from rfl, ← hmul]
      _ ≤ ∑ i ∈ sensitiveCoords f x, v (Function.update x i (!x i)) :=
            Finset.abs_sum_le_sum_abs _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (spectralSensitivity_nonneg f) fun z ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M z‖ ^ 2 ≤ (spectralSensitivity f * ‖z‖) ^ 2 := by
    have hrepr : z = ∑ k, (b.repr z).ofLp k • b k := by
      simpa only [b.repr_apply_apply] using (b.sum_repr' z).symm
    have hAz : Matrix.toEuclideanCLM (𝕜 := ℝ) M z =
        ∑ k, (hM.eigenvalues k * (b.repr z).ofLp k) • b k := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      have hbk : Matrix.toEuclideanCLM (𝕜 := ℝ) M (b k) = hM.eigenvalues k • b k := by
        ext x
        exact congrFun (hM.mulVec_eigenvectorBasis k) x
      rw [hbk, smul_smul, mul_comm]
    have hnorm_sum (c : BitString n → ℝ) : ‖∑ k, c k • b k‖ ^ 2 = ∑ k, c k ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun k _ ↦ ?_
      have hcoord : (b.repr (∑ j, c j • b j)).ofLp k = c k := by
        rw [b.repr_apply_apply, inner_sum]
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
        · intro j _ hjk
          rw [inner_smul_right, b.orthonormal.2 (Ne.symm hjk), mul_zero]
        · simp
      rw [hcoord]
    have hnorm_z : ‖z‖ ^ 2 = ∑ k, (b.repr z).ofLp k ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
    rw [hAz, hnorm_sum, mul_pow, hnorm_z, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [mul_pow]
    have hk : hM.eigenvalues k ^ 2 ≤ spectralSensitivity f ^ 2 := by
      rw [← sq_abs (hM.eigenvalues k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig k) 2
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg (spectralSensitivity_nonneg f) (norm_nonneg z))

/-- Restricting does not increase spectral sensitivity. -/
theorem spectralSensitivity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    spectralSensitivity (f ∘ ρ.fill) ≤ spectralSensitivity f := by
  refine spectralSensitivity_le_of_forall_sum_le (spectralSensitivity_nonneg f)
    fun u w hu hw hu1 hw1 ↦ ?_
  -- Group inputs by their fixed-coordinate projection `a : ρ.support → Bool`.
  let proj : BitString n → (ρ.support → Bool) := fun z i ↦ z i.1
  let fiber (a : ρ.support → Bool) : Finset (BitString n) := univ.filter fun z ↦ proj z = a
  have hfiber_inj (a : ρ.support → Bool) :
      Set.InjOn ρ.fill (fiber a : Set (BitString n)) := by
    intro x hx y hy hxy
    funext i
    by_cases hi : i ∈ ρ.support
    · have hx' := congrFun (mem_filter.mp hx).2 ⟨i, hi⟩
      have hy' := congrFun (mem_filter.mp hy).2 ⟨i, hi⟩
      exact hx'.trans hy'.symm
    · have hnone : ρ i = none := by
        cases h : ρ i with
        | none => rfl
        | some b => exact absurd (PartialAssignment.mem_support.mpr (by simp [h])) hi
      have := congrFun hxy i
      rwa [PartialAssignment.fill_of_eq_none hnone,
        PartialAssignment.fill_of_eq_none hnone] at this
  -- On each fiber, push `u` and `w` forward along the injective map `ρ.fill`.
  have hfiber_bound (a : ρ.support → Bool) :
      ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z, u z * w (Function.update z i (!z i)) ≤
        spectralSensitivity f * √(∑ z ∈ fiber a, u z ^ 2) * √(∑ z ∈ fiber a, w z ^ 2) := by
    let u' : BitString n → ℝ := fun y ↦ ∑ z ∈ (fiber a).filter (fun z ↦ ρ.fill z = y), u z
    let w' : BitString n → ℝ := fun y ↦ ∑ z ∈ (fiber a).filter (fun z ↦ ρ.fill z = y), w z
    have hu'_apply (z : BitString n) (hz : z ∈ fiber a) : u' (ρ.fill z) = u z := by
      simp only [u']
      rw [sum_eq_single z]
      · intro z' hz' hne
        exact absurd (hfiber_inj a (mem_filter.mp hz').1 hz (mem_filter.mp hz').2) hne
      · intro hnot
        exact absurd (by simp [hz]) hnot
    have hw'_apply (z : BitString n) (hz : z ∈ fiber a) : w' (ρ.fill z) = w z := by
      simp only [w']
      rw [sum_eq_single z]
      · intro z' hz' hne
        exact absurd (hfiber_inj a (mem_filter.mp hz').1 hz (mem_filter.mp hz').2) hne
      · intro hnot
        exact absurd (by simp [hz]) hnot
    have hu'_nonneg (y : BitString n) : 0 ≤ u' y := sum_nonneg fun z _ ↦ hu z
    have hw'_nonneg (y : BitString n) : 0 ≤ w' y := sum_nonneg fun z _ ↦ hw z
    have hu'_sq : ∑ y : BitString n, u' y ^ 2 = ∑ z ∈ fiber a, u z ^ 2 := by
      have hsupp : ∀ y, y ∉ (fiber a).image ρ.fill → u' y ^ 2 = 0 := fun y hy ↦ by
        have hempty : (fiber a).filter (fun z ↦ ρ.fill z = y) = ∅ := by
          ext z
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hz hzy
          exact hy (mem_image.mpr ⟨z, hz, hzy⟩)
        simp [u', hempty]
      rw [← sum_subset (subset_univ ((fiber a).image ρ.fill)) fun y _ hy ↦ hsupp y hy,
        sum_image (hfiber_inj a)]
      exact sum_congr rfl fun z hz ↦ by rw [hu'_apply z hz]
    have hw'_sq : ∑ y : BitString n, w' y ^ 2 = ∑ z ∈ fiber a, w z ^ 2 := by
      have hsupp : ∀ y, y ∉ (fiber a).image ρ.fill → w' y ^ 2 = 0 := fun y hy ↦ by
        have hempty : (fiber a).filter (fun z ↦ ρ.fill z = y) = ∅ := by
          ext z
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hz hzy
          exact hy (mem_image.mpr ⟨z, hz, hzy⟩)
        simp [w', hempty]
      rw [← sum_subset (subset_univ ((fiber a).image ρ.fill)) fun y _ hy ↦ hsupp y hy,
        sum_image (hfiber_inj a)]
      exact sum_congr rfl fun z hz ↦ by rw [hw'_apply z hz]
    have hstep :
        ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z,
          u z * w (Function.update z i (!z i)) ≤
        ∑ y : BitString n, ∑ i ∈ sensitiveCoords f y,
          u' y * w' (Function.update y i (!y i)) := by
      calc
        ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z,
            u z * w (Function.update z i (!z i))
          ≤ ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords f (ρ.fill z),
              u' (ρ.fill z) * w' (Function.update (ρ.fill z) i (!(ρ.fill z i))) := by
            refine sum_le_sum fun z hz ↦ ?_
            have hsub : sensitiveCoords (f ∘ ρ.fill) z ⊆ sensitiveCoords f (ρ.fill z) :=
              fun i hi ↦ mem_sensitiveCoords.mpr
                ((isSensitiveCoord_comp_fill_iff f ρ z i).mp (mem_sensitiveCoords.mp hi)).2
            refine (sum_congr rfl fun i hi ↦ ?_).trans_le
              (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                mul_nonneg (hu'_nonneg _) (hw'_nonneg _))
            have hfree : i ∈ ρ.free :=
              ((isSensitiveCoord_comp_fill_iff f ρ z i).mp (mem_sensitiveCoords.mp hi)).1
            have hnone : ρ i = none := PartialAssignment.mem_free.mp hfree
            have hupd_mem : Function.update z i (!z i) ∈ fiber a := by
              rw [mem_filter]
              refine ⟨mem_univ _, funext fun ⟨j, hj⟩ ↦ ?_⟩
              have hji : j ≠ i := fun h ↦ by
                subst h
                exact absurd (PartialAssignment.mem_support.mp hj) (by simp [hnone])
              simpa [proj, Function.update_of_ne hji] using congrFun (mem_filter.mp hz).2 ⟨j, hj⟩
            have hfill_upd : ρ.fill (Function.update z i (!z i)) =
                Function.update (ρ.fill z) i (!(ρ.fill z i)) := by
              rw [PartialAssignment.fill_update_of_eq_none hnone,
                PartialAssignment.fill_of_eq_none hnone]
            rw [hu'_apply z hz, ← hfill_upd, hw'_apply _ hupd_mem]
        _ = ∑ y ∈ (fiber a).image ρ.fill, ∑ i ∈ sensitiveCoords f y,
              u' y * w' (Function.update y i (!y i)) :=
            (sum_image (f := fun y ↦ ∑ i ∈ sensitiveCoords f y,
              u' y * w' (Function.update y i (!y i))) (hfiber_inj a)).symm
        _ ≤ ∑ y : BitString n, ∑ i ∈ sensitiveCoords f y,
              u' y * w' (Function.update y i (!y i)) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
              sum_nonneg fun _ _ ↦ mul_nonneg (hu'_nonneg _) (hw'_nonneg _)
    -- Bound the bilinear form by `‖A_f‖ ‖u'‖ ‖w'‖`.
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)
    let eu : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 u'
    let ew : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 w'
    have hnorm_u : ‖eu‖ = √(∑ z ∈ fiber a, u z ^ 2) := by
      rw [← hu'_sq, ← EuclideanSpace.real_norm_sq_eq eu, Real.sqrt_sq (norm_nonneg eu)]
    have hnorm_w : ‖ew‖ = √(∑ z ∈ fiber a, w z ^ 2) := by
      rw [← hw'_sq, ← EuclideanSpace.real_norm_sq_eq ew, Real.sqrt_sq (norm_nonneg ew)]
    have hbilin :
        ∑ y : BitString n, ∑ i ∈ sensitiveCoords f y, u' y * w' (Function.update y i (!y i)) ≤
          spectralSensitivity f * √(∑ z ∈ fiber a, u z ^ 2) * √(∑ z ∈ fiber a, w z ^ 2) := by
      rw [← inner_toEuclideanCLM_adjMatrix_sensitivityGraph f u' w']
      calc
        inner ℝ eu (A ew) ≤ ‖eu‖ * ‖A ew‖ := real_inner_le_norm eu (A ew)
        _ ≤ ‖eu‖ * (‖A‖ * ‖ew‖) := mul_le_mul_of_nonneg_left (A.le_opNorm ew) (norm_nonneg eu)
        _ ≤ ‖eu‖ * (spectralSensitivity f * ‖ew‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (opNorm_adjMatrix_sensitivityGraph_le f) (norm_nonneg ew))
              (norm_nonneg eu)
        _ = spectralSensitivity f * √(∑ z ∈ fiber a, u z ^ 2) *
              √(∑ z ∈ fiber a, w z ^ 2) := by
            rw [hnorm_u, hnorm_w]; ring
    exact hstep.trans hbilin
  -- Sum over fibers and apply Cauchy–Schwarz.
  have hpart :
      ∑ z : BitString n, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z,
        u z * w (Function.update z i (!z i)) =
      ∑ a : ρ.support → Bool, ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z,
        u z * w (Function.update z i (!z i)) := by
    rw [← sum_fiberwise_of_maps_to (g := proj) (t := univ) fun _ _ ↦ mem_univ _]
  have hu_part : ∑ a : ρ.support → Bool, ∑ z ∈ fiber a, u z ^ 2 = 1 := by
    rw [← hu1]
    exact sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ mem_univ _) _
  have hw_part : ∑ a : ρ.support → Bool, ∑ z ∈ fiber a, w z ^ 2 = 1 := by
    rw [← hw1]
    exact sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ mem_univ _) _
  rw [hpart]
  calc
    ∑ a : ρ.support → Bool, ∑ z ∈ fiber a, ∑ i ∈ sensitiveCoords (f ∘ ρ.fill) z,
        u z * w (Function.update z i (!z i))
      ≤ ∑ a : ρ.support → Bool,
          spectralSensitivity f * √(∑ z ∈ fiber a, u z ^ 2) * √(∑ z ∈ fiber a, w z ^ 2) :=
        sum_le_sum fun a _ ↦ hfiber_bound a
    _ = spectralSensitivity f *
          ∑ a : ρ.support → Bool, √(∑ z ∈ fiber a, u z ^ 2) * √(∑ z ∈ fiber a, w z ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ by ring
    _ ≤ spectralSensitivity f *
          (√(∑ a : ρ.support → Bool, √(∑ z ∈ fiber a, u z ^ 2) ^ 2) *
            √(∑ a : ρ.support → Bool, √(∑ z ∈ fiber a, w z ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _)
          (spectralSensitivity_nonneg f)
    _ = spectralSensitivity f := by
        have hsq_u : ∑ a : ρ.support → Bool, √(∑ z ∈ fiber a, u z ^ 2) ^ 2 = 1 := by
          rw [← hu_part]
          exact sum_congr rfl fun a _ ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hsq_w : ∑ a : ρ.support → Bool, √(∑ z ∈ fiber a, w z ^ 2) ^ 2 = 1 := by
          rw [← hw_part]
          exact sum_congr rfl fun a _ ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [hsq_u, hsq_w, Real.sqrt_one, mul_one, mul_one]

/-- Restricting does not increase randomized decision tree complexity. -/
theorem randomizedComplexity_comp_fill_le (ε : ℝ≥0) (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    randomizedComplexity ε (f ∘ ρ.fill) ≤ randomizedComplexity ε f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  let μ' := RandomizedDecisionTree.mapTree (DecisionTree.restrict ρ) μ
  have hcomp : μ'.Computes ε (f ∘ ρ.fill) := fun x ↦ by
    have herr : μ'.errorProb (f ∘ ρ.fill) x ≤ μ.errorProb f (ρ.fill x) :=
      Convexity.StdSimplex.errorProb_map_le
        (fun t : DecisionTree (Fin n) Bool ↦ t.eval (ρ.fill x) = f (ρ.fill x))
        (fun t : DecisionTree (Fin n) Bool ↦ t.eval x = (f ∘ ρ.fill) x)
        (DecisionTree.restrict ρ) μ fun t ht ↦ by
          change (t.restrict ρ).eval x = f (ρ.fill x)
          rw [DecisionTree.eval_restrict]
          exact ht
    exact herr.trans (hμ (ρ.fill x))
  have hdepth : μ'.depth ≤ μ.depth := by
    have := RandomizedDecisionTree.depth_mapTree_le (DecisionTree.restrict ρ) μ (d := 0)
      fun t ↦ by simpa using DecisionTree.depth_restrict_le ρ t
    simpa using this
  exact (randomizedComplexity_le_depth hcomp).trans (hdepth.trans hd.le)

end RestrictionHelpers

/-! ### Fractional Block Sensitivity (`defi:fbs`, `lem:s-bs-c-relation`) -/

section FractionalBlockSensitivity

variable {n : ℕ}

/-- The finset of sensitive blocks of `f` at `x` (`\mathcal{W}(f, x)` in `defi:fbs`). -/
def sensitiveBlocks (f : BooleanFunction n) (x : BitString n) : Finset (Block n) :=
  univ.filter (IsSensitiveBlock f x)

/-- Membership in `sensitiveBlocks`. -/
@[simp] theorem mem_sensitiveBlocks {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    B ∈ sensitiveBlocks f x ↔ IsSensitiveBlock f x B := by
  simp [sensitiveBlocks]

/-- Feasibility predicate for the fractional block sensitivity linear program at `(f, x)`
(`defi:fbs`). -/
def IsFractionalBlockWeight (f : BooleanFunction n) (x : BitString n) (w : Block n → ℝ) : Prop :=
  (∀ B ∈ sensitiveBlocks f x, 0 ≤ w B ∧ w B ≤ 1) ∧
    ∀ i : Fin n, ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ i ∈ B), w B ≤ 1

/-- Nonnegativity of a feasible fractional block weight on sensitive blocks. -/
theorem IsFractionalBlockWeight.nonneg {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockWeight f x w) {B : Block n}
    (hB : B ∈ sensitiveBlocks f x) : 0 ≤ w B :=
  (hw.1 B hB).1

/-- Per-coordinate capacity bound of a feasible fractional block weight. -/
theorem IsFractionalBlockWeight.coord_le {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockWeight f x w) (i : Fin n) :
    ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ i ∈ B), w B ≤ 1 :=
  hw.2 i

/-- The zero weight function is always feasible. -/
theorem isFractionalBlockWeight_zero (f : BooleanFunction n) (x : BitString n) :
    IsFractionalBlockWeight f x 0 :=
  ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩

/-- Any feasible fractional block weight sums to at most the size of any certificate at `x`. -/
theorem sum_le_card_of_isFractionalBlockWeight {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockWeight f x w) {S : Finset (Fin n)}
    (hS : IsCertificate f x S) :
    ∑ B ∈ sensitiveBlocks f x, w B ≤ #S := by
  calc
    ∑ B ∈ sensitiveBlocks f x, w B
      ≤ ∑ B ∈ sensitiveBlocks f x, ∑ i ∈ S, if i ∈ B then w B else 0 := by
        refine sum_le_sum fun B hB ↦ ?_
        obtain ⟨i₀, hi₀⟩ := sensitiveBlock_inter_nonempty (mem_sensitiveBlocks.mp hB) hS
        obtain ⟨hi₀B, hi₀S⟩ := mem_inter.mp hi₀
        have hw0 : 0 ≤ w B := (hw.1 B hB).1
        calc
          w B = (if i₀ ∈ B then w B else 0) := by simp [hi₀B]
          _ ≤ ∑ i ∈ S, if i ∈ B then w B else 0 :=
            single_le_sum (f := fun i ↦ if i ∈ B then w B else 0)
              (fun i _ ↦ by split_ifs <;> linarith) hi₀S
    _ = ∑ i ∈ S, ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ i ∈ B), w B := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_filter]
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i _ ↦ hw.2 i
    _ = #S := by simp

/-- The fractional block sensitivity of `f` at `x`, denoted `fbs(f, x)` (`defi:fbs`). -/
noncomputable def fractionalBlockSensitivityAt (f : BooleanFunction n) (x : BitString n) : ℝ :=
  sSup { s : ℝ | ∃ w, IsFractionalBlockWeight f x w ∧ s = ∑ B ∈ sensitiveBlocks f x, w B }

/-- The feasible objective set for `fbs(f, x)` is nonempty. -/
theorem fbsSet_nonempty (f : BooleanFunction n) (x : BitString n) :
    { s : ℝ | ∃ w, IsFractionalBlockWeight f x w ∧
      s = ∑ B ∈ sensitiveBlocks f x, w B }.Nonempty :=
  ⟨0, 0, isFractionalBlockWeight_zero f x, by simp⟩

/-- The feasible objective set for `fbs(f, x)` is bounded above by any certificate size. -/
theorem fbsSet_bddAbove (f : BooleanFunction n) (x : BitString n) :
    BddAbove { s : ℝ | ∃ w, IsFractionalBlockWeight f x w ∧
      s = ∑ B ∈ sensitiveBlocks f x, w B } :=
  ⟨(n : ℝ), by
    rintro s ⟨w, hw, rfl⟩
    simpa using sum_le_card_of_isFractionalBlockWeight hw (isCertificate_univ f x)⟩

/-- Lower-bound rule for `fbs(f, x)`. -/
theorem sum_le_fractionalBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockWeight f x w) :
    ∑ B ∈ sensitiveBlocks f x, w B ≤ fractionalBlockSensitivityAt f x :=
  le_csSup (fbsSet_bddAbove f x) ⟨w, hw, rfl⟩

/-- Upper-bound rule for `fbs(f, x)`. -/
theorem fractionalBlockSensitivityAt_le {f : BooleanFunction n} {x : BitString n} {c : ℝ}
    (hc : ∀ w, IsFractionalBlockWeight f x w → ∑ B ∈ sensitiveBlocks f x, w B ≤ c) :
    fractionalBlockSensitivityAt f x ≤ c :=
  csSup_le (fbsSet_nonempty f x) fun _ ⟨w, hw, hs⟩ ↦ hs ▸ hc w hw

/-- `fbs(f, x)` is nonnegative. -/
theorem fractionalBlockSensitivityAt_nonneg (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  simpa using sum_le_fractionalBlockSensitivityAt (isFractionalBlockWeight_zero f x)

/-- Pointwise lower bound: `bs(f, x) ≤ fbs(f, x)`. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) :
    (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  rw [blockSensitivityAt, hFcard]
  rw [mem_sensitiveFamilies] at hF
  let w : Block n → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hw : IsFractionalBlockWeight f x w := by
    refine ⟨fun B _ ↦ by simp only [w]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    have hcard_le : #((sensitiveBlocks f x).filter (fun B ↦ i ∈ B) ∩ F) ≤ 1 := by
      refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦ ?_
      by_contra hne
      have hB₁F : B₁ ∈ F := (mem_inter.mp hB₁).2
      have hB₂F : B₂ ∈ F := (mem_inter.mp hB₂).2
      have hi₁ : i ∈ B₁ := (mem_filter.mp (mem_inter.mp hB₁).1).2
      have hi₂ : i ∈ B₂ := (mem_filter.mp (mem_inter.mp hB₂).1).2
      exact disjoint_left.mp (hF.2 hB₁F hB₂F hne) hi₁ hi₂
    have hsum :
        ∑ B ∈ (sensitiveBlocks f x).filter (fun B ↦ i ∈ B), w B =
          (#((sensitiveBlocks f x).filter (fun B ↦ i ∈ B) ∩ F) : ℝ) := by
      simp only [w, sum_boole, filter_mem_eq_inter]
    rw [hsum]
    exact_mod_cast hcard_le
  have hFsub : F ⊆ sensitiveBlocks f x := fun B hB ↦ mem_sensitiveBlocks.mpr (hF.1 B hB)
  have hsumF : ∑ B ∈ sensitiveBlocks f x, w B = (#F : ℝ) := by
    simp only [w, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hFsub]
  rw [← hsumF]
  exact sum_le_fractionalBlockSensitivityAt hw

/-- Pointwise upper bound: `fbs(f, x) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt (f : BooleanFunction n)
    (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ certificateComplexityAt f x := by
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  rw [← hScard]
  exact fractionalBlockSensitivityAt_le fun _ hw ↦ sum_le_card_of_isFractionalBlockWeight hw hS

/-- The fractional block sensitivity `fbs(f) = max_x fbs(f, x)` (`defi:fbs`). -/
noncomputable def fractionalBlockSensitivity (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)

/-- `fbs(f, x) ≤ fbs(f)`. -/
theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity (f : BooleanFunction n)
    (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  Finset.le_sup' (fractionalBlockSensitivityAt f) (mem_univ x)

/-- Upper-bound rule for `fbs(f)`. -/
theorem fractionalBlockSensitivity_le {f : BooleanFunction n} {c : ℝ}
    (hc : ∀ x, fractionalBlockSensitivityAt f x ≤ c) :
    fractionalBlockSensitivity f ≤ c :=
  Finset.sup'_le _ _ fun x _ ↦ hc x

/-- `fbs(f)` is nonnegative. -/
theorem fractionalBlockSensitivity_nonneg (f : BooleanFunction n) :
    0 ≤ fractionalBlockSensitivity f :=
  (fractionalBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f _)

/-- `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  rw [blockSensitivity, hx]
  exact (blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ certificateComplexity f :=
  fractionalBlockSensitivity_le fun x ↦
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
      (Nat.cast_le.mpr (certificateComplexityAt_le_certificateComplexity f x))

/-- `fbs(f) ≤ n`. -/
theorem fractionalBlockSensitivity_le_card (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ n :=
  (fractionalBlockSensitivity_le_certificateComplexity f).trans
    (Nat.cast_le.mpr (certificateComplexity_le_card f))

/-- **Lemma `lem:minimal-sens-block`** (Nisan 1989): every minimal sensitive block at `x` has size
at most `s(f)`. -/
theorem minimalSensitiveBlock_card_le_sensitivity {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsMinimalSensitiveBlock f x B) :
    #B ≤ sensitivity f :=
  hB.card_le_sensitivity

/-- **Lemma `lem:s-bs-c-relation`** (Nisan 1989, Tal 2013):
`s(f) ≤ bs(f) ≤ fbs(f) ≤ C(f) ≤ bs(f) s(f)`. -/
theorem s_bs_fbs_cert_relations (f : BooleanFunction n) :
    (sensitivity f : ℝ) ≤ blockSensitivity f ∧
      (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f ∧
      fractionalBlockSensitivity f ≤ certificateComplexity f ∧
      (certificateComplexity f : ℝ) ≤ blockSensitivity f * sensitivity f := by
  refine ⟨Nat.cast_le.mpr (sensitivity_le_blockSensitivity f),
    blockSensitivity_le_fractionalBlockSensitivity f,
    fractionalBlockSensitivity_le_certificateComplexity f, ?_⟩
  rw [mul_comm]
  exact_mod_cast certificateComplexity_le_sensitivity_mul_blockSensitivity f

/-- Restricting does not increase fractional block sensitivity. -/
theorem fractionalBlockSensitivity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    fractionalBlockSensitivity (f ∘ ρ.fill) ≤ fractionalBlockSensitivity f := by
  refine fractionalBlockSensitivity_le fun z ↦ ?_
  refine (fractionalBlockSensitivityAt_le fun w hw ↦ ?_).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f (ρ.fill z))
  let Wz := sensitiveBlocks (f ∘ ρ.fill) z
  let Wf := sensitiveBlocks f (ρ.fill z)
  let proj : Block n → Block n := fun B ↦ B ∩ ρ.free
  have hmaps : ∀ B ∈ Wz, proj B ∈ Wf := fun B hB ↦
    mem_sensitiveBlocks.mpr ((isSensitiveBlock_comp_fill_iff f ρ z B).mp
      (mem_sensitiveBlocks.mp hB))
  let w' : Block n → ℝ := fun B' ↦ ∑ B ∈ Wz.filter (fun B ↦ proj B = B'), w B
  have hw'_nonneg (B' : Block n) : 0 ≤ w' B' :=
    sum_nonneg fun B hB ↦ (hw.1 B (mem_filter.mp hB).1).1
  have hw'_coord (i : Fin n) : ∑ B' ∈ Wf.filter (fun B' ↦ i ∈ B'), w' B' ≤ 1 := by
    by_cases hi : i ∈ ρ.free
    · have heq :
          ∑ B' ∈ Wf.filter (fun B' ↦ i ∈ B'), w' B' =
            ∑ B ∈ Wz.filter (fun B ↦ i ∈ B), w B := by
        simp only [w']
        rw [← sum_fiberwise_of_maps_to (g := proj) (t := Wf.filter (fun B' ↦ i ∈ B'))
          (fun B hB ↦ mem_filter.mpr
            ⟨hmaps B (mem_filter.mp hB).1, mem_inter.mpr ⟨(mem_filter.mp hB).2, hi⟩⟩)]
        refine sum_congr rfl fun B' hB' ↦ sum_congr ?_ fun _ _ ↦ rfl
        ext B
        simp only [mem_filter]
        refine ⟨fun ⟨hBW, hp⟩ ↦ ⟨⟨hBW, ?_⟩, hp⟩, fun ⟨⟨hBW, _⟩, hp⟩ ↦ ⟨hBW, hp⟩⟩
        have hiB' : i ∈ B' := (mem_filter.mp hB').2
        rw [← hp] at hiB'
        exact (mem_inter.mp hiB').1
      rw [heq]
      exact hw.2 i
    · have hzero : ∑ B' ∈ Wf.filter (fun B' ↦ i ∈ B'), w' B' = 0 := by
        refine sum_eq_zero fun B' hB' ↦ sum_eq_zero fun B hB ↦ ?_
        have hiB' : i ∈ B' := (mem_filter.mp hB').2
        rw [← (mem_filter.mp hB).2] at hiB'
        exact absurd (mem_inter.mp hiB').2 hi
      rw [hzero]
      exact zero_le_one
  have hw' : IsFractionalBlockWeight f (ρ.fill z) w' := by
    refine ⟨fun B' hB' ↦ ⟨hw'_nonneg B', ?_⟩, hw'_coord⟩
    obtain ⟨i, hi⟩ := (mem_sensitiveBlocks.mp hB').nonempty
    calc
      w' B' ≤ ∑ B'' ∈ Wf.filter (fun B'' ↦ i ∈ B''), w' B'' :=
        single_le_sum (fun B'' _ ↦ hw'_nonneg B'') (mem_filter.mpr ⟨hB', hi⟩)
      _ ≤ 1 := hw'_coord i
  have hsum_eq : ∑ B ∈ Wz, w B = ∑ B' ∈ Wf, w' B' :=
    (sum_fiberwise_of_maps_to hmaps w).symm
  rw [hsum_eq]
  exact sum_le_fractionalBlockSensitivityAt hw'

/-- Negating the output of `f` leaves `fbs(f)` unchanged. -/
theorem fractionalBlockSensitivity_not (f : BooleanFunction n) :
    fractionalBlockSensitivity (fun x ↦ !f x) = fractionalBlockSensitivity f := by
  have hsb (x : BitString n) :
      sensitiveBlocks (fun y ↦ !f y) x = sensitiveBlocks f x := by
    ext B
    simp [sensitiveBlocks]
  have hpt (x : BitString n) :
      fractionalBlockSensitivityAt (fun y ↦ !f y) x = fractionalBlockSensitivityAt f x := by
    simp only [fractionalBlockSensitivityAt, IsFractionalBlockWeight, hsb]
  simp only [fractionalBlockSensitivity, funext hpt]

end FractionalBlockSensitivity

/-! ### Zero-Error Randomized Decision Trees (`defi:rdt`, `fact:q-r-d-relations`) -/

section ZeroErrorRandomized

variable {n : ℕ}

/-- A randomized decision tree with outputs in `Option Bool` (`none` representing "don't know")
computes `f` with zero error (`defi:rdt`) if it never gives an incorrect answer and outputs `none`
with probability at most `1/2` on every input. -/
def ZeroErrorComputes (μ : RandomizedDecisionTree (Fin n) (Option Bool))
    (f : BooleanFunction n) : Prop :=
  (∀ t ∈ μ.weights.support, ∀ x b, t.eval x = some b → b = f x) ∧
    ∀ x, μ.errorProb (fun y ↦ some (f y)) x ≤ 1 / 2

/-- Zero-error randomized decision tree complexity `R₀(f)` (`defi:rdt`). -/
noncomputable def zeroErrorRandComplexity (f : BooleanFunction n) : ℕ :=
  sInf { d : ℕ | ∃ μ : RandomizedDecisionTree (Fin n) (Option Bool),
    ZeroErrorComputes μ f ∧ μ.depth ≤ d }

/-- Every deterministic decision tree computing `f` yields a zero-error randomized tree of the
same depth. -/
theorem exists_zeroErrorComputes_depth_le (f : BooleanFunction n) :
    ∃ μ : RandomizedDecisionTree (Fin n) (Option Bool),
      ZeroErrorComputes μ f ∧ μ.depth ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  let μ : RandomizedDecisionTree (Fin n) (Option Bool) :=
    Convexity.StdSimplex.single (t.map some)
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · intro s hs x b hsb
    have hseq : s = t.map some := by
      have hmem := Finsupp.support_single_subset hs
      exact Finset.mem_singleton.mp hmem
    subst hseq
    simp only [DecisionTree.eval_map, ht x, Option.some.injEq] at hsb
    exact hsb.symm
  · intro x
    have hcomp : (t.map some).Computes (fun y ↦ some (f y)) := fun y ↦ by
      simp [DecisionTree.eval_map, ht y]
    exact RandomizedDecisionTree.computes_single hcomp (by norm_num) x
  · rw [RandomizedDecisionTree.depth_single, DecisionTree.depth_map, hd]

/-- `R₀(f) ≤ D(f)`. -/
theorem zeroErrorRandComplexity_le_complexity (f : BooleanFunction n) :
    zeroErrorRandComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨μ, hμ, hd⟩ := exists_zeroErrorComputes_depth_le f
  exact Nat.sInf_le ⟨μ, hμ, hd⟩

/-- `R₀(f) ≤ n`. -/
theorem zeroErrorRandComplexity_le_card (f : BooleanFunction n) :
    zeroErrorRandComplexity f ≤ n :=
  (zeroErrorRandComplexity_le_complexity f).trans
    ((DecisionTree.complexity_le_card f).trans_eq (Fintype.card_fin n))

/-- `R₀(f)` is attained by some zero-error randomized decision tree. -/
theorem exists_zeroErrorComputes_depth_le_zeroErrorRandComplexity (f : BooleanFunction n) :
    ∃ μ : RandomizedDecisionTree (Fin n) (Option Bool),
      ZeroErrorComputes μ f ∧ μ.depth ≤ zeroErrorRandComplexity f := by
  obtain ⟨μ, hμ, hd⟩ := exists_zeroErrorComputes_depth_le f
  exact Nat.sInf_mem (s := { d : ℕ | ∃ μ : RandomizedDecisionTree (Fin n) (Option Bool),
    ZeroErrorComputes μ f ∧ μ.depth ≤ d }) ⟨DecisionTree.complexity f, μ, hμ, hd⟩

/-- Replacing "don't know" (`none`) by an unbiased coin flip converts a zero-error randomized tree
into a bounded-error randomized tree of the same depth with error at most `1/4 ≤ 1/3`, giving
`R(f) ≤ R₀(f)`. -/
theorem randomizedComplexity_le_zeroErrorRandComplexity (f : BooleanFunction n) :
    randomizedComplexity (1 / 3) f ≤ zeroErrorRandComplexity f := by
  classical
  obtain ⟨μ, hμ, hd⟩ := exists_zeroErrorComputes_depth_le_zeroErrorRandComplexity f
  let μ₀ : RandomizedDecisionTree (Fin n) Bool :=
    RandomizedDecisionTree.mapOutput (fun o ↦ o.getD false) μ
  let μ₁ : RandomizedDecisionTree (Fin n) Bool :=
    RandomizedDecisionTree.mapOutput (fun o ↦ o.getD true) μ
  let ν : RandomizedDecisionTree (Fin n) Bool :=
    Convexity.convexCombPair (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      μ₀ μ₁
  have hν_weights : ν.weights = (1 / 2 : ℝ) • μ₀.weights + (1 / 2 : ℝ) • μ₁.weights :=
    Convexity.StdSimplex.weights_convexCombPair μ₀ μ₁ (1 / 2 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
  have hdepth : ν.depth ≤ μ.depth := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro t ht
    have hsub : ν.weights.support ⊆ μ₀.weights.support ∪ μ₁.weights.support := by
      intro s hs
      have hne : ν.weights s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hmix : ν.weights s = (1 / 2 : ℝ) * μ₀.weights s + (1 / 2 : ℝ) * μ₁.weights s := by
        rw [hν_weights]; rfl
      rw [hmix] at hne
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have h0 : μ₀.weights s = 0 := Finsupp.notMem_support_iff.mp hnot.1
      have h1 : μ₁.weights s = 0 := Finsupp.notMem_support_iff.mp hnot.2
      exact hne (by simp [h0, h1])
    rcases mem_union.mp (hsub ht) with h0 | h1
    · exact (RandomizedDecisionTree.depth_le_depth h0).trans
        (RandomizedDecisionTree.depth_mapOutput_le _ μ)
    · exact (RandomizedDecisionTree.depth_le_depth h1).trans
        (RandomizedDecisionTree.depth_mapOutput_le _ μ)
  have herr_sum (x : BitString n) :
      μ₀.errorProb f x + μ₁.errorProb f x = μ.errorProb (fun y ↦ some (f y)) x := by
    have hmap_err (c : Bool) :
        (RandomizedDecisionTree.mapOutput (fun o ↦ o.getD c) μ).errorProb f x =
          μ.weights.sum fun t w ↦
            w * if (t.eval x).getD c = f x then (0 : ℝ) else 1 := by
      rw [RandomizedDecisionTree.errorProb_eq_sum]
      change (μ.weights.mapDomain (DecisionTree.map fun o ↦ o.getD c)).sum _ = _
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      refine Finsupp.sum_congr fun t _ ↦ ?_
      simp [DecisionTree.eval_map]
    rw [hmap_err false, hmap_err true, RandomizedDecisionTree.errorProb_eq_sum]
    simp only [Finsupp.sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    cases hev : t.eval x with
    | none =>
      cases f x <;> simp
    | some b =>
      have hbf : b = f x := hμ.1 t ht x b hev
      subst hbf
      simp
  have hcomp : ν.Computes ((1 / 3 : ℝ≥0) : ℝ) f := fun x ↦ by
    rw [RandomizedDecisionTree.errorProb_eq_sum]
    have hmix_sum :
        ν.weights.sum (fun t w ↦ w * if t.eval x = f x then (0 : ℝ) else 1) =
          (1 / 2 : ℝ) * μ₀.errorProb f x + (1 / 2 : ℝ) * μ₁.errorProb f x := by
      rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum,
        hν_weights]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _,
        Finsupp.sum_smul_index' (fun _ ↦ zero_mul _),
        Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
      simp only [Finsupp.sum, mul_sum, smul_eq_mul, mul_assoc]
    rw [hmix_sum]
    have hle := hμ.2 x
    have hsum := herr_sum x
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  exact (randomizedComplexity_le_depth hcomp).trans (hdepth.trans hd)

/-- Restricting does not increase zero-error randomized decision tree complexity `R₀`. -/
theorem zeroErrorRandComplexity_comp_fill_le (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    zeroErrorRandComplexity (f ∘ ρ.fill) ≤ zeroErrorRandComplexity f := by
  obtain ⟨μ, hμ, hd⟩ := exists_zeroErrorComputes_depth_le_zeroErrorRandComplexity f
  let μ' := RandomizedDecisionTree.mapTree (DecisionTree.restrict ρ) μ
  have hzero : ZeroErrorComputes μ' (f ∘ ρ.fill) := by
    refine ⟨?_, ?_⟩
    · intro s hs x b hsb
      obtain ⟨t, ht, rfl⟩ := RandomizedDecisionTree.exists_of_mem_support_mapTree hs
      rw [DecisionTree.eval_restrict] at hsb
      exact hμ.1 t ht (ρ.fill x) b hsb
    · intro x
      have herr : μ'.errorProb (fun y ↦ some ((f ∘ ρ.fill) y)) x ≤
          μ.errorProb (fun y ↦ some (f y)) (ρ.fill x) :=
        Convexity.StdSimplex.errorProb_map_le
          (fun t : DecisionTree (Fin n) (Option Bool) ↦ t.eval (ρ.fill x) = some (f (ρ.fill x)))
          (fun t : DecisionTree (Fin n) (Option Bool) ↦ t.eval x = some ((f ∘ ρ.fill) x))
          (DecisionTree.restrict ρ) μ fun t ht ↦ by
            change (t.restrict ρ).eval x = some (f (ρ.fill x))
            rw [DecisionTree.eval_restrict]
            exact ht
      exact herr.trans (hμ.2 (ρ.fill x))
  have hdepth : μ'.depth ≤ μ.depth := by
    have := RandomizedDecisionTree.depth_mapTree_le (DecisionTree.restrict ρ) μ (d := 0)
      fun t ↦ by simpa using DecisionTree.depth_restrict_le ρ t
    simpa using this
  exact (Nat.sInf_le ⟨μ', hzero, hdepth.trans hd⟩)

end ZeroErrorRandomized

/-! ### Boolean Function Composition (`defi:composition`) -/

section Composition

/-- Disjoint composition `f ∘ g : {0,1}^{n·m} → {0,1}` of Boolean functions `f : {0,1}^n → {0,1}`
and `g : {0,1}^m → {0,1}` (`defi:composition`). -/
@[expose] def compose {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x ↦ f fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j))

/-- Evaluating the `i`-th input block of `x : BitString (n * m)`. -/
@[expose] def blockSlice {n m : ℕ} (x : BitString (n * m)) (i : Fin n) : BitString m :=
  fun j ↦ x (finProdFinEquiv (i, j))

/-- Coordinate-wise evaluation of `blockSlice x i`. -/
theorem blockSlice_apply {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) :
    blockSlice x i j = x (finProdFinEquiv (i, j)) :=
  rfl

/-- `compose f g x = f (fun i ↦ g (blockSlice x i))`. -/
theorem compose_apply {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (x : BitString (n * m)) :
    compose f g x = f fun i ↦ g (blockSlice x i) :=
  rfl

/-- Updating a coordinate in block `i` updates only `blockSlice x i`. -/
theorem blockSlice_update_self {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m)
    (b : Bool) :
    blockSlice (Function.update x (finProdFinEquiv (i, j)) b) i =
      Function.update (blockSlice x i) j b := by
  funext j'
  simp only [blockSlice]
  by_cases hj : j' = j
  · subst hj; simp
  · have hne : finProdFinEquiv (i, j') ≠ finProdFinEquiv (i, j) := fun h ↦
      hj (congrArg Prod.snd (finProdFinEquiv.injective h))
    rw [Function.update_of_ne hne, Function.update_of_ne hj]
    rfl

/-- Updating a coordinate in block `i` leaves every other block unchanged. -/
theorem blockSlice_update_ne {n m : ℕ} (x : BitString (n * m)) {i i' : Fin n} (hii' : i' ≠ i)
    (j : Fin m) (b : Bool) :
    blockSlice (Function.update x (finProdFinEquiv (i, j)) b) i' = blockSlice x i' := by
  funext j'
  simp only [blockSlice]
  have hne : finProdFinEquiv (i', j') ≠ finProdFinEquiv (i, j) := fun h ↦
    hii' (congrArg Prod.fst (finProdFinEquiv.injective h))
  rw [Function.update_of_ne hne]

/-- Restricting a partial assignment `ρ` on `Fin (n * m)` to block `i`. -/
@[expose] def partialSlice {n m : ℕ} (ρ : BitString.PartialAssignment (Fin (n * m))) (i : Fin n) :
    BitString.PartialAssignment (Fin m) :=
  fun j ↦ ρ (finProdFinEquiv (i, j))

/-- Taking the `i`-th block of `ρ.fill x` equals `(partialSlice ρ i).fill (blockSlice x i)`. -/
theorem blockSlice_fill {n m : ℕ} (ρ : BitString.PartialAssignment (Fin (n * m)))
    (x : BitString (n * m)) (i : Fin n) :
    blockSlice (ρ.fill x) i = (partialSlice ρ i).fill (blockSlice x i) :=
  rfl

/-- The free coordinates of `ρ` partition across the `n` blocks of size `m`. -/
theorem sum_card_free_partialSlice {n m : ℕ} (ρ : BitString.PartialAssignment (Fin (n * m))) :
    ∑ i : Fin n, #(partialSlice ρ i).free = #ρ.free := by
  have hbij :
      ∑ i : Fin n, #(partialSlice ρ i).free =
        #(Finset.univ.sigma fun i : Fin n ↦ (partialSlice ρ i).free) :=
    (Finset.card_sigma _ _).symm
  rw [hbij]
  refine Finset.card_bij (fun p _ ↦ finProdFinEquiv (p.1, p.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    rw [mem_sigma] at hp
    simpa [PartialAssignment.mem_free, partialSlice] using hp.2
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    have := finProdFinEquiv.injective h
    exact Sigma.ext (congrArg Prod.fst this) (heq_of_eq (congrArg Prod.snd this))
  · intro k hk
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ i,
      by simpa [PartialAssignment.mem_free, partialSlice] using hk⟩, rfl⟩

end Composition

end Papers.arxiv_2602_00754
