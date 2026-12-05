module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Basic
public import Papers.arxiv_2609_29153.Refinement
public import Papers.arxiv_2609_29153.SmallN
public import Papers.arxiv_2609_29153.LargeN
public import Papers.arxiv_2609_29153.DiameterBounds
public import Papers.arxiv_2609_29153.MatrixThreshold
public import Papers.arxiv_2609_29153.EdgePatchConformity
public import Papers.arxiv_2609_29153.ConformingRefinement

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Counterexamples, Conforming Realization, and Historical Refutations

Formalizes the headline theorems of `arXiv:2609.29153` under standard Lean axioms:

- Generalized Zlámal / Eriksson vertex-sine criterion (`SatisfiesGeneralizedZlamalCondition`)
  and explicit failure (`→ 0`) in both regimes (`2 ≤ n ≤ 5` and `n ≥ 6`)
- Tetrahedral similarity (`AreSimilar`) invariance of `normalizedVolume` and `shapeRatio`,
  yielding infinitely many similarity classes for degenerating sequences
- Theorem 1 (`main_counterexample`, ): for every `n ≥ 2`, an explicit
  nested longest-edge `n`-section sequence with `h_{T_k} → 0` failing shape regularity,
  normalized volume, generalized Zlámal, minimum angle, maximum angle, and finite similarity
  classes, with unique longest edge at every step for `n ≥ 3` and repeated ties for `n = 2`
- Classical LE `n`-section realization (`classical_realization_counterexample`)
- Theorem 2 (`conforming_realization_counterexample`, ): realization
  at a strictly increasing subsequence of mesh stages in a conforming LE `n`-section sequence
  with `h(P_m) → 0`
- Historical refutations: Adler (1983) 3D finite-family conjecture, Rivara–Levin (1992)
  bisection non-degeneracy conjecture, Suárez–Abellón–Abad–Plaza (2011) trisection
  non-degeneracy conjecture, Stynes (1983) `2^{-k}` sharper diameter decay, and Horst (1976)
  bounded altitude quotient

## Main declarations

- `SatisfiesGeneralizedZlamalCondition`, `SeqSatisfiesGeneralizedZlamal`,
  `smallDescendantSeq_not_generalizedZlamal`, `largeDescendantSeq_not_generalizedZlamal`
- `scaleTet`, `AreSimilar`, `areSimilar_iff_dist_eq`, `areSimilar_normalizedVolume`,
  `areSimilar_shapeRatio`, `not_finite_similarity_classes_of_not_normalizedVolume`
- `main_counterexample`, `classical_realization_counterexample`,
  `conforming_realization_counterexample`
- `bisection_disproves_adler_finite_family`, `bisection_disproves_rivara_levin`,
  `trisection_disproves_suarez_etal`, `stynes_decay_implies_normalizedVolume`,
  `bisection_disproves_stynes_sharper_decay`, `bisection_disproves_horst_quotient_bounded`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Abstract & Section 1 (L31–98): Adler (1983), Rivara–Levin (1992), SAAP (2011), Stynes (1983),
    and Horst (1976) refutations
  - Section 2.1 (L131–136): Eriksson vertex-sine generalized Zlámal criterion
  - Section 2.3, Theorem 1 (, L183–185)
  - Section 4.1 (L317–337): Horst bounded-quotient refutation on the `n = 2` sequence
  - Section 9, Theorem 2 (, L664–681): conforming realization

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Generalized Zlámal Criterion (`erikssonVertexSine`) and Face Area Bounds -/

/-- Generalized Zlámal condition (`BKK11`, `KPSM19`): uniform positive lower bound on Eriksson's
vertex sine across all elements and vertices of a partition family. -/
@[expose] def SatisfiesGeneralizedZlamalCondition (ℱ : ℕ → Finset Tet) : Prop :=
  ∃ c > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ i : Fin 4, c ≤ erikssonVertexSine T i

@[simp, grind =]
theorem satisfiesGeneralizedZlamalCondition_iff {ℱ : ℕ → Finset Tet} :
    SatisfiesGeneralizedZlamalCondition ℱ ↔
      ∃ c > 0, ∀ j : ℕ, ∀ T ∈ ℱ j, ∀ i : Fin 4, c ≤ erikssonVertexSine T i := Iff.rfl

/-- Generalized Zlámal vertex-sine condition for an infinite sequence of tetrahedra. -/
@[expose] def SeqSatisfiesGeneralizedZlamal (T : ℕ → Tet) : Prop :=
  ∃ c > 0, ∀ k : ℕ, ∀ i : Fin 4, c ≤ erikssonVertexSine (T k) i

@[simp, grind =]
theorem seqSatisfiesGeneralizedZlamal_iff {T : ℕ → Tet} :
    SeqSatisfiesGeneralizedZlamal T ↔
      ∃ c > 0, ∀ k : ℕ, ∀ i : Fin 4, c ≤ erikssonVertexSine (T k) i := Iff.rfl

theorem not_satisfiesGeneralizedZlamalCondition_of_subseq {ℱ : ℕ → Finset Tet} {T : ℕ → Tet}
    (hmem : ∀ k, ∃ j, T k ∈ ℱ j) (hfail : ¬ SeqSatisfiesGeneralizedZlamal T) :
    ¬ SatisfiesGeneralizedZlamalCondition ℱ := by
  rintro ⟨c, hc, hcond⟩
  refine hfail ⟨c, hc, fun k i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem k
  exact hcond j (T k) hj i

theorem mapTet_erikssonVertexSine (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (i : Fin 4) :
    erikssonVertexSine (mapTet T f) i = erikssonVertexSine T i := by
  have hface (j : Fin 4) :
      ((mapTet T f).faceOpposite j).volume = (T.faceOpposite j).volume := by
    have heq : (mapTet T f).faceOpposite j =
        (T.faceOpposite j).map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective := by
      ext k; rfl
    rw [heq]
    exact (T.faceOpposite j).volume_map f.toAffineIsometry
  simp only [erikssonVertexSine_def, mapTet_volume, hface]

theorem reindexTet_erikssonVertexSine (T : Tet) (σ : Fin 4 ≃ Fin 4) (i : Fin 4) :
    erikssonVertexSine (T.reindex σ) i = erikssonVertexSine T (σ.symm i) := by
  have hface (j : Fin 4) :
      ((T.reindex σ).faceOpposite j).volume = (T.faceOpposite (σ.symm j)).volume := by
    let g : Fin 3 → Fin 3 := fun k ↦
      (Fin.exists_succAbove_eq
        (show σ.symm (j.succAbove k) ≠ σ.symm j from
          σ.symm.injective.ne (Fin.succAbove_ne j k))).choose
    have hg_spec (k : Fin 3) : (σ.symm j).succAbove (g k) = σ.symm (j.succAbove k) :=
      (Fin.exists_succAbove_eq
        (show σ.symm (j.succAbove k) ≠ σ.symm j from
          σ.symm.injective.ne (Fin.succAbove_ne j k))).choose_spec
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hk
      have h1 : (σ.symm j).succAbove (g k₁) = (σ.symm j).succAbove (g k₂) := congrArg _ hk
      rw [hg_spec, hg_spec] at h1
      exact Fin.succAbove_right_injective (σ.symm.injective h1)
    let τ : Fin 3 ≃ Fin 3 := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm
    have hτ_eq : (T.reindex σ).faceOpposite j = (T.faceOpposite (σ.symm j)).reindex τ := by
      ext k : 1
      simp only [Affine.Simplex.faceOpposite_point_eq_point_succAbove,
        Affine.Simplex.reindex_points, Function.comp_apply]
      apply congrArg T.points
      have hτg (m : Fin 3) : τ.symm m = g m := Equiv.symm_symm _ ▸ rfl
      fin_cases k
      · exact (hg_spec 0).symm.trans (congrArg (σ.symm j).succAbove (hτg 0).symm)
      · exact (hg_spec 1).symm.trans (congrArg (σ.symm j).succAbove (hτg 1).symm)
      · exact (hg_spec 2).symm.trans (congrArg (σ.symm j).succAbove (hτg 2).symm)
    rw [hτ_eq, (T.faceOpposite (σ.symm j)).volume_reindex τ]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, ((T.reindex σ).faceOpposite j).volume =
        ∏ j' ∈ Finset.univ.erase (σ.symm i), (T.faceOpposite j').volume := by
    refine Finset.prod_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨σ.symm.injective.ne hj.1, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ heq
      exact σ.symm.injective heq
    · intro j' hj'
      rw [Finset.mem_erase] at hj'
      refine ⟨σ j', Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.symm_apply_apply j'⟩
      intro hEq
      exact hj'.1 (by rw [← hEq, σ.symm_apply_apply])
    · intro j _
      exact hface j
  simp only [erikssonVertexSine_def, T.volume_reindex σ, hprod]

private lemma triangle_volume_sq_eq_cross (F : Affine.Triangle ℝ Vec3) :
    4 * F.volume ^ 2 =
      ((F.points 1 -ᵥ F.points 0) 0 * (F.points 2 -ᵥ F.points 0) 1 -
          (F.points 1 -ᵥ F.points 0) 1 * (F.points 2 -ᵥ F.points 0) 0) ^ 2 +
        ((F.points 1 -ᵥ F.points 0) 0 * (F.points 2 -ᵥ F.points 0) 2 -
          (F.points 1 -ᵥ F.points 0) 2 * (F.points 2 -ᵥ F.points 0) 0) ^ 2 +
        ((F.points 1 -ᵥ F.points 0) 1 * (F.points 2 -ᵥ F.points 0) 2 -
          (F.points 1 -ᵥ F.points 0) 2 * (F.points 2 -ᵥ F.points 0) 1) ^ 2 := by
  have hgram := F.det_gram_eq_factorial_mul_volume_sq
  have h4 :
      4 * F.volume ^ 2 =
        (Matrix.gram ℝ fun i : Fin 2 ↦ F.points i.succ -ᵥ F.points 0).det := by
    rw [hgram]
    norm_num [Nat.factorial]
    ring
  rw [h4, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, star_trivial, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

private lemma faceOpposite_p0 (T : Tet) (j : Fin 4) :
    (T.faceOpposite j).points 0 = T.points (j.succAbove 0) := by
  rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; rfl

private lemma faceOpposite_p1 (T : Tet) (j : Fin 4) :
    (T.faceOpposite j).points 1 = T.points (j.succAbove 1) := by
  rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; rfl

private lemma faceOpposite_p2 (T : Tet) (j : Fin 4) :
    (T.faceOpposite j).points 2 = T.points (j.succAbove 2) := by
  rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; rfl

private lemma smallTet_face0_volume {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    ((smallTet n hn2 hn5 ha).faceOpposite 0).volume = Real.sqrt (deltaSmall n) / 2 * a := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  let F := (smallTet n hn2 hn5 ha).faceOpposite 0
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs1 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs2 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hsq : 4 * F.volume ^ 2 = deltaSmall n * a ^ 2 := by
    rw [h4]
    simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
      smallTet_points, smallTetPoints_one, smallTetPoints_two, smallTetPoints_three,
      vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hmul : (Real.sqrt a * Real.sqrt (deltaSmall n * a)) ^ 2 = deltaSmall n * a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (mul_pos hΔ ha).le]
      ring
    linarith [hmul]
  have htarget : (2 * F.volume) ^ 2 = (Real.sqrt (deltaSmall n) * a) ^ 2 := by
    calc
      (2 * F.volume) ^ 2 = 4 * F.volume ^ 2 := by ring
      _ = deltaSmall n * a ^ 2 := hsq
      _ = (Real.sqrt (deltaSmall n) * a) ^ 2 := by rw [mul_pow, Real.sq_sqrt hΔ.le]
  have heq := (sq_eq_sq₀ (by positivity [F.volume_pos]) (by positivity)).mp htarget
  linarith

private lemma smallTet_face1_volume_ge {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    Real.sqrt (deltaSmall n) / 2 * a ≤ ((smallTet n hn2 hn5 ha).faceOpposite 1).volume := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  let F := (smallTet n hn2 hn5 ha).faceOpposite 1
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hge : deltaSmall n * a ^ 2 ≤ 4 * F.volume ^ 2 := by
    rw [h4]
    simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
      smallTet_points, smallTetPoints_zero, smallTetPoints_two, smallTetPoints_three,
      vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hmul : (Real.sqrt a * Real.sqrt (deltaSmall n * a)) ^ 2 = deltaSmall n * a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (mul_pos hΔ ha).le]
      ring
    linarith [sq_nonneg ((Real.sqrt a - 0) * (0 - a) - (0 - a) *
      (((n : ℝ) - 1) / 2 * Real.sqrt a - 0)),
      sq_nonneg ((0 - 0) * (0 - a) - (0 - a) * (Real.sqrt (deltaSmall n * a) - 0)), hmul]
  have htarget : (Real.sqrt (deltaSmall n) * a) ^ 2 ≤ (2 * F.volume) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hΔ.le]
    linarith
  have hle := (sq_le_sq₀ (by positivity) (by positivity [F.volume_pos])).mp htarget
  linarith

private lemma smallTet_face3_volume {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    ((smallTet n hn2 hn5 ha).faceOpposite 3).volume = Real.sqrt a * a / 2 := by
  let F := (smallTet n hn2 hn5 ha).faceOpposite 3
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hsq : 4 * F.volume ^ 2 = a ^ 3 := by
    rw [h4]
    simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
      smallTet_points, smallTetPoints_zero, smallTetPoints_one, smallTetPoints_two,
      vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    ring_nf
    rw [hsqa]
    ring
  have htarget : (2 * F.volume) ^ 2 = (Real.sqrt a * a) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le]
    linarith
  have heq := (sq_eq_sq₀ (by positivity [F.volume_pos]) (by positivity)).mp htarget
  linarith

theorem smallTet_erikssonVertexSine_two_le {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ}
    (ha : 0 < a) :
    erikssonVertexSine (smallTet n hn2 hn5 ha) 2 ≤ Real.sqrt a := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  let T := smallTet n hn2 hn5 ha
  have herase : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have hf0 : (T.faceOpposite 0).volume = Real.sqrt (deltaSmall n) / 2 * a :=
    smallTet_face0_volume hn2 hn5 ha
  have hf1 : Real.sqrt (deltaSmall n) / 2 * a ≤ (T.faceOpposite 1).volume :=
    smallTet_face1_volume_ge hn2 hn5 ha
  have hf3 : (T.faceOpposite 3).volume = Real.sqrt a * a / 2 :=
    smallTet_face3_volume hn2 hn5 ha
  have hprod_ge :
      deltaSmall n / 8 * (Real.sqrt a * a ^ 3) ≤
        ∏ j ∈ Finset.univ.erase (2 : Fin 4), (T.faceOpposite j).volume := by
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    have hmul :
        (Real.sqrt (deltaSmall n) / 2 * a) *
            ((Real.sqrt (deltaSmall n) / 2 * a) * (Real.sqrt a * a / 2)) ≤
          (T.faceOpposite 0).volume *
            ((T.faceOpposite 1).volume * (T.faceOpposite 3).volume) := by
      rw [hf0, hf3]
      have h03 : 0 ≤ Real.sqrt (deltaSmall n) / 2 * a := by positivity
      have h3 : 0 ≤ Real.sqrt a * a / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf1 h3) h03
    have hsqΔ : Real.sqrt (deltaSmall n) * Real.sqrt (deltaSmall n) = deltaSmall n :=
      Real.mul_self_sqrt hΔ.le
    have heq :
        deltaSmall n / 8 * (Real.sqrt a * a ^ 3) =
          (Real.sqrt (deltaSmall n) / 2 * a) *
            ((Real.sqrt (deltaSmall n) / 2 * a) * (Real.sqrt a * a / 2)) := by
      calc
        deltaSmall n / 8 * (Real.sqrt a * a ^ 3)
          = (Real.sqrt (deltaSmall n) * Real.sqrt (deltaSmall n)) / 8 * (Real.sqrt a * a ^ 3) := by
              rw [hsqΔ]
        _ = (Real.sqrt (deltaSmall n) / 2 * a) *
              ((Real.sqrt (deltaSmall n) / 2 * a) * (Real.sqrt a * a / 2)) := by ring
    exact heq.trans_le hmul
  have hprod_pos : 0 < deltaSmall n / 8 * (Real.sqrt a * a ^ 3) := by positivity
  rw [erikssonVertexSine_def]
  have hdiv :
      9 * T.volume ^ 2 / (2 * ∏ j ∈ Finset.univ.erase 2, (T.faceOpposite j).volume) ≤
        9 * T.volume ^ 2 / (2 * (deltaSmall n / 8 * (Real.sqrt a * a ^ 3))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hprod_ge (by norm_num))
  refine hdiv.trans_eq ?_
  have hvol : T.volume = Real.sqrt (deltaSmall n) / 6 * a ^ 2 := smallTet_volume n hn2 hn5 ha
  have hsqΔ : Real.sqrt (deltaSmall n) ^ 2 = deltaSmall n := Real.sq_sqrt hΔ.le
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rw [hvol, mul_pow, div_pow, hsqΔ]
  have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [hΔ.ne', ha.ne', hsqa_ne]
  rw [hsqa]
  ring

theorem smallDescendantSeq_not_generalizedZlamal {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ SeqSatisfiesGeneralizedZlamal (smallDescendantSeq n hn2 hn5) := by
  rintro ⟨c, hc, hcond⟩
  have ha_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) atTop (nhds 0) := by
    have hlt : (1 : ℝ) / n < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < n)
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / n) hlt
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / (n : ℝ) ^ k)) atTop (nhds 0) := by
    have hcomp : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / (n : ℝ) ^ k)) atTop (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp ha_lim
    rwa [Real.sqrt_zero] at hcomp
  obtain ⟨k, hk⟩ := (hsqrt_lim.eventually (gt_mem_nhds hc)).exists
  obtain ⟨f, σ, hcongr⟩ := smallDescendantSeq_even_congr n hn2 hn5 k
  have hle := hcond (2 * k) (σ 2)
  rw [hcongr, reindexTet_erikssonVertexSine, mapTet_erikssonVertexSine,
    Equiv.symm_apply_apply] at hle
  have hub := smallTet_erikssonVertexSine_two_le hn2 hn5
    (div_pos one_pos (pow_pos (by positivity : (0 : ℝ) < n) k))
  linarith

private lemma largeTet_face0_volume {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    ((largeTet n hn k).faceOpposite 0).volume = (qLarge n - pLarge n) / 2 * (n : ℝ)⁻¹ ^ k := by
  have hqp : 0 < qLarge n - pLarge n := sub_pos.mpr (pLarge_lt_qLarge hn)
  have hmul : pLarge n * qLarge n = (n : ℝ)⁻¹ := by
    simpa [one_div] using pLarge_mul_qLarge hn
  let F := (largeTet n hn k).faceOpposite 0
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs1 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs2 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hsq : 4 * F.volume ^ 2 = ((qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ k) ^ 2 := by
    rw [h4]
    simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
      largeTet_points, largeTetPoints_one, largeTetPoints_two, largeTetPoints_three,
      vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hpqk : (pLarge n) ^ k * (qLarge n) ^ k = (n : ℝ)⁻¹ ^ k := by rw [← mul_pow, hmul]
    calc
      ((pLarge n * (qLarge n) ^ k - 0) * ((pLarge n) ^ k - 0) -
          (qLarge n * (pLarge n) ^ k - 0) * ((qLarge n) ^ k - 0)) ^ 2 +
          ((pLarge n * (qLarge n) ^ k - 0) * (0 - 0) - (0 - 0) * ((qLarge n) ^ k - 0)) ^ 2 +
          ((qLarge n * (pLarge n) ^ k - 0) * (0 - 0) - (0 - 0) * ((pLarge n) ^ k - 0)) ^ 2
        = ((qLarge n - pLarge n) * ((pLarge n) ^ k * (qLarge n) ^ k)) ^ 2 := by ring
      _ = ((qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ k) ^ 2 := by rw [hpqk]
  have htarget : (2 * F.volume) ^ 2 = ((qLarge n - pLarge n) * (n : ℝ)⁻¹ ^ k) ^ 2 := by
    linarith
  have heq := (sq_eq_sq₀ (by positivity [F.volume_pos]) (by positivity)).mp htarget
  linarith

private lemma largeTet_face2_volume_ge {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (n : ℝ)⁻¹ ^ k * (qLarge n) ^ k / 2 ≤ ((largeTet n hn k).faceOpposite 2).volume := by
  have hq0 := qLarge_pos hn
  let F := (largeTet n hn k).faceOpposite 2
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hge : ((n : ℝ)⁻¹ ^ k * (qLarge n) ^ k) ^ 2 ≤ (2 * F.volume) ^ 2 := by
    have h4eq : 4 * F.volume ^ 2 =
        ((n : ℝ)⁻¹ ^ k * (qLarge n) ^ k) ^ 2 + ((n : ℝ)⁻¹ ^ k * (pLarge n) ^ k) ^ 2 := by
      rw [h4]
      simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
        largeTet_points, largeTetPoints_zero, largeTetPoints_one, largeTetPoints_three,
        vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
    linarith [sq_nonneg ((n : ℝ)⁻¹ ^ k * (pLarge n) ^ k)]
  have hle := (sq_le_sq₀ (by positivity) (by positivity [F.volume_pos])).mp hge
  linarith

private lemma largeTet_face3_volume_ge {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    pLarge n * (n : ℝ)⁻¹ ^ k * (qLarge n) ^ k / 2 ≤
      ((largeTet n hn k).faceOpposite 3).volume := by
  have hp0 := pLarge_pos hn
  have hq0 := qLarge_pos hn
  let F := (largeTet n hn k).faceOpposite 3
  have h4 := triangle_volume_sq_eq_cross F
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hge : (pLarge n * (n : ℝ)⁻¹ ^ k * (qLarge n) ^ k) ^ 2 ≤ (2 * F.volume) ^ 2 := by
    have h4eq : 4 * F.volume ^ 2 =
        (pLarge n * (n : ℝ)⁻¹ ^ k * (qLarge n) ^ k) ^ 2 +
          (qLarge n * (n : ℝ)⁻¹ ^ k * (pLarge n) ^ k) ^ 2 := by
      rw [h4]
      simp only [F, faceOpposite_p0, faceOpposite_p1, faceOpposite_p2, hs0, hs1, hs2,
        largeTet_points, largeTetPoints_zero, largeTetPoints_one, largeTetPoints_two,
        vsub_eq_sub, mkVec3_sub, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
    linarith [sq_nonneg (qLarge n * (n : ℝ)⁻¹ ^ k * (pLarge n) ^ k)]
  have hle := (sq_le_sq₀ (by positivity) (by positivity [F.volume_pos])).mp hge
  linarith

theorem largeTet_erikssonVertexSine_one_le {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    erikssonVertexSine (largeTet n hn k) 1 ≤
      (qLarge n - pLarge n) / pLarge n * (pLarge n / qLarge n) ^ k := by
  have hp0 := pLarge_pos hn
  have hq0 := qLarge_pos hn
  have hqp : 0 < qLarge n - pLarge n := sub_pos.mpr (pLarge_lt_qLarge hn)
  let T := largeTet n hn k
  have herase : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have hf0 := largeTet_face0_volume hn k
  have hf2 := largeTet_face2_volume_ge hn k
  have hf3 := largeTet_face3_volume_ge hn k
  have hprod_ge :
      pLarge n * (qLarge n - pLarge n) / 8 * ((n : ℝ)⁻¹ ^ (3 * k) * (qLarge n) ^ (2 * k)) ≤
        ∏ j ∈ Finset.univ.erase (1 : Fin 4), (T.faceOpposite j).volume := by
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    have hmul :
        ((qLarge n - pLarge n) / 2 * (n : ℝ)⁻¹ ^ k) *
            (((n : ℝ)⁻¹ ^ k * (qLarge n) ^ k / 2) *
              (pLarge n * (n : ℝ)⁻¹ ^ k * (qLarge n) ^ k / 2)) ≤
          (T.faceOpposite 0).volume *
            ((T.faceOpposite 2).volume * (T.faceOpposite 3).volume) := by
      rw [hf0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hf2 hf3 (by positivity) (by positivity))
        (by positivity)
    refine le_trans ?_ hmul
    rw [show 3 * k = k + k + k by ring, pow_add, pow_add,
      show 2 * k = k + k by ring, pow_add]
    ring_nf
    exact le_rfl
  have hprod_pos :
      0 < pLarge n * (qLarge n - pLarge n) / 8 * ((n : ℝ)⁻¹ ^ (3 * k) * (qLarge n) ^ (2 * k)) := by
    positivity
  rw [erikssonVertexSine_def]
  have hdiv :
      9 * T.volume ^ 2 / (2 * ∏ j ∈ Finset.univ.erase 1, (T.faceOpposite j).volume) ≤
        9 * T.volume ^ 2 /
          (2 * (pLarge n * (qLarge n - pLarge n) / 8 *
            ((n : ℝ)⁻¹ ^ (3 * k) * (qLarge n) ^ (2 * k)))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hprod_ge (by norm_num))
  refine hdiv.trans_eq ?_
  rw [largeTet_volume hn k]
  have hmul : (n : ℝ)⁻¹ = pLarge n * qLarge n := by
    simpa [one_div] using (pLarge_mul_qLarge hn).symm
  have hnk : (n : ℝ)⁻¹ ^ (4 * k) = (n : ℝ)⁻¹ ^ (3 * k) * ((pLarge n) ^ k * (qLarge n) ^ k) := by
    rw [show 4 * k = 3 * k + k by ring, pow_add, ← mul_pow, hmul]
  have hn_ne : (n : ℝ)⁻¹ ^ (3 * k) ≠ 0 := (by positivity : 0 < (n : ℝ)⁻¹ ^ (3 * k)).ne'
  have hqk_ne : (qLarge n) ^ k ≠ 0 := (pow_pos hq0 k).ne'
  have h42 : (n : ℝ)⁻¹ ^ (2 * k) * (n : ℝ)⁻¹ ^ (2 * k) = (n : ℝ)⁻¹ ^ (4 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring]
  rw [mul_pow, div_pow, ← pow_mul, show 2 * k * 2 = 2 * k + 2 * k by ring, pow_add, h42, hnk,
    show (qLarge n) ^ (2 * k) = (qLarge n) ^ k * (qLarge n) ^ k by
      rw [← pow_add, show k + k = 2 * k by ring],
    div_pow]
  field_simp [hp0.ne', hq0.ne', hqp.ne', hn_ne, hqk_ne]
  ring

theorem largeDescendantSeq_not_generalizedZlamal {n : ℕ} (hn : 6 ≤ n) :
    ¬ SeqSatisfiesGeneralizedZlamal (largeDescendantSeq n hn) := by
  rintro ⟨c, hc, hcond⟩
  have hpow : Tendsto (fun k : ℕ ↦ (pLarge n / qLarge n) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (pLarge_pos hn).le (qLarge_pos hn).le) (pLarge_div_qLarge_lt_one hn)
  have hlim : Tendsto
      (fun k : ℕ ↦ (qLarge n - pLarge n) / pLarge n * (pLarge n / qLarge n) ^ k)
      atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul ((qLarge n - pLarge n) / pLarge n)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  obtain ⟨f, σ, heq⟩ := largeDescendantSeq_even_congr hn k
  have hle := hcond (2 * k) (σ 1)
  rw [heq, reindexTet_erikssonVertexSine, mapTet_erikssonVertexSine,
    Equiv.symm_apply_apply] at hle
  linarith [largeTet_erikssonVertexSine_one_le hn k]

/-! ### 2. Tetrahedral Similarity and Infinite Similarity Classes -/

theorem scaleTet_affineIndependent (T : Tet) {c : ℝ} (hc : 0 < c) :
    AffineIndependent ℝ (fun i : Fin 4 ↦ c • T.points i) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg i
  apply hlin g ?_ i
  have hsmul :
      c • (∑ j : {x : Fin 4 // x ≠ 0}, g j • (T.points j -ᵥ T.points 0)) = 0 := by
    calc
      c • (∑ j : {x : Fin 4 // x ≠ 0}, g j • (T.points j -ᵥ T.points 0))
        = ∑ j : {x : Fin 4 // x ≠ 0}, c • (g j • (T.points j -ᵥ T.points 0)) :=
            Finset.smul_sum
      _ = ∑ j : {x : Fin 4 // x ≠ 0}, g j • (c • T.points j -ᵥ c • T.points 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [vsub_eq_sub, smul_sub, smul_comm c (g j)]
      _ = 0 := hg
  exact (smul_eq_zero.mp hsmul).resolve_left hc.ne'

/-- Positive homothety scaling `x ↦ c • x` of a nondegenerate tetrahedron `T`. -/
@[expose] noncomputable def scaleTet (c : ℝ) (hc : 0 < c) (T : Tet) : Tet where
  points := fun i ↦ c • T.points i
  independent := scaleTet_affineIndependent T hc

@[simp]
theorem scaleTet_points (c : ℝ) (hc : 0 < c) (T : Tet) (i : Fin 4) :
    (scaleTet c hc T).points i = c • T.points i := rfl

theorem scaleTet_maxEdgeLength (c : ℝ) (hc : 0 < c) (T : Tet) :
    (scaleTet c hc T).maxEdgeLength = c * T.maxEdgeLength := by
  have hdist (i j : Fin 4) :
      dist ((scaleTet c hc T).points i) ((scaleTet c hc T).points j) =
        c * dist (T.points i) (T.points j) := by
    rw [scaleTet_points, scaleTet_points, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, hij⟩ :=
      Affine.Simplex.exists_dist_eq_vertexMaxEdgeLength (scaleTet c hc T).points
    rw [Affine.Simplex.maxEdgeLength_def, ← hij, hdist]
    exact mul_le_mul_of_nonneg_left (T.dist_points_le_maxEdgeLength i j) hc.le
  · obtain ⟨i, j, hij⟩ := Affine.Simplex.exists_dist_eq_vertexMaxEdgeLength T.points
    rw [Affine.Simplex.maxEdgeLength_def, ← hij, ← hdist]
    exact (scaleTet c hc T).dist_points_le_maxEdgeLength i j

theorem scaleTet_volume (c : ℝ) (hc : 0 < c) (T : Tet) :
    (scaleTet c hc T).volume = c ^ 3 * T.volume := by
  rw [tetVolume_eq_abs_det_div_six, tetVolume_eq_abs_det_div_six]
  have hm : tetEdgeMatrix (scaleTet c hc T) = c • tetEdgeMatrix T := by
    ext i j
    rw [tetEdgeMatrix_apply, Matrix.smul_apply, tetEdgeMatrix_apply, smul_eq_mul,
      vsub_eq_sub, vsub_eq_sub, scaleTet_points, scaleTet_points, ← smul_sub,
      PiLp.smul_apply, smul_eq_mul]
  rw [hm, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hc 3)]
  ring

theorem scaleTet_normalizedVolume (c : ℝ) (hc : 0 < c) (T : Tet) :
    normalizedVolume (scaleTet c hc T) = normalizedVolume T := by
  rw [normalizedVolume_def, normalizedVolume_def, scaleTet_volume, scaleTet_maxEdgeLength, mul_pow]
  have hne : c ^ 3 ≠ 0 := (pow_pos hc 3).ne'
  field_simp [hne]

theorem scaleTet_faceOpposite_volume (c : ℝ) (hc : 0 < c) (T : Tet) (j : Fin 4) :
    ((scaleTet c hc T).faceOpposite j).volume = c ^ 2 * (T.faceOpposite j).volume := by
  let F' := (scaleTet c hc T).faceOpposite j
  let F := T.faceOpposite j
  have hv (k : Fin 3) : F'.points k = c • F.points k := by
    simp [F', F, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hsub (k : Fin 3) (m : Fin 3) :
      (F'.points k -ᵥ F'.points 0) m = c * (F.points k -ᵥ F.points 0) m := by
    rw [hv, hv, vsub_eq_sub, vsub_eq_sub, ← smul_sub, PiLp.smul_apply, smul_eq_mul]
  have hsq : F'.volume ^ 2 = (c ^ 2 * F.volume) ^ 2 := by
    have h4' := triangle_volume_sq_eq_cross F'
    have h4 := triangle_volume_sq_eq_cross F
    rw [hsub 1 0, hsub 1 1, hsub 1 2, hsub 2 0, hsub 2 1, hsub 2 2] at h4'
    have hpoly : 4 * F'.volume ^ 2 = 4 * (c ^ 2 * F.volume) ^ 2 := by
      calc
        4 * F'.volume ^ 2 = c ^ 4 * (4 * F.volume ^ 2) := by rw [h4', h4]; ring
        _ = 4 * (c ^ 2 * F.volume) ^ 2 := by ring
    linarith
  exact (sq_eq_sq₀ F'.volume_pos.le (by positivity [F.volume_pos])).mp hsq

theorem scaleTet_surfaceArea (c : ℝ) (hc : 0 < c) (T : Tet) :
    surfaceArea (scaleTet c hc T) = c ^ 2 * surfaceArea T := by
  simp only [surfaceArea_def, scaleTet_faceOpposite_volume, Finset.mul_sum]

theorem scaleTet_inradius (c : ℝ) (hc : 0 < c) (T : Tet) :
    (scaleTet c hc T).inradius = c * T.inradius := by
  rw [inradius_eq_three_mul_volume_div_surfaceArea, inradius_eq_three_mul_volume_div_surfaceArea,
    scaleTet_volume, scaleTet_surfaceArea]
  field_simp [hc.ne']

theorem scaleTet_shapeRatio (c : ℝ) (hc : 0 < c) (T : Tet) :
    shapeRatio (scaleTet c hc T) = shapeRatio T := by
  rw [shapeRatio_def, shapeRatio_def, scaleTet_maxEdgeLength, scaleTet_inradius]
  field_simp [hc.ne']

/-- Similarity of nondegenerate tetrahedra in `ℝ³` (`Adler83`): `T₂` agrees up to vertex
permutation with the image of `T₁` under a positive homothety composed with an affine isometry. -/
@[expose] def AreSimilar (T₁ T₂ : Tet) : Prop :=
  ∃ (c : ℝ) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) (σ : Fin 4 ≃ Fin 4),
    0 < c ∧ ∀ i : Fin 4, T₂.points (σ i) = f (c • T₁.points i)

theorem areSimilar_iff_dist_eq {T₁ T₂ : Tet} :
    AreSimilar T₁ T₂ ↔
      ∃ (c : ℝ) (σ : Fin 4 ≃ Fin 4), 0 < c ∧
        ∀ i j : Fin 4, dist (T₂.points (σ i)) (T₂.points (σ j)) =
          c * dist (T₁.points i) (T₁.points j) := by
  constructor
  · rintro ⟨c, f, σ, hc, hpt⟩
    refine ⟨c, σ, hc, fun i j ↦ ?_⟩
    rw [hpt i, hpt j, f.dist_map, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le]
  · rintro ⟨c, σ, hc, hdist⟩
    let T' := scaleTet c hc T₁
    have hdist' (i j : Fin 4) : dist (T'.points i) (T'.points j) = dist (T₂.points (σ i))
        (T₂.points (σ j)) := by
      rw [hdist, scaleTet_points, scaleTet_points, dist_eq_norm, dist_eq_norm, ← smul_sub,
        norm_smul, Real.norm_of_nonneg hc.le]
    obtain ⟨f, hf⟩ :=
      EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq T'.points (T₂.points ∘ σ) hdist'
    exact ⟨c, f, σ, hc, fun i ↦ (hf i).symm⟩

theorem areSimilar_normalizedVolume {T₁ T₂ : Tet} (h : AreSimilar T₁ T₂) :
    normalizedVolume T₂ = normalizedVolume T₁ := by
  obtain ⟨c, f, σ, hc, hpt⟩ := h
  have hreindex : T₂.reindex σ.symm = mapTet (scaleTet c hc T₁) f := by
    ext i : 1
    exact hpt i
  have hnv : normalizedVolume (T₂.reindex σ.symm) = normalizedVolume T₂ := by
    simp [normalizedVolume_def, reindexTet_maxEdgeLength, T₂.volume_reindex σ.symm]
  rw [← hnv, hreindex, mapTet_normalizedVolume, scaleTet_normalizedVolume]

theorem areSimilar_shapeRatio {T₁ T₂ : Tet} (h : AreSimilar T₁ T₂) :
    shapeRatio T₂ = shapeRatio T₁ := by
  obtain ⟨c, f, σ, hc, hpt⟩ := h
  have hreindex : T₂.reindex σ.symm = mapTet (scaleTet c hc T₁) f := by
    ext i : 1
    exact hpt i
  have hsr : shapeRatio (T₂.reindex σ.symm) = shapeRatio T₂ := by
    simp [shapeRatio_def, reindexTet_maxEdgeLength, T₂.inradius_reindex σ.symm]
  rw [← hsr, hreindex, mapTet_shapeRatio, scaleTet_shapeRatio]

theorem not_finite_similarity_classes_of_not_normalizedVolume {T : ℕ → Tet}
    (hfail : ¬ SeqSatisfiesNormalizedVolume T) :
    ¬ ∃ 𝒮 : Finset Tet, ∀ k : ℕ, ∃ S ∈ 𝒮, AreSimilar (T k) S := by
  rintro ⟨𝒮, h𝒮⟩
  by_cases hne : 𝒮.Nonempty
  · let c₀ : ℝ := 𝒮.inf' hne normalizedVolume
    have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hne).mpr fun S _ ↦ normalizedVolume_pos S
    refine hfail ⟨c₀, hc₀, fun k ↦ ?_⟩
    obtain ⟨S, hS, hsim⟩ := h𝒮 k
    rw [← areSimilar_normalizedVolume hsim]
    exact Finset.inf'_le normalizedVolume hS
  · obtain ⟨S, hS, _⟩ := h𝒮 0
    exact hne ⟨S, hS⟩

/-! ### 3. Conforming Strictly Increasing Stage Subsequence Helper -/

private lemma exists_ancestor_between_conformingSteps {n : ℕ} {hn : 2 ≤ n} {P : ℕ → Finset Tet}
    (hstep : ∀ m : ℕ, IsConformingLERefinementStep n hn (P m) (P (m + 1)))
    {m m' : ℕ} (hmm' : m ≤ m') {R : Tet} (hR : R ∈ P m') :
    ∃ S ∈ P m, ∃ d : ℕ, IsLEDescendantIn n hn d S R := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  clear hmm'
  induction t generalizing R with
  | zero => exact ⟨R, hR, 0, IsLEDescendantIn.zero R⟩
  | succ t ih =>
    rw [← Nat.add_assoc] at hR
    rcases mem_or_isLEChild_of_conformingStep (hstep (m + t)) hR with hprev | ⟨R', hR', hchild, _⟩
    · exact ih hprev
    · obtain ⟨S, hSm, d, hdesc⟩ := ih hR'
      exact ⟨S, hSm, d + 1, IsLEDescendantIn.succ hdesc hchild⟩

private lemma conformingStep_stage_lt_of_child {n : ℕ} (hn : 2 ≤ n) {T : ℕ → Tet}
    (hseq : IsLEDescendantSeq n hn T) {P : ℕ → Finset Tet}
    (hconf : IsConformingLESequence n hn (T 0).openSimplex P)
    {k m₁ m₂ : ℕ} (hm₁ : T k ∈ P m₁) (hm₂ : T (k + 1) ∈ P m₂) :
    m₁ < m₂ := by
  by_contra hle
  push Not at hle
  obtain ⟨S, hSm₂, d, hdesc⟩ :=
    exists_ancestor_between_conformingSteps hconf.2 hle hm₁
  have hsub : (T (k + 1)).closedSimplex ⊆ S.closedSimplex :=
    (isLEChild_closedSimplex_subset (hseq k)).trans (isLEDescendantIn_closedSimplex_subset hdesc)
  have hopen_sub : (T (k + 1)).openSimplex ⊆ S.openSimplex := by
    rw [Affine.Simplex.openSimplex_def, Affine.Simplex.openSimplex_def]
    exact interior_mono hsub
  obtain ⟨x, hx⟩ := (T (k + 1)).openSimplex_nonempty
  have hpart := isTetrahedralPartition_conformingLESequence hconf m₂
  have hST : S = T (k + 1) := by
    by_contra hne
    exact (hpart.1 S hSm₂ (T (k + 1)) hm₂ hne).notMem_of_mem_left (hopen_sub hx) hx
  subst hST
  have hvol1 : (T k).volume = (T (k + 1)).volume / (n : ℝ) ^ d :=
    isLEDescendantIn_volume hdesc
  have hvol2 : (T (k + 1)).volume = (T k).volume / n := isLEChild_volume (hseq k)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (2 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ d := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by linarith)
    nlinarith
  have hlt : (T k).volume / ((n : ℝ) * (n : ℝ) ^ d) < (T k).volume := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(T k).volume_pos]
  rw [hvol2, div_div] at hvol1
  linarith

private lemma exists_strictMono_mem_of_conformingLESequence {n : ℕ} (hn : 2 ≤ n) {T : ℕ → Tet}
    (hseq : IsLEDescendantSeq n hn T) {P : ℕ → Finset Tet}
    (hconf : IsConformingLESequence n hn (T 0).openSimplex P)
    (hP0 : P 0 = {T 0}) (hmem : ∀ k : ℕ, ∃ m : ℕ, T k ∈ P m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, T k ∈ P (φ k) := by
  let φ : ℕ → ℕ := fun k ↦
    match k with
    | 0 => 0
    | k + 1 => (hmem (k + 1)).choose
  have hmem' (k : ℕ) : T k ∈ P (φ k) := by
    cases k with
    | zero => simp [φ, hP0]
    | succ k => exact (hmem (k + 1)).choose_spec
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ ?_, hmem'⟩
  exact conformingStep_stage_lt_of_child hn hseq hconf (hmem' k) (hmem' (k + 1))

/-! ### 4. Main Counterexample (`thm:main`), Classical & Conforming Realizations -/

/-- **Theorem 1**: for every integer `n ≥ 2`, there exists a nondegenerate
tetrahedron `T₀` and an infinite nested longest-edge `n`-section descendant sequence `T` with
`T 0 = T₀` and `h_{T_k} → 0` that fails shape regularity, normalized volume, generalized Zlámal,
the minimum angle condition, the maximum angle condition, and finite similarity classes. For
`n ≥ 3`, the longest edge is unique at every step; for `n = 2`, two distinct longest edges have
equal length at every odd step `2k + 1`. -/
theorem main_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T₀ : Tet) (T : ℕ → Tet),
      T 0 = T₀ ∧
      IsLEDescendantSeq n hn T ∧
      (∀ k : ℕ, (T (k + 1)).closedSimplex ⊆ (T k).closedSimplex) ∧
      Tendsto (fun k : ℕ ↦ (T k).maxEdgeLength) atTop (nhds 0) ∧
      ¬ SeqSatisfiesShapeRegularity T ∧
      ¬ SeqSatisfiesNormalizedVolume T ∧
      ¬ SeqSatisfiesGeneralizedZlamal T ∧
      ¬ SeqSatisfiesMinAngle T ∧
      ¬ SeqSatisfiesMaxAngle T ∧
      (¬ ∃ 𝒮 : Finset Tet, ∀ k : ℕ, ∃ S ∈ 𝒮, AreSimilar (T k) S) ∧
      (3 ≤ n → IsUniqueLEDescendantSeq n hn T) ∧
      (n = 2 → ∀ k : ℕ, ∃ e₁ e₂ : Sym2 Vec3,
        e₁ ≠ e₂ ∧ IsLongestEdge (T (2 * k + 1)) e₁ ∧ IsLongestEdge (T (2 * k + 1)) e₂ ∧
          edgeLength e₁ = edgeLength e₂) := by
  by_cases hn5 : n ≤ 5
  · let T := smallDescendantSeq n hn hn5
    have hle := smallDescendantSeq_isLE n hn hn5
    have hnv := smallDescendantSeq_not_normalizedVolume n hn hn5
    refine ⟨T 0, T, rfl, hle, fun k ↦ isLEChild_closedSimplex_subset (hle k),
      tendsto_maxEdgeLength_zero_of_isLEDescendantSeq hle,
      smallDescendantSeq_not_shapeRegularity n hn hn5, hnv,
      smallDescendantSeq_not_generalizedZlamal hn hn5,
      smallDescendantSeq_not_minAngle n hn hn5,
      smallDescendantSeq_not_maxAngle n hn hn5,
      not_finite_similarity_classes_of_not_normalizedVolume hnv,
      fun hn3 ↦ smallDescendantSeq_isUniqueLE hn3 hn5, ?_⟩
    rintro rfl k
    exact smallDescendantSeq_two_equal_longest_odd k
  · have hn6 : 6 ≤ n := by omega
    let T := largeDescendantSeq n hn6
    have huniq := largeDescendantSeq_isUniqueLE hn6
    have hle := huniq.isLEDescendantSeq
    have hnv := largeDescendantSeq_not_normalizedVolume hn6
    refine ⟨T 0, T, rfl, hle, fun k ↦ isLEChild_closedSimplex_subset (hle k),
      tendsto_maxEdgeLength_zero_of_isLEDescendantSeq hle,
      largeDescendantSeq_not_shapeRegularity hn6, hnv,
      largeDescendantSeq_not_generalizedZlamal hn6,
      largeDescendantSeq_not_minAngle hn6,
      largeDescendantSeq_not_maxAngle hn6,
      not_finite_similarity_classes_of_not_normalizedVolume hnv,
      fun _ ↦ huniq, fun hn2 ↦ absurd hn2 (by omega)⟩

/-- Realization of the Theorem 1 degenerating branch within a nested sequence of partitions
generated by the classical LE `n`-section algorithm (`def:G`, Proposition 1, Section 6 Remark)
with vanishing mesh size `h(G_k) → 0`. -/
theorem classical_realization_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T₀ : Tet) (G : ℕ → Finset Tet) (T : ℕ → Tet),
      T 0 = T₀ ∧
      G 0 = {T₀} ∧
      IsClassicalLESequence n hn T₀.openSimplex G ∧
      IsNestedPartitionSeq G ∧
      HasVanishingMeshSize G ∧
      (∀ k : ℕ, T k ∈ G k) ∧
      IsLEDescendantSeq n hn T ∧
      ¬ SatisfiesShapeRegularity G ∧
      ¬ SatisfiesNormalizedVolume G ∧
      ¬ SatisfiesGeneralizedZlamalCondition G ∧
      ¬ SatisfiesMinAngleCondition G ∧
      ¬ SatisfiesMaxAngleCondition G ∧
      (3 ≤ n → IsUniqueLEDescendantSeq n hn T) := by
  obtain ⟨T₀, T, rfl, hle, _, _, hsr, hnv, hgz, hmin, hmax, _, huniq, _⟩ :=
    main_counterexample n hn
  obtain ⟨G, hclass, hG0, hmem⟩ := exists_classicalLESequence_of_isLEDescendantSeq hn hle
  refine ⟨T 0, G, T, rfl, hG0, hclass, isNestedPartitionSeq_classicalLESequence hclass,
    hasVanishingMeshSize_classicalLESequence hclass, hmem, hle,
    not_satisfiesShapeRegularity_of_subseq (fun k ↦ ⟨k, hmem k⟩) hsr,
    not_satisfiesNormalizedVolume_of_subseq (fun k ↦ ⟨k, hmem k⟩) hnv,
    not_satisfiesGeneralizedZlamalCondition_of_subseq (fun k ↦ ⟨k, hmem k⟩) hgz,
    not_satisfiesMinAngleCondition_of_subseq (fun k ↦ ⟨k, hmem k⟩) hmin,
    not_satisfiesMaxAngleCondition_of_subseq (fun k ↦ ⟨k, hmem k⟩) hmax, huniq⟩

/-- **Theorem 2**: for every fixed `n ≥ 2`, there exist a tetrahedral
domain `Ω = T₀.openSimplex` and a nested sequence of conforming partitions `{P_m}_{m ≥ 0}`
generated by the conforming LE `n`-section algorithm (`def:P`) such that `h(P_m) → 0`, containing
every member of the degenerating sequence from Theorem 1 at a strictly increasing subsequence of
mesh stages, while failing shape regularity, normalized volume, generalized Zlámal, and both the
minimum and maximum angle conditions. -/
theorem conforming_realization_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T₀ : Tet) (P : ℕ → Finset Tet) (T : ℕ → Tet) (φ : ℕ → ℕ),
      T 0 = T₀ ∧
      P 0 = {T₀} ∧
      IsConformingLESequence n hn T₀.openSimplex P ∧
      (∀ m : ℕ, IsConformingPartition T₀.openSimplex (P m)) ∧
      IsNestedPartitionSeq P ∧
      HasVanishingMeshSize P ∧
      StrictMono φ ∧
      (∀ k : ℕ, T k ∈ P (φ k)) ∧
      IsLEDescendantSeq n hn T ∧
      ¬ SatisfiesShapeRegularity P ∧
      ¬ SatisfiesNormalizedVolume P ∧
      ¬ SatisfiesGeneralizedZlamalCondition P ∧
      ¬ SatisfiesMinAngleCondition P ∧
      ¬ SatisfiesMaxAngleCondition P ∧
      (3 ≤ n → IsUniqueLEDescendantSeq n hn T) ∧
      (n = 2 → ∀ k : ℕ, ∃ e₁ e₂ : Sym2 Vec3,
        e₁ ≠ e₂ ∧ IsLongestEdge (T (2 * k + 1)) e₁ ∧ IsLongestEdge (T (2 * k + 1)) e₂ ∧
          edgeLength e₁ = edgeLength e₂) := by
  obtain ⟨T₀, T, rfl, hle, _, _, hsr, hnv, hgz, hmin, hmax, _, huniq, hties⟩ :=
    main_counterexample n hn
  obtain ⟨P, hconf, hP0, hvan, hpart, hnest, hmem⟩ :=
    exists_conformingLESequence_of_isLEDescendantSeq hn hle
  obtain ⟨φ, hφ_mono, hφ_mem⟩ :=
    exists_strictMono_mem_of_conformingLESequence hn hle hconf hP0 hmem
  refine ⟨T 0, P, T, φ, rfl, hP0, hconf, hpart, hnest, hvan, hφ_mono, hφ_mem, hle,
    not_satisfiesShapeRegularity_of_subseq (fun k ↦ ⟨φ k, hφ_mem k⟩) hsr,
    not_satisfiesNormalizedVolume_of_subseq (fun k ↦ ⟨φ k, hφ_mem k⟩) hnv,
    not_satisfiesGeneralizedZlamalCondition_of_subseq (fun k ↦ ⟨φ k, hφ_mem k⟩) hgz,
    not_satisfiesMinAngleCondition_of_subseq (fun k ↦ ⟨φ k, hφ_mem k⟩) hmin,
    not_satisfiesMaxAngleCondition_of_subseq (fun k ↦ ⟨φ k, hφ_mem k⟩) hmax,
    huniq, hties⟩

/-! ### 5. Historical Refutations (Adler, Rivara–Levin, SAAP, Stynes, Horst) -/

/-- Refutation of Adler's (1983) 3D finite-similarity-class conjecture under longest-edge
midpoint bisection (`n = 2`): the explicit bisection descendant sequence generates infinitely
many nondegenerate similarity classes. -/
theorem bisection_disproves_adler_finite_family :
    ∃ (T₀ : Tet) (T : ℕ → Tet),
      T 0 = T₀ ∧
      IsLEDescendantSeq 2 (by decide) T ∧
      ¬ ∃ 𝒮 : Finset Tet, ∀ k : ℕ, ∃ S ∈ 𝒮, AreSimilar (T k) S := by
  obtain ⟨T₀, T, h0, hle, _, _, _, _, _, _, _, hinf, _, _⟩ := main_counterexample 2 (by decide)
  exact ⟨T₀, T, h0, hle, hinf⟩

/-- Refutation of Rivara and Levin's (1992) non-degeneracy conjecture for tetrahedral
longest-edge bisection (`n = 2`), realized in a conforming edge-patch sequence with vanishing
mesh size `h(P_m) → 0`. -/
theorem bisection_disproves_rivara_levin :
    ∃ (T₀ : Tet) (P : ℕ → Finset Tet) (T : ℕ → Tet) (φ : ℕ → ℕ),
      T 0 = T₀ ∧
      P 0 = {T₀} ∧
      IsConformingLESequence 2 (by decide) T₀.openSimplex P ∧
      HasVanishingMeshSize P ∧
      StrictMono φ ∧
      (∀ k : ℕ, T k ∈ P (φ k)) ∧
      IsLEDescendantSeq 2 (by decide) T ∧
      ¬ SatisfiesShapeRegularity P ∧
      ¬ SatisfiesNormalizedVolume P ∧
      ¬ SatisfiesGeneralizedZlamalCondition P ∧
      ¬ SatisfiesMinAngleCondition P ∧
      ¬ SatisfiesMaxAngleCondition P := by
  obtain ⟨T₀, P, T, φ, h0, hP0, hconf, _, _, hvan, hmono, hmem, hle, hsr, hnv, hgz, hmin,
      hmax, _, _⟩ := conforming_realization_counterexample 2 (by decide)
  exact ⟨T₀, P, T, φ, h0, hP0, hconf, hvan, hmono, hmem, hle, hsr, hnv, hgz, hmin, hmax⟩

/-- Refutation of the non-degeneracy conjecture of Suárez, Abellón, Abad, and Plaza (2011) for
tetrahedral longest-edge trisection (`n = 3`), with a unique longest edge at every step and
conforming mesh realization with `h(P_m) → 0`. -/
theorem trisection_disproves_suarez_etal :
    ∃ (T₀ : Tet) (P : ℕ → Finset Tet) (T : ℕ → Tet) (φ : ℕ → ℕ),
      T 0 = T₀ ∧
      P 0 = {T₀} ∧
      IsConformingLESequence 3 (by decide) T₀.openSimplex P ∧
      HasVanishingMeshSize P ∧
      StrictMono φ ∧
      (∀ k : ℕ, T k ∈ P (φ k)) ∧
      IsUniqueLEDescendantSeq 3 (by decide) T ∧
      ¬ SatisfiesShapeRegularity P ∧
      ¬ SatisfiesNormalizedVolume P ∧
      ¬ SatisfiesGeneralizedZlamalCondition P ∧
      ¬ SatisfiesMinAngleCondition P ∧
      ¬ SatisfiesMaxAngleCondition P := by
  obtain ⟨T₀, P, T, φ, h0, hP0, hconf, _, _, hvan, hmono, hmem, _, hsr, hnv, hgz, hmin,
      hmax, huniq, _⟩ := conforming_realization_counterexample 3 (by decide)
  exact ⟨T₀, P, T, φ, h0, hP0, hconf, hvan, hmono, hmem, huniq (by decide),
    hsr, hnv, hgz, hmin, hmax⟩

/-- Stynes's (1983) implication in dimension `3`: a sharper `h_{3k} ≤ C · 2^{-k}` diameter decay
along a longest-edge bisection sequence would force a positive uniform lower bound on normalized
volume `|T_{3k}| / h_{T_{3k}}^3 ≥ |T_0| / C^3` (Section 1.1, L71–76). -/
theorem stynes_decay_implies_normalizedVolume {T : ℕ → Tet}
    (hle : IsLEDescendantSeq 2 (by decide) T) {C : ℝ} (hC : 0 < C)
    (hdecay : ∀ k : ℕ, (T (3 * k)).maxEdgeLength ≤ C * (1 / 2 : ℝ) ^ k) :
    ∀ k : ℕ, (T 0).volume / C ^ 3 ≤ normalizedVolume (T (3 * k)) := by
  intro k
  have hdesc := isLEDescendantIn_of_isLEDescendantSeq hle (3 * k)
  have hvol : (T (3 * k)).volume = (T 0).volume / (2 : ℝ) ^ (3 * k) :=
    isLEDescendantIn_volume hdesc
  have hpow : (2 : ℝ) ^ (3 * k) = ((2 : ℝ) ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
  have hcub : (T (3 * k)).maxEdgeLength ^ 3 ≤ C ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (T (3 * k)).maxEdgeLength_nonneg (hdecay k) 3
  have hmax_pos : 0 < (T (3 * k)).maxEdgeLength := (T (3 * k)).maxEdgeLength_pos
  have hrhs_pos : 0 < C ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3 := by positivity
  rw [normalizedVolume_def, hvol]
  have h1 : (T 0).volume / (2 : ℝ) ^ (3 * k) / (C ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3) ≤
      (T 0).volume / (2 : ℝ) ^ (3 * k) / (T (3 * k)).maxEdgeLength ^ 3 :=
    div_le_div_of_nonneg_left (div_nonneg (T 0).volume_pos.le (by positivity))
      (pow_pos hmax_pos 3) hcub
  have h2k_ne : ((2 : ℝ) ^ k) ^ 3 ≠ 0 := by positivity
  have heq :
      (T 0).volume / C ^ 3 =
        (T 0).volume / (2 : ℝ) ^ (3 * k) / (C ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3) := by
    rw [hpow, one_div, inv_pow, inv_pow]
    field_simp [hC.ne', h2k_ne]
  exact heq.trans_le h1

/-- Refutation of Stynes's (1983) sharper `h_{3k} ≤ C · 2^{-k}` decay bound in dimension `3` on
the `n = 2` bisection counterexample `smallDescendantSeq 2`. -/
theorem bisection_disproves_stynes_sharper_decay :
    ¬ ∃ C > 0, ∀ k : ℕ,
      (smallDescendantSeq 2 (by decide) (by decide) (3 * k)).maxEdgeLength ≤
        C * (1 / 2 : ℝ) ^ k := by
  rintro ⟨C, hC, hdecay⟩
  let T := smallDescendantSeq 2 (by decide) (by decide)
  have hlow := stynes_decay_implies_normalizedVolume
    (smallDescendantSeq_isLE 2 (by decide) (by decide)) hC hdecay
  have h0_pos : 0 < (T 0).volume / C ^ 3 := div_pos (T 0).volume_pos (pow_pos hC 3)
  have hlim_sub : Tendsto (fun m : ℕ ↦ normalizedVolume (T (2 * (3 * m)))) atTop (nhds 0) :=
    (tendsto_normalizedVolume_smallDescendantSeq (n := 2) (by decide) (by decide)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  obtain ⟨m, hm⟩ := (hlim_sub.eventually (gt_mem_nhds h0_pos)).exists
  have hlow' := hlow (2 * m)
  rw [show 3 * (2 * m) = 2 * (3 * m) by ring] at hlow'
  linarith

private lemma mapTet_horstQuotient (T : Tet) (f : Vec3 ≃ᵃⁱ[ℝ] Vec3) :
    horstQuotient (mapTet T f) = horstQuotient T := by
  have hmin : minAltitude (mapTet T f) = minAltitude T := by
    simp only [minAltitude_def, mapTet_height]
  rw [horstQuotient_def, horstQuotient_def, mapTet_maxEdgeLength, hmin]

private lemma reindexTet_horstQuotient (T : Tet) (σ : Fin 4 ≃ Fin 4) :
    horstQuotient (T.reindex σ) = horstQuotient T := by
  have hmin : minAltitude (T.reindex σ) = minAltitude T := by
    rw [minAltitude_def, minAltitude_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro i _
      refine (Finset.inf'_le _ (Finset.mem_univ (σ i))).trans_eq ?_
      rw [T.height_reindex σ, Function.comp_apply, σ.symm_apply_apply]
    · rw [Finset.le_inf'_iff]
      intro i _
      refine (Finset.inf'_le _ (Finset.mem_univ (σ.symm i))).trans_eq ?_
      rw [T.height_reindex σ, Function.comp_apply]
  rw [horstQuotient_def, horstQuotient_def, reindexTet_maxEdgeLength, hmin]

/-- Refutation of Horst's (1976) bounded-quotient assertion along the actual `n = 2` bisection
descendant sequence `smallDescendantSeq 2`: `horstQuotient → ∞` along even levels while the
element diameters converge to `0` (Section 1.1, L67; Section 4.1, L317–337). -/
theorem bisection_disproves_horst_quotient_bounded :
    Tendsto
        (fun k : ℕ ↦ horstQuotient (smallDescendantSeq 2 (by decide) (by decide) (2 * k)))
        atTop atTop ∧
      (¬ ∃ C > 0, ∀ m : ℕ,
        horstQuotient (smallDescendantSeq 2 (by decide) (by decide) m) ≤ C) ∧
      Tendsto
        (fun m : ℕ ↦ (smallDescendantSeq 2 (by decide) (by decide) m).maxEdgeLength)
        atTop (nhds 0) := by
  have ht :
      Tendsto
        (fun k : ℕ ↦ horstQuotient (smallDescendantSeq 2 (by decide) (by decide) (2 * k)))
        atTop atTop := by
    refine (tendsto_horstQuotient_smallTet_two one_pos).congr fun k ↦ ?_
    obtain ⟨f, σ, heq⟩ := smallDescendantSeq_even_congr 2 (by decide) (by decide) k
    rw [heq, reindexTet_horstQuotient, mapTet_horstQuotient]
  refine ⟨ht, ?_, tendsto_maxEdgeLength_zero_of_isLEDescendantSeq
    (smallDescendantSeq_isLE 2 (by decide) (by decide))⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop C).exists
  linarith [hC (2 * k)]

end Papers.arxiv_2609_29153
