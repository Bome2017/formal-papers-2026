module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Radon
public import Papers.arxiv_2608_21579.GeometricUpper

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centerpoint Upper Bound and Geometrically Realizable Learner

This module formalizes the weighted centerpoint theorem (via Helly's theorem), generic
tie-breaking perturbations of directions, and the geometrically realizable `O(d^2 log n + d k)`
deterministic learner for `d`-dimensional geometric ranking classes from Noga Alon, Shay Moran,
and Shlomo Moran, *Sorting from Counterexamples* (`arXiv:2608.21579v1`, Section 1.1 and
Section 5.1, lines 477–485 and 2124–2170), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.exists_mem_convexHull_weightedCenterpoint`: weighted centerpoint
  theorem for nonnegative weights over a finite family in a finite-dimensional real vector space.
* `Papers.arxiv_2608_21579.weightedCenterpoint`,
  `Papers.arxiv_2608_21579.centerpointDirection`,
  `Papers.arxiv_2608_21579.centerpointQuery`: weighted centerpoint of realizing directions and
  its tie-broken strict geometric query direction.
* `Papers.arxiv_2608_21579.isDirectionInduced_centerpointQuery`,
  `Papers.arxiv_2608_21579.pairwiseProb_centerpointQuery_ge`: geometric realizability and
  `1 / (d + 1)` pairwise support lower bound.
* `Papers.arxiv_2608_21579.centerpointGeometricLearner`,
  `Papers.arxiv_2608_21579.centerpoint_geometric_rankings_upper_bound`: deterministic
  `k`-oblivious geometrically realizable learner and `O(d^2 log n + d k)` query bound.

## Source correspondence

* Centerpoint alternative and geometric realizability: `main.tex`
  (Section 1.1, lines 477–485; Section 5.1, lines 2124–2170).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open Equiv Polynomial
open scoped ENNReal RealInnerProductSpace

/-! ### Weighted centerpoint theorem via Helly's theorem -/

private lemma sum_biUnion_le_of_nonneg_finset {α β : Type*} [DecidableEq β]
    {s : Finset α} {U : Finset β} {g : α → Finset β} {f : β → ℝ}
    (hsub : ∀ a ∈ s, g a ⊆ U) (hf : ∀ x ∈ U, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ x ∈ g a ∩ s.biUnion g, f x :=
      Finset.sum_nonneg fun x hx ↦
        hf x (hsub a (Finset.mem_insert_self a s) (Finset.mem_inter.mp hx).1)
    linarith [ih fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb)]

/-- **Weighted centerpoint theorem**: for any finite-dimensional real vector space `E`, finite set
`s : Finset I`, points `f : I → E`, and nonnegative weights `q : I → ℝ` of positive total sum `Q`,
there exists `c ∈ convexHull ℝ (f '' s)` such that every closed halfspace `{x | φ c ≤ φ x}`
defined by a linear functional `φ : E →ₗ[ℝ] ℝ` carries weight at least `Q / (finrank ℝ E + 1)`. -/
theorem exists_mem_convexHull_weightedCenterpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {I : Type*} {s : Finset I} {f : I → E} {q : I → ℝ}
    (hq_nn : ∀ i ∈ s, 0 ≤ q i) (hQ_pos : 0 < ∑ i ∈ s, q i) :
    ∃ c ∈ convexHull ℝ (f '' (s : Set I)), ∀ φ : E →ₗ[ℝ] ℝ,
      (∑ i ∈ s, q i) / ((Module.finrank ℝ E : ℝ) + 1) ≤
        ∑ i ∈ s with φ c ≤ φ (f i), q i := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let Q : ℝ := ∑ i ∈ s, q i
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ℱ : Finset (Finset I) :=
    s.powerset.filter fun A ↦ ((d : ℝ) / ((d : ℝ) + 1)) * Q < ∑ i ∈ A, q i
  have hs_mem : s ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    have hlt : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one hd1_pos).mpr (lt_add_one (d : ℝ))
    simpa [Q] using mul_lt_of_lt_one_left hQ_pos hlt
  let K : Finset I → Set E := fun A ↦ convexHull ℝ (f '' (A : Set I))
  have hK_conv : ∀ A ∈ ℱ, Convex ℝ (K A) := fun A _ ↦ convex_convexHull ℝ _
  have hK_inter : ∀ G ⊆ ℱ, G.card ≤ Module.finrank ℝ E + 1 →
      (⋂ A ∈ G, K A).Nonempty := by
    intro G hG_sub hG_card
    by_cases hG_emp : G = ∅
    · subst hG_emp
      exact ⟨0, by simp⟩
    · have hG_ne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG_emp
      have hcomp_lt : ∀ A ∈ G, ∑ i ∈ s \ A, q i < Q / ((d : ℝ) + 1) := fun A hA ↦ by
        have hAℱ := Finset.mem_filter.mp (hG_sub hA)
        have hAs : A ⊆ s := Finset.mem_powerset.mp hAℱ.1
        have hsplit : ∑ i ∈ s \ A, q i + ∑ i ∈ A, q i = Q :=
          Finset.sum_sdiff hAs
        have halg : ((d : ℝ) / ((d : ℝ) + 1)) * Q + Q / ((d : ℝ) + 1) = Q := by
          field_simp
        linarith [hAℱ.2]
      let B : Finset I := G.biUnion fun A ↦ s \ A
      have hB_sub : B ⊆ s := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.sdiff_subset
      have hB_le : ∑ i ∈ B, q i ≤ ∑ A ∈ G, ∑ i ∈ s \ A, q i :=
        sum_biUnion_le_of_nonneg_finset (fun _ _ ↦ Finset.sdiff_subset) hq_nn
      have hG_lt : ∑ A ∈ G, ∑ i ∈ s \ A, q i < ∑ _A ∈ G, (Q / ((d : ℝ) + 1)) :=
        Finset.sum_lt_sum_of_nonempty hG_ne fun A hA ↦ hcomp_lt A hA
      have hG_le : ∑ _A ∈ G, (Q / ((d : ℝ) + 1)) ≤ Q := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard_r : (G.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hG_card
        calc (G.card : ℝ) * (Q / ((d : ℝ) + 1))
          _ ≤ ((d : ℝ) + 1) * (Q / ((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hcard_r (div_nonneg hQ_pos.le hd1_pos.le)
          _ = Q := mul_div_cancel₀ Q hd1_pos.ne'
      have hB_lt : ∑ i ∈ B, q i < Q := hB_le.trans_lt (hG_lt.trans_le hG_le)
      have hex : ∃ i₀ ∈ s, i₀ ∉ B := by
        by_contra hall
        push Not at hall
        have hsB : s ⊆ B := fun i hi ↦ hall i hi
        have hsum_le : Q ≤ ∑ i ∈ B, q i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsB fun i hi _ ↦ hq_nn i (hB_sub hi)
        linarith
      obtain ⟨i₀, hi₀_s, hi₀_nB⟩ := hex
      refine ⟨f i₀, Set.mem_iInter₂.mpr fun A hA ↦ subset_convexHull ℝ _ ⟨i₀, ?_, rfl⟩⟩
      by_contra hi₀_nA
      exact hi₀_nB (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_sdiff.mpr ⟨hi₀_s, hi₀_nA⟩⟩)
  obtain ⟨c, hc⟩ := Convex.helly_theorem' hK_conv hK_inter
  refine ⟨c, Set.mem_iInter₂.mp hc s hs_mem, fun φ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let A : Finset I := s.filter fun i ↦ φ (f i) < φ c
  have hA_sub : A ⊆ s := Finset.filter_subset _ _
  have hsdiff : s \ A = s.filter fun i ↦ φ c ≤ φ (f i) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, A]
    exact ⟨fun ⟨hi, hna⟩ ↦ ⟨hi, not_lt.mp fun hlt' ↦ hna ⟨hi, hlt'⟩⟩,
      fun ⟨hi, hle⟩ ↦ ⟨hi, fun h ↦ not_le_of_gt h.2 hle⟩⟩
  have hsplit : ∑ i ∈ s \ A, q i + ∑ i ∈ A, q i = Q := Finset.sum_sdiff hA_sub
  rw [hsdiff] at hsplit
  have hA_mem : A ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, ?_⟩
    have halg : Q - Q / ((d : ℝ) + 1) = ((d : ℝ) / ((d : ℝ) + 1)) * Q := by
      field_simp
      ring
    change ∑ i ∈ s with φ c ≤ φ (f i), q i < Q / ((d : ℝ) + 1) at hlt
    linarith
  have hcA : c ∈ K A := Set.mem_iInter₂.mp hc A hA_mem
  have hK_sub : K A ⊆ {x : E | φ x < φ c} := by
    refine convexHull_min (by rintro _ ⟨i, hiA, rfl⟩; exact (Finset.mem_filter.mp hiA).2) ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · calc a * φ x + b * φ y < a * φ c + b * φ c :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
              (mul_le_mul_of_nonneg_left hy.le hb)
        _ = φ c := by rw [← add_mul, hab, one_mul]
  exact lt_irrefl (φ c) (hK_sub hcA)

/-! ### Generic tie-breaking perturbations and geometric query direction -/

private lemma exists_separating_direction {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hv_inj : ∀ i j : Fin n, i ≠ j → v i ≠ v j) :
    ∃ u : EuclideanSpace ℝ (Fin d), ∀ i j : Fin n, i ≠ j → ⟪v j - v i, u⟫ ≠ 0 := by
  classical
  let P : Fin n → Fin n → ℝ[X] := fun i j ↦
    ∑ r : Fin d, C (v j r - v i r) * X ^ r.1
  have hP_ne : ∀ i j : Fin n, i ≠ j → P i j ≠ 0 := fun i j hij h0 ↦ by
    apply hv_inj i j hij
    ext r
    have hcoeff : (P i j).coeff r.1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hsum : (P i j).coeff r.1 = v j r - v i r := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single r]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro s _ hs_ne
        have hval_ne : r.1 ≠ s.1 := fun heq ↦ hs_ne (Fin.ext heq).symm
        simp only [Polynomial.coeff_C_mul_X_pow, hval_ne, ↓reduceIte]
      · intro hr_nmem
        exact (hr_nmem (Finset.mem_univ r)).elim
    linarith
  let badT : Finset ℝ :=
    (Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2).biUnion
      fun uv ↦ (P uv.1 uv.2).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
  let u : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun r : Fin d ↦ t ^ r.1)
  refine ⟨u, fun i j hij ↦ ?_⟩
  have heval : ⟪v j - v i, u⟫ = (P i j).eval t := by
    dsimp only [P]
    rw [PiLp.inner_apply, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RCLike.inner_apply, PiLp.sub_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, u]
    change t ^ r.1 * (v j r - v i r) = (v j r - v i r) * t ^ r.1
    ring
  rw [heval]
  intro hroot
  apply ht
  refine Finset.mem_biUnion.mpr ⟨(i, j),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne i j hij)).mpr hroot)

private lemma exists_tieBreaking_direction {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hv_inj : ∀ i j : Fin n, i ≠ j → v i ≠ v j) (c : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      (∀ i j : Fin n, i ≠ j → ⟪v i, w⟫ ≠ ⟪v j, w⟫) ∧
      (∀ i j : Fin n, ⟪v i, c⟫ < ⟪v j, c⟫ → ⟪v i, w⟫ < ⟪v j, w⟫) := by
  classical
  obtain ⟨u, hu⟩ := exists_separating_direction hv_inj
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun uv ↦ ⟪v uv.1, c⟫ < ⟪v uv.2, c⟫
  let M : ℝ := 1 + ∑ uv : Fin n × Fin n, |⟪v uv.2 - v uv.1, u⟫|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ uv : Fin n × Fin n, |⟪v uv.2 - v uv.1, u⟫| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  let δ : ℝ := if hE : E.Nonempty then
      ((E.image fun uv ↦ ⟪v uv.2, c⟫ - ⟪v uv.1, c⟫).min'
        (Finset.image_nonempty.mpr hE)) / M
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hE
    · refine div_pos ?_ hM_pos
      have hmem := Finset.min'_mem
        (E.image fun uv ↦ ⟪v uv.2, c⟫ - ⟪v uv.1, c⟫)
        (Finset.image_nonempty.mpr hE)
      obtain ⟨uv, huv, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact sub_pos.mpr (Finset.mem_filter.mp huv).2
    · exact zero_lt_one
  let badScales : Set ℝ :=
    ⋃ uv ∈ (Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
      {-⟪v uv.2 - v uv.1, c⟫ / ⟪v uv.2 - v uv.1, u⟫}
  have hbad_fin : badScales.Finite :=
    Finset.finite_toSet _ |>.biUnion fun _ _ ↦ Set.finite_singleton _
  have hinf : (Set.Ioo (0 : ℝ) δ \ badScales).Infinite :=
    (Set.Ioo_infinite hδ_pos).sdiff hbad_fin
  obtain ⟨ε, hε_Ioo, hε_nbad⟩ := hinf.nonempty
  refine ⟨c + ε • u, fun i j hij heq ↦ ?_, fun i j hij ↦ ?_⟩
  · apply hε_nbad
    simp only [badScales, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_singleton_iff, Prod.exists]
    refine ⟨i, j, hij, ?_⟩
    have hdiff_zero : ⟪v j - v i, c + ε • u⟫ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      exact heq.symm
    rw [inner_add_right, real_inner_smul_right] at hdiff_zero
    exact eq_div_of_mul_eq (hu i j hij) (by linarith)
  · have hE : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hδ_eq : δ = ((E.image fun uv ↦ ⟪v uv.2, c⟫ - ⟪v uv.1, c⟫).min'
        (Finset.image_nonempty.mpr ⟨(i, j), hE⟩)) / M := by
      have hE_ne : E.Nonempty := ⟨(i, j), hE⟩
      dsimp only [δ]
      simp only [hE_ne, ↓reduceDIte]
    have hgap_ge : δ * M ≤ ⟪v j, c⟫ - ⟪v i, c⟫ := by
      rw [hδ_eq, div_mul_cancel₀ _ hM_pos.ne']
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hE)
    have hbd_u : |⟪v j - v i, u⟫| ≤ M := by
      have h1 : |⟪v j - v i, u⟫| ≤ ∑ uv : Fin n × Fin n, |⟪v uv.2 - v uv.1, u⟫| :=
        Finset.single_le_sum (f := fun uv : Fin n × Fin n ↦ |⟪v uv.2 - v uv.1, u⟫|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))
      dsimp [M]
      linarith
    have hlin_bd : |ε * ⟪v j - v i, u⟫| < δ * M := by
      rw [abs_mul, abs_of_pos hε_Ioo.1]
      exact (mul_le_mul_of_nonneg_left hbd_u hε_Ioo.1.le).trans_lt
        (mul_lt_mul_of_pos_right hε_Ioo.2 hM_pos)
    have hneg_lt := (abs_lt.mp hlin_bd).1
    have hstep : 0 < ⟪v j - v i, c⟫ + ε * ⟪v j - v i, u⟫ := by
      rw [inner_sub_left]
      linarith
    rw [← real_inner_smul_right, ← inner_add_right, inner_sub_left] at hstep
    linarith

private lemma inj_of_geometric {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    {H : Set (Perm (Fin n))}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hne : H.Nonempty) : ∀ i j : Fin n, i ≠ j → v i ≠ v j := by
  obtain ⟨π₀, hπ₀⟩ := hne
  obtain ⟨w₀, hw₀⟩ := hv π₀ hπ₀
  intro i j hij heq
  rcases precedes_total_of_ne π₀ hij with h | h <;>
  · have hlt := ((isDirectionInduced_def v w₀ π₀).mp hw₀ _ _).mp h
    rw [heq] at hlt
    exact lt_irrefl _ hlt

/-- Weighted centerpoint `c` of chosen realizing directions `{w_π | π ∈ H}` under weights `q`. -/
noncomputable def weightedCenterpoint {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : (∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π) ∧
      (∀ π ∈ H, 0 ≤ q π) ∧ 0 < ∑ π ∈ classFinset H, q π then
    (exists_mem_convexHull_weightedCenterpoint (s := classFinset H)
      (f := fun π ↦ if hπ : π ∈ H then (h.1 π hπ).choose else 0)
      (fun π hπ ↦ h.2.1 π (mem_classFinset_iff.mp hπ)) h.2.2).choose
  else 0

private lemma weightedCenterpoint_spec {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hq_nn : ∀ π ∈ H, 0 ≤ q π) (hQ_pos : 0 < geomTotalWeight H q) :
    ∃ f : Perm (Fin n) → EuclideanSpace ℝ (Fin d),
      (∀ π ∈ H, IsDirectionInduced v (f π) π) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
        geomTotalWeight H q / ((d : ℝ) + 1) ≤
          ∑ π ∈ classFinset H with φ (weightedCenterpoint v H q) ≤ φ (f π), q π := by
  classical
  have hQ_sum : 0 < ∑ π ∈ classFinset H, q π := geomTotalWeight_def H q ▸ hQ_pos
  have hcond : (∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π) ∧
      (∀ π ∈ H, 0 ≤ q π) ∧ 0 < ∑ π ∈ classFinset H, q π := ⟨hv, hq_nn, hQ_sum⟩
  let f : Perm (Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun π ↦ if hπ : π ∈ H then (hcond.1 π hπ).choose else 0
  have hwc_eq : weightedCenterpoint v H q =
      (exists_mem_convexHull_weightedCenterpoint (s := classFinset H) (f := f)
        (fun π hπ ↦ hcond.2.1 π (mem_classFinset_iff.mp hπ)) hcond.2.2).choose := by
    dsimp only [weightedCenterpoint]
    split_ifs; rfl
  refine ⟨f, fun π hπ ↦ ?_, fun φ ↦ ?_⟩
  · have hfπ : f π = (hcond.1 π hπ).choose := by simp only [f, hπ, ↓reduceDIte]
    rw [hfπ]
    exact (hcond.1 π hπ).choose_spec
  · have hprop := (exists_mem_convexHull_weightedCenterpoint (s := classFinset H) (f := f)
      (fun π hπ ↦ hcond.2.1 π (mem_classFinset_iff.mp hπ)) hcond.2.2).choose_spec.2 φ
    rw [← hwc_eq] at hprop
    rw [finrank_euclideanSpace_fin, ← geomTotalWeight_def] at hprop
    exact hprop

/-- Generic tie-breaking direction `w` sufficiently close to `weightedCenterpoint v H q` when
`v` is injective (defaulting to `0` otherwise). -/
noncomputable def centerpointDirection {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hv_inj : ∀ i j : Fin n, i ≠ j → v i ≠ v j then
    (exists_tieBreaking_direction hv_inj (weightedCenterpoint v H q)).choose
  else 0

private lemma centerpointDirection_spec {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    (hv_inj : ∀ i j : Fin n, i ≠ j → v i ≠ v j) :
    (∀ i j : Fin n, i ≠ j →
      ⟪v i, centerpointDirection v H q⟫ ≠ ⟪v j, centerpointDirection v H q⟫) ∧
    (∀ i j : Fin n, ⟪v i, weightedCenterpoint v H q⟫ < ⟪v j, weightedCenterpoint v H q⟫ →
      ⟪v i, centerpointDirection v H q⟫ < ⟪v j, centerpointDirection v H q⟫) := by
  classical
  have hdir : centerpointDirection v H q =
      (exists_tieBreaking_direction hv_inj (weightedCenterpoint v H q)).choose := by
    dsimp only [centerpointDirection]
    split_ifs; rfl
  rw [hdir]
  exact (exists_tieBreaking_direction hv_inj (weightedCenterpoint v H q)).choose_spec

/-- Ranking induced by sorting the projections `⟪v i, centerpointDirection v H q⟫`. -/
noncomputable def centerpointQuery {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) : Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ ⟪v i, centerpointDirection v H q⟫)

theorem centerpointQuery_def {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) :
    centerpointQuery v H q = Tuple.sort (fun i : Fin n ↦ ⟪v i, centerpointDirection v H q⟫) := by
  rfl

private lemma isDirectionInduced_of_strict {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)} (hsep : ∀ i j : Fin n, i ≠ j → ⟪v i, w⟫ ≠ ⟪v j, w⟫) :
    IsDirectionInduced v w (Tuple.sort (fun i : Fin n ↦ ⟪v i, w⟫)) := by
  let π := Tuple.sort (fun i : Fin n ↦ ⟪v i, w⟫)
  have hmono := Tuple.monotone_sort (fun r : Fin n ↦ ⟪v r, w⟫)
  rw [isDirectionInduced_def]
  intro i j
  constructor
  · intro hij
    have hle : ⟪v i, w⟫ ≤ ⟪v j, w⟫ := by
      simpa [π] using hmono (le_of_lt (precedes_iff.mp hij))
    exact lt_of_le_of_ne hle (hsep i j (ne_of_precedes hij))
  · intro hlt
    by_contra hnot
    have hle_perm : π.symm j ≤ π.symm i := not_lt.mp (precedes_iff.not.mp hnot)
    have hle_val : ⟪v j, w⟫ ≤ ⟪v i, w⟫ := by
      simpa [π] using hmono hle_perm
    linarith

/-- Whenever `v` separates distinct items (in particular whenever `H` is a nonempty geometric
class represented by `v`), `centerpointQuery v H q` is induced by `centerpointDirection v H q`. -/
theorem isDirectionInduced_centerpointQuery {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hne : H.Nonempty) :
    IsDirectionInduced v (centerpointDirection v H q) (centerpointQuery v H q) := by
  rw [centerpointQuery_def]
  exact isDirectionInduced_of_strict
    (centerpointDirection_spec v H q (inj_of_geometric hv hne)).1

/-- Any pair `i ≺ j` ordered by `centerpointQuery v H q` carries at least `1 / (d + 1)` of the
current total weight under `q`. -/
theorem pairwiseProb_centerpointQuery_ge {n d : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hq_nn : ∀ π ∈ H, 0 ≤ q π) (hQ_pos : 0 < geomTotalWeight H q) {i j : Fin n}
    (hij : Precedes (centerpointQuery v H q) i j) :
    1 / ((d : ℝ) + 1) ≤ pairwiseProb H q i j := by
  classical
  have hne : H.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcf : classFinset H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦ by
      have hmem : π ∈ H := mem_classFinset_iff.mp hπ
      rw [hemp] at hmem
      exact hmem
    rw [geomTotalWeight_def, hcf, Finset.sum_empty] at hQ_pos
    exact lt_irrefl 0 hQ_pos
  have hv_inj := inj_of_geometric hv hne
  obtain ⟨f, hf_ind, hwc_prop⟩ := weightedCenterpoint_spec v H q hv hq_nn hQ_pos
  have hind := isDirectionInduced_centerpointQuery v H q hv hne
  have hlt_w : ⟪v i, centerpointDirection v H q⟫ < ⟪v j, centerpointDirection v H q⟫ :=
    ((isDirectionInduced_def v _ _).mp hind i j).mp hij
  have hpres := (centerpointDirection_spec v H q hv_inj).2
  have hc_le : ⟪v i, weightedCenterpoint v H q⟫ ≤ ⟪v j, weightedCenterpoint v H q⟫ := by
    by_contra hlt_rev
    exact lt_asymm hlt_w (hpres j i (not_le.mp hlt_rev))
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ⟪v j - v i, w⟫
      map_add' := fun x y ↦ inner_add_right _ x y
      map_smul' := fun r x ↦ by simp [real_inner_smul_right] }
  have hφ_c : 0 ≤ φ (weightedCenterpoint v H q) := by
    change 0 ≤ ⟪v j - v i, weightedCenterpoint v H q⟫
    rw [inner_sub_left]
    linarith
  have hcenter := hwc_prop φ
  have hsub : (classFinset H).filter (fun π ↦ φ (weightedCenterpoint v H q) ≤ φ (f π)) ⊆
      precedesFinset H i j := fun π hπ ↦ by
    obtain ⟨hπC, hπφ⟩ := Finset.mem_filter.mp hπ
    have hπH : π ∈ H := mem_classFinset_iff.mp hπC
    refine mem_precedesFinset_iff.mpr ⟨hπH, ?_⟩
    have h0_le : 0 ≤ ⟪v j - v i, f π⟫ := by
      change 0 ≤ ⟪v j - v i, weightedCenterpoint v H q⟫ at hφ_c
      change ⟪v j - v i, weightedCenterpoint v H q⟫ ≤ ⟪v j - v i, f π⟫ at hπφ
      linarith
    have hw_le : ⟪v i, f π⟫ ≤ ⟪v j, f π⟫ := by
      rw [inner_sub_left] at h0_le
      linarith
    rcases precedes_total_of_ne π (ne_of_precedes hij) with h1 | h2
    · exact h1
    · exfalso
      have hlt_rev := ((isDirectionInduced_def v _ π).mp (hf_ind π hπH) j i).mp h2
      linarith
  have hsum_le : ∑ π ∈ (classFinset H).filter
        (fun π ↦ φ (weightedCenterpoint v H q) ≤ φ (f π)), q π ≤
      ∑ π ∈ precedesFinset H i j, q π :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun π hπ _ ↦
      hq_nn π (mem_precedesFinset_iff.mp hπ).1
  rw [pairwiseProb_def, le_div_iff₀ hQ_pos]
  have halg : 1 / ((d : ℝ) + 1) * geomTotalWeight H q =
      geomTotalWeight H q / ((d : ℝ) + 1) := by ring
  linarith [hcenter.trans hsum_le]

/-! ### Geometrically realizable centerpoint learner and convergence bound -/

/-- Single-round multiplicative weight update halving weights of rankings agreeing with
`centerpointQuery v H q` on counterexample pair `p`. -/
noncomputable def centerpointStepWeight {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) (p : ItemPair n) : Perm (Fin n) → ℝ :=
  let πHat := centerpointQuery v H q
  fun π ↦ by classical exact if AgreesOnPair π πHat p then (1 / 2 : ℝ) * q π else q π

theorem centerpointStepWeight_of_agreesOnPair {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    {p : ItemPair n} {π : Perm (Fin n)} (h : AgreesOnPair π (centerpointQuery v H q) p) :
    centerpointStepWeight v H q p π = (1 / 2 : ℝ) * q π := by
  classical simp [centerpointStepWeight, h]

theorem centerpointStepWeight_of_not_agreesOnPair {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    {p : ItemPair n} {π : Perm (Fin n)} (h : ¬ AgreesOnPair π (centerpointQuery v H q) p) :
    centerpointStepWeight v H q p π = q π := by
  classical simp [centerpointStepWeight, h]

/-- Accumulated weights along counterexample history `cs` for `centerpointGeometricLearner`. -/
noncomputable def centerpointWeight {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (cs : List (ItemPair n)) : Perm (Fin n) → ℝ :=
  cs.foldl (centerpointStepWeight v H) (fun _ ↦ 1)

@[simp]
theorem centerpointWeight_nil {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) : centerpointWeight v H [] = fun _ ↦ 1 := by rfl

@[simp]
theorem centerpointWeight_append_singleton {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (cs : List (ItemPair n)) (p : ItemPair n) :
    centerpointWeight v H (cs ++ [p]) =
      centerpointStepWeight v H (centerpointWeight v H cs) p := by
  simp [centerpointWeight]

theorem centerpointWeight_pos {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (cs : List (ItemPair n)) (π : Perm (Fin n)) :
    0 < centerpointWeight v H cs π := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs p ih =>
    rw [centerpointWeight_append_singleton]
    by_cases h : AgreesOnPair π (centerpointQuery v H (centerpointWeight v H cs)) p
    · rw [centerpointStepWeight_of_agreesOnPair h]; linarith
    · rw [centerpointStepWeight_of_not_agreesOnPair h]; exact ih

/-- Deterministic `k`-oblivious learner selecting a tie-broken weighted centerpoint direction in
the ambient geometric representation `v`. -/
noncomputable def centerpointGeometricLearner {n d : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (H : Set (Perm (Fin n))) : DetLearner n :=
  fun cs ↦ centerpointQuery v H (centerpointWeight v H cs)

@[simp]
theorem centerpointGeometricLearner_apply {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (H : Set (Perm (Fin n))) (cs : List (ItemPair n)) :
    centerpointGeometricLearner v H cs = centerpointQuery v H (centerpointWeight v H cs) := by
  rfl

/-- Every query made by `centerpointGeometricLearner v H` is realized by a direction `w ∈ ℝ^d`
under the representation `v` whenever `H` is nonempty. -/
theorem exists_isDirectionInduced_centerpointGeometricLearner {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hne : H.Nonempty) (cs : List (ItemPair n)) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      IsDirectionInduced v w (centerpointGeometricLearner v H cs) :=
  ⟨centerpointDirection v H (centerpointWeight v H cs),
    isDirectionInduced_centerpointQuery v H (centerpointWeight v H cs) hv hne⟩

/-- When `H` consists of all rankings induced by directions under `v` (and is nonempty), every
query of `centerpointGeometricLearner v H` belongs to `H` itself. -/
theorem centerpointGeometricLearner_mem_of_eq_allDirectionInduced {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))}
    (hH : H = {π : Perm (Fin n) | ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π})
    (hne : H.Nonempty) (cs : List (ItemPair n)) :
    centerpointGeometricLearner v H cs ∈ H := by
  have hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π := by
    intro π hπ
    exact (Set.ext_iff.mp hH π).mp hπ
  exact (Set.ext_iff.mp hH (centerpointGeometricLearner v H cs)).mpr
    (exists_isDirectionInduced_centerpointGeometricLearner hv hne cs)

private lemma disjoint_precedesFinset' {n : ℕ} (H : Set (Perm (Fin n))) (i j : Fin n) :
    Disjoint (precedesFinset H i j) (precedesFinset H j i) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    precedes_asymm (mem_precedesFinset_iff.mp h1).2 (mem_precedesFinset_iff.mp h2).2

private lemma precedesFinset_union_swap' {n : ℕ} (H : Set (Perm (Fin n))) {i j : Fin n}
    (hne : i ≠ j) : precedesFinset H i j ∪ precedesFinset H j i = classFinset H := by
  ext π
  simp only [Finset.mem_union, mem_precedesFinset_iff, mem_classFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hH ↦ (precedes_total_of_ne π hne).imp (⟨hH, ·⟩) (⟨hH, ·⟩)⟩

private lemma sum_precedesFinset_add_swap' {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    {i j : Fin n} (hne : i ≠ j) :
    (∑ π ∈ precedesFinset H i j, q π) + (∑ π ∈ precedesFinset H j i, q π) =
      geomTotalWeight H q := by
  rw [← Finset.sum_union (disjoint_precedesFinset' H i j), precedesFinset_union_swap' H hne,
    geomTotalWeight_def]

theorem geomTotalWeight_centerpointStepWeight_le {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hq_nn : ∀ π ∈ H, 0 ≤ q π) (hQ_pos : 0 < geomTotalWeight H q) (p : ItemPair n) :
    geomTotalWeight H (centerpointStepWeight v H q p) ≤
      (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q := by
  suffices ∀ {a b : Fin n} (hab : a ≠ b), Precedes (centerpointQuery v H q) a b →
      geomTotalWeight H (centerpointStepWeight v H q (mkItemPair hab)) ≤
        (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q by
    obtain ⟨s, hs⟩ := p
    induction s using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp hs
      rw [show (⟨s(i, j), hs⟩ : ItemPair n) = mkItemPair hne by rw [mkItemPair_def]]
      rcases precedes_total_of_ne (centerpointQuery v H q) hne with hij | hji
      · exact this hne hij
      · rw [← mkItemPair_symm hne]; exact this hne.symm hji
  intro a b hab hprec
  have hstep_sum : geomTotalWeight H (centerpointStepWeight v H q (mkItemPair hab)) =
      geomTotalWeight H q - (1 / 2 : ℝ) * ∑ π ∈ precedesFinset H a b, q π := by
    rw [geomTotalWeight_def, ← precedesFinset_union_swap' H hab,
      Finset.sum_union (disjoint_precedesFinset' H a b)]
    have hleft : ∑ π ∈ precedesFinset H a b,
          centerpointStepWeight v H q (mkItemPair hab) π =
        (1 / 2 : ℝ) * ∑ π ∈ precedesFinset H a b, q π := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ ↦ centerpointStepWeight_of_agreesOnPair ?_
      rw [agreesOnPair_mkItemPair]
      exact iff_of_true (mem_precedesFinset_iff.mp hπ).2 hprec
    have hright : ∑ π ∈ precedesFinset H b a,
          centerpointStepWeight v H q (mkItemPair hab) π =
        ∑ π ∈ precedesFinset H b a, q π :=
      Finset.sum_congr rfl fun π hπ ↦ centerpointStepWeight_of_not_agreesOnPair <|
        (agreesOnPair_mkItemPair hab).not.mpr fun hiff ↦
          precedes_asymm (mem_precedesFinset_iff.mp hπ).2 (hiff.mpr hprec)
    rw [hleft, hright]
    linarith [sum_precedesFinset_add_swap' H q hab]
  have hsupp := pairwiseProb_centerpointQuery_ge hv hq_nn hQ_pos hprec
  rw [pairwiseProb_def, le_div_iff₀ hQ_pos] at hsupp
  have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have halg : geomTotalWeight H q - (1 / 2 : ℝ) * (1 / ((d : ℝ) + 1) * geomTotalWeight H q) =
      (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q := by field_simp
  linarith

theorem geomTotalWeight_centerpointWeight_le {n d : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π)
    (hne : H.Nonempty) (cs : List (ItemPair n)) :
    geomTotalWeight H (centerpointWeight v H cs) ≤
      ((classFinset H).card : ℝ) * (1 - 1 / (2 * ((d : ℝ) + 1))) ^ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [geomTotalWeight_def]
  | append_singleton cs p ih =>
    obtain ⟨π₀, hπ₀⟩ := hne
    have hQ_pos : 0 < geomTotalWeight H (centerpointWeight v H cs) := geomTotalWeight_def H _ ▸
      Finset.sum_pos' (fun π _ ↦ (centerpointWeight_pos v H cs π).le)
        ⟨π₀, mem_classFinset_iff.mpr hπ₀, centerpointWeight_pos v H cs π₀⟩
    have hstep := geomTotalWeight_centerpointStepWeight_le hv
      (fun π _ ↦ (centerpointWeight_pos v H cs π).le) hQ_pos p
    have hfac_nonneg : 0 ≤ 1 - 1 / (2 * ((d : ℝ) + 1)) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ 2 * ((d : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) d])]
    rw [centerpointWeight_append_singleton, List.length_append, List.length_singleton, pow_succ]
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)).trans_eq (by ring)

theorem target_centerpointWeight_ge {n d k T : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))} {target : Perm (Fin n)}
    {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O) {qs : List (Perm (Fin n))}
    {cs : List (ItemPair n)}
    (hh : counterexampleHistory (centerpointGeometricLearner v H) O T = some (qs, cs)) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ centerpointWeight v H cs target := by
  have hunt_le := untruthfulCount_zipWith_le_of_counterexampleHistory hO hh
  have heq : ∀ {t : ℕ} {qs' : List (Perm (Fin n))} {cs' : List (ItemPair n)},
      counterexampleHistory (centerpointGeometricLearner v H) O t = some (qs', cs') →
      centerpointWeight v H cs' target = (1 / 2 : ℝ) ^ untruthfulCount target
        (List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs' cs') := by
    intro t
    induction t with
    | zero =>
      intro qs' cs' h0
      simp only [counterexampleHistory_zero, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      simp
    | succ t ih =>
      intro qs' cs' hs
      simp only [counterexampleHistory_succ] at hs
      cases ht : counterexampleHistory (centerpointGeometricLearner v H) O t with
      | none => simp [ht] at hs
      | some pair =>
        rcases pair with ⟨q₀, c₀⟩
        simp only [ht, centerpointGeometricLearner_apply] at hs
        cases hreply : O q₀ (centerpointQuery v H (centerpointWeight v H c₀)) with
        | correct => simp [hreply] at hs
        | counterexample p =>
          simp only [hreply, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨hqlen, hclen, _, _⟩ := counterexampleHistory_eq_some_spec ht
          rw [centerpointWeight_append_singleton, List.zipWith_append (by omega),
            untruthfulCount_append]
          simp only [List.zipWith_cons_cons, List.zipWith_nil_right]
          by_cases hunt :
              IsUntruthfulPair (centerpointQuery v H (centerpointWeight v H c₀)) target p
          · have hag := agreesOnPair_symm.mpr (isUntruthfulPair_iff.mp hunt)
            rw [centerpointStepWeight_of_agreesOnPair hag, ih ht,
              untruthfulCount_cons_of_isUntruthfulPair hunt [], untruthfulCount_nil]
            ring
          · have htr := not_isUntruthfulPair_iff.mp hunt
            have hnag := agreesOnPair_symm.not.mpr (isTruthfulPair_iff.mp htr)
            rw [centerpointStepWeight_of_not_agreesOnPair hnag, ih ht,
              untruthfulCount_cons_of_isTruthfulPair htr [], untruthfulCount_nil, add_zero]
  have hzpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
  rw [hzpow, heq hh]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hunt_le

theorem counterexample_rounds_le_centerpointGeometricLearner {n d k T : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin d)} {H : Set (Perm (Fin n))} {target : Perm (Fin n)}
    {O : CounterexampleOracle n} {qs : List (Perm (Fin n))} {cs : List (ItemPair n)}
    (hv : ∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π) (ht : target ∈ H)
    (hO : IsAdmissibleOracle k target O)
    (hh : counterexampleHistory (centerpointGeometricLearner v H) O T = some (qs, cs)) :
    (T : ℝ) ≤ 8 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) := by
  obtain ⟨_, hlenC, _, _⟩ := counterexampleHistory_eq_some_spec hh
  have hgeom : IsGeometricRankingClass d H := (isGeometricRankingClass_def d H).mpr ⟨v, hv⟩
  by_cases hn : 2 ≤ n
  · have hd1 : 1 ≤ d := one_le_dim_of_mem_geometricRankingClass hgeom hn ht
    let x : ℝ := 1 / (2 * ((d : ℝ) + 1))
    have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hx_pos : 0 < x := by positivity
    have h1mx_pos : 0 < 1 - x := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ 2 * ((d : ℝ) + 1) by linarith)]
    have hlow := target_centerpointWeight_ge hO hh
    have hle_tot : centerpointWeight v H cs target ≤
        geomTotalWeight H (centerpointWeight v H cs) :=
      geomTotalWeight_def H _ ▸ Finset.single_le_sum
        (fun π _ ↦ (centerpointWeight_pos v H cs π).le) (mem_classFinset_iff.mpr ht)
    have htot_le : geomTotalWeight H (centerpointWeight v H cs) ≤
        ((classFinset H).card : ℝ) * (1 - x) ^ T := by
      simpa [x, hlenC] using geomTotalWeight_centerpointWeight_le hv ⟨target, ht⟩ cs
    have hineq : (2 : ℝ)⁻¹ ^ k ≤ ((classFinset H).card : ℝ) * (1 - x) ^ T := by
      linarith [show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k by rw [zpow_neg, zpow_natCast, inv_pow]]
    have hcard_pos : 0 < ((classFinset H).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨target, mem_classFinset_iff.mpr ht⟩
    have hlog_ineq := Real.log_le_log (by positivity) hineq
    rw [Real.log_pow, Real.log_inv, Real.log_mul hcard_pos.ne' (pow_pos h1mx_pos T).ne',
      Real.log_pow] at hlog_ineq
    have hlog1mx : Real.log (1 - x) ≤ -x := by
      have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      simpa using Real.log_le_log h1mx_pos hexp
    have hTx : (T : ℝ) * x ≤ Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left (show x ≤ -Real.log (1 - x) by linarith)
        (Nat.cast_nonneg T)]
    have hT_mid : (T : ℝ) ≤
        2 * ((d : ℝ) + 1) * (Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_left hTx (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1))
      have hlhs : 2 * ((d : ℝ) + 1) * ((T : ℝ) * x) = (T : ℝ) := by dsimp [x]; field_simp
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using Real.log_le_log (by norm_num) hexp1
    have hsum_le : Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2 ≤
        2 * (d : ℝ) * Real.log (n : ℝ) + (k : ℝ) := by
      linarith [log_card_classFinset_le hgeom hn hd1,
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)]
    have hstep1 : 2 * ((d : ℝ) + 1) *
        (Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2) ≤
        4 * (d : ℝ) * (2 * (d : ℝ) * Real.log (n : ℝ) + (k : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hdk : 0 ≤ (d : ℝ) * (k : ℝ) := by positivity
    nlinarith
  · have hT0 : T = 0 := by
      by_contra hT_ne
      have hpos : 0 < cs.length := by omega
      obtain ⟨s, hs⟩ := cs[0]
      induction s using Sym2.ind with
      | _ i j => exact Sym2.mk_isDiag_iff.not.mp hs (Fin.ext (by omega))
    subst hT0
    have hlogn : 0 ≤ Real.log (n : ℝ) := by
      rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn1
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn1)
    rw [Nat.cast_zero]
    positivity

/-- **Centerpoint upper bound and geometric realizability**: there exists an absolute constant
`C > 0` such that for every `d`-dimensional geometric ranking class `H` over `n` items
represented by `v : Fin n → ℝ^d`, the deterministic `k`-oblivious learner
`centerpointGeometricLearner v H` uses at most `O(d^2 log n + d k)` queries against any
admissible `k`-lie oracle, while querying only rankings realized by directions under `v`. -/
theorem centerpoint_geometric_rankings_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d))
      (H : Set (Perm (Fin n))),
      (∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π) →
      ((H.Nonempty → ∀ cs : List (ItemPair n),
        ∃ w : EuclideanSpace ℝ (Fin d),
          IsDirectionInduced v w (centerpointGeometricLearner v H cs)) ∧
       (∀ k : ℕ, worstCaseDetQueries H k (centerpointGeometricLearner v H) ≤
         ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) + 1)) ∧
       (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries H k (centerpointGeometricLearner v H) ≤
         ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ))))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 + 1 / Real.log 2, by positivity, fun n d v H hv ↦ ?_⟩
  let B (k : ℕ) : ℝ := (d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ by
    have hlogn : 0 ≤ Real.log (n : ℝ) := by
      rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn1
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn1)
    dsimp [B]
    positivity
  have hbase : ∀ k target, target ∈ H → ∀ O, IsAdmissibleOracle k target O →
      queryCount (centerpointGeometricLearner v H) O ≤ ENNReal.ofReal (8 * B k + 1) :=
    fun k target ht O hO ↦ queryCount_le_add_one_of_counterexample_bound
      (mul_nonneg (by norm_num) (hB0 k))
      fun _ _ _ hh ↦ counterexample_rounds_le_centerpointGeometricLearner hv ht hO hh
  refine ⟨fun hne cs ↦ exists_isDirectionInduced_centerpointGeometricLearner hv hne cs,
    fun k ↦ worstCaseDetQueries_le_iff.mpr fun target ht O hO ↦ ?_,
    fun hn k ↦ worstCaseDetQueries_le_iff.mpr fun target ht O hO ↦ ?_⟩
  · refine (hbase k target ht O hO).trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : 0 ≤ (1 / Real.log 2) * B k := mul_nonneg (by positivity) (hB0 k)
    dsimp [B] at hdiv ⊢
    linarith
  · refine (hbase k target ht O hO).trans (ENNReal.ofReal_le_ofReal ?_)
    have hgeom : IsGeometricRankingClass d H := (isGeometricRankingClass_def d H).mpr ⟨v, hv⟩
    have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast one_le_dim_of_mem_geometricRankingClass hgeom hn ht
    have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hd2_log : Real.log 2 ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) := by
      simpa using mul_le_mul hd_sq hlog_ge hlog2_pos.le (by positivity)
    have hdk : 0 ≤ (d : ℝ) * (k : ℝ) := by positivity
    have hB_ge : Real.log 2 ≤ B k := by dsimp [B]; linarith
    have h1_le : 1 ≤ (1 / Real.log 2) * B k := (one_div_mul_cancel hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hB_ge (by positivity))
    dsimp [B] at h1_le ⊢
    linarith

end Papers.arxiv_2608_21579
