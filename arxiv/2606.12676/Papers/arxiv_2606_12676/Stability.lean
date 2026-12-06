module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Papers.arxiv_2606_12676.Separation
public import Papers.arxiv_2606_12676.Separoids
public import Papers.arxiv_2606_12676.Representation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Uniform-Margin Stability and Dimension `|E| - 1` Realization

This module formalizes Theorem 4.13 (stability of the effective realization under outer parallel
enlargement and Hausdorff perturbations), Example 4.7, Proposition 4.5, and an unconditional proof
under standard Lean axioms of the Strausz–Bracho dimension-`(|E| - 1)` representation theorem
(Strausz 2003 / Bracho–Strausz 2006) used in Theorem 4.17 of Alpay and Basaran (`arXiv:2606.12676`).

## Main results

* `outerParallelScene`, `hull_outerParallelScene`, `outerParallel_effectiveScene_realizes`,
  `outerParallel_fullDimensional`, and `hausdorff_stability` (Theorem 4.13, `thm:stability`).
* `exists_scene_dim_pred_realizing` and `geomDim_le_card_sub_one`: every apartness separoid on a
  finite nonempty set `E` is realized by compact convex polytopes in `ℝ^{|E| - 1}`.
* `constructionExample_realizes` (Example 4.7, `ex:construction`) and
  `representation_position_summary` (Proposition 4.5, `prop:position`).
-/

public section

namespace Papers.arxiv_2606_12676

open scoped ENNReal Pointwise

/-! ### Theorem 4.13: Uniform margin and stability (`thm:stability`) -/

/-- The outer parallel scene `𝒞^{(r)} = (d, (C_e + r B^d)_{e ∈ E})` for `r ≥ 0`
(Theorem 4.13). -/
noncomputable def outerParallelScene {E : Type*} {d : ℕ} (C : Scene E d) (r : ℝ) (hr : 0 ≤ r) :
    Scene E d where
  body e := C.body e + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  nonempty e := by
    obtain ⟨x, hx⟩ := C.nonempty e
    exact ⟨x + 0, Set.add_mem_add hx (Metric.mem_closedBall_self hr)⟩
  compact e := (C.compact e).add (isCompact_closedBall 0 r)
  convex e := (C.convex e).add (convex_closedBall 0 r)

/-- Equation `(1)` (`eq:parallelhull`): `K_{𝒞^{(r)}}(A) = K_𝒞(A) + r B^d` for all `A ⊆ E`. -/
theorem hull_outerParallelScene {E : Type*} {d : ℕ} (C : Scene E d) {r : ℝ} (hr : 0 ≤ r)
    (A : Finset E) :
    (outerParallelScene C r hr).hull A =
      C.hull A + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
  apply subset_antisymm
  · refine (outerParallelScene C r hr).hull_subset_of_convex
      (fun a ha ↦ Set.add_subset_add_right (C.subset_hull ha))
      ((C.hull_convex A).add (convex_closedBall 0 r))
  · rintro _ ⟨x, hx, u, hu, rfl⟩
    have hcv : Convex ℝ
        {z : EuclideanSpace ℝ (Fin d) | z + u ∈ (outerParallelScene C r hr).hull A} := by
      intro z₁ hz₁ z₂ hz₂ s t hs ht hst
      simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      have heq : (s • z₁ + t • z₂) + u = s • (z₁ + u) + t • (z₂ + u) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
      rw [heq]
      exact (outerParallelScene C r hr).hull_convex A hz₁ hz₂ hs ht hst
    have hsub := C.hull_subset_of_convex
      (S := {z : EuclideanSpace ℝ (Fin d) | z + u ∈ (outerParallelScene C r hr).hull A})
      (fun a ha z hz ↦ (outerParallelScene C r hr).subset_hull ha (Set.add_mem_add hz hu))
      hcv
    exact hsub hx

private lemma margin_outerParallel_ge {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    {r c : ℝ} (hc : ENNReal.ofReal c ≤ margin K L) :
    ENNReal.ofReal (c - 2 * r) ≤
      margin (K + Metric.closedBall 0 r) (L + Metric.closedBall 0 r) := by
  rw [le_margin_iff]
  rintro _ ⟨x, hx, u, hu, rfl⟩ _ ⟨y, hy, v, hv, rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hxy : c ≤ dist x y := by
    have h1 := le_margin_iff.mp hc x hx y hy
    rw [edist_dist] at h1
    by_cases hc0 : c ≤ 0
    · exact hc0.trans dist_nonneg
    · push Not at hc0
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h1
  have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hv' : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have htri : dist x y ≤ dist (x + u) (y + v) + ‖u‖ + ‖v‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdecomp : x - y = (x + u - (y + v)) + (v - u) := by abel
    calc ‖x - y‖ = ‖(x + u - (y + v)) + (v - u)‖ := by rw [hdecomp]
      _ ≤ ‖x + u - (y + v)‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖x + u - (y + v)‖ + (‖v‖ + ‖u‖) := add_le_add le_rfl (norm_sub_le v u)
      _ = ‖x + u - (y + v)‖ + ‖u‖ + ‖v‖ := by ring
  linarith

/-- **Theorem 4.13(i) (`thm:stability`)**: for `0 ≤ r < 1`, the outer parallel scene
`𝒞^{(r)}` of `effectiveScene Σ` realizes `Σ`, with margin `≥ 2 - 2r` on every bilateral
separation. -/
theorem outerParallel_effectiveScene_realizes {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (S : ApartnessSeparoid E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (outerParallelScene (effectiveScene S) r hr0).Realizes S ∧
    ∀ p : DisjointPair E, p.IsBilateral → S.apart p →
      ENNReal.ofReal (2 - 2 * r) ≤ (outerParallelScene (effectiveScene S) r hr0).margin p := by
  have hrep := effective_representation S
  have hmarg : ∀ p : DisjointPair E, p.IsBilateral → S.apart p →
      ENNReal.ofReal (2 - 2 * r) ≤ (outerParallelScene (effectiveScene S) r hr0).margin p := by
    intro p hb ha
    rw [Scene.margin_eq, hull_outerParallelScene, hull_outerParallelScene]
    have h2 : ENNReal.ofReal 2 ≤ margin ((effectiveScene S).hull p.left)
        ((effectiveScene S).hull p.right) := by
      simpa [Scene.margin_eq] using hrep.2.2.2.1 p hb ha
    exact margin_outerParallel_ge h2
  refine ⟨(Scene.realizes_iff _ _).mpr fun p ↦ ⟨fun hap ↦ ?_, fun ha ↦ ?_⟩, hmarg⟩
  · by_contra hna
    have hcr : (effectiveScene S).Cross p := by
      rw [Scene.cross_iff_not_apart, (Scene.realizes_iff _ _).mp hrep.1 p]
      exact hna
    obtain ⟨w, hwL, hwR⟩ := (Scene.cross_iff_inter_nonempty _ p).mp hcr
    have hsub : ∀ A, (effectiveScene S).hull A ⊆
        (outerParallelScene (effectiveScene S) r hr0).hull A :=
      fun A x hx ↦ by
        rw [hull_outerParallelScene]
        exact ⟨x, hx, 0, Metric.mem_closedBall_self hr0, add_zero x⟩
    exact Set.disjoint_left.mp ((Scene.apart_iff_disjoint _ p).mp hap) (hsub _ hwL) (hsub _ hwR)
  · by_cases hv : p.IsVacuous
    · rw [Scene.apart_iff_disjoint]
      rcases DisjointPair.isVacuous_iff.mp hv with h | h <;> simp [h]
    · have hb := DisjointPair.isBilateral_iff_not_isVacuous.mpr hv
      rw [Scene.apart_iff_margin_pos]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) (hmarg p hb ha)

/-- **Theorem 4.13(ii) (`thm:stability`)**: for `0 < r`, every body of the outer parallel
scene is full-dimensional (has nonempty interior and full affine span `⊤`). -/
theorem outerParallel_fullDimensional {E : Type*} {d : ℕ} (C : Scene E d) {r : ℝ} (hr : 0 < r)
    (e : E) :
    (interior ((outerParallelScene C r hr.le).body e)).Nonempty ∧
    affineSpan ℝ ((outerParallelScene C r hr.le).body e) = ⊤ := by
  obtain ⟨x, hx⟩ := C.nonempty e
  have hball_sub : Metric.ball x r ⊆ (outerParallelScene C r hr.le).body e := by
    intro y hy
    refine ⟨x, hx, y - x, ?_, add_sub_cancel x y⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le
  have hx_int : x ∈ interior ((outerParallelScene C r hr.le).body e) :=
    mem_interior.mpr ⟨Metric.ball x r, hball_sub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  refine ⟨⟨x, hx_int⟩, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hv_mem : x ∈ affineSpan ℝ ((outerParallelScene C r hr.le).body e) :=
    subset_affineSpan ℝ _ (interior_subset hx_int)
  by_cases hyx : y = x
  · exact hyx ▸ hv_mem
  · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set t : ℝ := r / (2 * ‖y - x‖)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    set z : EuclideanSpace ℝ (Fin d) := x + t • (y - x)
    have hz_ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - x = t • (y - x) := by dsimp [z]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      have : r / (2 * ‖y - x‖) * ‖y - x‖ = r / 2 := by field_simp [hnorm_pos.ne']
      linarith
    have hz_span : z ∈ affineSpan ℝ ((outerParallelScene C r hr.le).body e) :=
      subset_affineSpan ℝ _ (hball_sub hz_ball)
    have hy_eq : y = t⁻¹ • (z -ᵥ x) +ᵥ x := by
      simp only [vsub_eq_sub, vadd_eq_add, z, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ ht_pos.ne', one_smul]
      abel
    rw [hy_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hz_span hv_mem)) hv_mem

/-- **Theorem 4.13(iii) (`thm:stability`)**: if `𝒟` is any scene in `ℝ^k` with Hausdorff distance
`d_H(D_e, C_e) ≤ r < 1` for all `e ∈ E`, then every separation of `Σ` persists in `𝒟` with
margin at least `2 - 2r`. -/
theorem hausdorff_stability {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (S : ApartnessSeparoid E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (D : Scene E S.maximalSeparations.card)
    (hdH : ∀ e, Metric.hausdorffDist (D.body e) ((effectiveScene S).body e) ≤ r) :
    (∀ p : DisjointPair E, S.apart p → D.Apart p) ∧
    (∀ p : DisjointPair E, p.IsBilateral → S.apart p →
      ENNReal.ofReal (2 - 2 * r) ≤ D.margin p) := by
  have hbody_sub : ∀ e, D.body e ⊆ (outerParallelScene (effectiveScene S) r hr0).body e := by
    intro e x hx
    have hfin : Metric.hausdorffEDist (D.body e) ((effectiveScene S).body e) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (D.nonempty e)
        ((effectiveScene S).nonempty e) (D.compact e).isBounded
        ((effectiveScene S).compact e).isBounded
    have hinf : Metric.infDist x ((effectiveScene S).body e) ≤ r :=
      (Metric.infDist_le_hausdorffDist_of_mem hx hfin).trans (hdH e)
    obtain ⟨y, hy, hdist⟩ := ((effectiveScene S).compact e).exists_infDist_eq_dist
      ((effectiveScene S).nonempty e) x
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hdist]
    exact hinf
  have hhull_sub : ∀ A, D.hull A ⊆ (outerParallelScene (effectiveScene S) r hr0).hull A :=
    fun A ↦ D.hull_subset_of_convex
      (fun e he ↦ (hbody_sub e).trans
        ((outerParallelScene (effectiveScene S) r hr0).subset_hull he))
      ((outerParallelScene (effectiveScene S) r hr0).hull_convex A)
  have hstab := outerParallel_effectiveScene_realizes S hr0 hr1
  have hmarg : ∀ p : DisjointPair E, p.IsBilateral → S.apart p →
      ENNReal.ofReal (2 - 2 * r) ≤ D.margin p := by
    intro p hb ha
    exact (hstab.2 p hb ha).trans (by
      rw [Scene.margin_eq, Scene.margin_eq]
      exact margin_anti (hhull_sub p.left) (hhull_sub p.right))
  refine ⟨fun p ha ↦ ?_, hmarg⟩
  by_cases hv : p.IsVacuous
  · rw [Scene.apart_iff_disjoint]
    rcases DisjointPair.isVacuous_iff.mp hv with h | h <;> simp [h]
  · have hb := DisjointPair.isBilateral_iff_not_isVacuous.mpr hv
    rw [Scene.apart_iff_margin_pos]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith)) (hmarg p hb ha)

/-! ### Strausz–Bracho dimension `|E| - 1` representation theorem (proved unconditionally) -/

section DimPred

variable {E : Type*} [DecidableEq E]

/-- Standard basis vector `δ_e ∈ ℝ^E`. -/
private def basisVec (e : E) : E → ℝ := fun x ↦ if x = e then 1 else 0

/-- Barycenter `b_S = (1 / |S|) ∑_{x ∈ S} δ_x` of a subset `S ⊆ E`. -/
private noncomputable def barycenter (A : Finset E) : E → ℝ :=
  fun x ↦ if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0

private lemma sum_barycenter [Fintype E] {A : Finset E} (hA : A.Nonempty) :
    ∑ x : E, barycenter A x = 1 := by
  simp only [barycenter, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  field_simp [hpos]

/-- Linear functional `f_{A, B}(x) = ∑_{a ∈ A} x_a - ∑_{b ∈ B} x_b` separating `(A, B) ∈ ‡_Σ`. -/
private def sepFunc (A B : Finset E) (x : E → ℝ) : ℝ :=
  (∑ a ∈ A, x a) - (∑ b ∈ B, x b)

private lemma sepFunc_basis_left {A B : Finset E} (hAB : Disjoint A B) {a : E} (ha : a ∈ A) :
    sepFunc A B (basisVec a) = 1 := by
  have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
  simp [sepFunc, basisVec, ha, haB]

private lemma sepFunc_basis_right {A B : Finset E} (hAB : Disjoint A B) {b : E} (hb : b ∈ B) :
    sepFunc A B (basisVec b) = -1 := by
  have hbA : b ∉ A := Finset.disjoint_right.mp hAB hb
  simp [sepFunc, basisVec, hb, hbA]

private lemma sepFunc_barycenter {A B T : Finset E} :
    sepFunc A B (barycenter T) =
      (((A ∩ T).card : ℝ) - ((B ∩ T).card : ℝ)) / (T.card : ℝ) := by
  simp only [sepFunc, barycenter, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have h1 : A.filter (· ∈ T) = A ∩ T := by ext x; simp
  have h2 : B.filter (· ∈ T) = B ∩ T := by ext x; simp
  rw [h1, h2]
  ring

private lemma sepFunc_barycenter_bounds {A B T : Finset E} (hT : T.Nonempty) :
    -1 ≤ sepFunc A B (barycenter T) ∧ sepFunc A B (barycenter T) ≤ 1 := by
  rw [sepFunc_barycenter]
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have h1 : (A ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have h2 : (B ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have h1R : ((A ∩ T).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h1
  have h2R : ((B ∩ T).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2
  have h0A : (0 : ℝ) ≤ ((A ∩ T).card : ℝ) := Nat.cast_nonneg _
  have h0B : (0 : ℝ) ≤ ((B ∩ T).card : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ hTpos]; linarith
  · rw [div_le_iff₀ hTpos]; linarith

private lemma sepFunc_barycenter_of_subset_left {A B T : Finset E} (hAB : Disjoint A B)
    (hT : T.Nonempty) (hsub : T ⊆ A) :
    sepFunc A B (barycenter T) = 1 := by
  rw [sepFunc_barycenter]
  have hAT : A ∩ T = T := Finset.inter_eq_right.mpr hsub
  have hBT : B ∩ T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_of_subset_right hsub hAB.symm)
  have hTpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  rw [hAT, hBT, Finset.card_empty, Nat.cast_zero, sub_zero, div_self hTpos]

private lemma sepFunc_barycenter_le_of_not_subset_left [Fintype E] {A B T : Finset E}
    (hT : T.Nonempty) (hnot : ¬ T ⊆ A) :
    sepFunc A B (barycenter T) ≤ 1 - 1 / (Fintype.card E : ℝ) := by
  rw [sepFunc_barycenter]
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hAT_lt : (A ∩ T).card < T.card := by
    refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub ↦ hnot ?_⟩
    exact hsub.trans Finset.inter_subset_left
  have hAT_le : ((A ∩ T).card : ℝ) ≤ (T.card : ℝ) - 1 := by
    have : (A ∩ T).card + 1 ≤ T.card := hAT_lt
    have hR : ((A ∩ T).card : ℝ) + 1 ≤ (T.card : ℝ) := by exact_mod_cast this
    linarith
  have hTn : (T.card : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Finset.card_le_univ T
  have hinv : 1 / (Fintype.card E : ℝ) ≤ 1 / (T.card : ℝ) :=
    one_div_le_one_div_of_le hTpos hTn
  have h0B : (0 : ℝ) ≤ ((B ∩ T).card : ℝ) := Nat.cast_nonneg _
  calc (((A ∩ T).card : ℝ) - ((B ∩ T).card : ℝ)) / (T.card : ℝ)
      ≤ ((T.card : ℝ) - 1) / (T.card : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hTpos.le
    _ = 1 - 1 / (T.card : ℝ) := by rw [sub_div, div_self hTpos.ne']
    _ ≤ 1 - 1 / (Fintype.card E : ℝ) := by linarith

private lemma sepFunc_barycenter_ge_of_not_subset_right [Fintype E] {A B T : Finset E}
    (hT : T.Nonempty) (hnot : ¬ T ⊆ B) :
    -1 + 1 / (Fintype.card E : ℝ) ≤ sepFunc A B (barycenter T) := by
  have h := sepFunc_barycenter_le_of_not_subset_left (A := B) (B := A) hT hnot
  have hneg : sepFunc B A (barycenter T) = -sepFunc A B (barycenter T) := by
    simp [sepFunc]
  linarith

/-- Witness anchor `q_{P, e} = (1/2)(b_{A'} + b_{B'}) + 2n (δ_e - b_{A'})` in the affine
hyperplane `∑ x_e = 1`. -/
private noncomputable def dimPredAnchor [Fintype E] (P : DisjointPair E) (e : E) : E → ℝ :=
  let n : ℝ := (Fintype.card E : ℝ)
  fun x ↦ (1 / 2 : ℝ) * barycenter P.left x + (1 / 2 : ℝ) * barycenter P.right x +
    2 * n * (basisVec e x - barycenter P.left x)

private lemma sum_dimPredAnchor [Fintype E] {P : DisjointPair E} (hP : P.IsBilateral) (e : E) :
    ∑ x : E, dimPredAnchor P e x = 1 := by
  have hbi := DisjointPair.isBilateral_iff.mp hP
  simp only [dimPredAnchor, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_barycenter hbi.1, sum_barycenter hbi.2]
  have hbasis : ∑ x : E, basisVec e x = 1 := by simp [basisVec]
  rw [hbasis]
  ring

private lemma sepFunc_dimPredAnchor_left [Fintype E] [Nonempty E]
    {S : ApartnessSeparoid E} {p P : DisjointPair E}
    (hp : S.apart p) (hP : S.Cross P) {a : E} (ha : a ∈ p.left) :
    1 / (2 * (Fintype.card E : ℝ)) ≤ sepFunc p.left p.right (dimPredAnchor P a) := by
  have hPbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP)
  have hnpos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlin : sepFunc p.left p.right (dimPredAnchor P a) =
      (1 / 2 : ℝ) * sepFunc p.left p.right (barycenter P.left) +
      (1 / 2 : ℝ) * sepFunc p.left p.right (barycenter P.right) +
      2 * (Fintype.card E : ℝ) * (1 - sepFunc p.left p.right (barycenter P.left)) := by
    have hbas := sepFunc_basis_left p.disjoint ha
    simp only [sepFunc, dimPredAnchor, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib] at hbas ⊢
    have hsub_bas : (∑ x ∈ p.left, basisVec a x) = 1 + (∑ x ∈ p.right, basisVec a x) := by
      linarith
    rw [hsub_bas]
    ring
  rw [hlin]
  by_cases hsub : P.left ⊆ p.left
  · have hnotR : ¬ P.right ⊆ p.right := fun hR ↦
      (S.cross_iff P).mp hP (S.subsumption hp (DisjointPair.dominates_mk hsub hR))
    rw [sepFunc_barycenter_of_subset_left p.disjoint hPbi.1 hsub]
    have hRge := sepFunc_barycenter_ge_of_not_subset_right (A := p.left) (B := p.right) hPbi.2 hnotR
    have heq : (1 / 2 : ℝ) * (1 / (Fintype.card E : ℝ)) = 1 / (2 * (Fintype.card E : ℝ)) := by
      ring
    linarith
  · have hLle := sepFunc_barycenter_le_of_not_subset_left (A := p.left) (B := p.right) hPbi.1 hsub
    have hLb := (sepFunc_barycenter_bounds (A := p.left) (B := p.right) hPbi.1).1
    have hRb := (sepFunc_barycenter_bounds (A := p.left) (B := p.right) hPbi.2).1
    have hmul : 2 ≤
        2 * (Fintype.card E : ℝ) * (1 - sepFunc p.left p.right (barycenter P.left)) := by
      have h1 : 1 / (Fintype.card E : ℝ) ≤ 1 - sepFunc p.left p.right (barycenter P.left) := by
        linarith
      calc (2 : ℝ) = 2 * (Fintype.card E : ℝ) * (1 / (Fintype.card E : ℝ)) := by
            field_simp [hnpos.ne']
        _ ≤ 2 * (Fintype.card E : ℝ) * (1 - sepFunc p.left p.right (barycenter P.left)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hhalf : 1 / (2 * (Fintype.card E : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
      linarith
    linarith

private lemma sepFunc_dimPredAnchor_right [Fintype E] [Nonempty E]
    {S : ApartnessSeparoid E} {p P : DisjointPair E}
    (hp : S.apart p) (hP : S.Cross P) {b : E} (hb : b ∈ p.right) :
    sepFunc p.left p.right (dimPredAnchor P b) ≤ -(1 / (2 * (Fintype.card E : ℝ))) := by
  have h := sepFunc_dimPredAnchor_left (S := S) (p := p.swap) (S.symm p hp) hP hb
  have hneg : sepFunc p.swap.left p.swap.right (dimPredAnchor P b) =
      -sepFunc p.left p.right (dimPredAnchor P b) := by
    simp [sepFunc]
  linarith

end DimPred

/-- **Strausz–Bracho dimension `|E| - 1` representation theorem** (Strausz 2003 /
Bracho–Strausz 2006), proved unconditionally under standard Lean axioms: every apartness separoid
on a finite nonempty set `E` is realized by a scene of compact convex polytopes in `ℝ^{|E| - 1}`. -/
theorem exists_scene_dim_pred_realizing {E : Type*} [Fintype E] [Nonempty E]
    (S : ApartnessSeparoid E) :
    ∃ C : Scene E (Fintype.card E - 1), C.Realizes S := by
  classical
  set d := Fintype.card E - 1
  have hcard : Fintype.card E = d + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let eqv : Fin (d + 1) ≃ E := (Fintype.equivFinOfCardEq hcard).symm
  let proj : (E → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        fun i ↦ x (eqv (Fin.castSucc i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hproj_inj : ∀ x y : E → ℝ, (∑ e, x e = 1) → (∑ e, y e = 1) →
      proj x = proj y → x = y := by
    intro x y hx hy hxy
    have hcast : ∀ i : Fin d, x (eqv i.castSucc) = y (eqv i.castSucc) := fun i ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hxy
      simpa [proj] using this
    have hsum_eq : ∑ j : Fin (d + 1), x (eqv j) = ∑ j : Fin (d + 1), y (eqv j) := by
      rw [Equiv.sum_comp eqv x, Equiv.sum_comp eqv y, hx, hy]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_eq
    have hpart : ∑ i : Fin d, x (eqv i.castSucc) = ∑ i : Fin d, y (eqv i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ hcast i
    have hlast : x (eqv (Fin.last d)) = y (eqv (Fin.last d)) := by linarith
    ext e
    obtain ⟨j, rfl⟩ := eqv.surjective e
    refine Fin.lastCases hlast (fun i ↦ hcast i) j
  let G : E → Set (E → ℝ) := fun e ↦
    {basisVec e} ∪ {x | ∃ P : DisjointPair E, S.Cross P ∧ e ∈ P.left ∧ x = dimPredAnchor P e}
  have hG_fin : ∀ e, (G e).Finite := by
    intro e
    refine (Set.finite_singleton _).union ?_
    refine ((Set.toFinite (Set.univ : Set (DisjointPair E))).image
      (fun P ↦ dimPredAnchor P e)).subset ?_
    rintro x ⟨P, _, _, rfl⟩
    exact ⟨P, Set.mem_univ _, rfl⟩
  have hG_sum : ∀ e, ∀ x ∈ G e, ∑ z : E, x z = 1 := by
    intro e x hx
    rcases hx with rfl | ⟨P, hP, _, rfl⟩
    · simp [basisVec]
    · exact sum_dimPredAnchor (S.isBilateral_of_cross hP) e
  let C : Scene E d :=
    { body := fun e ↦ convexHull ℝ (proj '' G e)
      nonempty := fun e ↦ ⟨proj (basisVec e),
        subset_convexHull ℝ _ ⟨basisVec e, Or.inl rfl, rfl⟩⟩
      compact := fun e ↦ ((hG_fin e).image proj).isCompact.convexHull
      convex := fun _ ↦ convex_convexHull ℝ _ }
  have hH1_cv : Convex ℝ {x : E → ℝ | ∑ z : E, x z = 1} := by
    intro x hx y hy s t _ _ hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
    rw [hx, hy]
    linarith
  have hhull_eq : ∀ A : Finset E,
      C.hull A = proj '' convexHull ℝ (⋃ a ∈ A, G a) := by
    intro A
    rw [proj.image_convexHull, Set.image_iUnion₂]
    apply subset_antisymm
    · refine C.hull_subset_of_convex (fun a ha ↦ ?_) (convex_convexHull ℝ _)
      exact convexHull_mono (Set.subset_biUnion_of_mem (u := fun i ↦ proj '' G i) ha)
    · refine convexHull_min (Set.iUnion₂_subset fun a ha ↦ ?_) (C.hull_convex A)
      exact (subset_convexHull ℝ _).trans (C.subset_hull ha)
  refine ⟨C, (C.realizes_iff S).mpr fun p ↦ ⟨fun hap ↦ ?_, fun ha ↦ ?_⟩⟩
  · by_contra hna
    have hP : S.Cross p := (S.cross_iff p).mpr hna
    have hPbi := DisjointPair.isBilateral_iff.mp (S.isBilateral_of_cross hP)
    let w : E → ℝ := fun x ↦
      (1 / 2 : ℝ) * barycenter p.left x + (1 / 2 : ℝ) * barycenter p.right x
    have hwL : w ∈ convexHull ℝ (⋃ a ∈ p.left, G a) := by
      have hw_eq : p.left.centerMass (fun _ ↦ (1 : ℝ)) (fun a ↦ dimPredAnchor p a) = w := by
        ext x
        have hpos : (p.left.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPbi.1.card_pos.ne'
        simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, one_smul, dimPredAnchor, w]
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
        have hbas_sum : ∑ a ∈ p.left, basisVec a x =
            if x ∈ p.left then (1 : ℝ) else 0 := by
          simp only [basisVec, Finset.sum_ite_eq]
        rw [hbas_sum]
        have hbary : (p.left.card : ℝ) * barycenter p.left x =
            if x ∈ p.left then (1 : ℝ) else 0 := by
          by_cases hx : x ∈ p.left <;> simp [barycenter, hx, mul_inv_cancel₀ hpos]
        rw [hbary, sub_self, mul_zero, add_zero]
        field_simp [hpos]
      rw [← hw_eq]
      refine (convex_convexHull ℝ _).centerMass_mem (fun _ _ ↦ zero_le_one)
        (by simp [Nat.cast_pos.mpr hPbi.1.card_pos]) fun a ha ↦ ?_
      exact subset_convexHull ℝ _ (Set.mem_biUnion ha (Or.inr ⟨p, hP, ha, rfl⟩))
    have hwR : w ∈ convexHull ℝ (⋃ b ∈ p.right, G b) := by
      have hPswap : S.Cross p.swap := (S.cross_swap_iff p).mpr hP
      have hw_eq : p.right.centerMass (fun _ ↦ (1 : ℝ)) (fun b ↦ dimPredAnchor p.swap b) = w := by
        ext x
        have hpos : (p.right.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPbi.2.card_pos.ne'
        simp only [Finset.centerMass, Finset.sum_const, nsmul_eq_mul, mul_one, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, one_smul, dimPredAnchor, DisjointPair.swap_left,
          DisjointPair.swap_right, w]
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
        have hbas_sum : ∑ b ∈ p.right, basisVec b x =
            if x ∈ p.right then (1 : ℝ) else 0 := by
          simp only [basisVec, Finset.sum_ite_eq]
        rw [hbas_sum]
        have hbary : (p.right.card : ℝ) * barycenter p.right x =
            if x ∈ p.right then (1 : ℝ) else 0 := by
          by_cases hx : x ∈ p.right <;> simp [barycenter, hx, mul_inv_cancel₀ hpos]
        rw [hbary, sub_self, mul_zero, add_zero]
        field_simp [hpos]
        ring
      rw [← hw_eq]
      refine (convex_convexHull ℝ _).centerMass_mem (fun _ _ ↦ zero_le_one)
        (by simp [Nat.cast_pos.mpr hPbi.2.card_pos]) fun b hb ↦ ?_
      exact subset_convexHull ℝ _ (Set.mem_biUnion hb (Or.inr ⟨p.swap, hPswap, hb, rfl⟩))
    have hmemL : proj w ∈ C.hull p.left := by rw [hhull_eq]; exact ⟨w, hwL, rfl⟩
    have hmemR : proj w ∈ C.hull p.right := by rw [hhull_eq]; exact ⟨w, hwR, rfl⟩
    exact Set.disjoint_left.mp ((C.apart_iff_disjoint p).mp hap) hmemL hmemR
  · rw [C.apart_iff_disjoint, hhull_eq, hhull_eq, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hx_sum : ∑ z : E, x z = 1 :=
      convexHull_min (Set.iUnion₂_subset fun a _ z hz ↦ hG_sum a z hz) hH1_cv hx
    have hy_sum : ∑ z : E, y z = 1 :=
      convexHull_min (Set.iUnion₂_subset fun b _ z hz ↦ hG_sum b z hz) hH1_cv hy
    have hxy_eq : y = x := hproj_inj y x hy_sum hx_sum hxy
    have hy' : x ∈ convexHull ℝ (⋃ b ∈ p.right, G b) := hxy_eq ▸ hy
    have hnpos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    set ε : ℝ := 1 / (2 * (Fintype.card E : ℝ))
    have hεpos : 0 < ε := by positivity
    have hcvL : Convex ℝ {z : E → ℝ | ε ≤ sepFunc p.left p.right z} := by
      intro u hu v hv s t hs ht hst
      simp only [Set.mem_ofPred_eq, sepFunc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hu hv ⊢
      calc ε = (s + t) * ε := by rw [hst, one_mul]
        _ = s * ε + t * ε := add_mul s t ε
        _ ≤ s * ((∑ a ∈ p.left, u a) - ∑ b ∈ p.right, u b) +
            t * ((∑ a ∈ p.left, v a) - ∑ b ∈ p.right, v b) :=
          add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
        _ = (s * ∑ a ∈ p.left, u a + t * ∑ a ∈ p.left, v a) -
            (s * ∑ b ∈ p.right, u b + t * ∑ b ∈ p.right, v b) := by ring
    have hcvR : Convex ℝ {z : E → ℝ | sepFunc p.left p.right z ≤ -ε} := by
      intro u hu v hv s t hs ht hst
      simp only [Set.mem_ofPred_eq, sepFunc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hu hv ⊢
      calc (s * ∑ a ∈ p.left, u a + t * ∑ a ∈ p.left, v a) -
            (s * ∑ b ∈ p.right, u b + t * ∑ b ∈ p.right, v b)
          = s * ((∑ a ∈ p.left, u a) - ∑ b ∈ p.right, u b) +
            t * ((∑ a ∈ p.left, v a) - ∑ b ∈ p.right, v b) := by ring
        _ ≤ s * (-ε) + t * (-ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
        _ = (s + t) * (-ε) := (add_mul s t (-ε)).symm
        _ = -ε := by rw [hst, one_mul]
    have hεle1 : ε ≤ 1 := by
      dsimp only [ε]
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
      linarith
    have hx_ge : ε ≤ sepFunc p.left p.right x := by
      refine convexHull_min (Set.iUnion₂_subset fun a ha' z hz ↦ ?_) hcvL hx
      rcases hz with rfl | ⟨P, hP, _, rfl⟩
      · rw [Set.mem_ofPred_eq, sepFunc_basis_left p.disjoint ha']; exact hεle1
      · exact sepFunc_dimPredAnchor_left ha hP ha'
    have hy_le : sepFunc p.left p.right x ≤ -ε := by
      refine convexHull_min (Set.iUnion₂_subset fun b hb z hz ↦ ?_) hcvR hy'
      rcases hz with rfl | ⟨P, hP, _, rfl⟩
      · rw [Set.mem_ofPred_eq, sepFunc_basis_right p.disjoint hb]; linarith
      · exact sepFunc_dimPredAnchor_right ha hP hb
    linarith

/-- Corollary of Strausz–Bracho: every apartness separoid on `E` has `gd(Σ) ≤ |E| - 1`. -/
theorem geomDim_le_card_sub_one {E : Type*} [Fintype E] [Nonempty E] (S : ApartnessSeparoid E) :
    geomDim S ≤ Fintype.card E - 1 := by
  obtain ⟨C, hC⟩ := exists_scene_dim_pred_realizing S
  exact geomDim_le_of_realizes hC

/-! ### Example 4.7 and Proposition 4.5 -/

/-- **Example 4.7 (`ex:construction`)**: the explicit rational scene in `ℝ^2` produced by
Theorem 4.3 for the running example (`C_a = {(1, 1)}`, `C_b = conv{(-1, 1), (-1, 3)}`,
`C_c = conv{(1, -1), (3, -1)}`). -/
noncomputable def constructionExampleScene : Scene (Fin 3) 2 where
  body
    | ⟨0, _⟩ => {(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]}
    | ⟨1, _⟩ => convexHull ℝ
        {(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 3]}
    | ⟨2, _⟩ => convexHull ℝ
        {(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, -1]}
  nonempty := by
    intro e; fin_cases e
    · exact Set.singleton_nonempty _
    · exact ⟨_, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
    · exact ⟨_, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
  compact := by
    intro e; fin_cases e
    · exact isCompact_singleton
    · exact (Set.toFinite _).isCompact.convexHull
    · exact (Set.toFinite _).isCompact.convexHull
  convex := by
    intro e; fin_cases e
    · exact convex_singleton _
    · exact convex_convexHull ℝ _
    · exact convex_convexHull ℝ _

/-- Verification of Example 4.7 (`ex:construction`): `constructionExampleScene` realizes the same
apartness separoid as `runningScene`, with the axis hyperplanes `x₁ = 0` and `x₂ = 0` certifying
`{b} ‡ {a, c}` and `{c} ‡ {a, b}` with margin `≥ 2`, and `w_P = (1, 1)` certifying
`{a} ≬ {b, c}`. -/
theorem constructionExample_realizes :
    constructionExampleScene.Realizes runningScene.toApartnessSeparoid ∧
    (2 : ℝ≥0∞) ≤ constructionExampleScene.margin ⟨{1}, {0, 2}, by decide⟩ ∧
    (2 : ℝ≥0∞) ≤ constructionExampleScene.margin ⟨{2}, {0, 1}, by decide⟩ := by
  have hcv_le : ∀ i : Fin 2,
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x.ofLp i ≤ -1} := fun i x hx y hy s t hs ht hst ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc s * x.ofLp i + t * y.ofLp i
        ≤ s * (-1) + t * (-1) :=
          add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
      _ = (s + t) * (-1) := (add_mul s t (-1)).symm
      _ = -1 := by rw [hst, one_mul]
  have hcv_ge : ∀ i : Fin 2,
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x.ofLp i} := fun i x hx y hy s t hs ht hst ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc (1 : ℝ) = (s + t) * 1 := by rw [hst, one_mul]
      _ = s * 1 + t * 1 := add_mul s t 1
      _ ≤ s * x.ofLp i + t * y.ofLp i :=
        add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have hmarg_coord : ∀ (p : DisjointPair (Fin 3)) (i : Fin 2),
      (∀ e ∈ p.left, constructionExampleScene.body e ⊆ {x | x.ofLp i ≤ -1}) →
      (∀ e ∈ p.right, constructionExampleScene.body e ⊆ {x | 1 ≤ x.ofLp i}) →
      (2 : ℝ≥0∞) ≤ constructionExampleScene.margin p := by
    intro p i hL hR
    have hsubL := constructionExampleScene.hull_subset_of_convex hL (hcv_le i)
    have hsubR := constructionExampleScene.hull_subset_of_convex hR (hcv_ge i)
    rw [Scene.margin_eq, le_margin_iff]
    intro x hx y hy
    rw [edist_dist]
    have hx' : x.ofLp i ≤ -1 := hsubL hx
    have hy' : 1 ≤ y.ofLp i := hsubR hy
    have hcoord : |x.ofLp i - y.ofLp i| ≤ dist x y := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    have hdist : (2 : ℝ) ≤ dist x y :=
      calc (2 : ℝ) ≤ y.ofLp i - x.ofLp i := by linarith
        _ ≤ |x.ofLp i - y.ofLp i| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ dist x y := hcoord
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (dist x y) := ENNReal.ofReal_le_ofReal hdist
  have hm1 : (2 : ℝ≥0∞) ≤ constructionExampleScene.margin ⟨{1}, {0, 2}, by decide⟩ := by
    refine hmarg_coord _ 0 (fun e he ↦ ?_) (fun e he ↦ ?_)
    · fin_cases e
      · simp at he
      · exact convexHull_min (by rintro _ (rfl | rfl) <;> norm_num) (hcv_le 0)
      · simp at he
    · fin_cases e
      · rintro _ rfl; norm_num
      · simp at he
      · exact convexHull_min (by rintro _ (rfl | rfl) <;> norm_num) (hcv_ge 0)
  have hm2 : (2 : ℝ≥0∞) ≤ constructionExampleScene.margin ⟨{2}, {0, 1}, by decide⟩ := by
    refine hmarg_coord _ 1 (fun e he ↦ ?_) (fun e he ↦ ?_)
    · fin_cases e
      · simp at he
      · simp at he
      · exact convexHull_min (by rintro _ (rfl | rfl) <;> norm_num) (hcv_le 1)
    · fin_cases e
      · rintro _ rfl; norm_num
      · exact convexHull_min (by rintro _ (rfl | rfl) <;> norm_num) (hcv_ge 1)
      · simp at he
  have hap1 : constructionExampleScene.Apart ⟨{1}, {0, 2}, by decide⟩ :=
    (Scene.apart_iff_margin_pos _ _).mpr (lt_of_lt_of_le (by norm_num) hm1)
  have hap2 : constructionExampleScene.Apart ⟨{2}, {0, 1}, by decide⟩ :=
    (Scene.apart_iff_margin_pos _ _).mpr (lt_of_lt_of_le (by norm_num) hm2)
  have hcr : constructionExampleScene.Cross ⟨{0}, {1, 2}, by decide⟩ := by
    rw [Scene.cross_iff_inter_nonempty]
    let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let qb : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 3]
    let qc : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, -1]
    have hwL : w ∈ constructionExampleScene.hull {0} :=
      constructionExampleScene.subset_hull (by simp : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) rfl
    have hqb : qb ∈ constructionExampleScene.hull {1, 2} :=
      constructionExampleScene.subset_hull (by simp : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
        (subset_convexHull ℝ _ (by simp [qb]))
    have hqc : qc ∈ constructionExampleScene.hull {1, 2} :=
      constructionExampleScene.subset_hull (by simp : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
        (subset_convexHull ℝ _ (by simp [qc]))
    have hmid : (1 / 2 : ℝ) • qb + (1 / 2 : ℝ) • qc = w := by
      ext i; fin_cases i <;> simp [w, qb, qc] <;> norm_num
    exact ⟨w, hwL, hmid ▸ constructionExampleScene.hull_convex {1, 2} hqb hqc
      (by norm_num) (by norm_num) (by norm_num)⟩
  have hS : ∀ S : ApartnessSeparoid (Fin 3),
      S.apart ⟨{1}, {0, 2}, by decide⟩ →
      S.apart ⟨{2}, {0, 1}, by decide⟩ →
      S.Cross ⟨{0}, {1, 2}, by decide⟩ →
      ∀ p : DisjointPair (Fin 3),
        S.apart p ↔ (p.left ≠ {0} ∨ p.right ≠ {1, 2}) ∧ (p.left ≠ {1, 2} ∨ p.right ≠ {0}) := by
    intro S h1 h2 hc p
    constructor
    · intro ha
      refine ⟨?_, ?_⟩
      · by_contra h; push Not at h
        have heq : p = ⟨{0}, {1, 2}, by decide⟩ := DisjointPair.ext h.1 h.2
        exact (S.cross_iff _).mp hc (heq ▸ ha)
      · by_contra h; push Not at h
        have heq : p = (⟨{0}, {1, 2}, by decide⟩ : DisjointPair (Fin 3)).swap :=
          DisjointPair.ext h.1 h.2
        exact (S.cross_iff _).mp ((S.cross_swap_iff _).mpr hc) (heq ▸ ha)
    · rintro ⟨hneq1, hneq2⟩
      by_cases hv : p.IsVacuous
      · exact S.apart_of_isVacuous hv
      · have hbi := DisjointPair.isBilateral_iff.mp
          (DisjointPair.isBilateral_iff_not_isVacuous.mpr hv)
        by_cases h1L : (1 : Fin 3) ∈ p.left
        · by_cases h2L : (2 : Fin 3) ∈ p.left
          · have h0L : (0 : Fin 3) ∉ p.left := by
              intro h0
              obtain ⟨b, hb⟩ := hbi.2
              fin_cases b
              · exact Finset.disjoint_left.mp p.disjoint h0 hb
              · exact Finset.disjoint_left.mp p.disjoint h1L hb
              · exact Finset.disjoint_left.mp p.disjoint h2L hb
            have hL_eq : p.left = {1, 2} := by
              ext x; fin_cases x <;> simp [h0L, h1L, h2L]
            have hR_eq : p.right = {0} := by
              ext x; fin_cases x
              · simp only [Finset.mem_singleton]
                refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
                obtain ⟨b, hb⟩ := hbi.2
                fin_cases b
                · exact hb
                · exact absurd hb (Finset.disjoint_left.mp p.disjoint h1L)
                · exact absurd hb (Finset.disjoint_left.mp p.disjoint h2L)
              · simp [Finset.disjoint_left.mp p.disjoint h1L]
              · simp [Finset.disjoint_left.mp p.disjoint h2L]
            exact absurd hR_eq (hneq2.resolve_left (not_not.mpr hL_eq))
          · by_cases h0L : (0 : Fin 3) ∈ p.left
            · exact S.subsumption (S.symm _ h2) (DisjointPair.dominates_mk
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx h2L | decide)
                (fun x hx ↦ by
                  fin_cases x
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h0L)
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h1L)
                  · decide))
            · exact S.subsumption h1 (DisjointPair.dominates_mk
                (fun x hx ↦ by
                  fin_cases x
                  · exact absurd hx h0L
                  · decide
                  · exact absurd hx h2L)
                (fun x hx ↦ by
                  fin_cases x
                  · decide
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h1L)
                  · decide))
        · by_cases h2L : (2 : Fin 3) ∈ p.left
          · by_cases h0L : (0 : Fin 3) ∈ p.left
            · exact S.subsumption (S.symm _ h1) (DisjointPair.dominates_mk
                (fun x hx ↦ by fin_cases x <;> first | exact absurd hx h1L | decide)
                (fun x hx ↦ by
                  fin_cases x
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h0L)
                  · decide
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h2L)))
            · exact S.subsumption h2 (DisjointPair.dominates_mk
                (fun x hx ↦ by
                  fin_cases x
                  · exact absurd hx h0L
                  · exact absurd hx h1L
                  · decide)
                (fun x hx ↦ by
                  fin_cases x
                  · decide
                  · decide
                  · exact absurd hx (Finset.disjoint_left.mp p.disjoint h2L)))
          · have hL_eq : p.left = {0} := by
              ext x; fin_cases x
              · simp only [Finset.mem_singleton]
                refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
                obtain ⟨a, ha⟩ := hbi.1
                fin_cases a
                · exact ha
                · exact absurd ha h1L
                · exact absurd ha h2L
              · simp [h1L]
              · simp [h2L]
            have h0R : (0 : Fin 3) ∉ p.right := by
              have h0L : (0 : Fin 3) ∈ p.left := hL_eq ▸ Finset.mem_singleton_self 0
              exact Finset.disjoint_left.mp p.disjoint h0L
            by_cases h1R : (1 : Fin 3) ∈ p.right
            · by_cases h2R : (2 : Fin 3) ∈ p.right
              · have hR_eq : p.right = {1, 2} := by
                  ext x; fin_cases x <;> simp [h0R, h1R, h2R]
                exact absurd hR_eq (hneq1.resolve_left (not_not.mpr hL_eq))
              · exact S.subsumption (S.symm _ h1) (DisjointPair.dominates_mk
                  (fun x hx ↦ by
                    rw [hL_eq] at hx; simp only [Finset.mem_singleton] at hx; subst hx; decide)
                  (fun x hx ↦ by
                    fin_cases x
                    · exact absurd hx h0R
                    · decide
                    · exact absurd hx h2R))
            · exact S.subsumption (S.symm _ h2) (DisjointPair.dominates_mk
                (fun x hx ↦ by
                  rw [hL_eq] at hx; simp only [Finset.mem_singleton] at hx; subst hx; decide)
                (fun x hx ↦ by
                  fin_cases x
                  · exact absurd hx h0R
                  · exact absurd hx h1R
                  · decide))
  refine ⟨(Scene.realizes_iff _ _).mpr fun p ↦ ?_, hm1, hm2⟩
  have hcr' : constructionExampleScene.toApartnessSeparoid.Cross ⟨{0}, {1, 2}, by decide⟩ := by
    rw [ApartnessSeparoid.cross_iff, Scene.toApartnessSeparoid_apart]
    exact (Scene.cross_iff_not_apart _ _).mp hcr
  have hrcr' : runningScene.toApartnessSeparoid.Cross ⟨{0}, {1, 2}, by decide⟩ := by
    rw [ApartnessSeparoid.cross_iff, Scene.toApartnessSeparoid_apart]
    exact (Scene.cross_iff_not_apart _ _).mp runningScene_relations.2.2
  have h1 := hS constructionExampleScene.toApartnessSeparoid
    ((Scene.toApartnessSeparoid_apart _ _).mpr hap1)
    ((Scene.toApartnessSeparoid_apart _ _).mpr hap2) hcr' p
  have h2 := hS runningScene.toApartnessSeparoid
    ((Scene.toApartnessSeparoid_apart _ _).mpr runningScene_relations.1)
    ((Scene.toApartnessSeparoid_apart _ _).mpr runningScene_relations.2.1) hrcr' p
  exact (Scene.toApartnessSeparoid_apart _ p).symm.trans (h1.trans h2.symm)

/-- **Proposition 4.5 (Position relative to the Strausz–Bracho representation, `prop:position`)**:
bundles the four representation components established in this formalization: cryptomorphy with
acyclic separoids, dimension `|E| - 1` realizability, coordinate-by-maximal-separation rational
realization with uniform margin `2`, and outer-parallel stability for `0 ≤ r < 1`. -/
theorem representation_position_summary {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (S : ApartnessSeparoid E) :
    Nonempty (ApartnessSeparoid E ≃ AcyclicSeparoid E) ∧
    geomDim S ≤ Fintype.card E - 1 ∧
    ((effectiveScene S).Realizes S ∧
      ∀ p, p.IsBilateral → S.apart p → (2 : ℝ≥0∞) ≤ (effectiveScene S).margin p) ∧
    (∀ r : ℝ, (hr0 : 0 ≤ r) → r < 1 →
      (outerParallelScene (effectiveScene S) r hr0).Realizes S) :=
  ⟨⟨apartnessEquivAcyclic E⟩, geomDim_le_card_sub_one S,
    ⟨(effective_representation S).1, (effective_representation S).2.2.2.1⟩,
    fun _ hr0 hr1 ↦ (outerParallel_effectiveScene_realizes S hr0 hr1).1⟩

attribute [nolint defsWithUnderscore]
  outerParallelScene
  constructionExampleScene

end Papers.arxiv_2606_12676
