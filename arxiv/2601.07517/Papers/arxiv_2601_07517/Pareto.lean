module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ConeCompactness.Basic
public import Papers.arxiv_2601_07517.Defs

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Pareto Minimality and Cone-Compactness Applications

This module formalizes Section 4.1 (*Application to Pareto points*) of Marius Durea and
Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*
(`arXiv:2601.07517v1`).
It links dually cone-boundedness and the dually cone-minimality property under closed scalar
images, establishes both properties for sequentially cone-compact and cone-compact sets with
solid ordering cones, and proves the linear scalarization characterization of weak Pareto
minima for cone-convex sets.

## Main declarations

- `isDuallyConeBounded_iff_hasDuallyConeMinimality`: equivalence between dually `K`-boundedness
  and the dually `K`-minimality property when every `x* ∈ K⁺` maps `A` to a closed subset of `ℝ`.
- `interior_add_cone_subset_interior`, `pos_of_mem_strongDual_of_mem_interior`,
  `image_coe_eq_Ici_of_mem_strongDual`: cone-interior and positive-functional surjectivity lemmas.
- `isClosed_image_add_cone_of_isSeqConeCompact`,
  `isDuallyConeBounded_and_hasDuallyConeMinimality_of_isSeqConeCompact`,
  `prop_cone_compact_duallyBounded`: dually `K`-boundedness and dually `K`-minimality for
  sequentially `K`-cone-compact and `K`-cone-compact sets when `int K` is nonempty.
- `isWeakParetoMin_of_strongDual_min`, `exists_weakParetoMin_of_exists_strongDual_min`,
  `exists_strongDual_min_of_weakParetoMin`, `exists_weakParetoMin_iff_exists_strongDual_min`:
  linear scalarization sufficient condition, necessity under `K`-convexity, and full equivalence
  for weak Pareto minima.

## Source correspondence

- `Durea_Stamate_db_arxiv.tex:1143-1147`:
  `isDuallyConeBounded_iff_hasDuallyConeMinimality`.
- `Durea_Stamate_db_arxiv.tex:1166-1170`:
  `isDuallyConeBounded_and_hasDuallyConeMinimality_of_isSeqConeCompact` and the topological
  cone-compactness corollary `prop_cone_compact_duallyBounded`.
- `Durea_Stamate_db_arxiv.tex:1201-1206`:
  `exists_weakParetoMin_of_exists_strongDual_min`, `exists_strongDual_min_of_weakParetoMin`,
  and `exists_weakParetoMin_iff_exists_strongDual_min`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology PaperLib
open scoped Pointwise

section ParetoApplications

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `A` is nonempty and `x*(A)` is closed in `ℝ` for every `x* ∈ K⁺`, then `A` is dually
`K`-bounded if and only if `A` has the dually `K`-minimality property. -/
theorem isDuallyConeBounded_iff_hasDuallyConeMinimality
    {K : ProperCone ℝ X} {A : Set X} (hA : A.Nonempty)
    (hcl : ∀ xStar ∈ K.strongDual, IsClosed (xStar '' A)) :
    IsDuallyConeBounded K A ↔ HasDuallyConeMinimality K A := by
  refine ⟨fun hdb ↦ ⟨hdb, fun xStar hxStar ↦ ?_⟩, fun hmin ↦ hmin.1⟩
  have himg_ne : (xStar '' A).Nonempty := hA.image xStar
  have hmem : sInf (xStar '' A) ∈ xStar '' A :=
    (hcl xStar hxStar).csInf_mem himg_ne (hdb xStar hxStar)
  obtain ⟨a, ha, ha_eq⟩ := hmem
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rw [ha_eq]
  exact csInf_le (hdb xStar hxStar) ⟨b, hb, rfl⟩

/-- Adding a vector from `K` to an interior point of `K` stays in `int K`. -/
lemma interior_add_cone_subset_interior (K : ProperCone ℝ X) :
    interior (K : Set X) + (K : Set X) ⊆ interior (K : Set X) := by
  rintro _ ⟨u, hu, k, hk, rfl⟩
  have hopen : IsOpen ((fun x : X ↦ x - k) ⁻¹' interior (K : Set X)) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hsub : (fun x : X ↦ x - k) ⁻¹' interior (K : Set X) ⊆ (K : Set X) := by
    intro x hx
    have hxk : x - k ∈ (K : Set X) := interior_subset hx
    simpa [sub_add_cancel] using K.add_mem hxk hk
  exact interior_maximal hsub hopen (by simpa [add_sub_cancel_right] using hu)

/-- Positive scaling preserves membership in `int K`. -/
private lemma smul_mem_interior_of_pos {K : ProperCone ℝ X} {t : ℝ} (ht : 0 < t)
    {u : X} (hu : u ∈ interior (K : Set X)) :
    t • u ∈ interior (K : Set X) := by
  have hopen : IsOpen ((fun x : X ↦ t⁻¹ • x) ⁻¹' interior (K : Set X)) :=
    isOpen_interior.preimage (continuous_const_smul t⁻¹)
  have hsub : (fun x : X ↦ t⁻¹ • x) ⁻¹' interior (K : Set X) ⊆ (K : Set X) := by
    intro x hx
    have htx : t⁻¹ • x ∈ (K : Set X) := interior_subset hx
    have hx' : t • (t⁻¹ • x) ∈ (K : Set X) := K.smul_mem htx ht.le
    simpa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hx'
  refine interior_maximal hsub hopen ?_
  simpa [Set.mem_preimage, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hu

/-- Every nonzero functional `x* ∈ K⁺` is strictly positive on `int K`. -/
lemma pos_of_mem_strongDual_of_mem_interior {K : ProperCone ℝ X}
    {xStar : StrongDual ℝ X} (hx : xStar ∈ K.strongDual) (hx0 : xStar ≠ 0)
    {u : X} (hu : u ∈ interior (K : Set X)) :
    0 < xStar u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hex : ∃ y : X, xStar y ≠ 0 := by
    by_contra! hall
    exact hx0 (ContinuousLinearMap.ext hall)
  obtain ⟨y, hy⟩ := hex
  let v : X := if 0 < xStar y then -y else y
  have hv_neg : xStar v < 0 := by
    dsimp only [v]
    split_ifs with hypos
    · rw [map_neg]
      linarith
    · exact lt_of_le_of_ne (not_lt.mp hypos) hy
  have hv0 : v ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hv_neg
    exact lt_irrefl 0 hv_neg
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hmem_ball : u + t • v ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hcalc : t * ‖v‖ = r / 2 := by
      dsimp only [t]
      field_simp
    linarith
  have hmem_K : u + t • v ∈ (K : Set X) := hball hmem_ball
  have hnonneg : 0 ≤ xStar (u + t • v) := hx hmem_K
  rw [map_add, map_smul, smul_eq_mul] at hnonneg
  have hmul_neg : t * xStar v < 0 := mul_neg_of_pos_of_neg ht hv_neg
  linarith

/-- If `int K ≠ ∅` and `x* ∈ K⁺ \ {0}`, then `x*(K) = [0, ∞)`. -/
lemma image_coe_eq_Ici_of_mem_strongDual {K : ProperCone ℝ X}
    (hKint : (interior (K : Set X)).Nonempty) {xStar : StrongDual ℝ X}
    (hx : xStar ∈ K.strongDual) (hx0 : xStar ≠ 0) :
    xStar '' (K : Set X) = Set.Ici (0 : ℝ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact hx hk
  · intro r hr
    obtain ⟨u, hu⟩ := hKint
    have hxu : 0 < xStar u := pos_of_mem_strongDual_of_mem_interior hx hx0 hu
    have hcoeff : 0 ≤ r / xStar u := div_nonneg hr hxu.le
    refine ⟨(r / xStar u) • u, K.smul_mem (interior_subset hu) hcoeff, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hxu.ne']

/-- If `int K ≠ ∅`, `A` is nonempty, and `A` is sequentially `K`-cone-compact, then `x*(A + K)`
is closed in `ℝ` for every `x* ∈ K⁺`. -/
lemma isClosed_image_add_cone_of_isSeqConeCompact {K : ProperCone ℝ X} {A : Set X}
    (hKint : (interior (K : Set X)).Nonempty) (hAne : A.Nonempty)
    (hAcc : ConeCompactness.IsSeqConeCompact (K : Set X) A)
    {xStar : StrongDual ℝ X} (hx : xStar ∈ K.strongDual) :
    IsClosed (xStar '' (A + (K : Set X))) := by
  classical
  by_cases hx0 : xStar = 0
  · subst hx0
    have himg : (0 : StrongDual ℝ X) '' (A + (K : Set X)) = ({0} : Set ℝ) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, _, rfl⟩
        simp
      · intro r hr
        rw [Set.mem_singleton_iff] at hr
        obtain ⟨a₀, ha₀⟩ := hAne
        exact ⟨a₀ + 0, ⟨a₀, ha₀, 0, K.zero_mem, rfl⟩, by simp [hr]⟩
    rw [himg]
    exact isClosed_singleton
  · refine IsSeqClosed.isClosed fun y α hy hlim ↦ ?_
    have hex : ∀ n : ℕ, ∃ a ∈ A, ∃ k ∈ (K : Set X), xStar (a + k) = y n := by
      intro n
      obtain ⟨z, ⟨a, ha, k, hk, rfl⟩, hzn⟩ := hy n
      exact ⟨a, ha, k, hk, hzn⟩
    choose a ha k hk hy_eq using hex
    obtain ⟨c, hc, a₀, ha₀, φ, hφ_mono, hφ_lim⟩ := hAcc a ha
    have hy_sub : Tendsto (fun m ↦ y (φ m)) atTop (𝓝 α) := hlim.comp hφ_mono.tendsto_atTop
    have hdiff_lim : Tendsto (fun m ↦ xStar (a (φ m) - c (φ m))) atTop (𝓝 (xStar a₀)) :=
      (xStar.continuous.tendsto a₀).comp hφ_lim
    have hcone_eq : ∀ m, xStar (c (φ m) + k (φ m)) =
        y (φ m) - xStar (a (φ m) - c (φ m)) := fun m ↦ by
      rw [← hy_eq (φ m), map_add, map_add, map_sub]
      ring
    have hcone_lim : Tendsto (fun m ↦ xStar (c (φ m) + k (φ m))) atTop (𝓝 (α - xStar a₀)) := by
      simp_rw [hcone_eq]
      exact hy_sub.sub hdiff_lim
    have hcone_nonneg : ∀ m, xStar (c (φ m) + k (φ m)) ∈ Set.Ici (0 : ℝ) := fun m ↦
      hx (K.add_mem (hc (φ m)) (hk (φ m)))
    have hdiff_nonneg : α - xStar a₀ ∈ Set.Ici (0 : ℝ) :=
      isClosed_Ici.mem_of_tendsto hcone_lim (Eventually.of_forall hcone_nonneg)
    have himgK : α - xStar a₀ ∈ xStar '' (K : Set X) := by
      rw [image_coe_eq_Ici_of_mem_strongDual hKint hx hx0]
      exact hdiff_nonneg
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := himgK
    refine ⟨a₀ + k₀, ⟨a₀, ha₀, k₀, hk₀, rfl⟩, ?_⟩
    rw [map_add, hk₀_eq]
    ring

/-- Adding `K` does not change whether a set is dually `K`-bounded. -/
private lemma isDuallyConeBounded_add_cone_iff (K : ProperCone ℝ X) (A : Set X) :
    IsDuallyConeBounded K (A + (K : Set X)) ↔ IsDuallyConeBounded K A := by
  simp only [isDuallyConeBounded_iff]
  refine ⟨fun h xStar hxStar ↦ (h xStar hxStar).mono (Set.image_mono ?_), fun h xStar hxStar ↦ ?_⟩
  · intro a ha
    exact ⟨a, ha, 0, K.zero_mem, add_zero a⟩
  · obtain ⟨m, hm⟩ := h xStar hxStar
    refine ⟨m, ?_⟩
    rintro _ ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
    rw [map_add]
    have ha_le : m ≤ xStar a := hm ⟨a, ha, rfl⟩
    have hk_le : 0 ≤ xStar k := hxStar hk
    linarith

/-- Adding `K` does not change whether a set has the dually `K`-minimality property. -/
private lemma hasDuallyConeMinimality_add_cone_iff (K : ProperCone ℝ X) (A : Set X) :
    HasDuallyConeMinimality K (A + (K : Set X)) ↔ HasDuallyConeMinimality K A := by
  simp only [hasDuallyConeMinimality_iff, isDuallyConeBounded_add_cone_iff]
  refine and_congr_right fun _ ↦ ⟨fun h xStar hxStar ↦ ?_, fun h xStar hxStar ↦ ?_⟩
  · obtain ⟨_, ⟨a, ha, k, hk, rfl⟩, hmin⟩ := h xStar hxStar
    refine ⟨a, ha, fun b hb ↦ ?_⟩
    have hle := hmin (b + 0) ⟨b, hb, 0, K.zero_mem, rfl⟩
    rw [map_add, map_add, map_zero, add_zero] at hle
    linarith [hxStar hk]
  · obtain ⟨a, ha, hmin⟩ := h xStar hxStar
    refine ⟨a + 0, ⟨a, ha, 0, K.zero_mem, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, k, hk, rfl⟩
    rw [map_add, map_zero, add_zero, map_add]
    linarith [hmin b hb, hxStar hk]

/-- If `A` is nonempty and sequentially `K`-cone-compact and `int K ≠ ∅`, then `A` is dually
`K`-bounded and has the dually `K`-minimality property. -/
theorem isDuallyConeBounded_and_hasDuallyConeMinimality_of_isSeqConeCompact
    {K : ProperCone ℝ X} {A : Set X}
    (hKint : (interior (K : Set X)).Nonempty) (hAne : A.Nonempty)
    (hAcc : ConeCompactness.IsSeqConeCompact (K : Set X) A) :
    IsDuallyConeBounded K A ∧ HasDuallyConeMinimality K A := by
  have hdb : IsDuallyConeBounded K A := fun xStar hxStar ↦
    hAcc.bddBelow_image_continuousLinearMap xStar fun _ hc ↦ hxStar hc
  have hdb_AK : IsDuallyConeBounded K (A + (K : Set X)) :=
    (isDuallyConeBounded_add_cone_iff K A).mpr hdb
  have hne_AK : (A + (K : Set X)).Nonempty := hAne.add ⟨0, K.zero_mem⟩
  have hmin_AK : HasDuallyConeMinimality K (A + (K : Set X)) :=
    (isDuallyConeBounded_iff_hasDuallyConeMinimality hne_AK fun _ hx ↦
      isClosed_image_add_cone_of_isSeqConeCompact hKint hAne hAcc hx).mp hdb_AK
  exact ⟨hdb, (hasDuallyConeMinimality_add_cone_iff K A).mp hmin_AK⟩

/-- If `A` is nonempty and `K`-cone-compact and `int K ≠ ∅`, then `A` is dually `K`-bounded
and has the dually `K`-minimality property. -/
theorem prop_cone_compact_duallyBounded
    {K : ProperCone ℝ X} {A : Set X}
    (hKint : (interior (K : Set X)).Nonempty) (hAne : A.Nonempty)
    (hAcc : ConeCompactness.IsConeCompact (K : Set X) A) :
    IsDuallyConeBounded K A ∧ HasDuallyConeMinimality K A :=
  isDuallyConeBounded_and_hasDuallyConeMinimality_of_isSeqConeCompact hKint hAne
    (hAcc.isSeqConeCompact K.zero_mem)

/-- Pointwise sufficient condition for weak Pareto minimality: if `x* ∈ K⁺ \ {0}` attains its
minimum on `A` at `a ∈ A`, then `a` is a weak Pareto minimum of `A` with respect to `K`. -/
lemma isWeakParetoMin_of_strongDual_min {K : ProperCone ℝ X} {A : Set X} {a : X}
    {xStar : StrongDual ℝ X} (hx : xStar ∈ K.strongDual) (hx0 : xStar ≠ 0)
    (ha : a ∈ A) (hmin : ∀ b ∈ A, xStar a ≤ xStar b) :
    IsWeakParetoMin K A a := by
  rw [isWeakParetoMin_iff]
  refine ⟨ha, Set.disjoint_left.mpr fun y hy_sub hy_neg ↦ ?_⟩
  rcases hy_sub with ⟨b, hb, c, hc, rfl⟩
  rw [Set.mem_singleton_iff] at hc
  rw [hc, Set.mem_neg, neg_sub] at hy_neg
  have hpos : 0 < xStar (a - b) := pos_of_mem_strongDual_of_mem_interior hx hx0 hy_neg
  rw [map_sub] at hpos
  linarith [hmin b hb]

/-- Sufficient condition for weak Pareto minimality: if some `x* ∈ K⁺ \ {0}` attains its
minimum on `A`, then `A` has a weak Pareto minimum with respect to `K` (this direction does
not require `int K` to be nonempty). -/
theorem exists_weakParetoMin_of_exists_strongDual_min {K : ProperCone ℝ X} {A : Set X}
    (h : ∃ xStar ∈ K.strongDual, xStar ≠ 0 ∧ ∃ a ∈ A, ∀ b ∈ A, xStar a ≤ xStar b) :
    ∃ a ∈ A, IsWeakParetoMin K A a := by
  obtain ⟨xStar, hx, hx0, a, ha, hmin⟩ := h
  exact ⟨a, ha, isWeakParetoMin_of_strongDual_min hx hx0 ha hmin⟩

/-- Necessary scalarization condition under `K`-convexity: if `int K ≠ ∅`, `A` is
`K`-convex, and `a` is a weak Pareto minimum of `A` with respect to `K`, then there exists
`x* ∈ K⁺ \ {0}` attaining its minimum on `A` at `a`. -/
theorem exists_strongDual_min_of_weakParetoMin {K : ProperCone ℝ X} {A : Set X} {a : X}
    (hKint : (interior (K : Set X)).Nonempty) (hconv : IsConeConvex K A)
    (hmin : IsWeakParetoMin K A a) :
    ∃ xStar ∈ K.strongDual, xStar ≠ 0 ∧ ∀ b ∈ A, xStar a ≤ xStar b := by
  rw [isWeakParetoMin_iff] at hmin
  rw [isConeConvex_iff] at hconv
  rcases hmin with ⟨haA, hdisj⟩
  let S : Set X := (fun u : X ↦ a - u) '' interior (K : Set X)
  have hS_eq : S = (fun y : X ↦ a - y) ⁻¹' interior (K : Set X) := by
    ext y
    simp only [S, Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hy ↦ ⟨a - y, hy, sub_sub_cancel a y⟩⟩
    rintro ⟨u, hu, rfl⟩
    simpa [sub_sub_cancel] using hu
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact isOpen_interior.preimage (continuous_const.sub continuous_id)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨c₁ • u₁ + c₂ • u₂, K.convex.interior hu₁ hu₂ hc₁ hc₂ hsum, ?_⟩
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
  have hST_disj : Disjoint S (A + (K : Set X)) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨u, hu, rfl⟩ ⟨b, hb, k, hk, hzk⟩
    have huk : u + k ∈ interior (K : Set X) :=
      interior_add_cone_subset_interior K ⟨u, hu, k, hk, rfl⟩
    have hba : b - a = -(u + k) := by
      dsimp only at hzk
      rw [eq_sub_of_add_eq hzk]
      module
    have hmem_sub : b - a ∈ A - ({a} : Set X) := ⟨b, hb, a, Set.mem_singleton a, rfl⟩
    have hmem_neg : b - a ∈ -interior (K : Set X) := by
      rw [Set.mem_neg, hba, neg_neg]
      exact huk
    exact Set.disjoint_left.mp hdisj hmem_sub hmem_neg
  obtain ⟨xStar, α, hS_lt, hT_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hconv hST_disj
  have ha_ge : α ≤ xStar a := by
    simpa using hT_ge a ⟨a, haA, 0, K.zero_mem, add_zero a⟩
  have hx0 : xStar ≠ 0 := by
    intro hzero
    obtain ⟨u₀, hu₀⟩ := hKint
    have hlt := hS_lt (a - u₀) ⟨u₀, hu₀, rfl⟩
    have hlt' : (0 : ℝ) < α := by simpa [hzero] using hlt
    have ha' : α ≤ (0 : ℝ) := by simpa [hzero] using ha_ge
    linarith
  have hxK : xStar ∈ K.strongDual := by
    rw [ProperCone.mem_strongDual]
    intro k hk
    by_contra! hk_neg
    let t : ℝ := (xStar a - α + 1) / (-xStar k)
    have ht : 0 ≤ t := by
      have hnum : 0 ≤ xStar a - α + 1 := by linarith
      have hden : 0 < -xStar k := by linarith
      exact div_nonneg hnum hden.le
    have hle := hT_ge (a + t • k) ⟨a, haA, t • k, K.smul_mem hk ht, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hprod : t * xStar k = -(xStar a - α + 1) := by
      dsimp only [t]
      field_simp [hk_neg.ne]
    linarith
  have hxa_le : xStar a ≤ α := by
    by_contra! hlt
    obtain ⟨u₀, hu₀⟩ := hKint
    have hxu : 0 < xStar u₀ := pos_of_mem_strongDual_of_mem_interior hxK hx0 hu₀
    let t : ℝ := (xStar a - α) / (2 * xStar u₀)
    have ht : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
    have htu : t • u₀ ∈ interior (K : Set X) := smul_mem_interior_of_pos ht hu₀
    have hmem : xStar (a - t • u₀) < α := hS_lt (a - t • u₀) ⟨t • u₀, htu, rfl⟩
    rw [map_sub, map_smul, smul_eq_mul] at hmem
    have hprod : t * xStar u₀ = (xStar a - α) / 2 := by
      dsimp only [t]
      field_simp
    linarith
  refine ⟨xStar, hxK, hx0, fun b hb ↦ ?_⟩
  have hb_ge : α ≤ xStar b := hT_ge b ⟨b, hb, 0, K.zero_mem, add_zero b⟩
  exact hxa_le.trans hb_ge

/-- Scalarization equivalence for `K`-convex sets when `int K ≠ ∅`: `A` has a weak Pareto
minimum with respect to `K` if and only if some `x* ∈ K⁺ \ {0}` attains its minimum on `A`. -/
theorem exists_weakParetoMin_iff_exists_strongDual_min {K : ProperCone ℝ X} {A : Set X}
    (hKint : (interior (K : Set X)).Nonempty) (hconv : IsConeConvex K A) :
    (∃ a ∈ A, IsWeakParetoMin K A a) ↔
      ∃ xStar ∈ K.strongDual, xStar ≠ 0 ∧ ∃ a ∈ A, ∀ b ∈ A, xStar a ≤ xStar b := by
  refine ⟨?_, exists_weakParetoMin_of_exists_strongDual_min⟩
  rintro ⟨a, _, hmin⟩
  obtain ⟨xStar, hx, hx0, hle⟩ := exists_strongDual_min_of_weakParetoMin hKint hconv hmin
  exact ⟨xStar, hx, hx0, a, hmin.1, hle⟩

end ParetoApplications

end Papers.arxiv_2601_07517
