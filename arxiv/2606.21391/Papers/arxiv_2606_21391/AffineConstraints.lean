module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Straszewicz
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Combination

/-!
# Extreme Points Under Affine Constraints and Minimal Convex Faces

Formalization under standard Lean axioms of the facial geometry of affinely constrained convex sets
in real vector spaces. Given convex sets `K ⊆ V` and `C ⊆ W` and a map `α : V → W` that is affine
on `K`, the constraint set `H = {x ∈ K | α x ∈ C}` has its extreme points characterized via the
restriction of `α` to the smallest convex face `minFace K x` ($F_K(x)$) of `K` containing `x`.

## Main declarations

* `Papers.arxiv_2606_21391.IsAffineOn`: maps `α : V → W` on a convex set `K ⊆ V` preserving
  binary convex combinations, together with finite convex-combination preservation
  (`IsAffineOn.map_sum_smul`, `IsAffineOn.map_fintype_sum_smul`), preservation of affine
  independence under injectivity (`IsAffineOn.affineIndependent_of_injOn`), finite-dimensionality
  and dimension bound on injective convex domains (`IsAffineOn.finrank_vectorSpan_le`), and
  injectivity on convex hulls of affinely independent images
  (`IsAffineOn.injOn_convexHull_of_affineIndependent`).
* `Papers.arxiv_2606_21391.constraintSet`: the feasible set `{x ∈ K | α x ∈ C}`, with convexity
  and facial intersection lemmas (`Convex.constraintSet`, `isExtreme_inter_constraintSet`,
  `isConvexFace_inter_constraintSet`).
* `Papers.arxiv_2606_21391.minFace`, `Papers.arxiv_2606_21391.rayExtSet`,
  `Papers.arxiv_2606_21391.minFace_eq_rayExtSet`: the minimal convex face $F_K(x)$ of `K`
  containing `x`, its affine-span slice identity `isConvexFace_eq_inter_affineSpan`, and Alfsen's
  ray-extension characterization $F_K(x) = S_K(x)$.
* `Papers.arxiv_2606_21391.IsDInternalPoint`,
  `Papers.arxiv_2606_21391.isDInternalPoint_minFace`:
  Dubins' internal-point condition and the fact that every `x ∈ K` is D-internal in `minFace K x`.
* `Papers.arxiv_2606_21391.injOn_minFace_of_mem_extremePoints_constraintSet`,
  `Papers.arxiv_2606_21391.mem_extremePoints_constraintSet_of_injOn_minFace`,
  `Papers.arxiv_2606_21391.mem_extremePoints_constraintSet_iff_injOn_minFace`: the injectivity
  criterion characterizing extreme points of affinely constrained convex sets.

## Source correspondence

Read against `\label{sec:main-result}` of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* `\label{eq:constraint-set}`: `IsAffineOn`, `constraintSet`, `Convex.constraintSet`,
  `isConvexFace_inter_constraintSet`.
* `\label{pro:Alfsen}`: `minFace`, `rayExtSet`, `minFace_eq_rayExtSet`,
  `isConvexFace_eq_inter_affineSpan`.
* `\label{def:internal-point}`: `IsDInternalPoint`.
* `\label{cor:internal}`: `isDInternalPoint_minFace`.
* `\label{thm:ext}`: `injOn_minFace_of_mem_extremePoints_constraintSet`,
  `mem_extremePoints_constraintSet_of_injOn_minFace`,
  `mem_extremePoints_constraintSet_iff_injOn_minFace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21391

/-! ### Affine Maps on Convex Sets and Constraint Sets -/

section AffineOn

variable {V W W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup W'] [Module ℝ W']

/-- A map `α : V → W` is affine on `K ⊆ V` if `K` is convex and `α` preserves convex combinations
of points in `K`. -/
def IsAffineOn (K : Set V) (α : V → W) : Prop :=
  Convex ℝ K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → α (a • x + b • y) = a • α x + b • α y

theorem isAffineOn_def {K : Set V} {α : V → W} :
    IsAffineOn K α ↔
      Convex ℝ K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → α (a • x + b • y) = a • α x + b • α y :=
  Iff.rfl

@[simp, grind =]
theorem isAffineOn_iff {K : Set V} {α : V → W} :
    IsAffineOn K α ↔
      Convex ℝ K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → α (a • x + b • y) = a • α x + b • α y :=
  Iff.rfl

/-- The domain of an `IsAffineOn` map is convex. -/
theorem IsAffineOn.convex {K : Set V} {α : V → W} (hα : IsAffineOn K α) : Convex ℝ K :=
  hα.1

/-- An `IsAffineOn` map preserves binary convex combinations on its domain. -/
theorem IsAffineOn.map_add_smul {K : Set V} {α : V → W} (hα : IsAffineOn K α)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    α (a • x + b • y) = a • α x + b • α y :=
  hα.2 hx hy ha hb hab

/-- Restricting an `IsAffineOn` map to a convex subset preserves `IsAffineOn`. -/
theorem IsAffineOn.mono {K' K : Set V} {α : V → W} (hK' : Convex ℝ K') (hsub : K' ⊆ K)
    (hα : IsAffineOn K α) : IsAffineOn K' α :=
  ⟨hK', fun _ hx _ hy _ _ ha hb hab ↦ hα.2 (hsub hx) (hsub hy) ha hb hab⟩

/-- Every global affine map `V →ᵃ[ℝ] W` is affine on any convex subset `K ⊆ V`. -/
theorem isAffineOn_of_affineMap {K : Set V} (hK : Convex ℝ K) (f : V →ᵃ[ℝ] W) :
    IsAffineOn K f := by
  refine ⟨hK, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha, ← AffineMap.lineMap_apply_module, f.apply_lineMap, AffineMap.lineMap_apply_module]

/-- Every global linear map `V →ₗ[ℝ] W` is affine on any convex subset `K ⊆ V`. -/
theorem isAffineOn_of_linearMap {K : Set V} (hK : Convex ℝ K) (f : V →ₗ[ℝ] W) :
    IsAffineOn K f :=
  isAffineOn_of_affineMap hK f.toAffineMap

/-- The identity map is affine on any convex subset `K ⊆ V`. -/
theorem isAffineOn_id {K : Set V} (hK : Convex ℝ K) : IsAffineOn K id :=
  ⟨hK, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- Composing an `IsAffineOn` map with a global affine map yields an `IsAffineOn` map. -/
theorem IsAffineOn.comp_affineMap {K : Set V} {α : V → W} (hα : IsAffineOn K α)
    (f : W →ᵃ[ℝ] W') : IsAffineOn K (f ∘ α) := by
  refine ⟨hα.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, hα.map_add_smul hx hy ha hb hab]
  exact (isAffineOn_of_affineMap convex_univ f).map_add_smul (Set.mem_univ _) (Set.mem_univ _)
    ha hb hab

/-- An `IsAffineOn` map commutes with `Finset.centerMass` for nonnegative weights of positive sum.
-/
private theorem IsAffineOn.map_centerMass {ι : Type*} {K : Set V} {α : V → W}
    (hα : IsAffineOn K α) {s : Finset ι} {w : ι → ℝ} {z : ι → V}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hws : 0 < ∑ i ∈ s, w i) (hz : ∀ i ∈ s, z i ∈ K) :
    α (s.centerMass w z) = s.centerMass w (α ∘ z) := by
  classical
  induction s using Finset.induction with
  | empty => simp at hws
  | insert i t hi ih =>
    have hzi : z i ∈ K := hz i (Finset.mem_insert_self i t)
    have ht0 : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)
    have htK : ∀ j ∈ t, z j ∈ K := fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi] at hws
    by_cases hsum_t : ∑ j ∈ t, w j = 0
    · have htz : ∀ j ∈ t, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg ht0).mp hsum_t
      have hwz1 : ∑ j ∈ t, w j • z j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [htz j hj]
      have hwz2 : ∑ j ∈ t, w j • α (z j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [htz j hj]
      have hwi : w i ≠ 0 := by linarith
      simp only [Finset.centerMass, Finset.sum_insert hi, Function.comp_apply, hsum_t, hwz1, hwz2,
        add_zero, ← mul_smul, inv_mul_cancel₀ hwi, one_smul]
    · have hpos_t : 0 < ∑ j ∈ t, w j :=
        lt_of_le_of_ne (Finset.sum_nonneg ht0) (Ne.symm hsum_t)
      have hwi0 : 0 ≤ w i := hw0 i (Finset.mem_insert_self i t)
      have ha : 0 ≤ w i / (w i + ∑ j ∈ t, w j) := div_nonneg hwi0 hws.le
      have hb : 0 ≤ (∑ j ∈ t, w j) / (w i + ∑ j ∈ t, w j) := div_nonneg hpos_t.le hws.le
      have hab : w i / (w i + ∑ j ∈ t, w j) + (∑ j ∈ t, w j) / (w i + ∑ j ∈ t, w j) = 1 := by
        rw [← add_div, div_self hws.ne']
      rw [Finset.centerMass_insert i t z hi hsum_t,
        Finset.centerMass_insert i t (α ∘ z) hi hsum_t,
        hα.map_add_smul hzi (hα.convex.centerMass_mem ht0 hpos_t htK) ha hb hab,
        ih ht0 hpos_t htK, Function.comp_apply]

/-- An `IsAffineOn` map preserves arbitrary finite convex combinations in `K`. -/
theorem IsAffineOn.map_sum_smul {ι : Type*} {K : Set V} {α : V → W} (hα : IsAffineOn K α)
    {s : Finset ι} {w : ι → ℝ} {z : ι → V}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, z i ∈ K) :
    α (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i • α (z i) := by
  have h1 := hα.map_centerMass hw0 (hw1.symm ▸ zero_lt_one) hz
  rwa [s.centerMass_eq_of_sum_1 z hw1, s.centerMass_eq_of_sum_1 (α ∘ z) hw1] at h1

/-- `Fintype` version of `IsAffineOn.map_sum_smul`. -/
theorem IsAffineOn.map_fintype_sum_smul {ι : Type*} [Fintype ι] {K : Set V} {α : V → W}
    (hα : IsAffineOn K α) {w : ι → ℝ} {z : ι → V}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∀ i, z i ∈ K) :
    α (∑ i, w i • z i) = ∑ i, w i • α (z i) :=
  hα.map_sum_smul (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ hz i)

/-- Decomposition of a real scalar into its nonnegative positive and negative parts. -/
private lemma max_zero_sub_max_neg_zero (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]
    ring
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
    ring

/-- If `α` is affine on `K` and injective on a convex subset `F ⊆ K`, then `α` preserves affine
independence of families in `F`. -/
theorem IsAffineOn.affineIndependent_of_injOn {ι : Type*} {K F : Set V} {α : V → W}
    (hα : IsAffineOn K α) (hFK : F ⊆ K) (hF : Convex ℝ F) (hinj : Set.InjOn α F)
    {z : ι → V} (hzF : ∀ i, z i ∈ F) (hz_aff : AffineIndependent ℝ z) :
    AffineIndependent ℝ (fun i ↦ α (z i)) := by
  rw [affineIndependent_iff]
  intro s c hc0 hcz i₀ hi₀
  by_contra hci₀
  let cpos : ι → ℝ := fun i ↦ max (c i) 0
  let cneg : ι → ℝ := fun i ↦ max (-c i) 0
  have hdiff : ∀ i, cpos i - cneg i = c i := fun i ↦ max_zero_sub_max_neg_zero (c i)
  have hsum_eq : ∑ i ∈ s, cpos i = ∑ i ∈ s, cneg i := by
    have hsub : ∑ i ∈ s, (cpos i - cneg i) = 0 := by simp_rw [hdiff, hc0]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsub
  let S : ℝ := ∑ i ∈ s, cpos i
  have hS_pos : 0 < S := by
    rcases lt_or_gt_of_ne hci₀ with hneg | hpos
    · have hle : cneg i₀ ≤ ∑ i ∈ s, cneg i :=
        Finset.single_le_sum (fun i _ ↦ le_max_right (-c i) 0) hi₀
      have hi₀_pos : 0 < cneg i₀ := lt_max_of_lt_left (neg_pos.mpr hneg)
      change 0 < ∑ i ∈ s, cpos i
      linarith
    · have hle : cpos i₀ ≤ S :=
        Finset.single_le_sum (fun i _ ↦ le_max_right (c i) 0) hi₀
      have hi₀_pos : 0 < cpos i₀ := lt_max_of_lt_left hpos
      linarith
  let w₁ : ι → ℝ := fun i ↦ cpos i / S
  let w₂ : ι → ℝ := fun i ↦ cneg i / S
  have hw₁0 : ∀ i ∈ s, 0 ≤ w₁ i := fun i _ ↦ div_nonneg (le_max_right _ _) hS_pos.le
  have hw₂0 : ∀ i ∈ s, 0 ≤ w₂ i := fun i _ ↦ div_nonneg (le_max_right _ _) hS_pos.le
  have hw₁1 : ∑ i ∈ s, w₁ i = 1 := by
    change ∑ i ∈ s, cpos i / S = 1
    rw [← Finset.sum_div, div_self hS_pos.ne']
  have hw₂1 : ∑ i ∈ s, w₂ i = 1 := by
    change ∑ i ∈ s, cneg i / S = 1
    rw [← Finset.sum_div, ← hsum_eq, div_self hS_pos.ne']
  have hz_memF : ∀ i ∈ s, z i ∈ F := fun i _ ↦ hzF i
  have hz_memK : ∀ i ∈ s, z i ∈ K := fun i _ ↦ hFK (hzF i)
  let p₁ : V := ∑ i ∈ s, w₁ i • z i
  let p₂ : V := ∑ i ∈ s, w₂ i • z i
  have hp₁F : p₁ ∈ F := hF.sum_mem hw₁0 hw₁1 hz_memF
  have hp₂F : p₂ ∈ F := hF.sum_mem hw₂0 hw₂1 hz_memF
  have hα_sub : α p₁ - α p₂ = 0 := by
    rw [hα.map_sum_smul hw₁0 hw₁1 hz_memK, hα.map_sum_smul hw₂0 hw₂1 hz_memK,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ s, w₁ i • α (z i) - w₂ i • α (z i) = S⁻¹ • (c i • α (z i)) := by
      intro i _
      rw [← sub_smul]
      change (cpos i / S - cneg i / S) • α (z i) = S⁻¹ • (c i • α (z i))
      rw [← sub_div, hdiff i, div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hcz, smul_zero]
  have hp_eq : p₁ = p₂ := hinj hp₁F hp₂F (sub_eq_zero.mp hα_sub)
  have hw_eq : w₁ i₀ = w₂ i₀ :=
    hz_aff.eq_of_sum_eq_sum (hw₁1.trans hw₂1.symm) hp_eq i₀ hi₀
  have hc_div : c i₀ / S = 0 := by
    rw [← hdiff i₀, sub_div]
    exact sub_eq_zero.mpr hw_eq
  exact hci₀ ((div_eq_zero_iff.mp hc_div).resolve_right hS_pos.ne')

/-- If `α` is affine on `K` into a finite-dimensional real vector space `W` and injective on a
convex subset `F ⊆ K`, then `vectorSpan ℝ F` is finite-dimensional of dimension at most
`Module.finrank ℝ W`. -/
theorem IsAffineOn.finrank_vectorSpan_le [FiniteDimensional ℝ W] {K F : Set V} {α : V → W}
    (hα : IsAffineOn K α) (hFK : F ⊆ K) (hF : Convex ℝ F) (hinj : Set.InjOn α F) :
    FiniteDimensional ℝ (vectorSpan ℝ F) ∧
      Module.finrank ℝ (vectorSpan ℝ F) ≤ Module.finrank ℝ W := by
  obtain ⟨t, htF, hspan, htaff⟩ := exists_affineIndependent ℝ V F
  have hdir : vectorSpan ℝ t = vectorSpan ℝ F := by
    rw [← direction_affineSpan, hspan, direction_affineSpan]
  have hα_aff : AffineIndependent ℝ (fun x : t ↦ α x) :=
    hα.affineIndependent_of_injOn hFK hF hinj (fun x ↦ htF x.2) htaff
  have hfin : Finite t := (finiteDimensional_iff_finite ℝ hα_aff).mp inferInstance
  let _ : Fintype t := Fintype.ofFinite t
  have hFD_t : FiniteDimensional ℝ (vectorSpan ℝ t) := by
    rw [← Subtype.range_coe (s := t)]
    infer_instance
  have hFD_F : FiniteDimensional ℝ (vectorSpan ℝ F) := hdir ▸ hFD_t
  refine ⟨hFD_F, ?_⟩
  rw [← hdir]
  rcases isEmpty_or_nonempty t with h_emp | h_ne
  · have ht_empty : t = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ h_emp.false ⟨x, hx⟩
    rw [ht_empty, vectorSpan_empty]
    simp
  · rw [← Subtype.range_coe (s := t)]
    have h12 :
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → V))) + 1 =
          Module.finrank ℝ (vectorSpan ℝ (Set.range fun x : t ↦ α x)) + 1 :=
      htaff.finrank_vectorSpan_add_one.trans hα_aff.finrank_vectorSpan_add_one.symm
    exact (Nat.add_right_cancel h12).trans_le (Submodule.finrank_le _)

/-- If `α` is affine on `K`, `z : ι → V` lies in `K`, and `α ∘ z` is affinely independent, then `α`
is injective on `convexHull ℝ (Set.range z)`. -/
theorem IsAffineOn.injOn_convexHull_of_affineIndependent {ι : Type*} {K : Set V} {α : V → W}
    (hα : IsAffineOn K α) {z : ι → V} (hzK : ∀ i, z i ∈ K)
    (haff : AffineIndependent ℝ (fun i ↦ α (z i))) :
    Set.InjOn α (convexHull ℝ (Set.range z)) := by
  classical
  intro x hx y hy hαxy
  rw [convexHull_range_eq_exists_affineCombination] at hx hy
  obtain ⟨s₁, w₁, hw₁0, hw₁1, rfl⟩ := hx
  obtain ⟨s₂, w₂, hw₂0, hw₂1, rfl⟩ := hy
  let s : Finset ι := s₁ ∪ s₂
  let w₁' : ι → ℝ := (s₁ : Set ι).indicator w₁
  let w₂' : ι → ℝ := (s₂ : Set ι).indicator w₂
  have hw₁'_sum : ∑ i ∈ s, w₁' i = 1 := by
    rwa [Finset.sum_indicator_subset w₁ Finset.subset_union_left]
  have hw₂'_sum : ∑ i ∈ s, w₂' i = 1 := by
    rwa [Finset.sum_indicator_subset w₂ Finset.subset_union_right]
  have hw₁'_nonneg : ∀ i ∈ s, 0 ≤ w₁' i := fun i _ ↦ by
    by_cases hi : i ∈ s₁
    · simpa [w₁', hi] using hw₁0 i hi
    · simp [w₁', hi]
  have hw₂'_nonneg : ∀ i ∈ s, 0 ≤ w₂' i := fun i _ ↦ by
    by_cases hi : i ∈ s₂
    · simpa [w₂', hi] using hw₂0 i hi
    · simp [w₂', hi]
  rw [Finset.affineCombination_indicator_subset w₁ z Finset.subset_union_left,
    Finset.affineCombination_indicator_subset w₂ z Finset.subset_union_right,
    Finset.affineCombination_eq_linear_combination s z w₁' hw₁'_sum,
    Finset.affineCombination_eq_linear_combination s z w₂' hw₂'_sum] at hαxy ⊢
  rw [hα.map_sum_smul hw₁'_nonneg hw₁'_sum (fun i _ ↦ hzK i),
    hα.map_sum_smul hw₂'_nonneg hw₂'_sum (fun i _ ↦ hzK i)] at hαxy
  have hweq := haff.eq_of_sum_eq_sum (hw₁'_sum.trans hw₂'_sum.symm) hαxy
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hweq i hi]

/-- The constraint set `{x ∈ K | α x ∈ C}` cut out in `K` by `α` and `C`. -/
def constraintSet (K : Set V) (α : V → W) (C : Set W) : Set V :=
  {x ∈ K | α x ∈ C}

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
theorem constraintSet_def (K : Set V) (α : V → W) (C : Set W) :
    constraintSet K α C = {x ∈ K | α x ∈ C} := by
  rfl

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
@[simp, grind =]
theorem mem_constraintSet_iff {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ constraintSet K α C ↔ x ∈ K ∧ α x ∈ C := by
  rfl

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
theorem constraintSet_eq_inter_preimage (K : Set V) (α : V → W) (C : Set W) :
    constraintSet K α C = K ∩ α ⁻¹' C := by
  rfl

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
theorem constraintSet_subset (K : Set V) (α : V → W) (C : Set W) :
    constraintSet K α C ⊆ K :=
  fun _ h ↦ h.1

/-- If `α` is affine on `K` and `C` is convex, then `constraintSet K α C` is convex. -/
theorem Convex.constraintSet {K : Set V} {α : V → W} {C : Set W}
    (hα : IsAffineOn K α) (hC : Convex ℝ C) :
    Convex ℝ (constraintSet K α C) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hα.convex hx.1 hy.1 ha hb hab, ?_⟩
  rw [hα.map_add_smul hx.1 hy.1 ha hb hab]
  exact hC hx.2 hy.2 ha hb hab

omit [AddCommGroup W] [Module ℝ W] in
/-- Intersecting an extreme subset `F` of `K` with `constraintSet K α C` yields an extreme subset of
`constraintSet K α C`. -/
theorem isExtreme_inter_constraintSet {K F : Set V} {α : V → W} {C : Set W}
    (hF : IsExtreme ℝ K F) :
    IsExtreme ℝ (constraintSet K α C) (F ∩ constraintSet K α C) :=
  ⟨Set.inter_subset_right, fun _ hx₁ _ hx₂ _ hz hseg ↦
    ⟨hF.left_mem_of_mem_openSegment hx₁.1 hx₂.1 hz.1 hseg, hx₁⟩⟩

/-- Intersecting a convex face `F` of `K` with a convex constraint set yields a convex face of the
constraint set. -/
theorem isConvexFace_inter_constraintSet {K F : Set V} {α : V → W} {C : Set W}
    (hα : IsAffineOn K α) (hC : Convex ℝ C) (hF : Set.IsConvexFace K F) :
    Set.IsConvexFace (constraintSet K α C) (F ∩ constraintSet K α C) :=
  Set.isConvexFace_iff.mpr
    ⟨hF.convex.inter (Convex.constraintSet hα hC), isExtreme_inter_constraintSet hF.isExtreme⟩

end AffineOn

/-! ### Minimal Faces and Alfsen's Ray-Extension Characterization -/

section MinFace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every convex face `F` of a set `K` equals the intersection of `K` with `affineSpan ℝ F`. -/
theorem isConvexFace_eq_inter_affineSpan {K F : Set V} (hF : Set.IsConvexFace K F) :
    F = K ∩ (affineSpan ℝ F : Set V) := by
  refine Set.Subset.antisymm (fun y hy ↦ ⟨hF.subset hy, subset_affineSpan ℝ F hy⟩) ?_
  rintro y ⟨hyK, hyaff⟩
  have hrange : F = Set.range ((↑) : F → V) := Subtype.range_coe.symm
  rw [hrange] at hyaff
  obtain ⟨s, w, hw1, hy_comb⟩ := eq_affineCombination_of_mem_affineSpan hyaff
  rw [Finset.affineCombination_eq_linear_combination s ((↑) : F → V) w hw1] at hy_comb
  let wpos : F → ℝ := fun i ↦ max (w i) 0
  let wneg : F → ℝ := fun i ↦ max (-w i) 0
  have hdiff : ∀ i : F, wpos i - wneg i = w i := fun i ↦ max_zero_sub_max_neg_zero (w i)
  let P : ℝ := ∑ i ∈ s, wpos i
  let N : ℝ := ∑ i ∈ s, wneg i
  have hPN : P - N = 1 := by
    change ∑ i ∈ s, wpos i - ∑ i ∈ s, wneg i = 1
    rw [← Finset.sum_sub_distrib]
    simpa only [hdiff] using hw1
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ le_max_right (-w i) 0
  by_cases hN0 : N = 0
  · have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := by
      intro i hi
      have hneg_zero : wneg i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right (-w j) 0)).mp hN0 i hi
      have hle : -w i ≤ 0 := hneg_zero ▸ le_max_left (-w i) 0
      linarith
    rw [hy_comb]
    exact hF.convex.sum_mem hw_nonneg hw1 fun i _ ↦ i.2
  · have hN_pos : 0 < N := lt_of_le_of_ne hN_nonneg (Ne.symm hN0)
    have hP_pos : 0 < P := by linarith
    let fpos : V := ∑ i ∈ s, (wpos i / P) • (i : V)
    let fneg : V := ∑ i ∈ s, (wneg i / N) • (i : V)
    have hfpos_F : fpos ∈ F := by
      refine hF.convex.sum_mem (fun i _ ↦ div_nonneg (le_max_right _ _) hP_pos.le) ?_ fun i _ ↦ i.2
      rw [← Finset.sum_div]
      exact div_self hP_pos.ne'
    have hfneg_F : fneg ∈ F := by
      refine hF.convex.sum_mem (fun i _ ↦ div_nonneg (le_max_right _ _) hN_pos.le) ?_ fun i _ ↦ i.2
      rw [← Finset.sum_div]
      exact div_self hN_pos.ne'
    have hy_split : P • fpos - N • fneg = y := by
      rw [hy_comb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul, ← mul_smul, mul_div_cancel₀ _ hP_pos.ne', mul_div_cancel₀ _ hN_pos.ne',
        ← sub_smul, hdiff i]
    have hseg : fpos ∈ openSegment ℝ y fneg := by
      have hP_eq : 1 + N = P := by linarith
      refine ⟨1 / P, N / P, by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, hP_eq, div_self hP_pos.ne']
      · rw [← hy_split]
        refine (smul_right_inj hP_pos.ne').mp ?_
        rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel hP_pos.ne',
          mul_div_cancel₀ N hP_pos.ne']
        module
    exact hF.isExtreme.left_mem_of_mem_openSegment hyK (hF.subset hfneg_F) hfpos_F hseg

/-- The smallest convex face $F_K(x)$ of `K` containing `x`, defined as the intersection of all
convex faces of `K` containing `x`. -/
def minFace (K : Set V) (x : V) : Set V :=
  ⋂₀ {F : Set V | Set.IsConvexFace K F ∧ x ∈ F}

theorem minFace_def (K : Set V) (x : V) :
    minFace K x = ⋂₀ {F : Set V | Set.IsConvexFace K F ∧ x ∈ F} := by
  rfl

@[simp, grind =]
theorem mem_minFace_iff {K : Set V} {x y : V} :
    y ∈ minFace K x ↔ ∀ F : Set V, Set.IsConvexFace K F → x ∈ F → y ∈ F := by
  simp [minFace]

/-- Every point `x` belongs to `minFace K x`. -/
theorem self_mem_minFace {K : Set V} {x : V} : x ∈ minFace K x :=
  fun _ h ↦ h.2

/-- `minFace K x` is contained in every convex face of `K` containing `x`. -/
theorem minFace_subset_of_isConvexFace {K F : Set V} {x : V}
    (hF : Set.IsConvexFace K F) (hxF : x ∈ F) :
    minFace K x ⊆ F :=
  Set.sInter_subset_of_mem ⟨hF, hxF⟩

/-- For `x` in a convex set `K`, `minFace K x` is contained in `K`. -/
theorem minFace_subset {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    minFace K x ⊆ K :=
  minFace_subset_of_isConvexFace (Set.isConvexFace_self hK) hx

/-- `minFace K x` is always convex. -/
theorem convex_minFace (K : Set V) (x : V) : Convex ℝ (minFace K x) :=
  convex_sInter fun _ hF ↦ hF.1.convex

/-- For `x` in a convex set `K`, `minFace K x` is an extreme subset of `K`. -/
theorem isExtreme_minFace {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    IsExtreme ℝ K (minFace K x) :=
  isExtreme_sInter ⟨K, Set.isConvexFace_self hK, hx⟩ fun _ hF ↦ hF.1.isExtreme

/-- For `x` in a convex set `K`, `minFace K x` is a convex face of `K`. -/
theorem isConvexFace_minFace {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    Set.IsConvexFace K (minFace K x) :=
  Set.isConvexFace_iff.mpr ⟨convex_minFace K x, isExtreme_minFace hK hx⟩

/-- For `x` in a convex set `K`, `minFace K x` equals the slice `K ∩ affineSpan ℝ (minFace K x)`. -/
theorem minFace_eq_inter_affineSpan {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    minFace K x = K ∩ (affineSpan ℝ (minFace K x) : Set V) :=
  isConvexFace_eq_inter_affineSpan (isConvexFace_minFace hK hx)

/-- If `F` is a convex face of a convex set `K` and `x ∈ F`, then `minFace F x = minFace K x`. -/
theorem minFace_eq_of_isConvexFace {K F : Set V} {x : V} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) (hxF : x ∈ F) :
    minFace F x = minFace K x := by
  refine Set.Subset.antisymm ?_ ?_
  · refine minFace_subset_of_isConvexFace ?_ self_mem_minFace
    exact Set.isConvexFace_iff.mpr ⟨convex_minFace K x,
      (isExtreme_minFace hK (hF.subset hxF)).mono hF.subset (minFace_subset_of_isConvexFace hF hxF)⟩
  · exact Set.subset_sInter fun G ⟨hG, hxG⟩ ↦ minFace_subset_of_isConvexFace (hF.trans hG) hxG

/-- For `x` in a convex set `K`, `minFace K x = {x}` if and only if `x` is an extreme point of `K`.
-/
theorem minFace_eq_singleton_iff_mem_extremePoints {K : Set V} {x : V}
    (hK : Convex ℝ K) (hx : x ∈ K) :
    minFace K x = {x} ↔ x ∈ K.extremePoints ℝ := by
  constructor
  · intro h
    rw [← isExtreme_singleton, ← h]
    exact isExtreme_minFace hK hx
  · intro hx_ext
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr self_mem_minFace)
    exact minFace_subset_of_isConvexFace
      (Set.isConvexFace_iff.mpr ⟨convex_singleton x, isExtreme_singleton.mpr hx_ext⟩) rfl

/-- The ray-extension set $S_K(x) = \{y \in K \mid \exists \varepsilon > 0,\;
x + \varepsilon (x - y) \in K\}$. -/
def rayExtSet (K : Set V) (x : V) : Set V :=
  {y ∈ K | ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K}

theorem rayExtSet_def (K : Set V) (x : V) :
    rayExtSet K x = {y ∈ K | ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K} := by
  rfl

@[simp, grind =]
theorem mem_rayExtSet_iff {K : Set V} {x y : V} :
    y ∈ rayExtSet K x ↔ y ∈ K ∧ ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K := by
  rfl

theorem rayExtSet_subset (K : Set V) (x : V) : rayExtSet K x ⊆ K :=
  fun _ h ↦ h.1

theorem self_mem_rayExtSet {K : Set V} {x : V} (hx : x ∈ K) : x ∈ rayExtSet K x :=
  ⟨hx, 1, zero_lt_one, by simp [hx]⟩

/-- Given `y ∈ K` and `x + ε • (x - y) ∈ K` with `0 < ε`, `x` lies in the open segment between `y`
and `x + ε • (x - y)`. -/
private lemma mem_openSegment_rayExt {x y : V} {ε : ℝ} (hε : 0 < ε) :
    x ∈ openSegment ℝ y (x + ε • (x - y)) := by
  have hd : 1 + ε ≠ 0 := by positivity
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  refine (smul_right_inj hd).mp ?_
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ ε hd, mul_one_div_cancel hd]
  module

/-- Every extreme subset `F` of `K` containing `x` contains `rayExtSet K x`. -/
theorem rayExtSet_subset_of_isExtreme {K F : Set V} {x : V}
    (hF : IsExtreme ℝ K F) (hxF : x ∈ F) :
    rayExtSet K x ⊆ F := by
  rintro y ⟨hyK, ε, hε, hy'K⟩
  exact hF.left_mem_of_mem_openSegment hyK hy'K hxF (mem_openSegment_rayExt hε)

/-- Shrinking the positive ray parameter preserves membership of `x + ε • (x - y)` in a convex set
containing `x`. -/
private lemma add_smul_sub_mem_of_le {K : Set V} {x y : V} (hK : Convex ℝ K) (hx : x ∈ K)
    {ε' ε : ℝ} (hε'0 : 0 ≤ ε') (hε_pos : 0 < ε) (hle : ε' ≤ ε)
    (hmem : x + ε • (x - y) ∈ K) :
    x + ε' • (x - y) ∈ K := by
  have ha : 0 ≤ 1 - ε' / ε := sub_nonneg.mpr ((div_le_one hε_pos).mpr hle)
  have hb : 0 ≤ ε' / ε := div_nonneg hε'0 hε_pos.le
  have hconv := hK hx hmem ha hb (sub_add_cancel 1 (ε' / ε))
  have heq : (1 - ε' / ε) • x + (ε' / ε) • (x + ε • (x - y)) = x + ε' • (x - y) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ ε' hε_pos.ne', ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul]
  rwa [heq] at hconv

/-- For any convex set `K`, `rayExtSet K x` is convex. -/
theorem convex_rayExtSet {K : Set V} {x : V} (hK : Convex ℝ K) :
    Convex ℝ (rayExtSet K x) := by
  rintro a ⟨haK, ε₁, hε₁, ha'K⟩ b ⟨hbK, ε₂, hε₂, hb'K⟩ u v hu hv huv
  have hxK : x ∈ K := hK.openSegment_subset haK ha'K (mem_openSegment_rayExt hε₁)
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have ha''K : x + ε • (x - a) ∈ K :=
    add_smul_sub_mem_of_le hK hxK hε.le hε₁ (min_le_left ε₁ ε₂) ha'K
  have hb''K : x + ε • (x - b) ∈ K :=
    add_smul_sub_mem_of_le hK hxK hε.le hε₂ (min_le_right ε₁ ε₂) hb'K
  refine ⟨hK haK hbK hu hv huv, ε, hε, ?_⟩
  have hcomb := hK ha''K hb''K hu hv huv
  have heq : u • (x + ε • (x - a)) + v • (x + ε • (x - b)) = x + ε • (x - (u • a + v • b)) := by
    have hx_uv : (u + v) • x = x := by rw [huv, one_smul]
    calc
      u • (x + ε • (x - a)) + v • (x + ε • (x - b))
          = (u + v) • x + ε • ((u + v) • x - (u • a + v • b)) := by module
      _ = x + ε • (x - (u • a + v • b)) := by rw [hx_uv]
  rwa [heq] at hcomb

/-- For any convex set `K`, `rayExtSet K x` is an extreme subset of `K`. -/
theorem isExtreme_rayExtSet {K : Set V} {x : V} (hK : Convex ℝ K) :
    IsExtreme ℝ K (rayExtSet K x) := by
  refine ⟨rayExtSet_subset K x, ?_⟩
  rintro a haK b hbK y ⟨-, ε, hε, hy'K⟩ ⟨u, v, hu, hv, huv, rfl⟩
  let d : ℝ := 1 + ε * v
  have hd : 0 < d := by positivity
  let εa : ℝ := ε * u / d
  have hεa : 0 < εa := div_pos (mul_pos hε hu) hd
  refine ⟨haK, εa, hεa, ?_⟩
  have hw1 : 0 ≤ 1 / d := by positivity
  have hw2 : 0 ≤ ε * v / d := by positivity
  have hw_sum : 1 / d + ε * v / d = 1 := by
    rw [← add_div, div_self hd.ne']
  have hconv := hK hy'K hbK hw1 hw2 hw_sum
  have heq : (1 / d) • (x + ε • (x - (u • a + v • b))) + (ε * v / d) • b =
      x + εa • (x - a) := by
    have hd_ne : d ≠ 0 := hd.ne'
    refine (smul_right_inj hd_ne).mp ?_
    have hlhs : d • ((1 / d) • (x + ε • (x - (u • a + v • b))) + (ε * v / d) • b) =
        (x + ε • (x - (u • a + v • b))) + (ε * v) • b := by
      rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel hd_ne,
        mul_div_cancel₀ (ε * v) hd_ne, one_smul]
    have hrhs : d • (x + εa • (x - a)) = (1 + ε * v) • x + (ε * u) • (x - a) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ (ε * u) hd_ne]
    rw [hlhs, hrhs]
    have hx_uv : (u + v) • x = x := by rw [huv, one_smul]
    calc
      (x + ε • (x - (u • a + v • b))) + (ε * v) • b
          = x + ε • ((u + v) • x) + ((ε * v) • b - ε • (u • a + v • b)) := by
            rw [hx_uv]; module
      _ = (1 + ε * v) • x + (ε * u) • (x - a) := by module
  rwa [heq] at hconv

/-- For any convex set `K`, `rayExtSet K x` is a convex face of `K`. -/
theorem isConvexFace_rayExtSet {K : Set V} {x : V} (hK : Convex ℝ K) :
    Set.IsConvexFace K (rayExtSet K x) :=
  Set.isConvexFace_iff.mpr ⟨convex_rayExtSet hK, isExtreme_rayExtSet hK⟩

/-- **Alfsen's characterization**: for every `x` in a convex set `K`, the minimal face `minFace K x`
coincides with the ray-extension set `rayExtSet K x`. -/
theorem minFace_eq_rayExtSet {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    minFace K x = rayExtSet K x :=
  Set.Subset.antisymm
    (minFace_subset_of_isConvexFace (isConvexFace_rayExtSet hK) (self_mem_rayExtSet hx))
    (rayExtSet_subset_of_isExtreme (isExtreme_minFace hK hx) self_mem_minFace)

end MinFace

/-! ### D-Internal Points and Minimal Faces -/

section DInternal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Dubins' internal-point condition: `x` is a *D-internal point* of `K` if `x ∈ K` and for every
`y ∈ K` there exists `ε > 0` such that `x + ε • (x - y) ∈ K`. -/
def IsDInternalPoint (K : Set V) (x : V) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K

theorem isDInternalPoint_def {K : Set V} {x : V} :
    IsDInternalPoint K x ↔ x ∈ K ∧ ∀ y ∈ K, ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K :=
  Iff.rfl

@[simp, grind =]
theorem isDInternalPoint_iff {K : Set V} {x : V} :
    IsDInternalPoint K x ↔ x ∈ K ∧ ∀ y ∈ K, ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K :=
  Iff.rfl

theorem IsDInternalPoint.mem {K : Set V} {x : V} (h : IsDInternalPoint K x) : x ∈ K :=
  h.1

theorem IsDInternalPoint.exists_pos_add_smul_mem {K : Set V} {x : V}
    (h : IsDInternalPoint K x) {y : V} (hy : y ∈ K) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ K :=
  h.2 y hy

theorem isDInternalPoint_iff_mem_and_subset_rayExtSet {K : Set V} {x : V} :
    IsDInternalPoint K x ↔ x ∈ K ∧ K ⊆ rayExtSet K x :=
  ⟨fun h ↦ ⟨h.1, fun y hy ↦ ⟨hy, h.2 y hy⟩⟩, fun h ↦ ⟨h.1, fun _ hy ↦ (h.2 hy).2⟩⟩

/-- Every point `x` of a convex set `K` is a D-internal point of its minimal face `minFace K x`. -/
theorem isDInternalPoint_minFace {K : Set V} {x : V} (hK : Convex ℝ K) (hx : x ∈ K) :
    IsDInternalPoint (minFace K x) x := by
  refine ⟨self_mem_minFace, fun y hy ↦ ?_⟩
  have hy_ray : y ∈ rayExtSet K x := minFace_eq_rayExtSet hK hx ▸ hy
  obtain ⟨hyK, ε, hε, hy'K⟩ := hy_ray
  refine ⟨ε, hε, ?_⟩
  exact (isExtreme_minFace hK hx).right_mem_of_mem_openSegment hyK hy'K self_mem_minFace
    (mem_openSegment_rayExt hε)

end DInternal

/-! ### Injectivity Criterion for Extreme Points Under Affine Constraints -/

section InjectivityCriterion

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Injectivity criterion (necessity)**: if `x` is an extreme point of `constraintSet K α C`, then
`α` is injective on the minimal face `minFace K x`. -/
theorem injOn_minFace_of_mem_extremePoints_constraintSet {K : Set V} {C : Set W} {α : V → W}
    {x : V} (hα : IsAffineOn K α) (hx : x ∈ (constraintSet K α C).extremePoints ℝ) :
    Set.InjOn α (minFace K x) := by
  intro y hy y' hy' hαyy'
  by_contra hne
  have hxK : x ∈ K := hx.1.1
  have hαxC : α x ∈ C := hx.1.2
  have hF_face : Set.IsConvexFace K (minFace K x) := isConvexFace_minFace hα.convex hxK
  have hx_int : IsDInternalPoint (minFace K x) x := isDInternalPoint_minFace hα.convex hxK
  obtain ⟨ε, hε, hzF⟩ := hx_int.exists_pos_add_smul_mem hy
  let z : V := x + ε • (x - y)
  have hzK : z ∈ K := hF_face.subset hzF
  have hyK : y ∈ K := hF_face.subset hy
  have hy'K : y' ∈ K := hF_face.subset hy'
  let a : ℝ := 1 / (1 + ε)
  let b : ℝ := ε / (1 + ε)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp
  let x' : V := a • z + b • y'
  have hx'F : x' ∈ minFace K x := hF_face.convex hzF hy' ha.le hb.le hab
  have hx'K : x' ∈ K := hF_face.subset hx'F
  have hx_comb : x = a • z + b • y := by
    have hd : 1 + ε ≠ 0 := by positivity
    refine (smul_right_inj hd).mp ?_
    change (1 + ε) • x = (1 + ε) • ((1 / (1 + ε)) • (x + ε • (x - y)) + (ε / (1 + ε)) • y)
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel hd, mul_div_cancel₀ ε hd]
    module
  have hx'_eq : x' = x + b • (y' - y) := by
    change a • z + b • y' = x + b • (y' - y)
    rw [hx_comb]
    module
  have hx'_ne : x' ≠ x := by
    intro h_eq
    have hsub : b • (y' - y) = 0 := by
      have h0 : x + b • (y' - y) = x + 0 := by rw [← hx'_eq, h_eq, add_zero]
      exact add_left_cancel h0
    rcases smul_eq_zero.mp hsub with hb0 | hy0
    · exact hb.ne' hb0
    · exact hne (sub_eq_zero.mp hy0).symm
  have hαx' : α x' = α x := by
    calc
      α x' = a • α z + b • α y' := hα.map_add_smul hzK hy'K ha.le hb.le hab
      _ = a • α z + b • α y := by rw [hαyy']
      _ = α (a • z + b • y) := (hα.map_add_smul hzK hyK ha.le hb.le hab).symm
      _ = α x := by rw [← hx_comb]
  obtain ⟨ε', hε', hx''F⟩ := hx_int.exists_pos_add_smul_mem hx'F
  let x'' : V := x + ε' • (x - x')
  have hx''K : x'' ∈ K := hF_face.subset hx''F
  let a' : ℝ := ε' / (1 + ε')
  let b' : ℝ := 1 / (1 + ε')
  have ha' : 0 < a' := by positivity
  have hb' : 0 < b' := by positivity
  have hab' : a' + b' = 1 := by dsimp only [a', b']; field_simp; ring
  have hx_seg_eq : a' • x' + b' • x'' = x := by
    have hd' : 1 + ε' ≠ 0 := by positivity
    refine (smul_right_inj hd').mp ?_
    change (1 + ε') • ((ε' / (1 + ε')) • x' + (1 / (1 + ε')) • (x + ε' • (x - x'))) =
      (1 + ε') • x
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ ε' hd', mul_one_div_cancel hd']
    module
  have hαx'' : α x'' = α x := by
    have hmap := hα.map_add_smul hx'K hx''K ha'.le hb'.le hab'
    rw [hx_seg_eq, hαx'] at hmap
    have hsub : b' • (α x'' - α x) = 0 := by
      have h1 : a' • α x + b' • α x'' - (a' + b') • α x = 0 := by
        rw [hab', one_smul, ← hmap, sub_self]
      have h2 : a' • α x + b' • α x'' - (a' + b') • α x = b' • (α x'' - α x) := by module
      rwa [h2] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb'.ne')
  have hx'H : x' ∈ constraintSet K α C := ⟨hx'K, hαx' ▸ hαxC⟩
  have hx''H : x'' ∈ constraintSet K α C := ⟨hx''K, hαx'' ▸ hαxC⟩
  have hx_open : x ∈ openSegment ℝ x' x'' := ⟨a', b', ha', hb', hab', hx_seg_eq⟩
  exact hx'_ne (hx.2 hx'H hx''H hx_open)

omit [AddCommGroup W] [Module ℝ W] in
/-- **Injectivity criterion (sufficiency)**: if `C` is a singleton, `x ∈ constraintSet K α C`, and
`α` is injective on `minFace K x`, then `x` is an extreme point of `constraintSet K α C`. -/
theorem mem_extremePoints_constraintSet_of_injOn_minFace {K : Set V} {C : Set W} {α : V → W}
    {x : V} (hK : Convex ℝ K) (hC : ∃ c : W, C = {c}) (hx : x ∈ constraintSet K α C)
    (hinj : Set.InjOn α (minFace K x)) :
    x ∈ (constraintSet K α C).extremePoints ℝ := by
  obtain ⟨c, rfl⟩ := hC
  refine ⟨hx, fun x' hx' x'' hx'' hseg ↦ ?_⟩
  have hx'F : x' ∈ minFace K x :=
    (isExtreme_minFace hK hx.1).left_mem_of_mem_openSegment hx'.1 hx''.1 self_mem_minFace hseg
  have hα_eq : α x' = α x := by
    rw [Set.mem_singleton_iff.mp hx'.2, Set.mem_singleton_iff.mp hx.2]
  exact hinj hx'F self_mem_minFace hα_eq

/-- **Injectivity criterion (equivalence for singleton targets)**: when `C` is a singleton and `α`
is affine on `K`, a feasible point `x ∈ constraintSet K α C` is extreme in `constraintSet K α C` if
and only if `α` is injective on `minFace K x`. -/
theorem mem_extremePoints_constraintSet_iff_injOn_minFace {K : Set V} {C : Set W} {α : V → W}
    {x : V} (hα : IsAffineOn K α) (hC : ∃ c : W, C = {c}) (hx : x ∈ constraintSet K α C) :
    x ∈ (constraintSet K α C).extremePoints ℝ ↔ Set.InjOn α (minFace K x) :=
  ⟨injOn_minFace_of_mem_extremePoints_constraintSet hα,
    mem_extremePoints_constraintSet_of_injOn_minFace hα.convex hC hx⟩

omit [AddCommGroup W] [Module ℝ W] in
/-- Specialization of `mem_extremePoints_constraintSet_of_injOn_minFace` to `{c}`. -/
theorem mem_extremePoints_constraintSet_singleton_of_injOn_minFace {K : Set V} {α : V → W}
    {c : W} {x : V} (hK : Convex ℝ K) (hx : x ∈ constraintSet K α {c})
    (hinj : Set.InjOn α (minFace K x)) :
    x ∈ (constraintSet K α {c}).extremePoints ℝ :=
  mem_extremePoints_constraintSet_of_injOn_minFace hK ⟨c, rfl⟩ hx hinj

/-- Specialization of `mem_extremePoints_constraintSet_iff_injOn_minFace` to `{c}`. -/
theorem mem_extremePoints_constraintSet_singleton_iff_injOn_minFace {K : Set V} {α : V → W}
    {c : W} {x : V} (hα : IsAffineOn K α) (hx : x ∈ constraintSet K α {c}) :
    x ∈ (constraintSet K α {c}).extremePoints ℝ ↔ Set.InjOn α (minFace K x) :=
  mem_extremePoints_constraintSet_iff_injOn_minFace hα ⟨c, rfl⟩ hx

end InjectivityCriterion

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- On the unit square `K = [0, 1] × [0, 1] ⊆ ℝ × ℝ` constrained by `Prod.fst x = 0`, the corner
`(0, 0)` is an extreme point of the constraint set whereas the edge midpoint `(0, 1 / 2)` is not
because `Prod.fst` fails to be injective on `minFace K (0, 1 / 2)`. -/
theorem unitSquare_fst_constraintSet_witness :
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    ((0 : ℝ), (0 : ℝ)) ∈ (constraintSet K Prod.fst {(0 : ℝ)}).extremePoints ℝ ∧
      ((0 : ℝ), (1 / 2 : ℝ)) ∈ constraintSet K Prod.fst {(0 : ℝ)} ∧
      ¬ Set.InjOn Prod.fst (minFace K ((0 : ℝ), (1 / 2 : ℝ))) ∧
      ((0 : ℝ), (1 / 2 : ℝ)) ∉ (constraintSet K Prod.fst {(0 : ℝ)}).extremePoints ℝ := by
  intro K
  have hK : Convex ℝ K := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hα : IsAffineOn K Prod.fst :=
    isAffineOn_of_linearMap hK (LinearMap.fst ℝ ℝ ℝ)
  have h0_ext : (0 : ℝ) ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hsum⟩ ↦ ?_⟩
    change a * x₁ + b * x₂ = 0 at hsum
    have hax : a * x₁ = 0 := by nlinarith [hx₁.1, hx₂.1]
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  have h00_extK : ((0 : ℝ), (0 : ℝ)) ∈ K.extremePoints ℝ := by
    rw [extremePoints_prod]
    exact ⟨h0_ext, h0_ext⟩
  have h00_H : ((0 : ℝ), (0 : ℝ)) ∈ constraintSet K Prod.fst {(0 : ℝ)} := by
    simp [K]
  have h00_min : minFace K ((0 : ℝ), (0 : ℝ)) = {((0 : ℝ), (0 : ℝ))} :=
    (minFace_eq_singleton_iff_mem_extremePoints hK h00_extK.1).mpr h00_extK
  have h00_extH : ((0 : ℝ), (0 : ℝ)) ∈ (constraintSet K Prod.fst {(0 : ℝ)}).extremePoints ℝ := by
    refine mem_extremePoints_constraintSet_singleton_of_injOn_minFace hK h00_H ?_
    rw [h00_min]
    exact Set.injOn_singleton Prod.fst _
  have hmid_H : ((0 : ℝ), (1 / 2 : ℝ)) ∈ constraintSet K Prod.fst {(0 : ℝ)} := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, rfl⟩
  have hnot_inj : ¬ Set.InjOn Prod.fst (minFace K ((0 : ℝ), (1 / 2 : ℝ))) := by
    intro hinj
    have hseg : ((0 : ℝ), (1 / 2 : ℝ)) ∈ openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    have h00_K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h01_K : ((0 : ℝ), (1 : ℝ)) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    have hface := isExtreme_minFace hK hmid_H.1
    have h00_F := hface.left_mem_of_mem_openSegment h00_K h01_K self_mem_minFace hseg
    have h01_F := hface.right_mem_of_mem_openSegment h00_K h01_K self_mem_minFace hseg
    have heq : ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := hinj h00_F h01_F rfl
    have h01 : (0 : ℝ) = 1 := congrArg Prod.snd heq
    norm_num at h01
  refine ⟨h00_extH, hmid_H, hnot_inj, fun hext ↦ ?_⟩
  exact hnot_inj (injOn_minFace_of_mem_extremePoints_constraintSet hα hext)

/-- Sharpness of the singleton hypothesis in `mem_extremePoints_constraintSet_of_injOn_minFace`: on
`K = C = [0, 1]` with `α = id`, `id` is injective on `minFace K (1 / 2)` yet `1 / 2` is not an
extreme point of `constraintSet K id C`. -/
theorem not_mem_extremePoints_constraintSet_nonSingleton_witness :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    (1 / 2 : ℝ) ∈ constraintSet K id K ∧
      Set.InjOn id (minFace K (1 / 2 : ℝ)) ∧
      (1 / 2 : ℝ) ∉ (constraintSet K id K).extremePoints ℝ := by
  intro K
  have hmid : (1 / 2 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨hmid, hmid⟩, Function.injective_id.injOn, fun hext ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ constraintSet K id K := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 : (1 : ℝ) ∈ constraintSet K id K := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hseg : (1 / 2 : ℝ) ∈ openSegment ℝ (0 : ℝ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have heq : (0 : ℝ) = 1 / 2 := hext.2 h0 h1 hseg
  norm_num at heq

end Witnesses

end Papers.arxiv_2606_21391

end
