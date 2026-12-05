module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Csirmaz, "On the Supremum of
   Singleton Ratios in Submodular Functions", arXiv:2604.23634,
   https://arxiv.org/abs/2604.23634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.PolymatroidCone

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Definitions, Extremal-Ray Reduction, and Maximal Reduced Decomposition

This module formalizes the core definitions and structural preliminaries from
László Csirmaz, *"On the Supremum of Singleton Ratios in Submodular Functions"*
(`sdsf.tex`, `arXiv:2604.23634`):

* **Base polytope bounding box**: `baseBoundingBox` and the inclusion
  `basePolyhedron_subset_baseBoundingBox`.
* **Singleton ratio `C_{f,a}`**: `singletonRatio`, supremum characterizations, positive-scaling
  invariance (`singletonRatio_const_mul`), and transport under ground-set equivalences
  (`singletonRatio_comp_equiv`).
* **Independence of `a` and `a`-reduction**: `IndepOf`, characterizations `indepOf_iff_all` and
  `indepOf_iff_singleton_eq_zero`, closure rules, `IsReduced`, extremal-ray generators being
  `a`-reduced (`isReduced_of_isExtremalRayGen`), and the singleton indicator `singletonIndicator`.
* **Extremal-ray reduction**: every `a`-reduced polymatroid is bounded in singleton ratio by an
  extremal ray generator (`exists_extremalRayGen_singletonRatio_ge`).
* **Supremum `lambdaRatio`**: `lambdaRatioSet`, `lambdaRatio`, boundedness
  (`bddAbove_lambdaRatioSet`), ground-set invariance (`lambdaRatio_eq_sSup_of_card_eq`),
  `1 ≤ lambdaRatio n`, and monotonicity `lambdaRatio_mono`.
* **Maximal `a`-reduced decomposition**: existence of `f = g + h` with `g` being `a`-reduced and
  `h` independent of `a` (`exists_isReduced_decomp`), proved via compactness of bounded polymatroid
  decompositions.

## Source correspondence

From `sdsf.tex`:
* Eq. at `sdsf.tex:227`: `baseBoundingBox`, `basePolyhedron_subset_baseBoundingBox`.
* Eq. at `sdsf.tex:242`: `singletonRatio`.
* Definition 1 (`sdsf.tex:249-256`, `258-259`): `IndepOf`, `indepOf_iff_singleton_eq_zero`,
  `IsReduced`, `isReduced_of_isExtremalRayGen`.
* Extremal-ray reduction (`sdsf.tex:285-308`): `exists_extremalRayGen_singletonRatio_ge`.
* Definition 2 (`sdsf.tex:264-271`): `lambdaRatioSet`, `lambdaRatio`,
  `lambdaRatio_eq_sSup_of_card_eq`, `one_le_lambdaRatio`, `lambdaRatio_mono`.
* Lemma 2 (`sdsf.tex:334-342`): `exists_isReduced_decomp`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_23634

open PaperLib.Optimization.Combinatorial

/-! ### 1. Base polytope bounding box -/

section BoundingBox

variable {N : Type*}

/-- The coordinate bounding box `{x : N → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ f {i}}` surrounding the
base polyhedron of a polymatroid rank function `f`. -/
def baseBoundingBox (f : Finset N → ℝ) : Set (N → ℝ) :=
  {x | ∀ i : N, 0 ≤ x i ∧ x i ≤ f {i}}

/-- Definitional formula for `baseBoundingBox`. -/
theorem baseBoundingBox_def (f : Finset N → ℝ) :
    baseBoundingBox f = {x | ∀ i : N, 0 ≤ x i ∧ x i ≤ f {i}} := by
  simp only [baseBoundingBox]

/-- Membership characterization for `baseBoundingBox`. -/
@[simp, grind =] theorem mem_baseBoundingBox_iff {f : Finset N → ℝ} {x : N → ℝ} :
    x ∈ baseBoundingBox f ↔ ∀ i : N, 0 ≤ x i ∧ x i ≤ f {i} := by
  simp only [baseBoundingBox, Set.mem_ofPred_eq]

/-- Every point of the base polyhedron of a polymatroid rank function lies in its coordinate
bounding box `baseBoundingBox f`. -/
theorem basePolyhedron_subset_baseBoundingBox [Fintype N] [DecidableEq N]
    {f : Finset N → ℝ} (hf : IsPolymatroidFn f) :
    basePolyhedron f ⊆ baseBoundingBox f := by
  intro x hx
  have hxP := hf.basePolyhedron_subset_polymatroid hx
  rw [mem_polymatroid_iff] at hxP
  intro i
  exact ⟨hxP.1 i, apply_le_singleton_of_mem_extendedPolymatroid hxP.2 i⟩

end BoundingBox

/-! ### 2. Singleton ratio -/

section SingletonRatio

variable {N M : Type*}

/-- The singleton ratio `max_{b ∈ N} f {b} / f {a}` of a set function `f : Finset N → ℝ`
relative to `a : N`. -/
noncomputable def singletonRatio [Fintype N] (f : Finset N → ℝ) (a : N) : ℝ :=
  Finset.univ.sup' ⟨a, Finset.mem_univ a⟩ (fun b ↦ f {b} / f {a})

/-- Definitional formula for `singletonRatio`. -/
theorem singletonRatio_def [Fintype N] (f : Finset N → ℝ) (a : N) :
    singletonRatio f a = Finset.univ.sup' ⟨a, Finset.mem_univ a⟩ (fun b ↦ f {b} / f {a}) := by
  simp only [singletonRatio]

/-- Every individual singleton ratio `f {b} / f {a}` is bounded above by `singletonRatio f a`. -/
theorem div_le_singletonRatio [Fintype N] (f : Finset N → ℝ) (a b : N) :
    f {b} / f {a} ≤ singletonRatio f a :=
  Finset.le_sup' (fun x ↦ f {x} / f {a}) (Finset.mem_univ b)

/-- Characterization of upper bounds on `singletonRatio f a`. -/
theorem singletonRatio_le_iff [Fintype N] {f : Finset N → ℝ} {a : N} {r : ℝ} :
    singletonRatio f a ≤ r ↔ ∀ b : N, f {b} / f {a} ≤ r := by
  refine ⟨fun h b ↦ (div_le_singletonRatio f a b).trans h, fun h ↦ ?_⟩
  rw [singletonRatio_def]
  exact Finset.sup'_le _ _ fun b _ ↦ h b

/-- Whenever `0 < f {a}`, the singleton ratio `singletonRatio f a` is at least `1`. -/
theorem one_le_singletonRatio [Fintype N] {f : Finset N → ℝ} {a : N} (ha : 0 < f {a}) :
    1 ≤ singletonRatio f a := by
  have h := div_le_singletonRatio f a a
  rwa [div_self ha.ne'] at h

/-- Positive scalar multiplication leaves `singletonRatio` invariant. -/
theorem singletonRatio_const_mul [Fintype N] {c : ℝ} (hc : 0 < c)
    (f : Finset N → ℝ) (a : N) :
    singletonRatio (fun S ↦ c * f S) a = singletonRatio f a := by
  simp only [singletonRatio_def, mul_div_mul_left _ _ hc.ne']

/-- Pulling back a set function along an equivalence `e : N ≃ M` preserves `singletonRatio`. -/
theorem singletonRatio_comp_equiv [Fintype N] [Fintype M] (e : N ≃ M)
    (f : Finset M → ℝ) (a : N) :
    singletonRatio (fun S ↦ f (S.map e.toEmbedding)) a = singletonRatio f (e a) := by
  rw [singletonRatio_def, singletonRatio_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    simpa only [Finset.map_singleton, Equiv.coe_toEmbedding] using
      Finset.le_sup' (fun y ↦ f {y} / f {e a}) (Finset.mem_univ (e b))
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    have h := Finset.le_sup'
      (fun b ↦ f (Finset.map e.toEmbedding {b}) / f (Finset.map e.toEmbedding {a}))
      (Finset.mem_univ (e.symm y))
    simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using h

end SingletonRatio

/-! ### 3. Independence of `a` and `a`-reduction -/

section Helpers

private lemma isPolymatroidFn_const_mul {N : Type*} [DecidableEq N] {f : Finset N → ℝ}
    (hf : IsPolymatroidFn f) {c : ℝ} (hc : 0 ≤ c) :
    IsPolymatroidFn (fun S ↦ c * f S) := by
  simpa only [smul_eq_mul] using hf.smul hc

private lemma isPolymatroidFn_sum {N ι : Type*} [DecidableEq N] (s : Finset ι)
    {f : ι → Finset N → ℝ} (hf : ∀ i ∈ s, IsPolymatroidFn (f i)) :
    IsPolymatroidFn (fun S ↦ ∑ i ∈ s, f i S) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl, fun _ _ _ ↦ le_rfl, (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ le_rfl⟩
  | @insert i s hi ih =>
    have hfi : IsPolymatroidFn (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : IsPolymatroidFn (fun S ↦ ∑ j ∈ s, f j S) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hfi.add hfs

private lemma isPolymatroidFn_comp_equiv {N M : Type*} [DecidableEq N] [DecidableEq M]
    {f : Finset M → ℝ} (hf : IsPolymatroidFn f) (e : N ≃ M) :
    IsPolymatroidFn (fun S : Finset N ↦ f (S.map e.toEmbedding)) := by
  refine ⟨by simp [hf.map_empty], fun S T hST ↦ hf.monotone (Finset.map_subset_map.mpr hST), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro S T
  change f ((S ∪ T).map e.toEmbedding) + f ((S ∩ T).map e.toEmbedding) ≤
    f (S.map e.toEmbedding) + f (T.map e.toEmbedding)
  rw [Finset.map_union, Finset.map_inter]
  exact hf.submodular.apply (S.map e.toEmbedding) (T.map e.toEmbedding)

private lemma finset_map_equiv_symm {N M : Type*} (e : N ≃ M) (S : Finset N) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
    Equiv.symm_apply_apply, exists_eq_right]

end Helpers

section IndepAndReduced

variable {N M : Type*}

/-- A set function `h : Finset N → ℝ` is independent of `a : N` if `h (insert a A) = h A`
for every subset `A : Finset N` not containing `a`. -/
def IndepOf [DecidableEq N] (h : Finset N → ℝ) (a : N) : Prop :=
  ∀ A : Finset N, a ∉ A → h (insert a A) = h A

/-- Definitional formula for `IndepOf`. -/
theorem indepOf_def [DecidableEq N] (h : Finset N → ℝ) (a : N) :
    IndepOf h a = (∀ A : Finset N, a ∉ A → h (insert a A) = h A) := by
  simp only [IndepOf]

/-- Characterization of `IndepOf`. -/
@[simp, grind =] theorem indepOf_iff [DecidableEq N] {h : Finset N → ℝ} {a : N} :
    IndepOf h a ↔ ∀ A : Finset N, a ∉ A → h (insert a A) = h A := by
  simp only [IndepOf]

/-- Independence of `a` is equivalent to `h (insert a A) = h A` for all `A : Finset N`. -/
theorem indepOf_iff_all [DecidableEq N] {h : Finset N → ℝ} {a : N} :
    IndepOf h a ↔ ∀ A : Finset N, h (insert a A) = h A := by
  refine ⟨fun hh A ↦ ?_, fun hh A _ ↦ hh A⟩
  by_cases ha : a ∈ A
  · rw [Finset.insert_eq_of_mem ha]
  · exact hh A ha

/-- For a polymatroid rank function `h`, independence of `a` is equivalent to `h {a} = 0`. -/
theorem indepOf_iff_singleton_eq_zero [DecidableEq N] {h : Finset N → ℝ}
    (hh : IsPolymatroidFn h) {a : N} :
    IndepOf h a ↔ h {a} = 0 := by
  refine ⟨fun h_ind ↦ ?_, fun ha0 A _ ↦ ?_⟩
  · have h1 := h_ind ∅ (Finset.notMem_empty a)
    change h {a} = h ∅ at h1
    rwa [hh.map_empty] at h1
  · have hle : h (insert a A) ≤ h A := by
      rw [← Finset.singleton_union]
      exact (hh.union_le_add {a} A).trans (by rw [ha0, zero_add])
    exact le_antisymm hle (hh.monotone (Finset.subset_insert a A))

/-- The zero set function is independent of every element `a`. -/
theorem IndepOf.zero [DecidableEq N] (a : N) : IndepOf (0 : Finset N → ℝ) a :=
  fun _ _ ↦ rfl

/-- Pointwise sums preserve independence of `a`. -/
theorem IndepOf.add [DecidableEq N] {h₁ h₂ : Finset N → ℝ} {a : N}
    (hh₁ : IndepOf h₁ a) (hh₂ : IndepOf h₂ a) :
    IndepOf (fun S ↦ h₁ S + h₂ S) a :=
  fun A ha ↦ by dsimp only; rw [hh₁ A ha, hh₂ A ha]

/-- Scalar multiples preserve independence of `a`. -/
theorem IndepOf.const_mul [DecidableEq N] {h : Finset N → ℝ} {a : N}
    (hh : IndepOf h a) (c : ℝ) :
    IndepOf (fun S ↦ c * h S) a :=
  fun A ha ↦ by dsimp only; rw [hh A ha]

/-- Finite sums preserve independence of `a`. -/
theorem IndepOf.sum [DecidableEq N] {ι : Type*} (s : Finset ι)
    {h : ι → Finset N → ℝ} {a : N} (hh : ∀ i ∈ s, IndepOf (h i) a) :
    IndepOf (fun S ↦ ∑ i ∈ s, h i S) a :=
  fun A ha ↦ Finset.sum_congr rfl fun i hi ↦ hh i hi A ha

/-- Transport along a ground-set equivalence `e : N ≃ M` preserves `IndepOf`. -/
theorem IndepOf.comp_equiv [DecidableEq N] [DecidableEq M] {h : Finset M → ℝ} {b : M}
    (hh : IndepOf h b) (e : N ≃ M) :
    IndepOf (fun S ↦ h (S.map e.toEmbedding)) (e.symm b) := by
  intro A ha
  have hb : b ∉ A.map e.toEmbedding := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨x, hxA, hxb⟩ := hmem
    rw [Equiv.coe_toEmbedding] at hxb
    apply ha
    rw [← hxb, e.symm_apply_apply]
    exact hxA
  dsimp only
  rw [Finset.map_insert, Equiv.coe_toEmbedding, e.apply_symm_apply]
  exact hh (A.map e.toEmbedding) hb

/-- A polymatroid rank function `f : Finset N → ℝ` is `a`-reduced if in any decomposition
`f = g + h` into polymatroid rank functions where `h` is independent of `a`, `h` vanishes
identically. -/
def IsReduced [DecidableEq N] (f : Finset N → ℝ) (a : N) : Prop :=
  IsPolymatroidFn f ∧
    ∀ g h : Finset N → ℝ, IsPolymatroidFn g → IsPolymatroidFn h →
      IndepOf h a → (∀ S, f S = g S + h S) → ∀ S, h S = 0

/-- Definitional formula for `IsReduced`. -/
theorem isReduced_def [DecidableEq N] (f : Finset N → ℝ) (a : N) :
    IsReduced f a =
      (IsPolymatroidFn f ∧
        ∀ g h : Finset N → ℝ, IsPolymatroidFn g → IsPolymatroidFn h →
          IndepOf h a → (∀ S, f S = g S + h S) → ∀ S, h S = 0) := by
  simp only [IsReduced]

/-- Characterization of `IsReduced`. -/
@[simp, grind =] theorem isReduced_iff [DecidableEq N] {f : Finset N → ℝ} {a : N} :
    IsReduced f a ↔
      IsPolymatroidFn f ∧
        ∀ g h : Finset N → ℝ, IsPolymatroidFn g → IsPolymatroidFn h →
          IndepOf h a → (∀ S, f S = g S + h S) → ∀ S, h S = 0 := by
  simp only [IsReduced]

/-- An `a`-reduced function is a polymatroid rank function. -/
theorem IsReduced.isPolymatroidFn [DecidableEq N] {f : Finset N → ℝ} {a : N}
    (hf : IsReduced f a) : IsPolymatroidFn f :=
  hf.1

/-- Nonnegative scalar multiplication preserves `IsReduced`. -/
theorem IsReduced.const_mul [DecidableEq N] {f : Finset N → ℝ} {a : N}
    (hf : IsReduced f a) {c : ℝ} (hc : 0 ≤ c) :
    IsReduced (fun S ↦ c * f S) a := by
  refine ⟨isPolymatroidFn_const_mul hf.isPolymatroidFn hc, fun g h hg hh h_ind hsum S ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hgh : g S + h S = 0 := by simpa using (hsum S).symm
    have hg0 : 0 ≤ g S := hg.nonneg S
    have hh0 : 0 ≤ h S := hh.nonneg S
    linarith
  · have hc_inv : 0 ≤ c⁻¹ := (inv_pos.mpr hc_pos).le
    have h0 := hf.2 (fun T ↦ c⁻¹ * g T) (fun T ↦ c⁻¹ * h T)
      (isPolymatroidFn_const_mul hg hc_inv) (isPolymatroidFn_const_mul hh hc_inv)
      (h_ind.const_mul c⁻¹) (fun T ↦ by rw [← mul_add, ← hsum T, inv_mul_cancel_left₀ hc_pos.ne'])
      S
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hc_pos.ne')

/-- Transport along a ground-set equivalence `e : N ≃ M` preserves `IsReduced`. -/
theorem IsReduced.comp_equiv [DecidableEq N] [DecidableEq M] {f : Finset M → ℝ} {b : M}
    (hf : IsReduced f b) (e : N ≃ M) :
    IsReduced (fun S ↦ f (S.map e.toEmbedding)) (e.symm b) := by
  refine ⟨isPolymatroidFn_comp_equiv hf.isPolymatroidFn e, fun g h hg hh h_ind hsum S ↦ ?_⟩
  let g' : Finset M → ℝ := fun T ↦ g (T.map e.symm.toEmbedding)
  let h' : Finset M → ℝ := fun T ↦ h (T.map e.symm.toEmbedding)
  have hg' : IsPolymatroidFn g' := isPolymatroidFn_comp_equiv hg e.symm
  have hh' : IsPolymatroidFn h' := isPolymatroidFn_comp_equiv hh e.symm
  have h_ind' : IndepOf h' b := by
    simpa only [Equiv.symm_symm, Equiv.apply_symm_apply] using h_ind.comp_equiv e.symm
  have hsum' : ∀ T : Finset M, f T = g' T + h' T := fun T ↦ by
    have hT := hsum (T.map e.symm.toEmbedding)
    have hinv : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
      ext x
      simp
    dsimp only at hT
    rwa [hinv] at hT
  have hzero' := hf.2 g' h' hg' hh' h_ind' hsum' (S.map e.toEmbedding)
  simpa only [h', finset_map_equiv_symm] using hzero'

/-- Any extremal ray generator `e` of `polymatroidCone N` with `0 < e {a}` is `a`-reduced. -/
theorem isReduced_of_isExtremalRayGen [Fintype N] [DecidableEq N] {e : Finset N → ℝ}
    (he : (polymatroidCone N).IsExtremalRayGen e) {a : N} (ha : 0 < e {a}) :
    IsReduced e a := by
  refine ⟨mem_polymatroidCone_iff.mp he.mem, fun g h hg hh h_ind hsum ↦ ?_⟩
  have hg_cone : g ∈ polymatroidCone N := mem_polymatroidCone_iff.mpr hg
  have hh_cone : h ∈ polymatroidCone N := mem_polymatroidCone_iff.mpr hh
  have hadd_mem : g + h ∈ (ℝ ∙₊ e) := by
    have h_eq : g + h = e := funext fun S ↦ (hsum S).symm
    rw [h_eq]
    exact PointedCone.subset_hull (Set.mem_singleton e)
  have hh_ray : h ∈ (ℝ ∙₊ e) :=
    ((PointedCone.isExtremalRayGen_iff_forall_add_mem he.mem he.ne_zero).mp he
      hg_cone hh_cone hadd_mem).2
  obtain ⟨r, _, hr⟩ := PointedCone.mem_hull_singleton.mp hh_ray
  have ha_h : h {a} = 0 := (indepOf_iff_singleton_eq_zero hh).mp h_ind
  have hr_eq : r * e {a} = 0 := by
    have := congrFun hr {a}
    simpa only [Pi.smul_apply, smul_eq_mul, ha_h] using this
  have hr0 : r = 0 := (mul_eq_zero.mp hr_eq).resolve_right ha.ne'
  intro S
  rw [← hr, hr0, zero_smul, Pi.zero_apply]

/-- Indicator set function `S ↦ if a ∈ S then 1 else 0` associated with a singleton `a : N`. -/
def singletonIndicator [DecidableEq N] (a : N) (S : Finset N) : ℝ :=
  if a ∈ S then 1 else 0

/-- Definitional formula for `singletonIndicator`. -/
theorem singletonIndicator_def [DecidableEq N] (a : N) :
    singletonIndicator a = fun S : Finset N ↦ if a ∈ S then 1 else 0 := by
  funext S
  simp only [singletonIndicator]

/-- Pointwise evaluation formula for `singletonIndicator`. -/
@[simp, grind =] theorem singletonIndicator_apply [DecidableEq N] (a : N) (S : Finset N) :
    singletonIndicator a S = if a ∈ S then 1 else 0 := by
  simp only [singletonIndicator]

/-- `singletonIndicator a` is a polymatroid rank function. -/
theorem isPolymatroidFn_singletonIndicator [DecidableEq N] (a : N) :
    IsPolymatroidFn (singletonIndicator a) := by
  refine ⟨by simp, fun S T hST ↦ ?_, ?_⟩
  · simp only [singletonIndicator_apply]
    split_ifs with haS haT
    · exact le_rfl
    · exact absurd (hST haS) haT
    · norm_num
    · exact le_rfl
  · rw [TauCeti.isSubmodular_def]
    intro S T
    simp only [singletonIndicator_apply, Finset.mem_union, Finset.mem_inter]
    by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;> simp [haS, haT]

/-- `singletonIndicator a` is `a`-reduced. -/
theorem isReduced_singletonIndicator [DecidableEq N] (a : N) :
    IsReduced (singletonIndicator a) a := by
  refine ⟨isPolymatroidFn_singletonIndicator a, fun g h hg hh h_ind hsum S ↦ ?_⟩
  have hnot : ∀ T : Finset N, a ∉ T → h T = 0 := fun T haT ↦ by
    have h0 : g T + h T = 0 := by simpa [haT] using (hsum T).symm
    linarith [hg.nonneg T, hh.nonneg T]
  by_cases haS : a ∈ S
  · have h_ins : insert a (S.erase a) = S := Finset.insert_erase haS
    rw [← h_ins, h_ind (S.erase a) (Finset.notMem_erase a S)]
    exact hnot (S.erase a) (Finset.notMem_erase a S)
  · exact hnot S haS

/-- The singleton ratio of `singletonIndicator a` at `a` equals `1`. -/
theorem singletonRatio_singletonIndicator [Fintype N] [DecidableEq N] (a : N) :
    singletonRatio (singletonIndicator a) a = 1 := by
  refine le_antisymm ?_ (one_le_singletonRatio (by simp))
  rw [singletonRatio_le_iff]
  intro b
  simp only [singletonIndicator_apply, Finset.mem_singleton, ↓reduceIte, div_one]
  split_ifs <;> norm_num

end IndepAndReduced

/-! ### 4. Extremal-ray reduction for singleton ratios -/

section ExtremalRayReduction

/-- If `s` is a finite set of extremal ray generators spanning `polymatroidCone N` as a pointed
cone, then any `a`-reduced polymatroid `f` with `0 < f {a}` has singleton ratio bounded above by
some generator `e ∈ s` with `0 < e {a}`. -/
theorem exists_extremalRayGen_singletonRatio_ge {N : Type*} [Fintype N] [DecidableEq N]
    {s : Finset (Finset N → ℝ)}
    (hs_gen : ∀ e ∈ s, (polymatroidCone N).IsExtremalRayGen e)
    (hs_hull : polymatroidCone N = PointedCone.hull ℝ (s : Set (Finset N → ℝ)))
    {f : Finset N → ℝ} {a : N} (hf : IsReduced f a) (ha : 0 < f {a}) :
    ∃ e ∈ s, 0 < e {a} ∧ singletonRatio f a ≤ singletonRatio e a := by
  have hf_cone : f ∈ polymatroidCone N := mem_polymatroidCone_iff.mpr hf.isPolymatroidFn
  rw [hs_hull] at hf_cone
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp hf_cone
  have hsum_s : ∀ S : Finset N, f S = ∑ e ∈ s, c e * e S := fun S ↦ by
    have h_eq := congrFun hc_sum.symm S
    rw [Finsupp.sum_of_support_subset c hc_supp (fun m r ↦ r • m)
      (fun _ _ ↦ zero_smul ℝ _)] at h_eq
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_eq
  let s_pos : Finset (Finset N → ℝ) := s.filter (fun e ↦ 0 < e {a})
  let s_zero : Finset (Finset N → ℝ) := s.filter (fun e ↦ ¬ 0 < e {a})
  have hs_poly : ∀ e ∈ s, IsPolymatroidFn e := fun e he ↦
    mem_polymatroidCone_iff.mp (hs_gen e he).mem
  let g : Finset N → ℝ := fun S ↦ ∑ e ∈ s_pos, c e * e S
  let h : Finset N → ℝ := fun S ↦ ∑ e ∈ s_zero, c e * e S
  have hg_poly : IsPolymatroidFn g := isPolymatroidFn_sum s_pos fun e he ↦
    isPolymatroidFn_const_mul (hs_poly e (Finset.mem_filter.mp he).1) (hc_nn e)
  have hh_poly : IsPolymatroidFn h := isPolymatroidFn_sum s_zero fun e he ↦
    isPolymatroidFn_const_mul (hs_poly e (Finset.mem_filter.mp he).1) (hc_nn e)
  have hh_ind : IndepOf h a := IndepOf.sum s_zero fun e he ↦ by
    have he_mem := Finset.mem_filter.mp he
    have he_poly := hs_poly e he_mem.1
    have he_eq0 : e {a} = 0 := le_antisymm (not_lt.mp he_mem.2) (he_poly.nonneg {a})
    exact ((indepOf_iff_singleton_eq_zero he_poly).mpr he_eq0).const_mul (c e)
  have hf_eq : ∀ S : Finset N, f S = g S + h S := fun S ↦ by
    rw [hsum_s S]
    exact (Finset.sum_filter_add_sum_filter_not s (fun e ↦ 0 < e {a}) (fun e ↦ c e * e S)).symm
  have hh_zero : ∀ S, h S = 0 := hf.2 g h hg_poly hh_poly hh_ind hf_eq
  have hf_pos_sum : ∀ S : Finset N, f S = ∑ e ∈ s_pos, c e * e S := fun S ↦ by
    rw [hf_eq S, hh_zero S, add_zero]
  have hs_pos_ne : s_pos.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hfa0 : f {a} = 0 := by rw [hf_pos_sum {a}, h_empty, Finset.sum_empty]
    linarith
  obtain ⟨e₀, he₀_mem, he₀_max⟩ :=
    Finset.exists_max_image s_pos (fun e ↦ singletonRatio e a) hs_pos_ne
  refine ⟨e₀, (Finset.mem_filter.mp he₀_mem).1, (Finset.mem_filter.mp he₀_mem).2, ?_⟩
  rw [singletonRatio_le_iff]
  intro b
  have hle_b : ∀ e ∈ s_pos, e {b} ≤ singletonRatio e₀ a * e {a} := fun e he ↦ by
    have he_pos : 0 < e {a} := (Finset.mem_filter.mp he).2
    have hdiv : e {b} / e {a} ≤ singletonRatio e₀ a :=
      (div_le_singletonRatio e a b).trans (he₀_max e he)
    exact (div_le_iff₀ he_pos).mp hdiv
  have hfb_le : f {b} ≤ singletonRatio e₀ a * f {a} := by
    rw [hf_pos_sum {b}, hf_pos_sum {a}, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hterm := mul_le_mul_of_nonneg_left (hle_b e he) (hc_nn e)
    linarith [mul_left_comm (c e) (singletonRatio e₀ a) (e {a})]
  exact (div_le_iff₀ ha).mpr hfb_le

end ExtremalRayReduction

/-! ### 5. Supremum `lambdaRatio`, invariance, and monotonicity -/

section LambdaRatio

/-- The set of singleton ratios `singletonRatio f a` attained by `a`-reduced polymatroid rank
functions `f : Finset N → ℝ` with `0 < f {a}`. -/
def lambdaRatioSet (N : Type*) [Fintype N] [DecidableEq N] (a : N) : Set ℝ :=
  { r : ℝ | ∃ f : Finset N → ℝ, IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a }

/-- Definitional formula for `lambdaRatioSet`. -/
theorem lambdaRatioSet_def (N : Type*) [Fintype N] [DecidableEq N] (a : N) :
    lambdaRatioSet N a =
      { r : ℝ | ∃ f : Finset N → ℝ, IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a } := by
  simp only [lambdaRatioSet]

/-- Membership characterization for `lambdaRatioSet`. -/
@[simp, grind =] theorem mem_lambdaRatioSet_iff {N : Type*} [Fintype N] [DecidableEq N]
    {a : N} {r : ℝ} :
    r ∈ lambdaRatioSet N a ↔
      ∃ f : Finset N → ℝ, IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a := by
  simp only [lambdaRatioSet, Set.mem_ofPred_eq]

/-- The supremum `λ_n` of singleton ratios over all `a`-reduced polymatroid rank functions on a
ground set of size `n` (conventionally `0` when `n = 0`). -/
noncomputable def lambdaRatio (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (f : Finset (Fin n) → ℝ) (a : Fin n),
    IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a }

/-- Definitional formula for `lambdaRatio`. -/
theorem lambdaRatio_def (n : ℕ) :
    lambdaRatio n =
      sSup { r : ℝ | ∃ (f : Finset (Fin n) → ℝ) (a : Fin n),
        IsReduced f a ∧ 0 < f {a} ∧ r = singletonRatio f a } := by
  simp only [lambdaRatio]

/-- The set of singleton ratios of `a`-reduced polymatroids on `N` is bounded above. -/
theorem bddAbove_lambdaRatioSet {N : Type*} [Fintype N] [DecidableEq N] (a : N) :
    BddAbove (lambdaRatioSet N a) := by
  obtain ⟨s, hs_gen, hs_hull⟩ := exists_finset_extremalRayGen_polymatroidCone N
  let s_pos : Finset (Finset N → ℝ) := s.filter (fun e ↦ 0 < e {a})
  refine ⟨if h : s_pos.Nonempty then s_pos.sup' h (fun e ↦ singletonRatio e a) else 0, ?_⟩
  rintro r ⟨f, hf, ha, rfl⟩
  obtain ⟨e, hes, hea, hle⟩ := exists_extremalRayGen_singletonRatio_ge hs_gen hs_hull hf ha
  have he_pos : e ∈ s_pos := Finset.mem_filter.mpr ⟨hes, hea⟩
  have hne : s_pos.Nonempty := ⟨e, he_pos⟩
  split_ifs
  exact hle.trans (Finset.le_sup' (fun x ↦ singletonRatio x a) he_pos)

/-- For any finite type `N` of cardinality `n` and any `a : N`, `lambdaRatio n` equals the
supremum of `lambdaRatioSet N a`. -/
theorem lambdaRatio_eq_sSup_of_card_eq {N : Type*} [Fintype N] [DecidableEq N]
    {n : ℕ} (hn : Fintype.card N = n) (a : N) :
    lambdaRatio n = sSup (lambdaRatioSet N a) := by
  rw [lambdaRatio_def]
  refine congrArg sSup ?_
  ext r
  constructor
  · rintro ⟨f, b, hf, hb, rfl⟩
    let e₁ : N ≃ Fin n := Fintype.equivFinOfCardEq hn
    let e : N ≃ Fin n := e₁.trans (Equiv.swap (e₁ a) b)
    have hea : e a = b := by simp [e]
    have hf' : IsReduced (fun S ↦ f (S.map e.toEmbedding)) a := by
      simpa only [← hea, Equiv.symm_apply_apply] using hf.comp_equiv e
    refine ⟨fun S ↦ f (S.map e.toEmbedding), hf', ?_, ?_⟩
    · simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, hea] using hb
    · rw [singletonRatio_comp_equiv, hea]
  · rintro ⟨f, hf, ha, rfl⟩
    let e : Fin n ≃ N := (Fintype.equivFinOfCardEq hn).symm
    refine ⟨fun S ↦ f (S.map e.toEmbedding), e.symm a, hf.comp_equiv e, ?_, ?_⟩
    · simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using ha
    · rw [singletonRatio_comp_equiv, Equiv.apply_symm_apply]

/-- Every `a`-reduced polymatroid `f` on a ground set of size `n` with `0 < f {a}` satisfies
`singletonRatio f a ≤ lambdaRatio n`. -/
theorem singletonRatio_le_lambdaRatio {N : Type*} [Fintype N] [DecidableEq N] {n : ℕ}
    (hn : Fintype.card N = n) {f : Finset N → ℝ} {a : N}
    (hf : IsReduced f a) (ha : 0 < f {a}) :
    singletonRatio f a ≤ lambdaRatio n := by
  rw [lambdaRatio_eq_sSup_of_card_eq hn a]
  exact le_csSup (bddAbove_lambdaRatioSet a) ⟨f, hf, ha, rfl⟩

/-- For every `n ≥ 1`, `1 ≤ lambdaRatio n`. -/
theorem one_le_lambdaRatio {n : ℕ} (hn : 1 ≤ n) : 1 ≤ lambdaRatio n := by
  let a : Fin n := ⟨0, hn⟩
  have hle := singletonRatio_le_lambdaRatio (Fintype.card_fin n)
    (isReduced_singletonIndicator a) (by simp)
  rwa [singletonRatio_singletonIndicator] at hle

/-- Monotonicity of `lambdaRatio`: for `1 ≤ m ≤ n`, `lambdaRatio m ≤ lambdaRatio n`. -/
theorem lambdaRatio_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    lambdaRatio m ≤ lambdaRatio n := by
  let a₀ : Fin m := ⟨0, hm⟩
  rw [lambdaRatio_eq_sSup_of_card_eq (Fintype.card_fin m) a₀]
  have hne : (lambdaRatioSet (Fin m) a₀).Nonempty :=
    ⟨singletonRatio (singletonIndicator a₀) a₀,
      singletonIndicator a₀, isReduced_singletonIndicator a₀, by simp, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨f, hf, ha₀, rfl⟩
  let ι : Fin m → Fin n := Fin.castLE hmn
  have hinj : Function.Injective ι := Fin.castLE_injective hmn
  let fExt : Finset (Fin n) → ℝ := fun S ↦ f (S.preimage ι hinj.injOn)
  have h_pre_union : ∀ S T : Finset (Fin n),
      (S ∪ T).preimage ι hinj.injOn = S.preimage ι hinj.injOn ∪ T.preimage ι hinj.injOn :=
    fun S T ↦ by ext x; simp only [Finset.mem_preimage, Finset.mem_union]
  have h_pre_inter : ∀ S T : Finset (Fin n),
      (S ∩ T).preimage ι hinj.injOn = S.preimage ι hinj.injOn ∩ T.preimage ι hinj.injOn :=
    fun S T ↦ by ext x; simp only [Finset.mem_preimage, Finset.mem_inter]
  have hfExt_poly : IsPolymatroidFn fExt := by
    refine ⟨by simp [fExt, hf.isPolymatroidFn.map_empty], fun S T hST ↦ ?_, ?_⟩
    · exact hf.isPolymatroidFn.monotone (Finset.monotone_preimage hinj hST)
    · rw [TauCeti.isSubmodular_def]
      intro S T
      change f ((S ∪ T).preimage ι hinj.injOn) + f ((S ∩ T).preimage ι hinj.injOn) ≤
        f (S.preimage ι hinj.injOn) + f (T.preimage ι hinj.injOn)
      rw [h_pre_union S T, h_pre_inter S T]
      exact hf.isPolymatroidFn.submodular.apply _ _
  have h_pre_img : ∀ A : Finset (Fin m), (A.image ι).preimage ι hinj.injOn = A := fun A ↦ by
    ext x
    simp only [Finset.mem_preimage, Finset.mem_image, hinj.eq_iff, exists_eq_right]
  have h_img_inter : ∀ A B : Finset (Fin m), (A ∩ B).image ι = A.image ι ∩ B.image ι :=
    fun A B ↦ by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter]
      exact ⟨fun ⟨x, ⟨hxA, hxB⟩, hxy⟩ ↦ ⟨⟨x, hxA, hxy⟩, ⟨x, hxB, hxy⟩⟩,
        fun ⟨⟨x₁, hx₁, hxy₁⟩, ⟨x₂, hx₂, hxy₂⟩⟩ ↦
          ⟨x₁, ⟨hx₁, hinj (hxy₁.trans hxy₂.symm) ▸ hx₂⟩, hxy₁⟩⟩
  have hfExt_red : IsReduced fExt (ι a₀) := by
    refine ⟨hfExt_poly, fun g' h' hg' hh' h'_ind hsum S ↦ ?_⟩
    let g : Finset (Fin m) → ℝ := fun A ↦ g' (A.image ι)
    let h : Finset (Fin m) → ℝ := fun A ↦ h' (A.image ι)
    have hg_poly : IsPolymatroidFn g := by
      refine ⟨by simp [g, hg'.map_empty], fun A B hAB ↦ ?_, ?_⟩
      · exact hg'.monotone (Finset.image_subset_image hAB)
      · rw [TauCeti.isSubmodular_def]
        intro A B
        change g' ((A ∪ B).image ι) + g' ((A ∩ B).image ι) ≤ g' (A.image ι) + g' (B.image ι)
        rw [Finset.image_union, h_img_inter A B]
        exact hg'.submodular.apply _ _
    have hh_poly : IsPolymatroidFn h := by
      refine ⟨by simp [h, hh'.map_empty], fun A B hAB ↦ ?_, ?_⟩
      · exact hh'.monotone (Finset.image_subset_image hAB)
      · rw [TauCeti.isSubmodular_def]
        intro A B
        change h' ((A ∪ B).image ι) + h' ((A ∩ B).image ι) ≤ h' (A.image ι) + h' (B.image ι)
        rw [Finset.image_union, h_img_inter A B]
        exact hh'.submodular.apply _ _
    have hh_ind : IndepOf h a₀ := fun A haA ↦ by
      have ha1 : ι a₀ ∉ A.image ι := by
        simpa only [Finset.mem_image, hinj.eq_iff, exists_eq_right] using haA
      simpa only [h, Finset.image_insert] using h'_ind (A.image ι) ha1
    have hsum_m : ∀ A : Finset (Fin m), f A = g A + h A := fun A ↦ by
      have hA := hsum (A.image ι)
      simpa only [fExt, g, h, h_pre_img A] using hA
    have hh_zero := hf.2 g h hg_poly hh_poly hh_ind hsum_m
    have hh'_sing : ∀ y : Fin n, h' {y} = 0 := fun y ↦ by
      by_cases hy : ∃ x : Fin m, ι x = y
      · obtain ⟨x, rfl⟩ := hy
        simpa only [h, Finset.image_singleton] using hh_zero {x}
      · have h_pre_empty : ({y} : Finset (Fin n)).preimage ι hinj.injOn = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_preimage, Finset.mem_singleton] at hx
          exact hy ⟨x, hx⟩
        have h0 : g' {y} + h' {y} = 0 := by
          have hs := hsum {y}
          simp only [fExt, h_pre_empty, hf.isPolymatroidFn.map_empty] at hs
          exact hs.symm
        linarith [hg'.nonneg {y}, hh'.nonneg {y}]
    have hle : h' S ≤ 0 := by
      refine (hh'.le_sum_singleton S).trans ?_
      simp [hh'_sing]
    exact le_antisymm hle (hh'.nonneg S)
  have hfExt_sing : ∀ x : Fin m, fExt {ι x} = f {x} := fun x ↦ by
    simp only [fExt, ← Finset.image_singleton, h_pre_img {x}]
  have ha1 : 0 < fExt {ι a₀} := by rwa [hfExt_sing a₀]
  have hratio_le : singletonRatio f a₀ ≤ singletonRatio fExt (ι a₀) := by
    rw [singletonRatio_le_iff]
    intro b
    rw [← hfExt_sing b, ← hfExt_sing a₀]
    exact div_le_singletonRatio fExt (ι a₀) (ι b)
  exact hratio_le.trans (singletonRatio_le_lambdaRatio (Fintype.card_fin n) hfExt_red ha1)

end LambdaRatio

/-! ### 6. Maximal `a`-reduced decomposition (Lemma 2) -/

section ReducedDecomp

private lemma isClosed_setOf_isPolymatroidFn {N : Type*} [DecidableEq N] :
    IsClosed { h : Finset N → ℝ | IsPolymatroidFn h } := by
  have h0 : IsClosed { h : Finset N → ℝ | h ∅ = 0 } :=
    isClosed_eq (continuous_apply ∅) continuous_const
  have hmono : IsClosed { h : Finset N → ℝ | Monotone h } := by
    have h_eq : { h : Finset N → ℝ | Monotone h } =
        ⋂ S : Finset N, ⋂ T : Finset N, ⋂ (_ : S ⊆ T), { h | h S ≤ h T } := by
      ext h
      simp [Monotone]
    rw [h_eq]
    exact isClosed_iInter fun S ↦ isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply S) (continuous_apply T)
  have hsub : IsClosed { h : Finset N → ℝ | TauCeti.IsSubmodular h } := by
    have h_eq : { h : Finset N → ℝ | TauCeti.IsSubmodular h } =
        ⋂ S : Finset N, ⋂ T : Finset N,
          { h | h (S ∪ T) + h (S ∩ T) ≤ h S + h T } := by
      ext h
      simp [TauCeti.isSubmodular_def]
    rw [h_eq]
    exact isClosed_iInter fun S ↦ isClosed_iInter fun T ↦
      isClosed_le ((continuous_apply (S ∪ T)).add (continuous_apply (S ∩ T)))
        ((continuous_apply S).add (continuous_apply T))
  have hall : { h : Finset N → ℝ | IsPolymatroidFn h } =
      { h | h ∅ = 0 } ∩ ({ h | Monotone h } ∩ { h | TauCeti.IsSubmodular h }) := by
    ext h
    simp [isPolymatroidFn_iff]
  rw [hall]
  exact h0.inter (hmono.inter hsub)

/-- **Maximal `a`-reduced decomposition**: every polymatroid rank function `f` with `0 < f {a}`
decomposes as `f = g + h` where `g` is `a`-reduced with `0 < g {a}` and `h` is a polymatroid rank
function independent of `a`. -/
theorem exists_isReduced_decomp {N : Type*} [Finite N] [DecidableEq N]
    {f : Finset N → ℝ} {a : N} (hf : IsPolymatroidFn f) (ha : 0 < f {a}) :
    ∃ g h : Finset N → ℝ,
      IsReduced g a ∧ IsPolymatroidFn h ∧ IndepOf h a ∧ 0 < g {a} ∧ ∀ S, f S = g S + h S := by
  let _ : Fintype N := Fintype.ofFinite N
  let K : Set (Finset N → ℝ) :=
    { h | IsPolymatroidFn h ∧ IsPolymatroidFn (f - h) ∧ h {a} = 0 }
  have hK_sub : K ⊆ Set.univ.pi (fun S : Finset N ↦ Set.Icc 0 (f S)) := by
    intro h hh S _
    exact ⟨hh.1.nonneg S, sub_nonneg.mp (hh.2.1.nonneg S)⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { h : Finset N → ℝ | IsPolymatroidFn h } :=
      isClosed_setOf_isPolymatroidFn
    have h2 : IsClosed { h : Finset N → ℝ | IsPolymatroidFn (f - h) } :=
      isClosed_setOf_isPolymatroidFn.preimage
        (continuous_pi fun S ↦ continuous_const.sub (continuous_apply S))
    have h3 : IsClosed { h : Finset N → ℝ | h {a} = 0 } :=
      isClosed_eq (continuous_apply {a}) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have h0_mem : (0 : Finset N → ℝ) ∈ K := by
    refine ⟨⟨rfl, fun _ _ _ ↦ le_rfl, (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ by simp⟩,
      ?_, rfl⟩
    simpa only [sub_zero] using hf
  obtain ⟨h, hhK, hh_max⟩ :=
    hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_apply Finset.univ).continuousOn
  let g : Finset N → ℝ := f - h
  have h_ind : IndepOf h a := (indepOf_iff_singleton_eq_zero hhK.1).mpr hhK.2.2
  have hg_pos : 0 < g {a} := by
    change 0 < f {a} - h {a}
    rw [hhK.2.2, sub_zero]
    exact ha
  have hg_red : IsReduced g a := by
    refine ⟨hhK.2.1, fun g' h' hg' hh' hh'_ind hsum S ↦ ?_⟩
    have hh_sum_mem : h + h' ∈ K := by
      refine ⟨show IsPolymatroidFn (fun T ↦ h T + h' T) from hhK.1.add hh', ?_, ?_⟩
      · have h_sub_eq : f - (h + h') = g' := funext fun T ↦ by
          change f T - (h T + h' T) = g' T
          have hgT : g T = f T - h T := rfl
          linarith [hsum T]
        rwa [h_sub_eq]
      · simp [hhK.2.2, (indepOf_iff_singleton_eq_zero hh').mp hh'_ind]
    have h_univ_le : h Finset.univ + h' Finset.univ ≤ h Finset.univ := hh_max hh_sum_mem
    have h_univ_le0 : h' Finset.univ ≤ 0 := by linarith
    have hS_le : h' S ≤ 0 := (hh'.monotone (Finset.subset_univ S)).trans h_univ_le0
    exact le_antisymm hS_le (hh'.nonneg S)
  exact ⟨g, h, hg_red, hhK.1, h_ind, hg_pos, fun S ↦ (sub_add_cancel (f S) (h S)).symm⟩

end ReducedDecomp

end Papers.arxiv_2604_23634

end
