module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Gimenez, "On the Weak Right Order
   of a Right-Angled Coxeter System", arXiv:2606.21104, https://arxiv.org/abs/2606.21104.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.ReflectionCocycle
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import Papers.arxiv_2606_21104.HeapOrderIdeals

import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Principal Order Ideals, Palindromic Reflections, and the Meet Intersection Characterization

This module formalizes Definition 2.19, Proposition 2.20, Definition 2.21, Propositions 2.22–2.26,
and Theorem 1.5 of Harrison Gimenez, *"On the Weak Right Order of a Right-Angled Coxeter System"*
(`arXiv:2606.21104`), stated on the canonical Coxeter-system, weak-order, and labeled-heap carriers
of `TauCeti` and `PaperLib`.

## Main declarations

* `Papers.arxiv_2606_21104.rightWeakLE_iff_leftInversions_subset`: characterization of the right
  weak order via inclusion of left reflection inversion sets.
* `Papers.arxiv_2606_21104.principalIdealElement`,
  `Papers.arxiv_2606_21104.principalReflection`,
  `Papers.arxiv_2606_21104.principalReflection_isReflection`,
  `Papers.arxiv_2606_21104.principalReflection_eq_wordProd_palindromic`,
  `Papers.arxiv_2606_21104.principalReflection_eq_wordProd_conj`: well-defined reflection
  `t = s₁ ⋯ s_{k-1} s_k s_{k-1} ⋯ s₁` associated to a principal labeled order ideal `I(q)` of
  `cs.heap w`.
* `Papers.arxiv_2606_21104.principalReflection_mem_leftInversions`,
  `Papers.arxiv_2606_21104.principalReflection_injective`,
  `Papers.arxiv_2606_21104.principalReflection_bijOn_leftInversions`,
  `Papers.arxiv_2606_21104.principalReflectionEquiv`: bijection between vertices of `cs.heap w`
  (principal labeled order ideals) and `cs.leftInversions w` in a right-angled Coxeter system.
* `Papers.arxiv_2606_21104.isReduced_palindromic_principalReflection`,
  `Papers.arxiv_2606_21104.wordProd_prefix_eq_of_palindromic_isReduced`: reducedness of the
  palindromic reflection word and uniqueness of its prefix in a right-angled Coxeter system.
* `Papers.arxiv_2606_21104.leftInversions_rightWeakInf`: compatibility of left inversion sets
  with binary meets in the right weak order (`N(x ∧ y) = N(x) ∩ N(y)`) in a right-angled Coxeter
  system.
* `Papers.arxiv_2606_21104.MeetIntersectionCondition`,
  `Papers.arxiv_2606_21104.isRightAngledCoxeterGeneratingSet_iff`: axiomatic characterization of
  right-angled Coxeter systems among reflection systems with a reflection cocycle.
* `Papers.arxiv_2606_21104.infiniteDihedral_concrete_witness`,
  `Papers.arxiv_2606_21104.dihedralThree_not_meetIntersection`: non-abelian right-angled (`D_∞`
  via `CoxeterMatrix.infiniteDihedral`) and non-right-angled (`I₂(3) ≅ S₃`) concrete witnesses.

## Source correspondence

* Definition 2.19 (`L524–526`): `CoxeterSystem.leftInversions` (reused from
  `PaperLib.Combinatorics.CoxeterPoset.WeakOrder`).
* Proposition 2.20: `rightWeakLE_iff_leftInversions_subset`.
* Definition 2.21 & Proposition 2.22: `principalIdealElement`,
  `principalReflection`, `principalReflection_isReflection`,
  `principalReflection_eq_wordProd_palindromic`, `principalReflection_eq_wordProd_conj`.
* Proposition 2.23: `principalReflection_mem_leftInversions`,
  `principalReflection_injective`, `principalReflection_bijOn_leftInversions`,
  `principalReflectionEquiv`.
* Proposition 2.24: `isReduced_palindromic_principalReflection`.
* Proposition 2.25: `wordProd_prefix_eq_of_palindromic_isReduced`.
* Proposition 2.26: `leftInversions_rightWeakInf`.
* Theorem 1.5: `MeetIntersectionCondition`,
  `isRightAngledCoxeterGeneratingSet_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21104

open CoxeterMatrix CoxeterSystem LabeledHeap ReflectionSystem

section MeetIntersection

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Right weak order and left reflection inversion sets -/

/-- In any Coxeter system `(W, S)`, `cs.RightWeakLE x y` holds if and only if
`cs.leftInversions x ⊆ cs.leftInversions y`. -/
theorem rightWeakLE_iff_leftInversions_subset (x y : W) :
    cs.RightWeakLE x y ↔ cs.leftInversions x ⊆ cs.leftInversions y :=
  cs.rightWeakLE_iff_leftInversions_subset

/-! ### Principal order ideals and reflections -/

/-- For a fully commutative element `w : W` and a vertex `q : cs.heap w`,
`principalIdealElement hw q` is the unique prefix `x` with `cs.RightWeakLE x w` whose labeled heap
is isomorphic to the principal labeled order ideal `Set.Iic q` of `cs.heap w`. -/
noncomputable def principalIdealElement {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : W :=
  idealElement hw (Set.Iic q) (IsLowerSet.Iic q)

theorem principalIdealElement_def {w : W} (hw : cs.IsFullyCommutative w) (q : cs.heap w) :
    principalIdealElement hw q = idealElement hw (Set.Iic q) (IsLowerSet.Iic q) := (rfl)

theorem principalIdealElement_rightWeakLE {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : cs.RightWeakLE (principalIdealElement hw q) w :=
  idealElement_rightWeakLE hw (Set.Iic q) (IsLowerSet.Iic q)

theorem principalIdealElement_isFullyCommutative {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : cs.IsFullyCommutative (principalIdealElement hw q) :=
  idealElement_isFullyCommutative hw (Set.Iic q) (IsLowerSet.Iic q)

theorem principalIdealElement_heapIso {w : W} (hw : cs.IsFullyCommutative w) (q : cs.heap w) :
    Nonempty (HeapIso (cs.heap (principalIdealElement hw q)) ((cs.heap w).subheap (Set.Iic q))) :=
  idealElement_heapIso hw (Set.Iic q) (IsLowerSet.Iic q)

/-- The unique right descent of `principalIdealElement hw q` is the label
`(cs.heap w).label q`. -/
theorem isRightDescent_principalIdealElement_iff {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) (r : B) :
    cs.IsRightDescent (principalIdealElement hw q) r ↔ r = (cs.heap w).label q := by
  have hx_fc := principalIdealElement_isFullyCommutative hw q
  obtain ⟨e⟩ := principalIdealElement_heapIso hw q
  rw [isRightDescent_iff_exists_isMax_heap hx_fc r]
  let q_top : (cs.heap w).subheap (Set.Iic q) := ⟨q, Set.mem_Iic.mpr le_rfl⟩
  have htop_max : IsMax q_top := fun y _ ↦ Heap.subheap_le_iff.mpr y.2
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp_max, hp_lab⟩
    have hep_max : IsMax (e p) := e.isMax_iff.mpr hp_max
    have hep_eq : e p = q_top := le_antisymm (Heap.subheap_le_iff.mpr (e p).2)
      (hep_max (Heap.subheap_le_iff.mpr (e p).2))
    rw [← hp_lab, ← e.label_apply p, hep_eq]
    exact Heap.subheap_label _ _ _
  · rintro rfl
    refine ⟨e.symm q_top, e.symm.isMax_iff.mpr htop_max, ?_⟩
    rw [e.symm_label_apply]
    exact Heap.subheap_label _ _ _

private lemma wordProd_reverse_eq_inv (ω : List B) :
    cs.wordProd ω.reverse = (cs.wordProd ω)⁻¹ := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_cons,
      mul_inv_rev, cs.inv_simple, ih]

private lemma list_eq_nil_or_append_singleton (l : List B) :
    l = [] ∨ ∃ pre : List B, ∃ r : B, l = pre ++ [r] := by
  rcases l.eq_nil_or_concat with rfl | ⟨pre, r, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨pre, r, List.concat_eq_append⟩

private lemma exists_concat_label_of_isReduced_principalIdealElement {w : W}
    (hw : cs.IsFullyCommutative w) (q : cs.heap w) {ω : List B} (hred : cs.IsReduced ω)
    (hprod : cs.wordProd ω = principalIdealElement hw q) :
    ∃ pre : List B, ω = pre ++ [(cs.heap w).label q] := by
  set x := principalIdealElement hw q
  set s := (cs.heap w).label q
  have hs_desc : cs.IsRightDescent x s :=
    (isRightDescent_principalIdealElement_iff hw q s).mpr rfl
  rcases list_eq_nil_or_append_singleton ω with rfl | ⟨pre, r, rfl⟩
  · have hlen := cs.isRightDescent_iff.mp hs_desc
    rw [← hprod, cs.wordProd_nil, cs.length_one] at hlen
    omega
  · have hr_desc : cs.IsRightDescent x r := by
      have hpre_red : cs.IsReduced pre := by simpa [List.take_left] using hred.take pre.length
      rw [cs.isRightDescent_iff, ← hprod, hred.eq, List.length_append, List.length_singleton,
        cs.wordProd_append, cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one,
        hpre_red.eq]
    have hrs : r = s := (isRightDescent_principalIdealElement_iff hw q r).mp hr_desc
    exact ⟨pre, hrs ▸ rfl⟩

/-- The well-defined reflection `x * cs.simple s * x⁻¹` associated to a principal labeled order
ideal `Set.Iic q` of `cs.heap w`, where `x = principalIdealElement hw q` and
`s = (cs.heap w).label q`. -/
noncomputable def principalReflection {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : W :=
  let x := principalIdealElement hw q
  let s := (cs.heap w).label q
  x * cs.simple s * x⁻¹

theorem principalReflection_def {w : W} (hw : cs.IsFullyCommutative w) (q : cs.heap w) :
    principalReflection hw q =
      principalIdealElement hw q * cs.simple ((cs.heap w).label q) *
        (principalIdealElement hw q)⁻¹ := (rfl)

/-- Every `principalReflection hw q` is a reflection of `cs`. -/
theorem principalReflection_isReflection {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : cs.IsReflection (principalReflection hw q) :=
  (cs.isReflection_simple ((cs.heap w).label q)).conj (principalIdealElement hw q)

/-- For any word `pre ++ [(cs.heap w).label q]` multiplying to `principalIdealElement hw q`,
`principalReflection hw q` equals the palindromic product
`cs.wordProd (pre ++ [(cs.heap w).label q] ++ pre.reverse)`. -/
theorem principalReflection_eq_wordProd_palindromic {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) {pre : List B}
    (hprod : cs.wordProd (pre ++ [(cs.heap w).label q]) = principalIdealElement hw q) :
    principalReflection hw q =
      cs.wordProd (pre ++ [(cs.heap w).label q] ++ pre.reverse) := by
  set s := (cs.heap w).label q
  have hx : principalIdealElement hw q = cs.wordProd pre * cs.simple s := by
    rw [← hprod, cs.wordProd_append, cs.wordProd_singleton]
  rw [principalReflection_def, hx, cs.wordProd_append, cs.wordProd_append,
    cs.wordProd_singleton, wordProd_reverse_eq_inv, mul_inv_rev, cs.inv_simple]
  calc
    (cs.wordProd pre * cs.simple s) * cs.simple s * (cs.simple s * (cs.wordProd pre)⁻¹)
        = cs.wordProd pre * (cs.simple s * cs.simple s) *
            (cs.simple s * (cs.wordProd pre)⁻¹) := by
          rw [mul_assoc (cs.wordProd pre)]
    _ = cs.wordProd pre * cs.simple s * (cs.wordProd pre)⁻¹ := by
          rw [cs.simple_mul_simple_self, mul_one, ← mul_assoc]

/-- For any reduced expression `ω` of `principalIdealElement hw q`, `principalReflection hw q`
equals `cs.wordProd (ω ++ ω.reverse.tail)`. -/
theorem principalReflection_eq_wordProd_conj {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) {ω : List B} (hred : cs.IsReduced ω)
    (hprod : cs.wordProd ω = principalIdealElement hw q) :
    principalReflection hw q = cs.wordProd (ω ++ ω.reverse.tail) := by
  obtain ⟨pre, rfl⟩ := exists_concat_label_of_isReduced_principalIdealElement hw q hred hprod
  rw [principalReflection_eq_wordProd_palindromic hw q hprod, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.tail_cons, List.append_assoc]

/-! ### Proposition 2.23: Bijection between principal ideals of `H(w)` and `N(w)` -/

private lemma principalReflection_mem_leftInversions_idealElement {w : W}
    (hw : cs.IsFullyCommutative w) (q : cs.heap w) :
    principalReflection hw q ∈ cs.leftInversions (principalIdealElement hw q) := by
  set x := principalIdealElement hw q
  set s := (cs.heap w).label q
  have hs_desc : cs.IsRightDescent x s :=
    (isRightDescent_principalIdealElement_iff hw q s).mpr rfl
  have hmul : principalReflection hw q * x = x * cs.simple s := by
    rw [principalReflection_def]; dsimp only [x, s]; group
  rw [cs.mem_leftInversions]
  refine ⟨principalReflection_isReflection hw q, ?_⟩
  rw [hmul]
  have := cs.isRightDescent_iff.mp hs_desc
  omega

/-- For any `q : cs.heap w`, `principalReflection hw q` belongs to `cs.leftInversions w`. -/
theorem principalReflection_mem_leftInversions {w : W} (hw : cs.IsFullyCommutative w)
    (q : cs.heap w) : principalReflection hw q ∈ cs.leftInversions w :=
  cs.rightWeakLE_iff_leftInversions_subset.mp (principalIdealElement_rightWeakLE hw q)
    (principalReflection_mem_leftInversions_idealElement hw q)

/-- In a right-angled Coxeter system, the map `q ↦ principalReflection hw q` on `cs.heap w` is
injective. -/
theorem principalReflection_injective (hM : IsRightAngledCoxeterSystem cs) {w : W}
    (hw : cs.IsFullyCommutative w) : Function.Injective (principalReflection hw) := by
  have hM' : M.IsRightAngled := isRightAngledCoxeterSystem_iff.mp hM
  intro q₁ q₂ heq
  by_contra hne
  have hlab : (cs.heap w).label q₁ = (cs.heap w).label q₂ :=
    hM'.eq_of_conj_simple_eq cs heq
  suffices H : ∀ {p₁ p₂ : cs.heap w}, p₁ < p₂ →
      principalReflection hw p₁ = principalReflection hw p₂ → False by
    rcases comparable_of_heap_label_eq hw hne hlab with hle | hle
    · exact H (lt_of_le_of_ne hle hne) heq
    · exact H (lt_of_le_of_ne hle (Ne.symm hne)) heq.symm
  intro p₁ p₂ hlt heq'
  have hlab' : (cs.heap w).label p₁ = (cs.heap w).label p₂ :=
    hM'.eq_of_conj_simple_eq cs heq'
  set s := (cs.heap w).label p₁
  set x₁ := principalIdealElement hw p₁
  set x₂ := principalIdealElement hw p₂
  have hx₂_fc := principalIdealElement_isFullyCommutative hw p₂
  obtain ⟨e₁⟩ := principalIdealElement_heapIso hw p₁
  obtain ⟨e₂⟩ := principalIdealElement_heapIso hw p₂
  have hsub_Iic : Set.Iic p₁ ⊆ Set.Iic p₂ := Set.Iic_subset_Iic.mpr hlt.le
  let J_sub : Set ((cs.heap w).subheap (Set.Iic p₂)) := {z | z.1 ∈ Set.Iic p₁}
  have himg : Subtype.val '' J_sub = Set.Iic p₁ := by
    ext z; refine ⟨?_, fun hz ↦ ⟨⟨z, hsub_Iic hz⟩, hz, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩; exact hy
  have hJ_iso : HeapIso (cs.heap x₁) (((cs.heap w).subheap (Set.Iic p₂)).subheap J_sub) :=
    (e₁.trans (HeapIso.subheapCongr himg.symm)).trans
      ((cs.heap w).subheapSubheapIso (Set.Iic p₂) J_sub).symm
  let I' : Set (cs.heap x₂) := {z | e₂ z ∈ J_sub}
  have hI' : IsLowerSet I' := fun _ _ hab hb ↦
    (Heap.subheap_le_iff.mp (e₂.le_iff_le.mpr hab)).trans hb
  have hI'_iso : HeapIso (cs.heap x₁) ((cs.heap x₂).subheap I') :=
    hJ_iso.trans (e₂.restrictSubheap I' J_sub fun _ ↦ Iff.rfl).symm
  have hx₁_le_x₂ : cs.RightWeakLE x₁ x₂ :=
    (rightWeakLE_iff_exists_isLowerSet_heapIso hx₂_fc x₁).mpr
      ⟨principalIdealElement_isFullyCommutative hw p₁, I', hI', ⟨hI'_iso⟩⟩
  have hx₁_ne_x₂ : x₁ ≠ x₂ := by
    intro h12
    have huniq := (unique_isLowerSet_heapIso_of_rightWeakLE hw
      (principalIdealElement_rightWeakLE hw p₂)).2
    have hIic_eq : Set.Iic p₁ = Set.Iic p₂ :=
      huniq.unique ⟨IsLowerSet.Iic p₁, ⟨(show principalIdealElement hw p₁ =
        principalIdealElement hw p₂ from h12) ▸ e₁⟩⟩ ⟨IsLowerSet.Iic p₂, ⟨e₂⟩⟩
    have hp₂_mem : p₂ ∈ Set.Iic p₁ := hIic_eq ▸ Set.mem_Iic.mpr le_rfl
    exact not_le_of_gt hlt hp₂_mem
  obtain ⟨ω₁, u, hred₁₂, hprod₁, hprod₁₂⟩ :=
    cs.rightWeakLE_iff_exists_isReduced_append.mp hx₁_le_x₂
  have hu_ne : u ≠ [] := fun hu ↦ hx₁_ne_x₂ (by rw [← hprod₁, ← hprod₁₂, hu, List.append_nil])
  obtain ⟨mid, r, rfl⟩ := (list_eq_nil_or_append_singleton u).resolve_left hu_ne
  have hred' : cs.IsReduced ((ω₁ ++ mid) ++ [r]) := by simpa [List.append_assoc] using hred₁₂
  have hprod' : cs.wordProd ((ω₁ ++ mid) ++ [r]) = x₂ := by
    simpa [List.append_assoc] using hprod₁₂
  obtain ⟨pre₂, hcat₂⟩ :=
    exists_concat_label_of_isReduced_principalIdealElement hw p₂ hred' hprod'
  have hrs : r = s := by
    have hlast := congrArg List.getLast? hcat₂
    simp only [List.append_assoc, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hlast
    exact hlast.trans hlab'.symm
  subst hrs
  have hx₂_eq : x₂ = x₁ * cs.wordProd mid * cs.simple s := by
    rw [← hprod₁₂, ← List.append_assoc, cs.wordProd_append, cs.wordProd_append, hprod₁,
      cs.wordProd_singleton]
  have hred₁ : cs.IsReduced ω₁ := by simpa [List.take_left] using hred₁₂.take ω₁.length
  obtain ⟨pre₁, rfl⟩ :=
    exists_concat_label_of_isReduced_principalIdealElement hw p₁ hred₁ hprod₁
  have hpr : x₂ * cs.simple s * x₂⁻¹ = x₁ * cs.simple s * x₁⁻¹ := by
    simpa [principalReflection_def, x₁, x₂, s, hlab'] using heq'.symm
  have hcancel : x₂ = cs.wordProd (pre₁ ++ mid) := by
    calc
      x₂ = (x₂ * cs.simple s * x₂⁻¹) * (x₂ * cs.simple s) := by
            rw [mul_assoc (x₂ * cs.simple s) x₂⁻¹ (x₂ * cs.simple s), inv_mul_cancel_left,
              mul_assoc, cs.simple_mul_simple_self, mul_one]
      _ = (x₁ * cs.simple s * x₁⁻¹) * (x₁ * cs.wordProd mid) := by
            rw [hpr, hx₂_eq, mul_assoc (x₁ * cs.wordProd mid),
              cs.simple_mul_simple_self, mul_one]
      _ = cs.wordProd (pre₁ ++ mid) := by
            have hx₁ : x₁ = cs.wordProd pre₁ * cs.simple s := by
              rw [← hprod₁, cs.wordProd_append, cs.wordProd_singleton]
            rw [hx₁, cs.wordProd_append]
            calc
              (cs.wordProd pre₁ * cs.simple s) * cs.simple s *
                  (cs.wordProd pre₁ * cs.simple s)⁻¹ *
                  (cs.wordProd pre₁ * cs.simple s * cs.wordProd mid)
                  = cs.wordProd pre₁ * (cs.simple s * cs.simple s) *
                      (cs.simple s * (cs.wordProd pre₁)⁻¹) *
                      (cs.wordProd pre₁ * cs.simple s * cs.wordProd mid) := by
                    simp [mul_inv_rev, cs.inv_simple, mul_assoc]
              _ = cs.wordProd pre₁ * (cs.simple s * cs.simple s) * cs.wordProd mid := by
                    simp [cs.simple_mul_simple_self, mul_assoc]
              _ = cs.wordProd pre₁ * cs.wordProd mid := by
                    rw [cs.simple_mul_simple_self, mul_one]
  have hlen_le : cs.length x₂ ≤ (pre₁ ++ mid).length :=
    hcancel ▸ cs.length_wordProd_le (pre₁ ++ mid)
  rw [← hprod₁₂, hred₁₂.eq] at hlen_le
  simp only [List.length_append, List.length_singleton] at hlen_le
  omega

/-- In a right-angled Coxeter system, `principalReflection hw` maps `cs.heap w` bijectively onto
`cs.leftInversions w`. -/
theorem principalReflection_bijOn_leftInversions (hM : IsRightAngledCoxeterSystem cs) {w : W}
    (hw : cs.IsFullyCommutative w) :
    Set.BijOn (principalReflection hw) Set.univ (cs.leftInversions w) := by
  classical
  have hfin : (cs.leftInversions w).Finite := cs.finite_leftInversions w
  have : Fintype (cs.leftInversions w) := hfin.fintype
  refine ⟨fun q _ ↦ principalReflection_mem_leftInversions hw q,
    (principalReflection_injective hM hw).injOn, ?_⟩
  let g : cs.heap w → cs.leftInversions w :=
    fun q ↦ ⟨principalReflection hw q, principalReflection_mem_leftInversions hw q⟩
  have hg_inj : Function.Injective g := fun a b h ↦
    principalReflection_injective hM hw (congrArg Subtype.val h)
  have hcard_eq : Fintype.card (cs.heap w) = Fintype.card (cs.leftInversions w) := by
    rw [cs.card_heap, ← cs.ncard_leftInversions w, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩ |>.2
  rintro _ ht
  obtain ⟨q, hq⟩ := hg_surj ⟨_, ht⟩
  exact ⟨q, trivial, congrArg Subtype.val hq⟩

/-- Explicit equivalence `cs.heap w ≃ cs.leftInversions w` sending `q` to
`principalReflection hw q` in a right-angled Coxeter system. -/
noncomputable def principalReflectionEquiv (hM : IsRightAngledCoxeterSystem cs) {w : W}
    (hw : cs.IsFullyCommutative w) : cs.heap w ≃ cs.leftInversions w :=
  Equiv.ofBijective
    (fun q ↦ ⟨principalReflection hw q, principalReflection_mem_leftInversions hw q⟩)
    ⟨fun _ _ h ↦ principalReflection_injective hM hw (congrArg Subtype.val h), fun ⟨_, ht⟩ ↦
      let ⟨q, _, hq⟩ := (principalReflection_bijOn_leftInversions hM hw).2.2 ht
      ⟨q, Subtype.ext hq⟩⟩

@[simp]
theorem principalReflectionEquiv_apply (hM : IsRightAngledCoxeterSystem cs) {w : W}
    (hw : cs.IsFullyCommutative w) (q : cs.heap w) :
    (principalReflectionEquiv hM hw q : W) = principalReflection hw q := (rfl)

/-! ### Propositions 2.24 & 2.25: Palindromic reflection words in right-angled systems -/

private lemma commEquivalent_iff_reflTransGen {u v : List B} :
    M.CommEquivalent u v ↔ Relation.ReflTransGen M.IsCommMove u v := by
  refine ⟨fun h ↦ h.induction_on (fun hm ↦ Relation.ReflTransGen.single hm)
    (fun _ ↦ .refl) (fun ih ↦ ?_) (fun ih₁ ih₂ ↦ ih₁.trans ih₂),
    fun h ↦ ?_⟩
  · induction ih with
    | refl => exact .refl
    | @tail b c _ hbc ih' => exact (Relation.ReflTransGen.single hbc.symm).trans ih'
  · induction h with
    | refl => exact .refl _
    | @tail _ _ _ hm ih => exact ih.trans (.of_isCommMove hm)

private lemma append_singleton_append_eq_append_pair_append {u v p q : List B} {s i j : B}
    (heq : u ++ [s] ++ v = p ++ [i, j] ++ q) :
    (∃ u' : List B, u = p ++ [i, j] ++ u' ∧ q = u' ++ [s] ++ v) ∨
    (u = p ++ [i] ∧ j = s ∧ v = q) ∨
    (p = u ∧ i = s ∧ v = j :: q) ∨
    (∃ v' : List B, p = u ++ [s] ++ v' ∧ v = v' ++ [i, j] ++ q) := by
  induction u generalizing p with
  | nil =>
    cases p with
    | nil =>
      simp only [List.nil_append, List.singleton_append] at heq
      injection heq with his hvq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, his.symm, hvq⟩))
    | cons a p' =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with has hvq
      exact Or.inr (Or.inr (Or.inr ⟨p', by simp [has], hvq⟩))
  | cons a u' ih =>
    cases p with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq
      injection heq with hai htail
      cases u' with
      | nil =>
        simp only [List.nil_append] at htail
        injection htail with hsj hvq
        exact Or.inr (Or.inl ⟨by simp [hai], hsj.symm, hvq⟩)
      | cons b u'' =>
        simp only [List.cons_append] at htail
        injection htail with hbj hq
        exact Or.inl ⟨u'', by simp [hai, hbj], hq.symm⟩
    | cons b p' =>
      simp only [List.cons_append] at heq
      injection heq with hab htail
      rcases ih htail with ⟨u'', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨v', rfl, rfl⟩
      · exact Or.inl ⟨u'', by simp [hab, List.append_assoc], rfl⟩
      · exact Or.inr (Or.inl ⟨by simp [hab], rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [hab], rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v', by simp [hab, List.append_assoc], rfl⟩))

private lemma commEquivalent_split_middle {pre suf : List B} {s : B}
    (hpre : ∀ u : List B, M.CommEquivalent pre u →
      ∀ u' : List B, ∀ a : B, u = u' ++ [a] → M a s ≠ 2)
    (hsuf : ∀ v : List B, M.CommEquivalent suf v →
      ∀ a : B, ∀ v' : List B, v = a :: v' → M s a ≠ 2)
    {σ : List B} (hcomm : M.CommEquivalent (pre ++ [s] ++ suf) σ) :
    ∃ u v : List B, σ = u ++ [s] ++ v ∧ M.CommEquivalent pre u ∧ M.CommEquivalent suf v := by
  rw [commEquivalent_iff_reflTransGen] at hcomm
  induction hcomm with
  | refl => exact ⟨pre, suf, rfl, .refl pre, .refl suf⟩
  | @tail τ σ _ hstep ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := ih
    obtain ⟨p, q, i, j, hMij, heq, rfl⟩ := isCommMove_iff.mp hstep
    rcases append_singleton_append_eq_append_pair_append heq with
      ⟨u', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨v', rfl, rfl⟩
    · refine ⟨p ++ [j, i] ++ u', v, by simp [List.append_assoc], ?_, hv⟩
      exact hu.trans (.of_isCommMove (isCommMove_iff.mpr ⟨p, u', i, j, hMij, rfl, rfl⟩))
    · exact False.elim (hpre (p ++ [i]) hu p i rfl hMij)
    · exact False.elim (hsuf (j :: q) hv j q rfl hMij)
    · refine ⟨u, v' ++ [j, i] ++ q, by simp [List.append_assoc], hu, ?_⟩
      exact hv.trans (.of_isCommMove (isCommMove_iff.mpr ⟨v', q, i, j, hMij, rfl, rfl⟩))

private lemma commEquivalent_last_comm_invariant {pre : List B} {s : B} {σ : List B}
    (hcomm : M.CommEquivalent (pre ++ [s]) σ) :
    ∃ a b : List B, σ = a ++ [s] ++ b ∧ ∀ c ∈ b, M s c = 2 := by
  rw [commEquivalent_iff_reflTransGen] at hcomm
  induction hcomm with
  | refl => exact ⟨pre, [], by simp, by simp⟩
  | @tail τ σ _ hstep ih =>
    obtain ⟨a, b, rfl, hb⟩ := ih
    obtain ⟨p, q, i, j, hMij, heq, rfl⟩ := isCommMove_iff.mp hstep
    rcases append_singleton_append_eq_append_pair_append heq with
      ⟨a', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨b', rfl, rfl⟩
    · exact ⟨p ++ [j, i] ++ a', b, by simp [List.append_assoc], hb⟩
    · refine ⟨p, i :: b, by simp [List.append_assoc], ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcb
      · exact (M.symmetric _ _).trans hMij
      · exact hb c hcb
    · exact ⟨p ++ [j], q, by simp [List.append_assoc],
        fun c hc ↦ hb c (List.mem_cons_of_mem j hc)⟩
    · refine ⟨a, b' ++ [j, i] ++ q, by simp [List.append_assoc], ?_⟩
      intro c hc
      have hmem : c ∈ b' ++ [i, j] ++ q := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        tauto
      exact hb c hmem

private lemma isReduced_append_left {u v : List B} (h : cs.IsReduced (u ++ v)) :
    cs.IsReduced u := by
  simpa [List.take_left] using h.take u.length

private lemma unique_isRightDescent_prefix_of_isReduced_palindromic (hM : M.IsRightAngled)
    {pre : List B} {s : B} (hred : cs.IsReduced (pre ++ [s] ++ pre.reverse))
    {r : B} (hr : cs.IsRightDescent (cs.wordProd (pre ++ [s])) r) : r = s := by
  by_contra hrs
  have hpre_s_red : cs.IsReduced (pre ++ [s]) := isReduced_append_left hred
  obtain ⟨w', hw'_red, hw'_prod⟩ := cs.exists_isReduced (cs.wordProd (pre ++ [s]) * cs.simple r)
  have hlen : cs.length (cs.wordProd (pre ++ [s]) * cs.simple r) + 1 =
      cs.length (cs.wordProd (pre ++ [s])) := cs.isRightDescent_iff.mp hr
  have hw'_r_prod : cs.wordProd (w' ++ [r]) = cs.wordProd (pre ++ [s]) := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hw'_prod, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  have hw'_r_red : cs.IsReduced (w' ++ [r]) := by
    rw [CoxeterSystem.IsReduced, hw'_r_prod, List.length_append, List.length_singleton,
      ← hw'_red.eq, ← hw'_prod, hlen]
  have hcomm := cs.isFullyCommutative_iff.mp (hM.isFullyCommutative cs (cs.wordProd (pre ++ [s])))
    (pre ++ [s]) (w' ++ [r]) hpre_s_red hw'_r_red rfl hw'_r_prod
  obtain ⟨a, b, hwr_eq, hb⟩ := commEquivalent_last_comm_invariant hcomm
  have hb_ne : b ≠ [] := fun hb0 ↦ by
    rw [hb0, List.append_nil] at hwr_eq
    have hlast := congrArg List.getLast? hwr_eq
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hlast
    exact hrs hlast
  obtain ⟨b₀, r', hb_eq⟩ := (list_eq_nil_or_append_singleton b).resolve_left hb_ne
  subst hb_eq
  have hbub : M.CommEquivalent (a ++ [s] ++ (b₀ ++ [r'])) (a ++ (b₀ ++ [r']) ++ [s]) :=
    CommEquivalent.bubble_right a (b₀ ++ [r']) s hb
  rw [← hwr_eq] at hbub
  have hcomm_s : M.CommEquivalent (pre ++ [s]) ((a ++ (b₀ ++ [r'])) ++ [s]) := by
    simpa [List.append_assoc] using hcomm.trans hbub
  have hred_s : cs.IsReduced ((a ++ (b₀ ++ [r'])) ++ [s]) :=
    (hcomm_s.isReduced_iff cs).mp hpre_s_red
  have hprod_pre : cs.wordProd (a ++ (b₀ ++ [r'])) = cs.wordProd pre := by
    have hprod_s := hcomm_s.wordProd_eq cs
    rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton] at hprod_s
    exact mul_right_cancel hprod_s.symm
  have hpre_comm : M.CommEquivalent pre (a ++ (b₀ ++ [r'])) :=
    cs.isFullyCommutative_iff.mp (hM.isFullyCommutative cs (cs.wordProd pre)) pre
      (a ++ (b₀ ++ [r'])) (isReduced_append_left hpre_s_red) (isReduced_append_left hred_s)
      rfl hprod_pre
  have hrev_comm : M.CommEquivalent pre.reverse (r' :: (b₀.reverse ++ a.reverse)) := by
    simpa [List.append_assoc] using hpre_comm.reverse
  have h1 : M.CommEquivalent (pre ++ [s] ++ pre.reverse)
      ((a ++ (b₀ ++ [r'])) ++ [s] ++ pre.reverse) :=
    (hpre_comm.append_right [s]).append_right pre.reverse
  have h2 : M.CommEquivalent ((a ++ (b₀ ++ [r'])) ++ [s] ++ pre.reverse)
      ((a ++ b₀) ++ [r', s] ++ (r' :: (b₀.reverse ++ a.reverse))) := by
    simpa [List.append_assoc] using
      CommEquivalent.append_left ((a ++ (b₀ ++ [r'])) ++ [s]) hrev_comm
  have hr's : M r' s = 2 := (M.symmetric r' s).trans (hb r' (by simp))
  have hswap : M.CommEquivalent ((a ++ b₀) ++ [r', s] ++ (r' :: (b₀.reverse ++ a.reverse)))
      ((a ++ b₀ ++ [s]) ++ [r', r'] ++ (b₀.reverse ++ a.reverse)) := by
    simpa [List.append_assoc] using CommEquivalent.of_isCommMove
      (isCommMove_iff.mpr ⟨a ++ b₀, r' :: (b₀.reverse ++ a.reverse), r', s, hr's, rfl, rfl⟩)
  have hcomm_pal := (h1.trans h2).trans hswap
  have hred_bad := (hcomm_pal.isReduced_iff cs).mp hred
  have hlen_le := cs.length_wordProd_le ((a ++ b₀ ++ [s]) ++ (b₀.reverse ++ a.reverse))
  have hprod_eq : cs.wordProd ((a ++ b₀ ++ [s]) ++ [r', r'] ++ (b₀.reverse ++ a.reverse)) =
      cs.wordProd ((a ++ b₀ ++ [s]) ++ (b₀.reverse ++ a.reverse)) := by
    simp [cs.wordProd_append, cs.wordProd_cons]
  rw [CoxeterSystem.IsReduced, hprod_eq] at hred_bad
  simp only [List.length_append, List.length_cons, List.length_nil] at hred_bad hlen_le
  omega

private lemma prefix_not_comm_of_unique_isRightDescent {pre : List B} {s : B}
    (hred : cs.IsReduced (pre ++ [s]))
    (huniq : ∀ r : B, cs.IsRightDescent (cs.wordProd (pre ++ [s])) r → r = s)
    (u : List B) (hu : M.CommEquivalent pre u) (u' : List B) (a : B) (hu_eq : u = u' ++ [a]) :
    M a s ≠ 2 := by
  intro hMas
  have hcomm₁ : M.CommEquivalent (pre ++ [s]) (u' ++ [a, s]) := by
    simpa [hu_eq, List.append_assoc] using hu.append_right [s]
  have hcomm₂ : M.CommEquivalent (u' ++ [a, s]) (u' ++ [s, a]) :=
    .of_isCommMove (isCommMove_iff.mpr ⟨u', [], a, s, hMas, by simp, by simp⟩)
  have hred' : cs.IsReduced (u' ++ [s, a]) := ((hcomm₁.trans hcomm₂).isReduced_iff cs).mp hred
  have hprod' : cs.wordProd (u' ++ [s, a]) = cs.wordProd (pre ++ [s]) :=
    ((hcomm₁.trans hcomm₂).wordProd_eq cs).symm
  have ha_desc : cs.IsRightDescent (cs.wordProd (pre ++ [s])) a := by
    have hred'' : cs.IsReduced ((u' ++ [s]) ++ [a]) := by simpa [List.append_assoc] using hred'
    have hprod'' : cs.wordProd ((u' ++ [s]) ++ [a]) = cs.wordProd (pre ++ [s]) := by
      simpa [List.append_assoc] using hprod'
    rw [cs.isRightDescent_iff, ← hprod'', hred''.eq, List.length_append, List.length_singleton,
      cs.wordProd_append, cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one,
      (isReduced_append_left hred'').eq]
  have has : a = s := huniq a ha_desc
  subst has
  simp at hMas

private lemma suffix_reverse_not_comm_of_unique_isRightDescent {pre : List B} {s : B}
    (hred : cs.IsReduced (pre ++ [s]))
    (huniq : ∀ r : B, cs.IsRightDescent (cs.wordProd (pre ++ [s])) r → r = s)
    (v : List B) (hv : M.CommEquivalent pre.reverse v) (a : B) (v' : List B)
    (hv_eq : v = a :: v') : M s a ≠ 2 := by
  intro hMsa
  have hv_rev : M.CommEquivalent pre (v'.reverse ++ [a]) := by
    simpa [hv_eq] using hv.reverse
  exact prefix_not_comm_of_unique_isRightDescent hred huniq (v'.reverse ++ [a]) hv_rev
    v'.reverse a rfl ((M.symmetric a s).trans hMsa)

private lemma exists_commEquivalent_dup_of_not_isReduced (hM : M.IsRightAngled) :
    ∀ {ω : List B}, ¬ cs.IsReduced ω →
      ∃ (p q : List B) (a : B), M.CommEquivalent ω (p ++ [a, a] ++ q)
  | [], hnot => False.elim (hnot (by simp [CoxeterSystem.IsReduced]))
  | b :: σ, hnot => by
    by_cases hσ : cs.IsReduced σ
    · have hb_desc : cs.IsLeftDescent (cs.wordProd σ) b := by
        by_contra hb
        exact hnot (cs.isReduced_cons_of_not_isLeftDescent hb hσ rfl)
      obtain ⟨suf, hsuf_red, hsuf_prod⟩ := cs.exists_isReduced (cs.simple b * cs.wordProd σ)
      have hlen := cs.isLeftDescent_iff.mp hb_desc
      have hprod' : cs.wordProd (b :: suf) = cs.wordProd σ := by
        rw [cs.wordProd_cons, ← hsuf_prod, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      have hred' : cs.IsReduced (b :: suf) := by
        rw [CoxeterSystem.IsReduced, hprod', List.length_cons, ← hsuf_red.eq, ← hsuf_prod, hlen]
      have hcomm := cs.isFullyCommutative_iff.mp (hM.isFullyCommutative cs (cs.wordProd σ))
        σ (b :: suf) hσ hred' rfl hprod'
      exact ⟨[], suf, b, by simpa using hcomm.cons b⟩
    · obtain ⟨p, q, a, hcomm⟩ := exists_commEquivalent_dup_of_not_isReduced hM hσ
      exact ⟨b :: p, q, a, by simpa using hcomm.cons b⟩

/-- In a right-angled Coxeter system, for any reduced expression
`pre ++ [(cs.heap w).label q]` of `principalIdealElement hw q`, the palindromic expression
`pre ++ [(cs.heap w).label q] ++ pre.reverse` for `principalReflection hw q` is reduced. -/
theorem isReduced_palindromic_principalReflection (hM : IsRightAngledCoxeterSystem cs) {w : W}
    (hw : cs.IsFullyCommutative w) (q : cs.heap w) {pre : List B}
    (hred : cs.IsReduced (pre ++ [(cs.heap w).label q]))
    (hprod : cs.wordProd (pre ++ [(cs.heap w).label q]) = principalIdealElement hw q) :
    cs.IsReduced (pre ++ [(cs.heap w).label q] ++ pre.reverse) := by
  have hM' : M.IsRightAngled := isRightAngledCoxeterSystem_iff.mp hM
  by_contra hnot
  set s := (cs.heap w).label q
  have huniq : ∀ r : B, cs.IsRightDescent (cs.wordProd (pre ++ [s])) r → r = s := by
    intro r hr; rw [hprod] at hr
    exact (isRightDescent_principalIdealElement_iff hw q r).mp hr
  obtain ⟨p, q_suf, a, hcomm⟩ := exists_commEquivalent_dup_of_not_isReduced hM' hnot
  obtain ⟨u, v, heq, hu, hv⟩ := commEquivalent_split_middle
    (prefix_not_comm_of_unique_isRightDescent hred huniq)
    (suffix_reverse_not_comm_of_unique_isRightDescent hred huniq) hcomm
  have hpre_red : cs.IsReduced pre := isReduced_append_left hred
  have hu_red : cs.IsReduced u := (hu.isReduced_iff cs).mp hpre_red
  have hv_red : cs.IsReduced v := (hv.isReduced_iff cs).mp hpre_red.reverse
  have not_red_ss : ∀ w : List B, M.CommEquivalent pre (w ++ [s]) → False := by
    intro w hw'
    have hcomm_ss : M.CommEquivalent (pre ++ [s]) (w ++ [s, s]) := by
      simpa [List.append_assoc] using hw'.append_right [s]
    have hred_ss := (hcomm_ss.isReduced_iff cs).mp hred
    have hlen_le := cs.length_wordProd_le w
    have hprod_eq : cs.wordProd (w ++ [s, s]) = cs.wordProd w := by
      simp [cs.wordProd_append, cs.wordProd_cons]
    rw [CoxeterSystem.IsReduced, hprod_eq] at hred_ss
    simp only [List.length_append, List.length_cons, List.length_nil] at hred_ss
    omega
  rcases append_singleton_append_eq_append_pair_append heq.symm with
    ⟨u', rfl, rfl⟩ | ⟨hu_eq, has, -⟩ | ⟨-, has, hv_eq⟩ | ⟨v', rfl, rfl⟩
  · have hlen_le := cs.length_wordProd_le (p ++ u')
    have hprod_eq : cs.wordProd (p ++ [a, a] ++ u') = cs.wordProd (p ++ u') := by
      simp [cs.wordProd_append, cs.wordProd_cons]
    rw [CoxeterSystem.IsReduced, hprod_eq] at hu_red
    simp only [List.length_append, List.length_cons, List.length_nil] at hu_red hlen_le
    omega
  · exact not_red_ss p (by simpa [hu_eq, has] using hu)
  · exact not_red_ss q_suf.reverse (by simpa [hv_eq, has] using hv.reverse)
  · have hlen_le := cs.length_wordProd_le (v' ++ q_suf)
    have hprod_eq : cs.wordProd (v' ++ [a, a] ++ q_suf) = cs.wordProd (v' ++ q_suf) := by
      simp [cs.wordProd_append, cs.wordProd_cons]
    rw [CoxeterSystem.IsReduced, hprod_eq] at hv_red
    simp only [List.length_append, List.length_cons, List.length_nil] at hv_red hlen_le
    omega

/-- In a right-angled Coxeter system, if two reduced palindromic expressions
`pre₁ ++ [s₁] ++ pre₁.reverse` and `pre₂ ++ [s₂] ++ pre₂.reverse` multiply to the same element,
then `s₁ = s₂` and `cs.wordProd (pre₁ ++ [s₁]) = cs.wordProd (pre₂ ++ [s₂])`. -/
theorem wordProd_prefix_eq_of_palindromic_isReduced (hM : IsRightAngledCoxeterSystem cs)
    {pre₁ pre₂ : List B} {s₁ s₂ : B}
    (hred₁ : cs.IsReduced (pre₁ ++ [s₁] ++ pre₁.reverse))
    (hred₂ : cs.IsReduced (pre₂ ++ [s₂] ++ pre₂.reverse))
    (hprod : cs.wordProd (pre₁ ++ [s₁] ++ pre₁.reverse) =
      cs.wordProd (pre₂ ++ [s₂] ++ pre₂.reverse)) :
    s₁ = s₂ ∧ cs.wordProd (pre₁ ++ [s₁]) = cs.wordProd (pre₂ ++ [s₂]) := by
  have hM' : M.IsRightAngled := isRightAngledCoxeterSystem_iff.mp hM
  have hconj : cs.wordProd pre₁ * cs.simple s₁ * (cs.wordProd pre₁)⁻¹ =
      cs.wordProd pre₂ * cs.simple s₂ * (cs.wordProd pre₂)⁻¹ := by
    have hp := hprod
    rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append,
      cs.wordProd_singleton, cs.wordProd_singleton, wordProd_reverse_eq_inv,
      wordProd_reverse_eq_inv] at hp
    exact hp
  have hs_eq : s₁ = s₂ := hM'.eq_of_conj_simple_eq cs hconj
  subst hs_eq
  refine ⟨rfl, ?_⟩
  have hlen_eq : pre₁.length = pre₂.length := by
    have h1 := hred₁.eq
    have h2 := hred₂.eq
    rw [hprod] at h1
    simp only [List.length_append, List.length_singleton, List.length_reverse] at h1 h2
    omega
  have hpre₁_s_red : cs.IsReduced (pre₁ ++ [s₁]) := isReduced_append_left hred₁
  have huniq : ∀ r : B, cs.IsRightDescent (cs.wordProd (pre₁ ++ [s₁])) r → r = s₁ :=
    fun r hr ↦ unique_isRightDescent_prefix_of_isReduced_palindromic hM' hred₁ hr
  have hcomm := cs.isFullyCommutative_iff.mp
    (hM'.isFullyCommutative cs (cs.wordProd (pre₁ ++ [s₁] ++ pre₁.reverse)))
    (pre₁ ++ [s₁] ++ pre₁.reverse) (pre₂ ++ [s₁] ++ pre₂.reverse) hred₁ hred₂ rfl hprod.symm
  obtain ⟨u, v, heq, hu, -⟩ := commEquivalent_split_middle
    (prefix_not_comm_of_unique_isRightDescent hpre₁_s_red huniq)
    (suffix_reverse_not_comm_of_unique_isRightDescent hpre₁_s_red huniq) hcomm
  have hu_len : u.length = pre₂.length := hu.length_eq.symm.trans hlen_eq
  have heq' : u ++ ([s₁] ++ v) = pre₂ ++ ([s₁] ++ pre₂.reverse) := by
    simpa [List.append_assoc] using heq.symm
  have hu_eq : u = pre₂ := (List.append_inj heq' hu_len).1
  have hu' : M.CommEquivalent pre₁ pre₂ := hu_eq ▸ hu
  rw [cs.wordProd_append, cs.wordProd_append, hu'.wordProd_eq cs]

/-! ### Proposition 2.26: Left inversions of right weak meets in right-angled systems -/

/-- In a right-angled Coxeter system, the left reflection inversion set of the right weak meet
`cs.rightWeakInf x y` equals `cs.leftInversions x ∩ cs.leftInversions y`. -/
theorem leftInversions_rightWeakInf (hM : IsRightAngledCoxeterSystem cs) (x y : W) :
    cs.leftInversions (cs.rightWeakInf x y) = cs.leftInversions x ∩ cs.leftInversions y := by
  have hM' : M.IsRightAngled := isRightAngledCoxeterSystem_iff.mp hM
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.subset_inter
      (cs.rightWeakLE_iff_leftInversions_subset.mp (cs.rightWeakInf_le_left x y))
      (cs.rightWeakLE_iff_leftInversions_subset.mp (cs.rightWeakInf_le_right x y))
  · rintro t ⟨htx, hty⟩
    have hx := hM'.isFullyCommutative cs x
    have hy := hM'.isFullyCommutative cs y
    let q₁ : cs.heap x := (principalReflectionEquiv hM hx).symm ⟨t, htx⟩
    let q₂ : cs.heap y := (principalReflectionEquiv hM hy).symm ⟨t, hty⟩
    have hq₁ : principalReflection hx q₁ = t :=
      congrArg Subtype.val ((principalReflectionEquiv hM hx).apply_symm_apply ⟨t, htx⟩)
    have hq₂ : principalReflection hy q₂ = t :=
      congrArg Subtype.val ((principalReflectionEquiv hM hy).apply_symm_apply ⟨t, hty⟩)
    obtain ⟨ω₁, hω₁_red, hω₁_prod⟩ := cs.exists_isReduced (principalIdealElement hx q₁)
    obtain ⟨ω₂, hω₂_red, hω₂_prod⟩ := cs.exists_isReduced (principalIdealElement hy q₂)
    obtain ⟨pre₁, rfl⟩ := exists_concat_label_of_isReduced_principalIdealElement hx q₁ hω₁_red
      hω₁_prod.symm
    obtain ⟨pre₂, rfl⟩ := exists_concat_label_of_isReduced_principalIdealElement hy q₂ hω₂_red
      hω₂_prod.symm
    have hpal₁_red := isReduced_palindromic_principalReflection hM hx q₁ hω₁_red hω₁_prod.symm
    have hpal₂_red := isReduced_palindromic_principalReflection hM hy q₂ hω₂_red hω₂_prod.symm
    have hpal₁_prod : cs.wordProd (pre₁ ++ [(cs.heap x).label q₁] ++ pre₁.reverse) = t :=
      (principalReflection_eq_wordProd_palindromic hx q₁ hω₁_prod.symm).symm.trans hq₁
    have hpal₂_prod : cs.wordProd (pre₂ ++ [(cs.heap y).label q₂] ++ pre₂.reverse) = t :=
      (principalReflection_eq_wordProd_palindromic hy q₂ hω₂_prod.symm).symm.trans hq₂
    have hz_eq : principalIdealElement hx q₁ = principalIdealElement hy q₂ := by
      rw [hω₁_prod, hω₂_prod]
      exact (wordProd_prefix_eq_of_palindromic_isReduced hM hpal₁_red hpal₂_red
        (hpal₁_prod.trans hpal₂_prod.symm)).2
    have hz_le : cs.RightWeakLE (principalIdealElement hx q₁) (cs.rightWeakInf x y) :=
      cs.le_rightWeakInf (principalIdealElement_rightWeakLE hx q₁)
        (hz_eq ▸ principalIdealElement_rightWeakLE hy q₂)
    exact cs.rightWeakLE_iff_leftInversions_subset.mp hz_le
      (hq₁ ▸ principalReflection_mem_leftInversions_idealElement hx q₁)

end MeetIntersection

/-! ### Theorem 1.5: Characterization of right-angled Coxeter systems via meet intersection -/

/-- A map `N : G → Set G` satisfies the *meet intersection condition* if for all `x, y : G`, there
exists a unique `z : G` such that `N z = N x ∩ N y`. -/
def MeetIntersectionCondition {G : Type*} (N : G → Set G) : Prop :=
  ∀ x y : G, ∃! z : G, N z = N x ∩ N y

theorem meetIntersectionCondition_def {G : Type*} (N : G → Set G) :
    MeetIntersectionCondition N = (∀ x y : G, ∃! z : G, N z = N x ∩ N y) := (rfl)

@[simp, grind =]
theorem meetIntersectionCondition_iff {G : Type*} {N : G → Set G} :
    MeetIntersectionCondition N ↔ ∀ x y : G, ∃! z : G, N z = N x ∩ N y := Iff.rfl

private lemma wordProd_alternatingWord_mod_two_mul {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (a b : B) {m : ℕ} (hm : 0 < m)
    (hpow : (cs.simple a * cs.simple b) ^ m = 1) (n : ℕ) :
    ∃ k < 2 * m, cs.wordProd (alternatingWord a b k) = cs.wordProd (alternatingWord a b n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 2 * m
    · exact ⟨n, hlt, rfl⟩
    · have hsub : n - 2 * m < n := by omega
      obtain ⟨k, hk, heq⟩ := ih (n - 2 * m) hsub
      refine ⟨k, hk, heq.trans ?_⟩
      conv_rhs =>
        rw [show n = (n - 2 * m) + 2 * m by omega,
          cs.wordProd_alternatingWord_add_two_mul a b hpow (n - 2 * m)]

universe u in
/-- A subset `R` of a group `G` is a right-angled Coxeter generating set if and only if `R` is a
reflection generating set of `G` and `(G, R)` admits a reflection cocycle `N : G → Set G`
satisfying the meet intersection condition. -/
theorem isRightAngledCoxeterGeneratingSet_iff {G : Type u} [Group G]
    {R : Set G} :
    IsRightAngledCoxeterGeneratingSet R ↔
      IsReflectionGeneratingSet R ∧
        ∃ N : G → Set G, IsReflectionCocycle R N ∧ MeetIntersectionCondition N := by
  rw [ReflectionSystem.isRightAngledCoxeterGeneratingSet_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, cs, hM, hs⟩
    refine ⟨cs.isReflectionGeneratingSet_of_simple_eq hs, cs.leftInversions,
      cs.isReflectionCocycle_leftInversions_of_simple_eq hs, fun x y ↦ ?_⟩
    have hM' : IsRightAngledCoxeterSystem cs := isRightAngledCoxeterSystem_iff.mpr hM
    refine ⟨cs.rightWeakInf x y, leftInversions_rightWeakInf hM' x y, fun z hz ↦ ?_⟩
    exact cs.leftInversions_injective (hz.trans (leftInversions_rightWeakInf hM' x y).symm)
  · rintro ⟨hR, N, hN, hmeet⟩
    obtain ⟨cs, hs, -, hN_eq⟩ := exists_coxeterSystem_of_isReflectionCocycle hR hN
    refine ⟨hR.coxeterMatrix, cs, ?_, hs⟩
    by_contra hnot_ra
    rw [CoxeterMatrix.isRightAngled_iff] at hnot_ra
    push Not at hnot_ra
    obtain ⟨r, s, hrs, hm2, hm0⟩ := hnot_ra
    let M := hR.coxeterMatrix
    let m := M r s
    have hm1 : m ≠ 1 := M.off_diagonal r s hrs
    have hm3 : 3 ≤ m := by dsimp [m, M] at *; omega
    let J : Set R := {r, s}
    let P := cs.parabolic J
    let csJ := cs.parabolicSystem J
    let r' : J := ⟨r, by simp [J]⟩
    let s' : J := ⟨s, by simp [J]⟩
    have hr's' : r' ≠ s' := fun h ↦ hrs (congrArg Subtype.val h)
    have hMJ_rs : (M.comap Subtype.val_injective) r' s' = m :=
      CoxeterMatrix.comap_apply M Subtype.val_injective r' s'
    have hpow_rs : (csJ.simple r' * csJ.simple s') ^ m = 1 :=
      hMJ_rs ▸ csJ.simple_mul_simple_pow r' s'
    have hpow_sr : (csJ.simple s' * csJ.simple r') ^ m = 1 :=
      hMJ_rs ▸ csJ.simple_mul_simple_pow' r' s'
    have hunivJ : ({r', s'} : Set J) = Set.univ := by
      ext ⟨x, hx⟩; simp only [J, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [r', s']
    have hfinP : Finite P := by
      let f : Fin 2 × Fin (2 * m) → P := fun ⟨b, k⟩ ↦
        if b = 0 then csJ.wordProd (alternatingWord r' s' k.1)
        else csJ.wordProd (alternatingWord s' r' k.1)
      refine Finite.of_surjective f fun u ↦ ?_
      have hu_mem : u ∈ csJ.parabolic {r', s'} := by
        rw [hunivJ, csJ.parabolic_univ]; exact Subgroup.mem_top u
      rcases csJ.wordProd_alternatingWord_eq_of_mem_parabolic_pair hu_mem with h1 | h2
      · obtain ⟨k, hk, heq⟩ := wordProd_alternatingWord_mod_two_mul csJ r' s' (by omega) hpow_rs
          (csJ.length u)
        exact ⟨⟨0, ⟨k, hk⟩⟩, by simp [f, heq, h1]⟩
      · obtain ⟨k, hk, heq⟩ := wordProd_alternatingWord_mod_two_mul csJ s' r' (by omega) hpow_sr
          (csJ.length u)
        exact ⟨⟨1, ⟨k, hk⟩⟩, by simp [f, heq, h2]⟩
    have : Finite P := hfinP
    let w₀ : P := csJ.longestElement
    have hred_m : csJ.IsReduced (alternatingWord r' s' m) :=
      csJ.isReduced_alternatingWord (Or.inl hMJ_rs.symm.le)
    have hw₀_len : 3 ≤ csJ.length w₀ := by
      have hle := csJ.length_le_length_longestElement (csJ.wordProd (alternatingWord r' s' m))
      rw [hred_m.eq, CoxeterSystem.length_alternatingWord] at hle
      exact hm3.trans hle
    let x : P := csJ.simple r' * w₀
    let y : P := csJ.simple s' * w₀
    have hinv_x : csJ.leftInversions x = {t : P | csJ.IsReflection t} \ {csJ.simple r'} := by
      rw [csJ.leftInversions_mul_longestElement (csJ.simple r'), csJ.leftInversions_simple]
    have hinv_y : csJ.leftInversions y = {t : P | csJ.IsReflection t} \ {csJ.simple s'} := by
      rw [csJ.leftInversions_mul_longestElement (csJ.simple s'), csJ.leftInversions_simple]
    have hinv_inter : csJ.leftInversions x ∩ csJ.leftInversions y =
        {t : P | csJ.IsReflection t} \ {csJ.simple r', csJ.simple s'} := by
      rw [hinv_x, hinv_y]
      ext t
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      tauto
    have hne_inter : (csJ.leftInversions x ∩ csJ.leftInversions y).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      rw [hinv_inter, Set.sdiff_eq_empty] at hempty
      have hcard_le := Set.ncard_le_ncard hempty (Set.toFinite _)
      have hpair_le : ({csJ.simple r', csJ.simple s'} : Set P).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      rw [← csJ.length_longestElement] at hcard_le
      have hlen_w₀ : csJ.length w₀ = csJ.length csJ.longestElement := rfl
      omega
    obtain ⟨t₀, ht₀⟩ := hne_inter
    have hlift : ∀ {t u : P}, t ∈ csJ.leftInversions u → t.1 ∈ cs.leftInversions u.1 := by
      intro t u ht
      rw [csJ.mem_leftInversions] at ht
      rw [cs.mem_leftInversions]
      obtain ⟨g, i, hg⟩ := ht.1
      refine ⟨⟨g.1, i.1, ?_⟩, ?_⟩
      · have := congrArg Subtype.val hg
        simpa [csJ, cs.parabolicSystem_simple] using this
      · have hlen := ht.2
        simpa [csJ, cs.parabolicSystem_length] using hlen
    obtain ⟨z, hz_eq, -⟩ := hmeet x.1 y.1
    rw [hN_eq] at hz_eq
    have hzP : z ∈ P := by
      have hsub : cs.leftInversions z ⊆ cs.leftInversions x.1 := hz_eq ▸ Set.inter_subset_left
      have hproj_inv : cs.leftInversions (cs.parabolicProj J z) = cs.leftInversions z := by
        rw [cs.leftInversions_parabolicProj]
        exact Set.inter_eq_left.mpr (hsub.trans (cs.leftInversions_subset_parabolic x.2))
      rw [← cs.leftInversions_injective hproj_inv]
      exact cs.parabolicProj_mem J z
    let zP : P := ⟨z, hzP⟩
    have hzP_ne : zP ≠ 1 := by
      intro h1
      have hz1 : z = 1 := congrArg Subtype.val h1
      have ht₀_mem : t₀.1 ∈ cs.leftInversions z := hz_eq ▸ ⟨hlift ht₀.1, hlift ht₀.2⟩
      rw [hz1, cs.leftInversions_one] at ht₀_mem
      exact ht₀_mem
    obtain ⟨i', hi'⟩ := csJ.exists_leftDescent_of_ne_one hzP_ne
    have hi'_mem : csJ.simple i' ∈ csJ.leftInversions zP :=
      csJ.mem_leftInversions.mpr ((csJ.isLeftInversion_simple_iff_isLeftDescent zP i').mpr hi')
    have hi'_amb : cs.simple i'.1 ∈ cs.leftInversions x.1 ∩ cs.leftInversions y.1 := by
      rw [← hz_eq]
      have hmem := hlift hi'_mem
      simpa [csJ, cs.parabolicSystem_simple] using hmem
    have hi'_xy : csJ.simple i' ∈ csJ.leftInversions x ∩ csJ.leftInversions y := by
      refine ⟨?_, ?_⟩
      · rw [csJ.mem_leftInversions, csJ.isLeftInversion_simple_iff_isLeftDescent,
          csJ.isLeftDescent_iff]
        have hx_desc := cs.isLeftDescent_iff.mp
          ((cs.isLeftInversion_simple_iff_isLeftDescent x.1 i'.1).mp
            (cs.mem_leftInversions.mp hi'_amb.1))
        simpa [csJ, cs.parabolicSystem_length, cs.parabolicSystem_simple] using hx_desc
      · rw [csJ.mem_leftInversions, csJ.isLeftInversion_simple_iff_isLeftDescent,
          csJ.isLeftDescent_iff]
        have hy_desc := cs.isLeftDescent_iff.mp
          ((cs.isLeftInversion_simple_iff_isLeftDescent y.1 i'.1).mp
            (cs.mem_leftInversions.mp hi'_amb.2))
        simpa [csJ, cs.parabolicSystem_length, cs.parabolicSystem_simple] using hy_desc
    rw [hinv_inter, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hi'_xy
    have hi'_memJ : i'.1 = r ∨ i'.1 = s := i'.2
    rcases hi'_memJ with hir | his
    · exact hi'_xy.2 (Or.inl (congrArg csJ.simple (Subtype.ext hir)))
    · exact hi'_xy.2 (Or.inr (congrArg csJ.simple (Subtype.ext his)))

section ConcreteWitnesses

open CoxeterMatrix CoxeterSystem

/-- Concrete non-abelian positive witness (infinite dihedral group `D_∞`): for the canonical
right-angled Coxeter system `cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem` on `Fin 2`,
`cs` is non-abelian, `Set.range cs.simple` is a right-angled Coxeter generating set, and
`cs.leftInversions` satisfies `MeetIntersectionCondition`. -/
theorem infiniteDihedral_concrete_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    IsRightAngledCoxeterSystem cs ∧
      cs.simple 0 * cs.simple 1 ≠ cs.simple 1 * cs.simple 0 ∧
      IsRightAngledCoxeterGeneratingSet (Set.range cs.simple) ∧
      MeetIntersectionCondition cs.leftInversions := by
  dsimp only
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hM' : CoxeterMatrix.infiniteDihedral.IsRightAngled := by
    rw [CoxeterMatrix.isRightAngled_iff]
    intro i j hij
    right
    rw [CoxeterMatrix.infiniteDihedral_apply, ite_eq_right hij]
  have hM : IsRightAngledCoxeterSystem cs := isRightAngledCoxeterSystem_iff.mpr hM'
  refine ⟨hM, ?_, ?_, ?_⟩
  · let σ₀ : Equiv.Perm ℤ :=
      ⟨fun n ↦ -n, fun n ↦ -n, fun _ ↦ neg_neg _, fun _ ↦ neg_neg _⟩
    let σ₁ : Equiv.Perm ℤ :=
      ⟨fun n ↦ 1 - n, fun n ↦ 1 - n, fun _ ↦ sub_sub_cancel 1 _, fun _ ↦ sub_sub_cancel 1 _⟩
    let f : Fin 2 → Equiv.Perm ℤ := fun i ↦ if i = 0 then σ₀ else σ₁
    have hf : CoxeterMatrix.infiniteDihedral.IsLiftable f := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [CoxeterMatrix.infiniteDihedral.diagonal i, pow_one]
        fin_cases i
        · ext n; simp [f, σ₀]
        · ext n; simp [f, σ₁]
      · have h0 : CoxeterMatrix.infiniteDihedral i j = 0 := by
          rw [CoxeterMatrix.infiniteDihedral_apply, ite_eq_right hij]
        rw [h0, pow_zero]
    let φ : CoxeterMatrix.infiniteDihedral.Group →* Equiv.Perm ℤ := cs.lift ⟨f, hf⟩
    intro hcomm
    have h0 := congrArg (fun g : CoxeterMatrix.infiniteDihedral.Group ↦ φ g 0) hcomm
    rw [map_mul, map_mul, cs.lift_apply_simple hf 0, cs.lift_apply_simple hf 1] at h0
    have hL : (f 0 * f 1) 0 = (-1 : ℤ) := by simp [f, σ₀, σ₁]
    have hR : (f 1 * f 0) 0 = (1 : ℤ) := by simp [f, σ₀, σ₁]
    rw [hL, hR] at h0
    omega
  · rw [ReflectionSystem.isRightAngledCoxeterGeneratingSet_iff_exists]
    let e : Fin 2 ≃ Set.range cs.simple := Equiv.ofInjective cs.simple cs.simple_injective
    refine ⟨CoxeterMatrix.infiniteDihedral.reindex e, cs.reindex e, hM'.reindex e, fun s ↦ ?_⟩
    rw [cs.reindex_simple]
    exact Equiv.apply_ofInjective_symm cs.simple_injective s
  · intro x y
    refine ⟨cs.rightWeakInf x y, leftInversions_rightWeakInf hM x y, fun z hz ↦ ?_⟩
    exact cs.leftInversions_injective (hz.trans (leftInversions_rightWeakInf hM x y).symm)

/-- Concrete negative witness on `I₂(3) ≅ S₃` (`(CoxeterMatrix.I 1).toCoxeterSystem`):
the distinct simple reflections `cs.simple 0` and `cs.simple 1` are conjugate via
`cs.simple 0 * cs.simple 1`, hence `Set.range cs.simple` is not a right-angled Coxeter
generating set, and `cs.leftInversions` fails `MeetIntersectionCondition`. -/
theorem dihedralThree_not_meetIntersection :
    let cs := (CoxeterMatrix.I 1).toCoxeterSystem
    IsConj (cs.simple 0) (cs.simple 1) ∧
      cs.simple 0 ≠ cs.simple 1 ∧
      ¬ IsRightAngledCoxeterGeneratingSet (Set.range cs.simple) ∧
      ¬ MeetIntersectionCondition cs.leftInversions := by
  dsimp only
  let cs := (CoxeterMatrix.I 1).toCoxeterSystem
  have hM01 : CoxeterMatrix.I 1 0 1 = 3 := by decide
  have hpow : (cs.simple 0 * cs.simple 1) ^ 3 = 1 :=
    hM01 ▸ cs.simple_mul_simple_pow 0 1
  have hconj : IsConj (cs.simple 0) (cs.simple 1) := by
    refine isConj_iff.mpr ⟨cs.simple 0 * cs.simple 1, ?_⟩
    have h3 : (cs.simple 0 * cs.simple 1) ^ 2 * (cs.simple 0 * cs.simple 1) = 1 := by
      simpa [pow_succ] using hpow
    have hmul : (cs.simple 0 * cs.simple 1) * cs.simple 0 * (cs.simple 0 * cs.simple 1)⁻¹ =
        (cs.simple 0 * cs.simple 1) ^ 2 * cs.simple 0 := by
      rw [mul_inv_rev, cs.inv_simple, cs.inv_simple, sq]
      simp [mul_assoc]
    rw [hmul]
    calc
      (cs.simple 0 * cs.simple 1) ^ 2 * cs.simple 0
          = ((cs.simple 0 * cs.simple 1) ^ 2 * (cs.simple 0 * cs.simple 1)) * cs.simple 1 := by
            simp [mul_assoc]
      _ = cs.simple 1 := by rw [h3, one_mul]
  have hne : cs.simple 0 ≠ cs.simple 1 := cs.simple_injective.ne (by decide)
  have hnot_racs : ¬ IsRightAngledCoxeterGeneratingSet (Set.range cs.simple) := by
    intro h
    rw [ReflectionSystem.isRightAngledCoxeterGeneratingSet_iff_exists] at h
    obtain ⟨M', cs', hM', hs'⟩ := h
    let i₀ : Set.range cs.simple := ⟨cs.simple 0, ⟨0, rfl⟩⟩
    let i₁ : Set.range cs.simple := ⟨cs.simple 1, ⟨1, rfl⟩⟩
    have hconj' : IsConj (cs'.simple i₀) (cs'.simple i₁) := by
      simpa [i₀, i₁, hs' i₀, hs' i₁] using hconj
    have heq : i₀ = i₁ := (hM'.simple_isConj_iff cs').mp hconj'
    exact hne (congrArg Subtype.val heq)
  refine ⟨hconj, hne, hnot_racs, fun hmeet ↦ hnot_racs ?_⟩
  exact isRightAngledCoxeterGeneratingSet_iff.mpr
    ⟨cs.isReflectionGeneratingSet_range_simple, cs.leftInversions,
      cs.isReflectionCocycle_leftInversions_range_simple, hmeet⟩

end ConcreteWitnesses

end Papers.arxiv_2606_21104
