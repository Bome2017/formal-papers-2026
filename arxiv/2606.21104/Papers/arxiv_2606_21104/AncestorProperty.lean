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
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import Papers.arxiv_2606_21104.HeapOrderIdeals

/-!
# The Ancestor Property for Fully Commutative Elements and Right-Angled Coxeter Systems

This module formalizes Propositions 2.17–2.18, Theorem 1.2, and Corollary 1.3 of Harrison Gimenez,
*"On the Weak Right Order of Right-Angled Coxeter Systems"* (`arXiv:2606.21104`), establishing
that every non-identity fully commutative element in an arbitrary Coxeter system—and hence every
non-identity element in a right-angled Coxeter system—satisfies the Hart–Rowley ancestor property.

## Main declarations

* `Papers.arxiv_2606_21104.isLUB_rightWeak_of_heapIso_union`,
  `Papers.arxiv_2606_21104.rightWeakBddSup_eq_of_heapIso_union`: characterization of the right
  weak join `x ∨ y` as the fully commutative element whose labeled heap is covered by the order
  ideals realizing `x` and `y`.
* `Papers.arxiv_2606_21104.rightWeakJoin_involution`,
  `Papers.arxiv_2606_21104.rightWeakBddSup_sq_eq_one`: the right weak join of two involutions
  bounded above by a fully commutative element is again an involution.
* `Papers.arxiv_2606_21104.hasAncestorProperty_of_isFullyCommutative`: every non-identity fully
  commutative element in an arbitrary Coxeter system satisfies the Hart–Rowley ancestor property.
* `Papers.arxiv_2606_21104.hasAncestorProperty_of_isRightAngled`: every non-identity element in
  a right-angled Coxeter system satisfies the ancestor property.
* `Papers.arxiv_2606_21104.infDihedral_nonabelian_rightAngled_witness`: concrete non-abelian
  right-angled Coxeter witness on canonical `CoxeterMatrix.infiniteDihedral` (`D_∞` on `Fin 2`)
  verifying the right-angled ancestor theorem.

## Source correspondence

* Proposition 2.17: `isLUB_rightWeak_of_heapIso_union`,
  `rightWeakBddSup_eq_of_heapIso_union`.
* Proposition 2.18: `rightWeakJoin_involution`,
  `rightWeakBddSup_sq_eq_one`.
* Theorem 1.2: `hasAncestorProperty_of_isFullyCommutative`.
* Corollary 1.3: `hasAncestorProperty_of_isRightAngled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21104

open CoxeterMatrix CoxeterSystem LabeledHeap

section AncestorProperty

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Auxiliary subheap, descent, and involution lemmas -/

private lemma rightDescent_and_le_mul_simple_of_rightWeakLE {z w : W}
    (hzw : cs.RightWeakLE z w) {s : B} (hs : cs.IsRightDescent (z⁻¹ * w) s) :
    cs.IsRightDescent w s ∧ cs.RightWeakLE z (w * cs.simple s) := by
  have hsum := cs.rightWeakLE_iff.mp hzw
  have h1 := cs.isRightDescent_iff.mp hs
  have hws_desc : cs.IsRightDescent w s := by
    rw [cs.isRightDescent_iff]
    have htri1 : cs.length (w * cs.simple s) ≤
        cs.length z + cs.length (z⁻¹ * w * cs.simple s) := by
      simpa [mul_assoc] using cs.length_mul_le z (z⁻¹ * w * cs.simple s)
    have htri2 : cs.length w ≤ cs.length (w * cs.simple s) + 1 := by
      have := cs.length_mul_le (w * cs.simple s) (cs.simple s)
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_simple] at this
      exact this
    omega
  refine ⟨hws_desc, ?_⟩
  rw [cs.rightWeakLE_iff]
  have h2 := cs.isRightDescent_iff.mp hws_desc
  have hassoc : z⁻¹ * (w * cs.simple s) = z⁻¹ * w * cs.simple s := by group
  rw [hassoc]
  omega

private lemma lift_isLowerSet_compl_singleton {w : W} {q : cs.heap w} (hq_max : IsMax q)
    {u : W} (e : HeapIso (cs.heap u) ((cs.heap w).subheap {q}ᶜ))
    {K' : Set (cs.heap u)} (hK' : IsLowerSet K') :
    IsLowerSet (Subtype.val '' (e '' K')) ∧
      q ∉ (Subtype.val '' (e '' K')) ∧
      Nonempty (HeapIso ((cs.heap u).subheap K')
        ((cs.heap w).subheap (Subtype.val '' (e '' K')))) := by
  let K : Set (cs.heap w) := Subtype.val '' (e '' K')
  have hI_compl : IsLowerSet ({q}ᶜ : Set (cs.heap w)) := hq_max.isLowerSet_compl_singleton
  have hK : IsLowerSet K := by
    rintro a b hab ⟨y, ⟨z, hzK', rfl⟩, rfl⟩
    have hb_ne : b ≠ q := fun hbq ↦ hI_compl (hbq ▸ hab) (e z).2 rfl
    have hle_sub : (⟨b, hb_ne⟩ : (cs.heap w).subheap {q}ᶜ) ≤ e z := hab
    refine ⟨⟨b, hb_ne⟩, ⟨e.symm ⟨b, hb_ne⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
    exact hK' (by simpa using e.symm.le_iff_le.mpr hle_sub) hzK'
  have hq_not_K : q ∉ K := by
    rintro ⟨y, -, hyq⟩; exact y.2 hyq
  have hsub_iso : HeapIso (((cs.heap w).subheap {q}ᶜ).subheap (e '' K'))
      ((cs.heap w).subheap K) :=
    (cs.heap w).subheapSubheapIso {q}ᶜ (e '' K')
  have hrest : HeapIso ((cs.heap u).subheap K')
      (((cs.heap w).subheap {q}ᶜ).subheap (e '' K')) :=
    e.restrictSubheap K' (e '' K') fun z ↦
      ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w', hw', heq⟩ ↦ e.toOrderIso.injective heq ▸ hw'⟩
  exact ⟨hK, hq_not_K, ⟨hrest.trans hsub_iso⟩⟩

private lemma exists_isMax_of_finite {P : Type*} [PartialOrder P] [Finite P] [Nonempty P] :
    ∃ q : P, IsMax q := by
  classical
  cases nonempty_fintype P
  obtain ⟨q, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun x : P ↦ (Finset.univ.filter fun z : P ↦ z ≤ x).card) Finset.univ_nonempty
  refine ⟨q, fun y hqy ↦ ?_⟩
  have hsub : (Finset.univ.filter fun z : P ↦ z ≤ q) ⊆
      (Finset.univ.filter fun z : P ↦ z ≤ y) := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hqy⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmax y (Finset.mem_univ y))
  have hy_mem : y ∈ (Finset.univ.filter fun z : P ↦ z ≤ q) :=
    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  exact (Finset.mem_filter.mp hy_mem).2

private lemma isLeftDescent_iff_isRightDescent_of_mul_self {x : W} (hx2 : x * x = 1) (s : B) :
    cs.IsLeftDescent x s ↔ cs.IsRightDescent x s := by
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hinv : (x * cs.simple s)⁻¹ = cs.simple s * x := by
    rw [mul_inv_rev, cs.inv_simple, hxinv]
  rw [cs.isLeftDescent_iff, cs.isRightDescent_iff, ← hinv, cs.length_inv]

private lemma simple_mul_conj_mul_self_eq_one {x : W} (hx2 : x * x = 1) (s : B) :
    (cs.simple s * x * cs.simple s) * (cs.simple s * x * cs.simple s) = 1 := by
  calc (cs.simple s * x * cs.simple s) * (cs.simple s * x * cs.simple s)
    _ = cs.simple s * x * (cs.simple s * cs.simple s) * x * cs.simple s := by group
    _ = cs.simple s * (x * x) * cs.simple s := by rw [cs.simple_mul_simple_self]; group
    _ = 1 := by rw [hx2]; simp

private lemma mul_self_eq_one_of_simple_conj {z : W} {s : B}
    (h : (cs.simple s * z * cs.simple s) * (cs.simple s * z * cs.simple s) = 1) :
    z * z = 1 := by
  have h1 : cs.simple s * (z * z) * cs.simple s = 1 := by
    calc cs.simple s * (z * z) * cs.simple s
      _ = cs.simple s * z * (cs.simple s * cs.simple s) * z * cs.simple s := by
          rw [cs.simple_mul_simple_self]; group
      _ = (cs.simple s * z * cs.simple s) * (cs.simple s * z * cs.simple s) := by group
      _ = 1 := h
  have h2 := congrArg (fun g ↦ cs.simple s * g * cs.simple s) h1
  simp only [mul_one, cs.simple_mul_simple_self] at h2
  calc z * z
    _ = (cs.simple s * cs.simple s) * (z * z) * (cs.simple s * cs.simple s) := by
        rw [cs.simple_mul_simple_self, one_mul, mul_one]
    _ = cs.simple s * (cs.simple s * (z * z) * cs.simple s) * cs.simple s := by group
    _ = 1 := by rw [h1]; simp

private lemma card_compl_pair {α : Type*} [Fintype α] {p q : α} (hpq : p ≠ q) :
    Nat.card ({p, q}ᶜ : Set α) + 2 = Fintype.card α := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card ({p, q}ᶜ : Set α) = Fintype.card α - Fintype.card ({p, q} : Set α) :=
    Fintype.card_compl_set _
  have h2 : Fintype.card ({p, q} : Set α) = 2 := by
    rw [← Set.toFinset_card]
    simp [hpq]
  have hle : Fintype.card ({p, q} : Set α) ≤ Fintype.card α := Fintype.card_subtype_le _
  omega

private lemma heapIso_simple_mul_simple_of_isMin_of_isMax {u : W}
    (hu : cs.IsFullyCommutative u) {p q : cs.heap u} (hpq : p ≠ q)
    (hp_min : IsMin p) (hq_max : IsMax q) {s : B}
    (hp_lab : (cs.heap u).label p = s) (hq_lab : (cs.heap u).label q = s) :
    cs.IsFullyCommutative (cs.simple s * u * cs.simple s) ∧
      Nonempty (HeapIso (cs.heap (cs.simple s * u * cs.simple s))
        ((cs.heap u).subheap {p, q}ᶜ)) := by
  obtain ⟨hsu_fc, ⟨e₁⟩⟩ := heapIso_simple_mul_of_isMin hu hp_min
  rw [hp_lab] at hsu_fc e₁
  let q_sub : (cs.heap u).subheap {p}ᶜ := ⟨q, Ne.symm hpq⟩
  have hq_sub_max : IsMax q_sub := fun y hy ↦ hq_max hy
  let q' : cs.heap (cs.simple s * u) := e₁.symm q_sub
  have hq'_max : IsMax q' := e₁.symm.isMax_iff.mpr hq_sub_max
  have hq'_lab : (cs.heap (cs.simple s * u)).label q' = s := by
    rw [e₁.symm_label_apply, Heap.subheap_label]
    exact hq_lab
  obtain ⟨hsus_fc, ⟨e₂⟩⟩ := heapIso_mul_simple_of_isMax hsu_fc hq'_max
  rw [hq'_lab] at hsus_fc e₂
  have hrest : HeapIso ((cs.heap (cs.simple s * u)).subheap {q'}ᶜ)
      (((cs.heap u).subheap {p}ᶜ).subheap {q_sub}ᶜ) :=
    e₁.restrictSubheap {q'}ᶜ {q_sub}ᶜ fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, q']
      exact ⟨fun h heq ↦ h (by rw [← e₁.symm_apply_apply x, heq]),
        fun h heq ↦ h (by rw [heq, e₁.apply_symm_apply])⟩
  have himg : Subtype.val '' ({q_sub}ᶜ : Set ((cs.heap u).subheap {p}ᶜ)) =
      ({p, q}ᶜ : Set (cs.heap u)) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, not_or]
    refine ⟨?_, fun ⟨hyp, hyq⟩ ↦ ⟨⟨y, hyp⟩, fun h ↦ hyq (congrArg Subtype.val h), rfl⟩⟩
    rintro ⟨z, hzq, rfl⟩
    exact ⟨z.2, fun hyq ↦ hzq (Subtype.ext hyq)⟩
  have hsub := ((cs.heap u).subheapSubheapIso {p}ᶜ {q_sub}ᶜ).trans (HeapIso.subheapCongr himg)
  exact ⟨hsus_fc, ⟨(e₂.trans hrest).trans hsub⟩⟩

private def pullbackIdeal {z u : W} {S : Set (cs.heap z)}
    (e : HeapIso (cs.heap u) ((cs.heap z).subheap S)) (A : Set (cs.heap z)) :
    Set (cs.heap u) :=
  {v | (e v).1 ∈ A}

private lemma pullbackIdeal_isLowerSet {z u : W} {S : Set (cs.heap z)}
    (e : HeapIso (cs.heap u) ((cs.heap z).subheap S))
    {A : Set (cs.heap z)} (hA : IsLowerSet A) :
    IsLowerSet (pullbackIdeal e A) :=
  fun _ _ hab hb ↦ hA (e.le_iff_le.mpr hab) hb

private lemma pullbackIdeal_subheapIso {z u : W} {S : Set (cs.heap z)}
    (e : HeapIso (cs.heap u) ((cs.heap z).subheap S))
    {A : Set (cs.heap z)} (hAS : A ⊆ S) :
    Nonempty (HeapIso ((cs.heap u).subheap (pullbackIdeal e A)) ((cs.heap z).subheap A)) := by
  let A' := pullbackIdeal e A
  have himg : Subtype.val '' (e '' A') = A := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩; exact hv
    · let y_sub : (cs.heap z).subheap S := ⟨y, hAS hy⟩
      refine ⟨y_sub, ⟨e.symm y_sub, ?_, e.apply_symm_apply y_sub⟩, rfl⟩
      change (e (e.symm y_sub)).1 ∈ A
      rw [e.apply_symm_apply]
      exact hy
  have hrest : HeapIso ((cs.heap u).subheap A') (((cs.heap z).subheap S).subheap (e '' A')) :=
    e.restrictSubheap A' (e '' A') fun v ↦
      ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ e.toOrderIso.injective heq ▸ hw⟩
  exact ⟨(hrest.trans ((cs.heap z).subheapSubheapIso S (e '' A'))).trans
    (HeapIso.subheapCongr himg)⟩

private lemma pullbackIdeal_union_eq_univ {z u : W} {S : Set (cs.heap z)}
    (e : HeapIso (cs.heap u) ((cs.heap z).subheap S))
    {A B_set : Set (cs.heap z)} (hAB : A ∪ B_set = S) :
    pullbackIdeal e A ∪ pullbackIdeal e B_set = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact (Set.ext_iff.mp hAB (e v).1).mpr (e v).2

private lemma simple_mul_simple_of_matrix_eq_two {a b : B} (h : M a b = 2) :
    cs.simple a * cs.simple b = cs.simple b * cs.simple a := by
  have hpow := cs.simple_mul_simple_pow a b
  rw [h, sq] at hpow
  have h1 := congrArg (fun g ↦ cs.simple a * g * cs.simple b) hpow
  simp only [mul_one] at h1
  calc cs.simple a * cs.simple b
    _ = cs.simple a * (cs.simple a * cs.simple b * (cs.simple a * cs.simple b)) *
          cs.simple b := h1.symm
    _ = (cs.simple a * cs.simple a) * (cs.simple b * cs.simple a) *
          (cs.simple b * cs.simple b) := by group
    _ = cs.simple b * cs.simple a := by
        rw [cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul, mul_one]

private lemma wordProd_mul_self_eq_one_of_pairwise_two :
    ∀ (ω : List B),
      (∀ (i j : Fin ω.length), i ≠ j → M ω[i] ω[j] = 2) →
      cs.wordProd ω * cs.wordProd ω = 1
  | [], _ => by simp
  | s :: ω, h => by
    have hcomm : ∀ a ∈ ω, M s a = 2 := by
      intro a ha
      obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp ha
      have hne : (⟨0, by simp⟩ : Fin (s :: ω).length) ≠ ⟨k + 1, by simp [hk.1]⟩ := by
        intro heq; cases heq
      simpa [hk.2] using h ⟨0, by simp⟩ ⟨k + 1, by simp [hk.1]⟩ hne
    have hcomm_prod : ∀ l : List B, (∀ a ∈ l, M s a = 2) →
        cs.simple s * cs.wordProd l = cs.wordProd l * cs.simple s := by
      intro l hl
      induction l with
      | nil => simp
      | cons b tl ih_tl =>
        have hsb := simple_mul_simple_of_matrix_eq_two (cs := cs) (hl b List.mem_cons_self)
        rw [cs.wordProd_cons, ← mul_assoc, hsb, mul_assoc,
          ih_tl (fun a ha ↦ hl a (List.mem_cons_of_mem b ha)), ← mul_assoc]
    have htl : ∀ (i j : Fin ω.length), i ≠ j → M ω[i] ω[j] = 2 := by
      intro i j hij
      have hne : (⟨i.1 + 1, by simp⟩ : Fin (s :: ω).length) ≠ ⟨j.1 + 1, by simp⟩ := by
        intro heq; exact hij (Fin.ext (Nat.succ.inj (Fin.mk.inj heq)))
      simpa using h ⟨i.1 + 1, by simp⟩ ⟨j.1 + 1, by simp⟩ hne
    have ih := wordProd_mul_self_eq_one_of_pairwise_two ω htl
    rw [cs.wordProd_cons]
    calc (cs.simple s * cs.wordProd ω) * (cs.simple s * cs.wordProd ω)
      _ = cs.simple s * (cs.wordProd ω * cs.simple s) * cs.wordProd ω := by group
      _ = cs.simple s * (cs.simple s * cs.wordProd ω) * cs.wordProd ω := by
          rw [← hcomm_prod ω hcomm]
      _ = (cs.simple s * cs.simple s) * (cs.wordProd ω * cs.wordProd ω) := by group
      _ = 1 := by rw [cs.simple_mul_simple_self, ih, mul_one]

private lemma simple_comm_of_isMin_of_isMax {y : W} (hy : cs.IsFullyCommutative y)
    {p : cs.heap y} (hp_min : IsMin p) (hp_max : IsMax p) :
    cs.simple ((cs.heap y).label p) * y = y * cs.simple ((cs.heap y).label p) := by
  set s := (cs.heap y).label p
  obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced y
  obtain ⟨ew⟩ := hy.heapIsoWordHeap hred hprod.symm
  let p_ω := ew p
  have hpω_min : IsMin p_ω := ew.isMin_iff.mpr hp_min
  have hpω_max : IsMax p_ω := ew.isMax_iff.mpr hp_max
  have hpω_lab : ω[p_ω.pos] = s := ew.label_apply p
  have hcomm_mem : ∀ a ∈ ω, cs.simple s * cs.simple a = cs.simple a * cs.simple s := by
    intro a ha
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp ha
    let k_ω : M.wordHeap ω := WordPos.ofFin ⟨k, hk_lt⟩
    by_cases hkp : k_ω = p_ω
    · have ha_eq : ω[k] = s := by
        change (M.wordHeap ω).label k_ω = s
        rw [hkp]; exact hpω_lab
      rw [ha_eq]
    · have hM2 : M ω[k] s = 2 := by
        rw [← hpω_lab]
        exact M.wordHeap_eq_two_of_incomparable hkp
          (fun hle ↦ hkp (le_antisymm hle (hpω_min hle)))
          (fun hle ↦ hkp (le_antisymm (hpω_max hle) hle))
      exact (simple_mul_simple_of_matrix_eq_two hM2).symm
  have hcomm_prod : ∀ l : List B,
      (∀ a ∈ l, cs.simple s * cs.simple a = cs.simple a * cs.simple s) →
      cs.simple s * cs.wordProd l = cs.wordProd l * cs.simple s := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      have hsa := hl a List.mem_cons_self
      rw [cs.wordProd_cons, ← mul_assoc, hsa, mul_assoc,
        ih (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)), ← mul_assoc]
  rw [hprod]
  exact hcomm_prod ω hcomm_mem

/-! ### Right weak join via union of labeled order ideals -/

/-- If `w`, `x`, `y` are fully commutative and `cs.heap w` is covered by two labeled order ideals
`I` and `J` isomorphic to `cs.heap x` and `cs.heap y`, then `w` is the least upper bound of `x`
and `y` in the right weak order. -/
theorem isLUB_rightWeak_of_heapIso_union {w x y : W}
    (hw : cs.IsFullyCommutative w) (hx : cs.IsFullyCommutative x) (hy : cs.IsFullyCommutative y)
    {I J : Set (cs.heap w)} (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hxI : Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)))
    (hyJ : Nonempty (HeapIso (cs.heap y) ((cs.heap w).subheap J)))
    (hIJ : I ∪ J = Set.univ) :
    cs.RightWeakLE x w ∧ cs.RightWeakLE y w ∧
      ∀ u : W, cs.RightWeakLE x u → cs.RightWeakLE y u → cs.RightWeakLE w u := by
  have hxw : cs.RightWeakLE x w :=
    (rightWeakLE_iff_exists_isLowerSet_heapIso hw x).mpr ⟨hx, I, hI, hxI⟩
  have hyw : cs.RightWeakLE y w :=
    (rightWeakLE_iff_exists_isLowerSet_heapIso hw y).mpr ⟨hy, J, hJ, hyJ⟩
  set z := cs.rightWeakBddSup ⟨w, hxw, hyw⟩
  have hzw : cs.RightWeakLE z w := cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ hxw hyw
  have hzw_eq : z = w := by
    by_contra hne
    have hne1 : z⁻¹ * w ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h)
    obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hne1
    obtain ⟨hws_desc, hzs⟩ := rightDescent_and_le_mul_simple_of_rightWeakLE hzw hs
    obtain ⟨hws_fc, q, hq_max, _, ⟨ews⟩⟩ := exists_isMax_heapIso_mul_simple hw hws_desc
    have step : ∀ {a : W} {A : Set (cs.heap w)}, cs.RightWeakLE a z → IsLowerSet A →
        Nonempty (HeapIso (cs.heap a) ((cs.heap w).subheap A)) → q ∈ A → False := by
      intro a A haz hA haA hqA
      obtain ⟨_, K', hK', ⟨eaK'⟩⟩ :=
        (rightWeakLE_iff_exists_isLowerSet_heapIso hws_fc a).mp (haz.trans hzs)
      obtain ⟨hK, hq_not_K, ⟨hrest⟩⟩ := lift_isLowerSet_compl_singleton hq_max ews hK'
      have huniq := (unique_isLowerSet_heapIso_of_rightWeakLE hw (haz.trans hzw)).2
      have hAK : A = Subtype.val '' (ews '' K') :=
        huniq.unique ⟨hA, haA⟩ ⟨hK, ⟨eaK'.trans hrest⟩⟩
      exact hq_not_K (hAK ▸ hqA)
    have hq_mem : q ∈ I ∪ J := hIJ ▸ trivial
    rcases hq_mem with hqI | hqJ
    · exact step (cs.le_rightWeakBddSup_left _) hI hxI hqI
    · exact step (cs.le_rightWeakBddSup_right _) hJ hyJ hqJ
  refine ⟨hxw, hyw, fun u hxu hyu ↦ ?_⟩
  rw [← hzw_eq]
  exact cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ hxu hyu

/-- Under the hypotheses of `isLUB_rightWeak_of_heapIso_union`, for any right weak upper bound
witness `hbdd`, `cs.rightWeakBddSup hbdd = w`. -/
theorem rightWeakBddSup_eq_of_heapIso_union {w x y : W}
    (hw : cs.IsFullyCommutative w) (hx : cs.IsFullyCommutative x) (hy : cs.IsFullyCommutative y)
    {I J : Set (cs.heap w)} (hI : IsLowerSet I) (hJ : IsLowerSet J)
    (hxI : Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)))
    (hyJ : Nonempty (HeapIso (cs.heap y) ((cs.heap w).subheap J)))
    (hIJ : I ∪ J = Set.univ)
    (hbdd : ∃ u : W, cs.RightWeakLE x u ∧ cs.RightWeakLE y u) :
    cs.rightWeakBddSup hbdd = w := by
  obtain ⟨hxw, hyw, hmin⟩ := isLUB_rightWeak_of_heapIso_union hw hx hy hI hJ hxI hyJ hIJ
  exact (cs.rightWeakBddSup_le hbdd hxw hyw).antisymm
    (hmin (cs.rightWeakBddSup hbdd) (cs.le_rightWeakBddSup_left hbdd)
      (cs.le_rightWeakBddSup_right hbdd))

/-! ### Proposition 2.18: The right weak join of two involutions is an involution -/

private lemma union_eq_univ_of_rightWeakBddSup {w x y : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.RightWeakLE x w) (hyw : cs.RightWeakLE y w) :
    let z := cs.rightWeakBddSup ⟨w, hxw, hyw⟩
    ∃ (I J : Set (cs.heap z)), IsLowerSet I ∧ IsLowerSet J ∧
      Nonempty (HeapIso (cs.heap x) ((cs.heap z).subheap I)) ∧
      Nonempty (HeapIso (cs.heap y) ((cs.heap z).subheap J)) ∧
      I ∪ J = Set.univ := by
  intro z
  have hzw : cs.RightWeakLE z w := cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ hxw hyw
  have hz_fc : cs.IsFullyCommutative z := hw.of_rightWeakLE hzw
  have hxz : cs.RightWeakLE x z := cs.le_rightWeakBddSup_left ⟨w, hxw, hyw⟩
  have hyz : cs.RightWeakLE y z := cs.le_rightWeakBddSup_right ⟨w, hxw, hyw⟩
  obtain ⟨hx_fc, I, hI, ⟨eI⟩⟩ := (rightWeakLE_iff_exists_isLowerSet_heapIso hz_fc x).mp hxz
  obtain ⟨hy_fc, J, hJ, ⟨eJ⟩⟩ := (rightWeakLE_iff_exists_isLowerSet_heapIso hz_fc y).mp hyz
  have hIJ_low : IsLowerSet (I ∪ J) := hI.union hJ
  let u := idealElement hz_fc (I ∪ J) hIJ_low
  have hu_le : cs.RightWeakLE u z := idealElement_rightWeakLE hz_fc (I ∪ J) hIJ_low
  have hu_fc : cs.IsFullyCommutative u := idealElement_isFullyCommutative hz_fc (I ∪ J) hIJ_low
  obtain ⟨eu⟩ := idealElement_heapIso hz_fc (I ∪ J) hIJ_low
  obtain ⟨hIu_iso⟩ := pullbackIdeal_subheapIso eu (Set.subset_union_left (t := J))
  obtain ⟨hJu_iso⟩ := pullbackIdeal_subheapIso eu (Set.subset_union_right (s := I))
  have hu_lub := isLUB_rightWeak_of_heapIso_union hu_fc hx_fc hy_fc
    (pullbackIdeal_isLowerSet eu hI) (pullbackIdeal_isLowerSet eu hJ)
    ⟨eI.trans hIu_iso.symm⟩ ⟨eJ.trans hJu_iso.symm⟩ (pullbackIdeal_union_eq_univ eu rfl)
  have hzu_le : cs.RightWeakLE z u := cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ hu_lub.1 hu_lub.2.1
  have huz_eq : u = z := hu_le.antisymm hzu_le
  have eu_z : HeapIso (cs.heap z) ((cs.heap z).subheap (I ∪ J)) := by
    have eu' : HeapIso (cs.heap u) ((cs.heap z).subheap (I ∪ J)) := eu
    rwa [huz_eq] at eu'
  have huniq := (unique_isLowerSet_heapIso_of_rightWeakLE hz_fc (cs.rightWeakLE_refl z)).2
  have hIJ_univ : I ∪ J = Set.univ :=
    huniq.unique ⟨hIJ_low, ⟨eu_z⟩⟩
      ⟨isLowerSet_univ, ⟨(Heap.subheapUnivIso (cs.heap z)).symm⟩⟩
  exact ⟨I, J, hI, hJ, ⟨eI⟩, ⟨eJ⟩, hIJ_univ⟩

/-- If `x, y ≤_R w` are involutions bounded above by a fully commutative element `w`, then their
right weak join `x ∨ y` is also an involution. -/
theorem rightWeakJoin_involution {w x y : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.RightWeakLE x w) (hyw : cs.RightWeakLE y w)
    (hx2 : x * x = 1) (hy2 : y * y = 1) :
    (cs.rightWeakBddSup ⟨w, hxw, hyw⟩) * (cs.rightWeakBddSup ⟨w, hxw, hyw⟩) = 1 := by
  suffices H : ∀ (n : ℕ) (w x y : W) (hw : cs.IsFullyCommutative w)
      (hxw : cs.RightWeakLE x w) (hyw : cs.RightWeakLE y w),
      cs.length x + cs.length y = n → x * x = 1 → y * y = 1 →
      (cs.rightWeakBddSup ⟨w, hxw, hyw⟩) * (cs.rightWeakBddSup ⟨w, hxw, hyw⟩) = 1 from
    H (cs.length x + cs.length y) w x y hw hxw hyw rfl hx2 hy2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w x y hw hxw hyw hlen hx2 hy2
    set z := cs.rightWeakBddSup ⟨w, hxw, hyw⟩
    have hzw : cs.RightWeakLE z w := cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ hxw hyw
    have hz_fc : cs.IsFullyCommutative z := hw.of_rightWeakLE hzw
    have hxz : cs.RightWeakLE x z := cs.le_rightWeakBddSup_left ⟨w, hxw, hyw⟩
    have hyz : cs.RightWeakLE y z := cs.le_rightWeakBddSup_right ⟨w, hxw, hyw⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hx1 : x = 1 := cs.length_eq_zero_iff.mp (by omega)
      have hy1 : y = 1 := cs.length_eq_zero_iff.mp (by omega)
      have hz1 : z = 1 := cs.rightWeakLE_one_iff.mp
        (cs.rightWeakBddSup_le ⟨w, hxw, hyw⟩ (by rw [hx1]) (by rw [hy1]))
      rw [hz1, mul_one]
    · have hz_ne1 : z ≠ 1 := by
        intro hz1
        have hx1 : x = 1 := cs.rightWeakLE_one_iff.mp (hz1 ▸ hxz)
        have hy1 : y = 1 := cs.rightWeakLE_one_iff.mp (hz1 ▸ hyz)
        rw [hx1, hy1, cs.length_one] at hlen
        omega
      by_cases h_all_min : ∀ p : cs.heap z, IsMin p
      · obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced z
        obtain ⟨e⟩ := hz_fc.heapIsoWordHeap hred hprod.symm
        have hmin_ω : ∀ p : M.wordHeap ω, IsMin p := fun p ↦
          e.symm.isMin_iff.mp (h_all_min (e.symm p))
        rw [hprod]
        refine wordProd_mul_self_eq_one_of_pairwise_two ω fun i j hij ↦ ?_
        have hne_pos : (WordPos.ofFin i : M.wordHeap ω) ≠ WordPos.ofFin j := fun h ↦
          hij (congrArg WordPos.pos h)
        exact M.wordHeapPairwiseCommute_of_forall_isMin hmin_ω hne_pos
      · obtain ⟨I, J, hI, hJ, ⟨eI⟩, ⟨eJ⟩, hIJ⟩ := union_eq_univ_of_rightWeakBddSup hw hxw hyw
        push Not at h_all_min
        obtain ⟨q₀, hq₀⟩ := h_all_min
        have : Nonempty {q : cs.heap z // ¬ IsMin q} := ⟨⟨q₀, hq₀⟩⟩
        obtain ⟨⟨q, hq_not_min⟩, hq_sub_max⟩ :=
          exists_isMax_of_finite (P := {q : cs.heap z // ¬ IsMin q})
        have hq_max : IsMax q := by
          intro y' hqy'
          by_cases hy'_min : IsMin y'
          · exact False.elim (hq_not_min fun a haq ↦ hqy'.trans (hy'_min (haq.trans hqy')))
          · exact hq_sub_max (b := ⟨y', hy'_min⟩) hqy'
        have step_left : ∀ {x₁ y₁ : W} (hx₁z : cs.RightWeakLE x₁ z) (hy₁z : cs.RightWeakLE y₁ z)
            (hx₁2 : x₁ * x₁ = 1) (hy₁2 : y₁ * y₁ = 1)
            (hlen₁ : cs.length x₁ + cs.length y₁ = n)
            {I₁ J₁ : Set (cs.heap z)} (hI₁ : IsLowerSet I₁) (hJ₁ : IsLowerSet J₁)
            (eI₁ : HeapIso (cs.heap x₁) ((cs.heap z).subheap I₁))
            (eJ₁ : HeapIso (cs.heap y₁) ((cs.heap z).subheap J₁))
            (hIJ₁ : I₁ ∪ J₁ = Set.univ) (hqI₁ : q ∈ I₁), z * z = 1 := by
          intro x₁ y₁ hx₁z hy₁z hx₁2 hy₁2 hlen₁ I₁ J₁ hI₁ hJ₁ eI₁ eJ₁ hIJ₁ hqI₁
          have hx₁_fc : cs.IsFullyCommutative x₁ := hz_fc.of_rightWeakLE hx₁z
          have hy₁_fc : cs.IsFullyCommutative y₁ := hz_fc.of_rightWeakLE hy₁z
          set s := (cs.heap z).label q
          let q_I : (cs.heap z).subheap I₁ := ⟨q, hqI₁⟩
          have hqI_max : IsMax q_I := fun a ha ↦ hq_max ha
          let q_x := eI₁.symm q_I
          have hqx_max : IsMax q_x := eI₁.symm.isMax_iff.mpr hqI_max
          have hqx_lab : (cs.heap x₁).label q_x = s := by
            rw [eI₁.symm_label_apply, Heap.subheap_label]
          have hs_rx : cs.IsRightDescent x₁ s :=
            (isRightDescent_iff_exists_isMax_heap hx₁_fc s).mpr ⟨q_x, hqx_max, hqx_lab⟩
          have hs_lx : cs.IsLeftDescent x₁ s :=
            (isLeftDescent_iff_isRightDescent_of_mul_self hx₁2 s).mpr hs_rx
          obtain ⟨p_x, hpx_min, hpx_lab⟩ :=
            (isLeftDescent_iff_exists_isMin_heap hx₁_fc s).mp hs_lx
          let p_I := eI₁ p_x
          let p := p_I.1
          have hpI : p ∈ I₁ := p_I.2
          have hp_min : IsMin p := hI₁.subheap_isMin_iff.mp (eI₁.isMin_iff.mpr hpx_min)
          have hp_lab : (cs.heap z).label p = s := by
            change (cs.heap z).label (eI₁ p_x).1 = s
            rw [← Heap.subheap_label (cs.heap z) I₁, eI₁.label_apply, hpx_lab]
          have hpq_ne : p ≠ q := fun h ↦ hq_not_min (h ▸ hp_min)
          have hpq_lt : p < q := by
            rcases comparable_of_heap_label_eq hz_fc hpq_ne (hp_lab.trans rfl) with hle | hle
            · exact lt_of_le_of_ne hle hpq_ne
            · exact lt_of_le_of_ne (hp_min hle) hpq_ne
          have hpx_qx_ne : p_x ≠ q_x := fun h ↦
            hpq_ne (congrArg Subtype.val
              ((congrArg eI₁ h).trans (eI₁.apply_symm_apply q_I)))
          obtain ⟨hszs_fc, ⟨ez⟩⟩ :=
            heapIso_simple_mul_simple_of_isMin_of_isMax hz_fc hpq_ne hp_min hq_max hp_lab rfl
          obtain ⟨hsxs_fc, ⟨ex⟩⟩ :=
            heapIso_simple_mul_simple_of_isMin_of_isMax hx₁_fc hpx_qx_ne hpx_min hqx_max
              hpx_lab hqx_lab
          have hex_rest : HeapIso ((cs.heap x₁).subheap {p_x, q_x}ᶜ)
              (((cs.heap z).subheap I₁).subheap {p_I, q_I}ᶜ) :=
            eI₁.restrictSubheap {p_x, q_x}ᶜ {p_I, q_I}ᶜ fun v ↦ by
              have h1 : v = p_x ↔ eI₁ v = p_I :=
                ⟨fun h ↦ h ▸ rfl, fun h ↦ EquivLike.injective eI₁ h⟩
              have h2 : v = q_x ↔ eI₁ v = q_I :=
                ⟨fun h ↦ by rw [h]; exact eI₁.apply_symm_apply q_I,
                  fun h ↦ by rw [← eI₁.symm_apply_apply v, h]⟩
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
          have himg_I : Subtype.val '' ({p_I, q_I}ᶜ : Set ((cs.heap z).subheap I₁)) =
              I₁ \ {p, q} := by
            ext v
            refine ⟨?_, ?_⟩
            · rintro ⟨w', hw', rfl⟩
              refine ⟨w'.2, fun hmem ↦ hw' ?_⟩
              rcases hmem with hvp | hvq
              · exact Or.inl (Subtype.ext hvp)
              · exact Or.inr (Subtype.ext hvq)
            · rintro ⟨hvI, hnot⟩
              refine ⟨(⟨v, hvI⟩ : (cs.heap z).subheap I₁), fun hmem ↦ hnot ?_, rfl⟩
              rcases hmem with hvp | hvq
              · exact Or.inl (congrArg Subtype.val hvp)
              · exact Or.inr (congrArg Subtype.val hvq)
          have exI : HeapIso (cs.heap (cs.simple s * x₁ * cs.simple s))
              ((cs.heap z).subheap (I₁ \ {p, q})) :=
            (ex.trans hex_rest).trans
              (((cs.heap z).subheapSubheapIso I₁ {p_I, q_I}ᶜ).trans (HeapIso.subheapCongr himg_I))
          have hsxs_len : cs.length (cs.simple s * x₁ * cs.simple s) + 2 = cs.length x₁ := by
            rw [← cs.natCard_heap, ← cs.card_heap, ex.natCard_eq]
            exact card_compl_pair hpx_qx_ne
          have hI_diff_low : IsLowerSet (pullbackIdeal ez (I₁ \ {p, q})) := by
            intro a b hab ha
            exact ⟨hI₁ (ez.le_iff_le.mpr hab) ha.1, (ez b).2⟩
          have finish : ∀ (y' : W) (hy'_fc : cs.IsFullyCommutative y') (hy'2 : y' * y' = 1)
              (J_z : Set (cs.heap z)) (hJz : IsLowerSet (pullbackIdeal ez J_z))
              (hJz_sub : J_z ⊆ ({p, q}ᶜ : Set (cs.heap z)))
              (eyJ : Nonempty (HeapIso (cs.heap y') ((cs.heap z).subheap J_z)))
              (h_union : (I₁ \ {p, q}) ∪ J_z = ({p, q}ᶜ : Set (cs.heap z)))
              (hlen_lt : cs.length (cs.simple s * x₁ * cs.simple s) + cs.length y' < n),
              z * z = 1 := by
            intro y' hy'_fc hy'2 J_z hJz hJz_sub ⟨eyJ⟩ h_union hlen_lt
            have hI'_sub : I₁ \ {p, q} ⊆ ({p, q}ᶜ : Set (cs.heap z)) := fun _ h ↦ h.2
            obtain ⟨hI'_iso⟩ := pullbackIdeal_subheapIso ez hI'_sub
            obtain ⟨hJ'_iso⟩ := pullbackIdeal_subheapIso ez hJz_sub
            have h_lub := isLUB_rightWeak_of_heapIso_union hszs_fc hsxs_fc hy'_fc
              hI_diff_low hJz
              ⟨exI.trans hI'_iso.symm⟩ ⟨eyJ.trans hJ'_iso.symm⟩
              (pullbackIdeal_union_eq_univ ez h_union)
            have hbdd' : ∃ u : W, cs.RightWeakLE (cs.simple s * x₁ * cs.simple s) u ∧
                cs.RightWeakLE y' u := ⟨cs.simple s * z * cs.simple s, h_lub.1, h_lub.2.1⟩
            have hsup_eq : cs.rightWeakBddSup hbdd' = cs.simple s * z * cs.simple s :=
              rightWeakBddSup_eq_of_heapIso_union hszs_fc hsxs_fc hy'_fc
                hI_diff_low hJz
                ⟨exI.trans hI'_iso.symm⟩ ⟨eyJ.trans hJ'_iso.symm⟩
                (pullbackIdeal_union_eq_univ ez h_union) hbdd'
            have hih := ih (cs.length (cs.simple s * x₁ * cs.simple s) + cs.length y') hlen_lt
              (cs.simple s * z * cs.simple s) (cs.simple s * x₁ * cs.simple s) y'
              hszs_fc h_lub.1 h_lub.2.1 rfl
              (simple_mul_conj_mul_self_eq_one hx₁2 s) hy'2
            rw [hsup_eq] at hih
            exact mul_self_eq_one_of_simple_conj hih
          by_cases hpJ : p ∈ J₁
          · by_cases hpJ_max : IsMax (⟨p, hpJ⟩ : (cs.heap z).subheap J₁)
            · -- Case 2: `p ∈ J₁` and `p` is maximal in `J₁`
              have hqJ : q ∉ J₁ := fun hqJ ↦
                hpq_ne (congrArg Subtype.val
                  (le_antisymm
                    (show (⟨p, hpJ⟩ : (cs.heap z).subheap J₁) ≤ ⟨q, hqJ⟩ from hpq_lt.le)
                    (hpJ_max
                      (show (⟨p, hpJ⟩ : (cs.heap z).subheap J₁) ≤ ⟨q, hqJ⟩ from hpq_lt.le))))
              let p_J : (cs.heap z).subheap J₁ := ⟨p, hpJ⟩
              let p_y := eJ₁.symm p_J
              have hpy_max : IsMax p_y := eJ₁.symm.isMax_iff.mpr hpJ_max
              have hpy_min : IsMin p_y :=
                eJ₁.symm.isMin_iff.mpr (hJ₁.subheap_isMin_iff.mpr hp_min)
              have hpy_lab : (cs.heap y₁).label p_y = s := by
                change (cs.heap y₁).label (eJ₁.symm p_J) = s
                rw [eJ₁.symm_label_apply, Heap.subheap_label]
                exact hp_lab
              obtain ⟨hys_fc, ⟨eys⟩⟩ := heapIso_mul_simple_of_isMax hy₁_fc hpy_max
              rw [hpy_lab] at hys_fc eys
              have hcomm_ys : cs.simple s * y₁ = y₁ * cs.simple s := by
                simpa [hpy_lab] using simple_comm_of_isMin_of_isMax hy₁_fc hpy_min hpy_max
              have hys2 : (y₁ * cs.simple s) * (y₁ * cs.simple s) = 1 := by
                calc (y₁ * cs.simple s) * (y₁ * cs.simple s)
                  _ = y₁ * (cs.simple s * y₁) * cs.simple s := by group
                  _ = (y₁ * y₁) * (cs.simple s * cs.simple s) := by rw [hcomm_ys]; group
                  _ = 1 := by rw [hy₁2, cs.simple_mul_simple_self, mul_one]
              have hys_len : cs.length (y₁ * cs.simple s) + 1 = cs.length y₁ :=
                cs.isRightDescent_iff.mp
                  ((isRightDescent_iff_exists_isMax_heap hy₁_fc s).mpr ⟨p_y, hpy_max, hpy_lab⟩)
              have hJ_rest : HeapIso ((cs.heap y₁).subheap {p_y}ᶜ)
                  (((cs.heap z).subheap J₁).subheap {p_J}ᶜ) :=
                eJ₁.restrictSubheap {p_y}ᶜ {p_J}ᶜ fun v ↦ by
                  have h1 : v = p_y ↔ eJ₁ v = p_J :=
                    ⟨fun h ↦ by rw [h]; exact eJ₁.apply_symm_apply p_J,
                      fun h ↦ by rw [← eJ₁.symm_apply_apply v, h]⟩
                  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, h1]
              have himg_J : Subtype.val '' ({p_J}ᶜ : Set ((cs.heap z).subheap J₁)) =
                  J₁ \ {p} := by
                ext v
                refine ⟨?_, ?_⟩
                · rintro ⟨w', hw', rfl⟩
                  exact ⟨w'.2, fun hvp ↦ hw' (Subtype.ext hvp)⟩
                · rintro ⟨hvJ, hvp⟩
                  exact ⟨(⟨v, hvJ⟩ : (cs.heap z).subheap J₁),
                    fun heq ↦ hvp (congrArg Subtype.val heq), rfl⟩
              have eyJ' : HeapIso (cs.heap (y₁ * cs.simple s)) ((cs.heap z).subheap (J₁ \ {p})) :=
                (eys.trans hJ_rest).trans
                  (((cs.heap z).subheapSubheapIso J₁ {p_J}ᶜ).trans
                    (HeapIso.subheapCongr himg_J))
              have hJ_diff_low : IsLowerSet (pullbackIdeal ez (J₁ \ {p})) := by
                intro a b hab ha
                exact ⟨hJ₁ (ez.le_iff_le.mpr hab) ha.1, fun hbp ↦ (ez b).2 (Or.inl hbp)⟩
              have hJ_sub : J₁ \ {p} ⊆ ({p, q}ᶜ : Set (cs.heap z)) := by
                rintro v ⟨hvJ, hvp⟩
                simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨hvp, fun hvq ↦ hqJ (hvq ▸ hvJ)⟩
              have h_union : (I₁ \ {p, q}) ∪ (J₁ \ {p}) = ({p, q}ᶜ : Set (cs.heap z)) := by
                ext v
                simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
                  Set.mem_singleton_iff, not_or, Set.mem_compl_iff]
                refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2)
                    (fun h2 ↦ ⟨h2.2, fun hvq ↦ hqJ (hvq ▸ h2.1)⟩),
                  fun ⟨hvp, hvq⟩ ↦ ?_⟩
                have hvIJ : v ∈ I₁ ∪ J₁ := hIJ₁ ▸ trivial
                rcases hvIJ with hvI | hvJ
                · exact Or.inl ⟨hvI, hvp, hvq⟩
                · exact Or.inr ⟨hvJ, hvp⟩
              exact finish (y₁ * cs.simple s) hys_fc hys2 (J₁ \ {p}) hJ_diff_low hJ_sub ⟨eyJ'⟩
                h_union (by omega)
            · -- Case 3: `p ∈ J₁` and `p` is not maximal in `J₁`
              let p_J : (cs.heap z).subheap J₁ := ⟨p, hpJ⟩
              let p_y := eJ₁.symm p_J
              have hpy_min : IsMin p_y :=
                eJ₁.symm.isMin_iff.mpr (hJ₁.subheap_isMin_iff.mpr hp_min)
              have hpy_lab : (cs.heap y₁).label p_y = s := by
                change (cs.heap y₁).label (eJ₁.symm p_J) = s
                rw [eJ₁.symm_label_apply, Heap.subheap_label]
                exact hp_lab
              have hs_ly : cs.IsLeftDescent y₁ s :=
                (isLeftDescent_iff_exists_isMin_heap hy₁_fc s).mpr ⟨p_y, hpy_min, hpy_lab⟩
              have hs_ry : cs.IsRightDescent y₁ s :=
                (isLeftDescent_iff_isRightDescent_of_mul_self hy₁2 s).mp hs_ly
              obtain ⟨r_y, hry_max, hry_lab⟩ :=
                (isRightDescent_iff_exists_isMax_heap hy₁_fc s).mp hs_ry
              have hpry_ne : p_y ≠ r_y := by
                intro h
                apply hpJ_max
                change IsMax p_J
                rw [← eJ₁.apply_symm_apply p_J]
                change IsMax (eJ₁ p_y)
                rw [h]
                exact eJ₁.isMax_iff.mpr hry_max
              let r_J := eJ₁ r_y
              let r := r_J.1
              have hrJ : r ∈ J₁ := r_J.2
              have hrJ_max : IsMax r_J := eJ₁.isMax_iff.mpr hry_max
              have hr_lab : (cs.heap z).label r = s := by
                change (cs.heap z).label (eJ₁ r_y).1 = s
                rw [← Heap.subheap_label (cs.heap z) J₁, eJ₁.label_apply, hry_lab]
              have hpr_ne : p ≠ r := by
                intro h
                apply hpry_ne
                apply EquivLike.injective eJ₁
                change eJ₁ (eJ₁.symm p_J) = r_J
                rw [eJ₁.apply_symm_apply]
                exact Subtype.ext h
              have hrq_le : r ≤ q := by
                by_cases hrq : r = q
                · exact hrq.le
                · rcases comparable_of_heap_label_eq hz_fc hrq hr_lab with hle | hle
                  · exact hle
                  · exact hq_max hle
              have hrI : r ∈ I₁ := hI₁ hrq_le hqI₁
              obtain ⟨hsys_fc, ⟨ey⟩⟩ :=
                heapIso_simple_mul_simple_of_isMin_of_isMax hy₁_fc hpry_ne hpy_min hry_max
                  hpy_lab hry_lab
              have hey_rest : HeapIso ((cs.heap y₁).subheap {p_y, r_y}ᶜ)
                  (((cs.heap z).subheap J₁).subheap {p_J, r_J}ᶜ) :=
                eJ₁.restrictSubheap {p_y, r_y}ᶜ {p_J, r_J}ᶜ fun v ↦ by
                  have h1 : v = p_y ↔ eJ₁ v = p_J :=
                    ⟨fun h ↦ by rw [h]; exact eJ₁.apply_symm_apply p_J,
                      fun h ↦ by rw [← eJ₁.symm_apply_apply v, h]⟩
                  have h2 : v = r_y ↔ eJ₁ v = r_J :=
                    ⟨fun h ↦ h ▸ rfl, fun h ↦ EquivLike.injective eJ₁ h⟩
                  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
              have himg_J : Subtype.val '' ({p_J, r_J}ᶜ : Set ((cs.heap z).subheap J₁)) =
                  J₁ \ {p, r} := by
                ext v
                refine ⟨?_, ?_⟩
                · rintro ⟨w', hw', rfl⟩
                  refine ⟨w'.2, fun hmem ↦ hw' ?_⟩
                  rcases hmem with hvp | hvr
                  · exact Or.inl (Subtype.ext hvp)
                  · exact Or.inr (Subtype.ext hvr)
                · rintro ⟨hvJ, hnot⟩
                  refine ⟨(⟨v, hvJ⟩ : (cs.heap z).subheap J₁), fun hmem ↦ hnot ?_, rfl⟩
                  rcases hmem with hvp | hvr
                  · exact Or.inl (congrArg Subtype.val hvp)
                  · exact Or.inr (congrArg Subtype.val hvr)
              have eyJ' : HeapIso (cs.heap (cs.simple s * y₁ * cs.simple s))
                  ((cs.heap z).subheap (J₁ \ {p, r})) :=
                (ey.trans hey_rest).trans
                  (((cs.heap z).subheapSubheapIso J₁ {p_J, r_J}ᶜ).trans
                    (HeapIso.subheapCongr himg_J))
              have hsys_len : cs.length (cs.simple s * y₁ * cs.simple s) + 2 = cs.length y₁ := by
                rw [← cs.natCard_heap, ← cs.card_heap, ey.natCard_eq]
                exact card_compl_pair hpry_ne
              have hJ_diff_low : IsLowerSet (pullbackIdeal ez (J₁ \ {p, r})) := by
                intro a b hab ha
                have hbJ : (ez b).1 ∈ J₁ := hJ₁ (ez.le_iff_le.mpr hab) ha.1
                refine ⟨hbJ, fun hmem ↦ ?_⟩
                rcases hmem with hbp | hbr
                · exact (ez b).2 (Or.inl hbp)
                · have hle : r_J ≤ (⟨(ez a).1, ha.1⟩ : (cs.heap z).subheap J₁) := by
                    change r ≤ (ez a).1
                    rw [← hbr]
                    exact ez.le_iff_le.mpr hab
                  have heq := congrArg Subtype.val (le_antisymm hle (hrJ_max hle))
                  exact ha.2 (Or.inr heq.symm)
              have hJ_sub : J₁ \ {p, r} ⊆ ({p, q}ᶜ : Set (cs.heap z)) := by
                rintro v ⟨hvJ, hnot⟩
                simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                refine ⟨fun hvp ↦ hnot (Or.inl hvp), fun hvq ↦ hnot (Or.inr ?_)⟩
                have hle : r_J ≤ (⟨v, hvJ⟩ : (cs.heap z).subheap J₁) := by
                  change r ≤ v
                  rw [hvq]
                  exact hrq_le
                exact (congrArg Subtype.val (le_antisymm hle (hrJ_max hle))).symm
              have h_union : (I₁ \ {p, q}) ∪ (J₁ \ {p, r}) = ({p, q}ᶜ : Set (cs.heap z)) := by
                ext v
                simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
                  Set.mem_singleton_iff, not_or, Set.mem_compl_iff]
                refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ ⟨h2.2.1, fun hvq ↦
                  h2.2.2 (congrArg Subtype.val (le_antisymm
                    (hrJ_max (show r_J ≤ (⟨v, h2.1⟩ : (cs.heap z).subheap J₁) from
                      hvq ▸ hrq_le))
                    (show r_J ≤ (⟨v, h2.1⟩ : (cs.heap z).subheap J₁) from
                      hvq ▸ hrq_le)))⟩),
                  fun ⟨hvp, hvq⟩ ↦ ?_⟩
                have hvIJ : v ∈ I₁ ∪ J₁ := hIJ₁ ▸ trivial
                rcases hvIJ with hvI | hvJ
                · exact Or.inl ⟨hvI, hvp, hvq⟩
                · by_cases hvr : v = r
                  · exact Or.inl ⟨hvr ▸ hrI, hvp, hvq⟩
                  · exact Or.inr ⟨hvJ, hvp, hvr⟩
              exact finish (cs.simple s * y₁ * cs.simple s) hsys_fc
                (simple_mul_conj_mul_self_eq_one hy₁2 s) (J₁ \ {p, r}) hJ_diff_low hJ_sub
                ⟨eyJ'⟩ h_union (by omega)
          · -- Case 1: `p ∉ J₁`
            have hqJ : q ∉ J₁ := fun hqJ ↦ hpJ (hJ₁ hpq_lt.le hqJ)
            have hJ_sub : J₁ ⊆ ({p, q}ᶜ : Set (cs.heap z)) := by
              intro v hvJ
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun hvp ↦ hpJ (hvp ▸ hvJ), fun hvq ↦ hqJ (hvq ▸ hvJ)⟩
            have h_union : (I₁ \ {p, q}) ∪ J₁ = ({p, q}ᶜ : Set (cs.heap z)) := by
              ext v
              simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
                Set.mem_singleton_iff, not_or, Set.mem_compl_iff]
              refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2)
                  (fun hvJ ↦ ⟨fun hvp ↦ hpJ (hvp ▸ hvJ), fun hvq ↦ hqJ (hvq ▸ hvJ)⟩),
                fun ⟨hvp, hvq⟩ ↦ ?_⟩
              have hvIJ : v ∈ I₁ ∪ J₁ := hIJ₁ ▸ trivial
              rcases hvIJ with hvI | hvJ
              · exact Or.inl ⟨hvI, hvp, hvq⟩
              · exact Or.inr hvJ
            exact finish y₁ hy₁_fc hy₁2 J₁ (pullbackIdeal_isLowerSet ez hJ₁)
              hJ_sub ⟨eJ₁⟩ h_union (by omega)
        have hq_mem : q ∈ I ∪ J := hIJ ▸ trivial
        rcases hq_mem with hqI | hqJ
        · exact step_left hxz hyz hx2 hy2 hlen hI hJ eI eJ hIJ hqI
        · exact step_left hyz hxz hy2 hx2 (by omega) hJ hI eJ eI (Set.union_comm I J ▸ hIJ) hqJ

/-- If `x, y ≤_R w` are involutions bounded above by a fully commutative element `w`, then
`(x ∨ y) ^ 2 = 1`. -/
theorem rightWeakBddSup_sq_eq_one {w x y : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.RightWeakLE x w) (hyw : cs.RightWeakLE y w)
    (hx2 : x * x = 1) (hy2 : y * y = 1) :
    (cs.rightWeakBddSup ⟨w, hxw, hyw⟩) ^ 2 = 1 := by
  rw [sq]
  exact rightWeakJoin_involution hw hxw hyw hx2 hy2

/-! ### Theorem 1.2 and Corollary 1.3: The ancestor property -/

/-- Every non-identity fully commutative element in an arbitrary Coxeter system satisfies the
Hart–Rowley ancestor property. -/
theorem hasAncestorProperty_of_isFullyCommutative {w : W}
    (hw : cs.IsFullyCommutative w) (hw1 : w ≠ 1) :
    cs.HasAncestorProperty w := by
  refine cs.hasAncestorProperty_of_unique_max_involution hw1 fun x y hx hxmax hy hymax ↦ ?_
  have hx2 : x * x = 1 := by simpa [sq] using hx.2.2
  have hy2 : y * y = 1 := by simpa [sq] using hy.2.2
  set z := cs.rightWeakBddSup ⟨w, hx.1, hy.1⟩
  have hzw : cs.RightWeakLE z w := cs.rightWeakBddSup_le ⟨w, hx.1, hy.1⟩ hx.1 hy.1
  have hxz : cs.RightWeakLE x z := cs.le_rightWeakBddSup_left ⟨w, hx.1, hy.1⟩
  have hyz : cs.RightWeakLE y z := cs.le_rightWeakBddSup_right ⟨w, hx.1, hy.1⟩
  have hz2 : z * z = 1 := rightWeakJoin_involution hw hx.1 hy.1 hx2 hy2
  have hz_sq : z ^ 2 = 1 := by simpa [sq] using hz2
  have hz1 : z ≠ 1 := fun h1 ↦ hx.2.1 (cs.rightWeakLE_one_iff.mp (h1 ▸ hxz))
  have hxz_eq : x = z := by
    by_contra hne
    have hlt : cs.length x < cs.length z := hxz.length_lt_of_ne hne
    have hle : cs.length z ≤ cs.length x := hxmax z hzw hz1 hz_sq
    omega
  have hyz_eq : y = z := by
    by_contra hne
    have hlt : cs.length y < cs.length z := hyz.length_lt_of_ne hne
    have hle : cs.length z ≤ cs.length y := hymax z hzw hz1 hz_sq
    omega
  exact hxz_eq.trans hyz_eq.symm

/-- Every non-identity element in a right-angled Coxeter system satisfies the Hart–Rowley
ancestor property. -/
theorem hasAncestorProperty_of_isRightAngled (hM : IsRightAngledCoxeterSystem cs)
    {w : W} (hw1 : w ≠ 1) :
    cs.HasAncestorProperty w :=
  hasAncestorProperty_of_isFullyCommutative
    ((isRightAngledCoxeterSystem_iff.mp hM).isFullyCommutative cs w) hw1

end AncestorProperty

/-- Concrete non-abelian right-angled Coxeter witness for `hasAncestorProperty_of_isRightAngled`:
for canonical `cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem` (`D_∞` on `Fin 2`), `cs` is
right-angled, non-abelian (`cs.simple 0 * cs.simple 1 ≠ cs.simple 1 * cs.simple 0`), satisfies
`cs.simple 0 * cs.simple 1 ≠ 1`, and satisfies
`cs.HasAncestorProperty (cs.simple 0 * cs.simple 1)`. -/
theorem infDihedral_nonabelian_rightAngled_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    IsRightAngledCoxeterSystem cs ∧
      cs.simple 0 * cs.simple 1 ≠ cs.simple 1 * cs.simple 0 ∧
      cs.simple 0 * cs.simple 1 ≠ 1 ∧
      cs.HasAncestorProperty (cs.simple 0 * cs.simple 1) := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hRA : IsRightAngledCoxeterSystem cs :=
    isRightAngledCoxeterSystem_iff.mpr
      (CoxeterMatrix.isRightAngled_iff.mpr fun i j hij ↦
        Or.inr (by rw [CoxeterMatrix.infiniteDihedral_apply, ite_eq_right hij]))
  let σ₀ : Equiv.Perm ℤ := ⟨fun n ↦ -n, fun n ↦ -n, fun n ↦ neg_neg n, fun n ↦ neg_neg n⟩
  let σ₁ : Equiv.Perm ℤ :=
    ⟨fun n ↦ 1 - n, fun n ↦ 1 - n, fun n ↦ sub_sub_cancel 1 n, fun n ↦ sub_sub_cancel 1 n⟩
  let f : Fin 2 → Equiv.Perm ℤ := fun i ↦ if i = 0 then σ₀ else σ₁
  have hf : CoxeterMatrix.infiniteDihedral.IsLiftable f := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [CoxeterMatrix.infiniteDihedral.diagonal, pow_one]
      fin_cases i <;> ext n <;> simp [f, σ₀, σ₁]
    · have h0 : CoxeterMatrix.infiniteDihedral i j = 0 := by
        rw [CoxeterMatrix.infiniteDihedral_apply, ite_eq_right hij]
      rw [h0, pow_zero]
  let φ : CoxeterMatrix.infiniteDihedral.Group →* Equiv.Perm ℤ := cs.lift ⟨f, hf⟩
  have hφ0 : φ (cs.simple 0) = σ₀ := cs.lift_apply_simple hf 0
  have hφ1 : φ (cs.simple 1) = σ₁ := cs.lift_apply_simple hf 1
  have hne_comm : cs.simple 0 * cs.simple 1 ≠ cs.simple 1 * cs.simple 0 := by
    intro h
    have hval := congrArg (fun g ↦ φ g 0) h
    simp only [map_mul, Equiv.Perm.mul_apply, hφ0, hφ1] at hval
    have h01 : σ₀ (σ₁ 0) = -1 := rfl
    have h10 : σ₁ (σ₀ 0) = 1 := rfl
    omega
  have hne1 : cs.simple 0 * cs.simple 1 ≠ 1 := by
    intro h
    have hval := congrArg (fun g ↦ φ g 0) h
    simp only [map_mul, map_one, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hφ0, hφ1] at hval
    have h01 : σ₀ (σ₁ 0) = -1 := rfl
    omega
  exact ⟨hRA, hne_comm, hne1, hasAncestorProperty_of_isRightAngled hRA hne1⟩

end Papers.arxiv_2606_21104
