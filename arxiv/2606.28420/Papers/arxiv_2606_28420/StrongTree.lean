module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28420.Characterizations

import Mathlib.Data.Set.Card

/-!
# The Tree $\mathcal{ST}(E)$ of Strong $\mathcal{C}$-Semigroups and Computation Algorithm

This module formalizes Section 4 (`\label{sec:ST}`, lines 186–300) of *A note on strong affine
semigroups* (`arXiv:2606.28420`), constructing the rooted tree $G(E)$ on $\mathcal{ST}(E)$ and the
genus-bounded computation algorithm:

1. `insertSemigroup` and `adjoinFrob`: adjoining $\mathrm{Fb}_E(S)$ to
   $S \in \mathcal{ST}(E) \setminus \{R(E)\}$ yields a member of $\mathcal{ST}(E)$ of genus
   $\mathrm{g}(S) - 1$ (Lemma `\ref{strongUnionFrob}`, `adjoinFrob_mem_ST`).
2. `sdiffGenSubmonoid`: deleting $a \in \mathrm{msg}(S)$ preserves $\mathcal{C}$-semigroups and
   increases genus by $1$; deleting $a \in A = \mathrm{msg}(S) \setminus E$ preserves $E$, satisfies
   `extraGensSet_sdiffGenSubmonoid_subset` (Lemma `\ref{SistMin_S_menos_a}`), and stays strong
   iff `SatisfiesStrongRemovalConds S a` holds (Lemma `\ref{SmenosXstrong}`,
   `isStrong_sdiffGenSubmonoid_iff`).
3. `StrongTreeEdge`, `exists_path_to_bigSemigroup`, `unique_strongTree_parent`,
   `strongTreeLevel`, and `computeStrongTree`: the tree $G(E)$ rooted at $R(E)$ and the repaired
   algorithm computing $\{S \in \mathcal{ST}(E) \mid \mathrm{g}(S) \le g\}$
   (`mem_computeStrongTree_iff`).

## Source correspondence

- `Strong_arXiv.tex`, Section 4, lines 186–300.

## Formalization Notes

- Algorithm `\ref{AlgoritmoStrongTree}` (`Strong_arXiv.tex`, lines 270–297): the loop condition
  `i \le g` in line 282 would generate semigroups of genus $g + 1$ at `i = g`; the repaired bound
  is `i < g` (levels $d \le g - \mathrm{g}(R(E))$). Also lines 275, 277, 280 write
  $\mathrm{g}(B)$ for $\mathrm{g}(R(E))$, and line 288 writes $\mathrm{Fb}_E(S) \prec x$ instead
  of $\mathrm{Fb}_E(T) \prec a$.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function

private lemma intCone_eq_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    intCone (S : Set (Fin p → ℕ)) = intCone E := by
  rw [← intCone_multSet_eq (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1, (mem_ST_iff.mp hS).2.2]

private lemma sdiff_bigSemigroup_finite_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite :=
  (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).2.subset fun _ ⟨hxR, hxS⟩ ↦
    mem_gaps_iff.mpr ⟨(intCone_eq_of_mem_ST hS) ▸ bigSemigroup_le_intCone E hxR, hxS⟩

private lemma sdiff_bigSemigroup_nonempty_of_ne {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact hne (le_antisymm (le_bigSemigroup_of_mem_ST hS) h)

private lemma nsmul_ne_zero_of_pos {p k : ℕ} (hk : 0 < k) {x : Fin p → ℕ} (hx : x ≠ 0) :
    k • x ≠ 0 := fun h ↦ hx (funext fun i ↦ (Nat.mul_eq_zero.mp (congrFun h i)).resolve_left hk.ne')

private lemma add_nsmul_ne_self {p k : ℕ} (hk : 2 ≤ k) {a u : Fin p → ℕ} (ha : a ≠ 0) :
    u + k • a ≠ a := fun h ↦ ha (funext fun i ↦ by
  have hi : u i + k * a i = a i := congrFun h i
  have hle : 2 * a i ≤ k * a i := Nat.mul_le_mul_right (a i) hk
  change a i = 0; omega)

private lemma three_nsmul_eq {p : ℕ} (a : Fin p → ℕ) : 3 • a = a + 2 • a := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]

/-! ### Adjoining the Frobenius Element (`strongUnionFrob`) -/

section AdjoinFrobenius

/-- Submonoid obtained by adjoining `f` to `S` when `(S : Set _) ∪ {f}` is closed under `+`. -/
def insertSemigroup {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ)
    (hadd : ∀ x ∈ (S : Set (Fin p → ℕ)) ∪ {f}, ∀ y ∈ (S : Set (Fin p → ℕ)) ∪ {f},
      x + y ∈ (S : Set (Fin p → ℕ)) ∪ {f}) : AddSubmonoid (Fin p → ℕ) where
  carrier := (S : Set (Fin p → ℕ)) ∪ {f}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := fun hx hy ↦ hadd _ hx _ hy

theorem insertSemigroup_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (f : Fin p → ℕ)
    (hadd : ∀ x ∈ (S : Set (Fin p → ℕ)) ∪ {f}, ∀ y ∈ (S : Set (Fin p → ℕ)) ∪ {f},
      x + y ∈ (S : Set (Fin p → ℕ)) ∪ {f}) :
    (insertSemigroup S f hadd : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) ∪ {f} := by
  rw [insertSemigroup]; rfl

lemma mem_insertSemigroup_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {f : Fin p → ℕ}
    {hadd : ∀ x ∈ (S : Set (Fin p → ℕ)) ∪ {f}, ∀ y ∈ (S : Set (Fin p → ℕ)) ∪ {f},
      x + y ∈ (S : Set (Fin p → ℕ)) ∪ {f}} {x : Fin p → ℕ} :
    x ∈ insertSemigroup S f hadd ↔ x ∈ S ∨ x = f := by
  rw [← SetLike.mem_coe, insertSemigroup_def, Set.mem_union, Set.mem_singleton_iff, SetLike.mem_coe]

/-- The submonoid generated by `S ∪ {fbVal m E S}`. -/
noncomputable def adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) : AddSubmonoid (Fin p → ℕ) :=
  AddSubmonoid.closure ((S : Set (Fin p → ℕ)) ∪ {fbVal m E S})

theorem adjoinFrob_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) :
    adjoinFrob m E S = AddSubmonoid.closure ((S : Set (Fin p → ℕ)) ∪ {fbVal m E S}) := by
  rw [adjoinFrob]

private lemma adjoinFrob_add_closed {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    ∀ x ∈ (S : Set (Fin p → ℕ)) ∪ {fbVal m E S}, ∀ y ∈ (S : Set (Fin p → ℕ)) ∪ {fbVal m E S},
      x + y ∈ (S : Set (Fin p → ℕ)) ∪ {fbVal m E S} := by
  have hfR := fbVal_mem_bigSemigroup_of_mem_ST m hS hne
  have hle := le_bigSemigroup_of_mem_ST hS
  have hfz : ∀ z ∈ bigSemigroup E, z ≠ 0 →
      fbVal m E S + z ∈ (S : Set (Fin p → ℕ)) ∪ {fbVal m E S} := fun z hzR hz0 ↦
    Or.inl (mem_of_monoLT_fbVal m hS ((bigSemigroup E).add_mem hfR hzR)
      (monoLT_add_of_ne_zero m (fbVal m E S) hz0))
  rintro x (hxS | rfl) y (hyS | rfl)
  · exact Or.inl (S.add_mem hxS hyS)
  · by_cases hx0 : x = 0; · simp [hx0]
    · rw [add_comm]; exact hfz x (hle hxS) hx0
  · by_cases hy0 : y = 0; · simp [hy0]
    · exact hfz y (hle hyS) hy0
  · exact hfz _ hfR (fbVal_ne_zero_of_mem_ST m hS hne)

theorem coe_adjoinFrob_of_mem_ST {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    (adjoinFrob m E S : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) ∪ {fbVal m E S} := by
  rw [adjoinFrob_def]; refine le_antisymm ?_ AddSubmonoid.subset_closure
  exact (SetLike.coe_subset_coe.mpr (AddSubmonoid.closure_le.mpr (by rw [insertSemigroup_def]) :
    _ ≤ insertSemigroup S (fbVal m E S) (adjoinFrob_add_closed m hS hne))).trans
    (insertSemigroup_def _ _ _).le

lemma mem_adjoinFrob_iff {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E)
    {x : Fin p → ℕ} : x ∈ adjoinFrob m E S ↔ x ∈ S ∨ x = fbVal m E S := by
  rw [← SetLike.mem_coe, coe_adjoinFrob_of_mem_ST m hS hne, Set.mem_union,
    Set.mem_singleton_iff, SetLike.mem_coe]

theorem le_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) : S ≤ adjoinFrob m E S := by
  rw [adjoinFrob_def]; exact fun _ hx ↦ AddSubmonoid.subset_closure (Or.inl hx)

theorem adjoinFrob_le_bigSemigroup {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    adjoinFrob m E S ≤ bigSemigroup E := by
  rw [adjoinFrob_def, AddSubmonoid.closure_le]; rintro x (hxS | rfl)
  · exact le_bigSemigroup_of_mem_ST hS hxS
  · exact fbVal_mem_bigSemigroup_of_mem_ST m hS hne

theorem fg_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) : (adjoinFrob m E S).FG := by
  classical
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hS
  refine AddSubmonoid.isAddFG_iff.mpr ⟨insert (fbVal m E S) G, le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le, Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨AddSubmonoid.subset_closure (Or.inr rfl), fun g hg ↦
      le_adjoinFrob m E S (hG ▸ AddSubmonoid.subset_closure hg)⟩
  · rw [adjoinFrob_def, AddSubmonoid.closure_le]; rintro x (hxS | rfl)
    · exact AddSubmonoid.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
        (hG.symm ▸ hxS)
    · exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))

theorem intCone_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    intCone (adjoinFrob m E S : Set (Fin p → ℕ)) = intCone E :=
  le_antisymm (intCone_bigSemigroup (E := E) ▸ intCone_mono
    (SetLike.coe_subset_coe.mpr (adjoinFrob_le_bigSemigroup m hS hne)))
    ((intCone_eq_of_mem_ST hS) ▸ intCone_mono (SetLike.coe_subset_coe.mpr (le_adjoinFrob m E S)))

theorem gaps_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    gaps (adjoinFrob m E S) = gaps S \ {fbVal m E S} := by
  rw [gaps_def, gaps_def, intCone_adjoinFrob m hS hne, intCone_eq_of_mem_ST hS,
    coe_adjoinFrob_of_mem_ST m hS hne]
  ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; tauto

theorem genus_adjoinFrob_add_one {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    genus (adjoinFrob m E S) + 1 = genus S := by
  have hS_fin := (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).2
  have hf_gap : fbVal m E S ∈ gaps S := mem_gaps_iff.mpr ⟨intCone_eq_of_mem_ST hS ▸
    bigSemigroup_le_intCone E (fbVal_mem_bigSemigroup_of_mem_ST m hS hne),
    fbVal_notMem_of_mem_ST m hS hne⟩
  rw [genus_def, genus_def, gaps_adjoinFrob m hS hne]
  have hcard := Set.ncard_insert_of_notMem (a := fbVal m E S)
    (s := gaps S \ {fbVal m E S}) (fun h ↦ h.2 rfl) hS_fin.sdiff
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hf_gap] at hcard; exact hcard.symm

theorem genus_eq_genus_adjoinFrob_add_one {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hne : S ≠ bigSemigroup E) : genus S = genus (adjoinFrob m E S) + 1 :=
  (genus_adjoinFrob_add_one m hS hne).symm

theorem multSet_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    multSet (adjoinFrob m E S) = E := by
  have hE := isIncomparable_of_ST_nonempty hS
  have hE_sub : E ⊆ (adjoinFrob m E S : Set (Fin p → ℕ)) :=
    ((mem_ST_iff.mp hS).2.2 ▸ multSet_subset S).trans
      (SetLike.coe_subset_coe.mpr (le_adjoinFrob m E S))
  have hR_le := adjoinFrob_le_bigSemigroup m hS hne
  ext x; rw [mem_multSet_iff, intCone_adjoinFrob m hS hne]; constructor
  · rintro ⟨hxT, hx0, hmin⟩
    obtain ⟨e, heE, hex⟩ := exists_mult_le_of_mem (hR_le hxT) hx0
    rw [multSet_bigSemigroup hE] at heE; rw [intCone_bigSemigroup] at hex
    exact (hmin e (hE_sub heE) ((isIncomparable_iff.mp hE).2.1 e heE) hex) ▸ heE
  · intro hxE; refine ⟨hE_sub hxE, (isIncomparable_iff.mp hE).2.1 x hxE, fun y hyT hy0 hyx ↦ ?_⟩
    obtain ⟨e, heE, hey⟩ := exists_mult_le_of_mem (hR_le hyT) hy0
    rw [multSet_bigSemigroup hE] at heE; rw [intCone_bigSemigroup] at hey
    have hex := (isIncomparable_iff.mp hE).2.2 e heE x hxE (leMonoid_trans hey hyx)
    subst hex; exact leMonoid_antisymm hyx hey

/-- Lemma `\ref{strongUnionFrob}`: adjoining `fbVal m E S` to `S ∈ ST E \ {R(E)}` stays in
`ST E`. -/
theorem adjoinFrob_mem_ST {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    adjoinFrob m E S ∈ ST E := by
  have hS_st := mem_ST_iff.mp hS; have hS_c := isCSemigroup_iff.mp hS_st.1
  have hT_c : IsCSemigroup (adjoinFrob m E S) :=
    isCSemigroup_iff.mpr ⟨fg_adjoinFrob m hS_c.1, (gaps_adjoinFrob m hS hne) ▸ hS_c.2.sdiff⟩
  have hT_mult := multSet_adjoinFrob m hS hne
  have hfR := fbVal_mem_bigSemigroup_of_mem_ST m hS hne
  have hT_strong : IsStrong (adjoinFrob m E S) := by
    rw [isStrong_iff]; intro x hxT hx0 y hyT hy0 hxy; rw [hT_mult]
    have hfrom_f : ∀ z ∈ adjoinFrob m E S, z ≠ 0 →
        ∃ e ∈ E, leMonoid (adjoinFrob m E S) e (fbVal m E S + z) := fun z hzT hz0 ↦ by
      rcases mem_bigSemigroup_iff.mp (adjoinFrob_le_bigSemigroup m hS hne hzT) with
        hz_z | ⟨e, heE, d, hdC, hze⟩; · exact (hz0 hz_z).elim
      rcases mem_bigSemigroup_iff.mp hfR with hf_z | ⟨ef, hefE, df, hdfC, hfe⟩
      · exact (fbVal_ne_zero_of_mem_ST m hS hne hf_z).elim
      refine ⟨e, heE, leMonoid_iff.mpr ⟨fbVal m E S + d, ?_, by rw [hze]; abel⟩⟩
      by_cases hd0 : d = 0
      · rw [hd0, add_zero]; exact (mem_adjoinFrob_iff m hS hne).mpr (Or.inr rfl)
      · exact le_adjoinFrob m E S (mem_of_monoLT_fbVal m hS (mem_bigSemigroup_iff.mpr
          (Or.inr ⟨ef, hefE, df + d, (intCone E).add_mem hdfC hdC, by rw [hfe]; abel⟩))
          (monoLT_add_of_ne_zero m (fbVal m E S) hd0))
    rcases (mem_adjoinFrob_iff m hS hne).mp hxT with hxS | rfl
    · rcases (mem_adjoinFrob_iff m hS hne).mp hyT with hyS | rfl
      · obtain ⟨e, he_mult, hle⟩ := (isStrong_iff.mp hS_st.2.1) x hxS hx0 y hyS hy0 hxy
        exact ⟨e, hS_st.2.2 ▸ he_mult, leMonoid_mono (le_adjoinFrob m E S) hle⟩
      · obtain ⟨e, heE, hle⟩ := hfrom_f x hxT hx0; rw [add_comm] at hle; exact ⟨e, heE, hle⟩
    · exact hfrom_f y hyT hy0
  exact mem_ST_iff.mpr ⟨hT_c, hT_strong, hT_mult⟩

theorem fbVal_mem_extraGensSet_adjoinFrob {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hne : S ≠ bigSemigroup E) : fbVal m E S ∈ extraGensSet (adjoinFrob m E S) := by
  have hf_notS := fbVal_notMem_of_mem_ST m hS hne
  rw [mem_extraGensSet_iff, mem_msgSet_iff, multSet_adjoinFrob m hS hne]
  refine ⟨⟨(mem_adjoinFrob_iff m hS hne).mpr (Or.inr rfl), fbVal_ne_zero_of_mem_ST m hS hne,
    fun y hyT hy0 hyf ↦ ?_⟩,
    fun hfE ↦ hf_notS (multSet_subset S ((mem_ST_iff.mp hS).2.2.symm ▸ hfE))⟩
  obtain ⟨z, hzT, hyz⟩ := leMonoid_iff.mp hyf; by_cases hz0 : z = 0; · simpa [hz0] using hyz
  rcases (mem_adjoinFrob_iff m hS hne).mp hyT with hyS | rfl
  · rcases (mem_adjoinFrob_iff m hS hne).mp hzT with hzS | rfl
    · exact (hf_notS (hyz ▸ S.add_mem hyS hzS)).elim
    · exact (hy0 (add_right_cancel (b := fbVal m E S) (hyz.trans (zero_add _).symm))).elim
  · exact (hz0 (add_left_cancel (a := fbVal m E S) (hyz.trans (add_zero _).symm))).elim

end AdjoinFrobenius

/-! ### Removing a Minimal Generator (`SistMin_S_menos_a` and `SmenosXstrong`) -/

section RemoveGenerator

/-- The submonoid `S \ {a}` obtained by removing a minimal generator `a ∈ msgSet S`. -/
def sdiffGenSubmonoid {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) : AddSubmonoid (Fin p → ℕ) where
  carrier := (S : Set (Fin p → ℕ)) \ {a}
  zero_mem' := ⟨S.zero_mem, fun h0 ↦ (mem_msgSet_iff.mp ha).2.1 h0.symm⟩
  add_mem' := by
    rintro x y ⟨hxS, hxne⟩ ⟨hyS, hyne⟩; refine ⟨S.add_mem hxS hyS, fun hxy ↦ ?_⟩
    by_cases hx0 : x = 0; · subst hx0; rw [zero_add] at hxy; exact hyne hxy
    by_cases hy0 : y = 0; · subst hy0; rw [add_zero] at hxy; exact hxne hxy
    have hxeq := (mem_msgSet_iff.mp ha).2.2 x hxS hx0 (leMonoid_iff.mpr ⟨y, hyS, hxy⟩)
    exact hy0 (add_left_cancel (a := x) (by rw [hxy, hxeq, add_zero]))

theorem sdiffGenSubmonoid_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) :
    (sdiffGenSubmonoid S ha : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {a} := by
  rw [sdiffGenSubmonoid]; rfl

lemma mem_sdiffGenSubmonoid_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) {x : Fin p → ℕ} : x ∈ sdiffGenSubmonoid S ha ↔ x ∈ S ∧ x ≠ a := by
  rw [← SetLike.mem_coe, sdiffGenSubmonoid_def, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe]

theorem sdiffGenSubmonoid_le {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) : sdiffGenSubmonoid S ha ≤ S := fun _ hx ↦
  (mem_sdiffGenSubmonoid_iff ha).mp hx |>.1

theorem adjoinFrob_sdiff_fbVal {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    sdiffGenSubmonoid (adjoinFrob m E S)
      (mem_extraGensSet_iff.mp (fbVal_mem_extraGensSet_adjoinFrob m hS hne)).1 = S := by
  ext x; rw [mem_sdiffGenSubmonoid_iff, mem_adjoinFrob_iff m hS hne]
  exact ⟨fun ⟨hx, hxne⟩ ↦ hx.resolve_right hxne,
    fun hxS ↦ ⟨Or.inl hxS, fun hxf ↦ fbVal_notMem_of_mem_ST m hS hne (hxf ▸ hxS)⟩⟩

theorem fg_sdiffGenSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {a : Fin p → ℕ} (ha : a ∈ msgSet S) : (sdiffGenSubmonoid S ha).FG :=
  fg_of_le_of_finite_sdiff (sdiffGenSubmonoid_le S ha) hS <|
    (Set.finite_singleton a).subset fun _ ⟨hxS, hx⟩ ↦
      by_contra fun hne ↦ hx ((mem_sdiffGenSubmonoid_iff ha).mpr ⟨hxS, hne⟩)

theorem intCone_sdiffGenSubmonoid {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) :
    intCone (sdiffGenSubmonoid S ha : Set (Fin p → ℕ)) = intCone (S : Set (Fin p → ℕ)) := by
  refine le_antisymm (intCone_mono (SetLike.coe_subset_coe.mpr (sdiffGenSubmonoid_le S ha)))
    (intCone_le_of_subset_intCone fun x hxS ↦ ?_)
  by_cases hxa : x = a
  · subst hxa
    have h2 : 2 • x ≠ x := by
      have h := add_nsmul_ne_self (k := 2) (u := 0) (by decide) (mem_msgSet_iff.mp ha).2.1
      rwa [zero_add] at h
    exact (nsmul_mem_intCone_iff (by decide : 0 < 2)).mp
      (subset_intCone ((mem_sdiffGenSubmonoid_iff ha).mpr ⟨S.nsmul_mem hxS 2, h2⟩))
  · exact subset_intCone ((mem_sdiffGenSubmonoid_iff ha).mpr ⟨hxS, hxa⟩)

theorem gaps_sdiffGenSubmonoid {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) {a : Fin p → ℕ}
    (ha : a ∈ msgSet S) : gaps (sdiffGenSubmonoid S ha) = insert a (gaps S) := by
  rw [gaps_def, gaps_def, intCone_sdiffGenSubmonoid S ha, sdiffGenSubmonoid_def]
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe, Set.mem_insert_iff]
  refine ⟨fun ⟨hxC, hnx⟩ ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hxC, fun h ↦ hnx ⟨h, hxa⟩⟩,
    ?_⟩
  rintro (rfl | ⟨hxC, hxS⟩)
  · exact ⟨subset_intCone (msgSet_subset S ha), fun h ↦ h.2 rfl⟩
  · exact ⟨hxC, fun h ↦ hxS h.1⟩

theorem isCSemigroup_sdiffGenSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {a : Fin p → ℕ} (ha : a ∈ msgSet S) :
    IsCSemigroup (sdiffGenSubmonoid S ha) := by
  rw [isCSemigroup_iff] at hS ⊢
  exact ⟨fg_sdiffGenSubmonoid hS.1 ha, (gaps_sdiffGenSubmonoid S ha) ▸ hS.2.insert a⟩

theorem genus_sdiffGenSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup S)
    {a : Fin p → ℕ} (ha : a ∈ msgSet S) : genus (sdiffGenSubmonoid S ha) = genus S + 1 := by
  have ha_notGap : a ∉ gaps S := fun h ↦ (mem_gaps_iff.mp h).2 (msgSet_subset S ha)
  rw [genus_def, genus_def, gaps_sdiffGenSubmonoid S ha,
    Set.ncard_insert_of_notMem ha_notGap (isCSemigroup_iff.mp hS).2]

theorem multSet_sdiffGenSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    multSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) = multSet S := by
  have ha_msg := (mem_extraGensSet_iff.mp ha).1; let Sa := sdiffGenSubmonoid S ha_msg
  have hint := intCone_sdiffGenSubmonoid S ha_msg; have _ := intCone_multSet_eq hS
  change multSet Sa = multSet S; ext e; rw [mem_multSet_iff, mem_multSet_iff, hint]; constructor
  · rintro ⟨heSa, he0, hmin⟩
    obtain ⟨m, hm_mult, hme⟩ := exists_mult_le_of_mem (sdiffGenSubmonoid_le S ha_msg heSa) he0
    have hm_m := mem_multSet_iff.mp hm_mult
    have hm_ne : m ≠ a := fun hma ↦ (mem_extraGensSet_iff.mp ha).2 (hma ▸ hm_mult)
    exact (hmin m ((mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hm_m.1, hm_ne⟩)
      hm_m.2.1 hme) ▸ hm_m
  · rintro ⟨heS, he0, hmin⟩
    have he_ne : e ≠ a := fun hea ↦ (mem_extraGensSet_iff.mp ha).2 (hea ▸ mem_multSet_iff.mpr
      ⟨heS, he0, fun y hy hy0 hye ↦ hmin y hy hy0 (hint ▸ hye)⟩)
    exact ⟨(mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨heS, he_ne⟩, he0,
      fun y hy hy0 hye ↦ hmin y (sdiffGenSubmonoid_le S ha_msg hy) hy0 hye⟩

/-- Forward direction of `Strong_arXiv.tex`, line 207: if `x ∈ S \ {0}` and `S \ {x}` is the
carrier of a submonoid `T` (in particular, a `C`-semigroup), then `x ∈ msgSet S`. -/
theorem mem_msgSet_of_submonoid_sdiff_singleton {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {x : Fin p → ℕ} (hxS : x ∈ S) (hx0 : x ≠ 0) {T : AddSubmonoid (Fin p → ℕ)}
    (hT : (T : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {x}) : x ∈ msgSet S := by
  refine mem_msgSet_iff.mpr ⟨hxS, hx0, fun y hyS hy0 hyx ↦ ?_⟩
  by_contra hy_ne
  obtain ⟨z, hzS, hyz⟩ := leMonoid_iff.mp hyx
  have hz_ne : z ≠ x := fun hzx ↦ by
    subst hzx
    exact hy0 (add_right_cancel (b := z) (hyz.trans (zero_add z).symm))
  have hyT : y ∈ T := by
    rw [← SetLike.mem_coe, hT]
    exact ⟨hyS, hy_ne⟩
  have hzT : z ∈ T := by
    rw [← SetLike.mem_coe, hT]
    exact ⟨hzS, hz_ne⟩
  have hxT : x ∈ T := hyz ▸ T.add_mem hyT hzT
  rw [← SetLike.mem_coe, hT] at hxT
  exact hxT.2 rfl

/-- Full equivalence of `Strong_arXiv.tex`, line 207 (first sentence): for `S ∈ ST E` and
`x ∈ S \ {0}`, `S \ {x}` is a `C`-semigroup if and only if `x ∈ msgSet S`. -/
theorem isCSemigroup_sdiff_singleton_iff {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) {x : Fin p → ℕ} (hxS : x ∈ S) (hx0 : x ≠ 0) :
    (∃ T : AddSubmonoid (Fin p → ℕ),
      (T : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {x} ∧ IsCSemigroup T) ↔
      x ∈ msgSet S := by
  constructor
  · rintro ⟨T, hT_eq, _⟩
    exact mem_msgSet_of_submonoid_sdiff_singleton hxS hx0 hT_eq
  · intro hx_msg
    exact ⟨sdiffGenSubmonoid S hx_msg, sdiffGenSubmonoid_def S hx_msg,
      isCSemigroup_sdiffGenSubmonoid (mem_ST_iff.mp hS).1 hx_msg⟩

/-- Forward direction of `Strong_arXiv.tex`, line 207 (second sentence): for `S ∈ ST E` and
`x ∈ S \ {0}`, if a `C`-semigroup (or submonoid) `T` with carrier `S \ {x}` satisfies
`multSet T = E`, then `x ∈ extraGensSet S`. -/
theorem mem_extraGensSet_of_multSet_sdiff_singleton_eq {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) {x : Fin p → ℕ} (hxS : x ∈ S) (hx0 : x ≠ 0)
    {T : AddSubmonoid (Fin p → ℕ)} (hT : (T : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {x})
    (hT_mult : multSet T = E) : x ∈ extraGensSet S := by
  have hx_msg := mem_msgSet_of_submonoid_sdiff_singleton hxS hx0 hT
  refine mem_extraGensSet_iff.mpr ⟨hx_msg, fun hx_mult ↦ ?_⟩
  rw [(mem_ST_iff.mp hS).2.2, ← hT_mult] at hx_mult
  have hxT : x ∈ T := multSet_subset T hx_mult
  rw [← SetLike.mem_coe, hT] at hxT
  exact hxT.2 rfl

/-- Full equivalence of `Strong_arXiv.tex`, line 207 (second sentence): for `S ∈ ST E` and
`x ∈ S \ {0}`, there exists a `C`-semigroup `T` with carrier `S \ {x}` and `multSet T = E`
if and only if `x ∈ extraGensSet S`. -/
theorem multSet_sdiff_singleton_eq_iff {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) {x : Fin p → ℕ} (hxS : x ∈ S) (hx0 : x ≠ 0) :
    (∃ T : AddSubmonoid (Fin p → ℕ),
      (T : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {x} ∧ IsCSemigroup T ∧ multSet T = E) ↔
      x ∈ extraGensSet S := by
  have hS_st := mem_ST_iff.mp hS
  have hS_fg := (isCSemigroup_iff.mp hS_st.1).1
  constructor
  · rintro ⟨T, hT_eq, _, hT_mult⟩
    exact mem_extraGensSet_of_multSet_sdiff_singleton_eq hS hxS hx0 hT_eq hT_mult
  · intro hx_ex
    have hx_msg := (mem_extraGensSet_iff.mp hx_ex).1
    refine ⟨sdiffGenSubmonoid S hx_msg, sdiffGenSubmonoid_def S hx_msg,
      isCSemigroup_sdiffGenSubmonoid hS_st.1 hx_msg, ?_⟩
    rw [multSet_sdiffGenSubmonoid hS_fg hx_ex, hS_st.2.2]

/-- General minimal-generator bound for `S \ {a}` (cf. `[Csemigroup]` Lemma 3). -/
theorem msgSet_sdiffGenSubmonoid_subset {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {a : Fin p → ℕ} (ha : a ∈ msgSet S) :
    msgSet (sdiffGenSubmonoid S ha) ⊆
      (msgSet S \ {a}) ∪ ({2 • a, 3 • a} : Set (Fin p → ℕ)) ∪
        (fun x ↦ a + x) '' (msgSet S \ {a}) := by
  have ha_m := mem_msgSet_iff.mp ha; intro x hx; have hx_m := mem_msgSet_iff.mp hx
  have hxS := sdiffGenSubmonoid_le S ha hx_m.1
  have hxa : x ≠ a := ((mem_sdiffGenSubmonoid_iff ha).mp hx_m.1).2
  by_cases hx_msgS : x ∈ msgSet S; · exact Or.inl (Or.inl ⟨hx_msgS, hxa⟩)
  rw [mem_msgSet_iff] at hx_msgS; push Not at hx_msgS
  obtain ⟨u, huS, hu0, hux, hux_ne⟩ := hx_msgS hxS hx_m.2.1
  obtain ⟨v, hvS, huv⟩ := leMonoid_iff.mp hux
  have hv0 : v ≠ 0 := fun h0 ↦ hux_ne (by simpa [h0] using huv)
  have h_a : u = a ∨ v = a := by
    by_contra hno; push Not at hno
    exact hux_ne (hx_m.2.2 u ((mem_sdiffGenSubmonoid_iff ha).mpr ⟨huS, hno.1⟩) hu0
      (leMonoid_iff.mpr ⟨v, (mem_sdiffGenSubmonoid_iff ha).mpr ⟨hvS, hno.2⟩, huv⟩))
  obtain ⟨w, hwS, hw0, haw⟩ : ∃ w ∈ S, w ≠ 0 ∧ a + w = x := by
    rcases h_a with hua | hva
    · exact ⟨v, hvS, hv0, hua ▸ huv⟩
    · exact ⟨u, huS, hu0, (add_comm a u).trans (hva ▸ huv)⟩
  by_cases hwa : w = a; · exact Or.inl (Or.inr (Or.inl (by rw [← haw, hwa, two_nsmul])))
  by_cases hw_msg : w ∈ msgSet S; · exact Or.inr ⟨w, ⟨hw_msg, hwa⟩, haw⟩
  rw [mem_msgSet_iff] at hw_msg; push Not at hw_msg
  obtain ⟨y, hyS, hy0, hyw, hyw_ne⟩ := hw_msg hwS hw0
  obtain ⟨z, hzS, hyz⟩ := leMonoid_iff.mp hyw
  have hz0 : z ≠ 0 := fun h0 ↦ hyw_ne (by simpa [h0] using hyz)
  have h_eq_a : ∀ p₁ q₁, p₁ ∈ S → p₁ ≠ 0 → q₁ ∈ S → q₁ ≠ 0 → p₁ + q₁ = w → p₁ = a := by
    intro p₁ q₁ hpS hp0 hqS hq0 hpq; by_contra hp_ne
    have haq_ne : a + q₁ ≠ a := fun h ↦ hq0 (add_left_cancel (a := a) (h.trans (add_zero a).symm))
    have hpx : p₁ = x := hx_m.2.2 p₁ ((mem_sdiffGenSubmonoid_iff ha).mpr ⟨hpS, hp_ne⟩) hp0
      (leMonoid_iff.mpr ⟨a + q₁, (mem_sdiffGenSubmonoid_iff ha).mpr
        ⟨S.add_mem ha_m.1 hqS, haq_ne⟩, by rw [← haw, ← hpq]; abel⟩)
    have hsum := congrArg coordSum (show a + (p₁ + q₁) = p₁ by rw [hpq, haw, hpx])
    simp only [coordSum_add] at hsum; exact ha_m.2.1 (coordSum_eq_zero_iff.mp (by omega))
  have hya := h_eq_a y z hyS hy0 hzS hz0 hyz
  have hza := h_eq_a z y hzS hz0 hyS hy0 ((add_comm z y).trans hyz)
  exact Or.inl (Or.inr (Or.inr (by rw [← haw, ← hyz, hya, hza, three_nsmul_eq, two_nsmul]; rfl)))

private lemma notMem_msgSet_sdiff_of_add {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {a x e c : Fin p → ℕ} (ha : a ∈ extraGensSet S) (he : e ∈ multSet S) (hcS : c ∈ S)
    (hc0 : c ≠ 0) (hc_ne : c ≠ a) (hsum : e + c = x) :
    x ∉ msgSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) := by
  have ha_msg := (mem_extraGensSet_iff.mp ha).1; have he_m := mem_multSet_iff.mp he
  have he_ne : e ≠ a := fun h ↦ (mem_extraGensSet_iff.mp ha).2 (h ▸ he)
  intro hmem
  have he_eq := (mem_msgSet_iff.mp hmem).2.2 e
    ((mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨he_m.1, he_ne⟩) he_m.2.1
    (leMonoid_iff.mpr ⟨c, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨hcS, hc_ne⟩, hsum⟩)
  exact hc0 (add_left_cancel (a := e) (by rw [← he_eq] at hsum; exact hsum.trans (add_zero e).symm))

private lemma three_nsmul_notMem_msgSet_sdiff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hstrong : IsStrong S) {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    3 • a ∉ msgSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) := by
  have ha_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
  have h2a_ne : a ≠ 2 • a := by
    have h := add_nsmul_ne_self (k := 2) (u := 0) (by decide) ha_m.2.1
    rw [zero_add] at h; exact h.symm
  obtain ⟨e, he_mult, hle⟩ := (isStrong_iff.mp hstrong) a ha_m.1 ha_m.2.1 (2 • a)
    (S.nsmul_mem ha_m.1 2) (nsmul_ne_zero_of_pos (by decide) ha_m.2.1) h2a_ne
  obtain ⟨c, hcS, hce⟩ := leMonoid_iff.mp hle
  have hsum : e + c = 3 • a := by rw [hce, three_nsmul_eq]
  have he_ne : e ≠ a := fun h ↦ (mem_extraGensSet_iff.mp ha).2 (h ▸ he_mult)
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, add_zero] at hsum
    exact he_ne ((mem_msgSet_iff.mp (multSet_subset_msgSet S he_mult)).2.2 a ha_m.1 ha_m.2.1
      (leMonoid_iff.mpr ⟨2 • a, S.nsmul_mem ha_m.1 2, by rw [hsum, three_nsmul_eq]⟩)).symm
  have hc_ne : c ≠ a := fun hca ↦ he_ne ((mem_msgSet_iff.mp (multSet_subset_msgSet S he_mult)).2.2
    a ha_m.1 ha_m.2.1 (leMonoid_iff.mpr ⟨a, ha_m.1, by
      rw [show e = 2 • a from add_right_cancel (b := a)
        (by calc e + a = e + c := by rw [hca]
              _ = 2 • a + a := by rw [hsum, three_nsmul_eq, add_comm]), two_nsmul]⟩)).symm
  exact notMem_msgSet_sdiff_of_add ha he_mult hcS hc0 hc_ne hsum

private lemma add_extraGens_notMem_msgSet_sdiff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hstrong : IsStrong S) {a a' : Fin p → ℕ} (ha : a ∈ extraGensSet S)
    (ha' : a' ∈ extraGensSet S) (hne : a ≠ a') :
    a + a' ∉ msgSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) := by
  have ha_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
  have ha'_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha').1
  obtain ⟨e, he_mult, hle⟩ := (isStrong_iff.mp hstrong) a ha_m.1 ha_m.2.1 a' ha'_m.1 ha'_m.2.1 hne
  obtain ⟨c, hcS, hsum⟩ := leMonoid_iff.mp hle
  have he_ne : e ≠ a := fun h ↦ (mem_extraGensSet_iff.mp ha).2 (h ▸ he_mult)
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, add_zero] at hsum
    exact he_ne ((mem_msgSet_iff.mp (multSet_subset_msgSet S he_mult)).2.2 a ha_m.1 ha_m.2.1
      (leMonoid_iff.mpr ⟨a', ha'_m.1, hsum.symm⟩)).symm
  have hc_ne : c ≠ a := fun hca ↦ (mem_extraGensSet_iff.mp ha').2
    ((add_right_cancel (b := a) (by
      calc e + a = e + c := by rw [hca]
        _ = a' + a := hsum.trans (add_comm a a')) : e = a') ▸ he_mult)
  exact notMem_msgSet_sdiff_of_add ha he_mult hcS hc0 hc_ne hsum

theorem msgSet_sdiffGenSubmonoid_sdiff_multSet_subset {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hstrong : IsStrong S) {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    msgSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) \ multSet S ⊆
      (extraGensSet S \ {a}) ∪ {2 • a} ∪ (fun e ↦ a + e) '' multSet S := by
  rintro x ⟨hx_msg, hx_not_mult⟩
  rcases msgSet_sdiffGenSubmonoid_subset (mem_extraGensSet_iff.mp ha).1 hx_msg with
    (⟨hx_msgS, hx_ne_a⟩ | (rfl | rfl)) | ⟨y, ⟨hy_msgS, hy_ne_a⟩, rfl⟩
  · exact Or.inl (Or.inl ⟨mem_extraGensSet_iff.mpr ⟨hx_msgS, hx_not_mult⟩, hx_ne_a⟩)
  · exact Or.inl (Or.inr rfl)
  · exact (three_nsmul_notMem_msgSet_sdiff hstrong ha hx_msg).elim
  · by_cases hy_mult : y ∈ multSet S; · exact Or.inr ⟨y, hy_mult, rfl⟩
    · exact (add_extraGens_notMem_msgSet_sdiff hstrong ha
        (mem_extraGensSet_iff.mpr ⟨hy_msgS, hy_mult⟩)
        (Ne.symm (by simpa [Set.mem_singleton_iff] using hy_ne_a)) hx_msg).elim

/-- Lemma `\ref{SistMin_S_menos_a}`: containment for `extraGensSet (S \ {a})` when `S` is
strong and `a ∈ extraGensSet S`. -/
theorem extraGensSet_sdiffGenSubmonoid_subset {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) (hstrong : IsStrong S) {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    extraGensSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) ⊆
      (extraGensSet S \ {a}) ∪ {2 • a} ∪ (fun e ↦ a + e) '' multSet S := by
  intro x hx; rw [mem_extraGensSet_iff, multSet_sdiffGenSubmonoid hS ha] at hx
  exact msgSet_sdiffGenSubmonoid_sdiff_multSet_subset hstrong ha hx

/-- Conditions `(C1)` and `(C2)` of Lemma `\ref{SmenosXstrong}` characterizing when `S \ {a}`
remains strong. -/
def SatisfiesStrongRemovalConds {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (a : Fin p → ℕ) : Prop :=
  (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S, ∀ a₂ ∈ extraGensSet S,
    a₁ ≠ a₂ → a + e = a₁ + a₂ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e)) ∧
  (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S,
    a + e = 3 • a₁ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e))

theorem satisfiesStrongRemovalConds_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (a : Fin p → ℕ) :
    SatisfiesStrongRemovalConds S a =
      ((∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S, ∀ a₂ ∈ extraGensSet S,
        a₁ ≠ a₂ → a + e = a₁ + a₂ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e)) ∧
      (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S,
        a + e = 3 • a₁ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e))) := by
  rw [SatisfiesStrongRemovalConds]

lemma satisfiesStrongRemovalConds_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {a : Fin p → ℕ} :
    SatisfiesStrongRemovalConds S a ↔
      (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S, ∀ a₂ ∈ extraGensSet S,
        a₁ ≠ a₂ → a + e = a₁ + a₂ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e)) ∧
      (∀ e ∈ multSet S, ∀ a₁ ∈ extraGensSet S,
        a + e = 3 • a₁ → ∃ e₁ ∈ multSet S, e₁ ≠ e ∧ leMonoid S e₁ (a + e)) := by
  rw [satisfiesStrongRemovalConds_def]

theorem leMonoid_sdiffGenSubmonoid_add_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {a : Fin p → ℕ} (ha : a ∈ msgSet S) {e e₁ : Fin p → ℕ} :
    (e₁ ≠ e ∧ leMonoid S e₁ (a + e)) ↔ leMonoid (sdiffGenSubmonoid S ha) e₁ (a + e) := by
  constructor
  · rintro ⟨hne, hle⟩; obtain ⟨s, hsS, hsum⟩ := leMonoid_iff.mp hle
    have hsa : s ≠ a := fun hsa ↦ hne (add_right_cancel (b := a)
      (by calc e₁ + a = e₁ + s := by rw [hsa]
            _ = e + a := hsum.trans (add_comm a e)))
    exact leMonoid_iff.mpr ⟨s, (mem_sdiffGenSubmonoid_iff ha).mpr ⟨hsS, hsa⟩, hsum⟩
  · intro hle; obtain ⟨s, hsSa, hsum⟩ := leMonoid_iff.mp hle
    obtain ⟨hsS, hsa⟩ := (mem_sdiffGenSubmonoid_iff ha).mp hsSa
    refine ⟨fun heq ↦ hsa (add_left_cancel (a := e) (by
      calc e + s = e₁ + s := by rw [heq]
        _ = e + a := hsum.trans (add_comm a e))), leMonoid_iff.mpr ⟨s, hsS, hsum⟩⟩

private lemma pair_extraGen_two_nsmul_sdiff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hstrong : IsStrong S) {a b : Fin p → ℕ} (ha : a ∈ extraGensSet S)
    (hb : b ∈ extraGensSet S) (hb_ne : b ≠ a) :
    ∃ e ∈ multSet S, leMonoid (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) e
      (b + 2 • a) := by
  have ha_msg := (mem_extraGensSet_iff.mp ha).1; have ha_m := mem_msgSet_iff.mp ha_msg
  have hb_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hb).1
  have hne2 : b ≠ 2 • a := fun h ↦ hb_ne
    (hb_m.2.2 a ha_m.1 ha_m.2.1 (leMonoid_iff.mpr ⟨a, ha_m.1, by rw [h, two_nsmul]⟩)).symm
  obtain ⟨e, he_mult, hle⟩ := (isStrong_iff.mp hstrong) b hb_m.1 hb_m.2.1 (2 • a)
    (S.nsmul_mem ha_m.1 2) (nsmul_ne_zero_of_pos (by decide) ha_m.2.1) hne2
  obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp hle
  have hua : u ≠ a := fun h ↦ by
    have he_eq : e = b + a := add_right_cancel (b := a) (by
      calc e + a = e + u := by rw [h]
        _ = b + 2 • a := hu_eq
        _ = (b + a) + a := by rw [two_nsmul, add_assoc])
    have hb_eq := (mem_msgSet_iff.mp (multSet_subset_msgSet S he_mult)).2.2 b hb_m.1 hb_m.2.1
      (leMonoid_iff.mpr ⟨a, ha_m.1, he_eq.symm⟩)
    exact ha_m.2.1 (add_left_cancel (a := b)
      (by rw [← hb_eq] at he_eq; exact he_eq.symm.trans (add_zero b).symm))
  exact ⟨e, he_mult, leMonoid_iff.mpr ⟨u, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨huS, hua⟩, hu_eq⟩⟩

/-- Lemma `\ref{SmenosXstrong}`: `S \ {a}` is strong iff `SatisfiesStrongRemovalConds S a`. -/
theorem isStrong_sdiffGenSubmonoid_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) (hstrong : IsStrong S) {a : Fin p → ℕ} (ha : a ∈ extraGensSet S) :
    IsStrong (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) ↔
      SatisfiesStrongRemovalConds S a := by
  have ha_msg := (mem_extraGensSet_iff.mp ha).1; have ha_m := mem_msgSet_iff.mp ha_msg
  let Sa := sdiffGenSubmonoid S ha_msg
  have hSa_fg : Sa.FG := fg_sdiffGenSubmonoid hS ha_msg
  have hmult_eq : multSet Sa = multSet S := multSet_sdiffGenSubmonoid hS ha
  change IsStrong Sa ↔ SatisfiesStrongRemovalConds S a
  rw [isStrong_iff_forall_extraGens hSa_fg, satisfiesStrongRemovalConds_iff]; constructor
  · rintro ⟨hpair, hcube⟩
    have mem_A_Sa : ∀ b ∈ extraGensSet S, b ≠ a → b ∈ extraGensSet Sa := fun b hb hbne ↦
      have hb_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hb).1
      mem_extraGensSet_iff.mpr ⟨mem_msgSet_iff.mpr ⟨(mem_sdiffGenSubmonoid_iff ha_msg).mpr
        ⟨hb_m.1, hbne⟩, hb_m.2.1, fun y hy hy0 hyb ↦ hb_m.2.2 y (sdiffGenSubmonoid_le S ha_msg hy)
        hy0 (leMonoid_mono (sdiffGenSubmonoid_le S ha_msg) hyb)⟩,
        hmult_eq.symm ▸ (mem_extraGensSet_iff.mp hb).2⟩
    refine ⟨fun e he a₁ ha₁ a₂ ha₂ hne heq ↦ ?_, fun e he a₁ ha₁ heq ↦ ?_⟩
    · have ha₁_ne : a₁ ≠ a := fun h ↦ (mem_extraGensSet_iff.mp ha₂).2
        ((add_left_cancel (a := a) (by calc a + e = a₁ + a₂ := heq
          _ = a + a₂ := by rw [h])) ▸ he)
      have ha₂_ne : a₂ ≠ a := fun h ↦ (mem_extraGensSet_iff.mp ha₁).2
        ((add_left_cancel (a := a) (by calc a + e = a₁ + a₂ := heq
          _ = a + a₁ := by rw [h, add_comm])) ▸ he)
      obtain ⟨e₁, he₁_mult, hle⟩ := hpair a₁ (mem_A_Sa a₁ ha₁ ha₁_ne)
        a₂ (mem_A_Sa a₂ ha₂ ha₂_ne) hne
      rw [hmult_eq] at he₁_mult; rw [← heq] at hle
      exact ⟨e₁, he₁_mult, (leMonoid_sdiffGenSubmonoid_add_iff ha_msg).mpr hle⟩
    · have ha₁_ne : a₁ ≠ a := fun h ↦ by
        have h2 : e = 2 • a₁ := add_left_cancel (a := a₁) (by
          calc a₁ + e = a + e := by rw [h]
            _ = 3 • a₁ := heq
            _ = a₁ + 2 • a₁ := three_nsmul_eq a₁)
        have ha₁_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₁).1
        have ha_eq := (mem_msgSet_iff.mp (multSet_subset_msgSet S he)).2.2 a₁ ha₁_m.1 ha₁_m.2.1
          (leMonoid_iff.mpr ⟨a₁, ha₁_m.1, by rw [h2, two_nsmul]⟩)
        exact (mem_extraGensSet_iff.mp ha₁).2 (ha_eq.symm ▸ he)
      obtain ⟨e₁, he₁_mult, hle⟩ := hcube a₁ (mem_A_Sa a₁ ha₁ ha₁_ne)
      rw [hmult_eq] at he₁_mult; rw [← heq] at hle
      exact ⟨e₁, he₁_mult, (leMonoid_sdiffGenSubmonoid_add_iff ha_msg).mpr hle⟩
  · rintro ⟨hc1, hc2⟩; rw [hmult_eq]
    have hsub := extraGensSet_sdiffGenSubmonoid_subset hS hstrong ha
    have h_S := (isStrong_iff_forall_extraGens hS).mp hstrong
    have h_add_e : ∀ x₁ ∈ extraGensSet Sa, ∀ e₂ ∈ multSet S,
        ∃ e ∈ multSet S, leMonoid Sa e (x₁ + (a + e₂)) := fun x₁ hx₁ e₂ he₂ ↦ by
      have hx₁_m := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hx₁).1
      have hne_a : x₁ + a ≠ a := fun h ↦ hx₁_m.2.1
        (add_right_cancel (b := a) (h.trans (zero_add a).symm))
      exact ⟨e₂, he₂, leMonoid_iff.mpr ⟨x₁ + a, (mem_sdiffGenSubmonoid_iff ha_msg).mpr
        ⟨S.add_mem (sdiffGenSubmonoid_le S ha_msg hx₁_m.1) ha_m.1, hne_a⟩, by abel⟩⟩
    refine ⟨fun x₁ hx₁ x₂ hx₂ hne ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hsub hx₂ with (⟨hx₂A, hx₂_ne⟩ | rfl) | ⟨e₂, he₂_mult, rfl⟩
      · rcases hsub hx₁ with (⟨hx₁A, _⟩ | rfl) | ⟨e₁, he₁_mult, rfl⟩
        · obtain ⟨e, he_mult, hle⟩ := h_S.1 x₁ hx₁A x₂ hx₂A hne
          obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp hle
          by_cases hua : u = a
          · obtain ⟨e', he'_mult, hle'⟩ := hc1 e he_mult x₁ hx₁A x₂ hx₂A hne
              (by rw [← hua, ← hu_eq, add_comm])
            exact ⟨e', he'_mult, by
              rw [← hu_eq, hua, add_comm]
              exact (leMonoid_sdiffGenSubmonoid_add_iff ha_msg).mp hle'⟩
          · exact ⟨e, he_mult, leMonoid_iff.mpr
              ⟨u, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨huS, hua⟩, hu_eq⟩⟩
        · obtain ⟨e, he_mult, hle⟩ := pair_extraGen_two_nsmul_sdiff hstrong ha hx₂A hx₂_ne
          rw [add_comm] at hle; exact ⟨e, he_mult, hle⟩
        · obtain ⟨e, he_mult, hle⟩ := h_add_e x₂ hx₂ e₁ he₁_mult
          rw [add_comm] at hle; exact ⟨e, he_mult, hle⟩
      · rcases hsub hx₁ with (⟨hx₁A, hx₁_ne⟩ | rfl) | ⟨e₁, he₁_mult, rfl⟩
        · exact pair_extraGen_two_nsmul_sdiff hstrong ha hx₁A hx₁_ne
        · exact (hne rfl).elim
        · obtain ⟨e, he_mult, hle⟩ := h_add_e (2 • a) hx₂ e₁ he₁_mult
          rw [add_comm] at hle; exact ⟨e, he_mult, hle⟩
      · exact h_add_e x₁ hx₁ e₂ he₂_mult
    · rcases hsub hx with (⟨hxA, _⟩ | rfl) | ⟨e₁, he₁_mult, rfl⟩
      · obtain ⟨e, he_mult, hle⟩ := h_S.2 x hxA
        obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp hle
        by_cases hua : u = a
        · obtain ⟨e', he'_mult, hle'⟩ := hc2 e he_mult x hxA (by rw [← hua, ← hu_eq, add_comm])
          exact ⟨e', he'_mult, by
            rw [← hu_eq, hua, add_comm]
            exact (leMonoid_sdiffGenSubmonoid_add_iff ha_msg).mp hle'⟩
        · exact ⟨e, he_mult, leMonoid_iff.mpr
            ⟨u, (mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨huS, hua⟩, hu_eq⟩⟩
      · obtain ⟨e, he_mult, hle⟩ := h_S.2 a ha; obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp hle
        exact ⟨e, he_mult, leMonoid_iff.mpr ⟨u + 3 • a, (mem_sdiffGenSubmonoid_iff ha_msg).mpr
          ⟨S.add_mem huS (S.nsmul_mem ha_m.1 3), add_nsmul_ne_self (by decide) ha_m.2.1⟩, by
          calc e + (u + 3 • a) = (e + u) + 3 • a := by abel
            _ = 3 • a + 3 • a := by rw [hu_eq]
            _ = 3 • (2 • a) := by rw [← add_nsmul, ← mul_nsmul]⟩⟩
      · have hne_a : 3 • a + 2 • e₁ ≠ a := by
          rw [add_comm]; exact add_nsmul_ne_self (by decide) ha_m.2.1
        exact ⟨e₁, he₁_mult, leMonoid_iff.mpr ⟨3 • a + 2 • e₁,
          (mem_sdiffGenSubmonoid_iff ha_msg).mpr
            ⟨S.add_mem (S.nsmul_mem ha_m.1 3) (S.nsmul_mem (multSet_subset S he₁_mult) 2), hne_a⟩,
          by rw [smul_add, three_nsmul_eq a, three_nsmul_eq e₁, two_nsmul, two_nsmul]; abel⟩⟩

theorem sdiffGenSubmonoid_mem_ST_iff {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) {a : Fin p → ℕ}
    (ha : a ∈ extraGensSet S) :
    sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1 ∈ ST E ↔
      SatisfiesStrongRemovalConds S a := by
  have hS_st := mem_ST_iff.mp hS; have hS_c := isCSemigroup_iff.mp hS_st.1
  have hSa_c := isCSemigroup_sdiffGenSubmonoid hS_st.1 (mem_extraGensSet_iff.mp ha).1
  have hSa_mult : multSet (sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1) = E := by
    rw [multSet_sdiffGenSubmonoid hS_c.1 ha, hS_st.2.2]
  rw [mem_ST_iff, isStrong_sdiffGenSubmonoid_iff hS_c.1 hS_st.2.1 ha]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hSa_c, h, hSa_mult⟩⟩

end RemoveGenerator

/-! ### The Rooted Tree $G(E)$ and Algorithm `\ref{AlgoritmoStrongTree}` -/

section StrongTreeAndAlgorithm

private lemma monoLT_of_monoLE_of_ne {p : ℕ} (m : MonomialOrder (Fin p))
    {x y : Fin p → ℕ} (hle : monoLE m x y) (hne : x ≠ y) : monoLT m x y := by
  rw [monoLE_def] at hle; rw [monoLT_def]
  exact lt_of_le_of_ne hle fun heq ↦ hne
    (Finsupp.equivFunOnFinite.symm.injective (m.toSyn.injective heq))

/-- Directed parent-to-child edge `(S, T)` in the rooted tree `G(E)`:
`S = adjoinFrob m E T` for `T ∈ ST E \ {R(E)}`. -/
def StrongTreeEdge {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S T : AddSubmonoid (Fin p → ℕ)) : Prop :=
  S ∈ ST E ∧ T ∈ ST E ∧ T ≠ bigSemigroup E ∧ S = adjoinFrob m E T

theorem strongTreeEdge_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S T : AddSubmonoid (Fin p → ℕ)) :
    StrongTreeEdge m E S T =
      (S ∈ ST E ∧ T ∈ ST E ∧ T ≠ bigSemigroup E ∧ S = adjoinFrob m E T) := by
  rw [StrongTreeEdge]

lemma strongTreeEdge_iff {p : ℕ} {m : MonomialOrder (Fin p)} {E : Set (Fin p → ℕ)}
    {S T : AddSubmonoid (Fin p → ℕ)} :
    StrongTreeEdge m E S T ↔
      S ∈ ST E ∧ T ∈ ST E ∧ T ≠ bigSemigroup E ∧ S = adjoinFrob m E T := by
  rw [strongTreeEdge_def]

theorem strongTreeEdge_iff_exists_sdiffGen {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S T : AddSubmonoid (Fin p → ℕ)} :
    StrongTreeEdge m E S T ↔
      S ∈ ST E ∧ T ∈ ST E ∧
        ∃ (a : Fin p → ℕ) (ha : a ∈ extraGensSet S),
          withBotMonoLT m (fbElem m E S) (a : WithBot (Fin p → ℕ)) ∧
            T = sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ha).1 := by
  rw [strongTreeEdge_iff]; constructor
  · rintro ⟨hS, hT, hne, rfl⟩
    refine ⟨hS, hT, fbVal m E T, fbVal_mem_extraGensSet_adjoinFrob m hT hne, ?_,
      (adjoinFrob_sdiff_fbVal m hT hne).symm⟩
    by_cases hR : adjoinFrob m E T = bigSemigroup E
    · rw [hR, fbElem_bigSemigroup]; exact withBotMonoLT_bot_coe m _
    · rw [fbElem_eq_coe_of_ne m hS hR, withBotMonoLT_coe_coe]
      have hfb := fbVal_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hS)
        (sdiff_bigSemigroup_nonempty_of_ne hS hR)
      exact monoLT_of_monoLE_of_ne m (monoLE_fbVal_of_mem_sdiff m
        (sdiff_bigSemigroup_finite_of_mem_ST hT) ⟨hfb.1, fun h ↦ hfb.2 (le_adjoinFrob m E T h)⟩)
        fun h ↦ hfb.2 ((mem_adjoinFrob_iff m hT hne).mpr (Or.inr h))
  · rintro ⟨hS, hT, a, ha, hlt, rfl⟩
    have ha_msg := (mem_extraGensSet_iff.mp ha).1
    have ha_R : a ∈ bigSemigroup E := le_bigSemigroup_of_mem_ST hS (msgSet_subset S ha_msg)
    have ha_notT : a ∉ sdiffGenSubmonoid S ha_msg := fun h ↦
      ((mem_sdiffGenSubmonoid_iff ha_msg).mp h).2 rfl
    have hne : sdiffGenSubmonoid S ha_msg ≠ bigSemigroup E := fun h ↦ ha_notT (h ▸ ha_R)
    refine ⟨hS, hT, hne, ?_⟩
    have hfb_eq : fbVal m E (sdiffGenSubmonoid S ha_msg) = a := by
      have ha_le := monoLE_fbVal_of_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hT)
        ⟨ha_R, ha_notT⟩
      have hfb := fbVal_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hT)
        (sdiff_bigSemigroup_nonempty_of_ne hT hne)
      by_contra hfb_ne
      have hfb_notS : fbVal m E (sdiffGenSubmonoid S ha_msg) ∉ S := fun h ↦
        hfb.2 ((mem_sdiffGenSubmonoid_iff ha_msg).mpr ⟨h, hfb_ne⟩)
      have hS_ne : S ≠ bigSemigroup E := fun h ↦ hfb_notS (h ▸ hfb.1)
      rw [fbElem_eq_coe_of_ne m hS hS_ne, withBotMonoLT_coe_coe] at hlt
      have hfb_le := monoLE_fbVal_of_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hS)
        ⟨hfb.1, hfb_notS⟩
      exact (monoLT_iff_not_monoLE m).mp (if heq : fbVal m E (sdiffGenSubmonoid S ha_msg) =
        fbVal m E S then heq ▸ hlt else monoLT_trans m (monoLT_of_monoLE_of_ne m hfb_le heq) hlt)
        ha_le
    ext x; rw [mem_adjoinFrob_iff m hT hne, hfb_eq, mem_sdiffGenSubmonoid_iff]
    exact ⟨fun hxS ↦ if hxa : x = a then Or.inr hxa else Or.inl ⟨hxS, hxa⟩,
      fun hx ↦ hx.elim (fun hxS ↦ hxS.1) (fun h ↦ h ▸ (mem_msgSet_iff.mp ha_msg).1)⟩

theorem genus_of_strongTreeEdge {p : ℕ} {m : MonomialOrder (Fin p)} {E : Set (Fin p → ℕ)}
    {S T : AddSubmonoid (Fin p → ℕ)} (h : StrongTreeEdge m E S T) :
    genus T = genus S + 1 := by
  rw [strongTreeEdge_iff] at h; rw [h.2.2.2]
  exact genus_eq_genus_adjoinFrob_add_one m h.2.1 h.2.2.1

theorem not_strongTreeEdge_bigSemigroup {p : ℕ} {m : MonomialOrder (Fin p)}
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} :
    ¬ StrongTreeEdge m E S (bigSemigroup E) := by
  rw [strongTreeEdge_iff]; rintro ⟨_, _, hne, _⟩; exact hne rfl

theorem unique_strongTree_parent {p : ℕ} {m : MonomialOrder (Fin p)}
    {E : Set (Fin p → ℕ)} {S₁ S₂ T : AddSubmonoid (Fin p → ℕ)}
    (h₁ : StrongTreeEdge m E S₁ T) (h₂ : StrongTreeEdge m E S₂ T) : S₁ = S₂ := by
  rw [strongTreeEdge_iff] at h₁ h₂; exact h₁.2.2.2.trans h₂.2.2.2.symm

theorem existsUnique_strongTree_parent {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {T : AddSubmonoid (Fin p → ℕ)} (hT : T ∈ ST E)
    (hne : T ≠ bigSemigroup E) : ∃! S, StrongTreeEdge m E S T :=
  ⟨adjoinFrob m E T, strongTreeEdge_iff.mpr ⟨adjoinFrob_mem_ST m hT hne, hT, hne, rfl⟩,
    fun _ hS ↦ unique_strongTree_parent hS
      (strongTreeEdge_iff.mpr ⟨adjoinFrob_mem_ST m hT hne, hT, hne, rfl⟩)⟩

private lemma gaps_bigSemigroup_subset_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    gaps (bigSemigroup E) ⊆ gaps S := fun _ hx ↦ by
  rw [mem_gaps_iff, intCone_bigSemigroup] at hx; rw [mem_gaps_iff, intCone_eq_of_mem_ST hS]
  exact ⟨hx.1, fun hxS ↦ hx.2 (le_bigSemigroup_of_mem_ST hS hxS)⟩

theorem genus_bigSemigroup_le_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    genus (bigSemigroup E) ≤ genus S := by
  rw [genus_def, genus_def]
  exact Set.ncard_le_ncard (gaps_bigSemigroup_subset_of_mem_ST hS)
    (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).2

theorem eq_bigSemigroup_of_mem_ST_of_genus_le {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hgen : genus S ≤ genus (bigSemigroup E)) : S = bigSemigroup E := by
  have hS_c := isCSemigroup_iff.mp (mem_ST_iff.mp hS).1; rw [genus_def, genus_def] at hgen
  have hgap_eq := Set.eq_of_subset_of_ncard_le (gaps_bigSemigroup_subset_of_mem_ST hS) hgen hS_c.2
  refine le_antisymm (le_bigSemigroup_of_mem_ST hS) fun x hxR ↦ ?_; by_contra hxS
  have hxgap : x ∈ gaps S := mem_gaps_iff.mpr
    ⟨intCone_eq_of_mem_ST hS ▸ bigSemigroup_le_intCone E hxR, hxS⟩
  rw [← hgap_eq, mem_gaps_iff] at hxgap; exact hxgap.2 hxR

theorem exists_path_to_bigSemigroup {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    ∃ path : Fin (genus S - genus (bigSemigroup E) + 1) → AddSubmonoid (Fin p → ℕ),
      path 0 = bigSemigroup E ∧
      path ⟨genus S - genus (bigSemigroup E), Nat.lt_succ_self _⟩ = S ∧
      ∀ i : Fin (genus S - genus (bigSemigroup E)),
        StrongTreeEdge m E (path i.castSucc) (path i.succ) := by
  have aux : ∀ d : ℕ, ∀ T : AddSubmonoid (Fin p → ℕ), T ∈ ST E →
      genus T - genus (bigSemigroup E) = d →
      ∃ path : Fin (d + 1) → AddSubmonoid (Fin p → ℕ),
        path 0 = bigSemigroup E ∧ path ⟨d, Nat.lt_succ_self d⟩ = T ∧
        ∀ i : Fin d, StrongTreeEdge m E (path i.castSucc) (path i.succ) := by
    intro d; induction d with
    | zero =>
      intro T hT hd
      exact ⟨fun _ ↦ bigSemigroup E, rfl,
        (eq_bigSemigroup_of_mem_ST_of_genus_le hT (by omega)).symm, Fin.elim0⟩
    | succ k ih =>
      intro T hT hd
      have hne : T ≠ bigSemigroup E := fun h ↦ by rw [h, Nat.sub_self] at hd; omega
      let T' := adjoinFrob m E T
      have hT' : T' ∈ ST E := adjoinFrob_mem_ST m hT hne
      have hgen_T := genus_bigSemigroup_le_of_mem_ST hT
      have hgen_T'_le := genus_bigSemigroup_le_of_mem_ST hT'
      have hgen_T' : genus T' + 1 = genus T := genus_adjoinFrob_add_one m hT hne
      obtain ⟨path', h0, hlast, hstep⟩ := ih T' hT' (by omega)
      let path : Fin (k + 2) → AddSubmonoid (Fin p → ℕ) :=
        fun i ↦ if hi : i.1 ≤ k then path' ⟨i.1, Nat.lt_succ_of_le hi⟩ else T
      refine ⟨path, by simp [path, h0], by simp [path], fun i ↦ ?_⟩
      by_cases hik : i.1 < k
      · dsimp only [path]
        rw [dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]; exact hstep ⟨i.1, hik⟩
      · have hik_eq : i.1 = k := by have := i.2; omega
        have hp1 : path i.castSucc = T' := by
          dsimp only [path]; rw [dite_eq_left (by simp [hik_eq])]
          simpa [hik_eq] using hlast
        have hp2 : path i.succ = T := by dsimp only [path]; rw [dite_eq_right (by simp [hik_eq])]
        rw [hp1, hp2]; exact strongTreeEdge_iff.mpr ⟨hT', hT, hne, rfl⟩
  exact aux (genus S - genus (bigSemigroup E)) S hS rfl

/-- Children of `S` in the tree `G(E)` computed by Algorithm `\ref{AlgoritmoStrongTree}`. -/
noncomputable def strongTreeChildren {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) (S : AddSubmonoid (Fin p → ℕ)) :
    Finset (AddSubmonoid (Fin p → ℕ)) := by
  classical
  exact if hS : S ∈ ST E then
    let hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1
    ((extraGens S hS_fg).attach.filter fun a ↦
      SatisfiesStrongRemovalConds S a.1 ∧
        withBotMonoLT m (fbElem m E S) (a.1 : WithBot (Fin p → ℕ))).image fun a ↦
      sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS_fg).mp a.2)).1
  else ∅

theorem strongTreeChildren_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) :
    strongTreeChildren m E S = (by
      classical
      exact if hS : S ∈ ST E then
        let hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1
        ((extraGens S hS_fg).attach.filter fun a ↦
          SatisfiesStrongRemovalConds S a.1 ∧
            withBotMonoLT m (fbElem m E S) (a.1 : WithBot (Fin p → ℕ))).image fun a ↦
          sdiffGenSubmonoid S (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS_fg).mp a.2)).1
      else ∅) := by
  rw [strongTreeChildren]

lemma mem_strongTreeChildren_iff {p : ℕ} {m : MonomialOrder (Fin p)} {E : Set (Fin p → ℕ)}
    {S T : AddSubmonoid (Fin p → ℕ)} :
    T ∈ strongTreeChildren m E S ↔ StrongTreeEdge m E S T := by
  classical
  rw [strongTreeChildren_def]; constructor
  · intro hT; split_ifs at hT with hS
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hT
      obtain ⟨⟨a, ha⟩, ⟨hcond, hlt⟩, rfl⟩ := hT
      have ha_ex : a ∈ extraGensSet S := (mem_extraGens_iff _).mp ha
      exact (strongTreeEdge_iff_exists_sdiffGen m).mpr
        ⟨hS, (sdiffGenSubmonoid_mem_ST_iff hS ha_ex).mpr hcond, a, ha_ex, hlt, rfl⟩
    · simp at hT
  · intro hedge
    obtain ⟨hS, hT, a, ha, hlt, rfl⟩ := (strongTreeEdge_iff_exists_sdiffGen m).mp hedge
    rw [dite_eq_left hS]; have hS_fg := (isCSemigroup_iff.mp (mem_ST_iff.mp hS).1).1
    exact Finset.mem_image.mpr ⟨⟨a, (mem_extraGens_iff hS_fg).mpr ha⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, (sdiffGenSubmonoid_mem_ST_iff hS ha).mp hT, hlt⟩, rfl⟩

/-- Level `d` of the BFS traversal in Algorithm `\ref{AlgoritmoStrongTree}` starting at `R(E)`. -/
noncomputable def strongTreeLevel {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ)) :
    ℕ → Finset (AddSubmonoid (Fin p → ℕ))
  | 0 => {bigSemigroup E}
  | d + 1 => by
    classical
    exact (strongTreeLevel m E d).biUnion (strongTreeChildren m E)

theorem strongTreeLevel_zero {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ)) :
    strongTreeLevel m E 0 = {bigSemigroup E} := by
  rw [strongTreeLevel]

theorem strongTreeLevel_succ {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (d : ℕ) :
    strongTreeLevel m E (d + 1) = (by
      classical
      exact (strongTreeLevel m E d).biUnion (strongTreeChildren m E)) := by
  rw [strongTreeLevel]

theorem mem_strongTreeLevel_iff {p : ℕ} {m : MonomialOrder (Fin p)} {E : Set (Fin p → ℕ)}
    (hE : IsIncomparable E) (d : ℕ) (S : AddSubmonoid (Fin p → ℕ)) :
    S ∈ strongTreeLevel m E d ↔ S ∈ ST E ∧ genus S = genus (bigSemigroup E) + d := by
  classical
  induction d generalizing S with
  | zero =>
    rw [strongTreeLevel_zero, Finset.mem_singleton, Nat.add_zero]
    exact ⟨by rintro rfl; exact ⟨bigSemigroup_mem_ST hE, rfl⟩,
      fun ⟨hS, hgen⟩ ↦ eq_bigSemigroup_of_mem_ST_of_genus_le hS (le_of_eq hgen)⟩
  | succ k ih =>
    rw [strongTreeLevel_succ, Finset.mem_biUnion]; constructor
    · rintro ⟨P, hP, hPS⟩; rw [ih] at hP; rw [mem_strongTreeChildren_iff] at hPS
      exact ⟨(strongTreeEdge_iff.mp hPS).2.1,
        by rw [genus_of_strongTreeEdge hPS, hP.2, Nat.add_assoc]⟩
    · rintro ⟨hS, hgen⟩
      have hne : S ≠ bigSemigroup E := fun h ↦ by rw [h] at hgen; omega
      let P := adjoinFrob m E S
      have hP_ST : P ∈ ST E := adjoinFrob_mem_ST m hS hne
      have hP_gen : genus P + 1 = genus S := genus_adjoinFrob_add_one m hS hne
      refine ⟨P, (ih P).mpr ⟨hP_ST, by omega⟩, ?_⟩
      rw [mem_strongTreeChildren_iff, strongTreeEdge_iff]; exact ⟨hP_ST, hS, hne, rfl⟩

/-- Repaired Algorithm `\ref{AlgoritmoStrongTree}` (Erratum #3): computes all strong
$\mathcal{C}(E)$-semigroups with genus at most `g` by iterating `d ≤ g - genus (bigSemigroup E)`
(corresponding to the repaired loop guard `i < g`) and testing `fbElem m E T ≺ a`. -/
noncomputable def computeStrongTree {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) (g : ℕ) :
    Finset (AddSubmonoid (Fin p → ℕ)) := by
  classical
  exact if g < genus (bigSemigroup E) then ∅
  else (Finset.range (g - genus (bigSemigroup E) + 1)).biUnion (strongTreeLevel m E)

theorem computeStrongTree_def {p : ℕ} (m : MonomialOrder (Fin p))
    (E : Set (Fin p → ℕ)) (g : ℕ) :
    computeStrongTree m E g = (by
      classical
      exact if g < genus (bigSemigroup E) then ∅
      else (Finset.range (g - genus (bigSemigroup E) + 1)).biUnion (strongTreeLevel m E)) := by
  rw [computeStrongTree]

/-- Soundness and completeness of `computeStrongTree` (`Algorithm \ref{AlgoritmoStrongTree}`,
repaired per Erratum #3). -/
theorem mem_computeStrongTree_iff {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) (g : ℕ) (S : AddSubmonoid (Fin p → ℕ)) :
    S ∈ computeStrongTree m E g ↔ S ∈ ST E ∧ genus S ≤ g := by
  classical
  rw [computeStrongTree_def]; split_ifs with hlt
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hS hgen; have := genus_bigSemigroup_le_of_mem_ST hS; omega
  · rw [Finset.mem_biUnion]; constructor
    · rintro ⟨d, hd, hSd⟩; rw [Finset.mem_range] at hd; rw [mem_strongTreeLevel_iff hE] at hSd
      exact ⟨hSd.1, by omega⟩
    · rintro ⟨hS, hgen⟩; have hle := genus_bigSemigroup_le_of_mem_ST hS
      exact ⟨genus S - genus (bigSemigroup E), Finset.mem_range.mpr (by omega),
        (mem_strongTreeLevel_iff hE _ S).mpr ⟨hS, by omega⟩⟩

end StrongTreeAndAlgorithm

end Papers.arxiv_2606_28420
