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

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Papers.arxiv_2606_28420.Cones

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Minimal Generators, Multiplicities, Incomparability, and Apéry Sets

This module formalizes minimal generating sets $\mathrm{msg}(S)$, multiplicity sets
$\mathrm{Mult}(S)$, non-multiplicity minimal generators $A = \mathrm{msg}(S) \setminus
\mathrm{Mult}(S)$, $\mathcal{C}(E)$-incomparability, and Apéry sets $\mathrm{Ap}(S, L)$ from
Section 2 (`sec:Preli`) of *A note on strong affine semigroups* (`arXiv:2606.28420`).

## Main declarations

- `msgSet`, `msg`: minimal generating set $\mathrm{msg}(S)$, identified with
  `AffineAddMonoid.hilbertBasis S`.
- `multSet`, `mult`: set of multiplicities $\mathrm{Mult}(S)$ with $\mathcal{C}(\mathrm{Mult}(S)) =
  \mathcal{C}(S)$ and $\mathrm{Mult}(S) \subseteq \mathrm{msg}(S)$.
- `extraGensSet`, `extraGens`: the complement $A = \mathrm{msg}(S) \setminus \mathrm{Mult}(S)$.
- `IsIncomparable`: $\mathcal{C}(E)$-incomparability of finite subsets $E \subseteq \mathbb{N}^p
  \setminus \{0\}$.
- `apSet`, `apElt`, `finite_apSet_of_intCone_eq`, `intCone_eq_of_finite_apSet`,
  `finite_apSet_iff_intCone_eq`, `finite_apSet_multSet`: Apéry sets and finiteness
  characterization of $\mathrm{Ap}(S, L)$ via $\mathcal{C}(L) = \mathcal{C}(S)$.

## Source correspondence

- `Strong_arXiv.tex`, Section 2, lines 99–106.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-! ### Minimal Generating Set, Multiplicities, and Incomparability -/

section MsgAndMult

/-- The minimal generating set $\mathrm{msg}(S)$ of an additive submonoid `S ≤ Fin p → ℕ`,
consisting of elements minimal in `S \ {0}` with respect to `≤_S`. -/
def msgSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ S | x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid S y x → y = x}

theorem msgSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    msgSet S = {x ∈ S | x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid S y x → y = x} := by rw [msgSet]

lemma mem_msgSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ msgSet S ↔ x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid S y x → y = x := by
  rw [msgSet_def]
  exact Set.mem_sep_iff

theorem mem_msgSet_iff_addIrreducible {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ msgSet S ↔ ∃ hx : x ∈ S, AddIrreducible (⟨x, hx⟩ : S) := by
  rw [mem_msgSet_iff]
  constructor
  · rintro ⟨hx, hx0, hmin⟩
    refine ⟨hx, addIrreducible_iff.mpr ⟨fun hu ↦ hx0 (congrArg Subtype.val hu.eq_zero), ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a + b = x := (congrArg Subtype.val hab).symm
    by_cases ha0 : a = 0
    · exact Or.inl (by rw [show (⟨a, ha⟩ : S) = 0 from Subtype.ext ha0]; exact isAddUnit_zero)
    · have haeq : a = x := hmin a ha ha0 (leMonoid_iff.mpr ⟨b, hb, hab'⟩)
      have hb0 : b = 0 := add_left_cancel (a := x) (by simpa [haeq] using hab')
      exact Or.inr (by rw [show (⟨b, hb⟩ : S) = 0 from Subtype.ext hb0]; exact isAddUnit_zero)
  · rintro ⟨hx, hirr⟩
    rw [addIrreducible_iff] at hirr
    refine ⟨hx, fun hx0 ↦ hirr.1 (by
      rw [show (⟨x, hx⟩ : S) = 0 from Subtype.ext hx0]; exact isAddUnit_zero), ?_⟩
    rintro y hy hy0 hyx
    obtain ⟨s, hs, hys⟩ := leMonoid_iff.mp hyx
    have heq : (⟨x, hx⟩ : S) = ⟨y, hy⟩ + ⟨s, hs⟩ := Subtype.ext hys.symm
    rcases hirr.2 heq with hyu | hsu
    · exact (hy0 (congrArg Subtype.val hyu.eq_zero)).elim
    · have hs0 : s = 0 := congrArg Subtype.val hsu.eq_zero
      simpa [hs0] using hys

theorem mem_msgSet_iff_mem_hilbertBasis {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    [AddMonoid.FG S] {x : Fin p → ℕ} :
    x ∈ msgSet S ↔ ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ AffineAddMonoid.hilbertBasis S := by
  rw [mem_msgSet_iff_addIrreducible]
  simp [AffineAddMonoid.mem_hilbertBasis_iff]

theorem zero_notMem_msgSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    (0 : Fin p → ℕ) ∉ msgSet S := fun h ↦ h.2.1 rfl

theorem msgSet_subset {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    msgSet S ⊆ (S : Set (Fin p → ℕ)) :=
  fun _ h ↦ h.1

theorem msgSet_subset_of_closure_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {L : Set (Fin p → ℕ)}
    (hL : AddSubmonoid.closure L = S) : msgSet S ⊆ L := by
  intro x hx
  have h1 : x ∈ S := hx.1
  rw [← hL] at h1
  revert hx
  induction h1 using AddSubmonoid.closure_induction with
  | mem y hy => intro _; exact hy
  | zero => intro hx; exact (hx.2.1 rfl).elim
  | add a b ha hb iha ihb =>
    intro hx
    have haS : a ∈ S := hL ▸ ha
    have hbS : b ∈ S := hL ▸ hb
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hx ⊢
      exact ihb hx
    · have hax : a = a + b := hx.2.2 a haS ha0 (leMonoid_iff.mpr ⟨b, hbS, rfl⟩)
      exact hax ▸ iha (hax.symm ▸ hx)

theorem closure_msgSet_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    AddSubmonoid.closure (msgSet S) = S := by
  have _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hS
  refine le_antisymm (AddSubmonoid.closure_le.mpr (msgSet_subset S)) fun x hx ↦ ?_
  have htop : (⟨x, hx⟩ : S) ∈ AddSubmonoid.closure (AffineAddMonoid.hilbertBasis S : Set S) := by
    rw [AffineAddMonoid.closure_hilbertBasis]
    trivial
  have hmap : S.subtype '' (AffineAddMonoid.hilbertBasis S : Set S) ⊆ msgSet S := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_msgSet_iff_mem_hilbertBasis.mpr ⟨y.2, hy⟩
  have hsub : x ∈ AddSubmonoid.closure (S.subtype '' (AffineAddMonoid.hilbertBasis S : Set S)) := by
    rw [← AddMonoidHom.map_mclosure]
    exact ⟨⟨x, hx⟩, htop, rfl⟩
  exact AddSubmonoid.closure_mono hmap hsub

theorem finite_msgSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (msgSet S).Finite := by
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.mp hS
  exact T.finite_toSet.subset (msgSet_subset_of_closure_eq hT)

theorem closure_eq_and_minimal_iff_eq_msgSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) {L : Set (Fin p → ℕ)} :
    (AddSubmonoid.closure L = S ∧ ∀ T ⊆ L, AddSubmonoid.closure T = S → T = L) ↔ L = msgSet S := by
  refine ⟨fun ⟨hL, hmin⟩ ↦ ?_, fun hL ↦ ?_⟩
  · exact (hmin (msgSet S) (msgSet_subset_of_closure_eq hL) (closure_msgSet_eq hS)).symm
  · subst hL
    exact ⟨closure_msgSet_eq hS, fun T hT hTS ↦
      Set.Subset.antisymm hT (msgSet_subset_of_closure_eq hTS)⟩

/-- Finite minimal generating set $\mathrm{msg}(S)$ when `S` is finitely generated. -/
noncomputable def msg {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Finset (Fin p → ℕ) :=
  (finite_msgSet hS).toFinset

theorem msg_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    msg S hS = (finite_msgSet hS).toFinset := by rw [msg]

@[simp]
lemma coe_msg {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    (msg S hS : Set (Fin p → ℕ)) = msgSet S :=
  Set.Finite.coe_toFinset _

@[simp]
lemma mem_msg_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) {x : Fin p → ℕ} :
    x ∈ msg S hS ↔ x ∈ msgSet S := by
  simp [msg]

theorem intCone_fg_eq_intCone_msgSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    intCone (S : Set (Fin p → ℕ)) = intCone (msgSet S) := by
  conv_lhs => rw [← closure_msgSet_eq hS]
  exact intCone_closure (msgSet S)

/-- The set of multiplicities $\mathrm{Mult}(S) = \min_{\le_{\mathcal{C}(S)}}(S \setminus \{0\})$.
-/
noncomputable def multSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ S | x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid (intCone (S : Set (Fin p → ℕ))) y x → y = x}

theorem multSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    multSet S =
      {x ∈ S | x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid (intCone (S : Set (Fin p → ℕ))) y x → y = x} := by
  rw [multSet]

lemma mem_multSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ multSet S ↔
      x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → leMonoid (intCone (S : Set (Fin p → ℕ))) y x → y = x := by
  rw [multSet_def]
  exact Set.mem_sep_iff

theorem zero_notMem_multSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    (0 : Fin p → ℕ) ∉ multSet S := fun h ↦ h.2.1 rfl

theorem multSet_subset_msgSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    multSet S ⊆ msgSet S := by
  rintro x ⟨hx, hx0, hmin⟩
  refine ⟨hx, hx0, fun y hy hy0 hyx ↦ hmin y hy hy0 ?_⟩
  exact leMonoid_mono (closure_le_intCone (S : Set _) |>.trans'
    (le_of_eq (AddSubmonoid.closure_eq S).symm)) hyx

theorem multSet_subset {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    multSet S ⊆ (S : Set (Fin p → ℕ)) :=
  (multSet_subset_msgSet S).trans (msgSet_subset S)

theorem finite_multSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (multSet S).Finite :=
  (finite_msgSet hS).subset (multSet_subset_msgSet S)

/-- Finite set of multiplicities $\mathrm{Mult}(S)$ when `S` is finitely generated. -/
noncomputable def mult {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Finset (Fin p → ℕ) :=
  (finite_multSet hS).toFinset

theorem mult_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    mult S hS = (finite_multSet hS).toFinset := by rw [mult]

@[simp]
lemma coe_mult {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    (mult S hS : Set (Fin p → ℕ)) = multSet S :=
  Set.Finite.coe_toFinset _

@[simp]
lemma mem_mult_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) {x : Fin p → ℕ} :
    x ∈ mult S hS ↔ x ∈ multSet S := by
  simp [mult]

/-- The non-multiplicity minimal generators $A = \mathrm{msg}(S) \setminus \mathrm{Mult}(S)$. -/
noncomputable def extraGensSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  msgSet S \ multSet S

theorem extraGensSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    extraGensSet S = msgSet S \ multSet S := by rw [extraGensSet]

@[simp]
lemma mem_extraGensSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ extraGensSet S ↔ x ∈ msgSet S ∧ x ∉ multSet S := by
  rw [extraGensSet_def]
  exact Set.mem_sdiff _

/-- Finite set of non-multiplicity minimal generators $A = \mathrm{msg}(S) \setminus
\mathrm{Mult}(S)$. -/
noncomputable def extraGens {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Finset (Fin p → ℕ) :=
  msg S hS \ mult S hS

theorem extraGens_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    extraGens S hS = msg S hS \ mult S hS := by rw [extraGens]

@[simp]
lemma coe_extraGens {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    (extraGens S hS : Set (Fin p → ℕ)) = extraGensSet S := by
  ext x; simp [extraGens, extraGensSet]

@[simp]
lemma mem_extraGens_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) {x : Fin p → ℕ} :
    x ∈ extraGens S hS ↔ x ∈ extraGensSet S := by
  simp [extraGens, extraGensSet]

theorem msg_eq_mult_union_extraGens {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    msg S hS = mult S hS ∪ extraGens S hS := by
  ext x
  simp only [Finset.mem_union, mem_msg_iff, mem_mult_iff, mem_extraGens_iff, mem_extraGensSet_iff]
  exact ⟨fun hx ↦ by by_cases hm : x ∈ multSet S <;> simp [hm, hx],
    fun h ↦ h.elim (fun hm ↦ multSet_subset_msgSet S hm) (fun ha ↦ ha.1)⟩

theorem disjoint_mult_extraGens {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Disjoint (mult S hS) (extraGens S hS) :=
  disjoint_sdiff_self_right

/-- Every nonzero element `s ∈ S` lies above some element of `multSet S` in `≤_{C(S)}`. -/
theorem exists_mult_le_of_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {s : Fin p → ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∃ e ∈ multSet S, leMonoid (intCone (S : Set (Fin p → ℕ))) e s := by
  classical
  let wt : (Fin p → ℕ) → ℕ := fun x ↦ ∑ i : Fin p, x i
  have hwt_pos : ∀ x : Fin p → ℕ, x ≠ 0 → 0 < wt x := by
    intro x hx
    by_contra h0
    have hsum : ∑ i : Fin p, x i = 0 := Nat.eq_zero_of_not_pos h0
    rw [Finset.sum_eq_zero_iff] at hsum
    exact hx (funext fun i ↦ hsum i (Finset.mem_univ i))
  have aux : ∀ n : ℕ, ∀ x : Fin p → ℕ, wt x = n → x ∈ S → x ≠ 0 →
      ∃ e ∈ multSet S, leMonoid (intCone (S : Set (Fin p → ℕ))) e x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxn hxS hx0
      by_cases hx_min : x ∈ multSet S
      · exact ⟨x, hx_min, leMonoid_refl _ x⟩
      · simp only [mem_multSet_iff, hxS, hx0, ne_eq, not_false_eq_true, true_and,
          not_forall] at hx_min
        obtain ⟨y, hyS, hy0, hyx, hyne⟩ := hx_min
        obtain ⟨c, hc, hsum⟩ := leMonoid_iff.mp hyx
        have hc0 : c ≠ 0 := fun hc0 ↦ hyne (by simpa [hc0] using hsum)
        have hwt_lt : wt y < n := by
          rw [← hxn, ← hsum]
          have hadd : wt (y + c) = wt y + wt c := by
            simp only [wt, Pi.add_apply, Finset.sum_add_distrib]
          have hcpos := hwt_pos c hc0
          omega
        obtain ⟨e, he, hey⟩ := ih (wt y) hwt_lt y rfl hyS hy0
        exact ⟨e, he, leMonoid_trans hey (leMonoid_iff.mpr ⟨c, hc, hsum⟩)⟩
  exact aux (wt s) s rfl hs hs0

private lemma exists_extremalRayGen_of_ratCone {p : ℕ} {L : Finset (Fin p → ℕ)}
    {v : Fin p → ℚ} (hv : (ratCone (L : Set (Fin p → ℕ))).IsExtremalRayGen v) :
    ∃ l ∈ L, l ≠ 0 ∧ (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p l) := by
  have hv_mem : v ∈ PointedCone.hull ℚ (natToRat p '' (L : Set (Fin p → ℕ))) := by
    rw [← ratCone_def]
    exact hv.mem
  obtain ⟨c, hcsupp, hcsum⟩ := Submodule.mem_span_set.mp hv_mem
  have hex : ∃ u ∈ c.support, u ≠ 0 ∧ (c u : ℚ) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hv0 : v = 0 := by
      rw [← hcsum, Finsupp.sum]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      · rw [← Nonneg.coe_smul, hno u hu hu0, zero_smul]
    exact hv.ne_zero hv0
  obtain ⟨u, hu_supp, hu0, hcu⟩ := hex
  obtain ⟨l, hlL, hlv⟩ := hcsupp hu_supp
  subst hlv
  have hl0 : l ≠ 0 := fun h0 ↦ hu0 (by rw [h0, map_zero])
  have hcpos : 0 < (c (natToRat p l) : ℚ) :=
    lt_of_le_of_ne (c (natToRat p l)).2 (Ne.symm hcu)
  have hl_mem : natToRat p l ∈ ratCone (L : Set (Fin p → ℕ)) := by
    rw [ratCone_def]
    exact PointedCone.subset_hull ⟨l, hlL, rfl⟩
  have hsum_eq : (c (natToRat p l) : ℚ) • natToRat p l +
      ∑ w ∈ c.support.erase (natToRat p l), (c w : ℚ) • w = v := by
    rw [← hcsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hu_supp]
    rfl
  have hrest_mem : (∑ w ∈ c.support.erase (natToRat p l), (c w : ℚ) • w) ∈
      ratCone (L : Set (Fin p → ℕ)) :=
    (ratCone (L : Set (Fin p → ℕ))).sum_mem fun w hw ↦ by
      have hwL := hcsupp (Finset.mem_of_mem_erase hw)
      rw [ratCone_def]
      exact (PointedCone.hull ℚ _).smul_mem (c w).2 (PointedCone.subset_hull hwL)
  have hray_mem : natToRat p l ∈ (ℚ ∙₊ v) :=
    hv.isFaceOf.mem_of_smul_add_mem hl_mem hrest_mem hcpos (hsum_eq ▸ PointedCone.subset_hull rfl)
  obtain ⟨q, hq0, hqv⟩ := PointedCone.mem_hull_singleton.mp hray_mem
  have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦ hu0 (by simpa [← h0] using hqv.symm)
  refine ⟨l, hlL, hl0, ?_⟩
  rw [← hqv, PointedCone.hull_singleton_smul_of_pos hqpos]

theorem intCone_multSet_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    intCone (multSet S) = intCone (S : Set (Fin p → ℕ)) := by
  refine le_antisymm (intCone_mono (multSet_subset S)) ?_
  rw [intCone_fg_eq_intCone_msgSet hS, intCone_eq_ratCone_latticePoints,
    intCone_eq_ratCone_latticePoints]
  intro x hx
  rw [PointedCone.mem_latticePoints] at hx ⊢
  let C : PointedCone ℚ (Fin p → ℚ) := ratCone (msg S hS : Set (Fin p → ℕ))
  have hC_fg : C.FG := ratCone_fg (msg S hS).finite_toSet
  have hC_sal : (C : ConvexCone ℚ (Fin p → ℚ)).Salient := ratCone_salient _
  obtain ⟨s, hs_ext, hC_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens hC_fg hC_sal
  have hx' : natToRat p x ∈ C := by simpa [C] using hx
  rw [hC_eq] at hx'
  have hle : C ≤ ratCone (multSet S) := by
    rw [hC_eq, PointedCone.hull, Submodule.span_le]
    intro v hv
    obtain ⟨g, hg_msg, hg0, hray⟩ := exists_extremalRayGen_of_ratCone (hs_ext v hv)
    have hgS : g ∈ S := msgSet_subset S ((mem_msg_iff hS).mp hg_msg)
    obtain ⟨e, he_mult, hey⟩ := exists_mult_le_of_mem hgS hg0
    obtain ⟨c, hc_cone, hce⟩ := leMonoid_iff.mp hey
    have hc_rat : natToRat p c ∈ C := by
      rw [intCone_fg_eq_intCone_msgSet hS, ← coe_msg S hS, mem_intCone_iff_mem_ratCone] at hc_cone
      exact hc_cone
    have he_rat : natToRat p e ∈ C := by
      have he_cone : e ∈ intCone (S : Set (Fin p → ℕ)) := subset_intCone (multSet_subset S he_mult)
      rw [intCone_fg_eq_intCone_msgSet hS, ← coe_msg S hS, mem_intCone_iff_mem_ratCone] at he_cone
      exact he_cone
    have hsum_rat : natToRat p e + natToRat p c = natToRat p g := by rw [← map_add, hce]
    have hg_ray : natToRat p g ∈ (ℚ ∙₊ v) := hray ▸ PointedCone.subset_hull rfl
    have he_in_ray : natToRat p e ∈ (ℚ ∙₊ v) :=
      ((hs_ext v hv).isFaceOf).mem_of_add_mem_left he_rat hc_rat (hsum_rat ▸ hg_ray)
    obtain ⟨q, hq0, hqe⟩ := PointedCone.mem_hull_singleton.mp he_in_ray
    have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦
      he_mult.2.1 (natToRat_injective p (by simpa [← h0, map_zero] using hqe.symm))
    have hv_in_mult : v ∈ (ℚ ∙₊ natToRat p e) := by
      have : (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p e) := by
        rw [← hqe, PointedCone.hull_singleton_smul_of_pos hqpos]
      exact this ▸ PointedCone.subset_hull rfl
    rw [ratCone_def, PointedCone.hull]
    exact (Submodule.span_le.mpr (fun _ h ↦ h ▸ PointedCone.subset_hull ⟨e, he_mult, rfl⟩))
      hv_in_mult
  rw [← hC_eq] at hx'
  exact hle hx'

/-- A finite set $E \subseteq \mathbb{N}^p \setminus \{0\}$ is $\mathcal{C}(E)$-incomparable if
$E = \min_{\le_{\mathcal{C}(E)}}(E)$. -/
def IsIncomparable {p : ℕ} (E : Set (Fin p → ℕ)) : Prop :=
  E.Finite ∧ (∀ e ∈ E, e ≠ 0) ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, leMonoid (intCone E) e₁ e₂ → e₁ = e₂

theorem isIncomparable_def {p : ℕ} (E : Set (Fin p → ℕ)) :
    IsIncomparable E =
      (E.Finite ∧ (∀ e ∈ E, e ≠ 0) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, leMonoid (intCone E) e₁ e₂ → e₁ = e₂) := by rw [IsIncomparable]

lemma isIncomparable_iff {p : ℕ} {E : Set (Fin p → ℕ)} :
    IsIncomparable E ↔
      E.Finite ∧ (∀ e ∈ E, e ≠ 0) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, leMonoid (intCone E) e₁ e₂ → e₁ = e₂ := by
  rw [isIncomparable_def]

theorem isIncomparable_multSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    IsIncomparable (multSet S) := by
  refine ⟨finite_multSet hS, fun e he ↦ he.2.1, fun e₁ he₁ e₂ he₂ hle ↦ ?_⟩
  rw [intCone_multSet_eq hS] at hle
  exact he₂.2.2 e₁ (multSet_subset S he₁) he₁.2.1 hle

end MsgAndMult

/-! ### Apéry Sets -/

section Apery

/-- The Apéry set $\mathrm{Ap}(S, L) = \{s \in S \mid \forall m \in L, s - m \notin S\}$. -/
def apSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (L : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {s ∈ S | ∀ m ∈ L, ¬ leMonoid S m s}

/-- Single-element Apéry set $\mathrm{Ap}(S, m) = \{s \in S \mid s - m \notin S\}$. -/
def apElt {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (m : Fin p → ℕ) : Set (Fin p → ℕ) :=
  apSet S {m}

theorem apSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (L : Set (Fin p → ℕ)) :
    apSet S L = {s ∈ S | ∀ m ∈ L, ¬ leMonoid S m s} := by rw [apSet]

theorem apElt_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (m : Fin p → ℕ) :
    apElt S m = apSet S {m} := by rw [apElt]

@[simp]
lemma mem_apSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {L : Set (Fin p → ℕ)}
    {s : Fin p → ℕ} :
    s ∈ apSet S L ↔ s ∈ S ∧ ∀ m ∈ L, ¬ leMonoid S m s := by
  rw [apSet_def]
  exact Set.mem_sep_iff

@[simp]
lemma mem_apElt_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {m s : Fin p → ℕ} :
    s ∈ apElt S m ↔ s ∈ S ∧ ¬ leMonoid S m s := by
  simp [apElt]

theorem apSet_eq_iInter_apElt {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (L : Set (Fin p → ℕ))
    (hL : L.Nonempty) :
    apSet S L = ⋂ m ∈ L, apElt S m := by
  ext s
  simp only [mem_apSet_iff, Set.mem_iInter, mem_apElt_iff]
  constructor
  · rintro ⟨hs, h⟩ m hm; exact ⟨hs, h m hm⟩
  · intro h
    obtain ⟨m₀, hm₀⟩ := hL
    exact ⟨(h m₀ hm₀).1, fun m hm ↦ (h m hm).2⟩

theorem zero_mem_apSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {L : Set (Fin p → ℕ)}
    (h0 : (0 : Fin p → ℕ) ∉ L) : (0 : Fin p → ℕ) ∈ apSet S L := by
  refine ⟨S.zero_mem, fun m hm hmle ↦ ?_⟩
  rw [leMonoid_zero_right_iff] at hmle
  exact h0 (hmle ▸ hm)

theorem extraGensSet_subset_apSet_multSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    extraGensSet S ⊆ apSet S (multSet S) := by
  rintro a ⟨ha_msg, ha_not_mult⟩
  refine ⟨ha_msg.1, fun m hm hmle ↦ ?_⟩
  have hm_eq : m = a := ha_msg.2.2 m (multSet_subset S hm) hm.2.1 hmle
  exact ha_not_mult (hm_eq ▸ hm)

theorem apSet_subset_sdiff_add {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (L : Set (Fin p → ℕ)) :
    apSet S L ⊆ (S : Set (Fin p → ℕ)) \ {x | ∃ m ∈ L, ∃ s ∈ S, m + s = x} := by
  rintro x ⟨hx, hnot⟩
  exact ⟨hx, fun ⟨m, hm, s, hs, hms⟩ ↦ hnot m hm (leMonoid_iff.mpr ⟨s, hs, hms⟩)⟩

private lemma exists_mem_add_closure_of_ne_zero {p : ℕ} {L : Set (Fin p → ℕ)}
    {x : Fin p → ℕ} (hx : x ∈ AddSubmonoid.closure L) (hx0 : x ≠ 0) :
    ∃ l ∈ L, ∃ c ∈ AddSubmonoid.closure L, l + c = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, AddSubmonoid.zero_mem _, add_zero y⟩
  | zero => exact (hx0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hx0 ⊢
      exact ihb hx0
    · obtain ⟨l, hlL, c, hc, hlc⟩ := iha ha0
      exact ⟨l, hlL, c + b, AddSubmonoid.add_mem _ hc hb, by rw [← add_assoc, hlc]⟩

/-- If `L ⊆ S` generates the same integer cone as `S`, then `Ap(S, L)` is finite. -/
theorem finite_apSet_of_intCone_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {L : Set (Fin p → ℕ)} (hLS : L ⊆ (S : Set (Fin p → ℕ)))
    (hcone : intCone L = intCone (S : Set (Fin p → ℕ))) : (apSet S L).Finite := by
  classical
  have hL_bound : ∀ g : msg S hS, ∃ N : ℕ, 0 < N ∧ ∃ l ∈ L, leMonoid S l (N • g.1) := by
    intro g
    have hg_msg : g.1 ∈ msgSet S := (mem_msg_iff hS).mp g.2
    have hg_cone : g.1 ∈ intCone L :=
      hcone ▸ subset_intCone (msgSet_subset S hg_msg)
    obtain ⟨N, hN, hNg⟩ := mem_intCone_iff_exists_pos_nsmul.mp hg_cone
    have hg0 : g.1 ≠ 0 := hg_msg.2.1
    have hNg0 : N • g.1 ≠ 0 := fun h0 ↦ hg0 (funext fun i ↦ by
      have hi : N * g.1 i = 0 := congrFun h0 i
      exact (Nat.mul_eq_zero.mp hi).resolve_left (Nat.ne_of_gt hN))
    obtain ⟨l, hlL, c, hc_cl, hlc⟩ := exists_mem_add_closure_of_ne_zero hNg hNg0
    exact ⟨N, hN, l, hlL, leMonoid_iff.mpr ⟨c, AddSubmonoid.closure_le.mpr hLS hc_cl, hlc⟩⟩
  choose N hN_pos l hlL hl_le using hL_bound
  let B : Set (Fin p → ℕ) :=
    Set.range (fun c : (∀ g : msg S hS, Fin (N g)) ↦ ∑ g : msg S hS, (c g).1 • g.1)
  have hB_fin : B.Finite := Set.finite_range _
  refine hB_fin.subset fun s hs ↦ ?_
  have hsS : s ∈ S := hs.1
  have hs_cl : s ∈ AddSubmonoid.closure (msg S hS : Set (Fin p → ℕ)) := by
    rwa [coe_msg, closure_msgSet_eq hS]
  obtain ⟨c, -, hcs⟩ := AddSubmonoid.mem_closure_finset.mp hs_cl
  have hc_lt : ∀ g : msg S hS, c g.1 < N g := by
    intro g
    by_contra hge
    push Not at hge
    let rest : Fin p → ℕ :=
      (c g.1 - N g) • g.1 + ∑ x ∈ (msg S hS).erase g.1, c x • x
    have hrest_mem : rest ∈ S := by
      refine S.add_mem (S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g.2)) _) ?_
      exact S.sum_mem fun x hx ↦ S.nsmul_mem
        (msgSet_subset S ((mem_msg_iff hS).mp (Finset.mem_of_mem_erase hx))) _
    have hs_eq : N g • g.1 + rest = s := by
      dsimp only [rest]
      rw [← add_assoc, ← add_nsmul, Nat.add_sub_of_le hge]
      have hsum_g := Finset.add_sum_erase (msg S hS) (fun x ↦ c x • x) g.2
      exact (hsum_g.trans hcs)
    have hle_s : leMonoid S (l g) s :=
      leMonoid_trans (hl_le g) (leMonoid_iff.mpr ⟨rest, hrest_mem, hs_eq⟩)
    exact hs.2 (l g) (hlL g) hle_s
  refine ⟨fun g ↦ ⟨c g.1, hc_lt g⟩, ?_⟩
  rw [← hcs, ← Finset.sum_coe_sort (msg S hS)]

/-- Forward direction of `Strong_arXiv.tex` line 105 (`[GGM, Theorem 2.6]`): if
`L ⊆ S \ {0}` and `Ap(S, L)` is finite, then `intCone L = intCone S`. -/
theorem intCone_eq_of_finite_apSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {L : Set (Fin p → ℕ)} (hLS : L ⊆ (S : Set (Fin p → ℕ))) (h0L : (0 : Fin p → ℕ) ∉ L)
    (hfin : (apSet S L).Finite) : intCone L = intCone (S : Set (Fin p → ℕ)) := by
  refine le_antisymm (intCone_mono hLS) ?_
  rw [intCone_eq_ratCone_latticePoints, intCone_eq_ratCone_latticePoints]
  intro x hx
  rw [PointedCone.mem_latticePoints] at hx ⊢
  let C : PointedCone ℚ (Fin p → ℚ) := ratCone (msg S hS : Set (Fin p → ℕ))
  have hS_rat : ratCone (S : Set (Fin p → ℕ)) = C := by
    refine le_antisymm ?_ (ratCone_mono (by rw [coe_msg]; exact msgSet_subset S))
    rw [ratCone_def, PointedCone.hull, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hs_cone : s ∈ intCone (msg S hS : Set (Fin p → ℕ)) := by
      rw [coe_msg, ← intCone_fg_eq_intCone_msgSet hS]
      exact subset_intCone hs
    exact mem_intCone_iff_mem_ratCone.mp hs_cone
  rw [hS_rat] at hx
  have hC_fg : C.FG := ratCone_fg (msg S hS).finite_toSet
  have hC_sal : (C : ConvexCone ℚ (Fin p → ℚ)).Salient := ratCone_salient _
  obtain ⟨s, hs_ext, hC_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens hC_fg hC_sal
  have hle : C ≤ ratCone L := by
    rw [hC_eq, PointedCone.hull, Submodule.span_le]
    intro v hv
    have hv_gen := hs_ext v hv
    obtain ⟨g, hg_msg, hg0, hray⟩ := exists_extremalRayGen_of_ratCone hv_gen
    have hgS : g ∈ S := msgSet_subset S ((mem_msg_iff hS).mp hg_msg)
    by_cases hray_L : ∃ l ∈ L, natToRat p l ∈ (ℚ ∙₊ v)
    · obtain ⟨l, hlL, hl_ray⟩ := hray_L
      obtain ⟨q, hq0, hql⟩ := PointedCone.mem_hull_singleton.mp hl_ray
      have hl0 : l ≠ 0 := fun h0 ↦ h0L (h0 ▸ hlL)
      have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦
        hl0 (natToRat_injective p (by simpa [← h0, map_zero] using hql.symm))
      have hv_in : v ∈ (ℚ ∙₊ natToRat p l) := by
        have h_eq : (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p l) := by
          rw [← hql, PointedCone.hull_singleton_smul_of_pos hqpos]
        exact h_eq ▸ PointedCone.subset_hull rfl
      rw [ratCone_def, PointedCone.hull]
      exact (Submodule.span_le.mpr (fun _ h ↦ h ▸ PointedCone.subset_hull ⟨l, hlL, rfl⟩)) hv_in
    · exfalso
      have hmem_ap : ∀ k : ℕ, 1 ≤ k → k • g ∈ apSet S L := fun k hk ↦ by
        refine mem_apSet_iff.mpr ⟨S.nsmul_mem hgS k, fun l hlL hle ↦ ?_⟩
        obtain ⟨c, hcS, hlc⟩ := leMonoid_iff.mp hle
        have hlC : natToRat p l ∈ C := by
          rw [← hS_rat]
          exact mem_intCone_iff_mem_ratCone.mp (subset_intCone (hLS hlL))
        have hcC : natToRat p c ∈ C := by
          rw [← hS_rat]
          exact mem_intCone_iff_mem_ratCone.mp (subset_intCone hcS)
        have hkg_ray : natToRat p (k • g) ∈ (ℚ ∙₊ v) := by
          have hg_ray : natToRat p g ∈ (ℚ ∙₊ v) := hray ▸ PointedCone.subset_hull rfl
          rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
          exact (ℚ ∙₊ v).smul_mem (Nat.cast_nonneg k) hg_ray
        have hsum_ray : natToRat p l + natToRat p c ∈ (ℚ ∙₊ v) := by
          rw [← map_add, hlc]
          exact hkg_ray
        exact hray_L ⟨l, hlL, hv_gen.isFaceOf.mem_of_add_mem_left hlC hcC hsum_ray⟩
      have hinj : Set.InjOn (fun k : ℕ ↦ k • g) (Set.Ici 1) := fun k₁ _ k₂ _ heq ↦ by
        have hsum : ∑ i : Fin p, (k₁ • g) i = ∑ i : Fin p, (k₂ • g) i :=
          congrArg (fun u : Fin p → ℕ ↦ ∑ i : Fin p, u i) heq
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
        have hg_sum_pos : 0 < ∑ i : Fin p, g i := Nat.pos_of_ne_zero fun h0 ↦ hg0 (funext fun i ↦
          Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))
        exact mul_right_cancel₀ hg_sum_pos.ne' hsum
      have hinf : ((fun k : ℕ ↦ k • g) '' Set.Ici 1).Infinite :=
        Set.Infinite.image hinj (Set.Ici_infinite 1)
      exact hinf (hfin.subset (fun _ ⟨k, hk, heq⟩ ↦ heq ▸ hmem_ap k hk))
  exact hle hx

/-- Full equivalence from `Strong_arXiv.tex`, line 105 (`[GGM, Theorem 2.6]`): for an affine
semigroup `S` and a subset `L ⊆ S \ {0}` (in particular finite), `Ap(S, L)` is finite if and only
if `intCone L = intCone S`. -/
theorem finite_apSet_iff_intCone_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {L : Set (Fin p → ℕ)} (hLS : L ⊆ (S : Set (Fin p → ℕ)) \ {0}) :
    (apSet S L).Finite ↔ intCone L = intCone (S : Set (Fin p → ℕ)) :=
  ⟨fun hfin ↦ intCone_eq_of_finite_apSet hS (hLS.trans Set.sdiff_subset)
    (fun h0 ↦ (hLS h0).2 rfl) hfin,
    finite_apSet_of_intCone_eq hS (hLS.trans Set.sdiff_subset)⟩

theorem finite_apSet_multSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (apSet S (multSet S)).Finite :=
  finite_apSet_of_intCone_eq hS (multSet_subset S) (intCone_multSet_eq hS)

end Apery

end Papers.arxiv_2606_28420
