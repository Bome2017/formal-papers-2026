module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.DirectedInverseSystem
public import Papers.arxiv_2610_22247.ZariskiOpen

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Inverse Limits of Finite, Cardinal-Compact, and Zariski-Open Systems

This module formalizes Section 2.2 (lines 317--648) of Patrik Lundstr\"om's paper *"An infinite
completely normal basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20). Using the canonical inverse
limit carrier `Topology.DirectedInverseLimit` and restriction map
`Topology.DirectedInverseLimit.restrict`, it defines finitely liftable partial families and proves
their equivalence with coherence on directed subsets; proves nonemptiness of inverse limits of
nonempty finite sets indexed by `ℕ+` ordered by divisibility; establishes the transfinite
extension criterion for finitely liftable families; proves the cardinal-bounded inverse-limit
surjectivity theorem; specializes it to nonempty Zariski-open subsets of finite-dimensional affine
spaces over an infinite field `K`; and constructs Waterhouse's counterexample showing that
`|J| < |K|` cannot be weakened to `|J| ≤ |K|`.

## Main declarations

* `Papers.arxiv_2610_22247.IsFinitelyLiftable`,
  `Papers.arxiv_2610_22247.coherent_of_isFinitelyLiftable`,
  `Papers.arxiv_2610_22247.isFinitelyLiftable_of_directed_coherent`,
  `Papers.arxiv_2610_22247.extendFamily`: finite liftability of partial families, equivalence
  with coherence on directed subsets, and single-point extensions.
* `Papers.arxiv_2610_22247.pnatDvdPartialOrder`,
  `Papers.arxiv_2610_22247.inverseLimit_nonempty_pnat_dvd`: nonemptiness of inverse limits of
  nonempty finite sets indexed by `(ℕ+, ∣)`.
* `Papers.arxiv_2610_22247.inverseLimitRestrict_surjective_of_finitelyLiftable_extension`:
  surjectivity of restriction to small directed subsets via transfinite recursion.
* `Papers.arxiv_2610_22247.inverseLimitRestrict_surjective_of_cardinal_compact`:
  the cardinal-bounded inverse-limit theorem.
* `Papers.arxiv_2610_22247.affineMap_surjective_of_zariskiOpen_subset_range`,
  `Papers.arxiv_2610_22247.inverseLimitRestrict_surjective_zariskiOpen`,
  `Papers.arxiv_2610_22247.inverseLimitRestrict_surjective_zariskiOpen_of_mk_lt`:
  surjectivity of restriction for inverse systems of nonempty Zariski-open subsets of
  finite-dimensional affine `K`-spaces.
* `Papers.arxiv_2610_22247.waterhouse_counterexample_relative_affine_open_limit`:
  Waterhouse's counterexample at `|J| = |K|`.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`):

* Lines 317--329, 371--386: `Topology.DirectedInverseLimit`,
  `Topology.DirectedInverseLimit.restrict`, `IsFinitelyLiftable`,
  `coherent_of_isFinitelyLiftable`, `isFinitelyLiftable_of_directed_coherent`.
* `\label{prop:inverse-limit-divisibility}` (lines 333--369): `inverseLimit_nonempty_pnat_dvd`.
* `\label{lem:finite-liftable-extension}` (lines 388--438):
  `inverseLimitRestrict_surjective_of_finitelyLiftable_extension`.
* `\label{thm:cardinal-bounded-inverse-limit}` (lines 449--529):
  `inverseLimitRestrict_surjective_of_cardinal_compact`.
* `\label{prop:relative-affine-open-limit}` (lines 534--619):
  `inverseLimitRestrict_surjective_zariskiOpen`,
  `inverseLimitRestrict_surjective_zariskiOpen_of_mk_lt`.
* `\label{rem:relative-limit-counterexample}` (lines 621--648):
  `waterhouse_counterexample_relative_affine_open_limit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Cardinal

section InverseLimitDefs

/-- A partial family `x : (j : S) → X j` is *finitely liftable* if every finite subset `F ⊆ S`
admits a common upper bound `k : I` and an element `y : X k` lifting `x` on `F`. -/
def IsFinitelyLiftable {I : Type*} [LE I] {X : I → Type*}
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) (S : Set I) (x : ∀ j : S, X j.1) : Prop :=
  ∀ F : Finset S, ∃ k : I, (∀ j ∈ F, j.1 ≤ k) ∧ ∃ y : X k,
    ∀ j ∈ F, ∀ hj : j.1 ≤ k, p hj y = x j

theorem isFinitelyLiftable_def {I : Type*} [LE I] {X : I → Type*}
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) (S : Set I) (x : ∀ j : S, X j.1) :
    IsFinitelyLiftable p S x =
      (∀ F : Finset S, ∃ k : I, (∀ j ∈ F, j.1 ≤ k) ∧ ∃ y : X k,
        ∀ j ∈ F, ∀ hj : j.1 ≤ k, p hj y = x j) := by
  rfl

@[simp, grind =]
theorem isFinitelyLiftable_iff {I : Type*} [LE I] {X : I → Type*}
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) (S : Set I) (x : ∀ j : S, X j.1) :
    IsFinitelyLiftable p S x ↔
      ∀ F : Finset S, ∃ k : I, (∀ j ∈ F, j.1 ≤ k) ∧ ∃ y : X k,
        ∀ j ∈ F, ∀ hj : j.1 ≤ k, p hj y = x j := by
  exact Iff.rfl

/-- Extend a partial family `x` on `S : Set I` to `insert i S` by assigning `y : X i` at `i`. -/
noncomputable def extendFamily {I : Type*} {X : I → Type*} {S : Set I} (i : I) (y : X i)
    (x : ∀ j : S, X j.1) : ∀ j : (insert i S : Set I), X j.1 :=
  fun j ↦
    @dite (X j.1) (j.1 = i) (Classical.propDecidable _)
      (fun hji ↦ Eq.recOn hji.symm y)
      (fun hji ↦ x ⟨j.1, (Set.mem_insert_iff.1 j.2).resolve_left hji⟩)

@[simp]
theorem extendFamily_self {I : Type*} {X : I → Type*} {S : Set I} (i : I) (y : X i)
    (x : ∀ j : S, X j.1) :
    extendFamily i y x ⟨i, Set.mem_insert i S⟩ = y := by
  simp [extendFamily]

@[simp]
theorem extendFamily_of_ne {I : Type*} {X : I → Type*} {S : Set I} (i : I) (y : X i)
    (x : ∀ j : S, X j.1) {j : S} (hj : j.1 ≠ i) :
    extendFamily i y x ⟨j.1, Set.mem_insert_of_mem i j.2⟩ = x j := by
  simp [extendFamily, hj]

/-- Restriction of `extendFamily i y x` back to `S` when `i ∉ S` agrees with `x`. -/
theorem extendFamily_of_notMem {I : Type*} {X : I → Type*} {S : Set I} {i : I}
    (hi : i ∉ S) (y : X i) (x : ∀ j : S, X j.1) (j : S) :
    extendFamily i y x ⟨j.1, Set.mem_insert_of_mem i j.2⟩ = x j :=
  extendFamily_of_ne i y x (fun h ↦ hi (h ▸ j.2))

private lemma exists_upperBound_finset {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (T : Finset I) : ∃ k : I, ∀ t ∈ T, t ≤ k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a T _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    obtain ⟨k, hak, hk₀k⟩ := directed_of (· ≤ ·) a k₀
    refine ⟨k, fun t ht ↦ ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | htT
    · exact hak
    · exact (hk₀ t htT).trans hk₀k

private lemma exists_upperBound_finset_subtype {I : Type*} [Preorder I] {J : Set I}
    (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J) (F : Finset J) :
    ∃ k ∈ J, ∀ j ∈ F, j.1 ≤ k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hJne
    exact ⟨k, hk, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a F _ ih =>
    obtain ⟨k₀, hk₀J, hk₀⟩ := ih
    obtain ⟨k, hkJ, hak, hk₀k⟩ := hJdir a.1 a.2 k₀ hk₀J
    refine ⟨k, hkJ, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hjF
    · exact hak
    · exact (hk₀ j hjF).trans hk₀k

/-- Every finitely liftable family on `S : Set I` is coherent (`v2` lines 378--382). -/
theorem coherent_of_isFinitelyLiftable {I : Type*} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} [InverseSystem p] {S : Set I}
    {x : ∀ j : S, X j.1} (hx : IsFinitelyLiftable p S x)
    ⦃i j : S⦄ (hij : i.1 ≤ j.1) :
    p hij (x j) = x i := by
  classical
  let F : Finset S := {i, j}
  obtain ⟨k, hk, y, hy⟩ := hx F
  have hik : i.1 ≤ k := hk i (by simp [F])
  have hjk : j.1 ≤ k := hk j (by simp [F])
  have hyi : p hik y = x i := hy i (by simp [F]) hik
  have hyj : p hjk y = x j := hy j (by simp [F]) hjk
  rw [← hyj, ← hyi, InverseSystem.map_map (f := p) hij hjk y]

/-- Conversely, on a directed subset `J : Set I`, every coherent family is finitely liftable
(`v2` lines 383--386). -/
theorem isFinitelyLiftable_of_directed_coherent {I : Type*} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} {J : Set I}
    (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J)
    {x : ∀ j : J, X j.1} (hx : ∀ ⦃i j : J⦄ (hij : i.1 ≤ j.1), p hij (x j) = x i) :
    IsFinitelyLiftable p J x := by
  intro F
  obtain ⟨k, hkJ, hk⟩ := exists_upperBound_finset_subtype hJne hJdir F
  exact ⟨k, hk, x ⟨k, hkJ⟩, fun j _ hj ↦ hx (i := j) (j := ⟨k, hkJ⟩) hj⟩

private lemma isFinitelyLiftable_of_inverseLimit {I : Type*} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} {J : Set I}
    (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J)
    (a : Topology.DirectedInverseLimit (fun j : J ↦ X j.1)
      (fun ⦃j₁ j₂ : J⦄ (h : j₁ ≤ j₂) ↦ p h)) :
    IsFinitelyLiftable p J a.1 :=
  isFinitelyLiftable_of_directed_coherent hJne hJdir (fun ⦃j₁ j₂ : J⦄ (h : j₁ ≤ j₂) ↦ a.bond h)

private lemma inverseLimit_of_isFinitelyLiftable_univ {I : Type*} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} [InverseSystem p] {x : ∀ i : I, X i}
    (hx : IsFinitelyLiftable p Set.univ (fun j : (Set.univ : Set I) ↦ x j.1))
    ⦃i j : I⦄ (hij : i ≤ j) : p hij (x j) = x i :=
  coherent_of_isFinitelyLiftable hx (i := ⟨i, Set.mem_univ i⟩) (j := ⟨j, Set.mem_univ j⟩) hij

end InverseLimitDefs

section DivisibilityInverseLimit

/-- Divisibility partial order on `ℕ+`, where `n ≤ m` means `n ∣ m`. Defined as an explicit
`abbrev` rather than a global `instance` so it never collides with the standard linear order on
`ℕ+`. -/
abbrev pnatDvdPartialOrder : PartialOrder ℕ+ where
  le n m := n ∣ m
  lt n m := n ∣ m ∧ ¬ m ∣ n
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hnm hmn := PNat.dvd_antisymm hnm hmn

private def pnatLcm (a b : ℕ+) : ℕ+ :=
  ⟨Nat.lcm a b, Nat.pos_of_ne_zero (Nat.lcm_ne_zero a.ne_zero b.ne_zero)⟩

private lemma left_dvd_pnatLcm (a b : ℕ+) : a ∣ pnatLcm a b :=
  PNat.dvd_iff.2 (Nat.dvd_lcm_left a b)

private lemma right_dvd_pnatLcm (a b : ℕ+) : b ∣ pnatLcm a b :=
  PNat.dvd_iff.2 (Nat.dvd_lcm_right a b)

private def factPNat (k : ℕ) : ℕ+ :=
  ⟨k.factorial, Nat.factorial_pos k⟩

private lemma factPNat_dvd_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : factPNat k₁ ∣ factPNat k₂ :=
  PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h)

private lemma pnat_dvd_factPNat (n : ℕ+) : n ∣ factPNat (n : ℕ) :=
  PNat.dvd_iff.2 (Nat.dvd_factorial n.pos (le_refl (n : ℕ)))

private lemma range_comp_dvd {X : ℕ+ → Type*}
    (T : ∀ ⦃n m : ℕ+⦄, n ∣ m → X m → X n)
    (hT : @InverseSystem ℕ+ pnatDvdPartialOrder.toPreorder X (fun _ _ h ↦ T h))
    {n m r : ℕ+} (hnm : n ∣ m) (hmr : m ∣ r) :
    Set.range (T (dvd_trans hnm hmr)) = T hnm '' Set.range (T hmr) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨T hmr z, ⟨z, rfl⟩, hT.map_map hnm hmr z⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (hT.map_map hnm hmr z).symm⟩

private lemma exists_stable_dvd_multiple {X : ℕ+ → Type*} [∀ n, Finite (X n)]
    (T : ∀ ⦃n m : ℕ+⦄, n ∣ m → X m → X n)
    (hT : @InverseSystem ℕ+ pnatDvdPartialOrder.toPreorder X (fun _ _ h ↦ T h)) (n : ℕ+) :
    ∃ (d : ℕ+) (hd : n ∣ d), ∀ (r : ℕ+) (hdr : d ∣ r),
      Set.range (T (dvd_trans hd hdr)) = Set.range (T hd) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (m : ℕ+) (hm : n ∣ m), (Set.range (T hm)).ncard = k
  have hex : ∃ k, P k := ⟨(Set.range (T (dvd_refl n))).ncard, n, dvd_refl n, rfl⟩
  obtain ⟨d, hd, hdc⟩ := Nat.find_spec hex
  refine ⟨d, hd, fun r hdr ↦ ?_⟩
  have hsub : Set.range (T (dvd_trans hd hdr)) ⊆ Set.range (T hd) := by
    rw [range_comp_dvd T hT hd hdr]
    exact Set.image_subset_range _ _
  have hle : (Set.range (T hd)).ncard ≤ (Set.range (T (dvd_trans hd hdr))).ncard := by
    rw [hdc]
    exact Nat.find_min' hex ⟨r, dvd_trans hd hdr, rfl⟩
  exact Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)

/-- Every inverse system of nonempty finite types indexed by `ℕ+` ordered by divisibility has a
nonempty inverse limit. -/
theorem inverseLimit_nonempty_pnat_dvd
    {X : ℕ+ → Type*} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (T : ∀ ⦃n m : ℕ+⦄, n ∣ m → X m → X n)
    (hT : @InverseSystem ℕ+ pnatDvdPartialOrder.toPreorder X (fun _ _ h ↦ T h)) :
    Nonempty (@Topology.DirectedInverseLimit ℕ+ pnatDvdPartialOrder.toPreorder X
      (fun _ _ h ↦ T h)) := by
  classical
  let Y : ∀ n : ℕ+, Set (X n) := fun n ↦ ⋂ (m : ℕ+) (h : n ∣ m), Set.range (T h)
  choose d hd hstable using exists_stable_dvd_multiple T hT
  have hY_eq : ∀ n : ℕ+, Y n = Set.range (T (hd n)) := by
    intro n
    refine Set.Subset.antisymm (Set.iInter₂_subset (d n) (hd n)) (Set.subset_iInter₂ fun m hm ↦ ?_)
    let r := pnatLcm (d n) m
    rw [← hstable n r (left_dvd_pnatLcm (d n) m),
      range_comp_dvd T hT hm (right_dvd_pnatLcm (d n) m)]
    exact Set.image_subset_range _ _
  have hY_ne : ∀ n : ℕ+, (Y n).Nonempty := fun n ↦ by
    rw [hY_eq n]
    exact ⟨T (hd n) (Classical.arbitrary (X (d n))), Classical.arbitrary (X (d n)), rfl⟩
  have hY_surj : ∀ ⦃n m : ℕ+⦄ (hnm : n ∣ m), ∀ y ∈ Y n, ∃ z ∈ Y m, T hnm z = y := by
    intro n m hnm y hy
    let r := pnatLcm (d n) (d m)
    have hdr_n : d n ∣ r := left_dvd_pnatLcm (d n) (d m)
    have hdr_m : d m ∣ r := right_dvd_pnatLcm (d n) (d m)
    have hEq : Y n = T hnm '' Y m := by
      rw [hY_eq n, ← hstable n r hdr_n, show dvd_trans (hd n) hdr_n =
          dvd_trans hnm (dvd_trans (hd m) hdr_m) from rfl,
        range_comp_dvd T hT hnm (dvd_trans (hd m) hdr_m), hstable m r hdr_m, ← hY_eq m]
    rw [hEq] at hy
    exact hy
  have hstep : ∀ k : ℕ, ∀ y : ↥(Y (factPNat k)),
      ∃ z : ↥(Y (factPNat (k + 1))), T (factPNat_dvd_of_le (Nat.le_succ k)) z.1 = y.1 := by
    intro k y
    obtain ⟨z, hz, hTz⟩ := hY_surj (factPNat_dvd_of_le (Nat.le_succ k)) y.1 y.2
    exact ⟨⟨z, hz⟩, hTz⟩
  let y₀ : ↥(Y (factPNat 0)) := ⟨(hY_ne (factPNat 0)).choose, (hY_ne (factPNat 0)).choose_spec⟩
  let seq : ∀ k : ℕ, ↥(Y (factPNat k)) := Nat.rec y₀ fun k prev ↦ (hstep k prev).choose
  have hseq_le : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂),
      T (factPNat_dvd_of_le hk) (seq k₂).1 = (seq k₁).1 := by
    intro k₁ k₂ hk
    induction hk with
    | refl => exact hT.map_self _
    | @step m hm ih =>
      rw [← hT.map_map (factPNat_dvd_of_le hm) (factPNat_dvd_of_le (Nat.le_succ m))
        (seq (m + 1)).1, (hstep m (seq m)).choose_spec, ih]
  refine ⟨⟨fun n ↦ T (pnat_dvd_factPNat n) (seq (n : ℕ)).1, ?_⟩⟩
  intro n m hnm
  dsimp only
  have hle : (n : ℕ) ≤ (m : ℕ) := PNat.le_of_dvd hnm
  rw [hT.map_map hnm (pnat_dvd_factPNat m),
    ← hT.map_map (pnat_dvd_factPNat n) (factPNat_dvd_of_le hle), hseq_le hle]

end DivisibilityInverseLimit

section TransfiniteExtension

universe u uI uX

private lemma card_Iio_ord_toType_lt {μ : Cardinal.{u}} (α : μ.ord.ToType) :
    #(Set.Iio α) < μ := by
  have hlt := Cardinal.mk_Iio_lt α (by
    rw [Cardinal.mk_toType, Cardinal.card_ord, Ordinal.type_toType])
  simpa using hlt

private def transfiniteSlt {I : Type u} (J : Set I) {Ω : Type u} [LinearOrder Ω]
    (e : Ω ≃ ↥(Jᶜ : Set I)) (α : Ω) : Set I :=
  J ∪ (fun β : Ω ↦ (e β).1) '' Set.Iio α

private def transfiniteSle {I : Type u} (J : Set I) {Ω : Type u} [LinearOrder Ω]
    (e : Ω ≃ ↥(Jᶜ : Set I)) (α : Ω) : Set I :=
  insert (e α).1 (transfiniteSlt J e α)

private lemma transfinite_notMem_slt {I : Type u} {J : Set I} {Ω : Type u} [LinearOrder Ω]
    (e : Ω ≃ ↥(Jᶜ : Set I)) (α : Ω) : (e α).1 ∉ transfiniteSlt J e α := by
  rintro (hJ | ⟨β, hβα, hEq⟩)
  · exact (e α).2 hJ
  · exact lt_irrefl α (e.injective (Subtype.ext hEq) ▸ hβα)

private lemma isFinitelyLiftable_transfiniteSlt {I : Type u} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} {J : Set I} {Ω : Type u} [LinearOrder Ω]
    (e : Ω ≃ ↥(Jᶜ : Set I)) {a : ∀ j : J, X j.1} (ha_fl : IsFinitelyLiftable p J a)
    {x : ∀ i : I, X i} (hx_J : ∀ (i : I) (hi : i ∈ J), x i = a ⟨i, hi⟩)
    {α : Ω} (ih : ∀ β < α, IsFinitelyLiftable p (transfiniteSle J e β)
      (fun j : transfiniteSle J e β ↦ x j.1)) :
    IsFinitelyLiftable p (transfiniteSlt J e α) (fun j : transfiniteSlt J e α ↦ x j.1) := by
  classical
  intro F
  let idxOf : transfiniteSlt J e α → Ω := fun j ↦
    if hjJ : j.1 ∈ J then α else e.symm ⟨j.1, hjJ⟩
  let B : Finset Ω := (F.image idxOf).filter (· < α)
  by_cases hBne : B.Nonempty
  · let βmax := B.max' hBne
    have hβmax_lt : βmax < α := (Finset.mem_filter.1 (B.max'_mem hBne)).2
    have hF_sub : ∀ j ∈ F, j.1 ∈ transfiniteSle J e βmax := by
      intro j hjF
      rcases j.2 with hjJ | ⟨γ, hγα, hγj⟩
      · exact Set.mem_insert_of_mem _ (Or.inl hjJ)
      · have hjnot : j.1 ∉ J := hγj ▸ (e γ).2
        have hidx : idxOf j = γ :=
          (dite_eq_right_of_eq_false (eq_false hjnot)).trans
            (e.symm_apply_eq.2 (Subtype.ext hγj.symm))
        have hγ_le : γ ≤ βmax :=
          B.le_max' γ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, hjF, hidx⟩, hγα⟩)
        rcases hγ_le.eq_or_lt with rfl | hlt
        · exact hγj ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨γ, hlt, hγj⟩)
    let mapToSle : {j : transfiniteSlt J e α // j ∈ F} → transfiniteSle J e βmax :=
      fun j ↦ ⟨j.1.1, hF_sub j.1 j.2⟩
    obtain ⟨k, hk, y, hy⟩ := ih βmax hβmax_lt (F.attach.image mapToSle)
    exact ⟨k, fun j hjF ↦ hk (mapToSle ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToSle (Finset.mem_attach F ⟨j, hjF⟩)), y,
      fun j hjF hj ↦ hy (mapToSle ⟨j, hjF⟩)
        (Finset.mem_image_of_mem mapToSle (Finset.mem_attach F ⟨j, hjF⟩)) hj⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    have hF_J : ∀ j ∈ F, j.1 ∈ J := by
      intro j hjF
      by_contra hjnot
      rcases j.2 with hjJ | ⟨γ, hγα, hγj⟩
      · exact hjnot hjJ
      · have hidx : idxOf j = γ :=
          (dite_eq_right_of_eq_false (eq_false hjnot)).trans
            (e.symm_apply_eq.2 (Subtype.ext hγj.symm))
        have hγ_B : γ ∈ B := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, hjF, hidx⟩, hγα⟩
        exact Finset.notMem_empty _ (hBne ▸ hγ_B)
    let mapToJ : {j : transfiniteSlt J e α // j ∈ F} → J := fun j ↦ ⟨j.1.1, hF_J j.1 j.2⟩
    obtain ⟨k, hk, y, hy⟩ := ha_fl (F.attach.image mapToJ)
    refine ⟨k, fun j hjF ↦ hk (mapToJ ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToJ (Finset.mem_attach F ⟨j, hjF⟩)), y, fun j hjF hj ↦ ?_⟩
    dsimp only
    rw [hx_J j.1 (hF_J j hjF)]
    exact hy (mapToJ ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToJ (Finset.mem_attach F ⟨j, hjF⟩)) hj

private lemma isFinitelyLiftable_univ_of_transfiniteSle {I : Type u} [Preorder I]
    {X : I → Type*} {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} {J : Set I}
    {Ω : Type u} [LinearOrder Ω] (e : Ω ≃ ↥(Jᶜ : Set I)) {a : ∀ j : J, X j.1}
    (ha_fl : IsFinitelyLiftable p J a) {x : ∀ i : I, X i}
    (hx_J : ∀ (i : I) (hi : i ∈ J), x i = a ⟨i, hi⟩)
    (hSle : ∀ α : Ω, IsFinitelyLiftable p (transfiniteSle J e α)
      (fun j : transfiniteSle J e α ↦ x j.1)) :
    IsFinitelyLiftable p Set.univ (fun j : (Set.univ : Set I) ↦ x j.1) := by
  classical
  intro F
  let Fnot : Finset I := (F.image Subtype.val).filter (fun i ↦ i ∉ J)
  let B : Finset Ω := Fnot.attach.image fun j ↦ e.symm ⟨j.1, (Finset.mem_filter.1 j.2).2⟩
  by_cases hBne : B.Nonempty
  · let βmax := B.max' hBne
    have hF_sub : ∀ j ∈ F, j.1 ∈ transfiniteSle J e βmax := by
      intro j hjF
      by_cases hjJ : j.1 ∈ J
      · exact Set.mem_insert_of_mem _ (Or.inl hjJ)
      · let γ := e.symm ⟨j.1, hjJ⟩
        have hjFnot : j.1 ∈ Fnot :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Subtype.val hjF, hjJ⟩
        have hγ_le : γ ≤ βmax :=
          B.le_max' γ (Finset.mem_image.2 ⟨⟨j.1, hjFnot⟩, Finset.mem_attach _ _, rfl⟩)
        have hj_eq : (e γ).1 = j.1 := congrArg Subtype.val (e.apply_symm_apply ⟨j.1, hjJ⟩)
        rcases hγ_le.eq_or_lt with heq | hlt
        · rw [← hj_eq, heq]
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨γ, hlt, hj_eq⟩)
    let mapToSle : {j : (Set.univ : Set I) // j ∈ F} → transfiniteSle J e βmax :=
      fun j ↦ ⟨j.1.1, hF_sub j.1 j.2⟩
    obtain ⟨k, hk, y, hy⟩ := hSle βmax (F.attach.image mapToSle)
    exact ⟨k, fun j hjF ↦ hk (mapToSle ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToSle (Finset.mem_attach F ⟨j, hjF⟩)), y,
      fun j hjF hj ↦ hy (mapToSle ⟨j, hjF⟩)
        (Finset.mem_image_of_mem mapToSle (Finset.mem_attach F ⟨j, hjF⟩)) hj⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    have hF_J : ∀ j ∈ F, j.1 ∈ J := by
      intro j hjF
      by_contra hjnot
      have hjFnot : j.1 ∈ Fnot :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Subtype.val hjF, hjnot⟩
      have hmem : e.symm ⟨j.1, hjnot⟩ ∈ B :=
        Finset.mem_image.2 ⟨⟨j.1, hjFnot⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.notMem_empty _ (hBne ▸ hmem)
    let mapToJ : {j : (Set.univ : Set I) // j ∈ F} → J := fun j ↦ ⟨j.1.1, hF_J j.1 j.2⟩
    obtain ⟨k, hk, y, hy⟩ := ha_fl (F.attach.image mapToJ)
    refine ⟨k, fun j hjF ↦ hk (mapToJ ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToJ (Finset.mem_attach F ⟨j, hjF⟩)), y, fun j hjF hj ↦ ?_⟩
    dsimp only
    rw [hx_J j.1 (hF_J j hjF)]
    exact hy (mapToJ ⟨j, hjF⟩)
      (Finset.mem_image_of_mem mapToJ (Finset.mem_attach F ⟨j, hjF⟩)) hj

/-- If `κ` is an infinite cardinal, `I` is a preordered index type with `#I ≤ κ`, `(X, p)` is
an inverse system of nonempty types, and every finitely liftable partial family on `S ⊆ I` with
`#S < κ` extends to `insert i S` (`i ∉ S`), then restriction to any nonempty directed subset
`J ⊆ I` with `#J < κ` is surjective. -/
theorem inverseLimitRestrict_surjective_of_finitelyLiftable_extension
    {I : Type uI} [Preorder I]
    {X : I → Type uX} [∀ i, Nonempty (X i)]
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) [InverseSystem p]
    {κ : Cardinal.{uI}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (hext : ∀ (S : Set I) (i : I), #S < κ → i ∉ S →
      ∀ x : (∀ j : S, X j.1), IsFinitelyLiftable p S x →
        ∃ y : X i, IsFinitelyLiftable p (insert i S) (extendFamily i y x))
    {J : Set I} (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J) (hJcard : #J < κ) :
    Function.Surjective (Topology.DirectedInverseLimit.restrict (f := p) J) := by
  classical
  intro a
  let μ : Cardinal.{uI} := #(↥(Jᶜ : Set I))
  have hμ_le : μ ≤ κ := (Cardinal.mk_subtype_le _).trans hI
  have hcard_ord : #μ.ord.ToType = #(↥(Jᶜ : Set I)) := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_ord
  have hSlt_card : ∀ α : μ.ord.ToType, #(transfiniteSlt J e α) < κ := fun α ↦ by
    have himg : #((fun β : μ.ord.ToType ↦ (e β).1) '' Set.Iio α) < κ :=
      Cardinal.mk_image_le.trans_lt ((card_Iio_ord_toType_lt α).trans_le hμ_le)
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hJcard himg)
  let fam : ∀ α : μ.ord.ToType, (∀ β < α, X (e β).1) → ∀ j : transfiniteSlt J e α, X j.1 :=
    fun α f j ↦
      if hjJ : j.1 ∈ J then a ⟨j.1, hjJ⟩
      else
        let β : μ.ord.ToType := e.symm ⟨j.1, hjJ⟩
        have hβlt : β < α := by
          rcases j.2 with hj | ⟨γ, hγα, hγj⟩
          · exact (hjJ hj).elim
          · have hβγ : β = γ := e.symm_apply_eq.2 (Subtype.ext hγj.symm)
            exact hβγ ▸ hγα
        have hEq : (e β).1 = j.1 := congrArg Subtype.val (e.apply_symm_apply ⟨j.1, hjJ⟩)
        Eq.recOn (motive := fun t _ ↦ X t) hEq (f β hβlt)
  let step : ∀ α : μ.ord.ToType, (∀ β < α, X (e β).1) → X (e α).1 := fun α f ↦
    if hfl : IsFinitelyLiftable p (transfiniteSlt J e α) (fam α f) then
      (hext (transfiniteSlt J e α) (e α).1 (hSlt_card α)
        (transfinite_notMem_slt e α) (fam α f) hfl).choose
    else Classical.arbitrary (X (e α).1)
  let g : ∀ α : μ.ord.ToType, X (e α).1 := WellFounded.fix wellFounded_lt step
  let x : ∀ i : I, X i := fun i ↦
    if hiJ : i ∈ J then a ⟨i, hiJ⟩
    else Eq.recOn (motive := fun t _ ↦ X t)
      (congrArg Subtype.val (e.apply_symm_apply ⟨i, hiJ⟩)) (g (e.symm ⟨i, hiJ⟩))
  have hx_J : ∀ (i : I) (hiJ : i ∈ J), x i = a ⟨i, hiJ⟩ :=
    fun _ hiJ ↦ dite_eq_left_of_eq_true (eq_true hiJ)
  have hx_notJ : ∀ (i : I) (hiJ : i ∉ J), x i = Eq.recOn (motive := fun t _ ↦ X t)
      (congrArg Subtype.val (e.apply_symm_apply ⟨i, hiJ⟩)) (g (e.symm ⟨i, hiJ⟩)) :=
    fun _ hiJ ↦ dite_eq_right_of_eq_false (eq_false hiJ)
  have hx_e : ∀ β : μ.ord.ToType, x (e β).1 = g β := by
    intro β
    rw [hx_notJ (e β).1 (e β).2]
    have hcast : ∀ {γ : μ.ord.ToType} (_ : γ = β) (heq : (e γ).1 = (e β).1),
        Eq.recOn (motive := fun t _ ↦ X t) heq (g γ) = g β := by rintro _ rfl _; rfl
    exact hcast (e.symm_apply_apply β)
      (congrArg Subtype.val (e.apply_symm_apply ⟨(e β).1, (e β).2⟩))
  have hfam_eq : ∀ α : μ.ord.ToType,
      fam α (fun β _ ↦ g β) = (fun j : transfiniteSlt J e α ↦ x j.1) := by
    intro α; funext j
    by_cases hjJ : j.1 ∈ J
    · exact (dite_eq_left_of_eq_true (eq_true hjJ)).trans (hx_J j.1 hjJ).symm
    · exact (dite_eq_right_of_eq_false (eq_false hjJ)).trans (hx_notJ j.1 hjJ).symm
  have ha_fl : IsFinitelyLiftable p J a.1 := isFinitelyLiftable_of_inverseLimit hJne hJdir a
  have hSle_fl : ∀ α : μ.ord.ToType,
      IsFinitelyLiftable p (transfiniteSle J e α) (fun j : transfiniteSle J e α ↦ x j.1) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hfl' : IsFinitelyLiftable p (transfiniteSlt J e α) (fam α (fun β _ ↦ g β)) := by
        rw [hfam_eq α]
        exact isFinitelyLiftable_transfiniteSlt e ha_fl hx_J ih
      have hg_spec := (hext (transfiniteSlt J e α) (e α).1 (hSlt_card α)
        (transfinite_notMem_slt e α) (fam α (fun β _ ↦ g β)) hfl').choose_spec
      have hg_eq : g α = (hext (transfiniteSlt J e α) (e α).1 (hSlt_card α)
          (transfinite_notMem_slt e α) (fam α (fun β _ ↦ g β)) hfl').choose :=
        (WellFounded.fix_eq wellFounded_lt step α).trans (dite_eq_left_of_eq_true (eq_true hfl'))
      have hext_eq : extendFamily (e α).1 (g α) (fam α (fun β _ ↦ g β)) =
          (fun j : transfiniteSle J e α ↦ x j.1) := by
        funext ⟨jval, hjmem⟩
        rcases Set.mem_insert_iff.1 hjmem with hji | hjS
        · subst hji; simpa using (hx_e α).symm
        · have hjne : jval ≠ (e α).1 := fun h ↦ transfinite_notMem_slt e α (h ▸ hjS)
          exact (extendFamily_of_ne (e α).1 (g α) (fam α (fun β _ ↦ g β))
            (j := ⟨jval, hjS⟩) hjne).trans (congrFun (hfam_eq α) ⟨jval, hjS⟩)
      rw [← hext_eq, hg_eq]
      exact hg_spec
  have hx_fl := isFinitelyLiftable_univ_of_transfiniteSle e ha_fl hx_J hSle_fl
  refine ⟨⟨x, inverseLimit_of_isFinitelyLiftable_univ hx_fl⟩, ?_⟩
  ext j
  exact hx_J j.1 j.2

end TransfiniteExtension

section CardinalCompact

universe uI uX

private lemma liftIntersection_mem_C
    {I : Type*} [Preorder I] {X : I → Type*}
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    {C : ∀ i : I, Set (Set (X i))}
    (hC_univ : ∀ i, Set.univ ∈ C i)
    (hC_inter : ∀ i, ∀ ⦃A B : Set (X i)⦄, A ∈ C i → B ∈ C i → A ∩ B ∈ C i)
    (hC_preimage : ∀ ⦃i j : I⦄ (h : i ≤ j) (x : X i), p h ⁻¹' {x} ∈ C j)
    {S : Set I} (x : ∀ j : S, X j.1) (F : Finset S) (k : I) (hkF : ∀ j ∈ F, j.1 ≤ k) :
    (⋂ (j : S) (hj : j ∈ F), p (hkF j hj) ⁻¹' {x j}) ∈ C k := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hEq : (⋂ (j : S) (hj : j ∈ (∅ : Finset S)), p (hkF j hj) ⁻¹' {x j}) = Set.univ := by
      ext z; simp
    exact hEq ▸ hC_univ k
  | @insert a F _ ih =>
    let hkF' : ∀ j ∈ F, j.1 ≤ k := fun j hjF ↦ hkF j (Finset.mem_insert_of_mem hjF)
    have hEq : (⋂ (j : S) (hj : j ∈ insert a F), p (hkF j hj) ⁻¹' {x j}) =
        (p (hkF a (Finset.mem_insert_self a F)) ⁻¹' {x a}) ∩
          (⋂ (j : S) (hj : j ∈ F), p (hkF' j hj) ⁻¹' {x j}) := by
      ext z
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ ⟨hz a (Finset.mem_insert_self a F),
        fun j hjF ↦ hz j (Finset.mem_insert_of_mem hjF)⟩,
        fun ⟨hza, hzF⟩ j hj ↦ (Finset.mem_insert.1 hj).elim (fun hja ↦ hja ▸ hza) (hzF j)⟩
    rw [hEq]
    exact hC_inter k (hC_preimage (hkF a (Finset.mem_insert_self a F)) (x a)) (ih hkF')

/-- Cardinal-bounded inverse-limit theorem: if `κ` is an infinite cardinal, `I` is a nonempty
directed poset with `#I ≤ κ`, `(X, p)` is an inverse system of nonempty types with surjective
transition maps, and each `X i` carries a collection `C i` of subsets containing `univ`, closed
under binary intersections, fibers, and images, and satisfying the `< κ`-intersection property for
families with the finite intersection property, then restriction to any nonempty directed subset
`J ⊆ I` with `#J < κ` is surjective. -/
theorem inverseLimitRestrict_surjective_of_cardinal_compact
    {I : Type uI} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {X : I → Type uX} [∀ i, Nonempty (X i)]
    (p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) [InverseSystem p]
    {κ : Cardinal.{uI}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (hp_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Function.Surjective (p h))
    (C : ∀ i : I, Set (Set (X i)))
    (hC_univ : ∀ i, Set.univ ∈ C i)
    (hC_inter : ∀ i, ∀ ⦃A B : Set (X i)⦄, A ∈ C i → B ∈ C i → A ∩ B ∈ C i)
    (hC_iInter_lt : ∀ i, ∀ 𝒜 : Set (Set (X i)), 𝒜 ⊆ C i →
      Cardinal.lift.{uI, uX} (#𝒜) < Cardinal.lift.{uX, uI} κ →
      (∀ G : Finset 𝒜, (⋂ s ∈ G, s.1).Nonempty) → (⋂ s ∈ 𝒜, s).Nonempty)
    (hC_preimage : ∀ ⦃i j : I⦄ (h : i ≤ j) (x : X i), p h ⁻¹' {x} ∈ C j)
    (hC_image : ∀ ⦃i j : I⦄ (h : i ≤ j) ⦃K : Set (X j)⦄, K ∈ C j → p h '' K ∈ C i)
    {J : Set I} (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J) (hJcard : #J < κ) :
    Function.Surjective (Topology.DirectedInverseLimit.restrict (f := p) J) := by
  classical
  refine inverseLimitRestrict_surjective_of_finitelyLiftable_extension p hκ hI ?_ hJne hJdir hJcard
  intro S i hScard _ x hx
  have hk_exists : ∀ F : Finset S, ∃ k : I, (∀ j ∈ F, j.1 ≤ k) ∧ i ≤ k := fun F ↦ by
    obtain ⟨k, hk⟩ := exists_upperBound_finset (insert i (F.image Subtype.val))
    exact ⟨k, fun j hjF ↦ hk j.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hjF)),
      hk i (Finset.mem_insert_self _ _)⟩
  let kOf : Finset S → I := fun F ↦ (hk_exists F).choose
  have hkOf_F : ∀ F : Finset S, ∀ j ∈ F, j.1 ≤ kOf F := fun F ↦ (hk_exists F).choose_spec.1
  have hkOf_i : ∀ F : Finset S, i ≤ kOf F := fun F ↦ (hk_exists F).choose_spec.2
  let CF : Finset S → Set (X i) := fun F ↦
    p (hkOf_i F) '' (⋂ (j : S) (hj : j ∈ F), p (hkOf_F F j hj) ⁻¹' {x j})
  have hmem_CF_iff : ∀ (F : Finset S) (u : X i), u ∈ CF F ↔
      ∃ (k : I) (_ : ∀ j ∈ F, j.1 ≤ k) (hki : i ≤ k) (z : X k),
        p hki z = u ∧ ∀ j ∈ F, ∀ hj : j.1 ≤ k, p hj z = x j := by
    intro F u
    constructor
    · rintro ⟨z, hzL, rfl⟩
      exact ⟨kOf F, hkOf_F F, hkOf_i F, z, rfl,
        fun j hjF _ ↦ Set.mem_iInter.1 (Set.mem_iInter.1 hzL j) hjF⟩
    · rintro ⟨k, hkF, hki, z, rfl, hzF⟩
      obtain ⟨r, hkr, hkOr⟩ := directed_of (· ≤ ·) k (kOf F)
      obtain ⟨w, hw⟩ := hp_surj hkr z
      refine ⟨p hkOr w, Set.mem_iInter₂.2 fun j hjF ↦ ?_, ?_⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [InverseSystem.map_map (f := p) (hkOf_F F j hjF) hkOr w,
          ← InverseSystem.map_map (f := p) (hkF j hjF) hkr w, hw]
        exact hzF j hjF (hkF j hjF)
      · rw [InverseSystem.map_map (f := p) (hkOf_i F) hkOr w,
          ← InverseSystem.map_map (f := p) hki hkr w, hw]
  have hCF_ne : ∀ F : Finset S, (CF F).Nonempty := by
    intro F
    obtain ⟨ℓ, hℓ, y, hy⟩ := hx F
    obtain ⟨r, hkOr, hℓr⟩ := directed_of (· ≤ ·) (kOf F) ℓ
    obtain ⟨w, hw⟩ := hp_surj hℓr y
    refine ⟨p (hkOf_i F) (p hkOr w), p hkOr w, Set.mem_iInter₂.2 fun j hjF ↦ ?_, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [InverseSystem.map_map (f := p) (hkOf_F F j hjF) hkOr w,
      ← InverseSystem.map_map (f := p) (hℓ j hjF) hℓr w, hw]
    exact hy j hjF (hℓ j hjF)
  have hCF_anti : ∀ {F₁ F₂ : Finset S}, F₁ ⊆ F₂ → CF F₂ ⊆ CF F₁ := by
    intro F₁ F₂ hF u hu
    obtain ⟨k, hkF₂, hki, z, hzu, hz⟩ := (hmem_CF_iff F₂ u).1 hu
    exact (hmem_CF_iff F₁ u).2 ⟨k, fun j hj ↦ hkF₂ j (hF hj), hki, z, hzu,
      fun j hj ↦ hz j (hF hj)⟩
  let 𝒜 : Set (Set (X i)) := Set.range CF
  have h𝒜_sub : 𝒜 ⊆ C i := by
    rintro _ ⟨F, rfl⟩
    exact hC_image (hkOf_i F) (liftIntersection_mem_C hC_univ hC_inter hC_preimage x F
      (kOf F) (hkOf_F F))
  have hFinset_lt : #(Finset S) < κ := by
    rcases finite_or_infinite (↥S) with hfin | hinf
    · exact (Cardinal.mk_lt_aleph0 (α := Finset S)).trans_le hκ
    · exact (Cardinal.mk_finset_of_infinite (↥S)).trans_lt hScard
  have h𝒜_card : Cardinal.lift.{uI, uX} (#𝒜) < Cardinal.lift.{uX, uI} κ :=
    (Cardinal.mk_range_le_lift (f := CF)).trans_lt (Cardinal.lift_lt.2 hFinset_lt)
  have h𝒜_fip : ∀ G : Finset 𝒜, (⋂ s ∈ G, s.1).Nonempty := by
    intro G
    choose Fof hFof using fun s : 𝒜 ↦ s.2
    obtain ⟨u, hu⟩ := hCF_ne (G.biUnion Fof)
    refine ⟨u, Set.mem_iInter₂.2 fun s hsG ↦ ?_⟩
    rw [← hFof s]
    exact hCF_anti (Finset.subset_biUnion_of_mem Fof hsG) hu
  obtain ⟨y, hy𝒜⟩ := hC_iInter_lt i 𝒜 h𝒜_sub h𝒜_card h𝒜_fip
  refine ⟨y, fun G ↦ ?_⟩
  let F : Finset S := (G.image Subtype.val).subtype (fun j ↦ j ∈ S)
  obtain ⟨k, hkF, hki, z, hzy, hz⟩ :=
    (hmem_CF_iff F y).1 (Set.mem_iInter₂.1 hy𝒜 (CF F) ⟨F, rfl⟩)
  refine ⟨k, fun ⟨gval, hgmem⟩ hgG ↦ ?_, z, fun ⟨gval, hgmem⟩ hgG hg ↦ ?_⟩
  · rcases Set.mem_insert_iff.1 hgmem with hgi | hgS
    · exact hgi ▸ hki
    · exact hkF ⟨gval, hgS⟩ (Finset.mem_subtype.2 (Finset.mem_image_of_mem Subtype.val hgG))
  · by_cases hgi : gval = i
    · subst hgi; simpa using hzy
    · have hgS : gval ∈ S := (Set.mem_insert_iff.1 hgmem).resolve_left hgi
      have hgF : (⟨gval, hgS⟩ : S) ∈ F :=
        Finset.mem_subtype.2 (Finset.mem_image_of_mem Subtype.val hgG)
      exact (hz ⟨gval, hgS⟩ hgF hg).trans
        (extendFamily_of_ne i y x (j := ⟨gval, hgS⟩) hgi).symm

end CardinalCompact

section ZariskiOpenLimit

universe u uK uI uD uV

private lemma lift_lt_lift_of_lt_kappa
    {κ : Cardinal.{uI}} {K : Cardinal.{uK}} {Λ : Type uV}
    (hκK : Cardinal.lift.{uK, uI} κ ≤ Cardinal.lift.{uI, uK} K)
    (hΛ : Cardinal.lift.{uI, uV} (#Λ) < Cardinal.lift.{uV, uI} κ) :
    Cardinal.lift.{uK, uV} (#Λ) < Cardinal.lift.{uV, uK} K := by
  induction κ using Cardinal.inductionOn with
  | mk α =>
    induction K using Cardinal.inductionOn with
    | mk β =>
      rw [← Cardinal.mk_uLift, ← Cardinal.mk_uLift] at hκK hΛ ⊢
      obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hΛ.le
      obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hκK
      let f' : Λ ↪ α :=
        (Equiv.ulift.{uI, uV}.symm.toEmbedding.trans f).trans Equiv.ulift.{uV, uI}.toEmbedding
      let g' : α ↪ β :=
        (Equiv.ulift.{uK, uI}.symm.toEmbedding.trans g).trans Equiv.ulift.{uI, uK}.toEmbedding
      have hle : #(ULift.{uK, uV} Λ) ≤ #(ULift.{uV, uK} β) :=
        (Cardinal.le_def _ _).2 ⟨((Equiv.ulift.{uK, uV}.toEmbedding.trans f').trans g').trans
          Equiv.ulift.{uV, uK}.symm.toEmbedding⟩
      refine lt_of_le_of_ne hle fun hEq ↦ hΛ.not_ge ?_
      obtain ⟨e⟩ := Cardinal.eq.1 hEq
      let eSymm : β ↪ Λ :=
        (Equiv.ulift.{uV, uK}.symm.toEmbedding.trans e.symm.toEmbedding).trans
          Equiv.ulift.{uK, uV}.toEmbedding
      exact (Cardinal.le_def _ _).2
        ⟨((Equiv.ulift.{uV, uI}.toEmbedding.trans g').trans eSymm).trans
          Equiv.ulift.{uI, uV}.symm.toEmbedding⟩

private lemma exists_cardinal_kappa
    {I : Type uI} {K : Type uK} [Infinite K]
    (hIK : Cardinal.lift.{uK, uI} (#I) ≤ Cardinal.lift.{uI, uK} (#K)) :
    ∃ κ : Cardinal.{uI}, ℵ₀ ≤ κ ∧ #I ≤ κ ∧
      (∀ {J : Set I}, Cardinal.lift.{uK, uI} (#J) < Cardinal.lift.{uI, uK} (#K) → #J < κ) ∧
      (∀ {Λ : Type uV}, Cardinal.lift.{uI, uV} (#Λ) < Cardinal.lift.{uV, uI} κ →
        Cardinal.lift.{uK, uV} (#Λ) < Cardinal.lift.{uV, uK} (#K)) := by
  let m : Cardinal.{uI} := max ℵ₀ (#I)
  by_cases hcase : Cardinal.lift.{uI, uK} (#K) ≤ Cardinal.lift.{uK, uI} m
  · obtain ⟨κ, hκ_eq⟩ := Cardinal.mem_range_lift_of_le hcase
    refine ⟨κ, ?_, ?_, ?_, fun hΛ ↦ lift_lt_lift_of_lt_kappa hκ_eq.le hΛ⟩
    · refine Cardinal.lift_le.{uK, uI}.1 ?_
      rw [hκ_eq, Cardinal.lift_aleph0]
      exact Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk K)
    · exact Cardinal.lift_le.{uK, uI}.1 (hκ_eq ▸ hIK)
    · intro J hJK
      exact (Cardinal.lift_lt (a := #J) (b := κ)).1 (hκ_eq ▸ hJK)
  · have hlt : Cardinal.lift.{uK, uI} m < Cardinal.lift.{uI, uK} (#K) := lt_of_not_ge hcase
    have hsucc_le : Cardinal.lift.{uK, uI} (Order.succ m) ≤ Cardinal.lift.{uI, uK} (#K) := by
      by_contra hnot
      have hgt : Cardinal.lift.{uI, uK} (#K) < Cardinal.lift.{uK, uI} (Order.succ m) :=
        lt_of_not_ge hnot
      obtain ⟨c, hceq⟩ := Cardinal.mem_range_lift_of_le hgt.le
      have hcm : c ≤ m := Order.lt_succ_iff.1 (Cardinal.lift_lt.1 (hceq.symm ▸ hgt))
      exact hlt.not_ge (hceq ▸ Cardinal.lift_le.2 hcm)
    refine ⟨Order.succ m, (le_max_left _ _).trans (Order.le_succ m),
      (le_max_right _ _).trans (Order.le_succ m), fun _ ↦
        (Cardinal.mk_subtype_le _).trans_lt ((le_max_right _ _).trans_lt (Order.lt_succ m)),
      fun hΛ ↦ lift_lt_lift_of_lt_kappa hsucc_le hΛ⟩

private noncomputable def affineSubspaceMapRestrict
    {K V₁ A₁ V₂ A₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ A₁]
    [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ A₂]
    (f : A₁ →ᵃ[K] A₂) (B : AffineSubspace K A₁) [Nonempty B] :
    have : Nonempty (B.map f) := Nonempty.map (fun b : B ↦ ⟨f b.1,
      AffineSubspace.mem_map_of_mem f b.2⟩) ‹Nonempty B›
    B →ᵃ[K] B.map f :=
  let _ : Nonempty (B.map f) := Nonempty.map (fun b : B ↦ ⟨f b.1,
    AffineSubspace.mem_map_of_mem f b.2⟩) ‹Nonempty B›
  { toFun := fun b ↦ ⟨f b.1, AffineSubspace.mem_map_of_mem f b.2⟩
    linear :=
      { toFun := fun v ↦ ⟨f.linear v.1, (AffineSubspace.map_direction f B).symm ▸
          Submodule.mem_map_of_mem v.2⟩
        map_add' := fun u v ↦ Subtype.ext (f.linear.map_add u.1 v.1)
        map_smul' := fun c v ↦ Subtype.ext (f.linear.map_smul c v.1) }
    map_vadd' := fun b v ↦ Subtype.ext (f.map_vadd b.1 v.1) }

private lemma affineSubspaceMapRestrict_surjective
    {K V₁ A₁ V₂ A₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ A₁]
    [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ A₂]
    (f : A₁ →ᵃ[K] A₂) (B : AffineSubspace K A₁) [Nonempty B] :
    Function.Surjective (affineSubspaceMapRestrict f B) := by
  rintro ⟨y, b, hb, rfl⟩
  exact ⟨⟨b, hb⟩, rfl⟩

/-- Over an infinite field `K`, any affine-linear map from a nonempty affine `K`-space into a
nonempty finite-dimensional affine `K`-space whose range contains a nonempty Zariski-open subset is
automatically surjective. -/
theorem affineMap_surjective_of_zariskiOpen_subset_range
    {K V₁ A₁ V₂ A₂ : Type*} [Field K] [Infinite K]
    [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ A₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] [AddTorsor V₂ A₂]
    {f : A₁ →ᵃ[K] A₂} {U : Set A₂}
    (hU_open : @IsOpen A₂ (affineSpaceZariskiTopology K V₂ A₂) U)
    (hU_ne : U.Nonempty) (hU_sub : U ⊆ Set.range f) :
    Function.Surjective f := by
  let _ : TopologicalSpace A₂ := affineSpaceZariskiTopology K V₂ A₂
  let R : AffineSubspace K A₂ := (⊤ : AffineSubspace K A₁).map f
  have hR_coe : (R : Set A₂) = Set.range f := by
    ext y
    simp [R]
  have hR_closed : IsClosed (Set.range f) :=
    hR_coe ▸ isClosed_affineSubspace_zariski R
  have hdense : Dense U := dense_of_isOpen_nonempty_zariski hU_open hU_ne
  have huniv : Set.univ ⊆ Set.range f := by
    rw [← hdense.closure_eq]
    exact closure_minimal hU_sub hR_closed
  exact fun y ↦ huniv (Set.mem_univ y)

private def relativeZariskiClass
    (K : Type uK) [Field K] (D : Type uD) {V : Type uV}
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [AddTorsor D V]
    (U : Set V) : Set (Set ↥U) :=
  {S : Set ↥U | S = ∅ ∨ (S.Nonempty ∧ ∃ (A : AffineSubspace K V) (W : Set V),
    @IsOpen V (affineSpaceZariskiTopology K D V) W ∧ Subtype.val '' S = W ∩ (A : Set V))}

private lemma relativeZariskiClass_image
    {K : Type uK} [Field K] {D₁ D₂ : Type uD} {V₁ V₂ : Type uV}
    [AddCommGroup D₁] [Module K D₁] [FiniteDimensional K D₁] [AddTorsor D₁ V₁]
    [AddCommGroup D₂] [Module K D₂] [FiniteDimensional K D₂] [AddTorsor D₂ V₂]
    {f : V₂ →ᵃ[K] V₁} {U₁ : Set V₁} {U₂ : Set V₂}
    (hU₁_open : @IsOpen V₁ (affineSpaceZariskiTopology K D₁ V₁) U₁)
    (hfU : f '' U₂ = U₁) {S : Set ↥U₂} (hS : S ∈ relativeZariskiClass K D₂ U₂) :
    (fun x : ↥U₂ ↦ (⟨f x.1, hfU.subset ⟨x.1, x.2, rfl⟩⟩ : ↥U₁)) '' S ∈
      relativeZariskiClass K D₁ U₁ := by
  let pU : ↥U₂ → ↥U₁ := fun x ↦ ⟨f x.1, hfU.subset ⟨x.1, x.2, rfl⟩⟩
  rcases hS with rfl | ⟨hne, B, W, hW, hSW⟩
  · exact Or.inl (Set.image_empty pU)
  · have hBne : (B : Set V₂).Nonempty := by
      obtain ⟨u, huS⟩ := hne
      have huW : u.1 ∈ W ∩ (B : Set V₂) := hSW ▸ ⟨u, huS, rfl⟩
      exact ⟨u.1, huW.2⟩
    have : Nonempty B := hBne.to_subtype
    let A : AffineSubspace K V₁ := B.map f
    have : Nonempty A := Nonempty.map
      (fun b : B ↦ ⟨f b.1, AffineSubspace.mem_map_of_mem f b.2⟩) ‹Nonempty B›
    let q : B →ᵃ[K] A := affineSubspaceMapRestrict f B
    have hq_open : @IsOpenMap B A (affineSpaceZariskiTopology K B.direction B)
        (affineSpaceZariskiTopology K A.direction A) q :=
      affineMap_isOpenMap_zariski (affineSubspaceMapRestrict_surjective f B)
    have hO_open : @IsOpen B (affineSpaceZariskiTopology K B.direction B)
        (((↑) : B → V₂) ⁻¹' W) :=
      (isOpen_affineSubspace_zariski_iff B).2 ⟨W, hW, rfl⟩
    obtain ⟨W', hW'_open, hW'_eq⟩ :=
      (isOpen_affineSubspace_zariski_iff A).1 (hq_open _ hO_open)
    have hval_img : Subtype.val '' (pU '' S) = W' ∩ (A : Set V₁) := by
      have h1 : Subtype.val '' (pU '' S) = f '' (Subtype.val '' S) := by
        ext z
        constructor
        · rintro ⟨_, ⟨u, huS, rfl⟩, rfl⟩
          exact ⟨u.1, ⟨u, huS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, huS, rfl⟩, rfl⟩
          exact ⟨pU u, ⟨u, huS, rfl⟩, rfl⟩
      rw [h1, hSW]
      ext z
      constructor
      · rintro ⟨b, ⟨hbW, hbB⟩, rfl⟩
        have hmem : q ⟨b, hbB⟩ ∈ q '' (((↑) : B → V₂) ⁻¹' W) := ⟨⟨b, hbB⟩, hbW, rfl⟩
        rw [← hW'_eq] at hmem
        exact ⟨hmem, ⟨b, hbB, rfl⟩⟩
      · rintro ⟨hzW', hzA⟩
        have hmem : (⟨z, hzA⟩ : A) ∈ ((↑) : A → V₁) ⁻¹' W' := hzW'
        rw [hW'_eq] at hmem
        obtain ⟨⟨b, hbB⟩, hbW, hqb⟩ := hmem
        exact ⟨b, ⟨hbW, hbB⟩, congrArg Subtype.val hqb⟩
    refine Or.inr ⟨hne.image pU, A, W' ∩ U₁, ?_, ?_⟩
    · let _ : TopologicalSpace V₁ := affineSpaceZariskiTopology K D₁ V₁
      exact hW'_open.inter hU₁_open
    · have hsubU : Subtype.val '' (pU '' S) ⊆ U₁ := by
        rintro z ⟨_, ⟨u, _, rfl⟩, rfl⟩
        exact (pU u).2
      ext z
      constructor
      · intro hz
        have hz1 := hval_img ▸ hz
        exact ⟨⟨hz1.1, hsubU hz⟩, hz1.2⟩
      · rintro ⟨⟨hzW', _⟩, hzA⟩
        exact hval_img ▸ ⟨hzW', hzA⟩

private lemma relativeZariskiClass_iInter_nonempty
    {K : Type uK} [Field K] [Infinite K] {D : Type uD} {V : Type uV}
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [AddTorsor D V]
    {U : Set V} (hU_ne : U.Nonempty)
    {𝒜 : Set (Set ↥U)} (h𝒜sub : 𝒜 ⊆ relativeZariskiClass K D U)
    (h𝒜_K : Cardinal.lift.{uK, uV} (#𝒜) < Cardinal.lift.{uV, uK} (#K))
    (hFIP : ∀ G : Finset 𝒜, (⋂ s ∈ G, s.1).Nonempty) :
    (⋂ s ∈ 𝒜, s).Nonempty := by
  classical
  by_cases h𝒜ne : 𝒜.Nonempty
  · have hspec : ∀ s : 𝒜, ∃ (A : AffineSubspace K V) (W : Set V),
        @IsOpen V (affineSpaceZariskiTopology K D V) W ∧
          Subtype.val '' s.1 = W ∩ (A : Set V) := by
      intro s
      rcases h𝒜sub s.2 with h0 | ⟨_, A, W, hW, hSW⟩
      · obtain ⟨u, hu⟩ := hFIP {s}
        simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, h0] at hu
        exact (Set.notMem_empty u hu).elim
      · exact ⟨A, W, hW, hSW⟩
    choose A W hWopen hSW using hspec
    let AF : Finset 𝒜 → AffineSubspace K V := fun F ↦ ⨅ s ∈ F, A s
    have hmem_AF : ∀ {F : Finset 𝒜} {v : V}, v ∈ AF F ↔ ∀ s ∈ F, v ∈ A s := by
      intro F v
      rw [← SetLike.mem_coe, AffineSubspace.coe_iInf]
      simp [AffineSubspace.coe_iInf]
    have hAF_ne : ∀ F : Finset 𝒜, (AF F : Set V).Nonempty := by
      intro F
      obtain ⟨u, hu⟩ := hFIP F
      refine ⟨u.1, SetLike.mem_coe.2 (hmem_AF.2 fun s hsF ↦ ?_)⟩
      have huimg : u.1 ∈ Subtype.val '' s.1 := ⟨u, Set.mem_iInter₂.1 hu s hsF, rfl⟩
      exact (hSW s ▸ huimg).2
    let P : ℕ → Prop := fun d ↦ ∃ F : Finset 𝒜, F.Nonempty ∧
      Module.finrank K (AF F).direction = d
    obtain ⟨s₀, hs₀⟩ := h𝒜ne
    have hex : ∃ d, P d := ⟨_, {⟨s₀, hs₀⟩}, Finset.singleton_nonempty _, rfl⟩
    obtain ⟨F₀, hF₀ne, hF₀dim⟩ := Nat.find_spec hex
    let A₀ : AffineSubspace K V := AF F₀
    have : Nonempty A₀ := (hAF_ne F₀).to_subtype
    have hA₀_le : ∀ s : 𝒜, A₀ ≤ A s := by
      intro s
      let F₁ : Finset 𝒜 := insert s F₀
      have hAF₁_le : AF F₁ ≤ A₀ :=
        fun _ hv ↦ hmem_AF.2 fun t ht ↦ hmem_AF.1 hv t (Finset.mem_insert_of_mem ht)
      have hdim_le : Module.finrank K A₀.direction ≤ Module.finrank K (AF F₁).direction := by
        rw [hF₀dim]
        exact Nat.find_min' hex ⟨F₁, Finset.insert_nonempty s F₀, rfl⟩
      have hdir_eq : (AF F₁).direction = A₀.direction :=
        Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hAF₁_le) hdim_le
      have hAF₁_eq : AF F₁ = A₀ :=
        AffineSubspace.ext_of_direction_eq hdir_eq
          ((hAF_ne F₁).mono (Set.subset_inter Set.Subset.rfl hAF₁_le))
      exact hAF₁_eq ▸ fun _ hv ↦ hmem_AF.1 hv s (Finset.mem_insert_self s F₀)
    let O : 𝒜 → Set A₀ := fun s ↦ ((↑) : A₀ → V) ⁻¹' (W s)
    have hO_open : ∀ s : 𝒜, @IsOpen A₀ (affineSpaceZariskiTopology K A₀.direction A₀) (O s) :=
      fun s ↦ (isOpen_affineSubspace_zariski_iff A₀).2 ⟨W s, hWopen s, rfl⟩
    have hO_ne : ∀ s : 𝒜, (O s).Nonempty := by
      intro s
      obtain ⟨u, hu⟩ := hFIP (insert s F₀)
      have huA₀ : u.1 ∈ A₀ := hmem_AF.2 fun t ht ↦ by
        have huimg : u.1 ∈ Subtype.val '' t.1 :=
          ⟨u, Set.mem_iInter₂.1 hu t (Finset.mem_insert_of_mem ht), rfl⟩
        exact (hSW t ▸ huimg).2
      have huimg : u.1 ∈ Subtype.val '' s.1 :=
        ⟨u, Set.mem_iInter₂.1 hu s (Finset.mem_insert_self s F₀), rfl⟩
      exact ⟨⟨u.1, huA₀⟩, (hSW s ▸ huimg).1⟩
    obtain ⟨a, haO⟩ := nonempty_iInter_zariskiOpen_of_card_lt h𝒜_K hO_open hO_ne
    have ha_all : ∀ s : 𝒜, a.1 ∈ Subtype.val '' s.1 := fun s ↦ by
      rw [hSW s]
      exact ⟨Set.mem_iInter.1 haO s, hA₀_le s a.2⟩
    obtain ⟨u, _, hua⟩ := ha_all ⟨s₀, hs₀⟩
    have haU : a.1 ∈ U := hua ▸ u.2
    refine ⟨⟨a.1, haU⟩, Set.mem_iInter₂.2 fun s hs𝒜 ↦ ?_⟩
    obtain ⟨v, hvs, hva⟩ := ha_all ⟨s, hs𝒜⟩
    have hv_eq : v = ⟨a.1, haU⟩ := Subtype.ext hva
    exact hv_eq ▸ hvs
  · rw [Set.not_nonempty_iff_eq_empty.1 h𝒜ne]
    exact ⟨hU_ne.to_subtype.some, by simp⟩

/-- Let `K` be an infinite field, `I` a nonempty directed poset with `#I ≤ #K` (across universes
via `Cardinal.lift`), `(V, p)` an inverse system of nonempty finite-dimensional affine `K`-spaces
with affine-linear transition maps, and `U i ⊆ V i` nonempty Zariski-open subsets satisfying
`p h '' U j = U i` (which over infinite `K` automatically entails surjectivity of `p h`; see
`affineMap_surjective_of_zariskiOpen_subset_range`). Then for every nonempty directed subset
`J ⊆ I` with `#J < #K`, the restriction map on the inverse limit of the `U i` to `J` is
surjective. -/
theorem inverseLimitRestrict_surjective_zariskiOpen
    {K : Type uK} [Field K] [Infinite K]
    {I : Type uI} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (hIK : Cardinal.lift.{uK, uI} (#I) ≤ Cardinal.lift.{uI, uK} (#K))
    {D : I → Type uD} {V : I → Type uV}
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)] [∀ i, FiniteDimensional K (D i)]
    [∀ i, AddTorsor (D i) (V i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → V j →ᵃ[K] V i}
    [InverseSystem (fun ⦃i j : I⦄ (h : i ≤ j) ↦ ⇑(p h))]
    {U : ∀ i : I, Set (V i)}
    (hU_open : ∀ i, @IsOpen (V i) (affineSpaceZariskiTopology K (D i) (V i)) (U i))
    (hU_ne : ∀ i, (U i).Nonempty)
    (hp_U : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' U j = U i)
    {J : Set I} (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J)
    (hJK : Cardinal.lift.{uK, uI} (#J) < Cardinal.lift.{uI, uK} (#K)) :
    Function.Surjective (Topology.DirectedInverseLimit.restrict
      (f := fun ⦃i j : I⦄ (h : i ≤ j) (x : ↥(U j)) ↦
        ⟨p h x.1, (hp_U h).subset ⟨x.1, x.2, rfl⟩⟩) J) := by
  classical
  obtain ⟨κ, hκ, hIκ, hJκ, hΛκ⟩ := exists_cardinal_kappa.{uK, uI, uV} hIK
  let pU : ∀ ⦃i j : I⦄, i ≤ j → ↥(U j) → ↥(U i) :=
    fun _ _ h x ↦ ⟨p h x.1, (hp_U h).subset ⟨x.1, x.2, rfl⟩⟩
  have hsysU : InverseSystem pU :=
    { map_self := fun _ x ↦ Subtype.ext
        (InverseSystem.map_self (f := fun ⦃i j : I⦄ (h : i ≤ j) ↦ ⇑(p h)) x.1)
      map_map := fun _ _ _ hkj hji x ↦ Subtype.ext
        (InverseSystem.map_map (f := fun ⦃i j : I⦄ (h : i ≤ j) ↦ ⇑(p h)) hkj hji x.1) }
  have hpU_ne : ∀ i, Nonempty ↥(U i) := fun i ↦ (hU_ne i).to_subtype
  have hpU_surj : ∀ ⦃i j : I⦄ (h : i ≤ j), Function.Surjective (pU h) := by
    intro i j h y
    obtain ⟨x, hxUj, hpx⟩ : y.1 ∈ p h '' U j := (hp_U h).symm ▸ y.2
    exact ⟨⟨x, hxUj⟩, Subtype.ext hpx⟩
  let C : ∀ i : I, Set (Set ↥(U i)) := fun i ↦ relativeZariskiClass K (D i) (U i)
  have hC_univ : ∀ i, Set.univ ∈ C i := fun i ↦
    Or.inr ⟨⟨(hU_ne i).to_subtype.some, Set.mem_univ _⟩, ⊤, U i, hU_open i, by
      simp [AffineSubspace.top_coe]⟩
  have hC_inter : ∀ i, ∀ ⦃S₁ S₂ : Set ↥(U i)⦄, S₁ ∈ C i → S₂ ∈ C i → S₁ ∩ S₂ ∈ C i := by
    intro i S₁ S₂ h₁ h₂
    by_cases hne : (S₁ ∩ S₂).Nonempty
    · rcases h₁ with rfl | ⟨_, A₁, W₁, hW₁, hS₁⟩
      · exact (Set.not_nonempty_empty (hne.mono Set.inter_subset_left)).elim
      rcases h₂ with rfl | ⟨_, A₂, W₂, hW₂, hS₂⟩
      · exact (Set.not_nonempty_empty (hne.mono Set.inter_subset_right)).elim
      refine Or.inr ⟨hne, A₁ ⊓ A₂, W₁ ∩ W₂, ?_, ?_⟩
      · let _ : TopologicalSpace (V i) := affineSpaceZariskiTopology K (D i) (V i)
        exact hW₁.inter hW₂
      · rw [Set.image_inter Subtype.val_injective, hS₁, hS₂, AffineSubspace.coe_inf]
        exact Set.inter_inter_inter_comm W₁ (A₁ : Set (V i)) W₂ (A₂ : Set (V i))
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  have hC_preimage : ∀ ⦃i j : I⦄ (h : i ≤ j) (x : ↥(U i)), pU h ⁻¹' {x} ∈ C j := by
    intro i j h x
    by_cases hne : (pU h ⁻¹' {x}).Nonempty
    · refine Or.inr ⟨hne, (AffineSubspace.mk' x.1 (⊥ : Submodule K (D i))).comap (p h),
        U j, hU_open j, ?_⟩
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
        Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_comap, AffineSubspace.mem_mk',
        Submodule.mem_bot, vsub_eq_zero_iff_eq, pU]
      exact ⟨fun ⟨w, hwU, hpw, hz⟩ ↦ hz ▸ ⟨hwU, congrArg Subtype.val hpw⟩,
        fun ⟨hzU, hpz⟩ ↦ ⟨z, hzU, Subtype.ext hpz, rfl⟩⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  have hC_image : ∀ ⦃i j : I⦄ (h : i ≤ j) ⦃S : Set ↥(U j)⦄, S ∈ C j → pU h '' S ∈ C i :=
    fun i _ h _ hS ↦ relativeZariskiClass_image (hU_open i) (hp_U h) hS
  have hC_iInter_lt : ∀ i, ∀ 𝒜 : Set (Set ↥(U i)), 𝒜 ⊆ C i →
      Cardinal.lift.{uI, uV} (#𝒜) < Cardinal.lift.{uV, uI} κ →
      (∀ G : Finset 𝒜, (⋂ s ∈ G, s.1).Nonempty) → (⋂ s ∈ 𝒜, s).Nonempty :=
    fun i _ h𝒜sub h𝒜card hFIP ↦
      relativeZariskiClass_iInter_nonempty (hU_ne i) h𝒜sub (hΛκ h𝒜card) hFIP
  exact inverseLimitRestrict_surjective_of_cardinal_compact pU hκ hIκ hpU_surj C hC_univ hC_inter
    hC_iInter_lt hC_preimage hC_image hJne hJdir (hJκ hJK)

/-- Same-universe specialization of `inverseLimitRestrict_surjective_zariskiOpen` when `I` and `K`
live in the same universe `Type u`. -/
theorem inverseLimitRestrict_surjective_zariskiOpen_of_mk_lt
    {K : Type u} [Field K] [Infinite K]
    {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (hIK : #I ≤ #K)
    {D : I → Type*} {V : I → Type*}
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)] [∀ i, FiniteDimensional K (D i)]
    [∀ i, AddTorsor (D i) (V i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → V j →ᵃ[K] V i}
    [InverseSystem (fun ⦃i j : I⦄ (h : i ≤ j) ↦ ⇑(p h))]
    {U : ∀ i : I, Set (V i)}
    (hU_open : ∀ i, @IsOpen (V i) (affineSpaceZariskiTopology K (D i) (V i)) (U i))
    (hU_ne : ∀ i, (U i).Nonempty)
    (hp_U : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' U j = U i)
    {J : Set I} (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J) (hJK : #J < #K) :
    Function.Surjective (Topology.DirectedInverseLimit.restrict
      (f := fun ⦃i j : I⦄ (h : i ≤ j) (x : ↥(U j)) ↦
        ⟨p h x.1, (hp_U h).subset ⟨x.1, x.2, rfl⟩⟩) J) :=
  inverseLimitRestrict_surjective_zariskiOpen (Cardinal.lift_le.2 hIK) hU_open hU_ne hp_U
    hJne hJdir (Cardinal.lift_lt.2 hJK)

end ZariskiOpenLimit

section WaterhouseCounterexample

universe u

/-- The directed subset `J = {F : Finset (Option K) | ∀ x ∈ F, x ≠ none}` in Waterhouse's
counterexample. -/
def waterhouseSubIndex (K : Type*) : Set (Finset (Option K)) :=
  {F : Finset (Option K) | ∀ x ∈ F, x ≠ none}

theorem waterhouseSubIndex_def (K : Type*) :
    waterhouseSubIndex K = {F : Finset (Option K) | ∀ x ∈ F, x ≠ none} := by
  rfl

/-- The Zariski-open locus `U F = {x : F → K | Function.Injective x}` of coordinatewise distinct
tuples in `F → K`. -/
def waterhouseOpen (K : Type*) (F : Finset (Option K)) : Set (F → K) :=
  {x : F → K | Function.Injective x}

theorem waterhouseOpen_def (K : Type*) (F : Finset (Option K)) :
    waterhouseOpen K F = {x : F → K | Function.Injective x} := by
  rfl

/-- Coordinate restriction affine map `(F₂ → K) →ᵃ[K] (F₁ → K)` for `F₁ ≤ F₂`. -/
def waterhouseProj (K : Type*) [Ring K] {F₁ F₂ : Finset (Option K)} (h : F₁ ≤ F₂) :
    (F₂ → K) →ᵃ[K] (F₁ → K) :=
  (LinearMap.funLeft K K (Set.inclusion h)).toAffineMap

@[simp]
theorem waterhouseProj_apply (K : Type*) [Ring K] {F₁ F₂ : Finset (Option K)}
    (h : F₁ ≤ F₂) (x : F₂ → K) (e : F₁) :
    waterhouseProj K h x e = x ⟨e.1, h e.2⟩ := by
  rfl

/-- Coordinate restriction preserves injectivity, hence maps `waterhouseOpen K F₂` into
`waterhouseOpen K F₁`. -/
theorem waterhouseProj_mem_open (K : Type*) [Ring K] {F₁ F₂ : Finset (Option K)}
    (h : F₁ ≤ F₂) {x : F₂ → K} (hx : x ∈ waterhouseOpen K F₂) :
    waterhouseProj K h x ∈ waterhouseOpen K F₁ :=
  fun _ _ hab ↦ Set.inclusion_injective h (hx hab)

private lemma option_isSome_of_ne_none {α : Type*} {o : Option α} (h : o ≠ none) : o.isSome := by
  cases o with
  | none => exact (h rfl).elim
  | some _ => rfl

private lemma option_some_get {α : Type*} {o : Option α} (h : o.isSome) :
    some (o.get h) = o := by
  cases o with
  | none => cases h
  | some _ => rfl

/-- The coherent family `(id_K|_F)_{F ∈ J}` on `waterhouseSubIndex K` in Waterhouse's
counterexample. -/
def waterhouseCoherentFamily (K : Type*) [Ring K] :
    Topology.DirectedInverseLimit
      (fun F : waterhouseSubIndex K ↦ ↥(waterhouseOpen K F.1))
      (fun ⦃F₁ F₂ : waterhouseSubIndex K⦄ (h : F₁ ≤ F₂) (x : ↥(waterhouseOpen K F₂.1)) ↦
        ⟨waterhouseProj K h x.1, waterhouseProj_mem_open K h x.2⟩) :=
  ⟨fun F ↦ ⟨fun e ↦ e.1.get (option_isSome_of_ne_none (F.2 e.1 e.2)), by
    intro a b hab
    apply Subtype.ext
    have ha := option_some_get (option_isSome_of_ne_none (F.2 a.1 a.2))
    have hb := option_some_get (option_isSome_of_ne_none (F.2 b.1 b.2))
    exact ha.symm.trans ((congrArg some hab).trans hb)⟩, fun _ _ _ ↦ rfl⟩

private lemma waterhouseOpen_extend_insert (K : Type*) [Infinite K]
    [DecidableEq (Option K)] (F : Finset (Option K)) (a : Option K) (ha : a ∉ F) {x : F → K}
    (hx : x ∈ waterhouseOpen K F) :
    ∃ z ∈ waterhouseOpen K (insert a F),
      ∀ e : F, z ⟨e.1, Finset.mem_insert_of_mem e.2⟩ = x e := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.image x Finset.univ)
  let z : ↥(insert a F) → K := fun b ↦
    if hb : b.1 = a then c else x ⟨b.1, (Finset.mem_insert.1 b.2).resolve_left hb⟩
  refine ⟨z, fun b₁ b₂ hEq ↦ ?_, fun e ↦ ?_⟩
  · by_cases h₁ : b₁.1 = a <;> by_cases h₂ : b₂.1 = a
    · exact Subtype.ext (h₁.trans h₂.symm)
    · have hval : c = x ⟨b₂.1, (Finset.mem_insert.1 b₂.2).resolve_left h₂⟩ := by
        simpa only [z, dite_eq_left_of_eq_true (eq_true h₁),
          dite_eq_right_of_eq_false (eq_false h₂)] using hEq
      exact (hc (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hval.symm⟩)).elim
    · have hval : x ⟨b₁.1, (Finset.mem_insert.1 b₁.2).resolve_left h₁⟩ = c := by
        simpa only [z, dite_eq_right_of_eq_false (eq_false h₁),
          dite_eq_left_of_eq_true (eq_true h₂)] using hEq
      exact (hc (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hval⟩)).elim
    · have hval : x ⟨b₁.1, (Finset.mem_insert.1 b₁.2).resolve_left h₁⟩ =
          x ⟨b₂.1, (Finset.mem_insert.1 b₂.2).resolve_left h₂⟩ := by
        simpa only [z, dite_eq_right_of_eq_false (eq_false h₁),
          dite_eq_right_of_eq_false (eq_false h₂)] using hEq
      exact Subtype.ext (congrArg (Subtype.val : ↥F → Option K) (hx hval))
  · exact dite_eq_right_of_eq_false (eq_false fun h : e.1 = a ↦ ha (h ▸ e.2))

private lemma waterhouseOpen_image_eq (K : Type*) [Ring K] [Infinite K]
    {F₁ F₂ : Finset (Option K)} (h : F₁ ≤ F₂) :
    waterhouseProj K h '' waterhouseOpen K F₂ = waterhouseOpen K F₁ := by
  classical
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ waterhouseProj_mem_open K h hx, fun hy ↦ ?_⟩
  have hex : ∀ D : Finset (Option K), ∃ z ∈ waterhouseOpen K (F₁ ∪ D),
      ∀ e : F₁, z ⟨e.1, Finset.mem_union_left D e.2⟩ = y e := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨fun e ↦ y ⟨e.1, by simpa using e.2⟩, fun a b hab ↦ ?_, fun _ ↦ rfl⟩
      exact Subtype.ext (congrArg (Subtype.val : ↥F₁ → Option K) (hy hab))
    | @insert a D _ ih =>
      obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := ih
      by_cases haF : a ∈ F₁ ∪ D
      · have hEq : F₁ ∪ insert a D = F₁ ∪ D := by
          ext t; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun r ↦ r ▸ Finset.mem_union.1 haF)
            Or.inr), fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
        refine ⟨fun e ↦ z₀ ⟨e.1, hEq ▸ e.2⟩, fun _ _ hab ↦
          Subtype.ext (congrArg (Subtype.val : ↥(F₁ ∪ D) → Option K) (hz₀_mem hab)), hz₀_eq⟩
      · obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := waterhouseOpen_extend_insert K (F₁ ∪ D) a haF hz₀_mem
        have hEq : F₁ ∪ insert a D = insert a (F₁ ∪ D) := Finset.union_insert a F₁ D
        refine ⟨fun e ↦ z₁ ⟨e.1, hEq ▸ e.2⟩, fun _ _ hab ↦
          Subtype.ext (congrArg (Subtype.val : ↥(insert a (F₁ ∪ D)) → Option K) (hz₁_mem hab)),
          fun e ↦ (hz₁_eq ⟨e.1, Finset.mem_union_left D e.2⟩).trans (hz₀_eq e)⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hex (F₂ \ F₁)
  have hEq : F₁ ∪ (F₂ \ F₁) = F₂ := Finset.union_sdiff_of_subset h
  exact ⟨fun e ↦ z ⟨e.1, hEq.symm ▸ e.2⟩, fun _ _ hab ↦
    Subtype.ext (congrArg (Subtype.val : ↥(F₁ ∪ (F₂ \ F₁)) → Option K) (hz_mem hab)),
    funext hz_eq⟩

private lemma isOpen_and_nonempty_waterhouseOpen (K : Type*) [Field K] [Infinite K]
    (F : Finset (Option K)) :
    @IsOpen (F → K) (affineSpaceZariskiTopology K (F → K) (F → K)) (waterhouseOpen K F) ∧
      (waterhouseOpen K F).Nonempty := by
  classical
  constructor
  · rw [affineSpaceZariskiTopology_fun]
    let _ : TopologicalSpace (F → K) := AlgebraicGeometry.affineZariskiTopology K F
    let P : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2)
    have hEq : waterhouseOpen K F =
        ⋂ p ∈ P, basicOpen (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial F K) := by
      ext x
      simp only [waterhouseOpen_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_basicOpen_iff, map_sub, MvPolynomial.eval_X,
        sub_ne_zero, P]
      exact ⟨fun hx p hp hEq ↦ hp (hx hEq), fun hx a b hab ↦ by_contra fun hne ↦ hx (a, b) hne hab⟩
    rw [hEq]
    exact isOpen_biInter_finset fun _ _ ↦ isOpen_basicOpen_zariski _
  · have h0_mem : (fun e : (∅ : Finset (Option K)) ↦
        False.elim (Finset.notMem_empty _ e.2) : (∅ : Finset (Option K)) → K) ∈
        waterhouseProj K (Finset.empty_subset F) '' waterhouseOpen K F := by
      rw [waterhouseOpen_image_eq K (Finset.empty_subset F)]
      exact fun a ↦ False.elim (Finset.notMem_empty _ a.2)
    obtain ⟨z, hz, _⟩ := h0_mem
    exact ⟨z, hz⟩

/-- For every infinite field `K`, Waterhouse's system on `I = Finset (Option K)` and
`J = {F : Finset (Option K) | ∀ x ∈ F, x ≠ none}` satisfies `#I = #J = #K`, with nonempty
Zariski-open subsets `waterhouseOpen K F` and surjective affine restriction maps
`waterhouseProj K h` satisfying `waterhouseProj K h '' waterhouseOpen K F₂ = waterhouseOpen K F₁`,
yet the coherent family `waterhouseCoherentFamily K` on `J` does not extend to any element of the
inverse limit over `I` (in particular, `Topology.DirectedInverseLimit.restrict` to `J` is not
surjective). -/
theorem waterhouse_counterexample_relative_affine_open_limit (K : Type u) [Field K] [Infinite K] :
    (waterhouseSubIndex K).Nonempty ∧
      DirectedOn (· ≤ ·) (waterhouseSubIndex K) ∧
      #(Finset (Option K)) = #K ∧
      #(waterhouseSubIndex K) = #K ∧
      (∀ F : Finset (Option K),
        @IsOpen (F → K) (affineSpaceZariskiTopology K (F → K) (F → K)) (waterhouseOpen K F) ∧
          (waterhouseOpen K F).Nonempty) ∧
      (∀ ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂),
        Function.Surjective (waterhouseProj K h) ∧
          waterhouseProj K h '' waterhouseOpen K F₂ = waterhouseOpen K F₁) ∧
      (¬ ∃ x : Topology.DirectedInverseLimit
        (fun F : Finset (Option K) ↦ ↥(waterhouseOpen K F))
        (fun ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂) (u : ↥(waterhouseOpen K F₂)) ↦
          ⟨waterhouseProj K h u.1, waterhouseProj_mem_open K h u.2⟩),
        Topology.DirectedInverseLimit.restrict
          (f := fun ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂) (u : ↥(waterhouseOpen K F₂)) ↦
            ⟨waterhouseProj K h u.1, waterhouseProj_mem_open K h u.2⟩)
          (waterhouseSubIndex K) x = waterhouseCoherentFamily K) ∧
      ¬ Function.Surjective (Topology.DirectedInverseLimit.restrict
        (f := fun ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂) (x : ↥(waterhouseOpen K F₂)) ↦
          ⟨waterhouseProj K h x.1, waterhouseProj_mem_open K h x.2⟩)
        (waterhouseSubIndex K)) := by
  classical
  have hJne : (waterhouseSubIndex K).Nonempty := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  have hJdir : DirectedOn (· ≤ ·) (waterhouseSubIndex K) := fun F₁ hF₁ F₂ hF₂ ↦
    ⟨F₁ ∪ F₂, fun x hx ↦ (Finset.mem_union.1 hx).elim (hF₁ x) (hF₂ x),
      Finset.subset_union_left, Finset.subset_union_right⟩
  have _ : Infinite (Option K) := Infinite.of_injective Option.some (Option.some_injective K)
  have hI_card : #(Finset (Option K)) = #K := by
    rw [Cardinal.mk_finset_of_infinite (Option K), Cardinal.mk_option,
      Cardinal.add_eq_left (Cardinal.aleph0_le_mk K)
        (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_mk K))]
  have hJ_card : #(waterhouseSubIndex K) = #K := by
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq hI_card) ?_
    let f : K → waterhouseSubIndex K := fun k ↦
      ⟨{some k}, fun x hx ↦ Finset.mem_singleton.1 hx ▸ Option.some_ne_none k⟩
    have hf : Function.Injective f := fun a b hab ↦
      Option.some_injective K (Finset.singleton_injective (congrArg Subtype.val hab))
    exact Cardinal.mk_le_of_injective hf
  have hp_surj_U : ∀ ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂),
      Function.Surjective (waterhouseProj K h) ∧
        waterhouseProj K h '' waterhouseOpen K F₂ = waterhouseOpen K F₁ := by
    intro F₁ F₂ h
    refine ⟨fun y ↦ ⟨fun e ↦ if he : e.1 ∈ F₁ then y ⟨e.1, he⟩ else 0, ?_⟩,
      waterhouseOpen_image_eq K h⟩
    ext e
    simp [waterhouseProj_apply, e.2]
  have hno_ext : ¬ ∃ x : Topology.DirectedInverseLimit
      (fun F : Finset (Option K) ↦ ↥(waterhouseOpen K F))
      (fun ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂) (u : ↥(waterhouseOpen K F₂)) ↦
        ⟨waterhouseProj K h u.1, waterhouseProj_mem_open K h u.2⟩),
      Topology.DirectedInverseLimit.restrict
        (f := fun ⦃F₁ F₂ : Finset (Option K)⦄ (h : F₁ ≤ F₂) (u : ↥(waterhouseOpen K F₂)) ↦
          ⟨waterhouseProj K h u.1, waterhouseProj_mem_open K h u.2⟩)
        (waterhouseSubIndex K) x = waterhouseCoherentFamily K := by
    rintro ⟨x, hx⟩
    let F0 : Finset (Option K) := {none}
    let c : K := (x F0).1 ⟨none, Finset.mem_singleton_self none⟩
    let F1 : Finset (Option K) := {none, some c}
    let Fc : Finset (Option K) := {some c}
    have hFc_J : Fc ∈ waterhouseSubIndex K :=
      fun z hz ↦ Finset.mem_singleton.1 hz ▸ Option.some_ne_none c
    have hF0_le : F0 ≤ F1 := fun z hz ↦ Finset.mem_singleton.1 hz ▸ Finset.mem_insert_self _ _
    have hFc_le : Fc ≤ F1 := fun z hz ↦
      Finset.mem_singleton.1 hz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hnone_eq : (x F1).1 ⟨none, Finset.mem_insert_self _ _⟩ = c := by
      have hcomp := congrArg
        (fun u : ↥(waterhouseOpen K F0) ↦ u.1 ⟨none, Finset.mem_singleton_self _⟩)
        (x.bond hF0_le)
      simpa [waterhouseProj_apply, c] using hcomp
    have hsome_eq :
        (x F1).1 ⟨some c, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ = c := by
      have hcomp := congrArg
        (fun u : ↥(waterhouseOpen K Fc) ↦ u.1 ⟨some c, Finset.mem_singleton_self _⟩)
        (x.bond hFc_le)
      have hres := congrArg
        (fun u : ↥(waterhouseOpen K Fc) ↦ u.1 ⟨some c, Finset.mem_singleton_self _⟩)
        (congrArg (fun f ↦ f ⟨Fc, hFc_J⟩) hx)
      have hval :
          (waterhouseCoherentFamily K ⟨Fc, hFc_J⟩).1 ⟨some c, Finset.mem_singleton_self _⟩ = c :=
        rfl
      simpa [waterhouseProj_apply, hval] using hcomp.trans hres
    have hinj := (x F1).2 (hnone_eq.trans hsome_eq.symm)
    exact Option.some_ne_none c (congrArg Subtype.val hinj).symm
  exact ⟨hJne, hJdir, hI_card, hJ_card, isOpen_and_nonempty_waterhouseOpen K, hp_surj_U,
    hno_ext, fun hsurj ↦ hno_ext (hsurj (waterhouseCoherentFamily K))⟩

end WaterhouseCounterexample

end Papers.arxiv_2610_22247
