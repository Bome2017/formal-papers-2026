module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.Finset.Basic

/-!
# Binary Affine Direction Planes ($\mathrm{AG}(5, 2)$)

This module formalizes the first part of Section 5 of Alderson (`arXiv:2607.22297v1`), under
standard Lean axioms:

1. Characteristic-two direction-set helpers over `ZMod 2`: identification of nonzero vectors with
   projective points (`mk_eq_mk_iff_zmod_two`), affine direction-set characterization
   (`mem_affineDirectionSet_zmod_two_iff`, `mk_mem_affineDirectionSet_zmod_two_iff`), translation
   invariance (`affineDirectionSet_image_add_zmod_two`), and cross-difference direction sets
   `crossDiffDirSet B E`.
2. Seven-point direction-plane lemma (`exists_plane_subset_affineDirectionSet_fin_five_zmod_two`,
   `lem:seven`): every $7$-element subset of `Fin 5 → ZMod 2` determines all seven points of some
   projective plane in $\mathrm{PG}(4, 2)$.
3. Asymmetric $(B, E)$ direction-plane lemma
   (`exists_plane_subset_crossDiffDirSet_fin_five_zmod_two`, `lem:BC`): if
   `B ⊆ E ⊆ Fin 5 → ZMod 2` satisfy `B.ncard + E.ncard = 16` and `6 ≤ B.ncard ≤ 8`, then
   `crossDiffDirSet B E` contains a projective plane of $\mathrm{PG}(4, 2)$.

## Main declarations

* `zmod_two_eq_zero_or_one`, `mk_eq_mk_iff_zmod_two`
* `mem_affineDirectionSet_zmod_two_iff`, `mk_mem_affineDirectionSet_zmod_two_iff`,
  `affineDirectionSet_image_add_zmod_two`
* `crossDiffDirSet`, `crossDiffDirSet_def`, `mem_crossDiffDirSet_iff`,
  `mk_mem_crossDiffDirSet_iff`, `affineDirectionSet_subset_crossDiffDirSet`,
  `affineDirectionSet_insert_subset_crossDiffDirSet`
* `exists_plane_of_four_sum`
* `exists_plane_subset_affineDirectionSet_fin_five_zmod_two`
* `exists_plane_subset_crossDiffDirSet_fin_five_zmod_two`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:43}` setup: `mk_eq_mk_iff_zmod_two`, `mem_affineDirectionSet_zmod_two_iff`,
  `affineDirectionSet_image_add_zmod_two`, `crossDiffDirSet`.
* Lemma `\label{lem:seven}`: `exists_plane_of_four_sum`,
  `exists_plane_subset_affineDirectionSet_fin_five_zmod_two`.
* Lemma `\label{lem:BC}`: `exists_plane_subset_crossDiffDirSet_fin_five_zmod_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization symmDiff

/-! ### 1. Characteristic-Two Direction-Set Helpers -/

section ZModTwoHelpers

/-- Every scalar in `ZMod 2` equals `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every unit in `(ZMod 2)ˣ` has underlying scalar `1`. -/
theorem units_zmod_two_eq_one (c : (ZMod 2)ˣ) : (c : ZMod 2) = 1 :=
  (zmod_two_eq_zero_or_one (c : ZMod 2)).resolve_left c.ne_zero

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma add_self_zmod_two (v : V) : v + v = 0 :=
  TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) v

private lemma neg_eq_self_zmod_two (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_right (add_self_zmod_two v)

/-- Subtraction coincides with addition in any `ZMod 2`-module. -/
private lemma sub_eq_add_zmod_two (u v : V) : u - v = u + v := by
  rw [sub_eq_add_neg, neg_eq_self_zmod_two]

private lemma add_eq_zero_iff_eq_zmod_two {u v : V} : u + v = 0 ↔ u = v :=
  TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)

/-- Two vectors in a `ZMod 2`-module have nonzero sum if and only if they are distinct. -/
theorem add_ne_zero_iff_ne_zmod_two {u v : V} : u + v ≠ 0 ↔ u ≠ v :=
  add_eq_zero_iff_eq_zmod_two.not

/-- Distinct vectors in a `ZMod 2`-module have nonzero sum. -/
theorem add_ne_zero_zmod_two {u v : V} (h : u ≠ v) : u + v ≠ 0 :=
  add_ne_zero_iff_ne_zmod_two.mpr h

/-- Over `ZMod 2`, two nonzero vectors represent the same projective point if and only if they
are equal. -/
theorem mk_eq_mk_iff_zmod_two {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) w hw ↔ v = w := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by simpa using h.symm⟩⟩
  rw [Units.smul_def, units_zmod_two_eq_one c, one_smul] at hc
  exact hc.symm

/-- Characterization of `Projectivization.affineDirectionSet (ZMod 2) S` in terms of sums of
distinct elements of `S`. -/
theorem mem_affineDirectionSet_zmod_two_iff {S : Set V} {P : ℙ (ZMod 2) V} :
    P ∈ Projectivization.affineDirectionSet (ZMod 2) S ↔
      ∃ u ∈ S, ∃ v ∈ S, ∃ h : u ≠ v,
        Projectivization.mk (ZMod 2) (u + v) (add_ne_zero_zmod_two h) = P := by
  rw [Projectivization.mem_affineDirectionSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    have hne : u ≠ v := by rwa [sub_eq_add_zmod_two, add_ne_zero_iff_ne_zmod_two] at huv
    exact ⟨u, hu, v, hv, hne, by congr 1; exact (sub_eq_add_zmod_two u v).symm⟩
  · rintro ⟨u, hu, v, hv, hne, rfl⟩
    have huv : u - v ≠ 0 := by rwa [sub_eq_add_zmod_two, add_ne_zero_iff_ne_zmod_two]
    exact ⟨u, hu, v, hv, huv, by congr 1; exact sub_eq_add_zmod_two u v⟩

/-- Over `ZMod 2`, `[w]` lies in `affineDirectionSet (ZMod 2) S` if and only if `w = u + v` for
some `u, v ∈ S`. -/
theorem mk_mem_affineDirectionSet_zmod_two_iff {S : Set V} {w : V} (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) w hw ∈ Projectivization.affineDirectionSet (ZMod 2) S ↔
      ∃ u ∈ S, ∃ v ∈ S, u + v = w := by
  rw [mem_affineDirectionSet_zmod_two_iff]
  constructor
  · rintro ⟨u, hu, v, hv, _, hmk⟩
    exact ⟨u, hu, v, hv, (mk_eq_mk_iff_zmod_two _ hw).mp hmk⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    have huv : u ≠ v := add_ne_zero_iff_ne_zmod_two.mp hw
    exact ⟨u, hu, v, hv, huv, rfl⟩

/-- Translation invariance of `Projectivization.affineDirectionSet` over `ZMod 2`. -/
theorem affineDirectionSet_image_add_zmod_two (v₀ : V) (S : Set V) :
    Projectivization.affineDirectionSet (ZMod 2) ((fun x ↦ v₀ + x) '' S) =
      Projectivization.affineDirectionSet (ZMod 2) S :=
  Projectivization.affineDirectionSet_image_add_left v₀ S

/-- The cross-difference direction set $D(B, E) = \{[\beta + \gamma] : \beta \in B,
\gamma \in E, \beta \neq \gamma\}$ in $\mathbb{P}_{\mathbb{F}_2}(V)$. -/
def crossDiffDirSet (B E : Set V) : Set (ℙ (ZMod 2) V) :=
  {P | ∃ β ∈ B, ∃ γ ∈ E, ∃ h : β + γ ≠ 0, Projectivization.mk (ZMod 2) (β + γ) h = P}

/-- Definitional unfolding of `crossDiffDirSet`. -/
theorem crossDiffDirSet_def (B E : Set V) :
    crossDiffDirSet B E =
      {P | ∃ β ∈ B, ∃ γ ∈ E, ∃ h : β + γ ≠ 0, Projectivization.mk (ZMod 2) (β + γ) h = P} := by
  rfl

/-- Membership criterion for `crossDiffDirSet`. -/
@[simp, grind =]
theorem mem_crossDiffDirSet_iff {B E : Set V} {P : ℙ (ZMod 2) V} :
    P ∈ crossDiffDirSet B E ↔
      ∃ β ∈ B, ∃ γ ∈ E, ∃ h : β + γ ≠ 0, Projectivization.mk (ZMod 2) (β + γ) h = P := by
  rfl

/-- Homogeneous-representative membership criterion for `crossDiffDirSet`. -/
theorem mk_mem_crossDiffDirSet_iff {B E : Set V} {w : V} (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) w hw ∈ crossDiffDirSet B E ↔
      ∃ β ∈ B, ∃ γ ∈ E, β + γ = w := by
  rw [mem_crossDiffDirSet_iff]
  constructor
  · rintro ⟨β, hβ, γ, hγ, _, hmk⟩
    exact ⟨β, hβ, γ, hγ, (mk_eq_mk_iff_zmod_two _ hw).mp hmk⟩
  · rintro ⟨β, hβ, γ, hγ, rfl⟩
    exact ⟨β, hβ, γ, hγ, hw, rfl⟩

/-- Introduction rule for `crossDiffDirSet` from distinct elements `β ∈ B` and `γ ∈ E`. -/
theorem mk_add_mem_crossDiffDirSet {B E : Set V} {β γ : V}
    (hβ : β ∈ B) (hγ : γ ∈ E) (hne : β ≠ γ) :
    Projectivization.mk (ZMod 2) (β + γ) (add_ne_zero_zmod_two hne) ∈ crossDiffDirSet B E :=
  ⟨β, hβ, γ, hγ, add_ne_zero_zmod_two hne, rfl⟩

/-- If `S ⊆ B` and `S ⊆ E`, then `affineDirectionSet (ZMod 2) S ⊆ crossDiffDirSet B E`. -/
theorem affineDirectionSet_subset_crossDiffDirSet {S B E : Set V} (hSB : S ⊆ B) (hSE : S ⊆ E) :
    Projectivization.affineDirectionSet (ZMod 2) S ⊆ crossDiffDirSet B E := by
  intro P hP
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_affineDirectionSet_zmod_two_iff.mp hP
  exact mk_add_mem_crossDiffDirSet (hSB hu) (hSE hv) huv

/-- If `B ⊆ E` and `γ ∈ E`, then
`affineDirectionSet (ZMod 2) (insert γ B) ⊆ crossDiffDirSet B E`. -/
theorem affineDirectionSet_insert_subset_crossDiffDirSet {B E : Set V} {γ : V}
    (hBE : B ⊆ E) (hγ : γ ∈ E) :
    Projectivization.affineDirectionSet (ZMod 2) (insert γ B) ⊆ crossDiffDirSet B E := by
  intro P hP
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_affineDirectionSet_zmod_two_iff.mp hP
  rcases Set.mem_insert_iff.mp hu with rfl | huB <;>
    rcases Set.mem_insert_iff.mp hv with rfl | hvB
  · exact absurd rfl huv
  · have hsum : v + u = u + v := add_comm v u
    have hvu : v ≠ u := huv.symm
    have hmk : Projectivization.mk (ZMod 2) (v + u) (add_ne_zero_zmod_two hvu) =
        Projectivization.mk (ZMod 2) (u + v) (add_ne_zero_zmod_two huv) :=
      (mk_eq_mk_iff_zmod_two _ _).mpr hsum
    exact hmk ▸ mk_add_mem_crossDiffDirSet hvB hγ hvu
  · exact mk_add_mem_crossDiffDirSet huB hγ huv
  · exact mk_add_mem_crossDiffDirSet huB (hBE hvB) huv

end ZModTwoHelpers

/-! ### 2. Lemma `lem:seven`: Direction Planes from Seven Points in $\mathrm{AG}(5, 2)$ -/

section SevenPointsLemma

/-- Key observation `(*)` for `lem:seven`: if `a, b, c, e ∈ S` are pairwise distinct,
`a + b + c + e ≠ 0`, and `[a + b + c + e] ∈ affineDirectionSet (ZMod 2) S`, then the projective
plane spanned by `a + b`, `a + c`, and `a + e` lies inside `affineDirectionSet (ZMod 2) S`. -/
theorem exists_plane_of_four_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} {a b c e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hne : a + b + c + e ≠ 0)
    (hdir : Projectivization.mk (ZMod 2) (a + b + c + e) hne ∈
      Projectivization.affineDirectionSet (ZMod 2) S) :
    ∃ π : Projectivization.Subspace (ZMod 2) V,
      Module.finrank (ZMod 2) π.submodule = 3 ∧
      (π : Set (ℙ (ZMod 2) V)) ⊆ Projectivization.affineDirectionSet (ZMod 2) S := by
  let d₁ : V := a + b
  let d₂ : V := a + c
  let d₃ : V := a + e
  have haa : a + a = 0 := add_self_zmod_two a
  have hd12 : d₁ + d₂ = b + c := by
    calc d₁ + d₂ = (a + a) + (b + c) := by dsimp [d₁, d₂]; abel
    _ = b + c := by rw [haa, zero_add]
  have hd13 : d₁ + d₃ = b + e := by
    calc d₁ + d₃ = (a + a) + (b + e) := by dsimp [d₁, d₃]; abel
    _ = b + e := by rw [haa, zero_add]
  have hd23 : d₂ + d₃ = c + e := by
    calc d₂ + d₃ = (a + a) + (c + e) := by dsimp [d₂, d₃]; abel
    _ = c + e := by rw [haa, zero_add]
  have hd123 : d₁ + d₂ + d₃ = a + b + c + e := by
    calc d₁ + d₂ + d₃ = (a + a) + (a + b + c + e) := by dsimp [d₁, d₂, d₃]; abel
    _ = a + b + c + e := by rw [haa, zero_add]
  have hli : LinearIndependent (ZMod 2) ![d₁, d₂, d₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • d₁ + g 1 • d₂ + g 2 • d₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    rcases zmod_two_eq_zero_or_one (g 0) with hg0 | hg0 <;>
      rcases zmod_two_eq_zero_or_one (g 1) with hg1 | hg1 <;>
      rcases zmod_two_eq_zero_or_one (g 2) with hg2 | hg2
    · fin_cases i <;> simp [hg0, hg1, hg2]
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, zero_add] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hae)
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, zero_add, add_zero] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hac)
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, zero_add] at hsum
      rw [hd23] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hce)
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, add_zero] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hab)
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, add_zero] at hsum
      rw [hd13] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hbe)
    · simp only [hg0, hg1, hg2, zero_smul, one_smul, add_zero] at hsum
      rw [hd12] at hsum
      exact absurd hsum (add_ne_zero_zmod_two hbc)
    · simp only [hg0, hg1, hg2, one_smul] at hsum
      rw [hd123] at hsum
      exact absurd hsum hne
  let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range ![d₁, d₂, d₃])
  have hdimW : Module.finrank (ZMod 2) W = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W.projectivization, by rwa [Projectivization.Subspace.submodule.apply_symm_apply], ?_⟩
  intro P hP
  induction P using Projectivization.ind with | h w hw =>
  have hwW : w ∈ Submodule.span (ZMod 2) (Set.range ![d₁, d₂, d₃]) :=
    (Submodule.mk_mem_projectivization_iff W hw).mp hP
  rw [Submodule.mem_span_range_iff_exists_fun] at hwW
  obtain ⟨c', hc'⟩ := hwW
  have hweq : c' 0 • d₁ + c' 1 • d₂ + c' 2 • d₃ = w := by
    simpa [Fin.sum_univ_three, add_assoc] using hc'
  rcases zmod_two_eq_zero_or_one (c' 0) with hc0 | hc0 <;>
    rcases zmod_two_eq_zero_or_one (c' 1) with hc1 | hc1 <;>
    rcases zmod_two_eq_zero_or_one (c' 2) with hc2 | hc2
  · simp only [hc0, hc1, hc2, zero_smul, zero_add] at hweq
    exact absurd hweq.symm hw
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨a, ha, e, he, hweq⟩
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add, add_zero] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨a, ha, c, hc, hweq⟩
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hweq
    rw [hd23] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨c, hc, e, he, hweq⟩
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨a, ha, b, hb, hweq⟩
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hweq
    rw [hd13] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨b, hb, e, he, hweq⟩
  · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hweq
    rw [hd12] at hweq
    exact (mk_mem_affineDirectionSet_zmod_two_iff hw).mpr ⟨b, hb, c, hc, hweq⟩
  · simp only [hc0, hc1, hc2, one_smul] at hweq
    rw [hd123] at hweq
    have hmk : Projectivization.mk (ZMod 2) w hw =
        Projectivization.mk (ZMod 2) (a + b + c + e) hne :=
      (mk_eq_mk_iff_zmod_two hw hne).mpr hweq.symm
    exact hmk ▸ hdir

private lemma sum_symmDiff_eq_add_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (A B : Finset V) :
    (∑ x ∈ (A ∆ B), x) = (∑ x ∈ A, x) + ∑ x ∈ B, x := by
  have hA : (∑ x ∈ A, x) = (∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x := by
    have h := Finset.sum_sdiff (f := fun x ↦ x) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hB : (∑ x ∈ B, x) = (∑ x ∈ B \ A, x) + ∑ x ∈ A ∩ B, x := by
    have h := Finset.sum_sdiff (f := fun x ↦ x) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    rw [Finset.sdiff_inter_self_right] at h
    exact h.symm
  have hsymm : (∑ x ∈ (A ∆ B), x) = (∑ x ∈ A \ B, x) + ∑ x ∈ B \ A, x := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  calc (∑ x ∈ (A ∆ B), x)
      = (∑ x ∈ A \ B, x) + ∑ x ∈ B \ A, x := hsymm
    _ = ((∑ x ∈ A \ B, x) + ∑ x ∈ B \ A, x) +
          ((∑ x ∈ A ∩ B, x) + ∑ x ∈ A ∩ B, x) := by rw [add_self_zmod_two, add_zero]
    _ = ((∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x) +
          ((∑ x ∈ B \ A, x) + ∑ x ∈ A ∩ B, x) := by abel
    _ = (∑ x ∈ A, x) + ∑ x ∈ B, x := by rw [← hA, ← hB]

private lemma sum_card_eq_four {V : Type*} [AddCommGroup V] (A : Finset V) (hA : A.card = 4) :
    ∃ a b c e, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ e ∈ A ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      ∑ u ∈ A, u = a + b + c + e := by
  let g : Fin 4 ≃ A := (Finset.equivFinOfCardEq hA).symm
  refine ⟨(g 0 : V), (g 1 : V), (g 2 : V), (g 3 : V),
    (g 0).2, (g 1).2, (g 2).2, (g 3).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · exact fun h ↦ absurd (g.injective (Subtype.ext h)) (by decide)
  · rw [← Finset.sum_attach A (fun u ↦ u)]
    have hsum : (∑ u ∈ A.attach, (u : V)) = ∑ i : Fin 4, (g i : V) :=
      (Fintype.sum_equiv g (fun i ↦ (g i : V)) (fun u ↦ (u : V)) (fun _ ↦ rfl)).symm
    rw [hsum, Fin.sum_univ_four]

private lemma finset_four_sidon_inj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Sfin : Finset V} (hSidon : ∀ C ∈ Sfin.powersetCard 4, ∑ u ∈ C, u ≠ 0) :
    Set.InjOn (fun p : Finset V ↦ ∑ u ∈ p, u) (Sfin.powersetCard 2 : Set (Finset V)) := by
  classical
  intro p hp q hq hpq
  dsimp only at hpq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hp hq
  have hsum0 : ∑ u ∈ (p ∆ q), u = 0 := by
    rw [sum_symmDiff_eq_add_zmod_two, hpq, add_self_zmod_two]
  have hcard : (p ∆ q).card + 2 * (p ∩ q).card = 4 := by
    have h := Finset.card_symmDiff_add_two_mul_card_inter p q
    omega
  have hinter_le : (p ∩ q).card ≤ 2 := by
    calc (p ∩ q).card ≤ p.card := Finset.card_le_card Finset.inter_subset_left
    _ = 2 := hp.2
  by_cases h2 : (p ∩ q).card = 2
  · have hs0 : (p ∆ q).card = 0 := by omega
    exact Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp hs0)
  · have h10 : (p ∩ q).card = 1 ∨ (p ∩ q).card = 0 := by omega
    rcases h10 with h1 | h0
    · have hs2 : (p ∆ q).card = 2 := by omega
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hs2
      rw [heq, Finset.sum_pair hxy] at hsum0
      exact absurd hsum0 (add_ne_zero_zmod_two hxy)
    · have hs4 : (p ∆ q).card = 4 := by omega
      have hsub : p ∆ q ⊆ Sfin := by
        intro x hx
        rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · exact hp.1 hx1
        · exact hq.1 hx2
      exact absurd hsum0 (hSidon (p ∆ q) (Finset.mem_powersetCard.mpr ⟨hsub, hs4⟩))

private lemma finset_four_fiber_card_le_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] {Sfin : Finset V} (hS7 : Sfin.card = 7)
    (hSidon : ∀ C ∈ Sfin.powersetCard 4, ∑ u ∈ C, u ≠ 0) (b : V) :
    ((Sfin.powersetCard 4).filter fun A ↦ ∑ u ∈ A, u = b).card ≤ 2 := by
  set F := (Sfin.powersetCard 4).filter fun A ↦ ∑ u ∈ A, u = b
  by_cases hF : F.Nonempty
  · obtain ⟨A, hAF⟩ := hF
    have hA_mem : A ∈ Sfin.powersetCard 4 := (Finset.mem_filter.mp hAF).1
    have hAb : ∑ u ∈ A, u = b := (Finset.mem_filter.mp hAF).2
    obtain ⟨hAS, hA4⟩ := Finset.mem_powersetCard.mp hA_mem
    let w₀ : V := ∑ u ∈ Sfin, u
    have hsub : F ⊆ {A, insert w₀ (Sfin \ A)} := by
      intro B hBF
      by_cases hBA : B = A
      · simp [hBA]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        obtain ⟨hBS_mem, hBb⟩ := Finset.mem_filter.mp hBF
        obtain ⟨hBS, hB4⟩ := Finset.mem_powersetCard.mp hBS_mem
        have hsum0 : ∑ u ∈ (A ∆ B), u = 0 := by
          rw [sum_symmDiff_eq_add_zmod_two, hAb, hBb, add_self_zmod_two]
        have hcard_symm : (A ∆ B).card + 2 * (A ∩ B).card = 8 := by
          have h := Finset.card_symmDiff_add_two_mul_card_inter A B
          omega
        have hpos_symm : 0 < (A ∆ B).card :=
          Finset.card_pos.mpr (Finset.symmDiff_nonempty.mpr (Ne.symm hBA))
        have hunion_sub : A ∪ B ⊆ Sfin := Finset.union_subset hAS hBS
        have hunion_le : (A ∪ B).card ≤ 7 := by
          simpa [hS7] using Finset.card_le_card hunion_sub
        have hunion_inter : (A ∪ B).card + (A ∩ B).card = 8 := by
          have h := Finset.card_union_add_card_inter A B
          omega
        have hinter_ge : 1 ≤ (A ∩ B).card := by omega
        have hinter_lt : (A ∩ B).card < 4 := by omega
        have h23 : (A ∩ B).card ≠ 3 ∧ (A ∩ B).card ≠ 2 := by
          constructor
          · intro h3
            have hs2 : (A ∆ B).card = 2 := by omega
            obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hs2
            rw [heq, Finset.sum_pair hxy] at hsum0
            exact absurd hsum0 (add_ne_zero_zmod_two hxy)
          · intro h2
            have hs4 : (A ∆ B).card = 4 := by omega
            have hsymm_sub : A ∆ B ⊆ Sfin := by
              intro x hx
              rcases Finset.mem_symmDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
              · exact hAS hxA
              · exact hBS hxB
            exact absurd hsum0 (hSidon (A ∆ B) (Finset.mem_powersetCard.mpr ⟨hsymm_sub, hs4⟩))
        have hinter1 : (A ∩ B).card = 1 := by omega
        have hunion7 : (A ∪ B).card = 7 := by omega
        have hunion_eq : A ∪ B = Sfin :=
          Finset.eq_of_subset_of_card_le hunion_sub (by omega)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hinter1
        have hdisj : Disjoint (A ∆ B) (A ∩ B) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx1 hx2
          tauto
        have hsplit : (A ∆ B) ∪ (A ∩ B) = Sfin := by
          rw [← hunion_eq]
          ext x
          simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
          tauto
        have hw_eq : w₀ = w := by
          dsimp [w₀]
          rw [← hsplit, Finset.sum_union hdisj, hsum0, zero_add, hw, Finset.sum_singleton]
        rw [hw_eq]
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · intro hxB
          by_cases hxA : x ∈ A
          · left
            have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
            rwa [hw, Finset.mem_singleton] at hxAB
          · right
            exact ⟨hBS hxB, hxA⟩
        · rintro (hxw | ⟨hxS, hxA⟩)
          · have hwAB : w ∈ A ∩ B := hw ▸ Finset.mem_singleton_self w
            rw [hxw]
            exact (Finset.mem_inter.mp hwAB).2
          · have hxU : x ∈ A ∪ B := hunion_eq ▸ hxS
            exact (Finset.mem_union.mp hxU).resolve_left hxA
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    omega

/-- **Lemma `lem:seven`**: every $7$-element subset `S ⊆ Fin 5 → ZMod 2` determines all seven
points of some projective plane in $\mathrm{PG}(4, 2)$. -/
theorem exists_plane_subset_affineDirectionSet_fin_five_zmod_two
    {S : Set (Fin 5 → ZMod 2)} (hS : S.ncard = 7) :
    ∃ π : Projectivization.Subspace (ZMod 2) (Fin 5 → ZMod 2),
      Module.finrank (ZMod 2) π.submodule = 3 ∧
      (π : Set (ℙ (ZMod 2) (Fin 5 → ZMod 2))) ⊆
        Projectivization.affineDirectionSet (ZMod 2) S := by
  classical
  let V5 := Fin 5 → ZMod 2
  let Sfin : Finset V5 := S.toFinset
  have hSfin_mem : ∀ x, x ∈ Sfin ↔ x ∈ S := fun x ↦ Set.mem_toFinset
  have hSfin7 : Sfin.card = 7 := by
    rw [← hS]
    dsimp only [Sfin]
    convert (Set.ncard_eq_toFinset_card' S).symm
  by_cases hNonSidon : ∃ A ∈ Sfin.powersetCard 4, ∑ u ∈ A, u = 0
  · obtain ⟨A, hA_mem, hAsum⟩ := hNonSidon
    obtain ⟨hAS, hA4⟩ := Finset.mem_powersetCard.mp hA_mem
    obtain ⟨a, b, c, e, haA, hbA, hcA, heA, hab, hac, hae, hbc, hbe, hce, hsum⟩ :=
      sum_card_eq_four A hA4
    have he_eq : e = a + b + c := by
      have h0 : (a + b + c) + e = 0 := by
        calc (a + b + c) + e = a + b + c + e := rfl
        _ = ∑ u ∈ A, u := hsum.symm
        _ = 0 := hAsum
      exact (add_eq_zero_iff_eq_zmod_two.mp h0).symm
    have hsdiff_ne : (Sfin \ A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAS, hSfin7, hA4]
      omega
    obtain ⟨t, ht⟩ := hsdiff_ne
    obtain ⟨htS, htA⟩ := Finset.mem_sdiff.mp ht
    have hat : a ≠ t := fun h ↦ htA (h ▸ haA)
    have hbt : b ≠ t := fun h ↦ htA (h ▸ hbA)
    have hct : c ≠ t := fun h ↦ htA (h ▸ hcA)
    have het : e ≠ t := fun h ↦ htA (h ▸ heA)
    have hsum_t : a + b + c + t = e + t := by rw [he_eq]
    have hne : a + b + c + t ≠ 0 := by rw [hsum_t]; exact add_ne_zero_zmod_two het
    have hdir : Projectivization.mk (ZMod 2) (a + b + c + t) hne ∈
        Projectivization.affineDirectionSet (ZMod 2) S :=
      (mk_mem_affineDirectionSet_zmod_two_iff hne).mpr
        ⟨e, (hSfin_mem e).mp (hAS heA), t, (hSfin_mem t).mp htS, hsum_t.symm⟩
    exact exists_plane_of_four_sum
      ((hSfin_mem a).mp (hAS haA)) ((hSfin_mem b).mp (hAS hbA))
      ((hSfin_mem c).mp (hAS hcA)) ((hSfin_mem t).mp htS)
      hab hac hat hbc hbt hct hne hdir
  · push Not at hNonSidon
    let P2 := Sfin.powersetCard 2
    let P4 := Sfin.powersetCard 4
    let σ : Finset V5 → V5 := fun A ↦ ∑ u ∈ A, u
    let dirVecs := P2.image σ
    let img4 := P4.image σ
    let nonzeroVecs : Finset V5 := Finset.univ.erase 0
    have hP2_card : P2.card = 21 := by
      rw [Finset.card_powersetCard, hSfin7]
      decide
    have hP4_card : P4.card = 35 := by
      rw [Finset.card_powersetCard, hSfin7]
      decide
    have hdir_card : dirVecs.card = 21 := by
      rw [Finset.card_image_of_injOn (finset_four_sidon_inj hNonSidon), hP2_card]
    have himg4_le : P4.card ≤ 2 * img4.card :=
      Finset.card_le_mul_card_image P4 2 fun b _ ↦
        finset_four_fiber_card_le_two hSfin7 hNonSidon b
    have himg4_card : 18 ≤ img4.card := by omega
    have hnonzero_card : nonzeroVecs.card = 31 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      norm_num
    have hdir_sub : dirVecs ⊆ nonzeroVecs := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      obtain ⟨hpS, hp2⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp2
      dsimp only [σ]
      rw [Finset.sum_pair hxy]
      exact add_ne_zero_zmod_two hxy
    have himg4_sub : img4 ⊆ nonzeroVecs := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨A, hA, rfl⟩ := hv
      exact Finset.mem_erase.mpr ⟨hNonSidon A hA, Finset.mem_univ _⟩
    have hnot_disj : ¬ Disjoint dirVecs img4 := by
      intro hdisj
      have hcard_union : (dirVecs ∪ img4).card = dirVecs.card + img4.card :=
        Finset.card_union_of_disjoint hdisj
      have hle_union : (dirVecs ∪ img4).card ≤ nonzeroVecs.card :=
        Finset.card_le_card (Finset.union_subset hdir_sub himg4_sub)
      omega
    obtain ⟨v, hv_dir, hv_img⟩ := Finset.not_disjoint_iff.mp hnot_disj
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp (himg4_sub hv_img)).1
    obtain ⟨A, hA_mem, hAv⟩ := Finset.mem_image.mp hv_img
    obtain ⟨hAS, hA4⟩ := Finset.mem_powersetCard.mp hA_mem
    obtain ⟨a, b, c, e, haA, hbA, hcA, heA, hab, hac, hae, hbc, hbe, hce, hsum⟩ :=
      sum_card_eq_four A hA4
    have hsum_v : a + b + c + e = v := hsum.symm.trans hAv
    have hne : a + b + c + e ≠ 0 := hsum_v.symm ▸ hv0
    obtain ⟨p, hp_mem, hpv⟩ := Finset.mem_image.mp hv_dir
    obtain ⟨hpS, hp2⟩ := Finset.mem_powersetCard.mp hp_mem
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp2
    have hxy_v : x + y = a + b + c + e := by
      have h1 : x + y = v := by simpa [σ, Finset.sum_pair hxy] using hpv
      exact h1.trans hsum_v.symm
    have hdir : Projectivization.mk (ZMod 2) (a + b + c + e) hne ∈
        Projectivization.affineDirectionSet (ZMod 2) S :=
      (mk_mem_affineDirectionSet_zmod_two_iff hne).mpr
        ⟨x, (hSfin_mem x).mp (hpS (Finset.mem_insert_self x {y})),
          y, (hSfin_mem y).mp (hpS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))),
          hxy_v⟩
    exact exists_plane_of_four_sum
      ((hSfin_mem a).mp (hAS haA)) ((hSfin_mem b).mp (hAS hbA))
      ((hSfin_mem c).mp (hAS hcA)) ((hSfin_mem e).mp (hAS heA))
      hab hac hae hbc hbe hce hne hdir

end SevenPointsLemma

/-! ### 3. Lemma `lem:BC`: Cross-Difference Direction Planes -/

section BCLemma

/-- **Lemma `lem:BC`**: if `B ⊆ E ⊆ Fin 5 → ZMod 2` satisfy `B.ncard + E.ncard = 16`,
`6 ≤ B.ncard`, and `B.ncard ≤ 8`, then `crossDiffDirSet B E` contains all seven points of some
projective plane in $\mathrm{PG}(4, 2)$. -/
theorem exists_plane_subset_crossDiffDirSet_fin_five_zmod_two
    {B E : Set (Fin 5 → ZMod 2)} (hBE : B ⊆ E) (hsum : B.ncard + E.ncard = 16)
    (hB6 : 6 ≤ B.ncard) (hB8 : B.ncard ≤ 8) :
    ∃ π : Projectivization.Subspace (ZMod 2) (Fin 5 → ZMod 2),
      Module.finrank (ZMod 2) π.submodule = 3 ∧
      (π : Set (ℙ (ZMod 2) (Fin 5 → ZMod 2))) ⊆ crossDiffDirSet B E := by
  by_cases hB7 : 7 ≤ B.ncard
  · obtain ⟨S, hSB, hS7⟩ := Set.exists_subset_card_eq hB7
    obtain ⟨π, hdim, hsub⟩ := exists_plane_subset_affineDirectionSet_fin_five_zmod_two hS7
    exact ⟨π, hdim, hsub.trans (affineDirectionSet_subset_crossDiffDirSet hSB (hSB.trans hBE))⟩
  · have hB_eq : B.ncard = 6 := by omega
    have hE_eq : E.ncard = 10 := by omega
    have hsdiff : (E \ B).ncard = 4 := by
      rw [Set.ncard_sdiff hBE (Set.toFinite B), hE_eq, hB_eq]
    have hne : (E \ B).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨γ, hγE, hγB⟩ := hne
    have hS7 : (insert γ B).ncard = 7 := by
      rw [Set.ncard_insert_of_notMem hγB (Set.toFinite B), hB_eq]
    obtain ⟨π, hdim, hsub⟩ := exists_plane_subset_affineDirectionSet_fin_five_zmod_two hS7
    exact ⟨π, hdim, hsub.trans (affineDirectionSet_insert_subset_crossDiffDirSet hBE hγE)⟩

end BCLemma

end Papers.arxiv_2607_22297
