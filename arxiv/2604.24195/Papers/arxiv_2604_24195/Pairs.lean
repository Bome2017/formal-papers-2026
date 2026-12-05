module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic

/-!
# Kuratowski Pair Projections and Set-Level Functions

This module formalizes Section 2 (`sec:background`) of Vincent Trélat and Matteo Pouillat,
"ZFLean: a framework for set-level mathematics in Lean" (`arXiv:2604.24195`), built on Mathlib's
ZFC model (`PSet` and `ZFSet`).

## Main definitions

* `Papers.arxiv_2604_24195.fst`: first projection $\pi_1(x) = \bigcup \bigcap x$ of a ZFC set.
* `Papers.arxiv_2604_24195.snd`: second projection $\pi_2(x)$ of a ZFC set, defined as
  $\pi_1(x)$ when $\bigcup x \setminus \bigcap x = \varnothing$ and
  $\bigcup (\bigcup x \setminus \bigcap x)$ otherwise.

## Main results

* `Papers.arxiv_2604_24195.fst_pair`: $\pi_1(x, y) = x$.
* `Papers.arxiv_2604_24195.snd_pair`: $\pi_2(x, y) = y$.
* `Papers.arxiv_2604_24195.pair_eta`: for $z \in A \times B$, $z = (\pi_1(z), \pi_2(z))$.
* `Papers.arxiv_2604_24195.isFunc_iff`: equivalence between Mathlib's `ZFSet.IsFunc` and the
  bounded-codomain uniqueness formulation of Section 2.
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u

/-- First projection $\pi_1(x) = \bigcup \bigcap x$ of a Kuratowski ordered pair (Section 2). -/
def fst (x : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ (⋂₀ x)

/-- Second projection $\pi_2(x)$ of a Kuratowski ordered pair (Section 2): equals $\pi_1(x)$ when
$\bigcup x \setminus \bigcap x = \varnothing$, and $\bigcup (\bigcup x \setminus \bigcap x)$
otherwise. -/
noncomputable def snd (x : ZFSet.{u}) : ZFSet.{u} :=
  let _ : Decidable (⋃₀ x \ ⋂₀ x = ∅) := Classical.propDecidable _
  if ⋃₀ x \ ⋂₀ x = ∅ then fst x else ⋃₀ (⋃₀ x \ ⋂₀ x)

/-- Intersection of a Kuratowski ordered pair equals `{x}`. -/
@[simp]
theorem sInter_pair (x y : ZFSet.{u}) : ⋂₀ (x.pair y) = {x} := by
  ext z
  rw [ZFSet.pair, ZFSet.mem_sInter (ZFSet.insert_nonempty {x} {{x, y}}), ZFSet.mem_singleton]
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · intro hz
    exact ZFSet.mem_singleton.mp (hz {x} (Or.inl rfl))
  · intro hz w hw
    subst hz
    rcases hw with rfl | rfl
    · exact ZFSet.mem_singleton.mpr rfl
    · exact ZFSet.mem_insert z {y}

/-- Union of a Kuratowski ordered pair equals `{x, y}`. -/
@[simp]
theorem sUnion_pair_eq (x y : ZFSet.{u}) : ⋃₀ (x.pair y) = {x, y} := by
  ext z
  simp only [ZFSet.pair, ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨w, (rfl | rfl), hz⟩
    · exact Or.inl (ZFSet.mem_singleton.mp hz)
    · exact ZFSet.mem_pair.mp hz
  · rintro (hz | hz)
    · subst hz
      exact ⟨{z}, Or.inl rfl, ZFSet.mem_singleton.mpr rfl⟩
    · subst hz
      exact ⟨{x, z}, Or.inr rfl, ZFSet.mem_insert_of_mem x (ZFSet.mem_singleton.mpr rfl)⟩

/-- First projection of a Kuratowski pair: $\pi_1(x, y) = x$ (`lst:pair-proj`). -/
@[simp]
theorem fst_pair (x y : ZFSet.{u}) : fst (x.pair y) = x := by
  simp [fst]

/-- Second projection of a Kuratowski pair: $\pi_2(x, y) = y$ (`lst:pair-proj`). -/
@[simp]
theorem snd_pair (x y : ZFSet.{u}) : snd (x.pair y) = y := by
  unfold snd
  split_ifs with h
  · rw [sUnion_pair_eq, sInter_pair] at h
    rw [fst_pair]
    by_contra hxy
    have hy : y ∈ ({x, y} : ZFSet.{u}) \ {x} := by
      simp [Ne.symm hxy]
    rw [h] at hy
    exact ZFSet.notMem_empty y hy
  · rw [sUnion_pair_eq, sInter_pair] at h ⊢
    have hdiff : ({x, y} : ZFSet.{u}) \ {x} = {y} := by
      ext z
      simp only [ZFSet.mem_sdiff, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzx⟩
        · exact (hzx rfl).elim
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, fun hyx ↦ h ?_⟩
        ext w
        simp [hyx]
    rw [hdiff, ZFSet.sUnion_singleton]

/-- Eta-expansion for elements of a Cartesian product: $z \in A \times B \to z = (\pi_1 z, \pi_2 z)$
(`lst:pair-proj`). -/
theorem pair_eta {z A B : ZFSet.{u}} (h : z ∈ A.prod B) : z = (fst z).pair (snd z) := by
  obtain ⟨a, _, b, _, rfl⟩ := ZFSet.mem_prod.mp h
  rw [fst_pair, snd_pair]

/-- Membership of the first projection for an element of a Cartesian product. -/
theorem fst_mem_of_mem_prod {z A B : ZFSet.{u}} (h : z ∈ A.prod B) : fst z ∈ A := by
  obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp h
  simpa using ha

/-- Membership of the second projection for an element of a Cartesian product. -/
theorem snd_mem_of_mem_prod {z A B : ZFSet.{u}} (h : z ∈ A.prod B) : snd z ∈ B := by
  obtain ⟨a, _, b, hb, rfl⟩ := ZFSet.mem_prod.mp h
  simpa using hb

/-- Equivalence between Mathlib's `ZFSet.IsFunc` and the Section 2 definition requiring the unique
image to lie in `B`. -/
theorem isFunc_iff {A B f : ZFSet.{u}} :
    A.IsFunc B f ↔ f ⊆ A.prod B ∧ ∀ x ∈ A, ∃! y, y ∈ B ∧ x.pair y ∈ f := by
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, huniq⟩ := htot x hx
    exact ⟨y, ⟨(ZFSet.pair_mem_prod.mp (hsub hy)).2, hy⟩, fun z hz ↦ huniq z hz.2⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx ↦ ?_⟩
    obtain ⟨y, ⟨_, hy⟩, huniq⟩ := htot x hx
    exact ⟨y, hy, fun z hz ↦ huniq z ⟨(ZFSet.pair_mem_prod.mp (hsub hz)).2, hz⟩⟩

end Papers.arxiv_2604_24195

end
