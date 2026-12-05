module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garett Cunningham, Daniel Zach, Stefan
   Friedl, "Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean",
   arXiv:2607.10216 (v1), https://arxiv.org/abs/2607.10216. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10216.JoinsAndCones
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic

/-!
# Errata Counterexamples

This module provides explicit, machine-checked counterexamples on the canonical
`PreAbstractSimplicialComplex`, `simplicialJoin`, `SimplicialCoe`, and
`PreAbstractSimplicialComplex.stellarSubdivision` carriers refuting three statements printed in
Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes &
Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialUnion_right`: refutes the printed
  join-union distributivity identity `K ⋆ (L ∪ Z) = (K ⋆ Z) ∪ (L ⋆ Z)` (`main.tex` line 531).
- `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialInter_right`: refutes the printed
  join-intersection distributivity identity `K ⋆ (L ∩ Z) = (K ⋆ Z) ∩ (L ⋆ Z)` (`main.tex`
  line 538).
- `Papers.arxiv_2607_10216.erratum_stellarCoe_stellarSubdivision`: refutes
  `φ(σ_s K) = σ_{φ(s)} φ(K)` (`main.tex` line 677) for a simplicial coercion `φ : SimplicialCoe K
  ℕ`, showing failure of the freshness condition `φ(x) ∉ φ.image.vertices`, inequality for
  `φ(x)`, and inequality for every fresh barycenter `y ∉ φ.image.vertices`.

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1`:
  - Line 531: `erratum_simplicialJoin_simplicialUnion_right`.
  - Line 538: `erratum_simplicialJoin_simplicialInter_right`.
  - Line 677: `erratum_stellarCoe_stellarSubdivision`.
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

/-- Counterexample refuting the printed right-distributivity formula
`K ⋆ (L ∪ Z) = (K ⋆ Z) ∪ (L ⋆ Z)` (`main.tex` line 531), witnessed by the face `{(1, (1 : ℤ))}`
for `K = simplex {0}`, `L = simplex {1}`, and `Z = ⊥`. -/
theorem erratum_simplicialJoin_simplicialUnion_right :
    let K : PreAbstractSimplicialComplex ℕ := simplex {0}
    let L : PreAbstractSimplicialComplex ℕ := simplex {1}
    let Z : PreAbstractSimplicialComplex ℕ := ⊥
    simplicialJoin ℤ K (L ⊔ Z) ≠ simplicialJoin ℤ K Z ⊔ simplicialJoin ℤ L Z := by
  intro K L Z heq
  let f : Finset (ℕ × ℤ) := {(1, (1 : ℤ))}
  have hf_eq : faceDisjointUnion ℤ (∅ : Finset ℕ) {1} = f := by
    ext ⟨a, c⟩
    simp [f, faceDisjointUnion_empty_left]
  have h1L : ({1} : Finset ℕ) ∈ L ⊔ Z :=
    Or.inl (self_mem_simplex.mpr (Finset.singleton_nonempty 1))
  have hf_lhs : f ∈ simplicialJoin ℤ K (L ⊔ Z) := by
    rw [← hf_eq, faceDisjointUnion_mem_simplicialJoin_iff]
    exact ⟨Or.inr rfl, Or.inl h1L, Or.inr (Finset.singleton_nonempty 1)⟩
  have hf_rhs : f ∈ simplicialJoin ℤ K Z ⊔ simplicialJoin ℤ L Z := heq ▸ hf_lhs
  change f ∈ simplicialJoin ℤ K ⊥ ∨ f ∈ simplicialJoin ℤ L ⊥ at hf_rhs
  rcases hf_rhs with h | h <;>
    · obtain ⟨s, -, t, ht, hft, -⟩ := (mem_simplicialJoin_iff ℤ).mp h
      have ht_empty : t = ∅ := ht.resolve_left fun hbot ↦ hbot
      subst ht_empty
      have hmem : (1, (1 : ℤ)) ∈ faceDisjointUnion ℤ s ∅ := hft ▸ Finset.mem_singleton_self _
      rcases (mem_faceDisjointUnion_iff ℤ).mp hmem with ⟨-, h10⟩ | ⟨hmem_empty, -⟩
      · exact one_ne_zero h10
      · exact Finset.notMem_empty 1 hmem_empty

/-- Counterexample refuting the printed right-distributivity formula
`K ⋆ (L ∩ Z) = (K ⋆ Z) ∩ (L ⋆ Z)` (`main.tex` line 538), witnessed by the face `{(0, (1 : ℤ))}`
for `K = ⊥`, `L = ⊥`, and `Z = simplex {0}`. -/
theorem erratum_simplicialJoin_simplicialInter_right :
    let K : PreAbstractSimplicialComplex ℕ := ⊥
    let L : PreAbstractSimplicialComplex ℕ := ⊥
    let Z : PreAbstractSimplicialComplex ℕ := simplex {0}
    simplicialJoin ℤ K (L ⊓ Z) ≠ simplicialJoin ℤ K Z ⊓ simplicialJoin ℤ L Z := by
  intro K L Z heq
  let f : Finset (ℕ × ℤ) := {(0, (1 : ℤ))}
  have hf_eq : faceDisjointUnion ℤ (∅ : Finset ℕ) {0} = f := by
    ext ⟨a, c⟩
    simp [f, faceDisjointUnion_empty_left]
  have hf_Z : f ∈ simplicialJoin ℤ (⊥ : PreAbstractSimplicialComplex ℕ) Z := by
    rw [← hf_eq, faceDisjointUnion_mem_simplicialJoin_iff]
    exact ⟨Or.inr rfl, Or.inl (self_mem_simplex.mpr (Finset.singleton_nonempty 0)),
      Or.inr (Finset.singleton_nonempty 0)⟩
  have hf_rhs : f ∈ simplicialJoin ℤ K Z ⊓ simplicialJoin ℤ L Z := ⟨hf_Z, hf_Z⟩
  have hf_lhs : f ∈ simplicialJoin ℤ K (L ⊓ Z) := heq ▸ hf_rhs
  obtain ⟨s, hs, t, ht, hf_st, hne⟩ := (mem_simplicialJoin_iff ℤ).mp hf_lhs
  have hs_empty : s = ∅ := hs.resolve_left fun hbot ↦ hbot
  have ht_empty : t = ∅ := ht.resolve_left fun hbot ↦ hbot.1
  subst hs_empty ht_empty
  have hempty : faceDisjointUnion ℤ (∅ : Finset ℕ) ∅ = ∅ := by simp
  rw [hf_st, hempty] at hne
  exact hne rfl

/-- Counterexample refuting `φ(σ_s K) = σ_{φ(s)} φ(K)` (`main.tex` line 677) for a simplicial
coercion `φ : SimplicialCoe K ℕ`, even under `s ∈ K` and `x ∉ K.vertices`: taking
`K = simplex {0, 2} ⊔ simplex {2, 4}`, `s = {0}`, `x = 1`, and `φ.coe n = if n = 1 then 2 else n`,
we have `φ.coe x ∈ φ.image.vertices` (the freshness condition fails),
`(stellarSubdivision K s x).map φ.coe ≠ stellarSubdivision φ.image (s.image φ.coe) (φ.coe x)`
(witnessed by `{2, 4}`), and `(stellarSubdivision K s x).map φ.coe` differs from
`stellarSubdivision φ.image (s.image φ.coe) y` for every fresh barycenter
`y ∉ φ.image.vertices`. -/
theorem erratum_stellarCoe_stellarSubdivision :
    let K : PreAbstractSimplicialComplex ℕ :=
      simplex ({0, 2} : Finset ℕ) ⊔ simplex ({2, 4} : Finset ℕ)
    let s : Finset ℕ := {0}
    let x : ℕ := 1
    s ∈ K ∧ x ∉ K.vertices ∧
      ∃ φ : SimplicialCoe K ℕ,
        φ.coe = (fun n ↦ if n = 1 then 2 else n) ∧
        φ.coe x ∈ φ.image.vertices ∧
        (stellarSubdivision K s x).map φ.coe ≠
          stellarSubdivision φ.image (s.image φ.coe) (φ.coe x) ∧
        ∀ y : ℕ, y ∉ φ.image.vertices →
          (stellarSubdivision K s x).map φ.coe ≠
            stellarSubdivision φ.image (s.image φ.coe) y := by
  intro K s x
  have hmem_vertices_iff : ∀ n : ℕ, n ∈ K.vertices ↔ n = 0 ∨ n = 2 ∨ n = 4 := by
    intro n
    simp only [K, vertices_sup, vertices_simplex, Set.mem_union, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  have hx_notMem : x ∉ K.vertices := by
    rw [hmem_vertices_iff]
    omega
  have hs_mem : s ∈ K :=
    Or.inl (mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩)
  let f : ℕ → ℕ := fun n ↦ if n = 1 then 2 else n
  have hf_eq_id : ∀ n ∈ K.vertices, f n = n := by
    intro n hn
    have hne1 : n ≠ 1 := by
      rw [hmem_vertices_iff] at hn
      omega
    simp [f, hne1]
  have hf_inj : Set.InjOn f (K.vertices) := by
    intro a ha b hb hab
    rwa [hf_eq_id a ha, hf_eq_id b hb] at hab
  let φ : SimplicialCoe K ℕ := ⟨f, hf_inj⟩
  have hφ_image : φ.image = K := by
    ext t
    change t ∈ φ.image ↔ t ∈ K
    rw [SimplicialCoe.mem_image_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have himg : u.image φ.coe = u := by
        calc
          u.image φ.coe = u.image id :=
            Finset.image_congr fun a ha ↦ hf_eq_id a (mem_vertices_of_mem hu ha)
          _ = u := Finset.image_id
      rwa [himg]
    · intro ht
      refine ⟨t, ht, ?_⟩
      calc
        t.image φ.coe = t.image id :=
          Finset.image_congr fun a ha ↦ hf_eq_id a (mem_vertices_of_mem ht ha)
        _ = t := Finset.image_id
  have h2_mem_vertices : 2 ∈ K.vertices := (hmem_vertices_iff 2).mpr (Or.inr (Or.inl rfl))
  have hφx_mem : φ.coe x ∈ φ.image.vertices := by
    have hval : φ.coe x = 2 := by simp [φ, f, x]
    rw [hval, hφ_image]
    exact h2_mem_vertices
  have hs_image : s.image φ.coe = s := by
    change ({0} : Finset ℕ).image f = {0}
    decide
  have hne_coe :
      (stellarSubdivision K s x).map φ.coe ≠
        stellarSubdivision φ.image (s.image φ.coe) (φ.coe x) := by
    intro heq
    let t24 : Finset ℕ := {2, 4}
    have ht24_K : t24 ∈ K :=
      Or.inr (self_mem_simplex.mpr (Finset.insert_nonempty 2 {4}))
    have ht24_sub : t24 ∈ stellarSubdivision K s x := by
      rw [mem_stellarSubdivision_iff_of_notMem (by decide)]
      exact ⟨ht24_K, by decide⟩
    have ht24_lhs : t24 ∈ (stellarSubdivision K s x).map φ.coe := by
      rw [mem_map_iff]
      refine ⟨t24, ht24_sub, ?_⟩
      change ({2, 4} : Finset ℕ).image f = {2, 4}
      decide
    have ht24_rhs : t24 ∈ stellarSubdivision φ.image (s.image φ.coe) (φ.coe x) :=
      heq ▸ ht24_lhs
    have hval : φ.coe x = 2 := by simp [φ, f, x]
    rw [hφ_image, hs_image, hval, mem_stellarSubdivision_iff] at ht24_rhs
    rcases ht24_rhs with ⟨h2not, -, -⟩ | ⟨-, -, h04⟩
    · exact h2not (by decide)
    · have h04_eq : t24.erase 2 ∪ s = {0, 4} := by decide
      rw [h04_eq] at h04
      rcases h04 with h | h <;>
        · have hsub := (mem_simplex.mp h).2
          revert hsub
          decide
  refine ⟨hs_mem, hx_notMem, φ, rfl, hφx_mem, hne_coe, fun y hy heq ↦ ?_⟩
  have hy_rhs : ({y} : Finset ℕ) ∈ stellarSubdivision φ.image (s.image φ.coe) y :=
    singleton_mem_stellarSubdivision_iff.mpr (φ.mem_image_iff.mpr ⟨s, hs_mem, rfl⟩)
  have hy_lhs : ({y} : Finset ℕ) ∈ (stellarSubdivision K s x).map φ.coe := heq ▸ hy_rhs
  have hy_vert : y ∈ ((stellarSubdivision K s x).map φ.coe).vertices := by
    rwa [mem_vertices]
  rw [vertices_map] at hy_vert
  obtain ⟨z, hz, hzy⟩ := hy_vert
  rw [mem_vertices, mem_stellarSubdivision_iff] at hz
  have hz_img : φ.coe z ∈ φ.image.vertices := by
    rcases hz with ⟨-, hzK, -⟩ | ⟨hxz, -, -⟩
    · rw [SimplicialCoe.image_def, vertices_map]
      exact ⟨z, mem_vertices.mpr hzK, rfl⟩
    · have hzx : z = x := (Finset.mem_singleton.mp hxz).symm
      rwa [hzx]
  exact hy (hzy ▸ hz_img)

end Papers.arxiv_2607_10216

end
