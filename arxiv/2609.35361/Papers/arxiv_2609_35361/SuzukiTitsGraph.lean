module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2609_35361.TitsPolynomial

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Torus

/-!
# The Suzuki--Tits Graph, Its Automorphisms, and Clique Structure

This module constructs the Suzuki--Tits graph `ST_q` over `𝔽_q` (`q = 2 ^ (2 * h + 1)`) and
establishes its symmetry and clique decomposition properties:

1. **Four-coordinate vectors**: `vec4` and the standard basis vectors `e3` and `e4`.
2. **Ovoid polynomial and special directions**: `suzukiTitsPoly h a b = a ^ (σ + 2) + a * b + σ(b)`
   (`σ = 2 ^ (h + 1)`), vanishing only at `(0, 0)`, and the set `suzukiTitsDirections h` (`D`) of
   `q ^ 2 + 1` directions corresponding to the Suzuki--Tits ovoid, any two or three distinct
   elements of which are linearly independent.
3. **The Suzuki--Tits graph `ST_q`**: `suzukiTitsGraph h` on `Fin 4 → GaloisField 2 (2 * h + 1)`
   where `x` and `y` are adjacent iff `x + y = c • d` for some `c : 𝔽_qˣ` and `d ∈ D`.
4. **Automorphisms and transitivity**: translations `translationGraphIso` and linear maps
   `glGraphIso` preserving `𝔽_qˣ • D` (verified on `TauCeti.Suzuki.unipotent`,
   `TauCeti.Suzuki.torus`, and `TauCeti.Suzuki.weyl`), yielding vertex-transitivity,
   arc-transitivity, and co-arc-transitivity.
5. **Clique decomposition and structural properties**: the family `suzukiTitsCliques h` (`𝒞`) of
   `q ^ 5 + q ^ 3` affine lines (`q`-cliques), edge-disjointness, vertex containment (`q ^ 2 + 1`
   cliques and degree `(q ^ 2 + 1) * (q - 1)`), triangle containment, and the `(q - 2)`-clique
   common neighborhood of adjacent vertices.
6. **Non-vacuity check at `h = 1` (`q = 8`)**: `nonvacuity_suzukiTitsGraph_h1`.

## Main declarations

- `Papers.arxiv_2609_35361.vec4`, `Papers.arxiv_2609_35361.e3`, `Papers.arxiv_2609_35361.e4`.
- `Papers.arxiv_2609_35361.suzukiTitsPoly`,
  `Papers.arxiv_2609_35361.suzukiTitsPoly_eq_zero_iff`,
  `Papers.arxiv_2609_35361.suzukiTitsDirections`,
  `Papers.arxiv_2609_35361.card_suzukiTitsDirections`,
  `Papers.arxiv_2609_35361.linearIndependent_pair_of_mem_suzukiTitsDirections`,
  `Papers.arxiv_2609_35361.linearIndependent_triple_of_mem_suzukiTitsDirections`.
- `Papers.arxiv_2609_35361.suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.suzukiTitsGraph_adj_iff`.
- `Papers.arxiv_2609_35361.translationGraphIso`,
  `Papers.arxiv_2609_35361.vertexTransitive_suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.glGraphIso`,
  `Papers.arxiv_2609_35361.arcTransitive_suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.coArcTransitive_suzukiTitsGraph`.
- `Papers.arxiv_2609_35361.suzukiTitsLine`,
  `Papers.arxiv_2609_35361.suzukiTitsCliques`,
  `Papers.arxiv_2609_35361.isNClique_of_mem_suzukiTitsCliques`,
  `Papers.arxiv_2609_35361.exists_affineSubspace_of_mem_suzukiTitsCliques`,
  `Papers.arxiv_2609_35361.card_inter_le_one_of_mem_suzukiTitsCliques`,
  `Papers.arxiv_2609_35361.existsUnique_clique_of_adj`,
  `Papers.arxiv_2609_35361.card_suzukiTitsCliques`,
  `Papers.arxiv_2609_35361.card_cliques_containing_vertex`,
  `Papers.arxiv_2609_35361.degree_suzukiTitsGraph`,
  `Papers.arxiv_2609_35361.exists_clique_of_isNClique_three`,
  `Papers.arxiv_2609_35361.commonNeighbors_adj_eq_sdiff`,
  `Papers.arxiv_2609_35361.isNClique_commonNeighbors_of_adj`,
  `Papers.arxiv_2609_35361.nonempty_iso_top_commonNeighbors_of_adj`.
- `Papers.arxiv_2609_35361.nonvacuity_suzukiTitsGraph_h1`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:Suzuki-Tits}`, parts `(a)`--`(d)` and transitivity) and
  Appendix A.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

open Matrix

/-! ### 1. Four-coordinate vectors and standard basis vectors -/

/-- Construct a four-coordinate vector `(x, y, z, w) : Fin 4 → α`. -/
def vec4 {α : Type*} (x y z w : α) : Fin 4 → α := ![x, y, z, w]

/-- Definitional unfolding of `vec4`. -/
theorem vec4_def {α : Type*} (x y z w : α) : vec4 x y z w = ![x, y, z, w] := rfl

/-- Zeroth coordinate of `vec4 x y z w`. -/
@[simp] theorem vec4_zero {α : Type*} (x y z w : α) : vec4 x y z w 0 = x := rfl

/-- First coordinate of `vec4 x y z w`. -/
@[simp] theorem vec4_one {α : Type*} (x y z w : α) : vec4 x y z w 1 = y := rfl

/-- Second coordinate of `vec4 x y z w`. -/
@[simp] theorem vec4_two {α : Type*} (x y z w : α) : vec4 x y z w 2 = z := rfl

/-- Third coordinate of `vec4 x y z w`. -/
@[simp] theorem vec4_three {α : Type*} (x y z w : α) : vec4 x y z w 3 = w := rfl

/-- Extensionality characterization for `vec4`. -/
theorem vec4_ext_iff {α : Type*} {x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : α} :
    vec4 x₁ y₁ z₁ w₁ = vec4 x₂ y₂ z₂ w₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ by rw [h0, h1, h2, h3]⟩

/-- Every four-coordinate vector is `vec4` of its four coordinates. -/
theorem eq_vec4 {α : Type*} (v : Fin 4 → α) : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise addition on `vec4`. -/
@[simp] theorem vec4_add {α : Type*} [Add α] (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : α) :
    vec4 x₁ y₁ z₁ w₁ + vec4 x₂ y₂ z₂ w₂ = vec4 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) (w₁ + w₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication on `vec4`. -/
@[simp] theorem smul_vec4 {α β : Type*} [SMul α β] (c : α) (x y z w : β) :
    c • vec4 x y z w = vec4 (c • x) (c • y) (c • z) (c • w) := by
  ext i; fin_cases i <;> rfl

/-- Characterization of `vec4 x y z w = 0`. -/
@[simp] theorem vec4_eq_zero_iff {α : Type*} [Zero α] (x y z w : α) :
    vec4 x y z w = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩

/-- The third standard basis vector `(0, 0, 1, 0)`. -/
def e3 {α : Type*} [Zero α] [One α] : Fin 4 → α := vec4 0 0 1 0

/-- Definitional unfolding of `e3`. -/
theorem e3_def {α : Type*} [Zero α] [One α] : (e3 : Fin 4 → α) = vec4 0 0 1 0 := rfl

/-- The third standard basis vector `e3` is nonzero when `1 ≠ 0`. -/
@[simp] theorem e3_ne_zero {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    (e3 : Fin 4 → α) ≠ 0 := by
  rw [e3_def, ne_eq, vec4_eq_zero_iff]; exact fun h ↦ one_ne_zero h.2.2.1

/-- The fourth standard basis vector `(0, 0, 0, 1)`. -/
def e4 {α : Type*} [Zero α] [One α] : Fin 4 → α := vec4 0 0 0 1

/-- Definitional unfolding of `e4`. -/
theorem e4_def {α : Type*} [Zero α] [One α] : (e4 : Fin 4 → α) = vec4 0 0 0 1 := rfl

/-- The fourth standard basis vector `e4` is nonzero when `1 ≠ 0`. -/
@[simp] theorem e4_ne_zero {α : Type*} [Zero α] [One α] [NeZero (1 : α)] :
    (e4 : Fin 4 → α) ≠ 0 := by
  rw [e4_def, ne_eq, vec4_eq_zero_iff]; exact fun h ↦ one_ne_zero h.2.2.2

noncomputable section

private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)
private abbrev Mat4 (h : ℕ) := Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))

private lemma add_self_eq_zero_vec (h : ℕ) (v : Vec4 h) : v + v = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (v i)

private lemma add_eq_zero_iff_vec (h : ℕ) {u v : Vec4 h} : u + v = 0 ↔ u = v := by
  simp [funext_iff, CharTwo.add_eq_zero]

private lemma linearIndependent_fin2 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v₀ v₁ : V) (h : ∀ a b : F, a • v₀ + b • v₁ = 0 → a = 0 ∧ b = 0) :
    LinearIndependent F ![v₀, v₁] := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hs : ∑ j : Fin 2, (if j ∈ s then g j else 0) • ![v₀, v₁] j = 0 := by
    simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]; exact hg
  rw [Fin.sum_univ_two] at hs; obtain ⟨h0, h1⟩ := h _ _ hs
  fin_cases i
  · split_ifs at h0 with hm; exacts [h0, (hm hi).elim]
  · split_ifs at h1 with hm; exacts [h1, (hm hi).elim]

private lemma linearIndependent_fin3 {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v₀ v₁ v₂ : V) (h : ∀ a b c : F, a • v₀ + b • v₁ + c • v₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent F ![v₀, v₁, v₂] := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hs : ∑ j : Fin 3, (if j ∈ s then g j else 0) • ![v₀, v₁, v₂] j = 0 := by
    simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]; exact hg
  rw [Fin.sum_univ_three] at hs; obtain ⟨h0, h1, h2⟩ := h _ _ _ hs
  fin_cases i
  · split_ifs at h0 with hm; exacts [h0, (hm hi).elim]
  · split_ifs at h1 with hm; exacts [h1, (hm hi).elim]
  · split_ifs at h2 with hm; exacts [h2, (hm hi).elim]

private lemma eq_zero_of_linearIndependent_fin2 {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {v₀ v₁ : V}
    (hli : LinearIndependent F ![v₀, v₁]) {a b : F} (h : a • v₀ + b • v₁ = 0) :
    a = 0 ∧ b = 0 := by
  rw [linearIndependent_iff'] at hli
  have h' := hli Finset.univ ![a, b] (by simpa [Fin.sum_univ_two] using h)
  exact ⟨h' 0 (Finset.mem_univ 0), h' 1 (Finset.mem_univ 1)⟩

private lemma eq_zero_of_linearIndependent_fin3 {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {v₀ v₁ v₂ : V}
    (hli : LinearIndependent F ![v₀, v₁, v₂]) {a b c : F}
    (h : a • v₀ + b • v₁ + c • v₂ = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [linearIndependent_iff'] at hli
  have h' := hli Finset.univ ![a, b, c] (by simpa [Fin.sum_univ_three, add_assoc] using h)
  exact ⟨h' 0 (Finset.mem_univ 0), h' 1 (Finset.mem_univ 1), h' 2 (Finset.mem_univ 2)⟩

/-! ### 2. Ovoid polynomial and special directions -/

/-- The Suzuki--Tits ovoid polynomial `F(a, b) = a ^ (σ + 2) + a * b + σ(b)` over
`GaloisField 2 (2 * h + 1)`, where `σ = titsPow h = 2 ^ (h + 1)`. -/
def suzukiTitsPoly (h : ℕ) (a b : GaloisField 2 (2 * h + 1)) :
    GaloisField 2 (2 * h + 1) :=
  a ^ (titsPow h + 2) + a * b + titsAutomorphism h b

/-- Definitional unfolding of `suzukiTitsPoly`. -/
theorem suzukiTitsPoly_def (h : ℕ) (a b : GaloisField 2 (2 * h + 1)) :
    suzukiTitsPoly h a b = a ^ (titsPow h + 2) + a * b + titsAutomorphism h b := rfl

/-- `suzukiTitsPoly h 0 0 = 0`. -/
@[simp] theorem suzukiTitsPoly_zero_zero (h : ℕ) : suzukiTitsPoly h 0 0 = 0 := by
  simp [suzukiTitsPoly]

/-- `suzukiTitsPoly h a b = 0` if and only if `a = 0` and `b = 0`. -/
theorem suzukiTitsPoly_eq_zero_iff (h : ℕ) (a b : GaloisField 2 (2 * h + 1)) :
    suzukiTitsPoly h a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨rfl, ?_⟩
    have hσb : titsAutomorphism h b = 0 := by simpa [suzukiTitsPoly] using hab
    simpa using congrArg (titsAutomorphism h).symm hσb
  · exfalso
    let u : GaloisField 2 (2 * h + 1) := b / a ^ (titsPow h + 1)
    have ha_pow : a ^ (titsPow h + 1) ≠ 0 := pow_ne_zero _ ha
    have ha_pow2 : a ^ (titsPow h + 2) ≠ 0 := pow_ne_zero _ ha
    have hσa : titsAutomorphism h (a ^ (titsPow h + 1)) = a ^ (titsPow h + 2) := by
      rw [titsAutomorphism_apply, titsPow_def, ← pow_mul, add_mul, one_mul, pow_add, pow_mul,
        TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ]; ring
    have hmul : a ^ (titsPow h + 2) * (titsAutomorphism h u + u + 1) = suzukiTitsPoly h a b := by
      dsimp only [u]; rw [map_div₀, hσa]; field_simp; rw [suzukiTitsPoly_def]; ring
    rw [hab] at hmul
    exact titsAutomorphism_add_self_add_one_ne_zero h u ((mul_eq_zero.mp hmul).resolve_left ha_pow2)

/-- The set `D` of special directions in `𝔽_q^4` (`q = 2 ^ (2 * h + 1)`) corresponding to the
Suzuki--Tits ovoid. -/
def suzukiTitsDirections (h : ℕ) : Finset (Fin 4 → GaloisField 2 (2 * h + 1)) :=
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  insert (vec4 0 0 0 1)
    ((Finset.univ ×ˢ Finset.univ).image fun p ↦ vec4 1 p.1 p.2 (suzukiTitsPoly h p.1 p.2))

/-- Definitional unfolding of `suzukiTitsDirections`. -/
theorem suzukiTitsDirections_def (h : ℕ) :
    suzukiTitsDirections h =
      let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
      let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
      insert (vec4 0 0 0 1)
        ((Finset.univ ×ˢ Finset.univ).image fun p ↦ vec4 1 p.1 p.2 (suzukiTitsPoly h p.1 p.2)) :=
  rfl

/-- Membership characterization for `suzukiTitsDirections h`. -/
theorem mem_suzukiTitsDirections_iff (h : ℕ) (d : Fin 4 → GaloisField 2 (2 * h + 1)) :
    d ∈ suzukiTitsDirections h ↔
      d = vec4 0 0 0 1 ∨ ∃ a b, d = vec4 1 a b (suzukiTitsPoly h a b) := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [suzukiTitsDirections]; rw [Finset.mem_insert, Finset.mem_image]
  exact ⟨by rintro (rfl | ⟨⟨a, b⟩, _, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨a, b, rfl⟩],
    by rintro (rfl | ⟨a, b, rfl⟩); exacts [Or.inl rfl,
      Or.inr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩]⟩

/-- `e4` belongs to `suzukiTitsDirections h`. -/
@[simp] theorem e4_mem_suzukiTitsDirections (h : ℕ) :
    (e4 : Fin 4 → GaloisField 2 (2 * h + 1)) ∈ suzukiTitsDirections h :=
  (mem_suzukiTitsDirections_iff h e4).mpr (Or.inl rfl)

/-- `0` does not belong to `suzukiTitsDirections h`. -/
@[simp] theorem zero_notMem_suzukiTitsDirections (h : ℕ) :
    (0 : Fin 4 → GaloisField 2 (2 * h + 1)) ∉ suzukiTitsDirections h := by
  rw [mem_suzukiTitsDirections_iff]; rintro (h0 | ⟨a, b, h0⟩)
  · exact one_ne_zero (congrFun h0 3).symm
  · exact one_ne_zero (congrFun h0 0).symm

/-- Every element of `suzukiTitsDirections h` is nonzero. -/
theorem ne_zero_of_mem_suzukiTitsDirections {h : ℕ}
    {d : Fin 4 → GaloisField 2 (2 * h + 1)} (hd : d ∈ suzukiTitsDirections h) : d ≠ 0 :=
  fun h0 ↦ zero_notMem_suzukiTitsDirections h (h0 ▸ hd)

/-- Cardinality of `suzukiTitsDirections h`: `|D| = q ^ 2 + 1` where `q = 2 ^ (2 * h + 1)`. -/
theorem card_suzukiTitsDirections (h : ℕ) :
    (suzukiTitsDirections h).card = (2 ^ (2 * h + 1)) ^ 2 + 1 := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [suzukiTitsDirections]
  have hnotMem : (vec4 0 0 0 1 : Vec4 h) ∉ (Finset.univ ×ˢ Finset.univ).image
      (fun p : GaloisField 2 (2 * h + 1) × GaloisField 2 (2 * h + 1) ↦
        vec4 1 p.1 p.2 (suzukiTitsPoly h p.1 p.2)) := by
    rw [Finset.mem_image]; rintro ⟨⟨a, b⟩, _, hab⟩; exact one_ne_zero (congrFun hab 0)
  have hinj : Function.Injective (fun p : GaloisField 2 (2 * h + 1) × GaloisField 2 (2 * h + 1) ↦
      vec4 1 p.1 p.2 (suzukiTitsPoly h p.1 p.2)) :=
    fun _ _ h12 ↦ Prod.ext (congrFun h12 1) (congrFun h12 2)
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj,
    Finset.card_product, Finset.card_univ,
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))]
  ring

/-- Two nonzero scalar multiples of elements of `suzukiTitsDirections h` agree if and only if
both the unit scalars and the directions agree. -/
theorem smul_eq_smul_iff_of_mem_suzukiTitsDirections {h : ℕ}
    {d₁ d₂ : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hd₁ : d₁ ∈ suzukiTitsDirections h) (hd₂ : d₂ ∈ suzukiTitsDirections h)
    (c₁ c₂ : (GaloisField 2 (2 * h + 1))ˣ) :
    (c₁ : GaloisField 2 (2 * h + 1)) • d₁ = (c₂ : GaloisField 2 (2 * h + 1)) • d₂ ↔
      c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun hsmul ↦ ?_, fun ⟨hc, hd⟩ ↦ by rw [hc, hd]⟩
  have hd_eq : d₁ = d₂ := by
    rcases (mem_suzukiTitsDirections_iff h d₁).mp hd₁ with rfl | ⟨a₁, b₁, rfl⟩ <;>
      rcases (mem_suzukiTitsDirections_iff h d₂).mp hd₂ with rfl | ⟨a₂, b₂, rfl⟩
    · rfl
    · exact (c₂.ne_zero (by simpa using (congrFun hsmul 0).symm)).elim
    · exact (c₁.ne_zero (by simpa using congrFun hsmul 0)).elim
    · have hc12 : (c₁ : GaloisField 2 (2 * h + 1)) = c₂ := by simpa using congrFun hsmul 0
      have ha : a₁ = a₂ := mul_left_cancel₀ c₂.ne_zero (by simpa [hc12] using congrFun hsmul 1)
      have hb : b₁ = b₂ := mul_left_cancel₀ c₂.ne_zero (by simpa [hc12] using congrFun hsmul 2)
      subst ha; subst hb; rfl
  refine ⟨?_, hd_eq⟩; subst hd_eq
  exact Units.ext (smul_left_injective _ (ne_zero_of_mem_suzukiTitsDirections hd₁) hsmul)

/-- Any two distinct elements of `suzukiTitsDirections h` are linearly independent over
`GaloisField 2 (2 * h + 1)`. -/
theorem linearIndependent_pair_of_mem_suzukiTitsDirections (h : ℕ)
    {d₁ d₂ : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hd₁ : d₁ ∈ suzukiTitsDirections h) (hd₂ : d₂ ∈ suzukiTitsDirections h) (hne : d₁ ≠ d₂) :
    LinearIndependent (GaloisField 2 (2 * h + 1)) ![d₁, d₂] := by
  refine linearIndependent_fin2 d₁ d₂ fun a b hab ↦ ?_
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩; rw [ha, zero_smul, zero_add] at hab
    exact (smul_eq_zero.mp hab).resolve_right (ne_zero_of_mem_suzukiTitsDirections hd₂)
  · exfalso
    have hb : b ≠ 0 := fun hb0 ↦ ha (by
      rw [hb0, zero_smul, add_zero] at hab
      exact (smul_eq_zero.mp hab).resolve_right (ne_zero_of_mem_suzukiTitsDirections hd₁))
    exact hne ((smul_eq_smul_iff_of_mem_suzukiTitsDirections hd₁ hd₂
      (Units.mk0 a ha) (Units.mk0 b hb)).mp ((add_eq_zero_iff_vec h).mp hab)).2

/-! ### 3. The Suzuki--Tits graph `ST_q` -/

/-- The Suzuki--Tits graph `ST_q` on `Fin 4 → GaloisField 2 (2 * h + 1)` (`q = 2 ^ (2 * h + 1)`),
where two vertices `x` and `y` are adjacent iff `x + y = c • d` for some unit `c : 𝔽_qˣ` and
special direction `d ∈ suzukiTitsDirections h`. -/
def suzukiTitsGraph (h : ℕ) : SimpleGraph (Fin 4 → GaloisField 2 (2 * h + 1)) where
  Adj x y := ∃ c : (GaloisField 2 (2 * h + 1))ˣ,
    ∃ d ∈ suzukiTitsDirections h, x + y = (c : GaloisField 2 (2 * h + 1)) • d
  symm := ⟨fun x y ⟨c, d, hd, hxy⟩ ↦ ⟨c, d, hd, (add_comm y x).trans hxy⟩⟩
  loopless := ⟨fun x ⟨c, d, hd, hxx⟩ ↦ by
    rw [add_self_eq_zero_vec h x] at hxx
    exact zero_notMem_suzukiTitsDirections h
      (((smul_eq_zero.mp hxx.symm).resolve_left c.ne_zero) ▸ hd)⟩

/-- Adjacency characterization for `suzukiTitsGraph h`. -/
theorem suzukiTitsGraph_adj_iff (h : ℕ) (x y : Fin 4 → GaloisField 2 (2 * h + 1)) :
    (suzukiTitsGraph h).Adj x y ↔
      ∃ c : (GaloisField 2 (2 * h + 1))ˣ,
        ∃ d ∈ suzukiTitsDirections h, x + y = (c : GaloisField 2 (2 * h + 1)) • d := Iff.rfl

/-- `0` and `e4` are adjacent in `suzukiTitsGraph h`. -/
theorem adj_zero_e4 (h : ℕ) : (suzukiTitsGraph h).Adj 0 e4 :=
  ⟨1, e4, e4_mem_suzukiTitsDirections h, by simp⟩

/-- `0` and `e3` are not adjacent in `suzukiTitsGraph h`. -/
theorem not_adj_zero_e3 (h : ℕ) : ¬ (suzukiTitsGraph h).Adj 0 e3 := by
  rw [suzukiTitsGraph_adj_iff]; rintro ⟨c, d, hd, h03⟩; rw [zero_add] at h03
  change (vec4 0 0 1 0 : Vec4 h) = (c : GaloisField 2 (2 * h + 1)) • d at h03
  rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · exact one_ne_zero (α := GaloisField 2 (2 * h + 1)) (by simpa using congrFun h03 2)
  · exact c.ne_zero (by simpa using (congrFun h03 0).symm)

/-! ### 4. Automorphisms, Suzuki group action, and transitivity -/

@[simp] private lemma iso_trans_apply {V : Type*} {G H K : SimpleGraph V}
    (φ : G ≃g H) (ψ : H ≃g K) (x : V) : (φ.trans ψ) x = ψ (φ x) := rfl

/-- Translation by `t` is a graph automorphism of `suzukiTitsGraph h`. -/
def translationGraphIso (h : ℕ) (t : Fin 4 → GaloisField 2 (2 * h + 1)) :
    suzukiTitsGraph h ≃g suzukiTitsGraph h where
  toFun x := x + t
  invFun x := x + t
  left_inv x := by dsimp only; rw [add_assoc, add_self_eq_zero_vec h t, add_zero]
  right_inv x := by dsimp only; rw [add_assoc, add_self_eq_zero_vec h t, add_zero]
  map_rel_iff' {x y} := by
    have hadd : (x + t) + (y + t) = x + y := by
      calc (x + t) + (y + t) = (x + y) + (t + t) := by abel
        _ = x + y := by rw [add_self_eq_zero_vec h t, add_zero]
    simp only [Equiv.coe_fn_mk, suzukiTitsGraph_adj_iff, hadd]

/-- Application formula for `translationGraphIso`. -/
@[simp] theorem translationGraphIso_apply (h : ℕ) (t x : Fin 4 → GaloisField 2 (2 * h + 1)) :
    translationGraphIso h t x = x + t := rfl

/-- `suzukiTitsGraph h` is vertex-transitive. -/
theorem vertexTransitive_suzukiTitsGraph (h : ℕ) (u v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u = v :=
  ⟨translationGraphIso h (u + v), by
    rw [translationGraphIso_apply, ← add_assoc, add_self_eq_zero_vec h u, zero_add]⟩

private def scaledDirections (h : ℕ) : Finset (Vec4 h) :=
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (GaloisField 2 (2 * h + 1))ˣ := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  ((Finset.univ : Finset (GaloisField 2 (2 * h + 1))ˣ) ×ˢ suzukiTitsDirections h).image
    (fun p ↦ (p.1 : GaloisField 2 (2 * h + 1)) • p.2)

private lemma mem_scaledDirections_iff (h : ℕ) (v : Vec4 h) :
    v ∈ scaledDirections h ↔ ∃ c : (GaloisField 2 (2 * h + 1))ˣ,
      ∃ d ∈ suzukiTitsDirections h, v = (c : GaloisField 2 (2 * h + 1)) • d := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (GaloisField 2 (2 * h + 1))ˣ := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [scaledDirections]; rw [Finset.mem_image]; constructor
  · rintro ⟨⟨c, d⟩, hcd, rfl⟩; exact ⟨c, d, (Finset.mem_product.mp hcd).2, rfl⟩
  · rintro ⟨c, d, hd, rfl⟩; exact ⟨(c, d), Finset.mem_product.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

private lemma gl_mulVec_injective (h : ℕ) (M : GL (Fin 4) (GaloisField 2 (2 * h + 1))) :
    Function.Injective (fun v : Vec4 h ↦ (M : Mat4 h) *ᵥ v) := fun _ _ huv ↦ by
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using
    congrArg (fun w : Vec4 h ↦ ((M⁻¹ : GL (Fin 4) _) : Mat4 h) *ᵥ w) huv

/-- Any `M : GL (Fin 4) (GaloisField 2 (2 * h + 1))` mapping `suzukiTitsDirections h` into
`𝔽_qˣ • suzukiTitsDirections h` induces a graph automorphism of `suzukiTitsGraph h`. -/
def glGraphIso (h : ℕ) (M : GL (Fin 4) (GaloisField 2 (2 * h + 1)))
    (hM : ∀ d ∈ suzukiTitsDirections h,
      ∃ c : (GaloisField 2 (2 * h + 1))ˣ, ∃ d' ∈ suzukiTitsDirections h,
        (M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ d =
          (c : GaloisField 2 (2 * h + 1)) • d') :
    suzukiTitsGraph h ≃g suzukiTitsGraph h where
  toFun v := (M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ v
  invFun v := ((M⁻¹ : GL (Fin 4) (GaloisField 2 (2 * h + 1))) :
    Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ v
  left_inv v := by dsimp only; rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec]
  right_inv v := by dsimp only; rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mulVec]
  map_rel_iff' {x y} := by
    let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
    let _ : Fintype (GaloisField 2 (2 * h + 1))ˣ := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
    let f : Vec4 h → Vec4 h := fun v ↦ (M : Mat4 h) *ᵥ v
    have hinj : Function.Injective f := gl_mulVec_injective h M
    have hsub : (scaledDirections h).image f ⊆ scaledDirections h := by
      intro w hw; rw [Finset.mem_image] at hw; rcases hw with ⟨v, hv, rfl⟩
      rw [mem_scaledDirections_iff] at hv ⊢; rcases hv with ⟨c, d, hd, rfl⟩
      rcases hM d hd with ⟨c', d', hd', hMd⟩
      exact ⟨c * c', d', hd', by dsimp only [f]; rw [Matrix.mulVec_smul, hMd, smul_smul,
        Units.val_mul]⟩
    have himg : (scaledDirections h).image f = scaledDirections h :=
      Finset.eq_of_subset_of_card_le hsub
        (Finset.card_image_of_injective (scaledDirections h) hinj).ge
    have hiff : ∀ v, f v ∈ scaledDirections h ↔ v ∈ scaledDirections h := fun v ↦ by
      conv_lhs => rw [← himg, hinj.mem_finset_image]
    simp only [Equiv.coe_fn_mk, suzukiTitsGraph_adj_iff, ← mem_scaledDirections_iff]
    change f x + f y ∈ scaledDirections h ↔ x + y ∈ scaledDirections h
    rw [← Matrix.mulVec_add]; exact hiff (x + y)

/-- Application formula for `glGraphIso`. -/
@[simp] theorem glGraphIso_apply (h : ℕ) (M : GL (Fin 4) (GaloisField 2 (2 * h + 1)))
    (hM : ∀ d ∈ suzukiTitsDirections h,
      ∃ c : (GaloisField 2 (2 * h + 1))ˣ, ∃ d' ∈ suzukiTitsDirections h,
        (M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ d =
          (c : GaloisField 2 (2 * h + 1)) • d')
    (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    glGraphIso h M hM v = (M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ v := rfl

/-- `glGraphIso` fixes `0`. -/
theorem glGraphIso_zero (h : ℕ) (M : GL (Fin 4) (GaloisField 2 (2 * h + 1)))
    (hM : ∀ d ∈ suzukiTitsDirections h,
      ∃ c : (GaloisField 2 (2 * h + 1))ˣ, ∃ d' ∈ suzukiTitsDirections h,
        (M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * h + 1))) *ᵥ d =
          (c : GaloisField 2 (2 * h + 1)) • d') :
    glGraphIso h M hM 0 = 0 := by rw [glGraphIso_apply, Matrix.mulVec_zero]

private lemma unipotent_mulVec (h : ℕ) (a c x y z w : GaloisField 2 (2 * h + 1)) :
    (TauCeti.Suzuki.unipotent h a c : Mat4 h) *ᵥ vec4 x y z w =
      vec4 x (a * x + y) ((a * a ^ 2 ^ (h + 1) + c) * x + a ^ 2 ^ (h + 1) * y + z)
        ((a ^ 2 * a ^ 2 ^ (h + 1) + a * c + c ^ 2 ^ (h + 1)) * x + c * y + a * z + w) := by
  rw [TauCeti.Suzuki.coe_unipotent]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma unipotent_preserves_directions (h : ℕ) (a c : GaloisField 2 (2 * h + 1)) :
    ∀ d ∈ suzukiTitsDirections h, ∃ u : (GaloisField 2 (2 * h + 1))ˣ,
      ∃ d' ∈ suzukiTitsDirections h,
        (TauCeti.Suzuki.unipotent h a c : Mat4 h) *ᵥ d = (u : GaloisField 2 (2 * h + 1)) • d' := by
  intro d hd; rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨x, y, rfl⟩
  · refine ⟨1, vec4 0 0 0 1, (mem_suzukiTitsDirections_iff h _).mpr (Or.inl rfl), ?_⟩
    rw [unipotent_mulVec]; simp
  · let x' : GaloisField 2 (2 * h + 1) := x + a
    let y' : GaloisField 2 (2 * h + 1) := y + c + a ^ 2 ^ (h + 1) * x + a ^ (2 ^ (h + 1) + 1)
    refine ⟨1, vec4 1 x' y' (suzukiTitsPoly h x' y'),
      (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨x', y', rfl⟩), ?_⟩
    rw [unipotent_mulVec, smul_vec4, vec4_ext_iff]
    refine ⟨by simp, by simp [x', mul_one, add_comm], by simp [y', mul_one]; ring, ?_⟩
    rw [Units.val_one, one_smul]
    have htwo : (2 : GaloisField 2 (2 * h + 1)) = 0 := CharTwo.two_eq_zero
    have hthree : (3 : GaloisField 2 (2 * h + 1)) = 1 := by linear_combination htwo
    have hx2 : x ^ (titsPow h + 2) = titsAutomorphism h x * x ^ 2 := by
      rw [titsPow_def, pow_add, ← titsAutomorphism_apply]
    have ha1 : a ^ (2 ^ (h + 1) + 1) = titsAutomorphism h a * a := by
      rw [pow_add, pow_one, ← titsAutomorphism_apply]
    have hxpow : x' ^ (titsPow h + 2) =
        (titsAutomorphism h x + titsAutomorphism h a) * (x ^ 2 + a ^ 2) := by
      rw [titsPow_def, pow_add, ← titsAutomorphism_apply, map_add, CharTwo.add_sq]
    have hypow : titsAutomorphism h y' = titsAutomorphism h y + titsAutomorphism h c +
        a ^ 2 * titsAutomorphism h x + a ^ 2 * titsAutomorphism h a := by
      dsimp only [y']; rw [ha1, ← titsAutomorphism_apply]
      simp only [map_add, map_mul, titsAutomorphism_titsAutomorphism]
    rw [suzukiTitsPoly_def, suzukiTitsPoly_def, hxpow, hypow, hx2]
    dsimp only [x', y']; rw [ha1, ← titsAutomorphism_apply, ← titsAutomorphism_apply]
    ring_nf; simp [htwo, hthree]

private def unipotentGraphIso (h : ℕ) (a c : GaloisField 2 (2 * h + 1)) :
    suzukiTitsGraph h ≃g suzukiTitsGraph h :=
  glGraphIso h (TauCeti.Suzuki.unipotent h a c) (unipotent_preserves_directions h a c)

@[simp] private lemma unipotentGraphIso_zero (h : ℕ) (a c : GaloisField 2 (2 * h + 1)) :
    unipotentGraphIso h a c 0 = 0 := glGraphIso_zero _ _ _

private lemma torus_mulVec (h : ℕ) (κ : (GaloisField 2 (2 * h + 1))ˣ)
    (x y z w : GaloisField 2 (2 * h + 1)) :
    (TauCeti.Suzuki.torus h κ : Mat4 h) *ᵥ vec4 x y z w =
      vec4 ((κ : GaloisField 2 (2 * h + 1)) * x)
        ((κ : GaloisField 2 (2 * h + 1)) ^ 2 ^ (h + 1) * (κ : GaloisField 2 (2 * h + 1))⁻¹ * y)
        ((κ : GaloisField 2 (2 * h + 1)) * ((κ : GaloisField 2 (2 * h + 1)) ^ 2 ^ (h + 1))⁻¹ * z)
        ((κ : GaloisField 2 (2 * h + 1))⁻¹ * w) := by
  rw [TauCeti.Suzuki.coe_torus]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma torus_preserves_directions (h : ℕ) (κ : (GaloisField 2 (2 * h + 1))ˣ) :
    ∀ d ∈ suzukiTitsDirections h, ∃ u : (GaloisField 2 (2 * h + 1))ˣ,
      ∃ d' ∈ suzukiTitsDirections h,
        (TauCeti.Suzuki.torus h κ : Mat4 h) *ᵥ d = (u : GaloisField 2 (2 * h + 1)) • d' := by
  intro d hd; rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · refine ⟨κ⁻¹, vec4 0 0 0 1, (mem_suzukiTitsDirections_iff h _).mpr (Or.inl rfl), ?_⟩
    rw [torus_mulVec]; simp
  · let k : GaloisField 2 (2 * h + 1) := κ
    let kσ : GaloisField 2 (2 * h + 1) := k ^ 2 ^ (h + 1)
    have hk : k ≠ 0 := κ.ne_zero; have hkσ : kσ ≠ 0 := pow_ne_zero _ hk
    let a' : GaloisField 2 (2 * h + 1) := kσ * k⁻¹ ^ 2 * a
    let b' : GaloisField 2 (2 * h + 1) := kσ⁻¹ * b
    refine ⟨κ, vec4 1 a' b' (suzukiTitsPoly h a' b'),
      (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨a', b', rfl⟩), ?_⟩
    rw [torus_mulVec, smul_vec4, vec4_ext_iff]
    refine ⟨by change k * 1 = k * 1; rfl,
      by change kσ * k⁻¹ * a = k * a'; dsimp only [a']; field_simp,
      by change k * kσ⁻¹ * b = k * b'; dsimp only [b']; field_simp, ?_⟩
    have hkσ2 : kσ ^ 2 ^ (h + 1) = k ^ 2 := TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ h k
    have hinv_pow : (k⁻¹ ^ 2) ^ 2 ^ (h + 1) = kσ⁻¹ ^ 2 := by
      rw [← pow_mul, mul_comm 2 (2 ^ (h + 1)), pow_mul, inv_pow]
    have ha'pow : a' ^ (titsPow h + 2) = k⁻¹ ^ 2 * a ^ (titsPow h + 2) := by
      dsimp only [a']; rw [titsPow_def, pow_add _ (2 ^ (h + 1)) 2, mul_pow, mul_pow, hkσ2,
        hinv_pow, pow_add a (2 ^ (h + 1)) 2]; field_simp
    have hb'pow : titsAutomorphism h b' = k⁻¹ ^ 2 * titsAutomorphism h b := by
      dsimp only [b']; rw [titsAutomorphism_apply, mul_pow, inv_pow, hkσ2, ← inv_pow,
        titsAutomorphism_apply]
    change k⁻¹ * suzukiTitsPoly h a b = k * suzukiTitsPoly h a' b'
    rw [suzukiTitsPoly_def h a' b', ha'pow, hb'pow, suzukiTitsPoly_def h a b]
    dsimp only [a', b']; field_simp

private def torusGraphIso (h : ℕ) (κ : (GaloisField 2 (2 * h + 1))ˣ) :
    suzukiTitsGraph h ≃g suzukiTitsGraph h :=
  glGraphIso h (TauCeti.Suzuki.torus h κ) (torus_preserves_directions h κ)

@[simp] private lemma torusGraphIso_zero (h : ℕ) (κ : (GaloisField 2 (2 * h + 1))ˣ) :
    torusGraphIso h κ 0 = 0 := glGraphIso_zero _ _ _

private lemma weyl_mulVec (h : ℕ) (x y z w : GaloisField 2 (2 * h + 1)) :
    (TauCeti.Suzuki.weyl h : Mat4 h) *ᵥ vec4 x y z w = vec4 w z y x := by
  rw [TauCeti.Suzuki.coe_weyl]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma weyl_preserves_directions (h : ℕ) :
    ∀ d ∈ suzukiTitsDirections h, ∃ u : (GaloisField 2 (2 * h + 1))ˣ,
      ∃ d' ∈ suzukiTitsDirections h,
        (TauCeti.Suzuki.weyl h : Mat4 h) *ᵥ d = (u : GaloisField 2 (2 * h + 1)) • d' := by
  intro d hd; rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
  · refine ⟨1, vec4 1 0 0 (suzukiTitsPoly h 0 0),
      (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨0, 0, rfl⟩), ?_⟩
    rw [weyl_mulVec]; simp
  · by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      refine ⟨1, vec4 0 0 0 1, (mem_suzukiTitsDirections_iff h _).mpr (Or.inl rfl), ?_⟩
      rw [weyl_mulVec]; simp
    · let w : GaloisField 2 (2 * h + 1) := suzukiTitsPoly h a b
      have hw : w ≠ 0 := fun hw0 ↦ hab ((suzukiTitsPoly_eq_zero_iff h a b).mp hw0)
      let uw : (GaloisField 2 (2 * h + 1))ˣ := Units.mk0 w hw
      refine ⟨uw, vec4 1 (b / w) (a / w) (suzukiTitsPoly h (b / w) (a / w)),
        (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨b / w, a / w, rfl⟩), ?_⟩
      rw [weyl_mulVec, smul_vec4, vec4_ext_iff]
      have huw : (uw : GaloisField 2 (2 * h + 1)) = w := rfl
      refine ⟨by change w = w * 1; rw [mul_one], by simp [huw, mul_div_cancel₀ _ hw],
        by simp [huw, mul_div_cancel₀ _ hw], ?_⟩
      change (1 : GaloisField 2 (2 * h + 1)) = w * suzukiTitsPoly h (b / w) (a / w)
      have htwo : (2 : GaloisField 2 (2 * h + 1)) = 0 := CharTwo.two_eq_zero
      have hthree : (3 : GaloisField 2 (2 * h + 1)) = 1 := by linear_combination htwo
      have hwσ0 : w ^ titsPow h ≠ 0 := pow_ne_zero _ hw
      have hw20 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
      have hpoly_div : w ^ (titsPow h + 2) * suzukiTitsPoly h (b / w) (a / w) =
          b ^ (titsPow h + 2) + w ^ titsPow h * a * b + w ^ 2 * a ^ titsPow h := by
        rw [suzukiTitsPoly_def, titsAutomorphism_apply, ← titsPow_def, div_pow, div_pow,
          pow_add w (titsPow h) 2, pow_add b (titsPow h) 2]; field_simp
      have hwσ : w ^ titsPow h = a ^ 2 * (titsAutomorphism h a) ^ 2 +
          titsAutomorphism h a * titsAutomorphism h b + b ^ 2 := by
        dsimp only [w]; rw [suzukiTitsPoly_def, titsPow_def, ← titsAutomorphism_apply, pow_add,
          ← titsAutomorphism_apply]
        simp only [map_add, map_mul, map_pow, titsAutomorphism_titsAutomorphism]
      have hid : b ^ (titsPow h + 2) + w ^ titsPow h * a * b + w ^ 2 * a ^ titsPow h =
          w ^ (titsPow h + 1) := by
        rw [pow_add b (titsPow h) 2, pow_succ w (titsPow h), hwσ]; dsimp only [w]
        rw [suzukiTitsPoly_def, titsPow_def, pow_add a (2 ^ (h + 1)) 2,
          ← titsAutomorphism_apply, ← titsAutomorphism_apply]; ring_nf; simp [htwo, hthree]
      have hmul_w : w ^ (titsPow h + 1) * (w * suzukiTitsPoly h (b / w) (a / w)) =
          w ^ (titsPow h + 1) * 1 := by
        rw [← mul_assoc, ← pow_succ, mul_one]; exact hpoly_div.trans hid
      exact (mul_left_cancel₀ (pow_ne_zero _ hw) hmul_w).symm

private def weylGraphIso (h : ℕ) : suzukiTitsGraph h ≃g suzukiTitsGraph h :=
  glGraphIso h (TauCeti.Suzuki.weyl h) (weyl_preserves_directions h)

@[simp] private lemma weylGraphIso_zero (h : ℕ) : weylGraphIso h 0 = 0 := glGraphIso_zero _ _ _

private lemma weyl_unipotent_self (h : ℕ) (a b : GaloisField 2 (2 * h + 1)) :
    (TauCeti.Suzuki.weyl h : Mat4 h) *ᵥ
      ((TauCeti.Suzuki.unipotent h a b : Mat4 h) *ᵥ vec4 1 a b (suzukiTitsPoly h a b)) =
      vec4 0 0 0 1 := by
  have htwo : (2 : GaloisField 2 (2 * h + 1)) = 0 := CharTwo.two_eq_zero
  have hfour : (4 : GaloisField 2 (2 * h + 1)) = 0 := by linear_combination 2 * htwo
  rw [unipotent_mulVec]
  have hc2 : (a * a ^ 2 ^ (h + 1) + b) * 1 + a ^ 2 ^ (h + 1) * a + b = 0 := by
    rw [← titsAutomorphism_apply]; ring_nf; simp [htwo]
  have hc3 : (a ^ 2 * a ^ 2 ^ (h + 1) + a * b + b ^ 2 ^ (h + 1)) * 1 +
      b * a + a * b + suzukiTitsPoly h a b = 0 := by
    rw [← titsAutomorphism_apply, ← titsAutomorphism_apply, suzukiTitsPoly_def, titsPow_def,
      pow_add, ← titsAutomorphism_apply]; ring_nf; simp [htwo, hfour]
  rw [mul_one, CharTwo.add_self_eq_zero a, hc2, hc3, weyl_mulVec]

private lemma linearIndependent_triple_e4 (h : ℕ) {d₁ d₂ : Vec4 h}
    (hd₁ : d₁ ∈ suzukiTitsDirections h) (hd₂ : d₂ ∈ suzukiTitsDirections h)
    (h1e : d₁ ≠ vec4 0 0 0 1) (h2e : d₂ ≠ vec4 0 0 0 1) (h12 : d₁ ≠ d₂) :
    LinearIndependent (GaloisField 2 (2 * h + 1)) ![d₁, d₂, vec4 0 0 0 1] := by
  rcases (mem_suzukiTitsDirections_iff h d₁).mp hd₁ with rfl | ⟨a₁, b₁, rfl⟩; · exact (h1e rfl).elim
  rcases (mem_suzukiTitsDirections_iff h d₂).mp hd₂ with rfl | ⟨a₂, b₂, rfl⟩; · exact (h2e rfl).elim
  have hab : ¬ (a₁ = a₂ ∧ b₁ = b₂) := fun ⟨ha, hb⟩ ↦ h12 (by rw [ha, hb])
  refine linearIndependent_fin3 _ _ _ fun c₀ c₁ c₂ hsum ↦ ?_
  have hc01 : c₀ = c₁ := CharTwo.add_eq_zero.mp (by simpa using congrFun hsum 0)
  have h1 : c₀ * (a₁ + a₂) = 0 := by
    have h1' : c₀ * a₁ + c₁ * a₂ = 0 := by simpa using congrFun hsum 1
    rw [← hc01] at h1'; linear_combination h1'
  have h2 : c₀ * (b₁ + b₂) = 0 := by
    have h2' : c₀ * b₁ + c₁ * b₂ = 0 := by simpa using congrFun hsum 2
    rw [← hc01] at h2'; linear_combination h2'
  have hc0 : c₀ = 0 := by
    by_cases ha : a₁ = a₂
    · exact (mul_eq_zero.mp h2).resolve_right (CharTwo.add_eq_zero.not.mpr fun hb ↦ hab ⟨ha, hb⟩)
    · exact (mul_eq_zero.mp h1).resolve_right (CharTwo.add_eq_zero.not.mpr ha)
  have hc1 : c₁ = 0 := hc01.symm.trans hc0
  have hc2 : c₂ = 0 := by
    have h3 : c₀ * suzukiTitsPoly h a₁ b₁ + c₁ * suzukiTitsPoly h a₂ b₂ + c₂ = 0 := by
      simpa using congrFun hsum 3
    simpa [hc0, hc1] using h3
  exact ⟨hc0, hc1, hc2⟩

private lemma gl_smul_ne_e4 {h : ℕ} (M : GL (Fin 4) (GaloisField 2 (2 * h + 1)))
    (hMinj : Function.Injective (fun v : Vec4 h ↦ (M : Mat4 h) *ᵥ v))
    {d d₃ d' : Vec4 h} (hd : d ∈ suzukiTitsDirections h) (hd₃ : d₃ ∈ suzukiTitsDirections h)
    (hne : d ≠ d₃) (u : (GaloisField 2 (2 * h + 1))ˣ)
    (hMd₃ : (M : Mat4 h) *ᵥ d₃ = vec4 0 0 0 1)
    (hMd : (M : Mat4 h) *ᵥ d = (u : GaloisField 2 (2 * h + 1)) • d') :
    d' ≠ vec4 0 0 0 1 := by
  rintro rfl
  have heq : (M : Mat4 h) *ᵥ d = (M : Mat4 h) *ᵥ ((u : GaloisField 2 (2 * h + 1)) • d₃) := by
    rw [Matrix.mulVec_smul, hMd₃, hMd]
  exact hne ((smul_eq_smul_iff_of_mem_suzukiTitsDirections hd hd₃ 1 u).mp
    (by simpa using hMinj heq)).2

/-- Any three pairwise distinct elements of `suzukiTitsDirections h` are linearly independent
over `GaloisField 2 (2 * h + 1)`. -/
theorem linearIndependent_triple_of_mem_suzukiTitsDirections (h : ℕ)
    {d₁ d₂ d₃ : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hd₁ : d₁ ∈ suzukiTitsDirections h) (hd₂ : d₂ ∈ suzukiTitsDirections h)
    (hd₃ : d₃ ∈ suzukiTitsDirections h)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃) :
    LinearIndependent (GaloisField 2 (2 * h + 1)) ![d₁, d₂, d₃] := by
  rcases (mem_suzukiTitsDirections_iff h d₃).mp hd₃ with rfl | ⟨a₃, b₃, rfl⟩
  · exact linearIndependent_triple_e4 h hd₁ hd₂ h13 h23 h12
  · let M : GL (Fin 4) (GaloisField 2 (2 * h + 1)) :=
      TauCeti.Suzuki.weyl h * TauCeti.Suzuki.unipotent h a₃ b₃
    have hMd₃ : (M : Mat4 h) *ᵥ vec4 1 a₃ b₃ (suzukiTitsPoly h a₃ b₃) = vec4 0 0 0 1 := by
      dsimp only [M]; rw [Units.val_mul, ← Matrix.mulVec_mulVec, weyl_unipotent_self]
    have hMpres : ∀ d ∈ suzukiTitsDirections h, ∃ u : (GaloisField 2 (2 * h + 1))ˣ,
        ∃ d' ∈ suzukiTitsDirections h,
          (M : Mat4 h) *ᵥ d = (u : GaloisField 2 (2 * h + 1)) • d' := by
      intro d hd
      obtain ⟨u₁, d₁', hd₁', h1⟩ := unipotent_preserves_directions h a₃ b₃ d hd
      obtain ⟨u₂, d₂', hd₂', h2⟩ := weyl_preserves_directions h d₁' hd₁'
      exact ⟨u₁ * u₂, d₂', hd₂', by dsimp only [M]; rw [Units.val_mul, ← Matrix.mulVec_mulVec,
        h1, Matrix.mulVec_smul, h2, smul_smul, Units.val_mul]⟩
    obtain ⟨u₁, d₁', hd₁', hMd₁⟩ := hMpres d₁ hd₁
    obtain ⟨u₂, d₂', hd₂', hMd₂⟩ := hMpres d₂ hd₂
    have hMinj := gl_mulVec_injective h M
    have hd₁'e := gl_smul_ne_e4 M hMinj hd₁ hd₃ h13 u₁ hMd₃ hMd₁
    have hd₂'e := gl_smul_ne_e4 M hMinj hd₂ hd₃ h23 u₂ hMd₃ hMd₂
    have hd₁'d₂' : d₁' ≠ d₂' := by
      rintro rfl
      have heq : (M : Mat4 h) *ᵥ ((u₁⁻¹ : (GaloisField 2 (2 * h + 1))ˣ) • d₁) =
          (M : Mat4 h) *ᵥ ((u₂⁻¹ : (GaloisField 2 (2 * h + 1))ˣ) • d₂) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hMd₁, hMd₂, Units.smul_def, Units.smul_def,
          smul_smul, smul_smul, Units.inv_mul, Units.inv_mul, one_smul]
      exact h12 ((smul_eq_smul_iff_of_mem_suzukiTitsDirections hd₁ hd₂ u₁⁻¹ u₂⁻¹).mp (hMinj heq)).2
    have hli' := linearIndependent_triple_e4 h hd₁' hd₂' hd₁'e hd₂'e hd₁'d₂'
    refine linearIndependent_fin3 _ _ _ fun c₀ c₁ c₂ hsum ↦ ?_
    have hsum' : (c₀ * u₁) • d₁' + (c₁ * u₂) • d₂' + c₂ • (vec4 0 0 0 1 : Vec4 h) = 0 := by
      have hM0 := congrArg (fun v : Vec4 h ↦ (M : Mat4 h) *ᵥ v) hsum
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hMd₁, hMd₂, hMd₃, smul_smul, smul_smul] at hM0
      exact hM0
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_linearIndependent_fin3 hli' hsum'
    exact ⟨(mul_eq_zero.mp h0).resolve_right u₁.ne_zero,
      (mul_eq_zero.mp h1).resolve_right u₂.ne_zero, h2⟩

private lemma exists_iso_zero_e4_of_adj (h : ℕ) {u v : Vec4 h}
    (huv : (suzukiTitsGraph h).Adj u v) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u = 0 ∧ φ v = e4 := by
  rw [suzukiTitsGraph_adj_iff] at huv; rcases huv with ⟨c, d, hd, hsum⟩
  let φ₁ := translationGraphIso h u
  have hφ₁u : φ₁ u = 0 := by dsimp only [φ₁]; rw [translationGraphIso_apply, add_self_eq_zero_vec]
  have hφ₁v : φ₁ v = (c : GaloisField 2 (2 * h + 1)) • d := by
    dsimp only [φ₁]; rw [translationGraphIso_apply, add_comm v u, hsum]
  obtain ⟨φ₂, hφ₂0, hφ₂_smul⟩ : ∃ φ₂ : suzukiTitsGraph h ≃g suzukiTitsGraph h,
      φ₂ 0 = 0 ∧ ∀ t : GaloisField 2 (2 * h + 1), φ₂ (t • d) = t • e4 := by
    rcases (mem_suzukiTitsDirections_iff h d).mp hd with rfl | ⟨a, b, rfl⟩
    · exact ⟨SimpleGraph.Iso.refl, rfl, fun _ ↦ rfl⟩
    · refine ⟨(unipotentGraphIso h a b).trans (weylGraphIso h), by simp, fun t ↦ ?_⟩
      simp only [iso_trans_apply, weylGraphIso, unipotentGraphIso, glGraphIso_apply,
        Matrix.mulVec_smul]
      rw [weyl_unipotent_self]; rfl
  refine ⟨(φ₁.trans φ₂).trans (torusGraphIso h c), by simp [hφ₁u, hφ₂0], ?_⟩
  rw [iso_trans_apply, iso_trans_apply, hφ₁v, hφ₂_smul, torusGraphIso, glGraphIso_apply,
    e4_def, smul_vec4, torus_mulVec]; simp [c.ne_zero]

/-- `suzukiTitsGraph h` is arc-transitive: its automorphism group acts transitively on
ordered pairs of adjacent vertices. -/
theorem arcTransitive_suzukiTitsGraph (h : ℕ)
    {u₁ v₁ u₂ v₂ : Fin 4 → GaloisField 2 (2 * h + 1)}
    (h₁ : (suzukiTitsGraph h).Adj u₁ v₁) (h₂ : (suzukiTitsGraph h).Adj u₂ v₂) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  obtain ⟨φ₁, hφ₁u, hφ₁v⟩ := exists_iso_zero_e4_of_adj h h₁
  obtain ⟨φ₂, hφ₂u, hφ₂v⟩ := exists_iso_zero_e4_of_adj h h₂
  exact ⟨φ₁.trans φ₂.symm, by simp [hφ₁u, ← hφ₂u], by simp [hφ₁v, ← hφ₂v]⟩

private lemma exists_iso_e3_of_z_ne_zero (h : ℕ) {z : GaloisField 2 (2 * h + 1)} (hz : z ≠ 0) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ 0 = 0 ∧ φ (vec4 0 0 z 0) = e3 := by
  let κval : GaloisField 2 (2 * h + 1) := z ^ (2 ^ (h + 1) + 1)
  have hκval : κval ≠ 0 := pow_ne_zero _ hz
  let κ : (GaloisField 2 (2 * h + 1))ˣ := Units.mk0 κval hκval
  refine ⟨torusGraphIso h κ, by simp, ?_⟩
  rw [torusGraphIso, glGraphIso_apply, torus_mulVec, e3_def]
  simp only [mul_zero, vec4_ext_iff, true_and, and_true]
  have hpow : κval ^ 2 ^ (h + 1) = z * κval := by
    rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := h + 1)), pow_succ, pow_titsAddOne_titsSubOne]
  have hκ : (κ : GaloisField 2 (2 * h + 1)) = κval := rfl
  rw [hκ, hpow]; field_simp

private lemma exists_iso_e3_of_x_zero (h : ℕ)
    {y z u : GaloisField 2 (2 * h + 1)} (hyz : ¬ (y = 0 ∧ z = 0)) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ 0 = 0 ∧ φ (vec4 0 y z u) = e3 := by
  by_cases hy : y = 0
  · subst hy; have hz : z ≠ 0 := fun hz ↦ hyz ⟨rfl, hz⟩
    obtain ⟨φ₂, hφ₂0, hφ₂z⟩ := exists_iso_e3_of_z_ne_zero h hz
    refine ⟨(unipotentGraphIso h (u / z) 0).trans φ₂, by simp [hφ₂0], ?_⟩
    rw [iso_trans_apply, unipotentGraphIso, glGraphIso_apply, unipotent_mulVec]
    have h3 : (u / z) * z + u = 0 := by rw [div_mul_cancel₀ _ hz, CharTwo.add_self_eq_zero]
    simpa [h3] using hφ₂z
  · let a : GaloisField 2 (2 * h + 1) := (titsAutomorphism h).symm (z / y)
    let c : GaloisField 2 (2 * h + 1) := (a * z + u) / y
    have htwo : (2 : GaloisField 2 (2 * h + 1)) = 0 := CharTwo.two_eq_zero
    have haσ : a ^ 2 ^ (h + 1) = z / y := by
      rw [← titsAutomorphism_apply]; exact (titsAutomorphism h).apply_symm_apply (z / y)
    have hc2 : a ^ 2 ^ (h + 1) * y + z = 0 := by
      rw [haσ, div_mul_cancel₀ _ hy, CharTwo.add_self_eq_zero]
    have hc3 : c * y + a * z + u = 0 := by
      dsimp only [c]; rw [div_mul_cancel₀ _ hy]; ring_nf; simp [htwo]
    obtain ⟨φ₂, hφ₂0, hφ₂y⟩ := exists_iso_e3_of_z_ne_zero h hy
    refine ⟨((unipotentGraphIso h a c).trans (weylGraphIso h)).trans φ₂, by simp [hφ₂0], ?_⟩
    simp only [iso_trans_apply, weylGraphIso, unipotentGraphIso, glGraphIso_apply,
      unipotent_mulVec, mul_zero, zero_add, hc2, hc3, weyl_mulVec]; exact hφ₂y

private lemma exists_iso_zero_e3_of_not_adj (h : ℕ) {u v : Vec4 h}
    (hne : u ≠ v) (huv : ¬ (suzukiTitsGraph h).Adj u v) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u = 0 ∧ φ v = e3 := by
  let φ₁ := translationGraphIso h u
  have hφ₁u : φ₁ u = 0 := by dsimp only [φ₁]; rw [translationGraphIso_apply, add_self_eq_zero_vec]
  let w : Vec4 h := φ₁ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hne (by
    calc u = u + 0 := (add_zero u).symm
      _ = u + (v + u) := by rw [← hw0]; rfl
      _ = v := by rw [add_comm v u, ← add_assoc, add_self_eq_zero_vec h u, zero_add])
  have hnot_adj : ¬ (suzukiTitsGraph h).Adj 0 w := by
    rw [← hφ₁u]; exact fun hadj ↦ huv (φ₁.map_rel_iff.mp hadj)
  set x := w 0; set y := w 1; set z := w 2; set w' := w 3
  have hw_eq : w = vec4 x y z w' := eq_vec4 w
  by_cases hx : x = 0
  · have hyz : ¬ (y = 0 ∧ z = 0) := by
      rintro ⟨hy, hz⟩
      have hw' : w' ≠ 0 := fun hw'0 ↦
        hw_ne (hw_eq.trans ((vec4_eq_zero_iff x y z w').mpr ⟨hx, hy, hz, hw'0⟩))
      apply hnot_adj
      refine ⟨Units.mk0 w' hw', vec4 0 0 0 1,
        (mem_suzukiTitsDirections_iff h _).mpr (Or.inl rfl), ?_⟩
      rw [zero_add, hw_eq]; simp [hx, hy, hz]
    obtain ⟨φ₂, hφ₂0, hφ₂w⟩ := exists_iso_e3_of_x_zero h hyz
    refine ⟨φ₁.trans φ₂, by simp [hφ₁u, hφ₂0], ?_⟩
    rw [iso_trans_apply]; change φ₂ w = e3; rw [hw_eq, hx]; exact hφ₂w
  · let a₀ : GaloisField 2 (2 * h + 1) := y / x
    let b₀ : GaloisField 2 (2 * h + 1) := z / x
    have htwo : (2 : GaloisField 2 (2 * h + 1)) = 0 := CharTwo.two_eq_zero
    have hthree : (3 : GaloisField 2 (2 * h + 1)) = 1 := by linear_combination htwo
    have hxσ : titsAutomorphism h x ≠ 0 :=
      (map_ne_zero_iff (titsAutomorphism h) (titsAutomorphism_injective h)).mpr hx
    have hc1 : a₀ * x + y = 0 := by
      dsimp only [a₀]; rw [div_mul_cancel₀ _ hx, CharTwo.add_self_eq_zero]
    have hc2 : (a₀ * a₀ ^ 2 ^ (h + 1) + b₀) * x + a₀ ^ 2 ^ (h + 1) * y + z = 0 := by
      rw [← titsAutomorphism_apply (h := h) a₀]; dsimp only [a₀, b₀]; rw [map_div₀]
      field_simp; ring_nf; simp [htwo]
    set u₁ := (a₀ ^ 2 * a₀ ^ 2 ^ (h + 1) + a₀ * b₀ + b₀ ^ 2 ^ (h + 1)) * x + b₀ * y + a₀ * z + w'
    have hu₁ : u₁ ≠ 0 := by
      intro hu₁0
      have hw'eq : w' = x * suzukiTitsPoly h a₀ b₀ := by
        have hsub : w' = (a₀ ^ 2 * a₀ ^ 2 ^ (h + 1) + a₀ * b₀ + b₀ ^ 2 ^ (h + 1)) * x +
            b₀ * y + a₀ * z := (CharTwo.add_eq_zero.mp hu₁0).symm
        rw [hsub, ← titsAutomorphism_apply (h := h) a₀, ← titsAutomorphism_apply (h := h) b₀,
          suzukiTitsPoly_def, titsPow_def, pow_add, ← titsAutomorphism_apply (h := h) a₀]
        dsimp only [a₀, b₀]; rw [map_div₀, map_div₀]; field_simp; ring_nf; simp [hthree]
      apply hnot_adj
      refine ⟨Units.mk0 x hx, vec4 1 a₀ b₀ (suzukiTitsPoly h a₀ b₀),
        (mem_suzukiTitsDirections_iff h _).mpr (Or.inr ⟨a₀, b₀, rfl⟩), ?_⟩
      rw [zero_add, hw_eq, smul_vec4, vec4_ext_iff]
      exact ⟨by simp, by simp [a₀, mul_div_cancel₀ _ hx], by simp [b₀, mul_div_cancel₀ _ hx], hw'eq⟩
    let c₁ : GaloisField 2 (2 * h + 1) := (titsAutomorphism h).symm (u₁ / x)
    have hc₁ : c₁ ≠ 0 := fun hc₁0 ↦ hu₁ ((div_eq_zero_iff.mp (by
      have h0 := congrArg (titsAutomorphism h) hc₁0
      rwa [(titsAutomorphism h).apply_symm_apply, map_zero] at h0)).resolve_right hx)
    have hc3 : c₁ ^ 2 ^ (h + 1) * x + u₁ = 0 := by
      rw [← titsAutomorphism_apply, (titsAutomorphism h).apply_symm_apply,
        div_mul_cancel₀ _ hx, CharTwo.add_self_eq_zero]
    obtain ⟨φ₄, hφ₄0, hφ₄e3⟩ := exists_iso_e3_of_x_zero h (y := c₁ * x) (z := 0) (u := x)
      (fun ⟨hcx, _⟩ ↦ mul_ne_zero hc₁ hx hcx)
    refine ⟨((φ₁.trans (unipotentGraphIso h a₀ b₀)).trans
      ((unipotentGraphIso h 0 c₁).trans (weylGraphIso h))).trans φ₄, by simp [hφ₁u, hφ₄0], ?_⟩
    simp only [iso_trans_apply, unipotentGraphIso, weylGraphIso, glGraphIso_apply]
    change φ₄ ((TauCeti.Suzuki.weyl h : Mat4 h) *ᵥ ((TauCeti.Suzuki.unipotent h 0 c₁ : Mat4 h) *ᵥ
      ((TauCeti.Suzuki.unipotent h a₀ b₀ : Mat4 h) *ᵥ w))) = e3
    rw [hw_eq, unipotent_mulVec, hc1, hc2, unipotent_mulVec]
    simp only [zero_mul, add_zero, zero_add, mul_zero, zero_pow (Nat.succ_ne_zero _), weyl_mulVec]
    rw [hc3]; exact hφ₄e3

/-- `suzukiTitsGraph h` is co-arc-transitive: its automorphism group acts transitively on
ordered pairs of distinct non-adjacent vertices. -/
theorem coArcTransitive_suzukiTitsGraph (h : ℕ)
    {u₁ v₁ u₂ v₂ : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hne₁ : u₁ ≠ v₁) (h₁ : ¬ (suzukiTitsGraph h).Adj u₁ v₁)
    (hne₂ : u₂ ≠ v₂) (h₂ : ¬ (suzukiTitsGraph h).Adj u₂ v₂) :
    ∃ φ : suzukiTitsGraph h ≃g suzukiTitsGraph h, φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  obtain ⟨φ₁, hφ₁u, hφ₁v⟩ := exists_iso_zero_e3_of_not_adj h hne₁ h₁
  obtain ⟨φ₂, hφ₂u, hφ₂v⟩ := exists_iso_zero_e3_of_not_adj h hne₂ h₂
  exact ⟨φ₁.trans φ₂.symm, by simp [hφ₁u, ← hφ₂u], by simp [hφ₁v, ← hφ₂v]⟩

/-! ### 5. Clique decomposition `𝒞` and structural properties (a)--(d) -/

/-- The affine line `{x₀ + t • d : t ∈ 𝔽_q}` through `x₀` in direction `d`. -/
def suzukiTitsLine (h : ℕ) (x₀ d : Fin 4 → GaloisField 2 (2 * h + 1)) :
    Finset (Fin 4 → GaloisField 2 (2 * h + 1)) :=
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  Finset.univ.image (fun t : GaloisField 2 (2 * h + 1) ↦ x₀ + t • d)

/-- Definitional unfolding of `suzukiTitsLine`. -/
theorem suzukiTitsLine_def (h : ℕ) (x₀ d : Fin 4 → GaloisField 2 (2 * h + 1)) :
    suzukiTitsLine h x₀ d =
      let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
      let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
      Finset.univ.image (fun t : GaloisField 2 (2 * h + 1) ↦ x₀ + t • d) := rfl

/-- Membership characterization for `suzukiTitsLine h x₀ d`. -/
@[simp] theorem mem_suzukiTitsLine_iff (h : ℕ) (x₀ d y : Fin 4 → GaloisField 2 (2 * h + 1)) :
    y ∈ suzukiTitsLine h x₀ d ↔ ∃ t : GaloisField 2 (2 * h + 1), x₀ + t • d = y := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [suzukiTitsLine]; rw [Finset.mem_image]; simp

/-- The base point `x₀` belongs to `suzukiTitsLine h x₀ d`. -/
theorem self_mem_suzukiTitsLine (h : ℕ) (x₀ d : Fin 4 → GaloisField 2 (2 * h + 1)) :
    x₀ ∈ suzukiTitsLine h x₀ d := (mem_suzukiTitsLine_iff h x₀ d x₀).mpr ⟨0, by simp⟩

/-- Shifting the base point along `suzukiTitsLine h x₀ d` yields the same line. -/
theorem suzukiTitsLine_eq_of_mem {h : ℕ} {x₀ x₁ d : Fin 4 → GaloisField 2 (2 * h + 1)}
    (hx₁ : x₁ ∈ suzukiTitsLine h x₀ d) : suzukiTitsLine h x₀ d = suzukiTitsLine h x₁ d := by
  rcases (mem_suzukiTitsLine_iff h x₀ d x₁).mp hx₁ with ⟨t₀, rfl⟩
  ext y; simp only [mem_suzukiTitsLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t - t₀, by rw [← ht, sub_smul]; abel⟩,
    fun ⟨t, ht⟩ ↦ ⟨t₀ + t, by rw [← ht, add_smul, add_assoc]⟩⟩

/-- The collection `𝒞` of special affine lines in `𝔽_q^4` (`q = 2 ^ (2 * h + 1)`). -/
def suzukiTitsCliques (h : ℕ) : Finset (Finset (Fin 4 → GaloisField 2 (2 * h + 1))) :=
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  (Finset.univ ×ˢ suzukiTitsDirections h).image (fun p ↦ suzukiTitsLine h p.1 p.2)

/-- Definitional unfolding of `suzukiTitsCliques`. -/
theorem suzukiTitsCliques_def (h : ℕ) :
    suzukiTitsCliques h =
      let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
      let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
      (Finset.univ ×ˢ suzukiTitsDirections h).image (fun p ↦ suzukiTitsLine h p.1 p.2) := rfl

/-- Membership characterization for `suzukiTitsCliques h`. -/
theorem mem_suzukiTitsCliques_iff (h : ℕ)
    (C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))) :
    C ∈ suzukiTitsCliques h ↔ ∃ x₀ : Fin 4 → GaloisField 2 (2 * h + 1),
      ∃ d ∈ suzukiTitsDirections h, C = suzukiTitsLine h x₀ d := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [suzukiTitsCliques]; rw [Finset.mem_image]; constructor
  · rintro ⟨⟨x₀, d⟩, hxd, rfl⟩; exact ⟨x₀, d, (Finset.mem_product.mp hxd).2, rfl⟩
  · rintro ⟨x₀, d, hd, rfl⟩; exact ⟨(x₀, d), Finset.mem_product.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

/-- Any line `suzukiTitsLine h x₀ d` with `d ≠ 0` has cardinality `q = 2 ^ (2 * h + 1)`. -/
theorem card_suzukiTitsLine (h : ℕ) (x₀ : Fin 4 → GaloisField 2 (2 * h + 1))
    {d : Fin 4 → GaloisField 2 (2 * h + 1)} (hd : d ≠ 0) :
    (suzukiTitsLine h x₀ d).card = 2 ^ (2 * h + 1) := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  dsimp only [suzukiTitsLine]
  have hinj : Function.Injective (fun t : GaloisField 2 (2 * h + 1) ↦ x₀ + t • d) := fun t₁ t₂ ht ↦
    sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact add_left_cancel ht)).resolve_right hd)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))

/-- Every clique `C ∈ suzukiTitsCliques h` has cardinality `q = 2 ^ (2 * h + 1)`. -/
theorem card_of_mem_suzukiTitsCliques (h : ℕ)
    {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hC : C ∈ suzukiTitsCliques h) :
    C.card = 2 ^ (2 * h + 1) := by
  rcases (mem_suzukiTitsCliques_iff h C).mp hC with ⟨x₀, d, hd, rfl⟩
  exact card_suzukiTitsLine h x₀ (ne_zero_of_mem_suzukiTitsDirections hd)

/-- Every `C ∈ suzukiTitsCliques h` is a `2 ^ (2 * h + 1)`-clique in `suzukiTitsGraph h`. -/
theorem isNClique_of_mem_suzukiTitsCliques (h : ℕ)
    {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hC : C ∈ suzukiTitsCliques h) :
    (suzukiTitsGraph h).IsNClique (2 ^ (2 * h + 1)) C := by
  refine ⟨?_, card_of_mem_suzukiTitsCliques h hC⟩
  rcases (mem_suzukiTitsCliques_iff h C).mp hC with ⟨x₀, d, hd, rfl⟩
  intro x hx y hy hxy
  rcases (mem_suzukiTitsLine_iff h x₀ d x).mp hx with ⟨t₁, rfl⟩
  rcases (mem_suzukiTitsLine_iff h x₀ d y).mp hy with ⟨t₂, rfl⟩
  have ht12 : t₁ + t₂ ≠ 0 := fun h0 ↦ hxy (by rw [CharTwo.add_eq_zero.mp h0])
  rw [suzukiTitsGraph_adj_iff]; refine ⟨Units.mk0 (t₁ + t₂) ht12, d, hd, ?_⟩
  calc (x₀ + t₁ • d) + (x₀ + t₂ • d) = (x₀ + x₀) + (t₁ + t₂) • d := by rw [add_smul]; abel
    _ = (Units.mk0 (t₁ + t₂) ht12 : GaloisField 2 (2 * h + 1)) • d := by
        rw [add_self_eq_zero_vec h x₀, zero_add]; rfl

/-- Each `C ∈ suzukiTitsCliques h` is the point set of a 1-dimensional `AffineSubspace` of
`Fin 4 → GaloisField 2 (2 * h + 1)`. -/
theorem exists_affineSubspace_of_mem_suzukiTitsCliques (h : ℕ)
    {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hC : C ∈ suzukiTitsCliques h) :
    ∃ L : AffineSubspace (GaloisField 2 (2 * h + 1)) (Fin 4 → GaloisField 2 (2 * h + 1)),
      (C : Set (Fin 4 → GaloisField 2 (2 * h + 1))) = L ∧
        Module.finrank (GaloisField 2 (2 * h + 1)) L.direction = 1 := by
  rcases (mem_suzukiTitsCliques_iff h C).mp hC with ⟨x₀, d, hd, rfl⟩
  refine ⟨AffineSubspace.mk' x₀ (Submodule.span (GaloisField 2 (2 * h + 1)) {d}), ?_, ?_⟩
  · ext y; rw [Finset.mem_coe, mem_suzukiTitsLine_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, add_sub_cancel_left]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel]⟩⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (ne_zero_of_mem_suzukiTitsDirections hd)

/-- Every pair of adjacent vertices in `suzukiTitsGraph h` belongs to a unique clique in
`suzukiTitsCliques h`. -/
theorem existsUnique_clique_of_adj (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)} (hxy : (suzukiTitsGraph h).Adj x y) :
    ∃! C ∈ suzukiTitsCliques h, x ∈ C ∧ y ∈ C := by
  have hne : x ≠ y := (suzukiTitsGraph h).ne_of_adj hxy
  rw [suzukiTitsGraph_adj_iff] at hxy; rcases hxy with ⟨c, d, hd, hsum⟩
  refine ⟨suzukiTitsLine h x d,
    ⟨(mem_suzukiTitsCliques_iff h _).mpr ⟨x, d, hd, rfl⟩, self_mem_suzukiTitsLine h x d,
      (mem_suzukiTitsLine_iff h x d y).mpr ⟨c, by
        rw [← hsum, ← add_assoc, add_self_eq_zero_vec h x, zero_add]⟩⟩,
    ?_⟩
  rintro C' ⟨hC', hxC', hyC'⟩
  rcases (mem_suzukiTitsCliques_iff h C').mp hC' with ⟨x₀, d', hd', rfl⟩
  rw [suzukiTitsLine_eq_of_mem hxC'] at hyC' ⊢
  rcases (mem_suzukiTitsLine_iff h x d' y).mp hyC' with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by rintro rfl; exact hne (by simpa using ht)
  have hsmul : (Units.mk0 t ht0 : GaloisField 2 (2 * h + 1)) • d' =
      (c : GaloisField 2 (2 * h + 1)) • d := by
    change t • d' = (c : GaloisField 2 (2 * h + 1)) • d
    rw [← hsum, ← ht, ← add_assoc, add_self_eq_zero_vec h x, zero_add]
  rw [((smul_eq_smul_iff_of_mem_suzukiTitsDirections hd' hd _ _).mp hsmul).2]

/-- Distinct cliques in `suzukiTitsCliques h` intersect in at most one vertex
(edge-disjointness). -/
theorem card_inter_le_one_of_mem_suzukiTitsCliques (h : ℕ)
    [DecidableEq (GaloisField 2 (2 * h + 1))]
    {C₁ C₂ : Finset (Fin 4 → GaloisField 2 (2 * h + 1))}
    (hC₁ : C₁ ∈ suzukiTitsCliques h) (hC₂ : C₂ ∈ suzukiTitsCliques h) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).card ≤ 1 := by
  rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy; rw [Finset.mem_inter] at hx hy
  obtain ⟨_, _, huniq⟩ := existsUnique_clique_of_adj h
    ((isNClique_of_mem_suzukiTitsCliques h hC₁).isClique hx.1 hy.1 hxy)
  exact hne ((huniq C₁ ⟨hC₁, hx.1, hy.1⟩).trans (huniq C₂ ⟨hC₂, hx.2, hy.2⟩).symm)

/-- Every vertex `v` belongs to `q ^ 2 + 1` cliques of `suzukiTitsCliques h` (part (b),
clique count). -/
theorem card_cliques_containing_vertex (h : ℕ)
    [DecidableEq (GaloisField 2 (2 * h + 1))]
    (v : Fin 4 → GaloisField 2 (2 * h + 1)) :
    ((suzukiTitsCliques h).filter (fun C ↦ v ∈ C)).card = (2 ^ (2 * h + 1)) ^ 2 + 1 := by
  let f : Vec4 h → Finset (Vec4 h) := fun d ↦ suzukiTitsLine h v d
  have hfilter :
      (suzukiTitsCliques h).filter (fun C ↦ v ∈ C) = (suzukiTitsDirections h).image f := by
    ext C; simp only [Finset.mem_filter, Finset.mem_image, mem_suzukiTitsCliques_iff, f]
    exact ⟨by rintro ⟨⟨x₀, d, hd, rfl⟩, hv⟩; exact ⟨d, hd, (suzukiTitsLine_eq_of_mem hv).symm⟩,
      by rintro ⟨d, hd, rfl⟩; exact ⟨⟨v, d, hd, rfl⟩, self_mem_suzukiTitsLine h v d⟩⟩
  have hinj : Set.InjOn f (suzukiTitsDirections h) := by
    intro d₁ hd₁ d₂ hd₂ h12
    have hv1 : v + (1 : GaloisField 2 (2 * h + 1)) • d₁ ∈ f d₂ := by
      rw [← h12]; exact (mem_suzukiTitsLine_iff h v d₁ _).mpr ⟨1, rfl⟩
    rcases (mem_suzukiTitsLine_iff h v d₂ _).mp hv1 with ⟨t, ht⟩
    have hsmul : t • d₂ = (1 : GaloisField 2 (2 * h + 1)) • d₁ := by
      calc t • d₂ = (v + v) + t • d₂ := by rw [add_self_eq_zero_vec h v, zero_add]
        _ = (v + (1 : GaloisField 2 (2 * h + 1)) • d₁) + v := by rw [← ht]; abel
        _ = (1 : GaloisField 2 (2 * h + 1)) • d₁ := by
            rw [add_comm _ v, ← add_assoc, add_self_eq_zero_vec h v, zero_add]
    have ht0 : t ≠ 0 := fun ht0 ↦ zero_notMem_suzukiTitsDirections h (by
      rw [ht0, zero_smul, one_smul] at hsmul; exact hsmul ▸ hd₁)
    exact ((smul_eq_smul_iff_of_mem_suzukiTitsDirections hd₂ hd₁
      (Units.mk0 t ht0) 1).mp hsmul).2.symm
  rw [hfilter, Finset.card_image_of_injOn hinj, card_suzukiTitsDirections]

/-- Cardinality of `suzukiTitsCliques h`: `|𝒞| = q ^ 5 + q ^ 3` where `q = 2 ^ (2 * h + 1)`
(part (a)). -/
theorem card_suzukiTitsCliques (h : ℕ) :
    (suzukiTitsCliques h).card = (2 ^ (2 * h + 1)) ^ 5 + (2 ^ (2 * h + 1)) ^ 3 := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * h + 1)) := Classical.decEq _
  let q := 2 ^ (2 * h + 1)
  have hFq_card : Fintype.card (GaloisField 2 (2 * h + 1)) = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hVq_card : Fintype.card (Vec4 h) = q ^ 4 := by simp [hFq_card]
  have hdouble : (suzukiTitsCliques h).card * q = q ^ 4 * (q ^ 2 + 1) := by
    calc (suzukiTitsCliques h).card * q = ∑ _C ∈ suzukiTitsCliques h, q := by simp
      _ = ∑ C ∈ suzukiTitsCliques h, C.card :=
          Finset.sum_congr rfl fun C hC ↦ (card_of_mem_suzukiTitsCliques h hC).symm
      _ = ∑ C ∈ suzukiTitsCliques h, ∑ v : Vec4 h, if v ∈ C then 1 else 0 :=
          Finset.sum_congr rfl fun C _ ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : Vec4 h, ∑ C ∈ suzukiTitsCliques h, if v ∈ C then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Vec4 h, ((suzukiTitsCliques h).filter (fun C ↦ v ∈ C)).card :=
          Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
      _ = ∑ _v : Vec4 h, (q ^ 2 + 1) :=
          Finset.sum_congr rfl fun v _ ↦ card_cliques_containing_vertex h v
      _ = q ^ 4 * (q ^ 2 + 1) := by simp [hVq_card]
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _)
    (hdouble.trans (by ring : q ^ 4 * (q ^ 2 + 1) = (q ^ 5 + q ^ 3) * q))

/-- Every vertex in `suzukiTitsGraph h` has degree `(q ^ 2 + 1) * (q - 1)` where
`q = 2 ^ (2 * h + 1)` (part (b), degree). -/
theorem degree_suzukiTitsGraph (h : ℕ) (v : Fin 4 → GaloisField 2 (2 * h + 1))
    [Fintype ((suzukiTitsGraph h).neighborSet v)] :
    (suzukiTitsGraph h).degree v = ((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) := by
  classical
  let 𝒞v := (suzukiTitsCliques h).filter (fun C ↦ v ∈ C)
  have hdisj : Set.PairwiseDisjoint (𝒞v : Set (Finset (Vec4 h))) (fun C ↦ C.erase v) := by
    intro C₁ hC₁ C₂ hC₂ hne; rw [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
    change Disjoint (C₁.erase v) (C₂.erase v)
    rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [Finset.mem_erase] at hw₁ hw₂
    exact hw₁.1 (Finset.card_le_one.mp
      (card_inter_le_one_of_mem_suzukiTitsCliques h hC₁.1 hC₂.1 hne) w
      (Finset.mem_inter.mpr ⟨hw₁.2, hw₂.2⟩) v (Finset.mem_inter.mpr ⟨hC₁.2, hC₂.2⟩))
  have hunion : 𝒞v.biUnion (fun C ↦ C.erase v) = (suzukiTitsGraph h).neighborFinset v := by
    ext w; simp only [𝒞v, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨C, ⟨hC, hvC⟩, hne, hwC⟩
      exact (isNClique_of_mem_suzukiTitsCliques h hC).isClique hvC hwC hne.symm
    · intro hvw; obtain ⟨C, ⟨hC, hvC, hwC⟩, _⟩ := existsUnique_clique_of_adj h hvw
      exact ⟨C, ⟨hC, hvC⟩, (suzukiTitsGraph h).ne_of_adj hvw |>.symm, hwC⟩
  have hcard : ((suzukiTitsGraph h).neighborFinset v).card =
      ((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) := by
    rw [← hunion, Finset.card_biUnion hdisj]
    calc ∑ C ∈ 𝒞v, (C.erase v).card = ∑ _C ∈ 𝒞v, (2 ^ (2 * h + 1) - 1) :=
          Finset.sum_congr rfl fun C hC ↦ by
            rw [Finset.mem_filter] at hC
            rw [Finset.card_erase_of_mem hC.2, card_of_mem_suzukiTitsCliques h hC.1]
      _ = ((2 ^ (2 * h + 1)) ^ 2 + 1) * (2 ^ (2 * h + 1) - 1) := by
          simp [𝒞v, card_cliques_containing_vertex]
  rw [← SimpleGraph.card_neighborSet_eq_degree]; convert hcard using 1
  rw [← Set.toFinset_card]; rfl

/-- Every triangle (`3`-clique) in `suzukiTitsGraph h` is contained in some clique of
`suzukiTitsCliques h` (part (c)). -/
theorem exists_clique_of_isNClique_three (h : ℕ)
    {s : Finset (Fin 4 → GaloisField 2 (2 * h + 1))} (hs : (suzukiTitsGraph h).IsNClique 3 s) :
    ∃ C ∈ suzukiTitsCliques h, s ⊆ C := by
  classical
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩
  have hadj₁₂ := hs.isClique (by simp) (by simp) h12
  have hadj₂₃ := hs.isClique (by simp) (by simp) h23
  have hadj₃₁ := hs.isClique (by simp) (by simp) h13.symm
  rw [suzukiTitsGraph_adj_iff] at hadj₁₂ hadj₂₃ hadj₃₁
  rcases hadj₁₂ with ⟨c₁₂, d₁₂, hd₁₂, hsum₁₂⟩
  rcases hadj₂₃ with ⟨c₂₃, d₂₃, hd₂₃, hsum₂₃⟩
  rcases hadj₃₁ with ⟨c₃₁, d₃₁, hd₃₁, hsum₃₁⟩
  have hd_sum : (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ +
      (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ + (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁ = 0 := by
    calc (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ + (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ +
          (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁
        = (x₁ + x₂) + (x₂ + x₃) + (x₃ + x₁) := by rw [hsum₁₂, hsum₂₃, hsum₃₁]
      _ = (x₁ + x₁) + (x₂ + x₂) + (x₃ + x₃) := by abel
      _ = 0 := by simp [add_self_eq_zero_vec h]
  have hd_eq₁ : d₁₂ = d₂₃ := by
    by_contra hd12_ne
    by_cases hd13_eq : d₁₂ = d₃₁
    · have hli := linearIndependent_pair_of_mem_suzukiTitsDirections h hd₁₂ hd₂₃ hd12_ne
      exact c₂₃.ne_zero (eq_zero_of_linearIndependent_fin2 hli (by
        calc (c₁₂ + c₃₁ : GaloisField 2 (2 * h + 1)) • d₁₂ +
              (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃
            = (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ + (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ +
                (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁ := by rw [← hd13_eq, add_smul]; abel
          _ = 0 := hd_sum)).2
    · by_cases hd23_eq : d₂₃ = d₃₁
      · have hli := linearIndependent_pair_of_mem_suzukiTitsDirections h hd₁₂ hd₂₃ hd12_ne
        exact c₁₂.ne_zero (eq_zero_of_linearIndependent_fin2 hli (by
          calc (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ +
                (c₂₃ + c₃₁ : GaloisField 2 (2 * h + 1)) • d₂₃
              = (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ +
                  (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ +
                  (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁ := by rw [← hd23_eq, add_smul]; abel
            _ = 0 := hd_sum)).1
      · exact c₁₂.ne_zero (eq_zero_of_linearIndependent_fin3
          (linearIndependent_triple_of_mem_suzukiTitsDirections h
            hd₁₂ hd₂₃ hd₃₁ hd12_ne hd13_eq hd23_eq) hd_sum).1
  have hd_eq₂ : d₂₃ = d₃₁ := by
    by_contra hd23_ne
    have hli := linearIndependent_pair_of_mem_suzukiTitsDirections h hd₂₃ hd₃₁ hd23_ne
    exact c₃₁.ne_zero (eq_zero_of_linearIndependent_fin2 hli (by
      calc (c₁₂ + c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ +
            (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁
          = (c₁₂ : GaloisField 2 (2 * h + 1)) • d₁₂ + (c₂₃ : GaloisField 2 (2 * h + 1)) • d₂₃ +
              (c₃₁ : GaloisField 2 (2 * h + 1)) • d₃₁ := by rw [← hd_eq₁, add_smul]
        _ = 0 := hd_sum)).2
  refine ⟨suzukiTitsLine h x₁ d₁₂, (mem_suzukiTitsCliques_iff h _).mpr ⟨x₁, d₁₂, hd₁₂, rfl⟩, ?_⟩
  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy1 | hy2 | hy3
  · rw [hy1]; exact self_mem_suzukiTitsLine h x₁ d₁₂
  · rw [hy2]; exact (mem_suzukiTitsLine_iff h x₁ d₁₂ x₂).mpr ⟨c₁₂, by
      rw [← hsum₁₂, ← add_assoc, add_self_eq_zero_vec h x₁, zero_add]⟩
  · rw [hy3]; exact (mem_suzukiTitsLine_iff h x₁ d₁₂ x₃).mpr ⟨c₃₁, by
      rw [hd_eq₁, hd_eq₂, ← hsum₃₁, add_comm x₃ x₁, ← add_assoc,
        add_self_eq_zero_vec h x₁, zero_add]⟩

/-- The common neighborhood of two distinct vertices `x` and `y` in a clique
`C ∈ suzukiTitsCliques h` equals `C \ {x, y}`. -/
theorem commonNeighbors_adj_eq_sdiff (h : ℕ) [DecidableEq (GaloisField 2 (2 * h + 1))]
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)} {C : Finset (Fin 4 → GaloisField 2 (2 * h + 1))}
    (hC : C ∈ suzukiTitsCliques h) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    (suzukiTitsGraph h).commonNeighbors x y =
      (C \ {x, y} : Finset (Fin 4 → GaloisField 2 (2 * h + 1))) := by
  have hadj : (suzukiTitsGraph h).Adj x y :=
    (isNClique_of_mem_suzukiTitsCliques h hC).isClique hx hy hxy
  ext z
  simp only [SimpleGraph.mem_commonNeighbors, Finset.coe_sdiff, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_sdiff, Finset.mem_coe, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hxz, hyz⟩
    have hzx : z ≠ x := ((suzukiTitsGraph h).ne_of_adj hxz).symm
    have hzy : z ≠ y := ((suzukiTitsGraph h).ne_of_adj hyz).symm
    have hcard3 : ({x, y, z} : Finset (Vec4 h)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.symm]; simp [hxy, hzx.symm]
    have htri : (suzukiTitsGraph h).IsNClique 3 ({x, y, z} : Finset _) := by
      refine ⟨fun u hu v hv huv ↦ ?_, hcard3⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      exacts [(huv rfl).elim, hadj, hxz, hadj.symm, (huv rfl).elim, hyz,
        hxz.symm, hyz.symm, (huv rfl).elim]
    obtain ⟨C', hC', hsub⟩ := exists_clique_of_isNClique_three h htri
    obtain ⟨_, _, huniq⟩ := existsUnique_clique_of_adj h hadj
    have hCC' : C' = C :=
      (huniq C' ⟨hC', hsub (by simp), hsub (by simp)⟩).trans (huniq C ⟨hC, hx, hy⟩).symm
    exact ⟨hCC' ▸ hsub (by simp), hzx, hzy⟩
  · rintro ⟨hzC, hzx, hzy⟩
    have hclq := (isNClique_of_mem_suzukiTitsCliques h hC).isClique
    exact ⟨hclq hx hzC (Ne.symm hzx), hclq hy hzC (Ne.symm hzy)⟩

/-- For any adjacent pair `(x, y)` in `suzukiTitsGraph h`, there is `C ∈ suzukiTitsCliques h`
such that `commonNeighbors x y = C \ {x, y}` and `C \ {x, y}` is a `(q - 2)`-clique
(`q = 2 ^ (2 * h + 1)`) (part (d), clique statement). -/
theorem isNClique_commonNeighbors_of_adj (h : ℕ) [DecidableEq (GaloisField 2 (2 * h + 1))]
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)} (hxy : (suzukiTitsGraph h).Adj x y) :
    ∃ C ∈ suzukiTitsCliques h,
      (suzukiTitsGraph h).commonNeighbors x y =
        (C \ {x, y} : Finset (Fin 4 → GaloisField 2 (2 * h + 1))) ∧
      (suzukiTitsGraph h).IsNClique (2 ^ (2 * h + 1) - 2) (C \ {x, y}) := by
  obtain ⟨C, ⟨hC, hx, hy⟩, _⟩ := existsUnique_clique_of_adj h hxy
  have hne : x ≠ y := (suzukiTitsGraph h).ne_of_adj hxy
  refine ⟨C, hC, commonNeighbors_adj_eq_sdiff h hC hx hy hne,
    (isNClique_of_mem_suzukiTitsCliques h hC).isClique.subset Finset.sdiff_subset, ?_⟩
  have hsub : ({x, y} : Finset _) ⊆ C := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne,
    card_of_mem_suzukiTitsCliques h hC]

/-- The induced subgraph of `suzukiTitsGraph h` on the common neighborhood of any pair of
adjacent vertices is isomorphic to `K_{q - 2}` where `q = 2 ^ (2 * h + 1)` (part (d)). -/
theorem nonempty_iso_top_commonNeighbors_of_adj (h : ℕ)
    {x y : Fin 4 → GaloisField 2 (2 * h + 1)} (hxy : (suzukiTitsGraph h).Adj x y) :
    Nonempty
      ((suzukiTitsGraph h).induce ((suzukiTitsGraph h).commonNeighbors x y) ≃g
        (⊤ : SimpleGraph (Fin (2 ^ (2 * h + 1) - 2)))) := by
  classical
  obtain ⟨C, _, hcn, hclq⟩ := isNClique_commonNeighbors_of_adj h hxy
  have hcard : Fintype.card (C \ {x, y} : Finset (Vec4 h)) = 2 ^ (2 * h + 1) - 2 := by
    rw [Fintype.card_coe, hclq.card_eq]
  let e : (suzukiTitsGraph h).commonNeighbors x y ≃ Fin (2 ^ (2 * h + 1) - 2) :=
    (Equiv.subtypeEquivRight fun z ↦ by rw [hcn]; rfl).trans (Fintype.equivFinOfCardEq hcard)
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, e.apply_eq_iff_eq, ← ne_eq]
  refine ⟨fun huv ↦ hclq.isClique (Finset.mem_coe.mp (hcn ▸ u.2))
    (Finset.mem_coe.mp (hcn ▸ v.2)) (Subtype.coe_ne_coe.mpr huv),
    fun huv h' ↦ (suzukiTitsGraph h).ne_of_adj huv (congrArg Subtype.val h')⟩

/-! ### 6. Concrete non-vacuity checks at `h = 1` (`q = 8`) -/

/-- Non-vacuity check at `h = 1` (`q = 8`): `ST_8` has `4096` vertices, `65` special directions,
`33280` special cliques, regular degree `455`, an explicit edge `(0, e4)` whose common neighborhood
is isomorphic to `K_6`, and an explicit non-edge `(0, e3)`. -/
theorem nonvacuity_suzukiTitsGraph_h1 :
    (∃ _ : Fintype (Fin 4 → GaloisField 2 (2 * 1 + 1)),
      Fintype.card (Fin 4 → GaloisField 2 (2 * 1 + 1)) = 4096) ∧
      (suzukiTitsDirections 1).card = 65 ∧
      (suzukiTitsCliques 1).card = 33280 ∧
      (suzukiTitsGraph 1).Adj 0 e4 ∧
      ((0 : Fin 4 → GaloisField 2 (2 * 1 + 1)) ≠ e3 ∧ ¬ (suzukiTitsGraph 1).Adj 0 e3) ∧
      (∀ (v : Fin 4 → GaloisField 2 (2 * 1 + 1))
          [Fintype ((suzukiTitsGraph 1).neighborSet v)],
        (suzukiTitsGraph 1).degree v = 455) ∧
      Nonempty
        ((suzukiTitsGraph 1).induce ((suzukiTitsGraph 1).commonNeighbors 0 e4) ≃g
          (⊤ : SimpleGraph (Fin 6))) := by
  let _ : Fintype (GaloisField 2 (2 * 1 + 1)) := Fintype.ofFinite _
  have hFq : Fintype.card (GaloisField 2 (2 * 1 + 1)) = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * 1 + 1) (by omega))
  refine ⟨⟨inferInstance, by simp [hFq]⟩, ?_, ?_, adj_zero_e4 1,
    ⟨e3_ne_zero.symm, not_adj_zero_e3 1⟩, ?_, ?_⟩
  · norm_num [card_suzukiTitsDirections]
  · norm_num [card_suzukiTitsCliques]
  · intro v _; rw [degree_suzukiTitsGraph 1 v]; decide
  · simpa using nonempty_iso_top_commonNeighbors_of_adj 1 (adj_zero_e4 1)

end

end Papers.arxiv_2609_35361
