module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2609_03184.Defs

/-!
# Chinese Remainder Decomposition and Two-Class Induced Subgraphs of $G_p$

This module formalizes the Chinese Remainder structural decomposition of the integral circulant
graph family `G_p = ICG_{12p}({2, p})` and the induced subgraph isomorphism on pairs of principal
mod-`3` classes in Milan Bašić, *"On uniquely colorable Cayley graphs"*, `arXiv:2609.03184v1`
(`arXiv:2609.03184`), under standard Lean axioms:

1. **Chinese Remainder graph model (`gpCrtGraph`, `gpGraphCrtIso`)**: explicit graph isomorphism
   between `gpGraph p` on `ZMod (12 * p)` and `gpCrtGraph p` on `ZMod 3 × ZMod 4 × ZMod p` for
   every prime `p ≥ 5`, together with principal-class coordinate characterization.
2. **Intermediate Chinese Remainder and shift reductions (`icgFourMulIsoBoxProd`,
   `existsUnique_mul_three_add_eq_two_mul`, `gcd_sub_principalClass_eq_gcd_four_mul`,
   `shift_gcd_twelve_mul_mem_iff`, `gpGraph_adj_principalClass_shift_iff`)**: isomorphism
   `ICG_{4p}({4, p}) ≃g C_4 □ K_p` and the modular shift `3 c_r + r ≡ 2p (mod 4p)` reducing
   inter-class adjacency in `G_p` to `ICG_{4p}({4, p})`.
3. **Two-class induced subgraph isomorphism (`gpGraphInducePrincipalClassIso`,
   `gpGraph_induce_principalClass_union_iso`)**: for all distinct `i, j : Fin 3` and prime
   `p ≥ 5`, `(gpGraph p).induce (principalClass p i ∪ principalClass p j)` is isomorphic to
   `K_2 ⊗ (C_4 □ K_p)` with explicit bipartite side preservation.

## Main declarations

* `Papers.«arxiv-2609.03184».gpCrtGraph`, `Papers.«arxiv-2609.03184».gpGraphCrtIso`,
  `Papers.«arxiv-2609.03184».mem_principalClass_iff_gpGraphCrtIso_fst`
* `Papers.«arxiv-2609.03184».icgFourMulIsoBoxProd`,
  `Papers.«arxiv-2609.03184».existsUnique_mul_three_add_eq_two_mul`,
  `Papers.«arxiv-2609.03184».gcd_sub_principalClass_eq_gcd_four_mul`,
  `Papers.«arxiv-2609.03184».shift_gcd_twelve_mul_mem_iff`,
  `Papers.«arxiv-2609.03184».gpGraph_adj_principalClass_shift_iff`
* `Papers.«arxiv-2609.03184».gpGraphInducePrincipalClassIso`,
  `Papers.«arxiv-2609.03184».gpGraphInducePrincipalClassIso_fst_eq_zero_iff`,
  `Papers.«arxiv-2609.03184».gpGraphInducePrincipalClassIso_fst_eq_one_iff`,
  `Papers.«arxiv-2609.03184».gpGraph_induce_principalClass_union_iso`

## Source correspondence

Corresponds to `DML-Template.tex` (`arXiv:2609.03184v1`):
* Lemma 3.2 (`\label{lem:structure-Gp}`, `DML-Template.tex:278-303`):
  `gpCrtGraph`, `gpGraphCrtIso`, `icgFourMulIsoBoxProd`,
  `existsUnique_mul_three_add_eq_two_mul`, `gcd_sub_principalClass_eq_gcd_four_mul`,
  `shift_gcd_twelve_mul_mem_iff`, `gpGraph_adj_principalClass_shift_iff`,
  `gpGraphInducePrincipalClassIso`, `gpGraph_induce_principalClass_union_iso`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.03184/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_03184

open SimpleGraph

/-! ### 1. Arithmetic and Modular Helpers -/

private theorem coprime_three_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr fun h3p ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p; omega

private theorem coprime_two_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega

private theorem coprime_four_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 4 p :=
  (coprime_two_prime hp hp5).mul_left (coprime_two_prime hp hp5)

private theorem coprime_three_four_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 3 (4 * p) :=
  (by decide : Nat.Coprime 3 4).mul_right (coprime_three_prime hp hp5)

private theorem gcd_prime_eq_of_natCast_eq_zero {p n : ℕ} (h : (n : ZMod p) = 0) :
    Nat.gcd n p = p :=
  Nat.gcd_eq_right ((ZMod.natCast_eq_zero_iff n p).mp h)

private theorem gcd_prime_eq_one_of_natCast_ne_zero {p n : ℕ} (hp : p.Prime)
    (h : (n : ZMod p) ≠ 0) : Nat.gcd n p = 1 := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd n p) (Nat.gcd_dvd_right n p) with h1 | hp_eq
  · exact h1
  · exact absurd ((ZMod.natCast_eq_zero_iff n p).mpr (hp_eq ▸ Nat.gcd_dvd_left n p)) h

private theorem zmod_three_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 3) = 0 ↔ n % 3 = 0 := by
  rw [← ZMod.val_eq_zero, ZMod.val_natCast]

private theorem zmod_four_natCast_eq_iff (n k : ℕ) (hk : k < 4) :
    (n : ZMod 4) = (k : ZMod 4) ↔ n % 4 = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← ZMod.natCast_mod n 4, h]⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hk] at hv

private theorem gcd_three_cases (n : ℕ) :
    (n % 3 = 0 ∧ Nat.gcd n 3 = 3) ∨ (n % 3 = 1 ∧ Nat.gcd n 3 = 1) ∨
      (n % 3 = 2 ∧ Nat.gcd n 3 = 1) := by
  have hgcd : Nat.gcd n 3 = Nat.gcd (n % 3) 3 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · exact Or.inl ⟨h0, by rw [hgcd, h0]; decide⟩
  · exact Or.inr (Or.inl ⟨h1, by rw [hgcd, h1]; decide⟩)
  · exact Or.inr (Or.inr ⟨h2, by rw [hgcd, h2]; decide⟩)

private theorem gcd_four_cases (n : ℕ) :
    (n % 4 = 0 ∧ Nat.gcd n 4 = 4) ∨ (n % 4 = 1 ∧ Nat.gcd n 4 = 1) ∨
      (n % 4 = 2 ∧ Nat.gcd n 4 = 2) ∨ (n % 4 = 3 ∧ Nat.gcd n 4 = 1) := by
  have hgcd : Nat.gcd n 4 = Nat.gcd (n % 4) 4 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · exact Or.inl ⟨h0, by rw [hgcd, h0]; decide⟩
  · exact Or.inr (Or.inl ⟨h1, by rw [hgcd, h1]; decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [hgcd, h2]; decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h3, by rw [hgcd, h3]; decide⟩))

private theorem gcd_twelve_mul_prime_mem_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    (Nat.gcd n (12 * p) = 2 ∨ Nat.gcd n (12 * p) = p) ↔
      (n : ZMod 3) ≠ 0 ∧
        (((n : ZMod 4) = 2 ∧ (n : ZMod p) ≠ 0) ∨
          (((n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3) ∧ (n : ZMod p) = 0)) := by
  have h12 : 12 * p = 3 * (4 * p) := by ring
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hz4_1 : (n : ZMod 4) = 1 ↔ n % 4 = 1 := zmod_four_natCast_eq_iff n 1 (by decide)
  have hz4_2 : (n : ZMod 4) = 2 ↔ n % 4 = 2 := zmod_four_natCast_eq_iff n 2 (by decide)
  have hz4_3 : (n : ZMod 4) = 3 ↔ n % 4 = 3 := zmod_four_natCast_eq_iff n 3 (by decide)
  rw [h12, Nat.Coprime.gcd_mul n (coprime_three_four_mul hp hp5),
    Nat.Coprime.gcd_mul n (coprime_four_prime hp hp5), ne_eq,
    zmod_three_natCast_eq_zero_iff n, hz4_1, hz4_2, hz4_3]
  by_cases hnp : (n : ZMod p) = 0
  · have hgp : Nat.gcd n p = p := gcd_prime_eq_of_natCast_eq_zero hnp
    have hrhs :
        ((n % 4 = 2 ∧ (n : ZMod p) ≠ 0) ∨ ((n % 4 = 1 ∨ n % 4 = 3) ∧ (n : ZMod p) = 0)) ↔
          (n % 4 = 1 ∨ n % 4 = 3) := by simp [hnp]
    rw [hgp, hrhs]
    rcases gcd_three_cases n with ⟨hm3, hg3⟩ | ⟨hm3, hg3⟩ | ⟨hm3, hg3⟩ <;>
      rcases gcd_four_cases n with ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ <;>
      rw [hg3, hg4, hm3, hm4] <;> omega
  · have hgp : Nat.gcd n p = 1 := gcd_prime_eq_one_of_natCast_ne_zero hp hnp
    have hrhs :
        ((n % 4 = 2 ∧ (n : ZMod p) ≠ 0) ∨ ((n % 4 = 1 ∨ n % 4 = 3) ∧ (n : ZMod p) = 0)) ↔
          n % 4 = 2 := by simp [hnp]
    rw [hgp, Nat.mul_one, hrhs]
    rcases gcd_three_cases n with ⟨hm3, hg3⟩ | ⟨hm3, hg3⟩ | ⟨hm3, hg3⟩ <;>
      rcases gcd_four_cases n with ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ <;>
      rw [hg3, hg4, hm3, hm4] <;> omega

private theorem gcd_four_mul_prime_mem_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    (Nat.gcd n (4 * p) = 4 ∨ Nat.gcd n (4 * p) = p) ↔
      ((n : ZMod 4) = 0 ∧ (n : ZMod p) ≠ 0) ∨
        (((n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3) ∧ (n : ZMod p) = 0) := by
  have hz4_0 : (n : ZMod 4) = 0 ↔ n % 4 = 0 := zmod_four_natCast_eq_iff n 0 (by decide)
  have hz4_1 : (n : ZMod 4) = 1 ↔ n % 4 = 1 := zmod_four_natCast_eq_iff n 1 (by decide)
  have hz4_3 : (n : ZMod 4) = 3 ↔ n % 4 = 3 := zmod_four_natCast_eq_iff n 3 (by decide)
  rw [Nat.Coprime.gcd_mul n (coprime_four_prime hp hp5), hz4_0, hz4_1, hz4_3]
  by_cases hnp : (n : ZMod p) = 0
  · have hgp : Nat.gcd n p = p := gcd_prime_eq_of_natCast_eq_zero hnp
    have hrhs :
        ((n % 4 = 0 ∧ (n : ZMod p) ≠ 0) ∨ ((n % 4 = 1 ∨ n % 4 = 3) ∧ (n : ZMod p) = 0)) ↔
          (n % 4 = 1 ∨ n % 4 = 3) := by simp [hnp]
    rw [hgp, hrhs]
    rcases gcd_four_cases n with ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ <;>
      rw [hg4, hm4] <;> omega
  · have hgp : Nat.gcd n p = 1 := gcd_prime_eq_one_of_natCast_ne_zero hp hnp
    have hrhs :
        ((n % 4 = 0 ∧ (n : ZMod p) ≠ 0) ∨ ((n % 4 = 1 ∨ n % 4 = 3) ∧ (n : ZMod p) = 0)) ↔
          n % 4 = 0 := by simp [hnp]
    rw [hgp, hrhs]
    rcases gcd_four_cases n with ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ | ⟨hm4, hg4⟩ <;>
      rw [hg4, hm4] <;> omega

/-! ### 2. Chinese Remainder Graph Decomposition of `gpGraph p` -/

private theorem zmod_four_sub_symm_two {a₁ a₂ : ZMod 4} (h : a₁ - a₂ = 2) : a₂ - a₁ = 2 := by
  have hneg : a₂ - a₁ = -(a₁ - a₂) := by ring
  rw [hneg, h]; decide

private theorem zmod_four_sub_symm_one_or_three {a₁ a₂ : ZMod 4}
    (h : a₁ - a₂ = 1 ∨ a₁ - a₂ = 3) : a₂ - a₁ = 1 ∨ a₂ - a₁ = 3 := by
  have hneg : a₂ - a₁ = -(a₁ - a₂) := by ring
  rcases h with h1 | h3
  · exact Or.inr (by rw [hneg, h1]; decide)
  · exact Or.inl (by rw [hneg, h3]; decide)

/-- Chinese Remainder model of `gpGraph p` on `ZMod 3 × ZMod 4 × ZMod p`, where `(r₁, a₁, b₁)`
and `(r₂, a₂, b₂)` are adjacent iff `r₁ ≠ r₂` and either `(a₁ - a₂ = 2 ∧ b₁ ≠ b₂)` or
`((a₁ - a₂ = 1 ∨ a₁ - a₂ = 3) ∧ b₁ = b₂)`. -/
def gpCrtGraph (p : ℕ) : SimpleGraph (ZMod 3 × ZMod 4 × ZMod p) where
  Adj u v :=
    u.1 ≠ v.1 ∧
      ((u.2.1 - v.2.1 = 2 ∧ u.2.2 ≠ v.2.2) ∨
        ((u.2.1 - v.2.1 = 1 ∨ u.2.1 - v.2.1 = 3) ∧ u.2.2 = v.2.2))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨zmod_four_sub_symm_two ha, hb.symm⟩
    · exact Or.inr ⟨zmod_four_sub_symm_one_or_three ha, hb.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `(gpCrtGraph p).Adj`. -/
theorem gpCrtGraph_def (p : ℕ) (u v : ZMod 3 × ZMod 4 × ZMod p) :
    (gpCrtGraph p).Adj u v =
      (u.1 ≠ v.1 ∧
        ((u.2.1 - v.2.1 = 2 ∧ u.2.2 ≠ v.2.2) ∨
          ((u.2.1 - v.2.1 = 1 ∨ u.2.1 - v.2.1 = 3) ∧ u.2.2 = v.2.2))) := by
  rfl

/-- Adjacency characterization in `gpCrtGraph p`. -/
@[simp, grind =]
theorem gpCrtGraph_adj {p : ℕ} {u v : ZMod 3 × ZMod 4 × ZMod p} :
    (gpCrtGraph p).Adj u v ↔
      u.1 ≠ v.1 ∧
        ((u.2.1 - v.2.1 = 2 ∧ u.2.2 ≠ v.2.2) ∨
          ((u.2.1 - v.2.1 = 1 ∨ u.2.1 - v.2.1 = 3) ∧ u.2.2 = v.2.2)) := by
  rw [gpCrtGraph_def]

/-- Decidable adjacency instance for `gpCrtGraph p`. -/
instance instDecidableRelGpCrtGraphAdj (p : ℕ) : DecidableRel (gpCrtGraph p).Adj := by
  intro u v; rw [gpCrtGraph_def]; infer_instance

private def gpCrtRingEquiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ZMod (12 * p) ≃+* ZMod 3 × ZMod 4 × ZMod p :=
  (ZMod.ringEquivCongr (by ring : 12 * p = 3 * (4 * p))).trans <|
    (ZMod.chineseRemainder (coprime_three_four_mul hp hp5)).trans <|
      RingEquiv.prodCongr (RingEquiv.refl (ZMod 3))
        (ZMod.chineseRemainder (coprime_four_prime hp hp5))

private theorem gpCrtRingEquiv_apply {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : ZMod (12 * p)) :
    gpCrtRingEquiv hp hp5 x = ((x.val : ZMod 3), (x.val : ZMod 4), (x.val : ZMod p)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]; rfl

/-- Explicit Chinese Remainder graph isomorphism `gpGraph p ≃g gpCrtGraph p` for any prime
`p ≥ 5`. -/
def gpGraphCrtIso {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    gpGraph p ≃g gpCrtGraph p where
  toEquiv := (gpCrtRingEquiv hp hp5).toEquiv
  map_rel_iff' {x y} := by
    let e := gpCrtRingEquiv hp hp5
    change (gpCrtGraph p).Adj (e x) (e y) ↔ (gpGraph p).Adj x y
    rw [gpCrtGraph_adj, gpGraph_adj]
    have hsub : e (x - y) = e x - e y := map_sub e x y
    have h1 : ((x - y).val : ZMod 3) = (e x).1 - (e y).1 := by
      have := congrArg Prod.fst hsub; rwa [gpCrtRingEquiv_apply hp hp5] at this
    have h2 : ((x - y).val : ZMod 4) = (e x).2.1 - (e y).2.1 := by
      have := congrArg (fun z ↦ z.2.1) hsub; rwa [gpCrtRingEquiv_apply hp hp5] at this
    have h3 : ((x - y).val : ZMod p) = (e x).2.2 - (e y).2.2 := by
      have := congrArg (fun z ↦ z.2.2) hsub; rwa [gpCrtRingEquiv_apply hp hp5] at this
    rw [gcd_twelve_mul_prime_mem_iff hp hp5 (x - y).val, h1, h2, h3,
      sub_ne_zero, sub_ne_zero, sub_eq_zero]
    exact ⟨fun h ↦ ⟨fun hxy ↦ h.1 (by rw [hxy]), h⟩, fun h ↦ h.2⟩

/-- Unapplied function characterization of `gpGraphCrtIso`. -/
theorem gpGraphCrtIso_def {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraphCrtIso hp hp5 : ZMod (12 * p) → ZMod 3 × ZMod 4 × ZMod p) =
      fun x ↦ ((x.val : ZMod 3), (x.val : ZMod 4), (x.val : ZMod p)) := by
  ext x : 1; exact gpCrtRingEquiv_apply hp hp5 x

/-- Coordinate evaluation of `gpGraphCrtIso` via canonical residues modulo `3`, `4`, and `p`. -/
@[simp]
theorem gpGraphCrtIso_apply {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : ZMod (12 * p)) :
    gpGraphCrtIso hp hp5 x = ((x.val : ZMod 3), (x.val : ZMod 4), (x.val : ZMod p)) :=
  gpCrtRingEquiv_apply hp hp5 x

/-- A vertex `x : ZMod (12 * p)` belongs to `principalClass p i` if and only if the first
coordinate of `gpGraphCrtIso hp hp5 x` equals `(i.val : ZMod 3)`. -/
theorem mem_principalClass_iff_gpGraphCrtIso_fst {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i : Fin 3} {x : ZMod (12 * p)} :
    x ∈ principalClass p i ↔ (gpGraphCrtIso hp hp5 x).1 = (i.val : ZMod 3) := by
  rw [gpGraphCrtIso_apply, mem_principalClass_iff_castHom]
  have hx : ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3) x =
      (x.val : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hx]

/-! ### 3. Intermediate Isomorphism `ICG_{4p}({4, p}) ≃g C_4 □ K_p` and Shift Reduction -/

private theorem cycleGraph_four_finEquiv_symm_adj_iff :
    ∀ a₁ a₂ : ZMod 4,
      (cycleGraph 4).Adj ((ZMod.finEquiv 4).symm a₁) ((ZMod.finEquiv 4).symm a₂) ↔
        a₁ - a₂ = 1 ∨ a₁ - a₂ = 3 := by decide

/-- Chinese Remainder graph isomorphism between `ICG_{4p}({4, p})` and the Cartesian (box)
product `C_4 □ K_p` for any prime `p ≥ 5`. -/
def icgFourMulIsoBoxProd {p : ℕ} [NeZero (4 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    icgGraph (4 * p) ({4, p} : Set ℕ) ≃g
      (cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)) where
  toEquiv :=
    have : NeZero p := ⟨hp.ne_zero⟩
    (ZMod.chineseRemainder (coprime_four_prime hp hp5)).toEquiv.trans
      (Equiv.prodCongr (ZMod.finEquiv 4).symm.toEquiv (ZMod.finEquiv p).symm.toEquiv)
  map_rel_iff' {x y} := by
    have : NeZero p := ⟨hp.ne_zero⟩
    let e := ZMod.chineseRemainder (coprime_four_prime hp hp5)
    have he : ∀ z : ZMod (4 * p), e z = ((z.val : ZMod 4), (z.val : ZMod p)) := fun z ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]; rfl
    have hsub : e (x - y) = e x - e y := map_sub e x y
    have h1 : ((x - y).val : ZMod 4) = (e x).1 - (e y).1 := by
      have := congrArg Prod.fst hsub; rwa [he] at this
    have h2 : ((x - y).val : ZMod p) = (e x).2 - (e y).2 := by
      have := congrArg Prod.snd hsub; rwa [he] at this
    change ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p))).Adj
        ((ZMod.finEquiv 4).symm (e x).1, (ZMod.finEquiv p).symm (e x).2)
        ((ZMod.finEquiv 4).symm (e y).1, (ZMod.finEquiv p).symm (e y).2) ↔
      (icgGraph (4 * p) ({4, p} : Set ℕ)).Adj x y
    rw [boxProd_adj, cycleGraph_four_finEquiv_symm_adj_iff, top_adj, icgGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq, ne_eq]
    rw [gcd_four_mul_prime_mem_iff hp hp5 (x - y).val, h1, h2, sub_eq_zero, sub_eq_zero,
      sub_ne_zero]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · refine ⟨fun hxy ↦ ?_, Or.inr ⟨ha, hb⟩⟩
        rw [hxy, sub_self] at ha
        exact ha.elim ((by decide : (0 : ZMod 4) ≠ 1) ·) ((by decide : (0 : ZMod 4) ≠ 3) ·)
      · exact ⟨fun hxy ↦ hb (by rw [hxy]), Or.inl ⟨ha, hb⟩⟩
    · rintro ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨ha, hb⟩

private theorem finEquiv_symm_natCast {n : ℕ} [NeZero n] (hn : 0 < n) (m : ℕ) :
    (ZMod.finEquiv n).symm (m : ZMod n) = ⟨m % n, Nat.mod_lt m hn⟩ := by
  cases n with
  | zero => omega
  | succ k => ext; exact ZMod.val_natCast (k + 1) m

/-- Evaluation of `icgFourMulIsoBoxProd` on `x : ZMod (4 * p)` as `(x mod 4, x mod p)` in
`Fin 4 × Fin p`. -/
@[simp]
theorem icgFourMulIsoBoxProd_apply {p : ℕ} [NeZero (4 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : ZMod (4 * p)) :
    icgFourMulIsoBoxProd hp hp5 x =
      (⟨x.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨x.val % p, Nat.mod_lt _ hp.pos⟩) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := ZMod.chineseRemainder (coprime_four_prime hp hp5)
  have he : e x = ((x.val : ZMod 4), (x.val : ZMod p)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]; rfl
  change ((ZMod.finEquiv 4).symm (e x).1, (ZMod.finEquiv p).symm (e x).2) = _
  rw [he, finEquiv_symm_natCast (by decide), finEquiv_symm_natCast hp.pos]

/-- Unapplied function characterization of `icgFourMulIsoBoxProd`. -/
theorem icgFourMulIsoBoxProd_def {p : ℕ} [NeZero (4 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (icgFourMulIsoBoxProd hp hp5 : ZMod (4 * p) → Fin 4 × Fin p) =
      fun x ↦ (⟨x.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨x.val % p, Nat.mod_lt _ hp.pos⟩) := by
  ext x : 1; exact icgFourMulIsoBoxProd_apply hp hp5 x

/-- For any prime `p ≥ 5` and `r : ℕ`, there exists a unique shift `c : ZMod (4 * p)` satisfying
`3 * c + r = 2 * p` in `ZMod (4 * p)`. -/
theorem existsUnique_mul_three_add_eq_two_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) :
    ∃! c : ZMod (4 * p), 3 * c + (r : ZMod (4 * p)) = (2 * p : ZMod (4 * p)) := by
  let u : (ZMod (4 * p))ˣ := ZMod.unitOfCoprime 3 (coprime_three_four_mul hp hp5)
  have hu : (u : ZMod (4 * p)) = 3 := by rw [ZMod.coe_unitOfCoprime]; norm_num
  refine ⟨↑u⁻¹ * ((2 * p : ZMod (4 * p)) - (r : ZMod (4 * p))), ?_, fun c hc ↦ ?_⟩
  · dsimp only; rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  · have hc' : (u : ZMod (4 * p)) * c = (2 * p : ZMod (4 * p)) - (r : ZMod (4 * p)) := by
      rw [hu]; exact eq_sub_of_add_eq hc
    calc
      c = ↑u⁻¹ * ((u : ZMod (4 * p)) * c) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((2 * p : ZMod (4 * p)) - (r : ZMod (4 * p))) := by rw [hc']

/-- For `r ∈ {1, 2}` and `k, l : ZMod (4 * p)`, the difference `b - a = (3k + r) - 3l` in
`ZMod (12 * p)` is coprime to `3`, so `gcd(b - a, 12p) = gcd(b - a, 4p)`. -/
theorem gcd_sub_principalClass_eq_gcd_four_mul {p : ℕ} [NeZero (12 * p)] {r : ℕ}
    (hr : r ∈ ({1, 2} : Set ℕ)) (k l : ZMod (4 * p)) :
    Nat.gcd (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))).val
        (12 * p) =
      Nat.gcd (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))).val
        (4 * p) := by
  set d : ZMod (12 * p) :=
    ((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))
  let π₃ := ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3)
  have hd3 : (d.val : ZMod 3) = (r : ZMod 3) := by
    have hmap : π₃ d = (d.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val d]
      rw [map_natCast]
    rw [← hmap]
    change π₃ (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))) = _
    rw [map_sub, map_natCast, map_natCast]; push_cast
    rw [(by decide : (3 : ZMod 3) = 0)]; ring
  have hne0 : (d.val : ZMod 3) ≠ 0 := by rw [hd3]; rcases hr with rfl | rfl <;> decide
  have hcop : Nat.Coprime d.val 3 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases gcd_three_cases d.val with ⟨hm, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · exact absurd ((zmod_three_natCast_eq_zero_iff d.val).mpr hm) hne0
    · exact hg
    · exact hg
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hdvd12 : Nat.gcd d.val (12 * p) ∣ 3 * (4 * p) := by
      have h12 : 12 * p = 3 * (4 * p) := by ring
      exact h12 ▸ Nat.gcd_dvd_right d.val (12 * p)
    exact (hcop.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left hdvd12
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ⟨3, by ring⟩)

private theorem zmod_four_three_mul_add_two_eq_two_iff :
    ∀ a : ZMod 4, 3 * a + 2 = 2 ↔ a = 0 := by decide

private theorem zmod_four_three_mul_add_two_odd_iff :
    ∀ a : ZMod 4, (3 * a + 2 = 1 ∨ 3 * a + 2 = 3) ↔ (a = 1 ∨ a = 3) := by decide

/-- Under the shift `3 * c + r = 2 * p` in `ZMod (4 * p)` for `r ∈ {1, 2}` and prime `p ≥ 5`,
setting `t = k - l - c`, we have `gcd((3k + r - 3l), 12p) ∈ {2, p}` iff `gcd(t, 4p) ∈ {4, p}`. -/
theorem shift_gcd_twelve_mul_mem_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {r : ℕ} (hr : r ∈ ({1, 2} : Set ℕ)) {c : ZMod (4 * p)}
    (hc : 3 * c + (r : ZMod (4 * p)) = (2 * p : ZMod (4 * p))) (k l : ZMod (4 * p)) :
    Nat.gcd (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))).val
        (12 * p) ∈ ({2, p} : Set ℕ) ↔
      Nat.gcd (k - l - c).val (4 * p) ∈ ({4, p} : Set ℕ) := by
  have : NeZero (4 * p) := ⟨by omega⟩
  set d : ZMod (12 * p) :=
    ((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))
  set t : ZMod (4 * p) := k - l - c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [gcd_twelve_mul_prime_mem_iff hp hp5 d.val, gcd_four_mul_prime_mem_iff hp hp5 t.val]
  let π₃ := ZMod.castHom (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) p) (ZMod 3)
  have hd3 : (d.val : ZMod 3) ≠ 0 := by
    have hmap : π₃ d = (d.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val d]
      rw [map_natCast]
    rw [← hmap]
    have hr3 : π₃ d = (r : ZMod 3) := by
      change π₃ (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))) = _
      rw [map_sub, map_natCast, map_natCast]; push_cast
      rw [(by decide : (3 : ZMod 3) = 0)]; ring
    rw [hr3]; rcases hr with rfl | rfl <;> decide
  let π₄ₚ := ZMod.castHom (⟨3, by ring⟩ : 4 * p ∣ 12 * p) (ZMod (4 * p))
  have hd4p : π₄ₚ d = 3 * t + (2 * p : ZMod (4 * p)) := by
    have hmap : π₄ₚ d =
        (3 * (k.val : ZMod (4 * p)) + (r : ZMod (4 * p))) - 3 * (l.val : ZMod (4 * p)) := by
      change π₄ₚ (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))) = _
      rw [map_sub, map_natCast, map_natCast]; push_cast; rfl
    rw [hmap, ZMod.natCast_zmod_val k, ZMod.natCast_zmod_val l]
    calc
      3 * k + (r : ZMod (4 * p)) - 3 * l = 3 * (k - l - c) + (3 * c + (r : ZMod (4 * p))) := by
        ring
      _ = 3 * t + (2 * p : ZMod (4 * p)) := by rw [hc]
  have hcast2p : (2 * (p : ZMod (4 * p))) = ((2 * p : ℕ) : ZMod (4 * p)) := by push_cast; rfl
  let q₄ := ZMod.castHom (dvd_mul_right 4 p) (ZMod 4)
  have hd4 : (d.val : ZMod 4) = 3 * (t.val : ZMod 4) + 2 := by
    have hlhs : q₄ (π₄ₚ d) = (d.val : ZMod 4) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val d]
      rw [map_natCast, map_natCast]
    have ht4 : q₄ t = (t.val : ZMod 4) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h2p4 : ((2 * p : ℕ) : ZMod 4) = 2 :=
      (zmod_four_natCast_eq_iff (2 * p) 2 (by decide)).mpr (by omega)
    rw [← hlhs, hd4p, map_add, map_mul, map_ofNat, ht4, hcast2p, map_natCast, h2p4]
  let qₚ := ZMod.castHom (dvd_mul_left p 4) (ZMod p)
  have hdp : (d.val : ZMod p) = 3 * (t.val : ZMod p) := by
    have hlhs : qₚ (π₄ₚ d) = (d.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val d]
      rw [map_natCast, map_natCast]
    have htp : qₚ t = (t.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    have h2pp : ((2 * p : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * p) p).mpr ⟨2, by ring⟩
    rw [← hlhs, hd4p, map_add, map_mul, map_ofNat, htp, hcast2p, map_natCast, h2pp, add_zero]
  have hu3p : IsUnit (3 : ZMod p) := by
    rw [(by norm_num : (3 : ZMod p) = ((3 : ℕ) : ZMod p)), ZMod.isUnit_iff_coprime]
    exact coprime_three_prime hp hp5
  have hzp_zero : (d.val : ZMod p) = 0 ↔ (t.val : ZMod p) = 0 := by
    rw [hdp, hu3p.mul_right_eq_zero]
  have hz4_eq2 : (d.val : ZMod 4) = 2 ↔ (t.val : ZMod 4) = 0 := by
    rw [hd4]; exact zmod_four_three_mul_add_two_eq_two_iff (t.val : ZMod 4)
  have hz4_odd :
      ((d.val : ZMod 4) = 1 ∨ (d.val : ZMod 4) = 3) ↔
        ((t.val : ZMod 4) = 1 ∨ (t.val : ZMod 4) = 3) := by
    rw [hd4]; exact zmod_four_three_mul_add_two_odd_iff (t.val : ZMod 4)
  simp only [hd3, not_false_eq_true, true_and, hz4_eq2, ne_eq, hzp_zero, hz4_odd]

/-- Adjacency form of the `c_r` shift reduction: for `r ∈ {1, 2}` and `3 * c + r = 2 * p` in
`ZMod (4 * p)`, `3l` and `3k + r` are adjacent in `gpGraph p` iff `l + c` and `k` are adjacent
in `ICG_{4p}({4, p})`. -/
theorem gpGraph_adj_principalClass_shift_iff {p : ℕ} [NeZero (12 * p)] [NeZero (4 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) {r : ℕ} (hr : r ∈ ({1, 2} : Set ℕ)) {c : ZMod (4 * p)}
    (hc : 3 * c + (r : ZMod (4 * p)) = (2 * p : ZMod (4 * p))) (k l : ZMod (4 * p)) :
    (gpGraph p).Adj ((3 * l.val : ℕ) : ZMod (12 * p)) ((3 * k.val + r : ℕ) : ZMod (12 * p)) ↔
      (icgGraph (4 * p) ({4, p} : Set ℕ)).Adj (l + c) k := by
  rw [adj_comm, gpGraph_adj, adj_comm, icgGraph_adj]
  have hsub : k - (l + c) = k - l - c := by ring
  rw [hsub]
  have hiff := shift_gcd_twelve_mul_mem_iff hp hp5 hr hc k l
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiff ⊢
  rw [hiff]
  constructor
  · rintro ⟨_, hmem⟩
    refine ⟨fun hkl ↦ ?_, hmem⟩
    have h0 : k - l - c = 0 := by rw [← hsub, sub_eq_zero]; exact hkl
    rw [h0, ZMod.val_zero, Nat.gcd_zero_left] at hmem; omega
  · rintro ⟨_, hmem⟩
    refine ⟨fun hba ↦ ?_, hmem⟩
    have hd0 : (((3 * k.val + r : ℕ) : ZMod (12 * p)) - ((3 * l.val : ℕ) : ZMod (12 * p))) = 0 :=
      sub_eq_zero.mpr hba
    have hmem12 := hiff.mpr hmem
    rw [hd0, ZMod.val_zero, Nat.gcd_zero_left] at hmem12; omega

/-! ### 4. Two-Class Induced Subgraph Isomorphism (`K_2 ⊗ (C_4 □ K_p)`) -/

private theorem zmod_four_add_two_involutive : ∀ a : ZMod 4, (a + 2) + 2 = a := by decide

private theorem zmod_four_eq_add_two_iff : ∀ a₁ a₂ : ZMod 4, a₁ = a₂ + 2 ↔ a₁ - a₂ = 2 := by
  decide

private theorem zmod_four_add_two_eq_iff : ∀ a₁ a₂ : ZMod 4, a₁ + 2 = a₂ ↔ a₁ - a₂ = 2 := by
  decide

private theorem cycleGraph_four_adj_right_add_two_iff :
    ∀ a₁ a₂ : ZMod 4,
      (cycleGraph 4).Adj ((ZMod.finEquiv 4).symm a₁) ((ZMod.finEquiv 4).symm (a₂ + 2)) ↔
        a₁ - a₂ = 1 ∨ a₁ - a₂ = 3 := by decide

private theorem cycleGraph_four_adj_left_add_two_iff :
    ∀ a₁ a₂ : ZMod 4,
      (cycleGraph 4).Adj ((ZMod.finEquiv 4).symm (a₁ + 2)) ((ZMod.finEquiv 4).symm a₂) ↔
        a₁ - a₂ = 1 ∨ a₁ - a₂ = 3 := by decide

private theorem val_mod_three_ne_of_mem_principalClass {p : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {x : ZMod (12 * p)} (hx : x ∈ principalClass p j) : x.val % 3 ≠ i.val := by
  rw [mem_principalClass_iff.mp hx]
  exact Fin.val_ne_of_ne hij.symm

private def principalClassUnionEquiv {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {i j : Fin 3} (hij : i ≠ j) :
    ↑(principalClass p i ∪ principalClass p j) ≃ Fin 2 × (Fin 4 × Fin p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := gpGraphCrtIso hp hp5
  let e₄ := (ZMod.finEquiv 4).symm
  let eₚ := (ZMod.finEquiv p).symm
  refine
    { toFun := fun v ↦
        if v.1.val % 3 = i.val then (0, (e₄ (φ v.1).2.1, eₚ (φ v.1).2.2))
        else (1, (e₄ ((φ v.1).2.1 + 2), eₚ (φ v.1).2.2))
      invFun := fun w ↦
        if w.1 = 0 then
          ⟨φ.symm ((i.val : ZMod 3), ZMod.finEquiv 4 w.2.1, ZMod.finEquiv p w.2.2),
            Or.inl ((mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mpr (by simp [φ]))⟩
        else
          ⟨φ.symm ((j.val : ZMod 3), ZMod.finEquiv 4 w.2.1 + 2, ZMod.finEquiv p w.2.2),
            Or.inr ((mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mpr (by simp [φ]))⟩
      left_inv := fun v ↦ ?_
      right_inv := fun w ↦ ?_ }
  · rcases v.2 with hvi | hvj
    · have hmod := mem_principalClass_iff.mp hvi
      have hfst := (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hvi
      ext
      simp only [hmod, ↓reduceIte, e₄, eₚ, RingEquiv.apply_symm_apply, ← hfst]
      exact φ.symm_apply_apply v.1
    · have hmod_ne := val_mod_three_ne_of_mem_principalClass hij hvj
      have hfst := (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hvj
      ext
      simp only [hmod_ne, ↓reduceIte, Fin.one_eq_zero_iff, e₄, eₚ,
        RingEquiv.apply_symm_apply, zmod_four_add_two_involutive, ← hfst]
      exact φ.symm_apply_apply v.1
  · rcases w with ⟨s, u, b⟩
    fin_cases s
    · have hmem :
          φ.symm ((i.val : ZMod 3), ZMod.finEquiv 4 u, ZMod.finEquiv p b) ∈ principalClass p i :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mpr (by simp [φ])
      simp [mem_principalClass_iff.mp hmem, e₄, eₚ, φ]
    · have hmem :
          φ.symm ((j.val : ZMod 3), ZMod.finEquiv 4 u + 2, ZMod.finEquiv p b) ∈
            principalClass p j :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mpr (by simp [φ])
      simp [val_mod_three_ne_of_mem_principalClass hij hmem, e₄, eₚ, φ,
        zmod_four_add_two_involutive]

/-- Explicit graph isomorphism from the induced subgraph of `gpGraph p` on the union of any two
distinct principal classes `principalClass p i ∪ principalClass p j` (`p ≥ 5` prime) to
`K_2 ⊗ (C_4 □ K_p)`. -/
def gpGraphInducePrincipalClassIso {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {i j : Fin 3} (hij : i ≠ j) :
    (gpGraph p).induce (principalClass p i ∪ principalClass p j) ≃g
      (⊤ : SimpleGraph (Fin 2)).tensorProd
        ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p))) where
  toEquiv := principalClassUnionEquiv hp hp5 hij
  map_rel_iff' {v₁ v₂} := by
    have : NeZero p := ⟨hp.ne_zero⟩
    let φ := gpGraphCrtIso hp hp5
    have hadj_rhs :
        ((gpGraph p).induce (principalClass p i ∪ principalClass p j)).Adj v₁ v₂ ↔
          (gpCrtGraph p).Adj (φ v₁.1) (φ v₂.1) := (φ.map_rel_iff).symm
    rw [hadj_rhs]
    have hij_zmod : (i.val : ZMod 3) ≠ (j.val : ZMod 3) := fun heq ↦ by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
      exact hij (Fin.ext hv)
    rcases v₁.2 with hv₁i | hv₁j <;> rcases v₂.2 with hv₂i | hv₂j
    · have hf₁ : (φ v₁.1).1 = (i.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₁i
      have hf₂ : (φ v₂.1).1 = (i.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₂i
      simp [principalClassUnionEquiv, mem_principalClass_iff.mp hv₁i,
        mem_principalClass_iff.mp hv₂i, tensorProd_adj, gpCrtGraph_adj, hf₁, hf₂]
    · have hf₁ : (φ v₁.1).1 = (i.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₁i
      have hf₂ : (φ v₂.1).1 = (j.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₂j
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [principalClassUnionEquiv, Equiv.coe_fn_mk, mem_principalClass_iff.mp hv₁i,
        val_mod_three_ne_of_mem_principalClass hij hv₂j, ↓reduceIte, tensorProd_adj, top_adj,
        ne_eq, h01, not_false_eq_true, true_and, boxProd_adj, EmbeddingLike.apply_eq_iff_eq,
        cycleGraph_four_adj_right_add_two_iff, zmod_four_eq_add_two_iff, gpCrtGraph_adj, hf₁,
        hf₂, hij_zmod]
      tauto
    · have hf₁ : (φ v₁.1).1 = (j.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₁j
      have hf₂ : (φ v₂.1).1 = (i.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₂i
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [principalClassUnionEquiv, Equiv.coe_fn_mk,
        val_mod_three_ne_of_mem_principalClass hij hv₁j, mem_principalClass_iff.mp hv₂i,
        ↓reduceIte, tensorProd_adj, top_adj, ne_eq, h10, not_false_eq_true, true_and,
        boxProd_adj, EmbeddingLike.apply_eq_iff_eq, cycleGraph_four_adj_left_add_two_iff,
        zmod_four_add_two_eq_iff, gpCrtGraph_adj, hf₁, hf₂, hij_zmod.symm]
      tauto
    · have hf₁ : (φ v₁.1).1 = (j.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₁j
      have hf₂ : (φ v₂.1).1 = (j.val : ZMod 3) :=
        (mem_principalClass_iff_gpGraphCrtIso_fst hp hp5).mp hv₂j
      simp [principalClassUnionEquiv, val_mod_three_ne_of_mem_principalClass hij hv₁j,
        val_mod_three_ne_of_mem_principalClass hij hv₂j, tensorProd_adj, gpCrtGraph_adj, hf₁,
        hf₂]

/-- `gpGraphInducePrincipalClassIso` sends a vertex `v` to the `0`-fiber of `K_2` iff
`v ∈ principalClass p i`. -/
@[simp]
theorem gpGraphInducePrincipalClassIso_fst_eq_zero_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j)
    (v : ↑(principalClass p i ∪ principalClass p j)) :
    (gpGraphInducePrincipalClassIso hp hp5 hij v).1 = 0 ↔
      (v : ZMod (12 * p)) ∈ principalClass p i := by
  change (principalClassUnionEquiv hp hp5 hij v).1 = 0 ↔ v.1 ∈ principalClass p i
  rw [mem_principalClass_iff]
  dsimp [principalClassUnionEquiv]
  split_ifs with h <;> simp [h]

/-- `gpGraphInducePrincipalClassIso` sends a vertex `v` to the `1`-fiber of `K_2` iff
`v ∈ principalClass p j`. -/
@[simp]
theorem gpGraphInducePrincipalClassIso_fst_eq_one_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j)
    (v : ↑(principalClass p i ∪ principalClass p j)) :
    (gpGraphInducePrincipalClassIso hp hp5 hij v).1 = 1 ↔
      (v : ZMod (12 * p)) ∈ principalClass p j := by
  change (principalClassUnionEquiv hp hp5 hij v).1 = 1 ↔ v.1 ∈ principalClass p j
  dsimp [principalClassUnionEquiv]
  split_ifs with h
  · have hvi : v.1 ∈ principalClass p i := mem_principalClass_iff.mpr h
    simp [Set.disjoint_left.mp (disjoint_principalClass hij) hvi]
  · rcases v.2 with hvi | hvj
    · exact absurd (mem_principalClass_iff.mp hvi) h
    · simp [hvj]

/-- For every prime `p ≥ 5` and distinct `i, j : Fin 3`, the subgraph of `gpGraph p` induced by
`principalClass p i ∪ principalClass p j` is isomorphic to `K_2 ⊗ (C_4 □ K_p)`. -/
theorem gpGraph_induce_principalClass_union_iso {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j) :
    Nonempty
      ((gpGraph p).induce (principalClass p i ∪ principalClass p j) ≃g
        (⊤ : SimpleGraph (Fin 2)).tensorProd
          ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))) :=
  ⟨gpGraphInducePrincipalClassIso hp hp5 hij⟩

end Papers.arxiv_2609_03184
