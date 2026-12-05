module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Abdollahi, J. Bagherian, F. Jafari, M.
   Khatami, Z. Shokoohi, R. Sobhani, "Existence of regular sets in circulant quartic graphs: a
   complete characterization", arXiv:2609.09414v2, https://arxiv.org/abs/2609.09414v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RegularSetCayley
public import Papers.arxiv_2609_09414.CosetLemmas

/-!
# Preliminaries on Circulant Quartic Graphs and Regular Sets

This module establishes the foundational definitions, graph-isomorphism reductions, group-algebra
equivalences, complement duality, and nonexistence bounds for circulant and circulant quartic
Cayley graphs on `Multiplicative (ZMod n)`, aligned with Sections 1–2 of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`).

## Main declarations

* `Papers.arxiv_2609_09414.circulantQuarticFinset`,
  `Papers.arxiv_2609_09414.circulantQuarticSet`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph` (with `_def`, `@[simp, grind =]` membership,
  and inverse closure): the circulant quartic generating set `{x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)}`
  and its Cayley graph on `Multiplicative (ZMod n)`.
* `Papers.arxiv_2609_09414.circulantQuarticIsoCirculantGraph`: graph isomorphism identifying
  `circulantQuarticGraph n k ℓ` with `SimpleGraph.circulantGraph {(k : ZMod n), (ℓ : ZMod n)}`.
* `Papers.arxiv_2609_09414.circulantQuarticGraph_symm_params`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_neg_left`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_neg_right`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_sub_left`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_sub_right`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_congr`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_mul_coprime`: parameter symmetries `(E1)`,
  complement-parameter shifts `(E2)`, modular congruences, and coprime scaling isomorphisms `(E3)`
  via the multiplicative automorphism `z ↦ z ^ y`.
* `Papers.arxiv_2609_09414.circulantQuarticFinset_card_eq_four_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticFinset_one_notMem_of_not_dvd_two`,
  `Papers.arxiv_2609_09414.one_notMem_circulantQuarticFinset_of_card_eq_four`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_isRegularOfDegree_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_connected_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_fin5_witness`: exact `4`-distinctness
  conditions, degree-4 regularity, connectedness via `Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs) = 1`,
  and a concrete witness on `n = 5`.
* `Papers.arxiv_2609_09414.isProperRegularSet_card_mul_eq_of_regular`,
  `Papers.arxiv_2609_09414.card_mul_eq_zmod`: double-counting identity `(d + b - a)|C| = bn` for
  regular graphs and Cayley graphs on `Multiplicative (ZMod n)`.
* `Papers.arxiv_2609_09414.connected_not_hasProperRegularSet_zero`: nonexistence of
  `(a, 0)`-regular sets in connected locally finite graphs.
* `Papers.arxiv_2609_09414.cayley_isRegularSet_iff_monoidAlgebra_right`,
  `Papers.arxiv_2609_09414.cayley_isRegularSet_iff_monoidAlgebra_conj_closed`:
  right-multiplication and conjugation-closed left-multiplication `ℤ[G]` characterizations of
  `(a, b)`-regular sets in finite Cayley graphs.
* `Papers.arxiv_2609_09414.isProperRegularSet_compl_iff`,
  `Papers.arxiv_2609_09414.hasRegularSet_int_iff_compl`,
  `Papers.arxiv_2609_09414.hasRegularSet_nat_iff_compl`: complement duality for `(a, b)`-regular
  sets.
* `Papers.arxiv_2609_09414.circulantMultiFinset`,
  `Papers.arxiv_2609_09414.circulantMultiGraph_iso_gcd_one`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_div`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_one`: reductions from
  `gcd(n, k₁, ..., kᵣ) = 1` and `gcd(n, k, ℓ) = 1` to coprime jumps via coprime scaling `(E3)`.
* `Papers.arxiv_2609_09414.not_dvd_two_mul_of_quartic`,
  `Papers.arxiv_2609_09414.not_dvd_two_mul_nat_of_quartic`,
  `Papers.arxiv_2609_09414.connected_quartic_iso_gcd_one`: non-divisibility of `2k, 2ℓ` by `n` and
  coprime-parameter reduction for connected circulant quartic graphs.
* `Papers.arxiv_2609_09414.not_hasRegularSet_four_left`,
  `Papers.arxiv_2609_09414.not_hasRegularSet_zero_right`: nonexistence of `(4, b)`-regular sets
  (`0 < b`) and `(a, 0)`-regular sets in connected circulant quartic graphs.

## Source correspondence

Formalizes the definitions and preliminary results of Sections 1–2 of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`), together with
auxiliary general Cayley group-algebra and multi-jump circulant APIs preserved for downstream
modules:

* `\label{rem:connectivity}`: `Papers.arxiv_2609_09414.circulantQuarticFinset_card_eq_four_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticFinset_one_notMem_of_not_dvd_two`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_isRegularOfDegree_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_connected_iff`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_symm_params` (`(E1)`),
  `Papers.arxiv_2609_09414.circulantQuarticGraph_sub_left` and
  `Papers.arxiv_2609_09414.circulantQuarticGraph_sub_right` (`(E2)`),
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_mul_coprime` (`(E3)`),
  `Papers.arxiv_2609_09414.circulantQuarticGraph_congr`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_div`,
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_one`,
  `Papers.arxiv_2609_09414.not_dvd_two_mul_of_quartic`,
  `Papers.arxiv_2609_09414.not_dvd_two_mul_nat_of_quartic`, and
  `Papers.arxiv_2609_09414.connected_quartic_iso_gcd_one`.
* `\label{ComplementaryRelation}`: `Papers.arxiv_2609_09414.isProperRegularSet_compl_iff`,
  `Papers.arxiv_2609_09414.hasRegularSet_nat_iff_compl`,
  `Papers.arxiv_2609_09414.hasRegularSet_int_iff_compl`, and
  `Papers.arxiv_2609_09414.not_hasRegularSet_four_left` (via `b > 0` complement duality).
* `\label{lem:count}`: `Papers.arxiv_2609_09414.isProperRegularSet_card_mul_eq_of_regular` and
  `Papers.arxiv_2609_09414.card_mul_eq_zmod`.
* `\label{lem:no-a0}`: `Papers.arxiv_2609_09414.connected_not_hasProperRegularSet_zero` and
  `Papers.arxiv_2609_09414.not_hasRegularSet_zero_right`.
* `\label{gcd}`: imported from `Papers.arxiv_2609_09414.CosetLemmas`
  (`exists_pos_coprime_mul_modEq` and `exists_mem_Icc_coprime_mul_modEq`) and applied in
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_div`,
  `Papers.arxiv_2609_09414.circulantMultiGraph_iso_gcd_one`, and
  `Papers.arxiv_2609_09414.circulantQuarticGraph_iso_gcd_one`.
* Auxiliary preserved APIs: `Papers.arxiv_2609_09414.cayley_isRegularSet_iff_monoidAlgebra_right`,
  `Papers.arxiv_2609_09414.cayley_isRegularSet_iff_monoidAlgebra_conj_closed`, and
  `Papers.arxiv_2609_09414.circulantMultiGraph_iso_gcd_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise

/-! ### 1. Circulant Quartic Graph Definitions and Basic API -/

section CirculantQuarticDef

/-- The generating finset `{x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)}` in `Multiplicative (ZMod n)`. -/
def circulantQuarticFinset (n : ℕ) (k ℓ : ℤ) : Finset (Multiplicative (ZMod n)) :=
  {circulantGen n k, circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)}

/-- Definitional unfolding of `circulantQuarticFinset`. -/
theorem circulantQuarticFinset_def (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticFinset n k ℓ =
      {circulantGen n k, circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := rfl

@[simp, grind =]
theorem mem_circulantQuarticFinset {n : ℕ} {k ℓ : ℤ} {g : Multiplicative (ZMod n)} :
    g ∈ circulantQuarticFinset n k ℓ ↔
      g = circulantGen n k ∨ g = circulantGen n (-k) ∨
        g = circulantGen n ℓ ∨ g = circulantGen n (-ℓ) := by
  simp [circulantQuarticFinset_def]

/-- The circulant quartic generating finset is closed under inversion. -/
theorem inv_mem_circulantQuarticFinset {n : ℕ} {k ℓ : ℤ} {g : Multiplicative (ZMod n)}
    (hg : g ∈ circulantQuarticFinset n k ℓ) :
    g⁻¹ ∈ circulantQuarticFinset n k ℓ := by
  rw [mem_circulantQuarticFinset] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (circulantGen_neg n k).symm)
  · exact Or.inl (by rw [circulantGen_neg, inv_inv])
  · exact Or.inr (Or.inr (Or.inr (circulantGen_neg n ℓ).symm))
  · exact Or.inr (Or.inr (Or.inl (by rw [circulantGen_neg, inv_inv])))

/-- The generating set `{x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)}` as a `Set (Multiplicative (ZMod n))`. -/
def circulantQuarticSet (n : ℕ) (k ℓ : ℤ) : Set (Multiplicative (ZMod n)) :=
  (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n)))

/-- Definitional unfolding of `circulantQuarticSet`. -/
theorem circulantQuarticSet_def (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticSet n k ℓ =
      (circulantQuarticFinset n k ℓ : Set (Multiplicative (ZMod n))) := rfl

@[simp, grind =]
theorem mem_circulantQuarticSet {n : ℕ} {k ℓ : ℤ} {g : Multiplicative (ZMod n)} :
    g ∈ circulantQuarticSet n k ℓ ↔
      g = circulantGen n k ∨ g = circulantGen n (-k) ∨
        g = circulantGen n ℓ ∨ g = circulantGen n (-ℓ) := by
  rw [circulantQuarticSet_def, Finset.mem_coe, mem_circulantQuarticFinset]

/-- The circulant quartic Cayley graph `Cay(ℤ_n, {x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)})` on
`Multiplicative (ZMod n)`. -/
def circulantQuarticGraph (n : ℕ) (k ℓ : ℤ) : SimpleGraph (Multiplicative (ZMod n)) :=
  SimpleGraph.mulCayley (circulantQuarticSet n k ℓ)

/-- Definitional unfolding of `circulantQuarticGraph`. -/
theorem circulantQuarticGraph_def (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n k ℓ = SimpleGraph.mulCayley (circulantQuarticSet n k ℓ) := rfl

/-- Adjacency in `circulantQuarticGraph n k ℓ` is decidable. -/
instance instDecidableRelCirculantQuarticGraphAdj (n : ℕ) (k ℓ : ℤ) :
    DecidableRel (circulantQuarticGraph n k ℓ).Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ (u⁻¹ * v ∈ circulantQuarticFinset n k ℓ ∨ v⁻¹ * u ∈ circulantQuarticFinset n k ℓ))
    (by
      rw [circulantQuarticGraph_def, SimpleGraph.mulCayley_adj, circulantQuarticSet_def,
        Finset.mem_coe, Finset.mem_coe])

/-- Graph isomorphism identifying `circulantQuarticGraph n k ℓ` with
`SimpleGraph.circulantGraph {(k : ZMod n), (ℓ : ZMod n)}`. -/
def circulantQuarticIsoCirculantGraph (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n k ℓ ≃g
      SimpleGraph.circulantGraph ({(k : ZMod n), (ℓ : ZMod n)} : Set (ZMod n)) where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := by
    intro u v
    have himg :
        Multiplicative.toAdd '' circulantQuarticSet n k ℓ =
          ({(k : ZMod n), (ℓ : ZMod n)} : Set (ZMod n)) ∪
            -({(k : ZMod n), (ℓ : ZMod n)} : Set (ZMod n)) := by
      ext z
      simp only [Set.mem_image, mem_circulantQuarticSet, Set.mem_union, Set.mem_neg,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rcases hg with rfl | rfl | rfl | rfl
        · left; left; simp [circulantGen_def]
        · right; left; simp [circulantGen_def]
        · left; right; simp [circulantGen_def]
        · right; right; simp [circulantGen_def]
      · rintro ((rfl | rfl) | (hz | hz))
        · exact ⟨circulantGen n k, Or.inl rfl, by simp [circulantGen_def]⟩
        · exact ⟨circulantGen n ℓ, Or.inr (Or.inr (Or.inl rfl)), by simp [circulantGen_def]⟩
        · have hz' : z = -(k : ZMod n) := neg_eq_iff_eq_neg.mp hz
          subst hz'
          exact ⟨circulantGen n (-k), Or.inr (Or.inl rfl), by simp [circulantGen_def]⟩
        · have hz' : z = -(ℓ : ZMod n) := neg_eq_iff_eq_neg.mp hz
          subst hz'
          exact ⟨circulantGen n (-ℓ), Or.inr (Or.inr (Or.inr rfl)), by simp [circulantGen_def]⟩
    have hrel :
        (SimpleGraph.circulantGraph (Multiplicative.toAdd '' circulantQuarticSet n k ℓ)).Adj
          u.toAdd v.toAdd ↔ (SimpleGraph.mulCayley (circulantQuarticSet n k ℓ)).Adj u v :=
      (SimpleGraph.mulCayleyCirculantIso (circulantQuarticSet n k ℓ)).map_rel_iff
    rw [himg, ← SimpleGraph.circulantGraph_eq_symm] at hrel
    exact hrel

@[simp]
theorem circulantQuarticIsoCirculantGraph_apply (n : ℕ) (k ℓ : ℤ) (x : Multiplicative (ZMod n)) :
    circulantQuarticIsoCirculantGraph n k ℓ x = x.toAdd := rfl

@[simp]
theorem circulantQuarticIsoCirculantGraph_symm_apply (n : ℕ) (k ℓ : ℤ) (x : ZMod n) :
    (circulantQuarticIsoCirculantGraph n k ℓ).symm x = Multiplicative.ofAdd x := rfl

/-- Swapping the two jump parameters `k` and `ℓ` leaves `circulantQuarticGraph` unchanged. -/
theorem circulantQuarticGraph_symm_params (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n k ℓ = circulantQuarticGraph n ℓ k := by
  have hset : circulantQuarticSet n k ℓ = circulantQuarticSet n ℓ k := by
    ext g
    simp only [mem_circulantQuarticSet]
    tauto
  rw [circulantQuarticGraph_def, circulantQuarticGraph_def, hset]

/-- Negating the first jump parameter `k` leaves `circulantQuarticGraph` unchanged. -/
theorem circulantQuarticGraph_neg_left (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n (-k) ℓ = circulantQuarticGraph n k ℓ := by
  have hset : circulantQuarticSet n (-k) ℓ = circulantQuarticSet n k ℓ := by
    ext g
    simp only [mem_circulantQuarticSet, neg_neg]
    tauto
  rw [circulantQuarticGraph_def, circulantQuarticGraph_def, hset]

/-- Negating the second jump parameter `ℓ` leaves `circulantQuarticGraph` unchanged. -/
theorem circulantQuarticGraph_neg_right (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n k (-ℓ) = circulantQuarticGraph n k ℓ := by
  rw [circulantQuarticGraph_symm_params, circulantQuarticGraph_neg_left,
    circulantQuarticGraph_symm_params]

/-- Replacing `k` by `n - k` leaves `circulantQuarticGraph` unchanged (`(E2)`). -/
theorem circulantQuarticGraph_sub_left (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n ((n : ℤ) - k) ℓ = circulantQuarticGraph n k ℓ := by
  have hpos : circulantGen n ((n : ℤ) - k) = circulantGen n (-k) := by
    rw [show (n : ℤ) - k = -k + (n : ℤ) * 1 by ring, circulantGen_add_mul_left]
  have hneg : circulantGen n (-((n : ℤ) - k)) = circulantGen n (-(-k)) := by
    rw [show -((n : ℤ) - k) = -(-k) + (n : ℤ) * (-1) by ring, circulantGen_add_mul_left]
  have hset : circulantQuarticSet n ((n : ℤ) - k) ℓ = circulantQuarticSet n (-k) ℓ := by
    ext g
    simp only [mem_circulantQuarticSet, hpos, hneg]
  rw [circulantQuarticGraph_def, hset, ← circulantQuarticGraph_def,
    circulantQuarticGraph_neg_left]

/-- Replacing `ℓ` by `n - ℓ` leaves `circulantQuarticGraph` unchanged (`(E2)`). -/
theorem circulantQuarticGraph_sub_right (n : ℕ) (k ℓ : ℤ) :
    circulantQuarticGraph n k ((n : ℤ) - ℓ) = circulantQuarticGraph n k ℓ := by
  rw [circulantQuarticGraph_symm_params, circulantQuarticGraph_sub_left,
    circulantQuarticGraph_symm_params]

/-- Replacing `k` and `ℓ` by congruent integers modulo `n` leaves `circulantQuarticGraph`
unchanged. -/
theorem circulantQuarticGraph_congr {n : ℕ} {k₁ k₂ ℓ₁ ℓ₂ : ℤ} (hk : k₁ ≡ k₂ [ZMOD n])
    (hℓ : ℓ₁ ≡ ℓ₂ [ZMOD n]) :
    circulantQuarticGraph n k₁ ℓ₁ = circulantQuarticGraph n k₂ ℓ₂ := by
  have hk_gen : circulantGen n k₁ = circulantGen n k₂ := (circulantGen_eq_iff n k₁ k₂).mpr hk
  have hk_neg : circulantGen n (-k₁) = circulantGen n (-k₂) := by
    rw [circulantGen_neg, circulantGen_neg, hk_gen]
  have hℓ_gen : circulantGen n ℓ₁ = circulantGen n ℓ₂ := (circulantGen_eq_iff n ℓ₁ ℓ₂).mpr hℓ
  have hℓ_neg : circulantGen n (-ℓ₁) = circulantGen n (-ℓ₂) := by
    rw [circulantGen_neg, circulantGen_neg, hℓ_gen]
  have hset : circulantQuarticSet n k₁ ℓ₁ = circulantQuarticSet n k₂ ℓ₂ := by
    ext g
    simp only [mem_circulantQuarticSet, hk_gen, hk_neg, hℓ_gen, hℓ_neg]
  rw [circulantQuarticGraph_def, circulantQuarticGraph_def, hset]

end CirculantQuarticDef

/-! ### 2. Automorphisms, Scaling Isomorphisms, Regularity, and Connectedness -/

section ScalingAndStructure

/-- A `MulEquiv` on `Multiplicative (ZMod n)` sending `z ↦ z ^ y` for `y` coprime to `n`. -/
private def zmodMulEquivOfCoprime {n y : ℕ} (hy : Nat.Coprime y n) :
    Multiplicative (ZMod n) ≃* Multiplicative (ZMod n) :=
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime y hy
  { toFun := fun z ↦ Multiplicative.ofAdd ((u : ZMod n) * z.toAdd)
    invFun := fun z ↦ Multiplicative.ofAdd ((u⁻¹ : (ZMod n)ˣ) * z.toAdd)
    left_inv := fun z ↦ by
      simp [← mul_assoc]
    right_inv := fun z ↦ by
      simp [← mul_assoc]
    map_mul' := fun x w ↦ by
      simp [mul_add] }

private lemma zmodMulEquivOfCoprime_circulantGen {n y : ℕ} (hy : Nat.Coprime y n)
    (a : ℤ) :
    zmodMulEquivOfCoprime hy (circulantGen n a) = circulantGen n (a * (y : ℤ)) := by
  simp only [zmodMulEquivOfCoprime, MulEquiv.coe_mk, Equiv.coe_fn_mk, circulantGen_def,
    toAdd_ofAdd, ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_natCast, mul_comm]

private def mulCayleyIsoOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (S : Set G) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.mulCayley_adj, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      ne_eq, EmbeddingLike.apply_eq_iff_eq, Set.mem_image]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · constructor
      · rintro ⟨s, hs, hseq⟩
        have h : e s = e (u⁻¹ * v) := by simpa [map_mul, map_inv] using hseq
        rwa [← e.injective h]
      · intro h
        exact ⟨u⁻¹ * v, h, by simp [map_mul, map_inv]⟩
    · constructor
      · rintro ⟨s, hs, hseq⟩
        have h : e s = e (v⁻¹ * u) := by simpa [map_mul, map_inv] using hseq
        rwa [← e.injective h]
      · intro h
        exact ⟨v⁻¹ * u, h, by simp [map_mul, map_inv]⟩

/-- Scaling both jump parameters of `circulantQuarticGraph n k ℓ` by any `y : ℕ` coprime to `n`
yields an isomorphic graph. -/
theorem circulantQuarticGraph_iso_mul_coprime {n y : ℕ} (hy : Nat.Coprime y n)
    (k ℓ : ℤ) :
    Nonempty (circulantQuarticGraph n k ℓ ≃g circulantQuarticGraph n (k * y) (ℓ * y)) := by
  let e := zmodMulEquivOfCoprime hy
  have himg : e '' circulantQuarticSet n k ℓ = circulantQuarticSet n (k * y) (ℓ * y) := by
    ext g
    simp only [Set.mem_image, mem_circulantQuarticSet]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl | rfl | rfl
      · exact Or.inl (zmodMulEquivOfCoprime_circulantGen hy k)
      · exact Or.inr (Or.inl (by
          rw [zmodMulEquivOfCoprime_circulantGen hy (-k), neg_mul]))
      · exact Or.inr (Or.inr (Or.inl (zmodMulEquivOfCoprime_circulantGen hy ℓ)))
      · exact Or.inr (Or.inr (Or.inr (by
          rw [zmodMulEquivOfCoprime_circulantGen hy (-ℓ), neg_mul])))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨circulantGen n k, Or.inl rfl, zmodMulEquivOfCoprime_circulantGen hy k⟩
      · exact ⟨circulantGen n (-k), Or.inr (Or.inl rfl), by
          rw [zmodMulEquivOfCoprime_circulantGen hy (-k), neg_mul]⟩
      · exact ⟨circulantGen n ℓ, Or.inr (Or.inr (Or.inl rfl)),
          zmodMulEquivOfCoprime_circulantGen hy ℓ⟩
      · exact ⟨circulantGen n (-ℓ), Or.inr (Or.inr (Or.inr rfl)), by
          rw [zmodMulEquivOfCoprime_circulantGen hy (-ℓ), neg_mul]⟩
  refine ⟨?_⟩
  rw [circulantQuarticGraph_def, circulantQuarticGraph_def, ← himg]
  exact mulCayleyIsoOfMulEquiv e (circulantQuarticSet n k ℓ)

/-- If the four generators `{x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)}` are pairwise distinct (card `4`),
then the identity `1` does not belong to `circulantQuarticFinset n k ℓ`. -/
theorem one_notMem_circulantQuarticFinset_of_card_eq_four {n : ℕ} {k ℓ : ℤ}
    (hcard : (circulantQuarticFinset n k ℓ).card = 4) :
    (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ := by
  intro h1
  rw [mem_circulantQuarticFinset] at h1
  have hlt : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
    rcases h1 with hk | hk | hℓ | hℓ
    · have hkn : circulantGen n (-k) = circulantGen n k := by
        rw [circulantGen_neg, ← hk, inv_one]
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n k, circulantGen n ℓ, circulantGen n (-ℓ)} := by
        ext g; simp [mem_circulantQuarticFinset, hkn]
      rw [hsub]
      exact Finset.card_le_three
    · have hkn : circulantGen n k = circulantGen n (-k) := by
        have h1' : circulantGen n (-k) = 1 := hk.symm
        rw [← inv_inv (circulantGen n k), ← circulantGen_neg, h1', inv_one]
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, hkn]
        tauto
      rw [hsub]
      exact Finset.card_le_three
    · have hℓn : circulantGen n (-ℓ) = circulantGen n ℓ := by
        rw [circulantGen_neg, ← hℓ, inv_one]
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n k, circulantGen n (-k), circulantGen n ℓ} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, hℓn]
        tauto
      rw [hsub]
      exact Finset.card_le_three
    · have hℓn : circulantGen n ℓ = circulantGen n (-ℓ) := by
        have h1' : circulantGen n (-ℓ) = 1 := hℓ.symm
        rw [← inv_inv (circulantGen n ℓ), ← circulantGen_neg, h1', inv_one]
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n k, circulantGen n (-k), circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, hℓn]
        tauto
      rw [hsub]
      exact Finset.card_le_three
  omega

/-- `circulantQuarticGraph n k ℓ` is `4`-regular if and only if its generating finset has
cardinality `4`. -/
theorem circulantQuarticGraph_isRegularOfDegree_iff {n : ℕ} [NeZero n] {k ℓ : ℤ} :
    (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4 ↔
      (circulantQuarticFinset n k ℓ).card = 4 := by
  constructor
  · intro hreg
    let S := circulantQuarticFinset n k ℓ
    let S' : Finset (Multiplicative (ZMod n)) := S.erase 1
    have h1' : (1 : Multiplicative (ZMod n)) ∉ S' := Finset.notMem_erase 1 S
    have hsymm' : ∀ s ∈ S', s⁻¹ ∈ S' := fun s hs ↦ by
      rw [Finset.mem_erase] at hs ⊢
      exact ⟨inv_ne_one.mpr hs.1, inv_mem_circulantQuarticFinset hs.2⟩
    have hgraph : circulantQuarticGraph n k ℓ = SimpleGraph.mulCayley (S' : Set _) := by
      rw [circulantQuarticGraph_def, circulantQuarticSet_def, Finset.coe_erase,
        SimpleGraph.mulCayley_erase_one]
    have hreg' : (circulantQuarticGraph n k ℓ).IsRegularOfDegree S'.card := by
      have hmul := SimpleGraph.mulCayley_isRegularOfDegree h1' hsymm'
      intro v
      rw [← SimpleGraph.ncard_neighborSet, hgraph, SimpleGraph.ncard_neighborSet]
      exact hmul v
    have hcardS' : S'.card = 4 := (hreg' 1).symm.trans (hreg 1)
    have hS_le : S.card ≤ 4 := by
      dsimp only [S]
      rw [circulantQuarticFinset_def]
      calc ({circulantGen n k, circulantGen n (-k), circulantGen n ℓ,
            circulantGen n (-ℓ)} : Finset (Multiplicative (ZMod n))).card
          ≤ ({circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} :
              Finset (Multiplicative (ZMod n))).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
        _ = 4 := rfl
    have hle : S'.card ≤ S.card := Finset.card_erase_le
    dsimp only [S] at hS_le hle
    omega
  · intro hcard
    have h1 : (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ :=
      one_notMem_circulantQuarticFinset_of_card_eq_four hcard
    have hreg := SimpleGraph.mulCayley_isRegularOfDegree h1
      (fun _ hs ↦ inv_mem_circulantQuarticFinset hs)
    rw [hcard] at hreg
    intro v
    rw [← SimpleGraph.ncard_neighborSet, circulantQuarticGraph_def, circulantQuarticSet_def,
      SimpleGraph.ncard_neighborSet]
    exact hreg v

private lemma mulCayley_connected_iff_closure_eq_top {G : Type*} [Group G] {S : Set G} :
    (SimpleGraph.mulCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  have hreach : ∀ u v : G,
      (SimpleGraph.mulCayley S).Reachable u v → u⁻¹ * v ∈ Subgroup.closure S := by
    intro u v ⟨p⟩
    induction p with
    | nil =>
      rw [inv_mul_cancel]
      exact (Subgroup.closure S).one_mem
    | @cons a b c hadj _ ih =>
      have hab : a⁻¹ * b ∈ Subgroup.closure S := by
        rw [SimpleGraph.mulCayley_adj] at hadj
        rcases hadj.2 with h | h
        · exact Subgroup.subset_closure h
        · have := (Subgroup.closure S).inv_mem (Subgroup.subset_closure h)
          simpa [mul_assoc] using this
      have hmul := (Subgroup.closure S).mul_mem hab ih
      simpa [mul_assoc] using hmul
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro g _
    simpa using hreach 1 g (hconn 1 g)
  · intro htop
    refine ⟨fun u v ↦ ?_⟩
    have hreach1 : ∀ g : G, (SimpleGraph.mulCayley S).Reachable 1 g := by
      intro g
      have hg : g ∈ Subgroup.closure S := by rw [htop]; trivial
      refine Subgroup.closure_induction
        (p := fun x _ ↦ (SimpleGraph.mulCayley S).Reachable 1 x) ?_ ?_ ?_ ?_ hg
      · intro s hs
        by_cases hs1 : s = 1
        · subst hs1; exact SimpleGraph.Reachable.refl 1
        · exact SimpleGraph.Adj.reachable
            ((SimpleGraph.mulCayley_adj S 1 s).mpr ⟨Ne.symm hs1, Or.inl (by simpa using hs)⟩)
      · exact SimpleGraph.Reachable.refl 1
      · intro x y _ _ hx hy
        have hy' : (SimpleGraph.mulCayley S).Reachable x (x * y) := by
          obtain ⟨p⟩ := hy
          let f : SimpleGraph.mulCayley S →g SimpleGraph.mulCayley S :=
            ⟨(x * ·), fun {a b} hab ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr hab⟩
          have hp : (SimpleGraph.mulCayley S).Reachable (x * 1) (x * y) := ⟨p.map f⟩
          rwa [mul_one] at hp
        exact hx.trans hy'
      · intro x _ hx
        obtain ⟨p⟩ := hx
        let f : SimpleGraph.mulCayley S →g SimpleGraph.mulCayley S :=
          ⟨(x⁻¹ * ·), fun {a b} hab ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr hab⟩
        have hinv : (SimpleGraph.mulCayley S).Reachable (x⁻¹ * 1) (x⁻¹ * x) := ⟨p.map f⟩
        rw [mul_one, inv_mul_cancel] at hinv
        exact hinv.symm
    exact (hreach1 u).symm.trans (hreach1 v)

/-- `circulantQuarticGraph n k ℓ` is connected if and only if
`Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs) = 1`. -/
theorem circulantQuarticGraph_connected_iff {n : ℕ} {k ℓ : ℤ} :
    (circulantQuarticGraph n k ℓ).Connected ↔ Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs) = 1 := by
  rw [circulantQuarticGraph_def, mulCayley_connected_iff_closure_eq_top]
  set d : ℕ := Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs)
  have hd_n : d ∣ n := Nat.gcd_dvd_left _ _
  have hd_kl : d ∣ Nat.gcd k.natAbs ℓ.natAbs := Nat.gcd_dvd_right _ _
  have hd_k : (d : ℤ) ∣ k := Int.natCast_dvd.mpr (hd_kl.trans (Nat.gcd_dvd_left _ _))
  have hd_l : (d : ℤ) ∣ ℓ := Int.natCast_dvd.mpr (hd_kl.trans (Nat.gcd_dvd_right _ _))
  constructor
  · intro htop
    have hsub : Subgroup.closure (circulantQuarticSet n k ℓ) ≤ circulantSubgroup n d := by
      rw [Subgroup.closure_le]
      intro g hg
      rw [mem_circulantQuarticSet] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact (mem_circulantSubgroup_iff_dvd hd_n).mpr hd_k
      · exact (mem_circulantSubgroup_iff_dvd hd_n).mpr (dvd_neg.mpr hd_k)
      · exact (mem_circulantSubgroup_iff_dvd hd_n).mpr hd_l
      · exact (mem_circulantSubgroup_iff_dvd hd_n).mpr (dvd_neg.mpr hd_l)
    have h1_mem : circulantGen n 1 ∈ circulantSubgroup n d := hsub (by rw [htop]; trivial)
    have hd1 : (d : ℤ) ∣ (1 : ℤ) := (mem_circulantSubgroup_iff_dvd hd_n).mp h1_mem
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)
  · intro hd1
    let H := Subgroup.closure (circulantQuarticSet n k ℓ)
    have hk_mem : circulantGen n k ∈ H :=
      Subgroup.subset_closure (mem_circulantQuarticSet.mpr (Or.inl rfl))
    have hℓ_mem : circulantGen n ℓ ∈ H :=
      Subgroup.subset_closure (mem_circulantQuarticSet.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hkl_eq : (Nat.gcd k.natAbs ℓ.natAbs : ℤ) =
        k * (Int.sign k * Nat.gcdA k.natAbs ℓ.natAbs) +
          ℓ * (Int.sign ℓ * Nat.gcdB k.natAbs ℓ.natAbs) := by
      have hbez := Nat.gcd_eq_gcd_ab k.natAbs ℓ.natAbs
      have hkabs : (k.natAbs : ℤ) = k * Int.sign k := Int.mul_sign_self k |>.symm
      have hℓabs : (ℓ.natAbs : ℤ) = ℓ * Int.sign ℓ := Int.mul_sign_self ℓ |>.symm
      rw [hbez, hkabs, hℓabs]
      ring
    have hgcd_kl_mem : circulantGen n (Nat.gcd k.natAbs ℓ.natAbs : ℤ) ∈ H := by
      rw [hkl_eq, circulantGen_add, ← circulantGen_zpow, ← circulantGen_zpow]
      exact H.mul_mem (H.zpow_mem hk_mem _) (H.zpow_mem hℓ_mem _)
    have hbez2 : (1 : ℤ) = (n : ℤ) * Nat.gcdA n (Nat.gcd k.natAbs ℓ.natAbs) +
        (Nat.gcd k.natAbs ℓ.natAbs : ℤ) * Nat.gcdB n (Nat.gcd k.natAbs ℓ.natAbs) := by
      have h := Nat.gcd_eq_gcd_ab n (Nat.gcd k.natAbs ℓ.natAbs)
      change (d : ℤ) = _ at h
      rw [hd1, Nat.cast_one] at h
      exact h
    have h1_mem : circulantGen n 1 ∈ H := by
      rw [hbez2, circulantGen_add, circulantGen_mul_left, one_mul, ← circulantGen_zpow]
      exact H.zpow_mem hgcd_kl_mem _
    rw [eq_top_iff]
    intro g _
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective g.toAdd
    have hg : g = circulantGen n m := by
      rw [circulantGen_def, hm, ofAdd_toAdd]
    rw [hg, circulantGen_eq_zpow]
    exact H.zpow_mem h1_mem m

/-- Concrete non-vacuity witness: `circulantQuarticGraph 5 1 2` is connected and `4`-regular. -/
theorem circulantQuarticGraph_fin5_witness :
    (circulantQuarticGraph 5 1 2).IsRegularOfDegree 4 ∧
      (circulantQuarticGraph 5 1 2).Connected := by
  refine ⟨circulantQuarticGraph_isRegularOfDegree_iff.mpr ?_,
    circulantQuarticGraph_connected_iff.mpr (by decide)⟩
  rw [circulantQuarticFinset_def]
  decide

/-- Double-counting identity for an `(a, b)`-regular set `C` in a Cayley graph on
`Multiplicative (ZMod n)` with symmetric generating set `S` not containing `1`. -/
theorem card_mul_eq_zmod {n a b : ℕ} [NeZero n]
    {S C : Finset (Multiplicative (ZMod n))}
    (h1 : (1 : Multiplicative (ZMod n)) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hC : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      a b (C : Set (Multiplicative (ZMod n)))) :
    (C.card : ℤ) * ((S.card : ℤ) + b - a) = (b : ℤ) * n := by
  classical
  have hreg : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsRegularOfDegree
      S.card := SimpleGraph.mulCayley_isRegularOfDegree h1 hsymm
  have hid := hC.card_mul_eq hreg
  simpa [Fintype.card_multiplicative, ZMod.card] using hid

/-- The four generators `{x ^ k, x ^ (-k), x ^ ℓ, x ^ (-ℓ)}` are pairwise distinct (card `4`) if
and only if `n` divides none of `2 * k`, `2 * ℓ`, `k - ℓ`, and `k + ℓ`. -/
theorem circulantQuarticFinset_card_eq_four_iff {n : ℕ} {k ℓ : ℤ} :
    (circulantQuarticFinset n k ℓ).card = 4 ↔
      ¬ ((n : ℤ) ∣ 2 * k) ∧ ¬ ((n : ℤ) ∣ 2 * ℓ) ∧
        ¬ ((n : ℤ) ∣ k - ℓ) ∧ ¬ ((n : ℤ) ∣ k + ℓ) := by
  constructor
  · intro hcard
    refine ⟨fun hk ↦ ?_, fun hℓ ↦ ?_, fun hsub ↦ ?_, fun hadd ↦ ?_⟩
    · have heq : circulantGen n k = circulantGen n (-k) := by
        rw [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul]
        exact hk
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, heq]
        tauto
      have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
        rw [hsub]
        exact Finset.card_le_three
      omega
    · have heq : circulantGen n ℓ = circulantGen n (-ℓ) := by
        rw [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul]
        exact hℓ
      have hsub : circulantQuarticFinset n k ℓ =
          {circulantGen n k, circulantGen n (-k), circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, heq]
        tauto
      have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
        rw [hsub]
        exact Finset.card_le_three
      omega
    · have heq : circulantGen n k = circulantGen n ℓ :=
        (circulantGen_eq_iff_dvd n k ℓ).mpr hsub
      have hsub' : circulantQuarticFinset n k ℓ =
          {circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, heq]
        tauto
      have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
        rw [hsub']
        exact Finset.card_le_three
      omega
    · have heq : circulantGen n k = circulantGen n (-ℓ) := by
        rw [circulantGen_eq_iff_dvd, sub_neg_eq_add]
        exact hadd
      have hsub' : circulantQuarticFinset n k ℓ =
          {circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := by
        ext g
        simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, heq]
        tauto
      have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
        rw [hsub']
        exact Finset.card_le_three
      omega
  · rintro ⟨hk, hℓ, hsub, hadd⟩
    have h12 : circulantGen n k ≠ circulantGen n (-k) := fun h ↦ hk <| by
      rwa [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul] at h
    have h13 : circulantGen n k ≠ circulantGen n ℓ := fun h ↦ hsub <|
      (circulantGen_eq_iff_dvd n k ℓ).mp h
    have h14 : circulantGen n k ≠ circulantGen n (-ℓ) := fun h ↦ hadd <| by
      rwa [circulantGen_eq_iff_dvd, sub_neg_eq_add] at h
    have h23 : circulantGen n (-k) ≠ circulantGen n ℓ := fun h ↦ hadd <| by
      rw [circulantGen_eq_iff_dvd, show -k - ℓ = -(k + ℓ) by ring, dvd_neg] at h
      exact h
    have h24 : circulantGen n (-k) ≠ circulantGen n (-ℓ) := fun h ↦ hsub <| by
      rw [circulantGen_eq_iff_dvd, show -k - -ℓ = -(k - ℓ) by ring, dvd_neg] at h
      exact h
    have h34 : circulantGen n ℓ ≠ circulantGen n (-ℓ) := fun h ↦ hℓ <| by
      rwa [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul] at h
    rw [circulantQuarticFinset_def,
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h12, h13, h14⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h23, h24⟩),
      Finset.card_pair h34]

/-- If `n` divides neither `2 * k` nor `2 * ℓ`, then the identity `1` does not belong to
`circulantQuarticFinset n k ℓ`. -/
theorem circulantQuarticFinset_one_notMem_of_not_dvd_two {n : ℕ} {k ℓ : ℤ}
    (hk : ¬ ((n : ℤ) ∣ 2 * k)) (hℓ : ¬ ((n : ℤ) ∣ 2 * ℓ)) :
    (1 : Multiplicative (ZMod n)) ∉ circulantQuarticFinset n k ℓ := by
  intro h1
  rw [mem_circulantQuarticFinset] at h1
  rcases h1 with h | h | h | h
  · have hdvd : (n : ℤ) ∣ k := (circulantGen_eq_one_iff n k).mp h.symm
    exact hk (dvd_mul_of_dvd_right hdvd 2)
  · have hdvd : (n : ℤ) ∣ -k := (circulantGen_eq_one_iff n (-k)).mp h.symm
    exact hk (dvd_mul_of_dvd_right (dvd_neg.mp hdvd) 2)
  · have hdvd : (n : ℤ) ∣ ℓ := (circulantGen_eq_one_iff n ℓ).mp h.symm
    exact hℓ (dvd_mul_of_dvd_right hdvd 2)
  · have hdvd : (n : ℤ) ∣ -ℓ := (circulantGen_eq_one_iff n (-ℓ)).mp h.symm
    exact hℓ (dvd_mul_of_dvd_right (dvd_neg.mp hdvd) 2)

/-- Double-counting identity for an `(a, b)`-regular set `C` in a finite locally finite
`d`-regular simple graph. -/
theorem isProperRegularSet_card_mul_eq_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d a b : ℕ} {C : Set V} (hreg : G.IsRegularOfDegree d)
    (hC : G.IsProperRegularSet a b C) :
    (C.ncard : ℤ) * ((d : ℤ) + b - a) = (b : ℤ) * Fintype.card V :=
  (hC.ncard_mul_eq hreg).trans (by rw [Nat.card_eq_fintype_card])

/-- A connected locally finite simple graph admits no `(a, 0)`-regular set for any `a : ℕ`. -/
theorem connected_not_hasProperRegularSet_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (a : ℕ) :
    ¬ G.HasProperRegularSet a 0 :=
  hconn.not_hasProperRegularSet_zero a

end ScalingAndStructure

/-! ### 3. Group-Algebra Characterizations and Complement Duality -/

section GroupAlgebraAndComplement

/-- In any finite group `G`, for `C : Finset G` and a symmetric generating finset `S` with `1 ∉ S`,
`(a, b)`-regularity of `C` in `mulCayley (S : Set G)` is equivalent to the right-neighborhood
counting condition and to both right-multiplication equations in `MonoidAlgebra ℤ G` (with
nonemptiness and properness of `C`). -/
theorem cayley_isRegularSet_iff_monoidAlgebra_right {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S C : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (a b : ℕ) :
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        (∀ x ∈ C, #(S.image (x * ·) ∩ C) = a) ∧
        (∀ x ∉ C, #(S.image (x * ·) ∩ C) = b)) ∧
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S =
          (a : ℤ) • MonoidAlgebra.indicatorSum ℤ C +
            (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ \ C)) ∧
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      C.Nonempty ∧ C ≠ Finset.univ ∧
        MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S +
          ((b : ℤ) - (a : ℤ)) • MonoidAlgebra.indicatorSum ℤ C =
          (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G)) := by
  have huniv_split :
      MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G) =
        MonoidAlgebra.indicatorSum ℤ C + MonoidAlgebra.indicatorSum ℤ (Finset.univ \ C) := by
    rw [MonoidAlgebra.indicatorSum_def, MonoidAlgebra.indicatorSum_def,
      MonoidAlgebra.indicatorSum_def,
      ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ C)]
  have heq_alg :
      (MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S =
        (a : ℤ) • MonoidAlgebra.indicatorSum ℤ C +
          (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ \ C)) ↔
      (MonoidAlgebra.indicatorSum ℤ C * MonoidAlgebra.indicatorSum ℤ S +
        ((b : ℤ) - (a : ℤ)) • MonoidAlgebra.indicatorSum ℤ C =
        (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G)) := by
    rw [huniv_split, smul_add, sub_smul]
    constructor
    · intro h
      rw [h]
      abel
    · intro h
      have h' := congrArg (· - ((b : ℤ) • MonoidAlgebra.indicatorSum ℤ C -
          (a : ℤ) • MonoidAlgebra.indicatorSum ℤ C)) h
      simpa only [add_sub_cancel_right] using h'.trans (by abel)
  have h1_iff :
      (SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
        C.Nonempty ∧ C ≠ Finset.univ ∧
          (∀ x ∈ C, #(S.image (x * ·) ∩ C) = a) ∧
          (∀ x ∉ C, #(S.image (x * ·) ∩ C) = b) := by
    rw [SimpleGraph.isProperRegularSet_iff_finset]
    simp_rw [SimpleGraph.mulCayley_neighborFinset h1 hsymm]
  have h3_iff := SimpleGraph.mulCayley_isProperRegularSet_iff_monoidAlgebra (C := C) h1 hsymm a b
  refine ⟨h1_iff, ?_, h3_iff⟩
  rw [h3_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ heq_alg.symm

/-- When `S` is closed under conjugation (`∀ g s ∈ S, g * s * g⁻¹ ∈ S`), `1 ∉ S = S⁻¹`, and `C`
is nonempty and proper, all four characterizations — `(a, b)`-regularity in `mulCayley (S : Set G)`,
left-coset intersections `#(S.image (· * x) ∩ C) = a / b`, and both left-multiplication equations
in `MonoidAlgebra ℤ G` — are pairwise equivalent. -/
theorem cayley_isRegularSet_iff_monoidAlgebra_conj_closed {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S C : Finset G} (h1 : (1 : G) ∉ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hne : C.Nonempty) (hnu : C ≠ Finset.univ) (a b : ℕ) :
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      (∀ x ∈ C, #(S.image (· * x) ∩ C) = a) ∧
        (∀ x ∉ C, #(S.image (· * x) ∩ C) = b)) ∧
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      MonoidAlgebra.indicatorSum ℤ S * MonoidAlgebra.indicatorSum ℤ C =
        (a : ℤ) • MonoidAlgebra.indicatorSum ℤ C +
          (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ \ C)) ∧
    ((SimpleGraph.mulCayley (S : Set G)).IsProperRegularSet a b (C : Set G) ↔
      MonoidAlgebra.indicatorSum ℤ S * MonoidAlgebra.indicatorSum ℤ C +
        ((b : ℤ) - (a : ℤ)) • MonoidAlgebra.indicatorSum ℤ C =
        (b : ℤ) • MonoidAlgebra.indicatorSum ℤ (Finset.univ : Finset G)) := by
  have himg_eq : ∀ x : G, S.image (· * x) = S.image (x * ·) := fun x ↦ by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨x⁻¹ * s * x, by simpa using hconj x⁻¹ s hs, by simp [mul_assoc]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨x * s * x⁻¹, hconj x s hs, by simp [mul_assoc]⟩
  have hcomm := MonoidAlgebra.indicatorSum_mul_comm_of_conj_closed ℤ hconj
    (MonoidAlgebra.indicatorSum ℤ C)
  obtain ⟨hr1, hr2, hr3⟩ := cayley_isRegularSet_iff_monoidAlgebra_right (C := C) h1 hsymm a b
  refine ⟨?_, ?_, ?_⟩
  · rw [hr1]
    simp_rw [himg_eq]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hne, hnu, h⟩⟩
  · rw [hr2, hcomm]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hne, hnu, h⟩⟩
  · rw [hr3, hcomm]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hne, hnu, h⟩⟩

/-- Integer-parameter complement duality for `(a, b)`-regular sets in a locally finite `d`-regular
graph (holding without connectedness or inequality side conditions). -/
theorem hasRegularSet_int_iff_compl {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℤ) :
    (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
      (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = a) ∧
      (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = b)) ↔
    (∃ C : Set V, C.Nonempty ∧ C ≠ Set.univ ∧
      (∀ v ∈ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - b) ∧
      (∀ v ∉ C, ((G.neighborSet v ∩ C).ncard : ℤ) = (d : ℤ) - a)) :=
  hreg.exists_isProperRegularSet_int_iff_compl a b

/-- Natural-parameter complement duality for `SimpleGraph.HasProperRegularSet` in a locally finite
`d`-regular graph when `a ≤ d` and `b ≤ d`. -/
theorem hasRegularSet_nat_iff_compl {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d a b : ℕ} (hreg : G.IsRegularOfDegree d) (ha : a ≤ d) (hb : b ≤ d) :
    G.HasProperRegularSet a b ↔ G.HasProperRegularSet (d - b) (d - a) :=
  hreg.hasProperRegularSet_iff_compl ha hb

/-- Complement duality equivalence for `SimpleGraph.IsProperRegularSet` in a locally finite
`d`-regular graph. -/
theorem isProperRegularSet_compl_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d a b : ℕ} (hreg : G.IsRegularOfDegree d) {C : Set V} :
    G.IsProperRegularSet a b C ↔ a ≤ d ∧ b ≤ d ∧ G.IsProperRegularSet (d - b) (d - a) Cᶜ := by
  refine ⟨fun h ↦ ⟨h.le_degree_left hreg, h.le_degree_right hreg, hreg.isProperRegularSet_compl h⟩,
    ?_⟩
  rintro ⟨ha, hb, hc⟩
  have hcc := hreg.isProperRegularSet_compl hc
  rwa [Nat.sub_sub_self ha, Nat.sub_sub_self hb, compl_compl] at hcc

end GroupAlgebraAndComplement

/-! ### 4. Coprime-Parameter Reductions and Quartic Nonexistence -/

section ReductionsAndNonexistence

/-- The symmetric generating finset `{x ^ (k i), x ^ (-(k i)) | i : Fin r}` in
`Multiplicative (ZMod n)` for a multi-jump circulant graph. -/
def circulantMultiFinset (n : ℕ) {r : ℕ} (k : Fin r → ℕ) : Finset (Multiplicative (ZMod n)) :=
  Finset.univ.biUnion fun i ↦ {circulantGen n (k i), circulantGen n (-(k i : ℤ))}

/-- Definitional unfolding of `circulantMultiFinset`. -/
theorem circulantMultiFinset_def (n : ℕ) {r : ℕ} (k : Fin r → ℕ) :
    circulantMultiFinset n k =
      Finset.univ.biUnion fun i ↦ {circulantGen n (k i), circulantGen n (-(k i : ℤ))} := rfl

@[simp, grind =]
theorem mem_circulantMultiFinset {n r : ℕ} {k : Fin r → ℕ} {g : Multiplicative (ZMod n)} :
    g ∈ circulantMultiFinset n k ↔
      ∃ i : Fin r, g = circulantGen n (k i) ∨ g = circulantGen n (-(k i : ℤ)) := by
  simp [circulantMultiFinset_def]

/-- If `0 < n`, `0 < r`, `k : Fin r → ℕ` has positive entries, and `gcd(n, k₁, ..., kᵣ) = 1`, then
the multi-jump circulant graph is isomorphic to one with positive jumps `k'` satisfying
`gcd(k'₁, ..., k'ᵣ) = 1`. -/
theorem circulantMultiGraph_iso_gcd_one {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (k : Fin r → ℕ) (hk : ∀ i : Fin r, 0 < k i)
    (hgcd : Nat.gcd n (Finset.univ.gcd k) = 1) :
    ∃ k' : Fin r → ℕ, (∀ i : Fin r, 0 < k' i) ∧ Finset.univ.gcd k' = 1 ∧
      Nonempty
        (SimpleGraph.mulCayley (circulantMultiFinset n k : Set (Multiplicative (ZMod n))) ≃g
          SimpleGraph.mulCayley (circulantMultiFinset n k' : Set (Multiplicative (ZMod n)))) := by
  have : NeZero n := ⟨hn.ne'⟩
  set d : ℕ := Finset.univ.gcd k
  have hd_cop : Nat.Coprime d n := (Nat.gcd_comm d n).trans hgcd
  obtain ⟨y, _, hy_cop, hy_mod⟩ := exists_pos_coprime_mul_modEq hn dvd_rfl hd_cop
  let i₀ : Fin r := ⟨0, hr⟩
  have hd_pos : 0 < d := by
    refine Nat.pos_of_ne_zero fun hd0 ↦ ?_
    have hk0 : k i₀ = 0 := (Finset.gcd_eq_zero_iff.mp hd0) i₀ (Finset.mem_univ i₀)
    exact (hk i₀).ne' hk0
  let k' : Fin r → ℕ := fun i ↦ k i / d
  have hk'_mul : ∀ i : Fin r, d * k' i = k i := fun i ↦
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hk'_pos : ∀ i : Fin r, 0 < k' i := fun i ↦ by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := hk'_mul i
    rw [h0, mul_zero] at this
    exact (hk i).ne' this.symm
  have hk'_gcd : Finset.univ.gcd k' = 1 :=
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hk i₀).ne'
  have hgen_mul : ∀ i : Fin r,
      circulantGen n ((k i : ℤ) * (y : ℤ)) = circulantGen n (k' i : ℤ) := fun i ↦ by
    rw [circulantGen_eq_iff, ← hk'_mul i]
    have hmod_z : ((d * y : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (n : ℤ)] :=
      Int.natCast_modEq_iff.mpr hy_mod
    have hmul := hmod_z.mul_right (k' i : ℤ)
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  let e := zmodMulEquivOfCoprime hy_cop
  have himg :
      e '' (circulantMultiFinset n k : Set (Multiplicative (ZMod n))) =
        (circulantMultiFinset n k' : Set (Multiplicative (ZMod n))) := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, mem_circulantMultiFinset]
    constructor
    · rintro ⟨a, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨i, Or.inl (by
          rw [zmodMulEquivOfCoprime_circulantGen hy_cop, hgen_mul i])⟩
      · exact ⟨i, Or.inr (by
          rw [zmodMulEquivOfCoprime_circulantGen hy_cop, neg_mul, circulantGen_neg,
            hgen_mul i, ← circulantGen_neg])⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨circulantGen n (k i), ⟨i, Or.inl rfl⟩, by
          rw [zmodMulEquivOfCoprime_circulantGen hy_cop, hgen_mul i]⟩
      · exact ⟨circulantGen n (-(k i : ℤ)), ⟨i, Or.inr rfl⟩, by
          rw [zmodMulEquivOfCoprime_circulantGen hy_cop, neg_mul, circulantGen_neg,
            hgen_mul i, ← circulantGen_neg]⟩
  refine ⟨k', hk'_pos, hk'_gcd, ⟨?_⟩⟩
  rw [← himg]
  exact mulCayleyIsoOfMulEquiv e (circulantMultiFinset n k : Set (Multiplicative (ZMod n)))

/-- If `0 < n`, `0 < k`, `0 < ℓ`, and `gcd(n, k, ℓ) = 1`, then `circulantQuarticGraph n k ℓ` is
isomorphic to `circulantQuarticGraph n k' ℓ'` for some positive integers `k', ℓ'` with
`Nat.gcd k' ℓ' = 1`. -/
theorem circulantQuarticGraph_iso_gcd_one {n k ℓ : ℕ} (hn : 0 < n) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd n (Nat.gcd k ℓ) = 1) :
    ∃ k' ℓ' : ℕ, 0 < k' ∧ 0 < ℓ' ∧ Nat.gcd k' ℓ' = 1 ∧
      Nonempty (circulantQuarticGraph n k ℓ ≃g circulantQuarticGraph n k' ℓ') := by
  let f : Fin 2 → ℕ := ![k, ℓ]
  have hf_pos : ∀ i : Fin 2, 0 < f i := fun i ↦ by fin_cases i <;> assumption
  have hf_gcd : Finset.univ.gcd f = Nat.gcd k ℓ := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.gcd_insert, Finset.gcd_singleton]
    simp [f, gcd_eq_nat_gcd]
  have hgcd' : Nat.gcd n (Finset.univ.gcd f) = 1 := by rwa [hf_gcd]
  obtain ⟨k', hk'_pos, hk'_gcd, ⟨iso⟩⟩ :=
    circulantMultiGraph_iso_gcd_one hn Nat.two_pos f hf_pos hgcd'
  have hgcd_pair : Nat.gcd (k' 0) (k' 1) = 1 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.gcd_insert, Finset.gcd_singleton] at hk'_gcd
    simpa [gcd_eq_nat_gcd] using hk'_gcd
  have hset_eq : ∀ g : Fin 2 → ℕ,
      (circulantMultiFinset n g : Set (Multiplicative (ZMod n))) =
        circulantQuarticSet n (g 0) (g 1) := fun g ↦ by
    ext x
    simp only [Finset.mem_coe, mem_circulantMultiFinset, mem_circulantQuarticSet,
      Fin.exists_fin_two]
    tauto
  have hset_f :
      (circulantMultiFinset n f : Set (Multiplicative (ZMod n))) =
        circulantQuarticSet n k ℓ := by
    simpa [f] using hset_eq f
  refine ⟨k' 0, k' 1, hk'_pos 0, hk'_pos 1, hgcd_pair, ⟨?_⟩⟩
  rw [circulantQuarticGraph_def, circulantQuarticGraph_def, ← hset_eq k', ← hset_f]
  exact iso

/-- If `circulantQuarticGraph n k ℓ` is `4`-regular, then `n` divides neither `2 * k` nor
`2 * ℓ` (integer form). -/
theorem not_dvd_two_mul_of_quartic {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ¬ ((n : ℤ) ∣ 2 * k) ∧ ¬ ((n : ℤ) ∣ 2 * ℓ) := by
  have hcard : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · have hkeq : circulantGen n k = circulantGen n (-k) := by
      rw [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul]
      exact hdvd
    have hsub : circulantQuarticFinset n k ℓ =
        {circulantGen n (-k), circulantGen n ℓ, circulantGen n (-ℓ)} := by
      ext g
      simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, hkeq]
      tauto
    have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
      rw [hsub]; exact Finset.card_le_three
    omega
  · have hℓeq : circulantGen n ℓ = circulantGen n (-ℓ) := by
      rw [circulantGen_eq_iff_dvd, sub_neg_eq_add, ← two_mul]
      exact hdvd
    have hsub : circulantQuarticFinset n k ℓ =
        {circulantGen n k, circulantGen n (-k), circulantGen n (-ℓ)} := by
      ext g
      simp only [mem_circulantQuarticFinset, Finset.mem_insert, Finset.mem_singleton, hℓeq]
      tauto
    have hle : (circulantQuarticFinset n k ℓ).card ≤ 3 := by
      rw [hsub]; exact Finset.card_le_three
    omega

/-- Natural-number version of `not_dvd_two_mul_of_quartic`. -/
theorem not_dvd_two_mul_nat_of_quartic {n k ℓ : ℕ} [NeZero n]
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ¬ (n ∣ 2 * k) ∧ ¬ (n ∣ 2 * ℓ) := by
  obtain ⟨hk, hℓ⟩ := not_dvd_two_mul_of_quartic hreg
  refine ⟨fun h ↦ hk ?_, fun h ↦ hℓ ?_⟩
  · exact_mod_cast h
  · exact_mod_cast h

/-- Every connected `4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` is isomorphic
to `circulantQuarticGraph n k' ℓ'` for some positive integers `k', ℓ'` with `Nat.gcd k' ℓ' = 1`. -/
theorem connected_quartic_iso_gcd_one {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hconn : (circulantQuarticGraph n k ℓ).Connected)
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ∃ k' ℓ' : ℕ, 0 < k' ∧ 0 < ℓ' ∧ Nat.gcd k' ℓ' = 1 ∧
      Nonempty (circulantQuarticGraph n k ℓ ≃g circulantQuarticGraph n k' ℓ') := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hgcd : Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs) = 1 :=
    circulantQuarticGraph_connected_iff.mp hconn
  obtain ⟨hn2k, hn2ℓ⟩ := not_dvd_two_mul_of_quartic hreg
  have hk_pos : 0 < k.natAbs := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hn2k ?_
    rw [Int.natAbs_eq_zero.mp h0, mul_zero]
    exact dvd_zero _
  have hℓ_pos : 0 < ℓ.natAbs := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hn2ℓ ?_
    rw [Int.natAbs_eq_zero.mp h0, mul_zero]
    exact dvd_zero _
  have habs_eq : circulantQuarticGraph n k ℓ = circulantQuarticGraph n k.natAbs ℓ.natAbs := by
    have hk_eq : circulantQuarticGraph n k ℓ = circulantQuarticGraph n k.natAbs ℓ := by
      rcases Int.natAbs_eq k with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h, circulantQuarticGraph_neg_left]
    rw [hk_eq]
    rcases Int.natAbs_eq ℓ with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h, circulantQuarticGraph_neg_right]
  obtain ⟨k', ℓ', hk', hℓ', hcop, ⟨iso⟩⟩ :=
    circulantQuarticGraph_iso_gcd_one hn hk_pos hℓ_pos hgcd
  refine ⟨k', ℓ', hk', hℓ', hcop, ⟨?_⟩⟩
  rw [habs_eq]
  exact iso

/-- A `4`-regular circulant quartic graph admits no `(4, b)`-regular set for any `0 < b`. -/
theorem not_hasRegularSet_four_left {n b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) (hb : 0 < b) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 4 b :=
  hreg.not_hasProperRegularSet_degree_of_pos hb

/-- A connected circulant quartic graph admits no `(a, 0)`-regular set for any `a : ℕ`. -/
theorem not_hasRegularSet_zero_right {n a : ℕ} [NeZero n] {k ℓ : ℤ}
    (hconn : (circulantQuarticGraph n k ℓ).Connected) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet a 0 :=
  hconn.not_hasProperRegularSet_zero a

/-- Explicit `(E3)` reduction by `d = Nat.gcd k ℓ`: if `0 < n`, `0 < k`, `0 < ℓ`, and
`Nat.gcd n (Nat.gcd k ℓ) = 1`, then `Nat.Coprime d n`, `0 < k / d`, `0 < ℓ / d`,
`Nat.Coprime (k / d) (ℓ / d)`, and `circulantQuarticGraph n k ℓ` is isomorphic to
`circulantQuarticGraph n (k / d) (ℓ / d)`. -/
theorem circulantQuarticGraph_iso_gcd_div {n k ℓ : ℕ} (hn : 0 < n) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd n (Nat.gcd k ℓ) = 1) :
    let d := Nat.gcd k ℓ
    Nat.Coprime d n ∧ 0 < k / d ∧ 0 < ℓ / d ∧ Nat.Coprime (k / d) (ℓ / d) ∧
      Nonempty (circulantQuarticGraph n k ℓ ≃g circulantQuarticGraph n (k / d) (ℓ / d)) := by
  intro d
  have hd_cop : Nat.Coprime d n := (Nat.gcd_comm d n).trans hgcd
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left ℓ hk
  have hdk : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k ℓ)
  have hdℓ : d * (ℓ / d) = ℓ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k ℓ)
  have hk_div_pos : 0 < k / d :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k ℓ)) hd_pos
  have hℓ_div_pos : 0 < ℓ / d :=
    Nat.div_pos (Nat.le_of_dvd hℓ (Nat.gcd_dvd_right k ℓ)) hd_pos
  have hcop_div : Nat.Coprime (k / d) (ℓ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨u, _, hu_cop, hu_mod⟩ := exists_pos_coprime_mul_modEq hn dvd_rfl hd_cop
  obtain ⟨iso⟩ := circulantQuarticGraph_iso_mul_coprime hu_cop (k : ℤ) (ℓ : ℤ)
  have hu_mod_z : ((d : ℤ) * (u : ℤ)) ≡ (1 : ℤ) [ZMOD (n : ℤ)] := by
    simpa [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hu_mod
  have hk_mod : ((k : ℤ) * (u : ℤ)) ≡ ((k / d : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    have hmul := hu_mod_z.mul_right ((k / d : ℕ) : ℤ)
    have hleft : ((d : ℤ) * (u : ℤ)) * ((k / d : ℕ) : ℤ) = (k : ℤ) * (u : ℤ) := by
      rw [mul_right_comm, ← Nat.cast_mul, hdk]
    rwa [hleft, one_mul] at hmul
  have hℓ_mod : ((ℓ : ℤ) * (u : ℤ)) ≡ ((ℓ / d : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    have hmul := hu_mod_z.mul_right ((ℓ / d : ℕ) : ℤ)
    have hleft : ((d : ℤ) * (u : ℤ)) * ((ℓ / d : ℕ) : ℤ) = (ℓ : ℤ) * (u : ℤ) := by
      rw [mul_right_comm, ← Nat.cast_mul, hdℓ]
    rwa [hleft, one_mul] at hmul
  have hgraph_eq :
      circulantQuarticGraph n ((k : ℤ) * (u : ℤ)) ((ℓ : ℤ) * (u : ℤ)) =
        circulantQuarticGraph n (k / d) (ℓ / d) :=
    circulantQuarticGraph_congr hk_mod hℓ_mod
  refine ⟨hd_cop, hk_div_pos, hℓ_div_pos, hcop_div, ⟨?_⟩⟩
  rw [← hgraph_eq]
  exact iso

end ReductionsAndNonexistence

end Papers.arxiv_2609_09414
