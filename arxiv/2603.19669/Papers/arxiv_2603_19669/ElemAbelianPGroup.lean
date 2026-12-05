module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.Defs
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Structural and Spectral Properties of $\Gamma(\mathbb{Z}_p^{(n)})$

This module formalizes Section 3 of `POE_GROUP_WISE.tex`
(`arXiv:2603.19669`, lines 156–698) for elementary abelian $p$-groups `Fin n → ZMod p` and
`ZMod p` where `p` is an odd prime (`p.Prime`, `2 < p`) and `1 ≤ n`:

1. **Element orders, adjacency, and degrees**: every nonzero element of `Fin n → ZMod p` has
   additive order `p`; `0` is adjacent to all nonzero elements (`degree 0 = p ^ n - 1`), and each
   nonzero `x` is adjacent to all elements except `x` and `-x` (`degree x = p ^ n - 2`).
2. **Join–cocktail-party isomorphism**: partitioning nonzero elements into inverse pairs `{x, -x}`
   exhibits `poeAddGraph (Fin n → ZMod p) ≃g (⊥ : SimpleGraph Unit).join (cocktailPartyGraph d)`
   for `d = (p ^ n - 1) / 2`, together with `poeAddGraphFinOneZModIso`.
3. **Cocktail party and complement spectra**: exact characteristic polynomials of
   `SimpleGraph.cocktailPartyGraph d` via `SimpleGraph.cocktailPartyEigenbasis`, and of its
   complement `(SimpleGraph.cocktailPartyGraph d)ᶜ` via `charpoly_adjMatrix_of_fiberIso` into
   `Fin d` copies of `K₂`.
4. **Characteristic polynomial, splitting, irrational roots, and multiplicities**: exact formula for
   `((poeAddGraph (Fin n → ZMod p)).adjMatrix ℝ).charpoly`, splitting and irrationality of the two
   quadratic eigenvalues `(p ^ n - 3 ± √((p ^ n - 1) ^ 2 + 4)) / 2`, exact `spectrumMultiset`,
   exact `eigenvalueMultiplicity` formulas, and specialization to `poeAddGraph (ZMod p)` (`n = 1`).
5. **Concrete witnesses**: vertex count, degree, and multiplicity checks on `Fin 2 → ZMod 3`
   (`card_fin_two_zmod_three`, `9` vertices) and `Fin 2 → ZMod 5` (`card_fin_two_zmod_five`, `25`
   vertices).

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 3 (`\label{Properties_of_first_group}`, lines 156–698):
  - Figure 1 (`\label{Z_p_n_graphs}`, lines 159–571): `card_fin_two_zmod_three`,
    `poeAddGraph_fin_two_zmod_three_degree_zero`, `poeAddGraph_fin_two_zmod_three_degree_zero_one`,
    `eigenvalueMultiplicity_fin_two_zmod_three_zero`,
    `eigenvalueMultiplicity_fin_two_zmod_three_neg_two`, `card_fin_two_zmod_five`,
    `poeAddGraph_fin_two_zmod_five_degree_zero`, `poeAddGraph_fin_two_zmod_five_degree_zero_one`,
    `eigenvalueMultiplicity_fin_two_zmod_five_zero`,
    `eigenvalueMultiplicity_fin_two_zmod_five_neg_two`.
  - Structural & degree paragraph (lines 576–577): `addOrderOf_elemAbelian_eq_prime`,
    `poeAddGraph_elemAbelian_adj_iff`, `elemAbelian_ne_neg_of_ne_zero`,
    `poeAddGraph_elemAbelian_degree_zero`, `poeAddGraph_elemAbelian_degree_ne_zero`,
    `poeAddGraphFinOneZModIso`, `poeAddGraphElemAbelianIsoJoinCocktail`.
  - `\label{First spectral theorem}` (lines 578–691): `charpoly_adjMatrix_poeAddGraph_elemAbelian`,
    `irrational_elemAbelianRootPos`, `irrational_elemAbelianRootNeg`,
    `splits_elemAbelian_quadratic`, `spectrumMultiset_poeAddGraph_elemAbelian`,
    `eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero`,
    `eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two`,
    `eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootPos`,
    `eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootNeg`,
    `eigenvalueMultiplicity_poeAddGraph_elemAbelian_eq_zero_of_ne`.
  - `\label{spectra_of_Z_p}` (lines 693–695): `poeAddGraph_zmod_degree_zero`,
    `poeAddGraph_zmod_degree_ne_zero`, `charpoly_adjMatrix_poeAddGraph_zmod`,
    `spectrumMultiset_poeAddGraph_zmod`, `eigenvalueMultiplicity_poeAddGraph_zmod_zero`,
    `eigenvalueMultiplicity_poeAddGraph_zmod_neg_two`,
    `eigenvalueMultiplicity_poeAddGraph_zmod_rootPos`,
    `eigenvalueMultiplicity_poeAddGraph_zmod_rootNeg`,
    `eigenvalueMultiplicity_poeAddGraph_zmod_eq_zero_of_ne`.

  - Introduction item 4 (`POE_GROUP_WISE.tex`, lines 94–95):
    `spectrumMultiset_poeAddGraph_of_addEquiv_elemAbelian`,
    `spectrumMultiset_poeGraph_of_mulEquiv_elemAbelian`,
    `eigenvalueMultiplicity_poeGraph_of_mulEquiv_elemAbelian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial
open scoped Matrix Papers.arxiv_2603_19669

/-! ### 1. Element Orders, Degrees, and Cocktail-Party Join Isomorphism -/

section StructureAndDegrees

/-- Every nonzero element `x : Fin n → ZMod p` has additive order `p` when `p` is prime. -/
theorem addOrderOf_elemAbelian_eq_prime {p n : ℕ} (hp : p.Prime)
    {x : Fin n → ZMod p} (hx : x ≠ 0) :
    addOrderOf x = p := by
  have hpx : p • x = 0 := by
    ext i
    simp [nsmul_eq_mul]
  have hdvd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hx
  · exact hp'

/-- Two vertices `x, y : Fin n → ZMod p` are adjacent in `poeAddGraph` iff `x ≠ y` and
`x ≠ -y` when `p` is prime. -/
theorem poeAddGraph_elemAbelian_adj_iff {p n : ℕ} (hp : p.Prime)
    (x y : Fin n → ZMod p) :
    (poeAddGraph (Fin n → ZMod p)).Adj x y ↔ x ≠ y ∧ x ≠ -y := by
  rw [poeAddGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun hprime heq ↦ ?_, fun hne ↦ ?_⟩
  · have hxy0 : x + y = 0 := eq_neg_iff_add_eq_zero.mp heq
    rw [hxy0, addOrderOf_zero] at hprime
    exact Nat.not_prime_one hprime
  · have hxy0 : x + y ≠ 0 := fun h0 ↦ hne (eq_neg_iff_add_eq_zero.mpr h0)
    rw [addOrderOf_elemAbelian_eq_prime hp hxy0]
    exact hp

/-- In `poeAddGraph (Fin n → ZMod p)` (`p` prime), `0` is adjacent to `x` iff `x ≠ 0`. -/
theorem poeAddGraph_elemAbelian_adj_zero_iff {p n : ℕ} (hp : p.Prime)
    (x : Fin n → ZMod p) :
    (poeAddGraph (Fin n → ZMod p)).Adj 0 x ↔ x ≠ 0 := by
  rw [poeAddGraph_elemAbelian_adj_iff hp]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun h0 ↦ h (neg_eq_zero.mp h0.symm)⟩⟩

/-- In `Fin n → ZMod p` for an odd prime `p`, no nonzero element equals its own additive
inverse. -/
theorem elemAbelian_ne_neg_of_ne_zero {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {x : Fin n → ZMod p} (hx : x ≠ 0) :
    x ≠ -x := by
  intro hxeq
  have h2x : 2 • x = 0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hxeq
  have hdvd : p ∣ 2 := addOrderOf_elemAbelian_eq_prime hp hx ▸
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2x
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- No element `x : Fin n → ZMod p` is adjacent to `-x` in `poeAddGraph`. -/
theorem poeAddGraph_elemAbelian_not_adj_neg {p n : ℕ} (hp : p.Prime)
    (x : Fin n → ZMod p) :
    ¬ (poeAddGraph (Fin n → ZMod p)).Adj x (-x) := by
  rw [poeAddGraph_elemAbelian_adj_iff hp]
  intro h
  exact h.2 (neg_neg x).symm

/-- The identity `0` has degree `p ^ n - 1` in `poeAddGraph (Fin n → ZMod p)`. -/
theorem poeAddGraph_elemAbelian_degree_zero {p n : ℕ} [NeZero p] (hp : p.Prime) :
    (poeAddGraph (Fin n → ZMod p)).degree 0 = p ^ n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (poeAddGraph (Fin n → ZMod p)).neighborFinset 0 = Finset.univ.erase 0 := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, poeAddGraph_elemAbelian_adj_zero_iff hp,
      Finset.mem_erase, and_iff_left (Finset.mem_univ x)]
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Every nonzero element `x` has degree `p ^ n - 2` in `poeAddGraph (Fin n → ZMod p)` for an
odd prime `p`. -/
theorem poeAddGraph_elemAbelian_degree_ne_zero {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) {x : Fin n → ZMod p} (hx : x ≠ 0) :
    (poeAddGraph (Fin n → ZMod p)).degree x = p ^ n - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (poeAddGraph (Fin n → ZMod p)).neighborFinset x =
      (Finset.univ.erase x).erase (-x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, poeAddGraph_elemAbelian_adj_iff hp,
      Finset.mem_erase, Finset.mem_erase, and_iff_left (Finset.mem_univ y)]
    exact ⟨fun ⟨hxy, hxny⟩ ↦ ⟨fun hy ↦ hxny (neg_eq_iff_eq_neg.mp hy.symm), fun hy ↦ hxy hy.symm⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨fun hxy ↦ hy2 hxy.symm, fun hxny ↦ hy1 (neg_eq_iff_eq_neg.mp hxny.symm)⟩⟩
  have hmem : -x ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨(elemAbelian_ne_neg_of_ne_zero hp hp2 hx).symm, Finset.mem_univ _⟩
  rw [hnb, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  omega

/-- Graph isomorphism `poeAddGraph (Fin 1 → ZMod p) ≃g poeAddGraph (ZMod p)`. -/
def poeAddGraphFinOneZModIso (p : ℕ) :
    poeAddGraph (Fin 1 → ZMod p) ≃g poeAddGraph (ZMod p) where
  toEquiv := (AddEquiv.funUnique (Fin 1) (ZMod p)).toEquiv
  map_rel_iff' {x y} := by
    change (poeAddGraph (ZMod p)).Adj (x 0) (y 0) ↔
      (poeAddGraph (Fin 1 → ZMod p)).Adj x y
    rw [poeAddGraph_adj, poeAddGraph_adj]
    have hinj := (AddEquiv.funUnique (Fin 1) (ZMod p)).injective
    have hord : addOrderOf (x 0 + y 0) = addOrderOf (x + y) := by
      simpa using (AddEquiv.funUnique (Fin 1) (ZMod p)).addOrderOf_eq (x + y)
    exact and_congr hinj.ne_iff (by rw [hord])

@[simp]
theorem poeAddGraphFinOneZModIso_apply (p : ℕ) (x : Fin 1 → ZMod p) :
    poeAddGraphFinOneZModIso p x = x 0 := by
  rfl

@[simp]
theorem poeAddGraphFinOneZModIso_symm_apply (p : ℕ) (a : ZMod p) (i : Fin 1) :
    (poeAddGraphFinOneZModIso p).symm a i = a := by
  rfl

private lemma filter_ne_zero_nonempty {p n : ℕ} {x : Fin n → ZMod p} (hx : x ≠ 0) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  exact hx (funext fun i ↦ not_not.mp (hne (Finset.mem_univ i)))

private def firstNonzeroCoord {p n : ℕ} (x : Fin n → ZMod p) (hx : x ≠ 0) : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).min' (filter_ne_zero_nonempty hx)

private lemma firstNonzeroCoord_spec {p n : ℕ} (x : Fin n → ZMod p) (hx : x ≠ 0) :
    x (firstNonzeroCoord x hx) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_ne_zero_nonempty hx))).2

private lemma firstNonzeroCoord_neg {p n : ℕ} (x : Fin n → ZMod p) (hx : x ≠ 0) :
    firstNonzeroCoord (-x) (neg_ne_zero.mpr hx) = firstNonzeroCoord x hx := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (-x) i ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := by
    ext i
    simp
  simp only [firstNonzeroCoord, hfilt]

private def isPosRep {p n : ℕ} (x : Fin n → ZMod p) : Bool :=
  if h : x ≠ 0 then decide (2 * (x (firstNonzeroCoord x h)).val < p) else false

private lemma ne_zero_of_isPosRep {p n : ℕ} {x : Fin n → ZMod p} (hx : isPosRep x = true) :
    x ≠ 0 := by
  intro h0
  simp [isPosRep, h0] at hx

private lemma isPosRep_neg {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {x : Fin n → ZMod p} (hx : x ≠ 0) :
    isPosRep (-x) = ! isPosRep x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  let k := firstNonzeroCoord x hx
  have hxk : x k ≠ 0 := firstNonzeroCoord_spec x hx
  have hval_lt : (x k).val < p := ZMod.val_lt (x k)
  have hval_pos : 0 < (x k).val :=
    Nat.pos_of_ne_zero fun h0 ↦ hxk ((ZMod.val_eq_zero (x k)).mp h0)
  have hneg_val : (-(x k)).val = p - (x k).val := by
    rw [ZMod.neg_val]
    simp [hxk]
  have hne_half : 2 * (x k).val ≠ p := by
    intro heq
    obtain ⟨m, rfl⟩ := hodd
    omega
  dsimp only [isPosRep]
  split_ifs
  rw [firstNonzeroCoord_neg x hx]
  change decide (2 * (-(x k)).val < p) = ! decide (2 * (x k).val < p)
  by_cases hlt : 2 * (x k).val < p
  · have hge : ¬ (2 * (-(x k)).val < p) := by rw [hneg_val]; omega
    simp [hlt, hge]
  · have hlt' : 2 * (-(x k)).val < p := by rw [hneg_val]; omega
    simp [hlt, hlt']

private lemma equiv_half_card {p n : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p) :
    Fintype.card {x : Fin n → ZMod p // isPosRep x = true} = (p ^ n - 1) / 2 := by
  let Half := {x : Fin n → ZMod p // isPosRep x = true}
  let NZ := {x : Fin n → ZMod p // x ≠ 0}
  let e : Half × Bool ≃ NZ :=
    { toFun := fun ⟨⟨x, hx⟩, b⟩ ↦
        if b then ⟨x, ne_zero_of_isPosRep hx⟩
        else ⟨-x, neg_ne_zero.mpr (ne_zero_of_isPosRep hx)⟩
      invFun := fun ⟨x, hx⟩ ↦
        if h : isPosRep x = true then (⟨x, h⟩, true)
        else (⟨-x, by rw [isPosRep_neg hp hp2 hx]; simp [h]⟩, false)
      left_inv := fun ⟨⟨x, hx⟩, b⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hneg : isPosRep (-x) = false := by
            rw [isPosRep_neg hp hp2 (ne_zero_of_isPosRep hx), hx]; rfl
          simp [hneg]
        · simp [hx]
      right_inv := fun ⟨x, hx⟩ ↦ by
        by_cases h : isPosRep x = true
        · simp [h]
        · simp [h] }
  have hcard_nz : Fintype.card NZ = p ^ n - 1 := by
    rw [show Fintype.card NZ = Fintype.card (Fin n → ZMod p) - 1 from by
      simp [NZ], Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hmul : Fintype.card Half * 2 = p ^ n - 1 := by
    calc Fintype.card Half * 2
        = Fintype.card (Half × Bool) := by simp
      _ = Fintype.card NZ := Fintype.card_congr e
      _ = p ^ n - 1 := hcard_nz
  rw [← hmul, Nat.mul_div_cancel _ (by decide)]

/-- Explicit graph isomorphism from `poeAddGraph (Fin n → ZMod p)` (for an odd prime `p`) to
the join of the single-vertex graph `⊥ : SimpleGraph Unit` with `cocktailPartyGraph d`, where
`d = (p ^ n - 1) / 2`. -/
noncomputable def poeAddGraphElemAbelianIsoJoinCocktail {p n : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) :
    poeAddGraph (Fin n → ZMod p) ≃g
      (⊥ : SimpleGraph Unit).join (SimpleGraph.cocktailPartyGraph ((p ^ n - 1) / 2)) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  let eHalf : {x : Fin n → ZMod p // isPosRep x = true} ≃ Fin ((p ^ n - 1) / 2) :=
    Fintype.equivFinOfCardEq (equiv_half_card hp hp2)
  let toFun : (Fin n → ZMod p) → Unit ⊕ (Fin ((p ^ n - 1) / 2) × Bool) := fun x ↦
    if hx : x = 0 then .inl ()
    else if hpos : isPosRep x = true then .inr (eHalf ⟨x, hpos⟩, true)
    else .inr (eHalf ⟨-x, by rw [isPosRep_neg hp hp2 hx]; simp [hpos]⟩, false)
  let invFun : Unit ⊕ (Fin ((p ^ n - 1) / 2) × Bool) → (Fin n → ZMod p)
    | .inl () => 0
    | .inr (i, true) => (eHalf.symm i).1
    | .inr (i, false) => -(eHalf.symm i).1
  let eV : (Fin n → ZMod p) ≃ Unit ⊕ (Fin ((p ^ n - 1) / 2) × Bool) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; simp [toFun, invFun]
        · by_cases hpos : isPosRep x = true
          · simp [toFun, invFun, hx, hpos]
          · simp [toFun, invFun, hx, hpos]
      right_inv := by
        rintro (⟨⟩ | ⟨i, b⟩)
        · simp [toFun, invFun]
        · let y := eHalf.symm i
          have hy0 : y.1 ≠ 0 := ne_zero_of_isPosRep y.2
          cases b
          · have hny0 : -y.1 ≠ 0 := neg_ne_zero.mpr hy0
            have hnpos : isPosRep (-y.1) = false := by
              rw [isPosRep_neg hp hp2 hy0, y.2]; rfl
            simp [toFun, invFun, hny0, hnpos, y]
          · simp [toFun, invFun, hy0, y.2, y] }
  { toEquiv := eV
    map_rel_iff' := by
      intro u v
      have heV_symm_inl : eV.symm (.inl ()) = 0 := rfl
      have heV_symm_inr_t : ∀ i, eV.symm (.inr (i, true)) = (eHalf.symm i).1 := fun _ ↦ rfl
      have heV_symm_inr_f : ∀ i, eV.symm (.inr (i, false)) = -(eHalf.symm i).1 := fun _ ↦ rfl
      obtain ⟨a, rfl⟩ := eV.symm.surjective u
      obtain ⟨b, rfl⟩ := eV.symm.surjective v
      change ((⊥ : SimpleGraph Unit).join
          (SimpleGraph.cocktailPartyGraph ((p ^ n - 1) / 2))).Adj (eV (eV.symm a))
          (eV (eV.symm b)) ↔
        (poeAddGraph (Fin n → ZMod p)).Adj (eV.symm a) (eV.symm b)
      rw [eV.apply_symm_apply, eV.apply_symm_apply]
      rcases a with ⟨⟩ | ⟨i, b₁⟩ <;> rcases b with ⟨⟩ | ⟨j, b₂⟩
      · rw [heV_symm_inl, SimpleGraph.join_adj_inl, SimpleGraph.bot_adj,
          poeAddGraph_elemAbelian_adj_iff hp]
        simp
      · have hy0 : (eHalf.symm j).1 ≠ 0 := ne_zero_of_isPosRep (eHalf.symm j).2
        cases b₂
        · rw [heV_symm_inl, heV_symm_inr_f, poeAddGraph_elemAbelian_adj_zero_iff hp]
          simp [SimpleGraph.join_adj_inl_inr, hy0]
        · rw [heV_symm_inl, heV_symm_inr_t, poeAddGraph_elemAbelian_adj_zero_iff hp]
          simp [SimpleGraph.join_adj_inl_inr, hy0]
      · have hx0 : (eHalf.symm i).1 ≠ 0 := ne_zero_of_isPosRep (eHalf.symm i).2
        cases b₁
        · rw [heV_symm_inr_f, heV_symm_inl, poeAddGraph_elemAbelian_adj_iff hp]
          simp [SimpleGraph.join_adj_inr_inl, hx0]
        · rw [heV_symm_inr_t, heV_symm_inl, poeAddGraph_elemAbelian_adj_iff hp]
          simp [SimpleGraph.join_adj_inr_inl, hx0]
      · let x := eHalf.symm i
        let y := eHalf.symm j
        have hx0 : x.1 ≠ 0 := ne_zero_of_isPosRep x.2
        have hy0 : y.1 ≠ 0 := ne_zero_of_isPosRep y.2
        have hxny : x.1 ≠ -y.1 := by
          intro heq
          have hpos : isPosRep x.1 = ! isPosRep y.1 := by
            rw [heq]; exact isPosRep_neg hp hp2 hy0
          rw [x.2, y.2] at hpos
          exact Bool.false_ne_true hpos.symm
        have hij : i ≠ j ↔ x.1 ≠ y.1 := by
          rw [ne_eq, ne_eq, ← Subtype.ext_iff, eHalf.symm.apply_eq_iff_eq]
        have hnxny : -x.1 ≠ y.1 := fun h ↦ hxny (neg_eq_iff_eq_neg.mp h)
        cases b₁ <;> cases b₂
        · rw [heV_symm_inr_f, heV_symm_inr_f, SimpleGraph.join_adj_inr,
            SimpleGraph.cocktailPartyGraph_adj, poeAddGraph_elemAbelian_adj_iff hp,
            neg_neg, hij]
          exact ⟨fun h ↦ ⟨neg_inj.not.mpr h, hnxny⟩, fun h ↦ neg_inj.not.mp h.1⟩
        · rw [heV_symm_inr_f, heV_symm_inr_t, SimpleGraph.join_adj_inr,
            SimpleGraph.cocktailPartyGraph_adj, poeAddGraph_elemAbelian_adj_iff hp, hij]
          exact ⟨fun h ↦ ⟨hnxny, fun h2 ↦ h (neg_inj.mp h2)⟩,
            fun h hxy ↦ h.2 (congrArg Neg.neg hxy)⟩
        · rw [heV_symm_inr_t, heV_symm_inr_f, SimpleGraph.join_adj_inr,
            SimpleGraph.cocktailPartyGraph_adj, poeAddGraph_elemAbelian_adj_iff hp, hij, neg_neg]
          exact ⟨fun h ↦ ⟨hxny, h⟩, fun h ↦ h.2⟩
        · rw [heV_symm_inr_t, heV_symm_inr_t, SimpleGraph.join_adj_inr,
            SimpleGraph.cocktailPartyGraph_adj, poeAddGraph_elemAbelian_adj_iff hp, hij]
          exact ⟨fun h ↦ ⟨h, hxny⟩, fun h ↦ h.1⟩ }

@[simp]
theorem poeAddGraphElemAbelianIsoJoinCocktail_zero {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    poeAddGraphElemAbelianIsoJoinCocktail (n := n) hp hp2 0 = .inl () := by
  dsimp [poeAddGraphElemAbelianIsoJoinCocktail]
  simp

@[simp]
theorem poeAddGraphElemAbelianIsoJoinCocktail_symm_inl {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraphElemAbelianIsoJoinCocktail (n := n) hp hp2).symm (.inl ()) = 0 := by
  exact (poeAddGraphElemAbelianIsoJoinCocktail (n := n) hp hp2).toEquiv.symm_apply_eq.mpr
    (poeAddGraphElemAbelianIsoJoinCocktail_zero hp hp2).symm

end StructureAndDegrees

/-! ### 2. Characteristic Polynomials of Cocktail Party Graphs and Complements -/

section CocktailPartyCharpoly

private lemma charpoly_eq_prod_of_orthonormalBasis {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι]
    (A : Matrix V V ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    (μ : ι → ℝ) (h : ∀ i, A *ᵥ ⇑(b i) = μ i • ⇑(b i)) :
    A.charpoly = ∏ i : ι, (X - C (μ i)) := by
  classical
  let bFun : Module.Basis ι ℝ (V → ℝ) :=
    b.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))
  let e : (V → ℝ) ≃ₗ[ℝ] (ι → ℝ) := bFun.equiv (Pi.basisFun ℝ ι) (Equiv.refl ι)
  have hconj : e.conj A.toLin' = (Matrix.diagonal μ).toLin' := by
    refine (Pi.basisFun ℝ ι).ext fun i ↦ ?_
    have hesymm : e.symm (Pi.basisFun ℝ ι i) = bFun i := by
      rw [Module.Basis.equiv_symm, Equiv.refl_symm,
        Module.Basis.equiv_apply, Equiv.refl_apply]
    have heb : e (bFun i) = Pi.basisFun ℝ ι i := by
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    have hAb : A *ᵥ bFun i = μ i • bFun i := by
      simpa [bFun] using h i
    rw [LinearEquiv.conj_apply_apply, hesymm, Matrix.toLin'_apply, hAb,
      map_smul, heb, Matrix.toLin'_apply]
    ext j
    by_cases hij : j = i <;> simp [Pi.basisFun_apply, Matrix.mulVec_single, hij]
  rw [← Matrix.charpoly_toLin', ← e.charpoly_conj A.toLin', hconj,
    Matrix.charpoly_toLin', Matrix.charpoly_diagonal]

/-- Exact real adjacency characteristic polynomial of `SimpleGraph.cocktailPartyGraph d` for
`1 ≤ d`: `(X - C (2 * (d : ℝ) - 2)) * (X + 2) ^ (d - 1) * X ^ d`. -/
theorem charpoly_adjMatrix_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    ((SimpleGraph.cocktailPartyGraph d).adjMatrix ℝ).charpoly =
      (X - C (2 * (d : ℝ) - 2)) * (X + 2) ^ (d - 1) * X ^ d := by
  rw [charpoly_eq_prod_of_orthonormalBasis ((SimpleGraph.cocktailPartyGraph d).adjMatrix ℝ)
    (SimpleGraph.cocktailPartyEigenbasis d hd) (SimpleGraph.cocktailPartyEigenvalue d)
    (SimpleGraph.adjMatrix_mulVec_cocktailPartyEigenbasis d hd)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
  simp only [SimpleGraph.cocktailPartyEigenvalue_inl,
    SimpleGraph.cocktailPartyEigenvalue_inr_inl,
    SimpleGraph.cocktailPartyEigenvalue_inr_inr,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_neg, map_ofNat, map_zero, sub_zero]
  rw [show X - C (2 * ((d : ℝ) - 1)) = X - C (2 * (d : ℝ) - 2) by
    congr 2; ring]
  rw [show (X - -(2 : ℝ[X])) = X + 2 by ring, mul_assoc]

/-- Over any commutative ring `R`, the adjacency characteristic polynomial of the complement
`(SimpleGraph.cocktailPartyGraph d)ᶜ` (a disjoint union of `d` edges `K₂`) is `(X ^ 2 - 1) ^ d`. -/
theorem charpoly_adjMatrix_compl_cocktailPartyGraph (d : ℕ) (R : Type*) [CommRing R] :
    (((SimpleGraph.cocktailPartyGraph d)ᶜ).adjMatrix R).charpoly =
      (X ^ 2 - 1) ^ d := by
  let e : (Fin d × Bool) ≃ Σ _ : Fin d, Bool :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.1, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hwithin : ∀ u v, ((SimpleGraph.cocktailPartyGraph d)ᶜ).Adj u v →
      (e u).1 = (e v).1 := by
    intro u v h
    rw [SimpleGraph.compl_adj, SimpleGraph.cocktailPartyGraph_adj] at h
    exact not_not.mp h.2
  have hwithin' : ∀ i (w₁ w₂ : Bool),
      ((SimpleGraph.cocktailPartyGraph d)ᶜ).Adj (e.symm ⟨i, w₁⟩) (e.symm ⟨i, w₂⟩) ↔
        (⊤ : SimpleGraph Bool).Adj w₁ w₂ := by
    intro i w₁ w₂
    simp [e, SimpleGraph.compl_adj, SimpleGraph.cocktailPartyGraph_adj]
  rw [charpoly_adjMatrix_of_fiberIso ((SimpleGraph.cocktailPartyGraph d)ᶜ)
    (fun _ : Fin d ↦ (⊤ : SimpleGraph Bool)) e hwithin hwithin']
  have hK2 : ((⊤ : SimpleGraph Bool).adjMatrix R).charpoly = X ^ 2 - 1 := by
    rw [SimpleGraph.charpoly_adjMatrix_top (V := Bool) R, Fintype.card_bool]
    norm_num
    ring
  simp_rw [hK2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end CocktailPartyCharpoly

/-! ### 3. First Spectral Theorem for $\Gamma(\mathbb{Z}_p^{(n)})$ -/

section FirstSpectralTheorem

/-- Larger quadratic root `(p ^ n - 3 + √((p ^ n - 1) ^ 2 + 4)) / 2` of the non-integral spectral
factor of `poeAddGraph (Fin n → ZMod p)`. -/
noncomputable def elemAbelianRootPos (p n : ℕ) : ℝ :=
  (((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional expansion of `elemAbelianRootPos`. -/
theorem elemAbelianRootPos_def (p n : ℕ) :
    elemAbelianRootPos p n =
      (((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

/-- Smaller quadratic root `(p ^ n - 3 - √((p ^ n - 1) ^ 2 + 4)) / 2` of the non-integral spectral
factor of `poeAddGraph (Fin n → ZMod p)`. -/
noncomputable def elemAbelianRootNeg (p n : ℕ) : ℝ :=
  (((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional expansion of `elemAbelianRootNeg`. -/
theorem elemAbelianRootNeg_def (p n : ℕ) :
    elemAbelianRootNeg p n =
      (((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

private lemma disc_nat_not_isSquare {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSquare (k ^ 2 + 4) := by
  rintro ⟨s, hs⟩
  have h1 : k < s := by nlinarith
  have h2 : k + 1 ≤ s := h1
  nlinarith

private lemma disc_cast_eq {p n : ℕ} (hp2 : 2 < p) (hn : 1 ≤ n) :
    ((p ^ n : ℝ) - 1) ^ 2 + 4 = (((p ^ n - 1) ^ 2 + 4 : ℕ) : ℝ) := by
  have h3 : 3 ≤ p ^ n := by
    calc 3 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p ^ n), Nat.cast_one]
  norm_num

private lemma irrational_disc_sqrt {p n : ℕ} (hp2 : 2 < p) (hn : 1 ≤ n) :
    Irrational (Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) := by
  have h3 : 3 ≤ p ^ n := by
    calc 3 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [disc_cast_eq hp2 hn, irrational_sqrt_natCast_iff]
  exact disc_nat_not_isSquare (by omega)

/-- The larger quadratic eigenvalue `elemAbelianRootPos p n` is irrational for `2 < p`, `1 ≤ n`. -/
theorem irrational_elemAbelianRootPos {p n : ℕ} (hp2 : 2 < p) (hn : 1 ≤ n) :
    Irrational (elemAbelianRootPos p n) := by
  rw [elemAbelianRootPos_def]
  have hirr := (irrational_disc_sqrt hp2 hn).intCast_add ((p ^ n : ℤ) - 3)
  have hirr' : Irrational (((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) := by
    simpa [Int.cast_sub] using hirr
  exact hirr'.div_natCast (m := 2) (by decide)

/-- The smaller quadratic eigenvalue `elemAbelianRootNeg p n` is irrational for `2 < p`, `1 ≤ n`. -/
theorem irrational_elemAbelianRootNeg {p n : ℕ} (hp2 : 2 < p) (hn : 1 ≤ n) :
    Irrational (elemAbelianRootNeg p n) := by
  rw [elemAbelianRootNeg_def]
  have hirr := (irrational_disc_sqrt hp2 hn).intCast_sub ((p ^ n : ℤ) - 3)
  have hirr' : Irrational (((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) := by
    simpa [Int.cast_sub] using hirr
  exact hirr'.div_natCast (m := 2) (by decide)

/-- The two quadratic eigenvalues `elemAbelianRootNeg p n < elemAbelianRootPos p n` are strictly
ordered (hence distinct). -/
theorem elemAbelianRootNeg_lt_rootPos (p n : ℕ) :
    elemAbelianRootNeg p n < elemAbelianRootPos p n := by
  rw [elemAbelianRootNeg_def, elemAbelianRootPos_def]
  have hpos : 0 < Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Factorization of the quadratic spectral polynomial
`X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)` into linear factors over `ℝ`. -/
theorem elemAbelian_quadratic_eq_mul (p n : ℕ) :
    X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1) =
      (X - C (elemAbelianRootPos p n)) * (X - C (elemAbelianRootNeg p n)) := by
  rw [elemAbelianRootPos_def, elemAbelianRootNeg_def]
  have hsum : (((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2 +
      (((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2 =
      (p ^ n : ℝ) - 3 := by ring
  have hsq : Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4) ^ 2 = ((p ^ n : ℝ) - 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hprod : ((((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) *
      ((((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) =
      -((p ^ n : ℝ) - 1) := by
    have hdiff : ((((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) *
        ((((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) =
        (((p ^ n : ℝ) - 3) ^ 2 - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4) ^ 2) / 4 := by ring
    rw [hdiff, hsq]
    ring
  calc X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)
      = X ^ 2 - C ((((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2 +
          (((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) * X +
          C (((((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2) *
          ((((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2)) := by
        rw [hsum, hprod, map_neg]; ring
    _ = (X - C ((((p ^ n : ℝ) - 3) + Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2)) *
          (X - C ((((p ^ n : ℝ) - 3) - Real.sqrt (((p ^ n : ℝ) - 1) ^ 2 + 4)) / 2)) := by
        rw [map_add, map_mul]; ring

/-- The quadratic factor `X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)` splits over `ℝ`.
-/
theorem splits_elemAbelian_quadratic (p n : ℕ) :
    (X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)).Splits := by
  rw [elemAbelian_quadratic_eq_mul]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

/-- Exact real adjacency characteristic polynomial of `poeAddGraph (Fin n → ZMod p)` for an odd
prime `p` and `1 ≤ n`. -/
theorem charpoly_adjMatrix_poeAddGraph_elemAbelian {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) :
    ((poeAddGraph (Fin n → ZMod p)).adjMatrix ℝ).charpoly =
      X ^ ((p ^ n - 1) / 2) * (X + 2) ^ ((p ^ n - 3) / 2) *
        (X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)) := by
  let d := (p ^ n - 1) / 2
  have hodd_p : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hodd_pn : Odd (p ^ n) := hodd_p.pow
  have hpn3 : 3 ≤ p ^ n := by
    calc 3 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2d : 2 * d = p ^ n - 1 := by
    obtain ⟨m, hm⟩ := hodd_pn
    dsimp [d]
    omega
  have hd1 : 1 ≤ d := by omega
  have hd_sub : d - 1 = (p ^ n - 3) / 2 := by omega
  have hiso := poeAddGraphElemAbelianIsoJoinCocktail (n := n) hp hp2
  rw [hiso.charpoly_adjMatrix_eq ℝ,
    SimpleGraph.charpoly_adjMatrix_join_bot_left (SimpleGraph.cocktailPartyGraph d) ℝ]
  rw [Fintype.card_unit, Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
  rw [charpoly_adjMatrix_cocktailPartyGraph hd1, charpoly_adjMatrix_compl_cocktailPartyGraph d ℝ]
  have hcard_cp : Fintype.card (Fin d × Bool) = 2 * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hsign : (-1 : ℝ[X]) ^ Fintype.card (Fin d × Bool) = 1 := by
    rw [hcard_cp, pow_mul, neg_one_sq, one_pow]
  have hcomp : ((-X - 1 : ℝ[X]) ^ 2 - 1) ^ d = X ^ d * (X + 2) ^ d := by
    rw [show (-X - 1 : ℝ[X]) ^ 2 - 1 = X * (X + 2) by ring, mul_pow]
  have hpow_d : (X + 2 : ℝ[X]) ^ d = (X + 2) ^ (d - 1) * (X + 2) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  have h2dR : (2 * (d : ℝ) - 2) = (p ^ n : ℝ) - 3 := by
    have h1 : (2 * d : ℝ) = ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast h2d
    rw [Nat.cast_sub (by omega : 1 ≤ p ^ n), Nat.cast_one] at h1
    push_cast at h1 ⊢
    linarith
  rw [hsign, mul_one, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp, hcomp, hpow_d, h2dR, hd_sub]
  calc (X + 1) * ((X - C ((p ^ n : ℝ) - 3)) * (X + 2) ^ ((p ^ n - 3) / 2) * X ^ d) -
        1 * (X ^ d * ((X + 2) ^ ((p ^ n - 3) / 2) * (X + 2)))
      = X ^ d * (X + 2) ^ ((p ^ n - 3) / 2) *
          ((X + 1) * (X - C ((p ^ n : ℝ) - 3)) - (X + 2)) := by ring
    _ = X ^ d * (X + 2) ^ ((p ^ n - 3) / 2) *
          (X ^ 2 - C ((p ^ n : ℝ) - 3) * X - (C ((p ^ n : ℝ) - 3) + 2)) := by ring
    _ = X ^ ((p ^ n - 1) / 2) * (X + 2) ^ ((p ^ n - 3) / 2) *
          (X ^ 2 - C ((p ^ n : ℝ) - 3) * X - C ((p ^ n : ℝ) - 1)) := by
        have hC : C ((p ^ n : ℝ) - 3) + 2 = C ((p ^ n : ℝ) - 1) := by
          rw [(map_ofNat C 2).symm, ← C_add]
          congr 1; ring
        rw [hC]

/-- Exact real adjacency spectrum multiset of `poeAddGraph (Fin n → ZMod p)`. -/
theorem spectrumMultiset_poeAddGraph_elemAbelian {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : 2 < p) (hn : 1 ≤ n) :
    (poeAddGraph (Fin n → ZMod p)).spectrumMultiset =
      Multiset.replicate ((p ^ n - 1) / 2) 0 +
        Multiset.replicate ((p ^ n - 3) / 2) (-2) +
        {elemAbelianRootPos p n, elemAbelianRootNeg p n} := by
  rw [SimpleGraph.spectrumMultiset_def, charpoly_adjMatrix_poeAddGraph_elemAbelian hp hp2 hn,
    elemAbelian_quadratic_eq_mul]
  have h1 : (X : ℝ[X]) ^ ((p ^ n - 1) / 2) ≠ 0 := pow_ne_zero _ X_ne_zero
  have h2 : (X + 2 : ℝ[X]) ^ ((p ^ n - 3) / 2) ≠ 0 :=
    pow_ne_zero _ (by
      rw [show (X + 2 : ℝ[X]) = X - C (-2 : ℝ) by
        rw [map_neg, (map_ofNat C 2).symm, sub_neg_eq_add]]
      exact X_sub_C_ne_zero _)
  have h3 : (X - C (elemAbelianRootPos p n)) ≠ 0 := X_sub_C_ne_zero _
  have h4 : (X - C (elemAbelianRootNeg p n)) ≠ 0 := X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_mul (mul_ne_zero h3 h4),
    Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hX2 : (X + 2 : ℝ[X]).roots = {-2} := by
    rw [show (X + 2 : ℝ[X]) = X - C (-2 : ℝ) by
        rw [map_neg, (map_ofNat C 2).symm, sub_neg_eq_add],
      Polynomial.roots_X_sub_C]
  rw [hX2, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  simp [add_assoc]

private lemma elemAbelian_eigenvalues_distinct {p n : ℕ} (hp2 : 2 < p) (hn : 1 ≤ n) :
    elemAbelianRootPos p n ≠ 0 ∧
    elemAbelianRootPos p n ≠ -2 ∧
    elemAbelianRootNeg p n ≠ 0 ∧
    elemAbelianRootNeg p n ≠ -2 ∧
    elemAbelianRootPos p n ≠ elemAbelianRootNeg p n := by
  have hpos_irr := irrational_elemAbelianRootPos hp2 hn
  have hneg_irr := irrational_elemAbelianRootNeg hp2 hn
  refine ⟨hpos_irr.ne_zero, ?_, hneg_irr.ne_zero, ?_,
    (elemAbelianRootNeg_lt_rootPos p n).ne'⟩
  · exact fun h ↦ hpos_irr ⟨-2, by simpa using h.symm⟩
  · exact fun h ↦ hneg_irr ⟨-2, by simpa using h.symm⟩

/-- The eigenvalue `0` has multiplicity `(p ^ n - 1) / 2` in `poeAddGraph (Fin n → ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) :
    (poeAddGraph (Fin n → ZMod p)).eigenvalueMultiplicity 0 = (p ^ n - 1) / 2 := by
  obtain ⟨hp0, -, hn0, -, -⟩ := elemAbelian_eigenvalues_distinct hp2 hn
  rw [SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]
  simp [Multiset.count_add, Multiset.count_replicate, hp0.symm, hn0.symm]

/-- The eigenvalue `-2` has multiplicity `(p ^ n - 3) / 2` in `poeAddGraph (Fin n → ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) :
    (poeAddGraph (Fin n → ZMod p)).eigenvalueMultiplicity (-2) = (p ^ n - 3) / 2 := by
  obtain ⟨-, hpn2, -, hnn2, -⟩ := elemAbelian_eigenvalues_distinct hp2 hn
  rw [SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]
  simp [Multiset.count_add, Multiset.count_replicate, hpn2.symm, hnn2.symm]

/-- The larger irrational root `elemAbelianRootPos p n` has multiplicity `1` in
`poeAddGraph (Fin n → ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootPos {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) :
    (poeAddGraph (Fin n → ZMod p)).eigenvalueMultiplicity (elemAbelianRootPos p n) = 1 := by
  obtain ⟨hp0, hpn2, -, -, hne⟩ := elemAbelian_eigenvalues_distinct hp2 hn
  rw [SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]
  simp [Multiset.count_add, Multiset.count_replicate, hp0.symm, hpn2.symm, hne]

/-- The smaller irrational root `elemAbelianRootNeg p n` has multiplicity `1` in
`poeAddGraph (Fin n → ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootNeg {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) :
    (poeAddGraph (Fin n → ZMod p)).eigenvalueMultiplicity (elemAbelianRootNeg p n) = 1 := by
  obtain ⟨-, -, hn0, hnn2, hne⟩ := elemAbelian_eigenvalues_distinct hp2 hn
  rw [SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]
  simp [Multiset.count_add, Multiset.count_replicate, hn0.symm, hnn2.symm, hne.symm]

/-- Every real number outside `{0, -2, elemAbelianRootPos p n, elemAbelianRootNeg p n}` has
multiplicity `0` in `poeAddGraph (Fin n → ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_elemAbelian_eq_zero_of_ne {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) {θ : ℝ}
    (h0 : θ ≠ 0) (hn2 : θ ≠ -2) (hpos : θ ≠ elemAbelianRootPos p n)
    (hneg : θ ≠ elemAbelianRootNeg p n) :
    (poeAddGraph (Fin n → ZMod p)).eigenvalueMultiplicity θ = 0 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]
  simp [Multiset.count_add, Multiset.count_replicate, h0.symm, hn2.symm, hpos, hneg]

end FirstSpectralTheorem

/-! ### 4. Specialization to $\Gamma(\mathbb{Z}_p)$ ($n = 1$) -/

section SpectraOfZp

/-- The identity `0` has degree `p - 1` in `poeAddGraph (ZMod p)`. -/
theorem poeAddGraph_zmod_degree_zero {p : ℕ} [NeZero p] (hp : p.Prime) :
    (poeAddGraph (ZMod p)).degree 0 = p - 1 := by
  have h := iso_degree_eq (poeAddGraphFinOneZModIso p) 0
  have h0 : poeAddGraphFinOneZModIso p 0 = (0 : ZMod p) := by simp
  rw [h0, poeAddGraph_elemAbelian_degree_zero hp, pow_one] at h
  exact h.symm

/-- Every nonzero element `x` has degree `p - 2` in `poeAddGraph (ZMod p)` for an odd prime `p`. -/
theorem poeAddGraph_zmod_degree_ne_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) :
    (poeAddGraph (ZMod p)).degree x = p - 2 := by
  let x' := (poeAddGraphFinOneZModIso p).symm x
  have hx' : x' ≠ 0 := by
    intro h0
    apply hx
    have := congrArg (poeAddGraphFinOneZModIso p) h0
    simpa [x'] using this
  have h := iso_degree_eq (poeAddGraphFinOneZModIso p) x'
  have happ : poeAddGraphFinOneZModIso p x' = x := (poeAddGraphFinOneZModIso p).apply_symm_apply x
  rw [happ, poeAddGraph_elemAbelian_degree_ne_zero hp hp2 hx', pow_one] at h
  exact h.symm

/-- Exact real adjacency characteristic polynomial of `poeAddGraph (ZMod p)` for an odd prime `p`.
-/
theorem charpoly_adjMatrix_poeAddGraph_zmod {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p) :
    ((poeAddGraph (ZMod p)).adjMatrix ℝ).charpoly =
      X ^ ((p - 1) / 2) * (X + 2) ^ ((p - 3) / 2) *
        (X ^ 2 - C ((p : ℝ) - 3) * X - C ((p : ℝ) - 1)) := by
  rw [← (poeAddGraphFinOneZModIso p).charpoly_adjMatrix_eq ℝ,
    charpoly_adjMatrix_poeAddGraph_elemAbelian hp hp2 le_rfl]
  simp

/-- Exact real adjacency spectrum multiset of `poeAddGraph (ZMod p)`. -/
theorem spectrumMultiset_poeAddGraph_zmod {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraph (ZMod p)).spectrumMultiset =
      Multiset.replicate ((p - 1) / 2) 0 +
        Multiset.replicate ((p - 3) / 2) (-2) +
        {elemAbelianRootPos p 1, elemAbelianRootNeg p 1} := by
  rw [← (poeAddGraphFinOneZModIso p).spectrumMultiset_eq,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 le_rfl]
  simp

/-- The eigenvalue `0` has multiplicity `(p - 1) / 2` in `poeAddGraph (ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_zero {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraph (ZMod p)).eigenvalueMultiplicity 0 = (p - 1) / 2 := by
  rw [← (poeAddGraphFinOneZModIso p).eigenvalueMultiplicity_eq,
    eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero hp hp2 le_rfl, pow_one]

/-- The eigenvalue `-2` has multiplicity `(p - 3) / 2` in `poeAddGraph (ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_neg_two {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraph (ZMod p)).eigenvalueMultiplicity (-2) = (p - 3) / 2 := by
  rw [← (poeAddGraphFinOneZModIso p).eigenvalueMultiplicity_eq,
    eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two hp hp2 le_rfl, pow_one]

/-- The larger irrational eigenvalue `elemAbelianRootPos p 1` has multiplicity `1` in
`poeAddGraph (ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_rootPos {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraph (ZMod p)).eigenvalueMultiplicity (elemAbelianRootPos p 1) = 1 := by
  rw [← (poeAddGraphFinOneZModIso p).eigenvalueMultiplicity_eq,
    eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootPos hp hp2 le_rfl]

/-- The smaller irrational eigenvalue `elemAbelianRootNeg p 1` has multiplicity `1` in
`poeAddGraph (ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_rootNeg {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) :
    (poeAddGraph (ZMod p)).eigenvalueMultiplicity (elemAbelianRootNeg p 1) = 1 := by
  rw [← (poeAddGraphFinOneZModIso p).eigenvalueMultiplicity_eq,
    eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootNeg hp hp2 le_rfl]

/-- Every real number outside `{0, -2, elemAbelianRootPos p 1, elemAbelianRootNeg p 1}` has
multiplicity `0` in `poeAddGraph (ZMod p)`. -/
theorem eigenvalueMultiplicity_poeAddGraph_zmod_eq_zero_of_ne {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) {θ : ℝ}
    (h0 : θ ≠ 0) (hn2 : θ ≠ -2) (hpos : θ ≠ elemAbelianRootPos p 1)
    (hneg : θ ≠ elemAbelianRootNeg p 1) :
    (poeAddGraph (ZMod p)).eigenvalueMultiplicity θ = 0 := by
  rw [← (poeAddGraphFinOneZModIso p).eigenvalueMultiplicity_eq]
  exact eigenvalueMultiplicity_poeAddGraph_elemAbelian_eq_zero_of_ne hp hp2 le_rfl
    h0 hn2 hpos hneg

end SpectraOfZp

/-! ### 5. Concrete Graph and Spectral Witnesses -/

section ConcreteWitnesses

/-- `Fin 2 → ZMod 3` has `9` vertices. -/
theorem card_fin_two_zmod_three : Fintype.card (Fin 2 → ZMod 3) = 9 := by
  simp

/-- In `poeAddGraph (Fin 2 → ZMod 3)`, the identity `0` has degree `8`. -/
theorem poeAddGraph_fin_two_zmod_three_degree_zero :
    (poeAddGraph (Fin 2 → ZMod 3)).degree 0 = 8 := by
  rw [poeAddGraph_elemAbelian_degree_zero Nat.prime_three]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 3)`, the nonzero vertex `![0, 1]` has degree `7`. -/
theorem poeAddGraph_fin_two_zmod_three_degree_zero_one :
    (poeAddGraph (Fin 2 → ZMod 3)).degree ![0, 1] = 7 := by
  have hne : (![0, 1] : Fin 2 → ZMod 3) ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 3) = 0 := congrFun h 1
    exact absurd h1 (by decide)
  rw [poeAddGraph_elemAbelian_degree_ne_zero Nat.prime_three (by decide) hne]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 3)`, eigenvalue `0` has multiplicity `4`. -/
theorem eigenvalueMultiplicity_fin_two_zmod_three_zero :
    (poeAddGraph (Fin 2 → ZMod 3)).eigenvalueMultiplicity 0 = 4 := by
  rw [eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero Nat.prime_three (by decide) (by decide)]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 3)`, eigenvalue `-2` has multiplicity `3`. -/
theorem eigenvalueMultiplicity_fin_two_zmod_three_neg_two :
    (poeAddGraph (Fin 2 → ZMod 3)).eigenvalueMultiplicity (-2) = 3 := by
  rw [eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two
    Nat.prime_three (by decide) (by decide)]
  norm_num

/-- `Fin 2 → ZMod 5` has `25` vertices. -/
theorem card_fin_two_zmod_five : Fintype.card (Fin 2 → ZMod 5) = 25 := by
  simp

/-- In `poeAddGraph (Fin 2 → ZMod 5)`, the identity `0` has degree `24`. -/
theorem poeAddGraph_fin_two_zmod_five_degree_zero :
    (poeAddGraph (Fin 2 → ZMod 5)).degree 0 = 24 := by
  rw [poeAddGraph_elemAbelian_degree_zero Nat.prime_five]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 5)`, the nonzero vertex `![0, 1]` has degree `23`. -/
theorem poeAddGraph_fin_two_zmod_five_degree_zero_one :
    (poeAddGraph (Fin 2 → ZMod 5)).degree ![0, 1] = 23 := by
  have hne : (![0, 1] : Fin 2 → ZMod 5) ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 5) = 0 := congrFun h 1
    exact absurd h1 (by decide)
  rw [poeAddGraph_elemAbelian_degree_ne_zero Nat.prime_five (by decide) hne]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 5)`, eigenvalue `0` has multiplicity `12`. -/
theorem eigenvalueMultiplicity_fin_two_zmod_five_zero :
    (poeAddGraph (Fin 2 → ZMod 5)).eigenvalueMultiplicity 0 = 12 := by
  rw [eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero Nat.prime_five (by decide) (by decide)]
  norm_num

/-- In `poeAddGraph (Fin 2 → ZMod 5)`, eigenvalue `-2` has multiplicity `11`. -/
theorem eigenvalueMultiplicity_fin_two_zmod_five_neg_two :
    (poeAddGraph (Fin 2 → ZMod 5)).eigenvalueMultiplicity (-2) = 11 := by
  rw [eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two Nat.prime_five (by decide) (by decide)]
  norm_num

end ConcreteWitnesses

/-! ### 6. Arbitrary-Group Isomorphism Transport -/

section IsomorphismTransport

/-- Exact real adjacency spectrum multiset of `poeAddGraph G` for any finite additive abelian group
`G ≃+ (Fin n → ZMod p)` (`p` odd prime, `1 ≤ n`). -/
theorem spectrumMultiset_poeAddGraph_of_addEquiv_elemAbelian
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) (e : G ≃+ (Fin n → ZMod p))
    [DecidableRel (poeAddGraph G).Adj] :
    (poeAddGraph G).spectrumMultiset =
      Multiset.replicate ((p ^ n - 1) / 2) 0 +
        Multiset.replicate ((p ^ n - 3) / 2) (-2) +
        {elemAbelianRootPos p n, elemAbelianRootNeg p n} := by
  rw [(poeAddGraphIsoOfAddEquiv e).spectrumMultiset_eq,
    spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]

/-- Exact real adjacency spectrum multiset of `poeGraph G` for any finite group
`G ≃* Multiplicative (Fin n → ZMod p)` (`p` odd prime, `1 ≤ n`). -/
theorem spectrumMultiset_poeGraph_of_mulEquiv_elemAbelian
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) (e : G ≃* Multiplicative (Fin n → ZMod p))
    [DecidableRel (poeGraph G).Adj] :
    (poeGraph G).spectrumMultiset =
      Multiset.replicate ((p ^ n - 1) / 2) 0 +
        Multiset.replicate ((p ^ n - 3) / 2) (-2) +
        {elemAbelianRootPos p n, elemAbelianRootNeg p n} := by
  let iso : poeGraph G ≃g poeAddGraph (Fin n → ZMod p) :=
    (poeGraphIsoOfMulEquiv e).trans (poeAddGraphIsoMultiplicative (Fin n → ZMod p)).symm
  rw [iso.spectrumMultiset_eq, spectrumMultiset_poeAddGraph_elemAbelian hp hp2 hn]

/-- Exact adjacency eigenvalue multiplicities and irrationality of the two non-integral eigenvalues
of `poeGraph G` for any finite group `G ≃* Multiplicative (Fin n → ZMod p)` (`p` odd prime,
`1 ≤ n`). -/
theorem eigenvalueMultiplicity_poeGraph_of_mulEquiv_elemAbelian
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p n : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) (e : G ≃* Multiplicative (Fin n → ZMod p))
    [DecidableRel (poeGraph G).Adj] :
    (poeGraph G).eigenvalueMultiplicity 0 = (p ^ n - 1) / 2 ∧
      (poeGraph G).eigenvalueMultiplicity (-2) = (p ^ n - 3) / 2 ∧
      (poeGraph G).eigenvalueMultiplicity (elemAbelianRootPos p n) = 1 ∧
      (poeGraph G).eigenvalueMultiplicity (elemAbelianRootNeg p n) = 1 ∧
      Irrational (elemAbelianRootPos p n) ∧
      Irrational (elemAbelianRootNeg p n) := by
  let iso : poeGraph G ≃g poeAddGraph (Fin n → ZMod p) :=
    (poeGraphIsoOfMulEquiv e).trans (poeAddGraphIsoMultiplicative (Fin n → ZMod p)).symm
  refine ⟨?_, ?_, ?_, ?_, irrational_elemAbelianRootPos hp2 hn,
    irrational_elemAbelianRootNeg hp2 hn⟩
  · rw [iso.eigenvalueMultiplicity_eq]
    exact eigenvalueMultiplicity_poeAddGraph_elemAbelian_zero hp hp2 hn
  · rw [iso.eigenvalueMultiplicity_eq]
    exact eigenvalueMultiplicity_poeAddGraph_elemAbelian_neg_two hp hp2 hn
  · rw [iso.eigenvalueMultiplicity_eq]
    exact eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootPos hp hp2 hn
  · rw [iso.eigenvalueMultiplicity_eq]
    exact eigenvalueMultiplicity_poeAddGraph_elemAbelian_rootNeg hp hp2 hn

end IsomorphismTransport

end Papers.arxiv_2603_19669
