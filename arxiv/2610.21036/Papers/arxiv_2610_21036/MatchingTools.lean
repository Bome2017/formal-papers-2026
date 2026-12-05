module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.Defs
public import PaperLib.Combinatorics.EdgeColoring.Factorization

import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
import PaperLib.Combinatorics.EdgeColoring.MultigraphVizing
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Matching and Palette Tools for Complete-Graph Constructions (`arXiv:2610.21036`)

Reusable matching decompositions, equitable matchings, switched bipartite $1$-factorizations,
rainbow matchings in $1$-factorizations of $K_{2h}$, and the three-star complementary palette
criterion from Section 3.3 of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings"
(`arXiv:2610.21036`), formalized under standard Lean axioms:

1. **Cyclic near-perfect matchings and bipartite `1`-factorization**:
   `exists_cyclic_nearPerfect_matchings`, `cyclicBipartiteMatching`,
   `cyclicBipartiteMatching_oneFactorization`, and `exists_cyclic_bipartite_oneFactorization`.
2. **Balanced matching coloring (`\label{c-balanced-matching}`)**:
   `exists_balanced_matching_coloring`.
3. **Switched bipartite `1`-factorization (`\label{c-switched-bipartite}`)**:
   `switchedBipartiteGraph` and `exists_switched_bipartite_oneFactorization`.
4. **Rainbow matching missing two vertices (`\label{c-rainbow}`)**:
   `exists_oneFactorization_rainbow_missing_two`.
5. **Three-star complementary palette criterion (`\label{c-three-palettes}`)**:
   `isRichEdge_of_palette_diff_eq` and `isRichNeighbor_threeStars_of_palettes`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open scoped Graph
open SimpleGraph (completeGraph)

/-! ### 1. Cyclic Near-Perfect Matchings and Bipartite 1-Factorizations -/

section CyclicMatchings

private lemma zmod_two_mul_add_one_mul_inv (m : ℕ) :
    (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) = 1 := by
  have hcast : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
      ((2 * m + 1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast; ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma zmod_two_mul_eq_zero_iff {m : ℕ} {a : ZMod (2 * m + 1)} :
    (2 : ZMod (2 * m + 1)) * a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
  calc a = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * a := by
        rw [mul_comm _ 2, zmod_two_mul_add_one_mul_inv, one_mul]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * a) := mul_assoc _ _ _
    _ = 0 := by rw [h, mul_zero]

private lemma zmod_two_mul_eq_iff {m : ℕ} {a b : ZMod (2 * m + 1)} :
    (2 : ZMod (2 * m + 1)) * a = 2 * b ↔ a = b := by
  rw [← sub_eq_zero, ← mul_sub, zmod_two_mul_eq_zero_iff, sub_eq_zero]

/-- Cyclic near-perfect matchings of a complete graph on an odd-sized vertex set `C`: for `Odd q`
and an indexing `v : Fin q ≃ C`, there exist `q` pairwise edge-disjoint matchings
`N : Fin q → Finset (Sym2 V)` partitioning the edges of `K_C` such that each `N i` has
`(q - 1) / 2` pairwise vertex-disjoint edges inside `C` covering `C \ {v i}` and missing
`v i`. -/
theorem exists_cyclic_nearPerfect_matchings {V : Type*} {C : Finset V} {q : ℕ}
    (hq : Odd q) (v : Fin q ≃ C) :
    ∃ N : Fin q → Finset (Sym2 V),
      (∀ i, (N i).card = (q - 1) / 2) ∧
      (∀ i, ∀ e ∈ N i, ¬ e.IsDiag ∧ ∀ z ∈ e, z ∈ C) ∧
      (∀ i, ∀ e₁ ∈ N i, ∀ e₂ ∈ N i, e₁ ≠ e₂ → ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂)) ∧
      (∀ i, ∀ e ∈ N i, (v i : V) ∉ e) ∧
      (∀ i, ∀ u ∈ C, u ≠ (v i : V) → ∃! e ∈ N i, u ∈ e) ∧
      Pairwise (fun i j : Fin q ↦ Disjoint (N i) (N j)) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃! i : Fin q, s(x, y) ∈ N i) := by
  classical
  obtain ⟨m, rfl⟩ := hq
  let eZ : ZMod (2 * m + 1) ≃ Fin (2 * m + 1) := (ZMod.finEquiv (2 * m + 1)).symm
  let w : ZMod (2 * m + 1) → V := fun x ↦ (v (eZ x) : V)
  have hw_inj : Function.Injective w := fun _ _ h ↦ eZ.injective (v.injective (Subtype.ext h))
  have hw_mem : ∀ x, w x ∈ C := fun x ↦ (v (eZ x)).2
  have hw_surj : ∀ u ∈ C, ∃ x : ZMod (2 * m + 1), w x = u :=
    fun u hu ↦ ⟨eZ.symm (v.symm ⟨u, hu⟩), by simp [w]⟩
  let Nz : ZMod (2 * m + 1) → Finset (Sym2 V) := fun i ↦
    (Finset.univ.erase i).image fun x ↦ s(w x, w (2 * i - x))
  have hNz_mem : ∀ i e, e ∈ Nz i ↔ ∃ x, x ≠ i ∧ s(w x, w (2 * i - x)) = e := fun i e ↦ by
    simp [Nz]
  have hx_ne_refl : ∀ i x : ZMod (2 * m + 1), x ≠ i → x ≠ 2 * i - x := fun i x hxi h ↦
    hxi (zmod_two_mul_eq_iff.mp (by linear_combination h))
  have hNz_diag : ∀ i, ∀ e ∈ Nz i, ¬ e.IsDiag ∧ ∀ z ∈ e, z ∈ C := by
    intro i e he
    obtain ⟨x, hxi, rfl⟩ := (hNz_mem i e).mp he
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Sym2.mk_isDiag_iff]; exact fun h ↦ hx_ne_refl i x hxi (hw_inj h)
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact hw_mem _
  have hNz_miss : ∀ i, ∀ e ∈ Nz i, w i ∉ e := by
    intro i e he hmem
    obtain ⟨x, hxi, rfl⟩ := (hNz_mem i e).mp he
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact hxi (hw_inj h).symm
    · have hix : i = 2 * i - x := hw_inj h
      exact hxi (by linear_combination hix)
  have hNz_cov : ∀ i, ∀ u ∈ C, u ≠ w i → ∃! e ∈ Nz i, u ∈ e := by
    intro i u hu hne
    obtain ⟨x, rfl⟩ := hw_surj u hu
    have hxi : x ≠ i := fun h ↦ hne (congrArg w h)
    refine ⟨s(w x, w (2 * i - x)), ⟨(hNz_mem i _).mpr ⟨x, hxi, rfl⟩, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hue⟩
    obtain ⟨y, _, rfl⟩ := (hNz_mem i e).mp he
    rcases Sym2.mem_iff.mp hue with hxy | hxy
    · rw [hw_inj hxy]
    · have h2 : x = 2 * i - y := hw_inj hxy
      have hy : 2 * i - x = y := by linear_combination -h2
      have h2x : 2 * i - (2 * i - x) = x := by ring
      rw [← hy, h2x, Sym2.eq_swap]
  have hNz_match : ∀ i, ∀ e₁ ∈ Nz i, ∀ e₂ ∈ Nz i, e₁ ≠ e₂ → ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂) := by
    intro i e₁ he₁ e₂ he₂ hne z ⟨hz₁, hz₂⟩
    obtain ⟨_, _, huniq⟩ := hNz_cov i z ((hNz_diag i e₁ he₁).2 z hz₁)
      (fun h ↦ hNz_miss i e₁ he₁ (h ▸ hz₁))
    exact hne ((huniq e₁ ⟨he₁, hz₁⟩).trans (huniq e₂ ⟨he₂, hz₂⟩).symm)
  have hNz_card : ∀ i, (Nz i).card = m := by
    intro i
    let s : Finset (ZMod (2 * m + 1)) := Finset.univ.erase i
    let g : ZMod (2 * m + 1) → Sym2 V := fun x ↦ s(w x, w (2 * i - x))
    have hs_sum := Finset.card_eq_sum_card_fiberwise (f := g) (s := s) (t := Nz i)
      fun x hx ↦ Finset.mem_image_of_mem _ hx
    have hfib : ∀ e ∈ Nz i, (s.filter fun y ↦ g y = e).card = 2 := by
      intro e he
      obtain ⟨x, hxi, rfl⟩ := (hNz_mem i e).mp he
      have hx2 : 2 * i - x ≠ i := fun h ↦ hxi (by linear_combination -h)
      have hfilt : s.filter (fun y ↦ g y = g x) = {x, 2 * i - x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, s,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hgy⟩
          rcases Sym2.eq_iff.mp hgy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl (hw_inj h1)
          · exact Or.inr (hw_inj h1)
        · rintro (rfl | rfl)
          · exact ⟨hxi, rfl⟩
          · refine ⟨hx2, ?_⟩
            dsimp only [g]
            rw [show 2 * i - (2 * i - x) = x by ring, Sym2.eq_swap]
      rw [hfilt, Finset.card_pair (hx_ne_refl i x hxi)]
    have hsum_eq : ∑ e ∈ Nz i, (s.filter fun y ↦ g y = e).card = (Nz i).card * 2 := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hs_card : s.card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ZMod.card]; omega
    omega
  have hNz_disj : Pairwise fun i j : ZMod (2 * m + 1) ↦ Disjoint (Nz i) (Nz j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    obtain ⟨x, _, rfl⟩ := (hNz_mem i e).mp hei
    obtain ⟨y, _, heq⟩ := (hNz_mem j _).mp hej
    have h2 : (2 : ZMod (2 * m + 1)) * i = 2 * j := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hy : y = x := hw_inj h1; have h2' : 2 * j - y = 2 * i - x := hw_inj h2
        linear_combination -hy - h2'
      · have hy : y = 2 * i - x := hw_inj h1; have hx : 2 * j - y = x := hw_inj h2
        linear_combination -hy - hx
    exact hij (zmod_two_mul_eq_iff.mp h2)
  have hNz_part : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃! i : ZMod (2 * m + 1), s(a, b) ∈ Nz i := by
    intro a ha b hb hab
    obtain ⟨x, rfl⟩ := hw_surj a ha
    obtain ⟨y, rfl⟩ := hw_surj b hb
    let i : ZMod (2 * m + 1) := ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (x + y)
    have h2i : 2 * i = x + y := by
      calc 2 * i = (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) * (x + y) := by dsimp [i]; ring
        _ = x + y := by rw [zmod_two_mul_add_one_mul_inv, one_mul]
    have hxi : x ≠ i := fun h ↦ hab (congrArg w (add_left_cancel (by
      calc x + x = 2 * i := by rw [h]; ring
        _ = x + y := h2i)))
    have hy : 2 * i - x = y := by linear_combination h2i
    refine ⟨i, (hNz_mem i _).mpr ⟨x, hxi, by rw [hy]⟩, fun j hj ↦ ?_⟩
    by_contra hji
    exact Finset.disjoint_left.mp (hNz_disj hji) hj ((hNz_mem i _).mpr ⟨x, hxi, by rw [hy]⟩)
  refine ⟨fun i ↦ Nz (eZ.symm i), fun i ↦ by rw [hNz_card]; omega,
    fun i ↦ hNz_diag (eZ.symm i), fun i ↦ hNz_match (eZ.symm i),
    fun i e he ↦ by simpa [w] using hNz_miss (eZ.symm i) e he,
    fun i u hu hne ↦ hNz_cov (eZ.symm i) u hu (by simpa [w] using hne),
    fun i j hij ↦ hNz_disj (eZ.symm.injective.ne hij), fun a ha b hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀, huniq⟩ := hNz_part a ha b hb hab
  exact ⟨eZ i₀, by simpa using hi₀, fun j hj ↦ eZ.eq_symm_apply.mpr (huniq _ hj)⟩

/-- The `t`-th cyclic shift matching `{s(x i, y (i + t)) | i : Fin r}` between sequences
`x y : Fin r → V`. -/
def cyclicBipartiteMatching {V : Type*} [DecidableEq V] {r : ℕ} (x y : Fin r → V)
    (t : Fin r) : Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin r ↦ s(x i, y (i + t))

/-- Definitional unfolding of `cyclicBipartiteMatching`. -/
theorem cyclicBipartiteMatching_def {V : Type*} [DecidableEq V] {r : ℕ} (x y : Fin r → V)
    (t : Fin r) :
    cyclicBipartiteMatching x y t = Finset.univ.image fun i : Fin r ↦ s(x i, y (i + t)) := by
  rfl

/-- Membership characterization for `cyclicBipartiteMatching`. -/
@[simp, grind =]
theorem mem_cyclicBipartiteMatching {V : Type*} [DecidableEq V] {r : ℕ} {x y : Fin r → V}
    {t : Fin r} {e : Sym2 V} :
    e ∈ cyclicBipartiteMatching x y t ↔ ∃ i : Fin r, s(x i, y (i + t)) = e := by
  simp [cyclicBipartiteMatching_def]

/-- Cyclic bipartite `1`-factorization: for disjoint `r`-element vertex sets `X, Y` with `1 ≤ r`
indexed by `x : Fin r ≃ X` and `y : Fin r ≃ Y`, the `r` cyclic shifts
`cyclicBipartiteMatching (fun i ↦ (x i : V)) (fun i ↦ (y i : V)) t` form `r` pairwise
edge-disjoint perfect matchings partitioning `E(X, Y)`. -/
theorem cyclicBipartiteMatching_oneFactorization {V : Type*} [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) {r : ℕ} (hr : 1 ≤ r) (x : Fin r ≃ X) (y : Fin r ≃ Y) :
    let M : Fin r → Finset (Sym2 V) :=
      fun t ↦ cyclicBipartiteMatching (fun i ↦ (x i : V)) (fun i ↦ (y i : V)) t
    (∀ t, (M t).card = r) ∧
    (∀ t, ∀ e ∈ M t, ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ∧
    (∀ t, ∀ e₁ ∈ M t, ∀ e₂ ∈ M t, e₁ ≠ e₂ → ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂)) ∧
    (∀ t, ∀ u ∈ X, ∃! e ∈ M t, u ∈ e) ∧
    (∀ t, ∀ v ∈ Y, ∃! e ∈ M t, v ∈ e) ∧
    Pairwise (fun t₁ t₂ : Fin r ↦ Disjoint (M t₁) (M t₂)) ∧
    (∀ u ∈ X, ∀ v ∈ Y, ∃! t : Fin r, s(u, v) ∈ M t) := by
  have : NeZero r := ⟨by omega⟩
  let fx : Fin r → V := fun i ↦ (x i : V)
  let fy : Fin r → V := fun j ↦ (y j : V)
  have hfx_inj : Function.Injective fx := fun _ _ h ↦ x.injective (Subtype.ext h)
  have hfy_inj : Function.Injective fy := fun _ _ h ↦ y.injective (Subtype.ext h)
  have hdisj_xy : ∀ i j : Fin r, fx i ≠ fy j := fun i j h ↦
    Finset.disjoint_left.mp hXY (x i).2 (show (x i : V) ∈ Y from
      (show (x i : V) = (y j : V) from h) ▸ (y j).2)
  have hcard : ∀ t, (cyclicBipartiteMatching fx fy t).card = r := fun t ↦ by
    rw [cyclicBipartiteMatching_def, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_),
      Finset.card_fin]
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hfx_inj h1
    · exact (hdisj_xy i₁ (i₂ + t) h1).elim
  have hedge : ∀ t, ∀ e ∈ cyclicBipartiteMatching fx fy t, ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v) := by
    intro t e he
    obtain ⟨i, rfl⟩ := mem_cyclicBipartiteMatching.mp he
    exact ⟨fx i, (x i).2, fy (i + t), (y (i + t)).2, rfl⟩
  have hcovX : ∀ t, ∀ u ∈ X, ∃! e ∈ cyclicBipartiteMatching fx fy t, u ∈ e := by
    intro t u hu
    let i := x.symm ⟨u, hu⟩
    have hui : fx i = u := congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)
    refine ⟨s(fx i, fy (i + t)),
      ⟨mem_cyclicBipartiteMatching.mpr ⟨i, rfl⟩, hui ▸ Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hue⟩
    obtain ⟨i', rfl⟩ := mem_cyclicBipartiteMatching.mp he
    rcases Sym2.mem_iff.mp (hui ▸ hue) with h | h
    · rw [hfx_inj h]
    · exact (hdisj_xy i (i' + t) h).elim
  have hcovY : ∀ t, ∀ v ∈ Y, ∃! e ∈ cyclicBipartiteMatching fx fy t, v ∈ e := by
    intro t v hv
    let j := y.symm ⟨v, hv⟩
    have hvj : fy j = v := congrArg Subtype.val (y.apply_symm_apply ⟨v, hv⟩)
    refine ⟨s(fx (j - t), fy j),
      ⟨mem_cyclicBipartiteMatching.mpr ⟨j - t, by rw [sub_add_cancel]⟩,
        hvj ▸ Sym2.mem_mk_right _ _⟩, ?_⟩
    rintro e ⟨he, hve⟩
    obtain ⟨i', rfl⟩ := mem_cyclicBipartiteMatching.mp he
    rcases Sym2.mem_iff.mp (hvj ▸ hve) with h | h
    · exact (hdisj_xy i' j h.symm).elim
    · rw [hfy_inj h, add_sub_cancel_right]
  have hmatch : ∀ t, ∀ e₁ ∈ cyclicBipartiteMatching fx fy t,
      ∀ e₂ ∈ cyclicBipartiteMatching fx fy t, e₁ ≠ e₂ → ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂) := by
    intro t e₁ he₁ e₂ he₂ hne z ⟨hz₁, hz₂⟩
    obtain ⟨u, huX, v, hvY, rfl⟩ := hedge t e₁ he₁
    rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
    · obtain ⟨_, _, huniq⟩ := hcovX t z huX
      exact hne ((huniq s(z, v) ⟨he₁, hz₁⟩).trans (huniq e₂ ⟨he₂, hz₂⟩).symm)
    · obtain ⟨_, _, huniq⟩ := hcovY t z hvY
      exact hne ((huniq s(u, z) ⟨he₁, hz₁⟩).trans (huniq e₂ ⟨he₂, hz₂⟩).symm)
  have hdisj : Pairwise fun t₁ t₂ : Fin r ↦
      Disjoint (cyclicBipartiteMatching fx fy t₁) (cyclicBipartiteMatching fx fy t₂) := by
    intro t₁ t₂ ht
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨i₁, rfl⟩ := mem_cyclicBipartiteMatching.mp he₁
    obtain ⟨i₂, heq⟩ := mem_cyclicBipartiteMatching.mp he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hi : i₂ = i₁ := hfx_inj h1
      have hsum : i₂ + t₂ = i₁ + t₁ := hfy_inj h2
      rw [hi] at hsum; exact ht (add_left_cancel hsum).symm
    · exact hdisj_xy i₂ (i₁ + t₁) h1
  have hpart : ∀ u ∈ X, ∀ v ∈ Y, ∃! t : Fin r, s(u, v) ∈ cyclicBipartiteMatching fx fy t := by
    intro u hu v hv
    let i := x.symm ⟨u, hu⟩; let j := y.symm ⟨v, hv⟩
    have hui : fx i = u := congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)
    have hvj : fy j = v := congrArg Subtype.val (y.apply_symm_apply ⟨v, hv⟩)
    refine ⟨j - i, mem_cyclicBipartiteMatching.mpr ⟨i, by rw [add_sub_cancel, hui, hvj]⟩, ?_⟩
    intro t ht; by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) ht
      (mem_cyclicBipartiteMatching.mpr ⟨i, by rw [add_sub_cancel, hui, hvj]⟩)
  exact ⟨hcard, hedge, hmatch, hcovX, hcovY, hdisj, hpart⟩

/-- Existential form of `cyclicBipartiteMatching_oneFactorization`: for disjoint `r`-element
sets `X, Y` (`1 ≤ r`) indexed by `x : Fin r ≃ X` and `y : Fin r ≃ Y`, the `r` cyclic shifts form
a `1`-factorization of `E(X, Y)`. -/
theorem exists_cyclic_bipartite_oneFactorization {V : Type*} [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) {r : ℕ} (hr : 1 ≤ r) (x : Fin r ≃ X) (y : Fin r ≃ Y) :
    ∃ M : Fin r → Finset (Sym2 V),
      (∀ t, M t = cyclicBipartiteMatching (fun i ↦ (x i : V)) (fun i ↦ (y i : V)) t) ∧
      (∀ t, (M t).card = r) ∧
      (∀ t, ∀ e ∈ M t, ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ∧
      (∀ t, ∀ e₁ ∈ M t, ∀ e₂ ∈ M t, e₁ ≠ e₂ → ∀ z : V, ¬ (z ∈ e₁ ∧ z ∈ e₂)) ∧
      (∀ t, ∀ u ∈ X, ∃! e ∈ M t, u ∈ e) ∧
      (∀ t, ∀ v ∈ Y, ∃! e ∈ M t, v ∈ e) ∧
      Pairwise (fun t₁ t₂ : Fin r ↦ Disjoint (M t₁) (M t₂)) ∧
      (∀ u ∈ X, ∀ v ∈ Y, ∃! t : Fin r, s(u, v) ∈ M t) :=
  ⟨fun t ↦ cyclicBipartiteMatching (fun i ↦ (x i : V)) (fun i ↦ (y i : V)) t, fun _ ↦ rfl,
    cyclicBipartiteMatching_oneFactorization hXY hr x y⟩

end CyclicMatchings

/-! ### 2. Balanced Matching Coloring (Lemma `c-balanced-matching`) -/

section BalancedMatching

private lemma graph_ofSimpleGraph_simple {V : Type*} (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x := by simp
  eq_of_isLink e f x y he hf := by
    simp only [Graph.ofSimpleGraph_isLink] at he hf; exact he.1.trans hf.1.symm

/-- **Lemma `c-balanced-matching`** (`\label{c-balanced-matching}`): for every finite vertex type
`V` with `Fintype.card V = 2 * h` (`1 ≤ h`), there exist a proper `(2 * h)`-edge-coloring `φ` of
`completeGraph V`, a bipartition `V = X₀ ∪ X₁` with `|X₀| = |X₁| = h`, and an `h`-element color
subset `P` such that every color `i ∈ P` forms a perfect matching of size `h` covering `V`, every
color `i ∉ P` has size `h - 1` and misses one vertex in `X₀` and one vertex in `X₁`, and each
vertex of `V` is missed by a unique color `i ∉ P`. -/
theorem exists_balanced_matching_coloring {V : Type*} [DecidableEq V] [Fintype V] {h : ℕ}
    (hh : 1 ≤ h) (hcard : Fintype.card V = 2 * h) :
    ∃ (φ : (completeGraph V).EdgeLabeling (Fin (2 * h))) (X₀ X₁ : Finset V)
      (P : Finset (Fin (2 * h))),
      (completeGraph V).IsProperEdgeColoring φ ∧
      Disjoint X₀ X₁ ∧ X₀ ∪ X₁ = Finset.univ ∧ X₀.card = h ∧ X₁.card = h ∧
      P.card = h ∧
      (∀ i ∈ P, (∀ v : V, i ∈ φ.incidentColorSet v) ∧
        {e : (completeGraph V).edgeSet | φ e = i}.ncard = h) ∧
      (∀ i ∉ P, {e : (completeGraph V).edgeSet | φ e = i}.ncard = h - 1 ∧
        ∃ u₀ ∈ X₀, ∃ u₁ ∈ X₁, ∀ v : V, i ∉ φ.incidentColorSet v ↔ v = u₀ ∨ v = u₁) ∧
      (∀ v : V, ∃! i : Fin (2 * h), i ∉ φ.incidentColorSet v) := by
  classical
  have : NeZero (2 * h) := ⟨by omega⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let K := completeGraph V
  let G := Graph.ofSimpleGraph K
  have : G.Simple := graph_ofSimpleGraph_simple K
  have : Finite E(G) := Set.toFinite _
  have hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ 2 * h - 1 := fun x _ ↦ by
    rw [Graph.incidenceCount_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_top, Finset.card_compl, Finset.card_singleton, hcard]
  obtain ⟨c₀⟩ := G.nonempty_edgeColoring_vizing_simple (Δ := 2 * h - 1) hdeg
  let castCol : Fin ((2 * h - 1) + 1) → Fin (2 * h) := Fin.cast (by omega)
  let c₁ : G.EdgeColoring (Fin (2 * h)) :=
    Graph.EdgeColoring.mk (fun e ↦ castCol (c₀ e)) fun e f x hef hex hfx hcol ↦
      c₀.ne_of_inc hef hex hfx (Fin.cast_injective _ hcol)
  obtain ⟨c, hceq⟩ := G.exists_isEquitableEdgeColoring ⟨c₁⟩
  let φ_pair := (K.equivOfSimpleGraphEdgeColoring (Fin (2 * h))).symm c
  let φ : K.EdgeLabeling (Fin (2 * h)) := φ_pair.1
  have hφ : K.IsProperEdgeColoring φ := φ_pair.2
  let iso := Graph.lineGraphOfSimpleGraphIso K
  have hφ_eq : ∀ e : K.edgeSet, φ e = c (iso.symm e) :=
    K.equivOfSimpleGraphEdgeColoring_symm_apply (Fin (2 * h)) c
  let sz : Fin (2 * h) → ℕ := fun i ↦ {e : K.edgeSet | φ e = i}.ncard
  have hsz_eq : ∀ i, sz i = (c ⁻¹' {i}).ncard := fun i ↦
    Set.ncard_congr (fun e _ ↦ iso.symm e)
      (fun _ he ↦ by simpa [Set.mem_preimage, Set.mem_singleton_iff, hφ_eq] using he)
      (fun _ _ _ _ h' ↦ iso.symm.injective h')
      (fun e' he' ↦ ⟨iso e', by simpa [Set.mem_preimage, Set.mem_singleton_iff, hφ_eq] using he',
        iso.symm_apply_apply e'⟩)
  have htot : ∑ i : Fin (2 * h), sz i = h * (2 * h - 1) := by
    have hsum_ncard := (Finset.card_eq_sum_card_fiberwise
      (f := fun e : K.edgeSet ↦ φ e) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
    have hcard_E : (Finset.univ : Finset K.edgeSet).card = h * (2 * h - 1) := by
      rw [Finset.card_univ, ← SimpleGraph.edgeFinset_card,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard, Nat.choose_two_right,
        show 2 * h * (2 * h - 1) = 2 * (h * (2 * h - 1)) by ring, Nat.mul_div_right _ (by decide)]
    rw [hcard_E] at hsum_ncard
    rw [← hsum_ncard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [sz]
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  have : Nonempty (Fin (2 * h)) := ⟨0⟩
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (2 * h))) sz Finset.univ_nonempty
  let m : ℕ := sz i₀
  have hrange : ∀ i : Fin (2 * h), m ≤ sz i ∧ sz i ≤ m + 1 := fun i ↦
    ⟨hi₀_min i (Finset.mem_univ i), by have := hceq i i₀; rwa [← hsz_eq i, ← hsz_eq i₀] at this⟩
  have hmul1 : 2 * h * (h - 1) = 2 * h * h - 2 * h := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hmul2 : h * (2 * h - 1) = 2 * h * h - h := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← mul_assoc, mul_comm h 2, mul_assoc]
  have h2h_le : 2 * h ≤ 2 * h * h := Nat.le_mul_of_pos_right _ hh
  have hm_eq : m = h - 1 := by
    by_contra hmne
    rcases lt_or_gt_of_ne hmne with hlt | hgt
    · have hle : ∑ i : Fin (2 * h), sz i ≤ ∑ _i : Fin (2 * h), (h - 1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (hrange i).2; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    · have hge : ∑ _i : Fin (2 * h), h ≤ ∑ i : Fin (2 * h), sz i :=
        Finset.sum_le_sum fun i _ ↦ by have := (hrange i).1; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
      omega
  have hsz_cases : ∀ i : Fin (2 * h), sz i = h - 1 ∨ sz i = h := fun i ↦ by
    have := hrange i; omega
  let P : Finset (Fin (2 * h)) := Finset.univ.filter fun i ↦ sz i = h
  have hP_card : P.card = h := by
    have hsplit : ∑ i : Fin (2 * h), sz i =
        ∑ i : Fin (2 * h), ((h - 1) + if i ∈ P then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ P
      · have hsi : sz i = h := (Finset.mem_filter.mp hi).2
        simp only [hi, ↓reduceIte]; omega
      · have hsi := (hsz_cases i).resolve_right
          fun h' ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        simp only [hi, ↓reduceIte, add_zero, hsi]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at hsplit
    omega
  have hmiss_v : ∀ v : V, ∃! i : Fin (2 * h), i ∉ φ.incidentColorSet v := by
    intro v
    let S_v := Finset.univ.erase v
    let g : V → Fin (2 * h) := fun w ↦ if hvw : v ≠ w then φ.get v w hvw else 0
    have hg_eq : ∀ w (hw : v ≠ w), g w = φ ⟨s(v, w), hw⟩ := fun w hw ↦ by
      dsimp only [g]; split_ifs; exact φ.get_eq v w _
    have hginj : Set.InjOn g S_v := fun w₁ hw₁ w₂ hw₂ hcol ↦ by
      have h1 : v ≠ w₁ := (Finset.mem_erase.mp hw₁).1.symm
      have h2 : v ≠ w₂ := (Finset.mem_erase.mp hw₂).1.symm
      rw [hg_eq w₁ h1, hg_eq w₂ h2] at hcol
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ) v w₁ w₂ h1 h2 hcol
    have himg : S_v.image g =
        Finset.univ.filter (fun i : Fin (2 * h) ↦ i ∈ φ.incidentColorSet v) := by
      ext i
      simp only [Finset.mem_image, S_v, Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨hvw, _⟩, rfl⟩
        exact ⟨Finset.mem_univ _, w, hvw.symm, by rw [hg_eq w hvw.symm,
          SimpleGraph.EdgeLabeling.get_eq]⟩
      · rintro ⟨_, w, hvw, rfl⟩
        have hne : v ≠ w := hvw
        exact ⟨w, ⟨hne.symm, Finset.mem_univ _⟩,
          by rw [hg_eq w hne, SimpleGraph.EdgeLabeling.get_eq]⟩
    have hcard_cov : (Finset.univ.filter fun i : Fin (2 * h) ↦ i ∈ φ.incidentColorSet v).card =
        2 * h - 1 := by
      rw [← himg, Finset.card_image_of_injOn hginj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hcard]
    have hcard_miss :
        (Finset.univ.filter fun i : Fin (2 * h) ↦ i ∉ φ.incidentColorSet v).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * h)))) (p := fun i ↦ i ∈ φ.incidentColorSet v)
      rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard_miss
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin (2 * h) ↦ k ∉ φ.incidentColorSet v) := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin (2 * h) ↦ i ∉ φ.incidentColorSet v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hj_mem; exact hj_mem
  have hcov_card : ∀ i : Fin (2 * h),
      (Finset.univ.filter fun v : V ↦ i ∈ φ.incidentColorSet v).card = 2 * sz i := by
    intro i
    let edges := Finset.univ.filter fun e : K.edgeSet ↦ φ e = i
    have hbiU : Finset.univ.filter (fun v : V ↦ i ∈ φ.incidentColorSet v) =
        edges.biUnion fun e ↦ e.1.toFinset := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, Sym2.mem_toFinset, edges]
      constructor
      · rintro ⟨_, w, hvw, rfl⟩
        exact ⟨⟨s(v, w), hvw⟩, ⟨Finset.mem_univ _, rfl⟩, Sym2.mem_mk_left _ _⟩
      · rintro ⟨⟨s, hs⟩, ⟨_, hcol⟩, hvs⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvs
        exact ⟨Finset.mem_univ _, w, hs, hcol⟩
    have hdisj : (edges : Set K.edgeSet).PairwiseDisjoint fun e ↦ e.1.toFinset := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Sym2.mem_toFinset] at hv₁ hv₂
      exact hφ (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩)
        (he₁.2.trans he₂.2.symm)
    have h2 : ∀ e ∈ edges, e.1.toFinset.card = 2 := fun ⟨s, hs⟩ _ ↦ by
      refine Sym2.card_toFinset_of_not_isDiag s ?_
      simpa [K] using hs
    have hedges_sz : edges.card = sz i := by
      dsimp only [sz]
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [edges]
    rw [hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
      hedges_sz, mul_comm]
  have hP_cov : ∀ i ∈ P, ∀ v : V, i ∈ φ.incidentColorSet v := by
    intro i hiP v
    have hsi : sz i = h := (Finset.mem_filter.mp hiP).2
    have hc_eq : (Finset.univ.filter fun u : V ↦ i ∈ φ.incidentColorSet u).card =
        Fintype.card V := by rw [hcov_card i, hsi, hcard]
    have hall := Finset.eq_univ_of_card _ hc_eq
    have hv : v ∈ Finset.univ.filter (fun u : V ↦ i ∈ φ.incidentColorSet u) := by
      rw [hall]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hnotP_two : ∀ i ∉ P, ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧
      ∀ v : V, i ∉ φ.incidentColorSet v ↔ v = u₀ ∨ v = u₁ := by
    intro i hiP
    have hsi : sz i = h - 1 := (hsz_cases i).resolve_right
      fun h' ↦ hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    have hcard_cov := hcov_card i; rw [hsi] at hcard_cov
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ i ∈ φ.incidentColorSet v)
    rw [Finset.card_univ, hcard] at hsum
    obtain ⟨u₀, u₁, hne, hpair⟩ := Finset.card_eq_two.mp (show
      (Finset.univ.filter fun v : V ↦ i ∉ φ.incidentColorSet v).card = 2 by omega)
    refine ⟨u₀, u₁, hne, fun v ↦ ?_⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using (show v ∈ Finset.univ.filter (fun v ↦ i ∉ φ.incidentColorSet v) ↔
        v ∈ ({u₀, u₁} : Finset V) from by rw [hpair])
  let Pc := Finset.univ \ P
  have hPc_card : Pc.card = h := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hP_card]; omega
  let u₀_of : Fin (2 * h) → V := fun i ↦
    if hi : i ∈ P then Classical.arbitrary V else (hnotP_two i hi).choose
  let u₁_of : Fin (2 * h) → V := fun i ↦
    if hi : i ∈ P then Classical.arbitrary V else (hnotP_two i hi).choose_spec.choose
  have hu_spec : ∀ i ∉ P, u₀_of i ≠ u₁_of i ∧
      ∀ v : V, i ∉ φ.incidentColorSet v ↔ v = u₀_of i ∨ v = u₁_of i := fun i hi ↦ by
    simp only [u₀_of, u₁_of, hi, ↓reduceDIte]
    exact (hnotP_two i hi).choose_spec.choose_spec
  have hu₀_inj : Set.InjOn u₀_of Pc := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have h1 : i₁ ∉ P := (Finset.mem_sdiff.mp hi₁).2
    have h2 : i₂ ∉ P := (Finset.mem_sdiff.mp hi₂).2
    obtain ⟨_, _, huniq⟩ := hmiss_v (u₀_of i₁)
    exact (huniq i₁ (((hu_spec i₁ h1).2 _).mpr (Or.inl rfl))).trans
      (huniq i₂ (heq ▸ ((hu_spec i₂ h2).2 _).mpr (Or.inl rfl))).symm
  have hu₁_inj : Set.InjOn u₁_of Pc := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have h1 : i₁ ∉ P := (Finset.mem_sdiff.mp hi₁).2
    have h2 : i₂ ∉ P := (Finset.mem_sdiff.mp hi₂).2
    obtain ⟨_, _, huniq⟩ := hmiss_v (u₁_of i₁)
    exact (huniq i₁ (((hu_spec i₁ h1).2 _).mpr (Or.inr rfl))).trans
      (huniq i₂ (heq ▸ ((hu_spec i₂ h2).2 _).mpr (Or.inr rfl))).symm
  let X₀ := Pc.image u₀_of; let X₁ := Pc.image u₁_of
  have hX₀_card : X₀.card = h := by rw [Finset.card_image_of_injOn hu₀_inj, hPc_card]
  have hX₁_card : X₁.card = h := by rw [Finset.card_image_of_injOn hu₁_inj, hPc_card]
  have hX_disj : Disjoint X₀ X₁ := Finset.disjoint_left.mpr fun v hv₀ hv₁ ↦ by
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hv₀
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hv₁
    have h1 : i₁ ∉ P := (Finset.mem_sdiff.mp hi₁).2
    have h2 : i₂ ∉ P := (Finset.mem_sdiff.mp hi₂).2
    obtain ⟨_, _, huniq⟩ := hmiss_v (u₁_of i₂)
    have hi12 : i₁ = i₂ := (huniq i₁ (heq ▸ ((hu_spec i₁ h1).2 _).mpr (Or.inl rfl))).trans
      (huniq i₂ (((hu_spec i₂ h2).2 _).mpr (Or.inr rfl))).symm
    exact (hu_spec i₂ h2).1 (hi12 ▸ heq).symm
  have hX_union : X₀ ∪ X₁ = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hX_disj, hX₀_card, hX₁_card, hcard, two_mul]
  refine ⟨φ, X₀, X₁, P, hφ, hX_disj, hX_union, hX₀_card, hX₁_card, hP_card,
    fun i hiP ↦ ⟨hP_cov i hiP, (Finset.mem_filter.mp hiP).2⟩, fun i hiP ↦ ?_, hmiss_v⟩
  have hiPc : i ∈ Pc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiP⟩
  exact ⟨(hsz_cases i).resolve_right (fun h' ↦ hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)),
    u₀_of i, Finset.mem_image_of_mem _ hiPc, u₁_of i, Finset.mem_image_of_mem _ hiPc,
    (hu_spec i hiP).2⟩

end BalancedMatching

/-! ### 3. Switched Bipartite 1-Factorization (Lemma `c-switched-bipartite`) -/

section SwitchedBipartite

/-- The switched bipartite graph `H` of `\label{c-switched-bipartite}` on vertex set
`A ∪ B ∪ {u, v}`, with edge set
`E(A, B) ∪ {s(u, v)} ∪ E(u, A₁ ∪ (B \ B₁)) ∪ E(v, (A \ A₁) ∪ B₁)`. -/
def switchedBipartiteGraph {V : Type*} [DecidableEq V]
    (A B A₁ B₁ : Finset V) (u v : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    ({e | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} ∪ {s(u, v)} ∪
      {e | ∃ w ∈ A₁ ∪ (B \ B₁), e = s(u, w)} ∪
      {e | ∃ w ∈ (A \ A₁) ∪ B₁, e = s(v, w)})

/-- Definitional unfolding of `switchedBipartiteGraph`. -/
theorem switchedBipartiteGraph_def {V : Type*} [DecidableEq V]
    (A B A₁ B₁ : Finset V) (u v : V) :
    switchedBipartiteGraph A B A₁ B₁ u v =
      SimpleGraph.fromEdgeSet
        ({e | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} ∪ {s(u, v)} ∪
          {e | ∃ w ∈ A₁ ∪ (B \ B₁), e = s(u, w)} ∪
          {e | ∃ w ∈ (A \ A₁) ∪ B₁, e = s(v, w)}) := by rfl

/-- Adjacency characterization for `switchedBipartiteGraph`. -/
@[simp, grind =]
theorem switchedBipartiteGraph_adj {V : Type*} [DecidableEq V]
    {A B A₁ B₁ : Finset V} {u v x y : V} :
    (switchedBipartiteGraph A B A₁ B₁ u v).Adj x y ↔
      x ≠ y ∧
        ((x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B) ∨
         (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
         (x = u ∧ (y ∈ A₁ ∨ y ∈ B \ B₁)) ∨ (y = u ∧ (x ∈ A₁ ∨ x ∈ B \ B₁)) ∨
         (x = v ∧ (y ∈ A \ A₁ ∨ y ∈ B₁)) ∨ (y = v ∧ (x ∈ A \ A₁ ∨ x ∈ B₁))) := by
  rw [switchedBipartiteGraph_def, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_union,
    Sym2.eq_iff]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨hne, ?_⟩
    rcases h with ((⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) |
        ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩))))))
  · rintro ⟨hne, h⟩
    refine ⟨?_, hne⟩
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact Or.inl (Or.inl (Or.inl ⟨x, hx, y, hy, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨y, hy, x, hx, Or.inr ⟨rfl, rfl⟩⟩))
    · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inr ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩

private noncomputable def finsetCardEquiv {V : Type*} {S₁ S₂ : Finset V} (h : S₁.card = S₂.card) :
    S₁ ≃ S₂ :=
  Fintype.equivOfCardEq (by simp [h])

/-- **Lemma `c-switched-bipartite`** (`\label{c-switched-bipartite}`): for disjoint `r`-element
vertex sets `A, B` (`r ≥ 0`), distinct `u, v ∉ A ∪ B`, and subsets `A₁ ⊆ A`, `B₁ ⊆ B` with
`A₁.card = B₁.card`, the graph `H = switchedBipartiteGraph A B A₁ B₁ u v` decomposes into `r + 1`
pairwise edge-disjoint matchings `M : Fin (r + 1) → SimpleGraph V`, each `1`-regular on
`A ∪ B ∪ {u, v}` and edgeless outside. -/
theorem exists_switched_bipartite_oneFactorization {V : Type*} [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) {r : ℕ} (hAr : A.card = r) (hBr : B.card = r)
    {u v : V} (huv : u ≠ v) (huA : u ∉ A) (huB : u ∉ B) (hvA : v ∉ A) (hvB : v ∉ B)
    {A₁ B₁ : Finset V} (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B) (hcard₁ : A₁.card = B₁.card) :
    ∃ M : Fin (r + 1) → SimpleGraph V,
      (∀ t, M t ≤ switchedBipartiteGraph A B A₁ B₁ u v) ∧
      Pairwise (fun t₁ t₂ : Fin (r + 1) ↦ Disjoint (M t₁) (M t₂)) ∧
      (⨆ t : Fin (r + 1), M t) = switchedBipartiteGraph A B A₁ B₁ u v ∧
      (∀ t, ∀ x ∈ A ∪ B ∪ {u, v}, ∃! y : V, (M t).Adj x y) ∧
      (∀ t, ∀ x, x ∉ A ∪ B ∪ {u, v} → ∀ y : V, ¬ (M t).Adj x y) := by
  classical
  let A₀ := A \ A₁; let B₀ := B \ B₁
  have hcard₀ : A₀.card = B₀.card := by
    rw [Finset.card_sdiff_of_subset hA₁, Finset.card_sdiff_of_subset hB₁, hAr, hBr, hcard₁]
  let f₁ : A₁ ≃ B₁ := finsetCardEquiv hcard₁
  let f₀ : A₀ ≃ B₀ := finsetCardEquiv hcard₀
  let splitA : A ≃ A₁ ⊕ A₀ :=
    ⟨fun ⟨x, hx⟩ ↦ if hx₁ : x ∈ A₁ then .inl ⟨x, hx₁⟩
      else .inr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx₁⟩⟩,
     fun | .inl ⟨x, hx⟩ => ⟨x, hA₁ hx⟩ | .inr ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).1⟩,
     fun ⟨x, hx⟩ ↦ by by_cases hx₁ : x ∈ A₁ <;> simp [hx₁],
     by rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hx₁ : x ∉ A₁ := (Finset.mem_sdiff.mp hx).2; simp [hx₁]⟩
  let splitB : B ≃ B₁ ⊕ B₀ :=
    ⟨fun ⟨y, hy⟩ ↦ if hy₁ : y ∈ B₁ then .inl ⟨y, hy₁⟩
      else .inr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hy₁⟩⟩,
     fun | .inl ⟨y, hy⟩ => ⟨y, hB₁ hy⟩ | .inr ⟨y, hy⟩ => ⟨y, (Finset.mem_sdiff.mp hy).1⟩,
     fun ⟨y, hy⟩ ↦ by by_cases hy₁ : y ∈ B₁ <;> simp [hy₁],
     by rintro (⟨y, hy⟩ | ⟨y, hy⟩)
        · simp [hy]
        · have hy₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2; simp [hy₁]⟩
  let f : A ≃ B := splitA.trans ((Equiv.sumCongr f₁ f₀).trans splitB.symm)
  have hf_mem : ∀ a : A, a.1 ∈ A₁ ↔ (f a).1 ∈ B₁ := fun ⟨a, ha⟩ ↦ by
    by_cases ha₁ : a ∈ A₁
    · have hs : splitA ⟨a, ha⟩ = .inl ⟨a, ha₁⟩ := by simp [splitA, ha₁]
      simp only [f, Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inl, splitB,
        Equiv.coe_fn_symm_mk]
      exact iff_of_true ha₁ (f₁ ⟨a, ha₁⟩).2
    · have hs : splitA ⟨a, ha⟩ = .inr ⟨a, Finset.mem_sdiff.mpr ⟨ha, ha₁⟩⟩ := by
        simp [splitA, ha₁]
      simp only [f, Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inr, splitB,
        Equiv.coe_fn_symm_mk]
      exact iff_of_false ha₁ (Finset.mem_sdiff.mp (f₀ ⟨a, Finset.mem_sdiff.mpr ⟨ha, ha₁⟩⟩).2).2
  let eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by simp [hAr])).symm
  let eB : Fin r ≃ B := eA.trans f
  let aOf : Fin r → V := fun k ↦ (eA k).1
  let bOf : Fin r → V := fun k ↦ (eB k).1
  have haOf_inj : Function.Injective aOf := fun _ _ h ↦ eA.injective (Subtype.ext h)
  have hbOf_inj : Function.Injective bOf := fun _ _ h ↦ eB.injective (Subtype.ext h)
  have hB₁_iff : ∀ k : Fin r, aOf k ∈ A₁ ↔ bOf k ∈ B₁ := fun k ↦ hf_mem (eA k)
  let L : Fin (r + 1) → V := Fin.cases u aOf
  let R : Fin (r + 1) → V := Fin.cases v bOf
  have hL_inj : Function.Injective L := fun i j h ↦ by
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact (huA ((show u = (eA _).1 from h) ▸ (eA _).2)).elim
    · exact (huA ((show (eA _).1 = u from h) ▸ (eA _).2)).elim
    · exact congrArg Fin.succ (haOf_inj h)
  have hR_inj : Function.Injective R := fun i j h ↦ by
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact (hvB ((show v = (eB _).1 from h) ▸ (eB _).2)).elim
    · exact (hvB ((show (eB _).1 = v from h) ▸ (eB _).2)).elim
    · exact congrArg Fin.succ (hbOf_inj h)
  have hLR_ne : ∀ i j : Fin (r + 1), L i ≠ R j := fun i j h ↦ by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact huv h
    · exact huB ((show u = (eB _).1 from h) ▸ (eB _).2)
    · exact hvA ((show v = (eA _).1 from h.symm) ▸ (eA _).2)
    · exact Finset.disjoint_left.mp hAB (eA _).2 ((show (eA _).1 = (eB _).1 from h) ▸ (eB _).2)
  let pos : Bool × Fin (r + 1) → V := fun p ↦ if p.1 then R p.2 else L p.2
  have hpos_inj : Function.Injective pos := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h
    · exact Prod.ext rfl (hL_inj h)
    · exact (hLR_ne i j h).elim
    · exact (hLR_ne j i h.symm).elim
    · exact Prod.ext rfl (hR_inj h)
  have hpos_mem : ∀ p, pos p ∈ A ∪ B ∪ {u, v} := by
    rintro ⟨_ | _, i⟩ <;> induction i using Fin.cases <;> simp [pos, L, R, aOf, bOf]
  have hmem_pos : ∀ x ∈ A ∪ B ∪ {u, v}, ∃ p, pos p = x := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hxA | hxB) | (rfl | rfl)
    · refine ⟨(false, Fin.succ (eA.symm ⟨x, hxA⟩)), ?_⟩
      simp [pos, L, aOf]
    · refine ⟨(true, Fin.succ (eB.symm ⟨x, hxB⟩)), ?_⟩
      simp [pos, R, bOf]
    · exact ⟨(false, 0), rfl⟩
    · exact ⟨(true, 0), rfl⟩
  let τ₀ : Fin (r + 1) → Bool × Fin (r + 1) → Bool × Fin (r + 1) := fun t p ↦ (!p.1, t - p.2)
  let sw : Fin (r + 1) → Equiv.Perm (Bool × Fin (r + 1)) := fun t ↦
    if L t ∈ A₁ then Equiv.swap (false, t) (true, t) else 1
  let τ : Fin (r + 1) → Bool × Fin (r + 1) → Bool × Fin (r + 1) := fun t p ↦ sw t (τ₀ t (sw t p))
  have hsw_invol : ∀ t q, sw t (sw t q) = q := fun t q ↦ by
    by_cases h : L t ∈ A₁ <;> simp [sw, h]
  have hsw_snd : ∀ t q, (sw t q).2 = q.2 := fun t ⟨s, j⟩ ↦ by
    by_cases h : L t ∈ A₁
    · simp only [sw, h, ↓reduceIte]
      by_cases hjt : j = t
      · subst hjt; cases s <;> simp
      · rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [hjt]
    · simp [sw, h]
  have hsw_fix : ∀ t q, q.2 ≠ t → sw t q = q := fun t q hqt ↦ by
    by_cases h : L t ∈ A₁
    · simp only [sw, h, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> exact fun heq ↦ hqt (congrArg Prod.snd heq)
    · simp [sw, h]
  have hτ_invol : ∀ t p, τ t (τ t p) = p := fun t p ↦ by
    simp only [τ]
    rw [hsw_invol]
    have h0 : τ₀ t (τ₀ t (sw t p)) = sw t p := by ext <;> simp [τ₀]
    rw [h0, hsw_invol]
  have hτ_ne : ∀ t p, τ t p ≠ p := fun t p h ↦ by
    have h1 := congrArg (sw t) h
    simp only [τ, hsw_invol] at h1
    have hfst := congrArg Prod.fst h1
    simp [τ₀] at hfst
  have hτ_snd : ∀ t p, (τ t p).2 = t - p.2 := fun t p ↦ by
    simp only [τ, hsw_snd]; simp [τ₀, hsw_snd]
  have hL0_not : L 0 ∉ A₁ := fun h ↦ huA (hA₁ h)
  have hsw0 : sw 0 = 1 := by simp only [sw, hL0_not, ↓reduceIte]
  have hτ_0_u : τ 0 (false, 0) = (true, 0) := by dsimp only [τ, τ₀]; rw [hsw0]; simp
  have hτ_0_v : τ 0 (true, 0) = (false, 0) := by dsimp only [τ, τ₀]; rw [hsw0]; simp
  have hτ_u_in : ∀ k : Fin r, L k.succ ∈ A₁ → τ k.succ (false, 0) = (false, k.succ) :=
    fun k hk ↦ by
      dsimp only [τ, τ₀]; rw [hsw_fix k.succ (false, 0) (Fin.succ_ne_zero k).symm]; simp [sw, hk]
  have hτ_u_out : ∀ k : Fin r, L k.succ ∉ A₁ → τ k.succ (false, 0) = (true, k.succ) :=
    fun k hk ↦ by
      dsimp only [τ, τ₀]; rw [hsw_fix k.succ (false, 0) (Fin.succ_ne_zero k).symm]; simp [sw, hk]
  have hτ_v_in : ∀ k : Fin r, L k.succ ∈ A₁ → τ k.succ (true, 0) = (true, k.succ) :=
    fun k hk ↦ by
      dsimp only [τ, τ₀]; rw [hsw_fix k.succ (true, 0) (Fin.succ_ne_zero k).symm]; simp [sw, hk]
  have hτ_v_out : ∀ k : Fin r, L k.succ ∉ A₁ → τ k.succ (true, 0) = (false, k.succ) :=
    fun k hk ↦ by
      dsimp only [τ, τ₀]; rw [hsw_fix k.succ (true, 0) (Fin.succ_ne_zero k).symm]; simp [sw, hk]
  have hτ_lk_in : ∀ k : Fin r, L k.succ ∈ A₁ → τ k.succ (false, k.succ) = (false, 0) :=
    fun k hk ↦ by rw [← hτ_u_in k hk, hτ_invol]
  have hτ_lk_out : ∀ k : Fin r, L k.succ ∉ A₁ → τ k.succ (false, k.succ) = (true, 0) :=
    fun k hk ↦ by rw [← hτ_v_out k hk, hτ_invol]
  have hτ_rk_in : ∀ k : Fin r, L k.succ ∈ A₁ → τ k.succ (true, k.succ) = (true, 0) :=
    fun k hk ↦ by rw [← hτ_v_in k hk, hτ_invol]
  have hτ_rk_out : ∀ k : Fin r, L k.succ ∉ A₁ → τ k.succ (true, k.succ) = (false, 0) :=
    fun k hk ↦ by rw [← hτ_u_out k hk, hτ_invol]
  have hτ_gen : ∀ (t : Fin (r + 1)) (b : Bool) (i : Fin (r + 1)), i ≠ t → t - i ≠ t →
      τ t (b, i) = (!b, t - i) := fun t b i hit hsubt ↦ by
    dsimp only [τ, τ₀]; rw [hsw_fix t (b, i) hit, hsw_fix t (!b, t - i) hsubt]
  let M : Fin (r + 1) → SimpleGraph V := fun t ↦
    { Adj := fun x y ↦ ∃ p, pos p = x ∧ pos (τ t p) = y
      symm := ⟨fun _ _ ⟨p, hp, hq⟩ ↦ ⟨τ t p, hq, by rw [hτ_invol, hp]⟩⟩
      loopless := ⟨fun _ ⟨p, hp, hq⟩ ↦ hτ_ne t p (hpos_inj (hq.trans hp.symm))⟩ }
  have hM_pos : ∀ t p q, (M t).Adj (pos p) (pos q) ↔ τ t p = q := fun t p q ↦
    ⟨fun ⟨p', hp', hq'⟩ ↦ by rw [← hpos_inj hp']; exact hpos_inj hq',
      fun h ↦ ⟨p, rfl, congrArg pos h⟩⟩
  have hM_le : ∀ t, M t ≤ switchedBipartiteGraph A B A₁ B₁ u v := by
    rintro t x y ⟨p, rfl, rfl⟩
    rw [switchedBipartiteGraph_adj]
    refine ⟨hpos_inj.ne (hτ_ne t p).symm, ?_⟩
    rcases p with ⟨_ | _, i⟩
    · induction i using Fin.cases with
      | zero =>
        induction t using Fin.cases with
        | zero => rw [hτ_0_u]; exact Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩
        | succ k =>
          by_cases hk : L k.succ ∈ A₁
          · rw [hτ_u_in k hk]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inl hk⟩
          · have hRk : R k.succ ∈ B \ B₁ :=
              Finset.mem_sdiff.mpr ⟨(eB k).2, (hB₁_iff k).not.mp hk⟩
            rw [hτ_u_out k hk]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inr hRk⟩
      | succ j =>
        by_cases hit : j.succ = t
        · subst hit
          by_cases hj : L j.succ ∈ A₁
          · rw [hτ_lk_in j hj]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inl hj⟩
          · have hLj : L j.succ ∈ A \ A₁ := Finset.mem_sdiff.mpr ⟨(eA j).2, hj⟩
            rw [hτ_lk_out j hj]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
              ⟨rfl, Or.inl hLj⟩
        · have hsub0 : t - j.succ ≠ 0 := fun h ↦ hit (sub_eq_zero.mp h).symm
          have hsubt : t - j.succ ≠ t := fun h ↦ Fin.succ_ne_zero j (by
            calc j.succ = t - (t - j.succ) := by abel
              _ = t - t := by rw [h]
              _ = 0 := by abel)
          rw [hτ_gen t false j.succ hit hsubt, Bool.not_false]
          obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hsub0
          rw [← hl]
          exact Or.inl ⟨(eA j).2, (eB l).2⟩
    · induction i using Fin.cases with
      | zero =>
        induction t using Fin.cases with
        | zero => rw [hτ_0_v]; exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩
        | succ k =>
          by_cases hk : L k.succ ∈ A₁
          · have hRk : R k.succ ∈ B₁ := (hB₁_iff k).mp hk
            rw [hτ_v_in k hk]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨rfl, Or.inr hRk⟩
          · have hLk : L k.succ ∈ A \ A₁ := Finset.mem_sdiff.mpr ⟨(eA k).2, hk⟩
            rw [hτ_v_out k hk]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨rfl, Or.inl hLk⟩
      | succ j =>
        by_cases hit : j.succ = t
        · subst hit
          by_cases hj : L j.succ ∈ A₁
          · have hRj : R j.succ ∈ B₁ := (hB₁_iff j).mp hj
            rw [hτ_rk_in j hj]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
              ⟨rfl, Or.inr hRj⟩
          · have hRj : R j.succ ∈ B \ B₁ :=
              Finset.mem_sdiff.mpr ⟨(eB j).2, (hB₁_iff j).not.mp hj⟩
            rw [hτ_rk_out j hj]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inr hRj⟩
        · have hsub0 : t - j.succ ≠ 0 := fun h ↦ hit (sub_eq_zero.mp h).symm
          have hsubt : t - j.succ ≠ t := fun h ↦ Fin.succ_ne_zero j (by
            calc j.succ = t - (t - j.succ) := by abel
              _ = t - t := by rw [h]
              _ = 0 := by abel)
          rw [hτ_gen t true j.succ hit hsubt, Bool.not_true]
          obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hsub0
          rw [← hl]
          exact Or.inr <| Or.inl ⟨(eA l).2, (eB j).2⟩
  have hM_disj : Pairwise fun t₁ t₂ : Fin (r + 1) ↦ Disjoint (M t₁) (M t₂) := by
    intro t₁ t₂ ht
    rw [SimpleGraph.disjoint_left]
    rintro x y ⟨p, rfl, rfl⟩ ⟨q, hpq, hτ⟩
    have hpeq : q = p := hpos_inj hpq
    subst hpeq
    have hsnd := congrArg Prod.snd (hpos_inj hτ)
    rw [hτ_snd, hτ_snd] at hsnd
    exact ht (calc t₁ = (t₁ - q.2) + q.2 := by abel
      _ = (t₂ - q.2) + q.2 := by rw [hsnd]
      _ = t₂ := by abel)
  have hM_sup : (⨆ t : Fin (r + 1), M t) = switchedBipartiteGraph A B A₁ B₁ u v := by
    refine le_antisymm (iSup_le hM_le) fun x y hxy ↦ ?_
    rw [switchedBipartiteGraph_adj] at hxy
    rw [SimpleGraph.iSup_adj]
    have hit : ∀ (a b : V), a ∈ A → b ∈ B → ∃ t, (M t).Adj a b := fun a b ha hb ↦ by
      let i := eA.symm ⟨a, ha⟩; let j := eB.symm ⟨b, hb⟩
      have ha' : pos (false, i.succ) = a := congrArg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
      have hb' : pos (true, j.succ) = b := congrArg Subtype.val (eB.apply_symm_apply ⟨b, hb⟩)
      let t : Fin (r + 1) := i.succ + j.succ
      have hne1 : i.succ ≠ t := fun h ↦ Fin.succ_ne_zero j (by
        calc j.succ = t - i.succ := by dsimp [t]; abel
          _ = i.succ - i.succ := by rw [← h]
          _ = 0 := by abel)
      have hne2 : j.succ ≠ t := fun h ↦ Fin.succ_ne_zero i (by
        calc i.succ = t - j.succ := by dsimp [t]; abel
          _ = j.succ - j.succ := by rw [← h]
          _ = 0 := by abel)
      have hsub : t - i.succ = j.succ := by dsimp [t]; abel
      refine ⟨t, ha' ▸ hb' ▸ (hM_pos t _ _).mpr ?_⟩
      rw [hτ_gen t false i.succ hne1 (hsub ▸ hne2), Bool.not_false, hsub]
    have h_u : ∀ w, (w ∈ A₁ ∨ w ∈ B \ B₁) → ∃ t, (M t).Adj u w := fun w hw ↦ by
      rcases hw with hw₁ | hw₀
      · let k := eA.symm ⟨w, hA₁ hw₁⟩
        have hLk : L k.succ = w := congrArg Subtype.val (eA.apply_symm_apply ⟨w, hA₁ hw₁⟩)
        have hp : pos (false, k.succ) = w := hLk
        exact ⟨k.succ, hp ▸ (hM_pos k.succ (false, 0) (false, k.succ)).mpr
          (hτ_u_in k (hLk ▸ hw₁))⟩
      · obtain ⟨hwB, hwB₁⟩ := Finset.mem_sdiff.mp hw₀
        let k := eB.symm ⟨w, hwB⟩
        have hRk : R k.succ = w := congrArg Subtype.val (eB.apply_symm_apply ⟨w, hwB⟩)
        have hp : pos (true, k.succ) = w := hRk
        have hLk : L k.succ ∉ A₁ := fun h ↦ hwB₁ (by rw [← hRk]; exact (hB₁_iff k).mp h)
        exact ⟨k.succ, hp ▸ (hM_pos k.succ (false, 0) (true, k.succ)).mpr (hτ_u_out k hLk)⟩
    have h_v : ∀ w, (w ∈ A \ A₁ ∨ w ∈ B₁) → ∃ t, (M t).Adj v w := fun w hw ↦ by
      rcases hw with hw₀ | hw₁
      · obtain ⟨hwA, hwA₁⟩ := Finset.mem_sdiff.mp hw₀
        let k := eA.symm ⟨w, hwA⟩
        have hLk : L k.succ = w := congrArg Subtype.val (eA.apply_symm_apply ⟨w, hwA⟩)
        have hp : pos (false, k.succ) = w := hLk
        exact ⟨k.succ, hp ▸ (hM_pos k.succ (true, 0) (false, k.succ)).mpr
          (hτ_v_out k (hLk ▸ hwA₁))⟩
      · let k := eB.symm ⟨w, hB₁ hw₁⟩
        have hRk : R k.succ = w := congrArg Subtype.val (eB.apply_symm_apply ⟨w, hB₁ hw₁⟩)
        have hp : pos (true, k.succ) = w := hRk
        have hLk : L k.succ ∈ A₁ := (hB₁_iff k).mpr (by rw [← hRk] at hw₁; exact hw₁)
        exact ⟨k.succ, hp ▸ (hM_pos k.succ (true, 0) (true, k.succ)).mpr (hτ_v_in k hLk)⟩
    rcases hxy.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact hit x y hx hy
    · obtain ⟨t, ht⟩ := hit y x hy hx; exact ⟨t, ht.symm⟩
    · exact ⟨0, (hM_pos 0 (false, 0) (true, 0)).mpr hτ_0_u⟩
    · exact ⟨0, (hM_pos 0 (true, 0) (false, 0)).mpr hτ_0_v⟩
    · exact h_u y hy
    · obtain ⟨t, ht⟩ := h_u x hx; exact ⟨t, ht.symm⟩
    · exact h_v y hy
    · obtain ⟨t, ht⟩ := h_v x hx; exact ⟨t, ht.symm⟩
  refine ⟨M, hM_le, hM_disj, hM_sup, ?_, ?_⟩
  · intro t x hx
    obtain ⟨p, rfl⟩ := hmem_pos x hx
    refine ⟨pos (τ t p), (hM_pos t p (τ t p)).mpr rfl, ?_⟩
    rintro y ⟨p', hp', rfl⟩
    rw [← hpos_inj hp']
  · intro t x hx y ⟨p, hp, _⟩
    exact hx (hp ▸ hpos_mem p)

end SwitchedBipartite

/-! ### 4. Rainbow Matching Missing Two Vertices (Lemma `c-rainbow`) -/

section RainbowMatching

/-- **Lemma `c-rainbow`** (`\label{c-rainbow}`): for a finite vertex type `V` of even cardinality
`2 * h` with `2 ≤ h` and distinct vertices `x ≠ y : V`, there exist a proper edge coloring
`φ : (completeGraph V).EdgeLabeling (Fin (2 * h - 1))` whose color classes form a
`1`-factorization of `completeGraph V`, a partition `U₀ ∪ V₀ = Finset.univ \ {x, y}` with
`U₀.card = h - 1` and `V₀.card = h - 1`, and a bijection `m : U₀ ≃ V₀` such that the matching
`{s(u, m u) | u ∈ U₀}` is rainbow under `φ`. -/
theorem exists_oneFactorization_rainbow_missing_two {V : Type*} [DecidableEq V] [Fintype V]
    {h : ℕ} (hh : 2 ≤ h) (hcard : Fintype.card V = 2 * h) {x y : V} (hxy : x ≠ y) :
    ∃ (φ : (completeGraph V).EdgeLabeling (Fin (2 * h - 1))) (U₀ V₀ : Finset V) (m : U₀ ≃ V₀),
      (completeGraph V).IsProperEdgeColoring φ ∧
      (completeGraph V).IsKFactorization 1 φ.labelGraph ∧
      (∀ (v : V) (c : Fin (2 * h - 1)), c ∈ φ.incidentColorSet v) ∧
      Disjoint U₀ V₀ ∧ x ∉ U₀ ∧ x ∉ V₀ ∧ y ∉ U₀ ∧ y ∉ V₀ ∧
      U₀.card = h - 1 ∧ V₀.card = h - 1 ∧ U₀ ∪ V₀ = Finset.univ \ {x, y} ∧
      (∀ (u₁ u₂ : U₀) (h₁ : (u₁ : V) ≠ (m u₁ : V)) (h₂ : (u₂ : V) ≠ (m u₂ : V)),
        φ.get u₁.1 (m u₁).1 h₁ = φ.get u₂.1 (m u₂).1 h₂ → u₁ = u₂) := by
  let q := 2 * h - 1
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  let eZ : ZMod q ≃ Fin q := (ZMod.finEquiv q).symm
  let S_Z : Finset (ZMod q) := Finset.univ.erase (-1)
  let S_V : Finset V := (Finset.univ.erase x).erase y
  have hS_Z : S_Z.card = 2 * h - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hS_V : S_V.card = 2 * h - 2 := by
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, hcard]
    omega
  let e₀ : S_Z ≃ S_V := Fintype.equivOfCardEq (by simp [hS_Z, hS_V])
  let toV : Option (ZMod q) → V
    | none => x
    | some z =>
      if hz : z = -1 then y else (e₀ ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩⟩).1
  have htoV_inj : Function.Injective toV := by
    rintro (_ | z₁) (_ | z₂) heq
    · rfl
    · by_cases hz : z₂ = -1
      · exact (hxy (by simpa [toV, hz] using heq)).elim
      · have hmem := (e₀ ⟨z₂, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩⟩).2
        have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
        exact (hx2 (by simpa [toV, hz] using heq.symm)).elim
    · by_cases hz : z₁ = -1
      · exact (hxy (by simpa [toV, hz] using heq.symm)).elim
      · have hmem := (e₀ ⟨z₁, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩⟩).2
        have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
        exact (hx1 (by simpa [toV, hz] using heq)).elim
    · by_cases hz1 : z₁ = -1 <;> by_cases hz2 : z₂ = -1
      · rw [hz1, hz2]
      · have hmem := (e₀ ⟨z₂, Finset.mem_erase.mpr ⟨hz2, Finset.mem_univ _⟩⟩).2
        have hy2 := (Finset.mem_erase.mp hmem).1
        exact (hy2 (by simpa [toV, hz1, hz2] using heq.symm)).elim
      · have hmem := (e₀ ⟨z₁, Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ _⟩⟩).2
        have hy1 := (Finset.mem_erase.mp hmem).1
        exact (hy1 (by simpa [toV, hz1, hz2] using heq)).elim
      · simp only [toV, hz1, hz2, ↓reduceDIte] at heq
        have hsub := e₀.injective (Subtype.ext heq)
        exact congrArg (fun a : S_Z ↦ some a.1) hsub
  let eOpt : Option (ZMod q) ≃ V := Equiv.ofBijective toV
    ((Fintype.bijective_iff_injective_and_card toV).mpr
      ⟨htoV_inj, by rw [Fintype.card_option, ZMod.card, hcard]; omega⟩)
  have heOpt_none : eOpt none = x := rfl
  have heOpt_neg1 : eOpt (some (-1)) = y := by simp [eOpt, toV]
  have h2h : (2 : ZMod q) * (h : ZMod q) = 1 := by
    have hq1 : 2 * h = q + 1 := by omega
    have hcast : (2 : ZMod q) * (h : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by
      calc (2 : ZMod q) * (h : ZMod q) = ((2 * h : ℕ) : ZMod q) := by push_cast; rfl
        _ = ((q + 1 : ℕ) : ZMod q) := by rw [hq1]
    rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have h2_eq : ∀ a b : ZMod q, (2 : ZMod q) * a = 2 * b ↔ a = b := fun a b ↦
    ⟨fun heq ↦ by
      calc a = ((h : ZMod q) * 2) * a := by rw [mul_comm _ 2, h2h, one_mul]
        _ = (h : ZMod q) * (2 * b) := by rw [mul_assoc, heq]
        _ = b := by rw [← mul_assoc, mul_comm _ 2, h2h, one_mul],
     fun heq ↦ by rw [heq]⟩
  have h4_eq : ∀ a b : ZMod q, (4 : ZMod q) * a = 4 * b ↔ a = b := fun a b ↦ by
    have h4 : (4 : ZMod q) * (h * h : ZMod q) = 1 := by
      calc (4 : ZMod q) * (h * h) = (2 * h) * (2 * h) := by ring
        _ = 1 := by rw [h2h, one_mul]
    refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
    calc a = ((h * h : ZMod q) * 4) * a := by rw [mul_comm _ 4, h4, one_mul]
      _ = (h * h : ZMod q) * (4 * b) := by rw [mul_assoc, heq]
      _ = b := by rw [← mul_assoc, mul_comm _ 4, h4, one_mul]
  let φOpt : (completeGraph (Option (ZMod q))).EdgeLabeling (ZMod q) :=
    SimpleGraph.EdgeLabeling.mk
      (fun u v _ ↦ match u, v with
        | none, some i => 2 * i
        | some i, none => 2 * i
        | some i, some j => i + j
        | none, none => 0)
      (fun u v _ ↦ by rcases u with _ | i <;> rcases v with _ | j <;> simp [add_comm])
  have hφOpt_prop : (completeGraph (Option (ZMod q))).IsProperEdgeColoring φOpt := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    rintro (_ | i) (_ | j₁) (_ | j₂) h₁ h₂ hcol
    · exact (h₁ rfl).elim
    · exact (h₁ rfl).elim
    · exact (h₂ rfl).elim
    · exact congrArg some ((h2_eq j₁ j₂).mp hcol)
    · rfl
    · exact (h₂ (congrArg some (by
        have hcol' : (2 * i : ZMod q) = i + j₂ := hcol
        exact (by calc j₂ = (i + j₂) - i := by ring
          _ = 2 * i - i := by rw [← hcol']
          _ = i := by ring : j₂ = i).symm))).elim
    · exact (h₁ (congrArg some (by
        have hcol' : i + j₁ = (2 * i : ZMod q) := hcol
        exact (by calc j₁ = (i + j₁) - i := by ring
          _ = 2 * i - i := by rw [hcol']
          _ = i := by ring : j₁ = i).symm))).elim
    · exact congrArg some (add_left_cancel hcol)
  have hφOpt_cov : ∀ (o : Option (ZMod q)) (c : ZMod q), c ∈ φOpt.incidentColorSet o := by
    rintro (_ | i) c
    · refine ⟨some (h * c), by simp, ?_⟩
      change (2 : ZMod q) * (h * c) = c
      rw [← mul_assoc, h2h, one_mul]
    · by_cases hci : c = 2 * i
      · exact ⟨none, by simp, by change 2 * i = c; exact hci.symm⟩
      · have hne : (some i : Option (ZMod q)) ≠ some (c - i) := fun heq ↦ hci <| by
          have hi := Option.some.inj heq; linear_combination -hi
        refine ⟨some (c - i), hne, ?_⟩
        change i + (c - i) = c; ring
  let isoG : completeGraph V ≃g completeGraph (Option (ZMod q)) :=
    SimpleGraph.Iso.completeGraph eOpt.symm
  let φ : (completeGraph V).EdgeLabeling (Fin q) :=
    (φOpt.pullback isoG.toHom).compRight eZ
  have hφ_prop : (completeGraph V).IsProperEdgeColoring φ :=
    (hφOpt_prop.pullback_of_injective isoG.toHom isoG.injective).compRight_of_injective
      eZ.injective
  have hφ_cov : ∀ (v : V) (c : Fin q), c ∈ φ.incidentColorSet v := fun v c ↦ by
    obtain ⟨o, ho, hcol⟩ := hφOpt_cov (eOpt.symm v) (eZ.symm c)
    have hvo : v ≠ eOpt o := fun h ↦ ho (eOpt.symm_apply_eq.mpr h)
    refine ⟨eOpt o, hvo, ?_⟩
    rw [SimpleGraph.EdgeLabeling.get_eq]
    dsimp only [φ]
    rw [SimpleGraph.EdgeLabeling.compRight_apply, SimpleGraph.EdgeLabeling.pullback_apply]
    have hsub : (isoG.toHom.mapEdgeSet ⟨s(v, eOpt o), hvo⟩) = ⟨s(eOpt.symm v, o), ho⟩ :=
      Subtype.ext (by
        change s(eOpt.symm v, eOpt.symm (eOpt o)) = s(eOpt.symm v, o)
        rw [eOpt.symm_apply_apply])
    rw [hsub]
    change eZ (φOpt.get (eOpt.symm v) o ho) = c
    rw [hcol, eZ.apply_symm_apply]
  have hφ_kfac : (completeGraph V).IsKFactorization 1 φ.labelGraph := by
    refine ⟨fun c ↦ ⟨φ.labelGraph_le, fun v ↦ ?_⟩, φ.pairwise_disjoint_labelGraph,
      φ.iSup_labelGraph⟩
    obtain ⟨w, hvw, hcol⟩ := hφ_cov v c
    have hns : (φ.labelGraph c).neighborSet v = {w} := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hvu, hu⟩ ↦ (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ_prop)
          v u w hvu hvw (hu.trans hcol.symm),
        fun h ↦ h ▸ ⟨hvw, hcol⟩⟩
    rw [hns, Set.encard_singleton]; rfl
  let zU : Fin (h - 1) → ZMod q := fun j ↦ ((2 * j.1 : ℕ) : ZMod q)
  let zV : Fin (h - 1) → ZMod q := fun j ↦ ((2 * j.1 + 1 : ℕ) : ZMod q)
  have hzU_val : ∀ j : Fin (h - 1), (zU j).val = 2 * j.1 := fun j ↦ by
    dsimp [zU]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hzV_val : ∀ j : Fin (h - 1), (zV j).val = 2 * j.1 + 1 := fun j ↦ by
    dsimp [zV]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hz_neg1 : (-1 : ZMod q).val = 2 * h - 2 := by
    have hcast : ((2 * h - 2 : ℕ) : ZMod q) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 2 * h - 2 + 1 = q by omega, ZMod.natCast_self]
    rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hzU_ne : ∀ j, zU j ≠ -1 := fun j h' ↦ by
    have := congrArg ZMod.val h'; rw [hzU_val, hz_neg1] at this; omega
  have hzV_ne : ∀ j, zV j ≠ -1 := fun j h' ↦ by
    have := congrArg ZMod.val h'; rw [hzV_val, hz_neg1] at this; omega
  let uOf : Fin (h - 1) → V := fun j ↦ eOpt (some (zU j))
  let vOf : Fin (h - 1) → V := fun j ↦ eOpt (some (zV j))
  have huOf_inj : Function.Injective uOf := fun j₁ j₂ heq ↦ by
    have hval := congrArg ZMod.val (Option.some.inj (eOpt.injective heq))
    rw [hzU_val, hzU_val] at hval; exact Fin.ext (by omega)
  have hvOf_inj : Function.Injective vOf := fun j₁ j₂ heq ↦ by
    have hval := congrArg ZMod.val (Option.some.inj (eOpt.injective heq))
    rw [hzV_val, hzV_val] at hval; exact Fin.ext (by omega)
  let U₀ : Finset V := Finset.univ.image uOf
  let V₀ : Finset V := Finset.univ.image vOf
  have hUV_disj : Disjoint U₀ V₀ := Finset.disjoint_left.mpr fun w hwU hwV ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hwU
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hwV
    have hval := congrArg ZMod.val (Option.some.inj (eOpt.injective heq.symm))
    rw [hzU_val, hzV_val] at hval; omega
  have hx_not_U : x ∉ U₀ := fun hx ↦ by
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx
    cases (eOpt.injective (heq.trans heOpt_none.symm))
  have hx_not_V : x ∉ V₀ := fun hx ↦ by
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx
    cases (eOpt.injective (heq.trans heOpt_none.symm))
  have hy_not_U : y ∉ U₀ := fun hy ↦ by
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hy
    exact hzU_ne j (Option.some.inj (eOpt.injective (heq.trans heOpt_neg1.symm)))
  have hy_not_V : y ∉ V₀ := fun hy ↦ by
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hy
    exact hzV_ne j (Option.some.inj (eOpt.injective (heq.trans heOpt_neg1.symm)))
  have hU_card : U₀.card = h - 1 := by
    rw [Finset.card_image_of_injective _ huOf_inj, Finset.card_fin]
  have hV_card : V₀.card = h - 1 := by
    rw [Finset.card_image_of_injective _ hvOf_inj, Finset.card_fin]
  have hUV_union : U₀ ∪ V₀ = Finset.univ \ {x, y} := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | rfl)
      · exact (Finset.mem_union.mp hw).elim hx_not_U hx_not_V
      · exact (Finset.mem_union.mp hw).elim hy_not_U hy_not_V
    · rw [Finset.card_union_of_disjoint hUV_disj, hU_card, hV_card,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair hxy]
      omega
  let eU : Fin (h - 1) ≃ U₀ :=
    ⟨fun j ↦ ⟨uOf j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
     fun u ↦ (Finset.mem_image.mp u.2).choose,
     fun j ↦ huOf_inj
       (Finset.mem_image.mp (Finset.mem_image_of_mem uOf (Finset.mem_univ j))).choose_spec.2,
     fun u ↦ Subtype.ext (Finset.mem_image.mp u.2).choose_spec.2⟩
  let eV : Fin (h - 1) ≃ V₀ :=
    ⟨fun j ↦ ⟨vOf j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
     fun v ↦ (Finset.mem_image.mp v.2).choose,
     fun j ↦ hvOf_inj
       (Finset.mem_image.mp (Finset.mem_image_of_mem vOf (Finset.mem_univ j))).choose_spec.2,
     fun v ↦ Subtype.ext (Finset.mem_image.mp v.2).choose_spec.2⟩
  let m : U₀ ≃ V₀ := eU.symm.trans eV
  have hget_pair : ∀ j : Fin (h - 1), ∀ (hne : (eU j : V) ≠ (m (eU j) : V)),
      φ.get (eU j).1 (m (eU j)).1 hne = eZ (zU j + zV j) := fun j hne ↦ by
    have heU : (eU j : V) = eOpt (some (zU j)) := rfl
    have heV : (m (eU j) : V) = eOpt (some (zV j)) := by
      dsimp [m]; rw [Equiv.symm_apply_apply]; rfl
    have hneZ : (some (zU j) : Option (ZMod q)) ≠ some (zV j) :=
      fun h' ↦ hne (heU.trans ((congrArg eOpt h').trans heV.symm))
    rw [SimpleGraph.EdgeLabeling.get_eq]
    dsimp only [φ]
    rw [SimpleGraph.EdgeLabeling.compRight_apply, SimpleGraph.EdgeLabeling.pullback_apply]
    have hsub : (isoG.toHom.mapEdgeSet ⟨s((eU j).1, (m (eU j)).1), hne⟩) =
        ⟨s(some (zU j), some (zV j)), hneZ⟩ :=
      Subtype.ext (by
        change s(eOpt.symm (eU j).1, eOpt.symm (m (eU j)).1) = s(some (zU j), some (zV j))
        rw [heU, heV, eOpt.symm_apply_apply, eOpt.symm_apply_apply])
    rw [hsub]
    rfl
  refine ⟨φ, U₀, V₀, m, hφ_prop, hφ_kfac, hφ_cov, hUV_disj, hx_not_U, hx_not_V,
    hy_not_U, hy_not_V, hU_card, hV_card, hUV_union, fun u₁ u₂ h₁ h₂ hcol ↦ ?_⟩
  obtain ⟨j₁, rfl⟩ := eU.surjective u₁
  obtain ⟨j₂, rfl⟩ := eU.surjective u₂
  rw [hget_pair j₁ h₁, hget_pair j₂ h₂] at hcol
  have heqz := eZ.injective hcol
  have heq4 : (4 : ZMod q) * (j₁.1 : ZMod q) = 4 * (j₂.1 : ZMod q) := by
    have h1' : zU j₁ + zV j₁ = 4 * (j₁.1 : ZMod q) + 1 := by dsimp [zU, zV]; push_cast; ring
    have h2' : zU j₂ + zV j₂ = 4 * (j₂.1 : ZMod q) + 1 := by dsimp [zU, zV]; push_cast; ring
    rw [h1', h2'] at heqz; exact add_right_cancel heqz
  have hjval := congrArg ZMod.val ((h4_eq (j₁.1 : ZMod q) (j₂.1 : ZMod q)).mp heq4)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hjval
  exact congrArg eU (Fin.ext hjval)

end RainbowMatching

/-! ### 5. Three-Star Complementary Palette Criterion (Lemma `c-three-palettes`) -/

section ThreePalettes

/-- Palette criterion for a single rich edge in a complete graph: if `φ` is proper and
`Φ(v) \ {φ(uv)} = C \ Φ(u)`, then `s(u, v)` is rich under `φ`. -/
theorem isRichEdge_of_palette_diff_eq {V C : Type*} {φ : (completeGraph V).EdgeLabeling C}
    (hφ : (completeGraph V).IsProperEdgeColoring φ) {u v : V} (huv : u ≠ v)
    (hpal : φ.incidentColorSet v \ {φ.get u v huv} = Set.univ \ φ.incidentColorSet u) :
    (completeGraph V).IsRichEdge φ ⟨s(u, v), huv⟩ := by
  rw [SimpleGraph.isRichEdge_iff_incidentColorSet_inter hφ rfl]
  ext k
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
    SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
  constructor
  · rintro ⟨hku, hkv⟩
    by_contra hkne
    have hk_diff : k ∈ φ.incidentColorSet v \ {φ.get u v huv} := ⟨hkv, hkne⟩
    rw [hpal] at hk_diff
    exact hk_diff.2 hku
  · rintro rfl
    exact ⟨⟨v, huv, rfl⟩, ⟨u, huv.symm, SimpleGraph.EdgeLabeling.get_comm u v huv.symm⟩⟩

private lemma disjoint_insert_insert {V : Type*} [DecidableEq V] {z₁ z₂ : V} {T₁ T₂ : Finset V}
    (hz : z₁ ≠ z₂) (hz₁ : z₁ ∉ T₂) (hz₂ : z₂ ∉ T₁) (hT : Disjoint T₁ T₂) :
    Disjoint (insert z₁ T₁) (insert z₂ T₂) := by
  rw [Finset.disjoint_left]
  rintro w hw₁ hw₂
  rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
  · rcases Finset.mem_insert.mp hw₂ with h | hw₂'
    · exact hz h
    · exact hz₁ hw₂'
  · rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
    · exact hz₂ hw₁'
    · exact Finset.disjoint_left.mp hT hw₁' hw₂'

/-- **Lemma `c-three-palettes`** (`\label{c-three-palettes}`): given a vertex partition
`{a}, {b}, {c}, {x}, A, B, C_set` of `V` with `2 ≤ A.card`, `2 ≤ B.card`, `2 ≤ C_set.card`, and
a proper edge coloring `φ` of `completeGraph V` such that every leaf `t` satisfies
`Φ(t) \ {φ(center, t)} = Set.univ \ Φ(center)`, every edge of `E(a, A) ∪ E(b, B) ∪ E(c, C_set)`
is rich and `φ` is a rich-neighbor edge coloring. -/
theorem isRichNeighbor_threeStars_of_palettes {V C : Type*} [DecidableEq V] [Fintype V]
    {a b c x : V} {A B C_set : Finset V}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hbc : b ≠ c) (hbx : b ≠ x) (hcx : c ≠ x)
    (hA_disj : Disjoint {a, b, c, x} A) (hB_disj : Disjoint {a, b, c, x} B)
    (hC_disj : Disjoint {a, b, c, x} C_set)
    (hAB : Disjoint A B) (hAC : Disjoint A C_set) (hBC : Disjoint B C_set)
    (hcov : ({a, b, c, x} : Finset V) ∪ A ∪ B ∪ C_set = Finset.univ)
    (hA_card : 2 ≤ A.card) (hB_card : 2 ≤ B.card) (hC_card : 2 ≤ C_set.card)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (hA_pal : ∀ (t : V), t ∈ A → ∀ (ha : a ≠ t),
      φ.incidentColorSet t \ {φ.get a t ha} = Set.univ \ φ.incidentColorSet a)
    (hB_pal : ∀ (t : V), t ∈ B → ∀ (hb : b ≠ t),
      φ.incidentColorSet t \ {φ.get b t hb} = Set.univ \ φ.incidentColorSet b)
    (hC_pal : ∀ (t : V), t ∈ C_set → ∀ (hc : c ≠ t),
      φ.incidentColorSet t \ {φ.get c t hc} = Set.univ \ φ.incidentColorSet c) :
    (∀ (t : V), t ∈ A → ∀ (ha : a ≠ t), (completeGraph V).IsRichEdge φ ⟨s(a, t), ha⟩) ∧
    (∀ (t : V), t ∈ B → ∀ (hb : b ≠ t), (completeGraph V).IsRichEdge φ ⟨s(b, t), hb⟩) ∧
    (∀ (t : V), t ∈ C_set → ∀ (hc : c ≠ t), (completeGraph V).IsRichEdge φ ⟨s(c, t), hc⟩) ∧
    (completeGraph V).IsRichNeighborEdgeColoring φ := by
  have hrichA : ∀ t ∈ A, ∀ ha : a ≠ t, (completeGraph V).IsRichEdge φ ⟨s(a, t), ha⟩ :=
    fun t ht ha ↦ isRichEdge_of_palette_diff_eq hφ ha (hA_pal t ht ha)
  have hrichB : ∀ t ∈ B, ∀ hb : b ≠ t, (completeGraph V).IsRichEdge φ ⟨s(b, t), hb⟩ :=
    fun t ht hb ↦ isRichEdge_of_palette_diff_eq hφ hb (hB_pal t ht hb)
  have hrichC : ∀ t ∈ C_set, ∀ hc : c ≠ t, (completeGraph V).IsRichEdge φ ⟨s(c, t), hc⟩ :=
    fun t ht hc ↦ isRichEdge_of_palette_diff_eq hφ hc (hC_pal t ht hc)
  refine ⟨hrichA, hrichB, hrichC, ?_⟩
  have hnot_A : ∀ z ∈ ({a, b, c, x} : Finset V), z ∉ A :=
    fun z hz h ↦ Finset.disjoint_left.mp hA_disj hz h
  have hnot_B : ∀ z ∈ ({a, b, c, x} : Finset V), z ∉ B :=
    fun z hz h ↦ Finset.disjoint_left.mp hB_disj hz h
  have hnot_C : ∀ z ∈ ({a, b, c, x} : Finset V), z ∉ C_set :=
    fun z hz h ↦ Finset.disjoint_left.mp hC_disj hz h
  have haA : a ∉ A := hnot_A a (by simp)
  have hbB : b ∉ B := hnot_B b (by simp)
  have hcC : c ∉ C_set := hnot_C c (by simp)
  let starA : Finset V := insert a A
  let starB : Finset V := insert b B
  let starC : Finset V := insert c C_set
  have hdisjAB : Disjoint starA starB :=
    disjoint_insert_insert hab (hnot_B a (by simp)) (hnot_A b (by simp)) hAB
  have hdisjAC : Disjoint starA starC :=
    disjoint_insert_insert hac (hnot_C a (by simp)) (hnot_A c (by simp)) hAC
  have hdisjBC : Disjoint starB starC :=
    disjoint_insert_insert hbc (hnot_C b (by simp)) (hnot_B c (by simp)) hBC
  let K := completeGraph V
  let G := Graph.ofSimpleGraph K
  let E_F : Set (Sym2 V) :=
    {e | (∃ t ∈ A, e = s(a, t)) ∨ (∃ t ∈ B, e = s(b, t)) ∨ (∃ t ∈ C_set, e = s(c, t))}
  let F : Graph V (Sym2 V) := (G.deleteVerts {x}).restrict E_F
  have hFG : F ≤ G := Graph.restrict_le.trans Graph.deleteVerts_le
  have hG_sim : G.Simple := graph_ofSimpleGraph_simple K
  have hF_sim : F.Simple :=
    { not_isLoopAt := fun e z hloop ↦ hG_sim.not_isLoopAt e z (hloop.mono hFG)
      eq_of_isLink := fun e f u v he hf ↦ hG_sim.eq_of_isLink (he.mono hFG) (hf.mono hFG) }
  have hVF_eq : V(F) = Set.univ \ {x} := by
    rw [show V(F) = V(G.deleteVerts {x}) from rfl, Graph.vertexSet_deleteVerts,
      Graph.vertexSet_ofSimpleGraph]
  have hF_link_iff : ∀ {e u v}, F.IsLink e u v ↔
      e ∈ E_F ∧ e = s(u, v) ∧ K.Adj u v ∧ u ≠ x ∧ v ≠ x := fun {e u v} ↦ by
    simp only [F, Graph.restrict_isLink, Graph.deleteVerts_isLink, G, Graph.ofSimpleGraph_isLink,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩, h3, h4⟩; exact ⟨h1, rfl, h2, h3, h4⟩
    · rintro ⟨h1, rfl, h2, h3, h4⟩; exact ⟨h1, ⟨rfl, h2⟩, h3, h4⟩
  have hF_star : ∀ {e u v}, F.IsLink e u v →
      (u ∈ starA ∧ v ∈ starA ∧ (u = a ∨ v = a)) ∨
      (u ∈ starB ∧ v ∈ starB ∧ (u = b ∨ v = b)) ∨
      (u ∈ starC ∧ v ∈ starC ∧ (u = c ∨ v = c)) := by
    intro e u v huv
    obtain ⟨heE, rfl, _⟩ := hF_link_iff.mp huv
    rcases heE with ⟨t, ht, hst⟩ | ⟨t, ht, hst⟩ | ⟨t, ht, hst⟩ <;>
      rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht, Or.inl rfl⟩
    · exact Or.inl ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_self _ _, Or.inr rfl⟩
    · exact Or.inr <| Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht, Or.inl rfl⟩
    · exact Or.inr <| Or.inl ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_self _ _, Or.inr rfl⟩
    · exact Or.inr <| Or.inr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht, Or.inl rfl⟩
    · exact Or.inr <| Or.inr ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_self _ _, Or.inr rfl⟩
  have hF_for : F.IsForest := by
    rw [Graph.isForest_def]
    intro u p hp
    cases p with
    | nil => exact Graph.Walk.not_isCycle_nil hp
    | @cons _ v₁ _ e₁ h₁ q =>
      obtain ⟨hq_path, he₁_notMem⟩ := (Graph.Walk.cons_isCycle_iff e₁ h₁ q).mp hp
      cases q with
      | nil => exact hF_sim.toLoopless.not_isLoopAt e₁ u h₁
      | @cons _ v₂ _ e₂ h₂ r =>
        cases r with
        | nil => exact he₁_notMem (by simp [hF_sim.eq_of_isLink h₁ h₂.symm])
        | @cons _ v₃ _ e₃ h₃ s =>
          have hnodup : (v₁ :: v₂ :: s.support).Nodup := by
            have h := hq_path.support_nodup
            rwa [Graph.Walk.support_cons, Graph.Walk.support_cons] at h
          have huv₁ : u ≠ v₁ := fun h ↦ by
            subst h
            exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v₂ s.end_mem_support)
          have huv₂ : u ≠ v₂ := fun h ↦ by
            subst h
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 s.end_mem_support
          have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
            subst h; exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
          have hv₁₃ : v₁ ≠ v₃ := fun h ↦ by
            subst h
            exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v₂ s.start_mem_support)
          have hstar_cycle : ∀ {z : V},
              (u = z ∨ v₁ = z) → (v₁ = z ∨ v₂ = z) → (v₂ = z ∨ v₃ = z) → False := by
            intro z h1 h2 h3
            rcases h1 with rfl | rfl
            · rcases h2 with h12 | h12 <;> [exact huv₁ h12.symm; exact huv₂ h12.symm]
            · rcases h3 with h23 | h23 <;> [exact hv₁₂ h23.symm; exact hv₁₃ h23.symm]
          rcases hF_star h₁ with ⟨_, hv₁A, hc₁⟩ | ⟨_, hv₁B, hc₁⟩ | ⟨_, hv₁C, hc₁⟩
          · rcases hF_star h₂ with ⟨_, hv₂A, hc₂⟩ | ⟨hv₁B, _, _⟩ | ⟨hv₁C, _, _⟩
            · rcases hF_star h₃ with ⟨_, _, hc₃⟩ | ⟨hv₂B, _, _⟩ | ⟨hv₂C, _, _⟩
              · exact hstar_cycle hc₁ hc₂ hc₃
              · exact Finset.disjoint_left.mp hdisjAB hv₂A hv₂B
              · exact Finset.disjoint_left.mp hdisjAC hv₂A hv₂C
            · exact Finset.disjoint_left.mp hdisjAB hv₁A hv₁B
            · exact Finset.disjoint_left.mp hdisjAC hv₁A hv₁C
          · rcases hF_star h₂ with ⟨hv₁A, _, _⟩ | ⟨_, hv₂B, hc₂⟩ | ⟨hv₁C, _, _⟩
            · exact Finset.disjoint_left.mp hdisjAB hv₁A hv₁B
            · rcases hF_star h₃ with ⟨hv₂A, _, _⟩ | ⟨_, _, hc₃⟩ | ⟨hv₂C, _, _⟩
              · exact Finset.disjoint_left.mp hdisjAB hv₂A hv₂B
              · exact hstar_cycle hc₁ hc₂ hc₃
              · exact Finset.disjoint_left.mp hdisjBC hv₂B hv₂C
            · exact Finset.disjoint_left.mp hdisjBC hv₁B hv₁C
          · rcases hF_star h₂ with ⟨hv₁A, _, _⟩ | ⟨hv₁B, _, _⟩ | ⟨_, hv₂C, hc₂⟩
            · exact Finset.disjoint_left.mp hdisjAC hv₁A hv₁C
            · exact Finset.disjoint_left.mp hdisjBC hv₁B hv₁C
            · rcases hF_star h₃ with ⟨hv₂A, _, _⟩ | ⟨hv₂B, _, _⟩ | ⟨_, _, hc₃⟩
              · exact Finset.disjoint_left.mp hdisjAC hv₂A hv₂C
              · exact Finset.disjoint_left.mp hdisjBC hv₂B hv₂C
              · exact hstar_cycle hc₁ hc₂ hc₃
  have hF_comp : ∀ Comp : F.ConnectedComponent, 2 ≤ E(Comp.1).ncard := by
    intro Comp
    obtain ⟨v, hvC⟩ := Comp.property.nonempty
    have hvx : v ≠ x := (Set.mem_sdiff_singleton.mp
      (hVF_eq ▸ Comp.property.le.vertexSet_mono hvC)).2
    have hcomp_star : ∀ {z : V} {T : Finset V}, z ∉ T → 2 ≤ T.card → z ≠ x → x ∉ T →
        (∀ t ∈ T, s(z, t) ∈ E_F) → v ∈ insert z T → 2 ≤ E(Comp.1).ncard := by
      intro z T hzT hTcard hzx hxT hTE hvT
      have hFz : ∀ t ∈ T, F.IsLink s(z, t) z t := fun t ht ↦
        hF_link_iff.mpr ⟨hTE t ht, rfl, fun h ↦ hzT (h ▸ ht), hzx, fun h ↦ hxT (h ▸ ht)⟩
      have hzC : z ∈ V(Comp.1) := by
        rcases Finset.mem_insert.mp hvT with rfl | hv'
        · exact hvC
        · rw [Comp.eq_connectedComponentOf hvC, Graph.mem_vertexSet_connectedComponentOf_iff]
          exact (hFz v hv').symm.reachable
      obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp hTcard
      have ht₁C : t₁ ∈ V(Comp.1) := by
        rw [Comp.eq_connectedComponentOf hzC, Graph.mem_vertexSet_connectedComponentOf_iff]
        exact (hFz t₁ ht₁).reachable
      have ht₂C : t₂ ∈ V(Comp.1) := by
        rw [Comp.eq_connectedComponentOf hzC, Graph.mem_vertexSet_connectedComponentOf_iff]
        exact (hFz t₂ ht₂).reachable
      have h1 : s(z, t₁) ∈ E(Comp.1) :=
        (Comp.property.isInducedSubgraph.isLink_of_mem_mem (hFz t₁ ht₁) hzC ht₁C).edge_mem
      have h2 : s(z, t₂) ∈ E(Comp.1) :=
        (Comp.property.isInducedSubgraph.isLink_of_mem_mem (hFz t₂ ht₂) hzC ht₂C).edge_mem
      have hne : s(z, t₁) ≠ s(z, t₂) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact ht12 h'
        · exact hzT (h' ▸ ht₂)
      have hsub : ({s(z, t₁), s(z, t₂)} : Set (Sym2 V)) ⊆ E(Comp.1) := by
        rintro e (rfl | rfl) <;> assumption
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair hne] at hcard
    have hxA : x ∉ A := hnot_A x (by simp)
    have hxB : x ∉ B := hnot_B x (by simp)
    have hxC : x ∉ C_set := hnot_C x (by simp)
    have hvu : v ∈ ({a, b, c, x} : Finset V) ∪ A ∪ B ∪ C_set := hcov ▸ Finset.mem_univ v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvu
    rcases hvu with (((rfl | rfl | rfl | rfl) | hvA) | hvB) | hvC'
    · exact hcomp_star haA hA_card hax hxA (fun t ht ↦ Or.inl ⟨t, ht, rfl⟩)
        (Finset.mem_insert_self _ _)
    · exact hcomp_star hbB hB_card hbx hxB (fun t ht ↦ Or.inr (Or.inl ⟨t, ht, rfl⟩))
        (Finset.mem_insert_self _ _)
    · exact hcomp_star hcC hC_card hcx hxC (fun t ht ↦ Or.inr (Or.inr ⟨t, ht, rfl⟩))
        (Finset.mem_insert_self _ _)
    · exact (hvx rfl).elim
    · exact hcomp_star haA hA_card hax hxA (fun t ht ↦ Or.inl ⟨t, ht, rfl⟩)
        (Finset.mem_insert_of_mem hvA)
    · exact hcomp_star hbB hB_card hbx hxB (fun t ht ↦ Or.inr (Or.inl ⟨t, ht, rfl⟩))
        (Finset.mem_insert_of_mem hvB)
    · exact hcomp_star hcC hC_card hcx hxC (fun t ht ↦ Or.inr (Or.inr ⟨t, ht, rfl⟩))
        (Finset.mem_insert_of_mem hvC')
  have hind : G.IsIndepSet (V(G) \ V(F)) := by
    refine Graph.isIndepSet_iff.mpr ⟨Set.sdiff_subset, fun u hu v hv hadj ↦ ?_⟩
    rw [Graph.vertexSet_ofSimpleGraph, hVF_eq] at hu hv
    obtain ⟨_, huv⟩ := hadj
    rw [Graph.ofSimpleGraph_isLink] at huv
    rcases huv with ⟨rfl, huv_ne⟩
    have hux : u = x := by_contra fun h ↦ hu.2 ⟨Set.mem_univ _, h⟩
    have hvx : v = x := by_contra fun h ↦ hv.2 ⟨Set.mem_univ _, h⟩
    exact huv_ne (hux.trans hvx.symm)
  have hdom : IsTotalEdgeDominating G F :=
    (isTotalEdgeDominating_iff_isIndepSet_compl hFG hF_sim hF_for hF_comp).mpr hind
  let cG := K.equivOfSimpleGraphEdgeColoring C ⟨φ, hφ⟩
  have hG_rich : G.IsRichNeighborEdgeColoring cG := by
    refine hdom.isRichNeighbor_of_forall_rich fun e heF ↦ ?_
    have heE : e ∈ E_F := (show e ∈ E(G.deleteVerts {x}) ∩ E_F from heF).2
    have heG : e ∈ E(G) := hdom.le.edgeSet_mono heF
    refine (K.isRichEdge_iff_ofSimpleGraph hφ ⟨e, heG⟩).mpr ?_
    rcases heE with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have ha : a ≠ t := fun h ↦ haA (h ▸ ht)
      rw [show Graph.lineGraphOfSimpleGraphIso K ⟨s(a, t), heG⟩ = ⟨s(a, t), ha⟩ from
        Subtype.ext (Graph.coe_lineGraphOfSimpleGraphIso_apply K ⟨s(a, t), heG⟩)]
      exact hrichA t ht ha
    · have hb : b ≠ t := fun h ↦ hbB (h ▸ ht)
      rw [show Graph.lineGraphOfSimpleGraphIso K ⟨s(b, t), heG⟩ = ⟨s(b, t), hb⟩ from
        Subtype.ext (Graph.coe_lineGraphOfSimpleGraphIso_apply K ⟨s(b, t), heG⟩)]
      exact hrichB t ht hb
    · have hc : c ≠ t := fun h ↦ hcC (h ▸ ht)
      rw [show Graph.lineGraphOfSimpleGraphIso K ⟨s(c, t), heG⟩ = ⟨s(c, t), hc⟩ from
        Subtype.ext (Graph.coe_lineGraphOfSimpleGraphIso_apply K ⟨s(c, t), heG⟩)]
      exact hrichC t ht hc
  exact (K.isRichNeighborEdgeColoring_iff_ofSimpleGraph hφ).mpr hG_rich

end ThreePalettes

end Papers.arxiv_2610_21036
