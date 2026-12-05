module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Papers.arxiv_2606_11139.LowerBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Boundedness Dichotomy for Single-Coordinate α-Villes

This module formalizes `\label{thm:ville}` and its proof (`\label{sec:proof}`) from Dong,
Ouyang, and Wei (`odd_even_town.tex`), characterizing when the
extremal cardinality `Papers.arxiv_2606_11139.villeMax (Papers.arxiv_2606_11139.villeMask k ℓ) n`
of single-coordinate `α`-villes is bounded as `n → ∞` for `2 ≤ ℓ ≤ k`:

1. **Unboundedness when `ℓ` is not a power of `2`**: choosing `t = 2 ^ padicValNat 2 ℓ` gives
   `1 ≤ t < ℓ` and `((ℓ + t - 1).choose t : ZMod 2) = 1`
   (`Papers.arxiv_2606_11139.exists_odd_choose_sub_of_not_pow_two`). Whenever `2 ^ t ∣ m` and
   `ℓ ≤ m`, the canonical star family `Papers.arxiv_2606_11139.canonicalStarFamily m t` is a
   `(villeMask k ℓ)`-ville of cardinality `m` on `m.choose t` elements
   (`Papers.arxiv_2606_11139.isAlphaVille_canonicalStarFamily_of_not_pow_two`), yielding the
   explicit lower bound `n ^ (1 / ℓ) ≤ villeMax (villeMask k ℓ) n` for all sufficiently large `n`
   (`Papers.arxiv_2606_11139.eventually_villeMax_rpow_le_of_not_pow_two`) and unboundedness
   (`Papers.arxiv_2606_11139.villeMax_not_bddAbove_of_not_pow_two`,
   `Papers.arxiv_2606_11139.villeMax_pnat_not_bddAbove_of_not_pow_two`).
2. **Boundedness when `ℓ` is a power of `2`**: establishing both the inclusion-exclusion mod-2
   parity identity (`Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_inf'`) and the Venn-cell
   depth symmetry lemma (`Papers.arxiv_2606_11139.vennCell`,
   `Papers.arxiv_2606_11139.vennDepthCount`,
   `Papers.arxiv_2606_11139.card_vennCell_mod_two_eq_vennDepthCount`,
   `Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_choose_vennDepthCount`), constructing the
   order-preserving filler embedding `Papers.arxiv_2606_11139.fillerEmb` into `Fin (10 * ℓ ^ 2)`,
   and applying uniform hypergraph Ramsey theory (`Finset.hypergraphRamsey`) to prove
   `villeMax (villeMask k ℓ) n ≤ hypergraphRamsey ...`
   (`Papers.arxiv_2606_11139.villeMax_le_of_pow_two`,
   `Papers.arxiv_2606_11139.villeMax_bddAbove_of_pow_two`).
3. **Boundedness dichotomy (`\label{thm:ville}`)**:
   `Papers.arxiv_2606_11139.villeMax_bddAbove_iff` and
   `Papers.arxiv_2606_11139.villeMax_pnat_bddAbove_iff`.
4. **Non-vacuity and sharpness witnesses**: exact elementary bound
   `Papers.arxiv_2606_11139.villeMax_villeMask_two_le_two` and
   `Papers.arxiv_2606_11139.villeMax_villeMask_two_eq_two` for `ℓ = 2`,
   and the concrete unbounded witness `isAlphaVille_canonicalStarFamily_three`
   for `ℓ = 3`.

## Main declarations

- `Papers.arxiv_2606_11139.exists_odd_choose_sub_of_not_pow_two`,
  `Papers.arxiv_2606_11139.choose_pow_two_dvd_mod_two_eq_zero`,
  `Papers.arxiv_2606_11139.isAlphaVille_canonicalStarFamily_of_not_pow_two`,
  `Papers.arxiv_2606_11139.le_villeMax_canonicalStarFamily_of_not_pow_two`,
  `Papers.arxiv_2606_11139.eventually_villeMax_rpow_le_of_not_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_not_bddAbove_of_not_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_pnat_not_bddAbove_of_not_pow_two`.
- `Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_inf'`, `Papers.arxiv_2606_11139.vennCell`,
  `Papers.arxiv_2606_11139.vennCell_def`, `Papers.arxiv_2606_11139.mem_vennCell`,
  `Papers.arxiv_2606_11139.vennCell_empty`, `Papers.arxiv_2606_11139.vennCell_eq_sdiff`,
  `Papers.arxiv_2606_11139.vennDepthCount`, `Papers.arxiv_2606_11139.vennDepthCount_def`,
  `Papers.arxiv_2606_11139.vennDepthCount_eq_card_sdiff`,
  `Papers.arxiv_2606_11139.card_vennCell_mod_two_eq_vennDepthCount`,
  `Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_choose_vennDepthCount`,
  `Papers.arxiv_2606_11139.card_inf'_add_card_sup_mod_two_eq_zero_of_symm`.
- `Papers.arxiv_2606_11139.fillerEmb`, `Papers.arxiv_2606_11139.fillerEmb_def`,
  `Papers.arxiv_2606_11139.fillerEmb_apply`, `Papers.arxiv_2606_11139.fillerEmb_orderIsoOfFin`,
  `Papers.arxiv_2606_11139.fillerEmb_image_eq`,
  `Papers.arxiv_2606_11139.fillerEmb_lt_of_notMem_zero`,
  `Papers.arxiv_2606_11139.fillerEmb_mem_Ioo_of_notMem`.
- `Papers.arxiv_2606_11139.card_lt_of_isAlphaVille_of_isHypergraphRamsey`,
  `Papers.arxiv_2606_11139.card_lt_hypergraphRamsey_of_isAlphaVille`,
  `Papers.arxiv_2606_11139.villeMax_le_of_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_bddAbove_of_pow_two`.
- `Papers.arxiv_2606_11139.villeMax_bddAbove_iff`,
  `Papers.arxiv_2606_11139.villeMax_pnat_bddAbove_iff`.
- `Papers.arxiv_2606_11139.villeMax_villeMask_two_le_two`,
  `Papers.arxiv_2606_11139.villeMax_villeMask_two_eq_two`,
  `Papers.arxiv_2606_11139.isAlphaVille_canonicalStarFamily_three`.

## Source correspondence

From `odd_even_town.tex`:

- Boundedness dichotomy statement (`\label{thm:ville}`, `lines 296–302`):
  `Papers.arxiv_2606_11139.villeMax_bddAbove_iff`,
  `Papers.arxiv_2606_11139.villeMax_pnat_bddAbove_iff`.
- Non-power-of-two lower bound (`\label{sec:proof}`, `lines 692–704`):
  `Papers.arxiv_2606_11139.exists_odd_choose_sub_of_not_pow_two`,
  `Papers.arxiv_2606_11139.choose_pow_two_dvd_mod_two_eq_zero`,
  `Papers.arxiv_2606_11139.isAlphaVille_canonicalStarFamily_of_not_pow_two`,
  `Papers.arxiv_2606_11139.eventually_villeMax_rpow_le_of_not_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_not_bddAbove_of_not_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_pnat_not_bddAbove_of_not_pow_two`.
- Power-of-two Ramsey upper bound (`\label{sec:proof}`, `lines 706–740`):
  `Papers.arxiv_2606_11139.fillerEmb`, `Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_inf'`,
  `Papers.arxiv_2606_11139.vennCell`, `Papers.arxiv_2606_11139.vennDepthCount`,
  `Papers.arxiv_2606_11139.card_vennCell_mod_two_eq_vennDepthCount`,
  `Papers.arxiv_2606_11139.card_sup_mod_two_eq_sum_choose_vennDepthCount`,
  `Papers.arxiv_2606_11139.card_inf'_add_card_sup_mod_two_eq_zero_of_symm`,
  `Papers.arxiv_2606_11139.villeMax_le_of_pow_two`,
  `Papers.arxiv_2606_11139.villeMax_bddAbove_of_pow_two`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma exists_subset_image_eq {α β : Type*} [DecidableEq β] (f : α → β)
    {s : Finset α} {t : Finset β} (ht : t ⊆ s.image f) :
    ∃ u ⊆ s, u.image f = t := by
  classical
  refine ⟨s.filter (fun a ↦ f a ∈ t), Finset.filter_subset _ _, ?_⟩
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb)
  exact ⟨a, ⟨ha, hb⟩, rfl⟩

private lemma orderIso_fin_eq {ℓ : ℕ} {α : Type*} [LinearOrder α] (f g : Fin ℓ ≃o α) : f = g := by
  ext i
  suffices hval : ∀ (n : ℕ) (hn : n < ℓ), f ⟨n, hn⟩ = g ⟨n, hn⟩ from hval i.1 i.2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    set x : Fin ℓ := ⟨n, hn⟩
    rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
    · have hj : g.symm (f x) < x := by rw [← g.lt_iff_lt, g.apply_symm_apply]; exact hlt
      have hih := ih (g.symm (f x)).1 hj (g.symm (f x)).2
      rw [g.apply_symm_apply] at hih; exact absurd (f.injective hih) (ne_of_lt hj)
    · exact heq
    · have hj : f.symm (g x) < x := by rw [← f.lt_iff_lt, f.apply_symm_apply]; exact hgt
      have hih := ih (f.symm (g x)).1 hj (f.symm (g x)).2
      rw [f.apply_symm_apply] at hih; exact absurd (g.injective hih.symm) (ne_of_lt hj)

private lemma orderIsoOfFin_image_orderEmbedding {ℓ M : ℕ} (emb : Fin ℓ ↪o Fin M)
    (he : (Finset.univ.image emb).card = ℓ) (r : Fin ℓ) :
    ((Finset.univ.image emb).orderIsoOfFin he r).1 = emb r := by
  let e : Finset (Fin M) := Finset.univ.image emb
  let ψ : Fin ℓ ≃o e :=
    { toFun := fun i ↦ ⟨emb i, Finset.mem_image_of_mem emb (Finset.mem_univ i)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun i ↦ emb.injective (Finset.mem_image.mp
        (Finset.mem_image_of_mem emb (Finset.mem_univ i))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
      map_rel_iff' := fun {a b} ↦ emb.le_iff_le }
  exact congrArg (fun iso : Fin ℓ ≃o e ↦ (iso r).1)
    (orderIso_fin_eq (e.orderIsoOfFin he) ψ)

/-! ### 1. Unboundedness When `ℓ` Is Not a Power of `2` -/

section NotPowTwo

/-- If `2 ≤ ℓ` is not a power of `2`, taking `t = 2 ^ padicValNat 2 ℓ` gives `1 ≤ t < ℓ`
with `(ℓ + t - 1).choose t ≡ 1 (mod 2)`. -/
theorem exists_odd_choose_sub_of_not_pow_two {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hpow : ¬ ∃ t : ℕ, ℓ = 2 ^ t) :
    ∃ t : ℕ, 1 ≤ t ∧ t < ℓ ∧ (((ℓ + t - 1).choose t : ℕ) : ZMod 2) = 1 := by
  let v : ℕ := padicValNat 2 ℓ
  let t : ℕ := 2 ^ v
  have ht1 : 1 ≤ t := Nat.one_le_pow v 2 (by omega)
  let u : ℕ := ℓ.divMaxPow 2
  have hu_mul : u * t = ℓ := Nat.divMaxPow_mul_pow_padicValNat 2 ℓ
  have hdvd : t ∣ ℓ := ⟨u, hu_mul.symm.trans (mul_comm _ _)⟩
  have htℓ : t < ℓ := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun h ↦ hpow ⟨v, h.symm⟩)
  have hu_ndvd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by omega) (by omega)
  have hu_mod : u % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h ↦ hu_ndvd (Nat.dvd_of_mod_eq_zero h))
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlucas := Choose.choose_modEq_choose_mul_prod_range_choose (n := ℓ + t - 1) (k := t)
    (p := 2) v
  have hdiv1 : (ℓ + t - 1) / 2 ^ v = u := by
    have heq : ℓ + t - 1 = (t - 1) + t * u := by rw [← hu_mul, mul_comm]; omega
    rw [show (2 ^ v : ℕ) = t by rfl, heq, Nat.add_mul_div_left _ _ ht1,
      Nat.div_eq_of_lt (by omega : t - 1 < t), zero_add]
  have hprod : (∏ i ∈ Finset.range v, ((ℓ + t - 1) / 2 ^ i % 2).choose (t / 2 ^ i % 2)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hdiv_t : t / 2 ^ i = 2 ^ (v - i) := by
      rw [show t = 2 ^ i * 2 ^ (v - i) by dsimp [t]; rw [← pow_add, Nat.add_sub_of_le hi.le],
        Nat.mul_div_cancel_left _ (pow_pos (by omega) i)]
    have h2dvd : 2 ∣ t / 2 ^ i := by rw [hdiv_t]; exact dvd_pow_self 2 (by omega)
    rw [Nat.dvd_iff_mod_eq_zero.mp h2dvd, Nat.choose_zero_right]
  rw [hdiv1, Nat.div_self ht1, Nat.choose_one_right, hprod, Nat.cast_one, mul_one] at hlucas
  have hmod2 : ((ℓ + t - 1).choose t : ZMod 2) = (u : ZMod 2) := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 2).mpr hlucas
  have huZ : (u : ZMod 2) = 1 := by
    rw [← Nat.div_add_mod u 2, hu_mod]
    have h2z : (2 : ZMod 2) = 0 := by
      have h := zmod_two_add_self 1; rwa [one_add_one_eq_two] at h
    push_cast; rw [h2z, zero_mul, zero_add]
  exact ⟨t, ht1, htℓ, by exact_mod_cast hmod2.trans huZ⟩

/-- If `1 ≤ t` and `2 ^ t ∣ m`, then `m.choose t ≡ 0 (mod 2)`. -/
theorem choose_pow_two_dvd_mod_two_eq_zero {m t : ℕ} (ht : 1 ≤ t) (hdvd : 2 ^ t ∣ m) :
    ((m.choose t : ℕ) : ZMod 2) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero]
  · let v : ℕ := padicValNat 2 t
    let u : ℕ := t.divMaxPow 2
    have hu_mul : u * 2 ^ v = t := Nat.divMaxPow_mul_pow_padicValNat 2 t
    have hu_ndvd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by omega) (by omega)
    have hv_lt : v < t := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.le_of_dvd ht ⟨u, hu_mul.symm.trans (mul_comm _ _)⟩) Nat.lt_two_pow_self)
    have hsucc_dvd : 2 ^ (v + 1) ∣ m := (Nat.pow_dvd_pow 2 hv_lt).trans hdvd
    have hmul_eq : m * (m - 1).choose (t - 1) = m.choose t * t := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (t - 1)
      rwa [show m - 1 + 1 = m by omega, show t - 1 + 1 = t by omega] at h
    have hdvd_prod : 2 * 2 ^ v ∣ (m.choose t * u) * 2 ^ v := by
      rw [← pow_succ', mul_assoc, hu_mul, ← hmul_eq]; exact dvd_mul_of_dvd_left hsucc_dvd _
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp
        ((Nat.mul_dvd_mul_iff_right (pow_pos (by omega) v)).mp hdvd_prod) with h2c | h2u
    · exact (ZMod.natCast_eq_zero_iff _ 2).mpr h2c
    · exact absurd h2u hu_ndvd

/-- For `1 ≤ t < ℓ ≤ m`, `ℓ ≤ k`, `2 ^ t ∣ m`, and `((ℓ + t - 1).choose t : ZMod 2) = 1`,
`canonicalStarFamily m t` is a `(villeMask k ℓ)`-ville. -/
theorem isAlphaVille_canonicalStarFamily_of_not_pow_two {m t k ℓ : ℕ} (ht : 1 ≤ t) (htℓ : t < ℓ)
    (hℓm : ℓ ≤ m) (hdvd : 2 ^ t ∣ m) (hodd : (((ℓ + t - 1).choose t : ℕ) : ZMod 2) = 1)
    (hℓk : ℓ ≤ k) :
    IsAlphaVille (villeMask k ℓ) (canonicalStarFamily m t) := by
  rw [isAlphaVille_villeMask_iff_of_le hℓk]
  intro s hs hsSub hscard
  rw [canonicalStarFamily_def] at hsSub
  obtain ⟨S, _, rfl⟩ := exists_subset_image_eq (starSet m t) hsSub
  have hS : S.Nonempty := Finset.image_nonempty.mp hs
  have hScard : S.card = ℓ := by
    rwa [Finset.card_image_of_injective _ (starSet_injective ht (lt_of_lt_of_le htℓ hℓm))] at
      hscard
  have hinf_card : ((S.image (starSet m t)).inf' hs id).card = 0 := by
    rw [show (S.image (starSet m t)).inf' hs id = S.inf' hS (starSet m t) by
      rw [Finset.inf'_image]; rfl, card_inf'_starSet hS hScard, ite_eq_right (by omega)]
  have hsup_eq : (S.image (starSet m t)).sup id = S.sup (starSet m t) := by
    rw [Finset.sup_image]; rfl
  have hcompl_eq : (S.sup (starSet m t))ᶜ = S.inf' hS (fun a ↦ (starSet m t a)ᶜ) := by
    ext X; simp only [Finset.mem_compl, Finset.mem_sup, Finset.mem_inf', not_exists, not_and]
  have hcard_sum : (S.sup (starSet m t)).card +
      (S.inf' hS (fun a ↦ (starSet m t a)ᶜ)).card = m.choose t := by
    rw [← hcompl_eq, Finset.card_add_card_compl, card_sizedSubsets]
  rw [card_inf'_compl_starSet hS hScard] at hcard_sum
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) hcard_sum
  rw [Nat.cast_add, choose_pow_two_dvd_mod_two_eq_zero ht hdvd,
    choose_sub_mod_two_of_pow_two_dvd ht hdvd le_rfl (by omega) hℓm, hodd] at hcast
  have hsup_mod : ((S.sup (starSet m t)).card : ZMod 2) = 1 := by
    rcases zmod_two_eq_zero_or_one ((S.sup (starSet m t)).card : ZMod 2) with h0 | h1
    · rw [h0, zero_add] at hcast; exact absurd hcast (by decide)
    · exact h1
  rw [Nat.cast_add, hinf_card, hsup_eq, Nat.cast_zero, zero_add, hsup_mod]

/-- Lower bound on `villeMax (villeMask k ℓ) (m.choose t)` from `canonicalStarFamily m t`. -/
theorem le_villeMax_canonicalStarFamily_of_not_pow_two {m t k ℓ : ℕ} (ht : 1 ≤ t) (htℓ : t < ℓ)
    (hℓm : ℓ ≤ m) (hdvd : 2 ^ t ∣ m) (hodd : (((ℓ + t - 1).choose t : ℕ) : ZMod 2) = 1)
    (hℓk : ℓ ≤ k) :
    m ≤ villeMax (villeMask k ℓ) (m.choose t) := by
  have htm : t < m := lt_of_lt_of_le htℓ hℓm
  have hle := (isAlphaVille_canonicalStarFamily_of_not_pow_two
    ht htℓ hℓm hdvd hodd hℓk).card_le_villeMax_fintype
  rwa [card_canonicalStarFamily ht htm, card_sizedSubsets] at hle

/-- Explicit `Ω(n^{1/ℓ})` lower bound when `2 ≤ ℓ ≤ k` and `ℓ` is not a power of `2`:
eventually `(n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (villeMax (villeMask k ℓ) n : ℝ)`. -/
theorem eventually_villeMax_rpow_le_of_not_pow_two {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ¬ ∃ t : ℕ, ℓ = 2 ^ t) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (villeMax (villeMask k ℓ) n : ℝ) := by
  obtain ⟨t, ht1, htℓ, hodd⟩ := exists_odd_choose_sub_of_not_pow_two hℓ2 hpow
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hfact_pos : (0 : ℝ) < ((t ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  let C : ℝ := (ℓ : ℝ) + 2 * (2 ^ t : ℝ)
  have hCpos : 0 < C := by positivity
  have hexp_pos : 0 < 1 / (t : ℝ) - 1 / (ℓ : ℝ) := by
    rw [sub_pos, one_div_lt_one_div (Nat.cast_pos.mpr (by omega)) htpos]
    exact_mod_cast htℓ
  have hpow_ge := ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (2 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (C ^ t / ((t ! : ℕ) : ℝ)) + 1),
    hpow_ge] with n hn hpow2
  let x : ℝ := (((t ! : ℕ) : ℝ) * (n : ℝ)) ^ (1 / (t : ℝ))
  have hCt_le : C ^ t ≤ ((t ! : ℕ) : ℝ) * (n : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hfact_pos).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn)))
  have hCx : C ≤ x := by
    have hC_eq : C = (C ^ (t : ℕ)) ^ (1 / (t : ℝ)) := by
      rw [← Real.rpow_natCast C t, ← Real.rpow_mul hCpos.le, mul_one_div_cancel htpos.ne',
        Real.rpow_one]
    rw [hC_eq]
    exact Real.rpow_le_rpow (by positivity) hCt_le (by positivity)
  let q : ℕ := Nat.floor (x / (2 ^ t : ℝ))
  let m : ℕ := 2 ^ t * q
  have hx_sub_lt_m : x - (2 ^ t : ℝ) < (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (x / (2 ^ t : ℝ)))
      (by positivity : (0 : ℝ) < (2 ^ t : ℝ))
    rw [mul_div_cancel₀ x (by positivity)] at hmul
    have hm_real : (m : ℝ) = (2 ^ t : ℝ) * (q : ℝ) := by push_cast [m]; ring
    linarith
  have hm_le_x : (m : ℝ) ≤ x := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ x / (2 ^ t : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ t : ℝ))
    rw [mul_div_cancel₀ x (by positivity)] at h1; simpa [m] using h1
  have hℓm : ℓ ≤ m := Nat.le_of_lt (Nat.cast_lt.mp (show (ℓ : ℝ) < (m : ℝ) by
    have hC_unfold : (ℓ : ℝ) + 2 * (2 ^ t : ℝ) ≤ x := hCx
    linarith [show (0 : ℝ) < (2 ^ t : ℝ) by positivity]))
  have hchoose_le_n : m.choose t ≤ n := by
    have h1 : (m.choose t : ℝ) ≤ (m : ℝ) ^ t / ((t ! : ℕ) : ℝ) := Nat.choose_le_pow_div t m
    have h2 : (m : ℝ) ^ t ≤ x ^ t := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_x t
    have hx_pow : x ^ t = ((t ! : ℕ) : ℝ) * (n : ℝ) := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel htpos.ne', Real.rpow_one]
    exact Nat.cast_le.mp <| h1.trans <| (div_le_div_of_nonneg_right h2 hfact_pos.le).trans_eq
      (by rw [hx_pow, mul_div_cancel_left₀ _ hfact_pos.ne'])
  have hm_le_villeMax : m ≤ villeMax (villeMask k ℓ) n :=
    (le_villeMax_canonicalStarFamily_of_not_pow_two ht1 htℓ hℓm
      (dvd_mul_right _ _) hodd hℓk).trans (villeMax_mono_ground hchoose_le_n _)
  have hhalf_x_le_m : (1 / 2 : ℝ) * x ≤ (m : ℝ) := by
    have hC_unfold : (ℓ : ℝ) + 2 * (2 ^ t : ℝ) ≤ x := hCx
    linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
    have h1 : (0 : ℝ) < C ^ t / ((t ! : ℕ) : ℝ) := by positivity
    exact_mod_cast lt_of_lt_of_le h1 ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn))))
  have hrpow_le : (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (t : ℝ)) := by
    dsimp only [Function.comp_def] at hpow2
    have hmul := mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hnpos.le (1 / (ℓ : ℝ)))
    rw [← Real.rpow_add hnpos, sub_add_cancel] at hmul; linarith
  have hx_ge : (n : ℝ) ^ (1 / (t : ℝ)) ≤ x := by
    dsimp [x]; rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.factorial_pos t)) (by positivity))
  calc (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (t : ℝ)) := hrpow_le
    _ ≤ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_left hx_ge (by norm_num)
    _ ≤ (m : ℝ) := hhalf_x_le_m
    _ ≤ (villeMax (villeMask k ℓ) n : ℝ) := Nat.cast_le.mpr hm_le_villeMax

/-- When `2 ≤ ℓ ≤ k` and `ℓ` is not a power of `2`, the sequence
`n : ℕ+ ↦ villeMax (villeMask k ℓ) n.1` is not bounded above. -/
theorem villeMax_pnat_not_bddAbove_of_not_pow_two {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ¬ ∃ t : ℕ, ℓ = 2 ^ t) :
    ¬ BddAbove (Set.range fun n : ℕ+ ↦ villeMax (villeMask k ℓ) n.1) := by
  rintro ⟨B, hB⟩
  have hev := eventually_villeMax_rpow_le_of_not_pow_two hℓ2 hℓk hpow
  have htend := ((tendsto_rpow_atTop (by positivity : 0 < 1 / (ℓ : ℝ))).comp
    tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop ((B : ℝ) + 1))
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (htend.and (Filter.eventually_ge_atTop 1))).exists
  dsimp only [Function.comp_def] at hn2
  have hle : (villeMax (villeMask k ℓ) n : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (hB ⟨⟨n, hn3⟩, rfl⟩)
  linarith

/-- When `2 ≤ ℓ ≤ k` and `ℓ` is not a power of `2`, `Set.range (villeMax (villeMask k ℓ))`
is not bounded above. -/
theorem villeMax_not_bddAbove_of_not_pow_two {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ¬ ∃ t : ℕ, ℓ = 2 ^ t) :
    ¬ BddAbove (Set.range (villeMax (villeMask k ℓ))) := by
  rintro ⟨B, hB⟩
  exact villeMax_pnat_not_bddAbove_of_not_pow_two hℓ2 hℓk hpow
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨n.1, rfl⟩⟩

end NotPowTwo

/-! ### 2. Inclusion--Exclusion Mod-2 Parity and Venn-Cell Symmetry -/

section VennAndParity

/-- Inclusion--exclusion mod-2 parity identity: for any `X : Fin ℓ → Finset U`,
`|⋃ i, X i| ≡ ∑ J ≠ ∅, |⋂ i ∈ J, X i| (mod 2)`. -/
theorem card_sup_mod_two_eq_sum_inf' {U : Type*} [DecidableEq U] {ℓ : ℕ}
    (X : Fin ℓ → Finset U) :
    ((Finset.univ.sup X).card : ZMod 2) =
      ∑ J : {J : Finset (Fin ℓ) // J.Nonempty}, ((J.1.inf' J.2 X).card : ZMod 2) := by
  have hterm : ∀ J : {J : Finset (Fin ℓ) // J.Nonempty},
      ((J.1.inf' J.2 X).card : ZMod 2) =
        ∑ u ∈ Finset.univ.sup X, if u ∈ J.1.inf' J.2 X then (1 : ZMod 2) else 0 := by
    intro J; obtain ⟨i₀, hi₀⟩ := J.2
    have hsub : J.1.inf' J.2 X ⊆ Finset.univ.sup X :=
      (Finset.inf'_le X hi₀).trans (Finset.le_sup (Finset.mem_univ i₀))
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  let A : Finset (Fin ℓ) := Finset.univ.filter (fun i ↦ u ∈ X i)
  have hA : A.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_sup.mp hu
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem_iff : ∀ J : {J : Finset (Fin ℓ) // J.Nonempty}, (u ∈ J.1.inf' J.2 X) ↔ J.1 ⊆ A :=
    fun J ↦ by simp only [A, Finset.mem_inf', Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hsum_eq : (∑ J : {J : Finset (Fin ℓ) // J.Nonempty},
      if u ∈ J.1.inf' J.2 X then (1 : ZMod 2) else 0) = ((A.powerset.erase ∅).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    refine Finset.card_bij (fun J _ ↦ J.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro J hJ; rw [Finset.mem_filter] at hJ; rw [Finset.mem_erase, Finset.mem_powerset]
      exact ⟨J.2.ne_empty, (hmem_iff J).mp hJ.2⟩
    · intro J hJ; rw [Finset.mem_erase, Finset.mem_powerset] at hJ
      exact ⟨⟨J, Finset.nonempty_iff_ne_empty.mpr hJ.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff ⟨J, _⟩).mpr hJ.2⟩, rfl⟩
  rw [hsum_eq, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset A)),
    Finset.card_powerset]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hA.card_pos.ne'
  rw [hk]
  have h2pow : 2 ^ (k + 1) - 1 + 1 = 2 * 2 ^ k := by
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) h2pow
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
    zero_mul] at hcast
  rcases zmod_two_eq_zero_or_one ((2 ^ (k + 1) - 1 : ℕ) : ZMod 2) with h0 | h1
  · rw [h0, zero_add] at hcast; exact absurd hcast (by decide)
  · exact h1.symm

/-- Venn-diagram cell of `X : Fin ℓ → Finset U` indexed by `T : Finset (Fin ℓ)`: elements of
`Finset.univ.sup X` appearing in `X r` iff `r ∈ T`. -/
def vennCell {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U)
    (T : Finset (Fin ℓ)) : Finset U :=
  (Finset.univ.sup X).filter (fun u ↦ Finset.univ.filter (fun r ↦ u ∈ X r) = T)

/-- Definitional unfolding of `Finset.vennCell`. -/
theorem vennCell_def {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U)
    (T : Finset (Fin ℓ)) :
    vennCell X T =
      (Finset.univ.sup X).filter (fun u ↦ Finset.univ.filter (fun r ↦ u ∈ X r) = T) := rfl

/-- Membership characterization of `Finset.vennCell`. -/
@[simp, grind =]
theorem mem_vennCell {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U)
    (T : Finset (Fin ℓ)) (u : U) :
    u ∈ vennCell X T ↔ u ∈ Finset.univ.sup X ∧ Finset.univ.filter (fun r ↦ u ∈ X r) = T := by
  simp [vennCell]

/-- The empty index set yields an empty Venn cell. -/
@[simp]
theorem vennCell_empty {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U) :
    vennCell X ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_vennCell] at hu
  obtain ⟨r, _, hr⟩ := Finset.mem_sup.mp hu.1
  have hmem : r ∈ Finset.univ.filter (fun r ↦ u ∈ X r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  rw [hu.2] at hmem
  exact Finset.notMem_empty r hmem

/-- For nonempty `T`, `vennCell X T` equals `(⋂ r ∈ T, X r) \ (⋃ r ∉ T, X r)`. -/
theorem vennCell_eq_sdiff {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U)
    {T : Finset (Fin ℓ)} (hT : T.Nonempty) :
    vennCell X T = (T.inf' hT X) \ ((Finset.univ \ T).sup X) := by
  ext u
  simp only [mem_vennCell, Finset.mem_sdiff, Finset.mem_inf', Finset.mem_sup]
  refine ⟨fun ⟨_, heq⟩ ↦ ⟨fun r hr ↦ ?_, ?_⟩, fun ⟨hinf, hnsup⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← heq] at hr
    exact (Finset.mem_filter.mp hr).2
  · rintro ⟨r, ⟨-, hrnT⟩, hXr⟩
    apply hrnT
    rw [← heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hXr⟩
  · obtain ⟨r₀, hr₀⟩ := hT
    exact ⟨r₀, Finset.mem_univ r₀, hinf r₀ hr₀⟩
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hXr ↦ ?_, fun hrT ↦ hinf r hrT⟩
    by_contra hrnT
    exact hnsup ⟨r, ⟨Finset.mem_univ r, hrnT⟩, hXr⟩

/-- Depth-`i` Venn-cell count `x_i = |(⋂_{r < i} X r) \ (⋃_{r ≥ i} X r)|`. -/
def vennDepthCount {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U) (i : ℕ) : ℕ :=
  (vennCell X (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i))).card

/-- Definitional unfolding of `Finset.vennDepthCount`. -/
theorem vennDepthCount_def {U : Type*} [DecidableEq U] {ℓ : ℕ} (X : Fin ℓ → Finset U) (i : ℕ) :
    vennDepthCount X i =
      (vennCell X (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i))).card := rfl

/-- For `1 ≤ i ≤ ℓ`, `vennDepthCount X i` equals `|(⋂ r < i, X r) \ (⋃ r ≥ i, X r)|`. -/
theorem vennDepthCount_eq_card_sdiff {U : Type*} [DecidableEq U] {ℓ i : ℕ}
    (X : Fin ℓ → Finset U) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    vennDepthCount X i =
      (((Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i)).inf'
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩ X) \
        ((Finset.univ.filter (fun r : Fin ℓ ↦ i ≤ r.1)).sup X)).card := by
  have hT : (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  rw [vennDepthCount_def, vennCell_eq_sdiff X hT]
  congr 2
  ext r
  simp [Finset.mem_sdiff, Finset.mem_filter]

private lemma prefix_finset_card (ℓ i : ℕ) (hiℓ : i ≤ ℓ) :
    (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i)).card = i := by
  have hbij : (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < i)).card = (Finset.range i).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro r hr; rw [Finset.mem_filter] at hr; exact Finset.mem_range.mpr hr.2
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk hiℓ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma card_inf'_eq_sum_vennCell {U : Type*} [DecidableEq U] {ℓ : ℕ}
    (X : Fin ℓ → Finset U) {S : Finset (Fin ℓ)} (hS : S.Nonempty) :
    (S.inf' hS X).card =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) ↦ S ⊆ T), (vennCell X T).card := by
  have hbij : S.inf' hS X =
      (Finset.univ.filter (fun T : Finset (Fin ℓ) ↦ S ⊆ T)).biUnion (vennCell X) := by
    ext u; rw [Finset.mem_inf', Finset.mem_biUnion]
    refine ⟨fun h ↦ ?_, fun ⟨T, hT, hu⟩ r hr ↦ ?_⟩
    · refine ⟨Finset.univ.filter (fun r ↦ u ∈ X r), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, h r hr⟩⟩, ?_⟩
      obtain ⟨r₀, hr₀⟩ := hS
      exact (mem_vennCell X _ u).mpr ⟨Finset.mem_sup.mpr ⟨r₀, Finset.mem_univ _, h r₀ hr₀⟩, rfl⟩
    · rw [mem_vennCell] at hu; rw [Finset.mem_filter] at hT
      have hr' : r ∈ Finset.univ.filter (fun r ↦ u ∈ X r) := by rw [hu.2]; exact hT.2 hr
      exact (Finset.mem_filter.mp hr').2
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ.filter (fun T : Finset (Fin ℓ) ↦ S ⊆ T) : Set (Finset (Fin ℓ)))
      (vennCell X) := fun T₁ _ T₂ _ hne ↦ by
    change Disjoint (vennCell X T₁) (vennCell X T₂); rw [Finset.disjoint_left]
    intro u hu₁ hu₂; rw [mem_vennCell] at hu₁ hu₂; exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hbij, Finset.card_biUnion hdisj]

private lemma card_sup_eq_sum_vennCell {U : Type*} [DecidableEq U] {ℓ : ℕ}
    (X : Fin ℓ → Finset U) :
    (Finset.univ.sup X).card =
      ∑ T : {T : Finset (Fin ℓ) // T.Nonempty}, (vennCell X T.1).card := by
  have hbij : Finset.univ.sup X =
      (Finset.univ : Finset {T : Finset (Fin ℓ) // T.Nonempty}).biUnion
        (fun T ↦ vennCell X T.1) := by
    ext u; rw [Finset.mem_biUnion]
    refine ⟨fun hu ↦ ?_, fun ⟨T, _, hu⟩ ↦ (mem_vennCell X T.1 u).mp hu |>.1⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_sup.mp hu
    let T₀ : Finset (Fin ℓ) := Finset.univ.filter (fun r ↦ u ∈ X r)
    exact ⟨⟨T₀, r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩, Finset.mem_univ _,
      (mem_vennCell X T₀ u).mpr ⟨hu, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset {T : Finset (Fin ℓ) // T.Nonempty}) :
        Set {T : Finset (Fin ℓ) // T.Nonempty}) (fun T ↦ vennCell X T.1) := fun T₁ _ T₂ _ hne ↦ by
    change Disjoint (vennCell X T₁.1) (vennCell X T₂.1); rw [Finset.disjoint_left]
    intro u hu₁ hu₂; rw [mem_vennCell] at hu₁ hu₂; exact hne (Subtype.ext (hu₁.2.symm.trans hu₂.2))
  rw [hbij, Finset.card_biUnion hdisj]

/-- Venn-cell symmetry lemma: if all `s`-wise intersections of `X` have parities depending only
on `s`, then `|(vennCell X T)| ≡ vennDepthCount X T.card (mod 2)` for every nonempty `T`. -/
theorem card_vennCell_mod_two_eq_vennDepthCount {U : Type*} [DecidableEq U] {ℓ : ℕ}
    (X : Fin ℓ → Finset U)
    (hsymm : ∀ (S₁ S₂ : Finset (Fin ℓ)) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty),
      S₁.card = S₂.card → ((S₁.inf' hS₁ X).card : ZMod 2) = ((S₂.inf' hS₂ X).card : ZMod 2))
    {T : Finset (Fin ℓ)} (hT : T.Nonempty) :
    ((vennCell X T).card : ZMod 2) = (vennDepthCount X T.card : ZMod 2) := by
  suffices hmain : ∀ d : ℕ, ∀ T : Finset (Fin ℓ), (hT : T.Nonempty) → ℓ - T.card = d →
      ((vennCell X T).card : ZMod 2) = (vennDepthCount X T.card : ZMod 2) from
    hmain (ℓ - T.card) T hT rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T hT hd
    have hT_pos : 1 ≤ T.card := hT.card_pos
    have hT_le : T.card ≤ ℓ := by simpa using Finset.card_le_univ T
    let P : Finset (Fin ℓ) := Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < T.card)
    have hP : P.Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
    have hPcard : P.card = T.card := prefix_finset_card ℓ T.card hT_le
    have hinf_eq : ((T.inf' hT X).card : ZMod 2) = ((P.inf' hP X).card : ZMod 2) :=
      hsymm T P hT hP hPcard.symm
    have expand_sup : ∀ (A : Finset (Fin ℓ)) (hA : A.Nonempty), A.card = T.card →
        ((A.inf' hA X).card : ZMod 2) = ((vennCell X A).card : ZMod 2) +
          ∑ k ∈ Finset.Ioc T.card ℓ,
            ((ℓ - T.card).choose (k - T.card) : ZMod 2) * (vennDepthCount X k : ZMod 2) := by
      intro A hA hAcard
      rw [card_inf'_eq_sum_vennCell X hA, Nat.cast_sum]
      have hA_mem : A ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) ↦ A ⊆ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.Subset.rfl⟩
      rw [← Finset.add_sum_erase _ _ hA_mem]; congr 1
      let rest := (Finset.univ.filter (fun S : Finset (Fin ℓ) ↦ A ⊆ S)).erase A
      have hmaps : ∀ S ∈ rest, S.card ∈ Finset.Ioc T.card ℓ := fun S hS ↦ by
        rw [Finset.mem_erase, Finset.mem_filter] at hS
        have hlt : A.card < S.card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.2.2, hS.1.symm⟩)
        exact Finset.mem_Ioc.mpr ⟨by omega, by simpa using Finset.card_le_univ S⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ioc] at hk
      have hih : ∀ S ∈ rest.filter (fun S ↦ S.card = k),
          ((vennCell X S).card : ZMod 2) = (vennDepthCount X k : ZMod 2) := fun S hS ↦ by
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter] at hS
        simpa [hS.2] using ih (ℓ - S.card) (by omega) S (hA.mono hS.1.2.2) rfl
      rw [Finset.sum_congr rfl hih, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_comm]
      have hcard_eq : (rest.filter (fun S ↦ S.card = k)).card =
          ((Finset.univ : Finset (Fin ℓ)).powersetCard k |>.filter (A ⊆ ·)).card := by
        congr 1; ext S
        simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        refine ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ ⟨hc, hsub⟩, fun ⟨hc, hsub⟩ ↦ ⟨⟨?_, hsub⟩, hc⟩⟩
        intro hEq; rw [hEq, hAcard] at hc; omega
      rw [hcard_eq, Finset.card_filter_powersetCard_subset A Finset.univ k (Finset.subset_univ A)
        (by omega), Finset.card_univ, Fintype.card_fin, hAcard]
    rw [expand_sup T hT rfl, expand_sup P hP hPcard] at hinf_eq
    simpa [vennDepthCount_def, P] using add_right_cancel hinf_eq

/-- Under intersection-parity symmetry, `|⋃ i, X i| ≡ ∑ s = 1..ℓ, choose ℓ s * x_s (mod 2)`. -/
theorem card_sup_mod_two_eq_sum_choose_vennDepthCount {U : Type*} [DecidableEq U] {ℓ : ℕ}
    (X : Fin ℓ → Finset U)
    (hsymm : ∀ (S₁ S₂ : Finset (Fin ℓ)) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty),
      S₁.card = S₂.card → ((S₁.inf' hS₁ X).card : ZMod 2) = ((S₂.inf' hS₂ X).card : ZMod 2)) :
    ((Finset.univ.sup X).card : ZMod 2) =
      ∑ s ∈ Finset.Icc 1 ℓ, (ℓ.choose s : ZMod 2) * (vennDepthCount X s : ZMod 2) := by
  rw [card_sup_eq_sum_vennCell X, Nat.cast_sum]
  have hmaps : ∀ T : {T : Finset (Fin ℓ) // T.Nonempty},
      T ∈ (Finset.univ : Finset {T : Finset (Fin ℓ) // T.Nonempty}) →
        T.1.card ∈ Finset.Icc 1 ℓ := fun T _ ↦
    Finset.mem_Icc.mpr ⟨T.2.card_pos, by simpa using Finset.card_le_univ T.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hcongr : ∀ T ∈ (Finset.univ : Finset {T : Finset (Fin ℓ) // T.Nonempty}).filter
      (fun T ↦ T.1.card = s),
      ((vennCell X T.1).card : ZMod 2) = (vennDepthCount X s : ZMod 2) := fun T hT ↦ by
    rw [Finset.mem_filter] at hT; simpa [hT.2] using
      card_vennCell_mod_two_eq_vennDepthCount X hsymm T.2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset {T : Finset (Fin ℓ) // T.Nonempty}).filter
      (fun T ↦ T.1.card = s)).card = ℓ.choose s := by
    have hpc : ℓ.choose s = ((Finset.univ : Finset (Fin ℓ)).powersetCard s).card := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    rw [hpc]
    refine Finset.card_bij (fun T _ ↦ T.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro T hT; rw [Finset.mem_filter] at hT
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT.2⟩
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      exact ⟨⟨S, Finset.card_pos.mp (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
  rw [hcard]

/-- If `ℓ = 2 ^ t` (`2 ≤ ℓ`) and all `s`-wise intersections of `X : Fin ℓ → Finset U` have parities
depending only on `s`, then `|⋂ i, X i| + |⋃ i, X i| ≡ 0 (mod 2)`. -/
theorem card_inf'_add_card_sup_mod_two_eq_zero_of_symm {U : Type*} [DecidableEq U]
    {ℓ t : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓpow : ℓ = 2 ^ t) (X : Fin ℓ → Finset U)
    (hsymm : ∀ (J₁ J₂ : Finset (Fin ℓ)) (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty),
      J₁.card = J₂.card → ((J₁.inf' hJ₁ X).card : ZMod 2) = ((J₂.inf' hJ₂ X).card : ZMod 2)) :
    (((Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) X).card +
      (Finset.univ.sup X).card : ℕ) : ZMod 2) = 0 := by
  have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hsup : ((Finset.univ.sup X).card : ZMod 2) =
      ((Finset.univ.inf' huniv_ne X).card : ZMod 2) := by
    rw [card_sup_mod_two_eq_sum_choose_vennDepthCount X hsymm]
    rw [← Finset.insert_right_Ico (by omega : 1 ≤ ℓ),
      Finset.sum_insert (by simp)]
    have hrest : ∑ s ∈ Finset.Ico 1 ℓ,
        (ℓ.choose s : ZMod 2) * (vennDepthCount X s : ZMod 2) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      have hdvd : 2 ∣ ℓ.choose s := by
        rw [hℓpow]
        exact Nat.Prime.dvd_choose_pow Nat.prime_two (by omega)
          (by rw [← hℓpow]; exact hs.2.ne)
      rw [(ZMod.natCast_eq_zero_iff _ 2).mpr hdvd, zero_mul]
    rw [hrest, add_zero, Nat.choose_self, Nat.cast_one, one_mul, vennDepthCount_def]
    have huniv : Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < ℓ) = Finset.univ := by
      ext r; simp
    rw [huniv, vennCell_eq_sdiff X huniv_ne]
    simp
  rw [Nat.cast_add, hsup, zmod_two_add_self]

end VennAndParity

/-! ### 3. Order-Preserving Filler Embedding and Hypergraph Ramsey Bound -/

section RamseyBound

/-- Explicit order-preserving filler embedding `Fin ℓ ↪o Fin (10 * ℓ ^ 2)` placing `(r + 1) * ℓ`
at the `r`-th element of `I` (`0 ≤ r < s`) and filling the remaining `ℓ - s` indices inside
`[0, ℓ)` and `(r * ℓ, (r + 1) * ℓ)`. -/
def fillerEmb {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ)) (hs : I.card = s)
    (hsℓ : s ≤ ℓ) : Fin ℓ ↪o Fin (10 * ℓ ^ 2) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨if j ∈ I then ((I.filter (· < j)).card + 1) * ℓ
        else (I.filter (· < j)).card * ℓ + j.1, by
      have hr_le : (I.filter (· < j)).card ≤ s := hs ▸ Finset.card_filter_le _ _
      have hsq : (ℓ + 1) * ℓ < 10 * ℓ ^ 2 := by nlinarith
      split_ifs with hj
      · have h1 := Nat.mul_le_mul_right ℓ (Nat.add_le_add_right hr_le 1)
        have h2 := Nat.mul_le_mul_right ℓ (Nat.add_le_add_right hsℓ 1)
        omega
      · have h1 := Nat.mul_le_mul_right ℓ hr_le
        have h2 := Nat.mul_le_mul_right ℓ hsℓ
        have hjlt : j.1 < ℓ := j.2
        nlinarith⟩)
    (fun j₁ j₂ hlt ↦ by
      have hsub : I.filter (· < j₁) ⊆ I.filter (· < j₂) := fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
      have hr_le : (I.filter (· < j₁)).card ≤ (I.filter (· < j₂)).card :=
        Finset.card_le_card hsub
      have hr_lt_of_mem : j₁ ∈ I →
          (I.filter (· < j₁)).card + 1 ≤ (I.filter (· < j₂)).card := fun hj₁ ↦ by
        have hssub : insert j₁ (I.filter (· < j₁)) ⊆ I.filter (· < j₂) :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hj₁, hlt⟩, hsub⟩
        have hnmem : j₁ ∉ I.filter (· < j₁) := fun h ↦ lt_irrefl j₁ (Finset.mem_filter.mp h).2
        rw [← Finset.card_insert_of_notMem hnmem]; exact Finset.card_le_card hssub
      change (if j₁ ∈ I then ((I.filter (· < j₁)).card + 1) * ℓ
          else (I.filter (· < j₁)).card * ℓ + j₁.1) <
        (if j₂ ∈ I then ((I.filter (· < j₂)).card + 1) * ℓ
          else (I.filter (· < j₂)).card * ℓ + j₂.1)
      by_cases h1 : j₁ ∈ I <;> by_cases h2 : j₂ ∈ I <;> simp only [h1, h2, ↓reduceIte]
      · have := hr_lt_of_mem h1; nlinarith [j₁.2, j₂.2]
      · have := hr_lt_of_mem h1
        have : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
        nlinarith [j₁.2, j₂.2]
      · have : j₁.1 < ℓ := j₁.2; nlinarith
      · have : j₁.1 < j₂.1 := hlt; nlinarith [j₁.2, j₂.2])

/-- Definitional unfolding of `Finset.fillerEmb`. -/
theorem fillerEmb_def {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ)) (hs : I.card = s)
    (hsℓ : s ≤ ℓ) (j : Fin ℓ) :
    (fillerEmb hℓ I hs hsℓ j).1 =
      if j ∈ I then ((I.filter (· < j)).card + 1) * ℓ
      else (I.filter (· < j)).card * ℓ + j.1 := rfl

/-- Coordinate evaluation of `Finset.fillerEmb`. -/
@[simp, grind =]
theorem fillerEmb_apply {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ)) (hs : I.card = s)
    (hsℓ : s ≤ ℓ) (j : Fin ℓ) :
    (fillerEmb hℓ I hs hsℓ j).1 =
      if j ∈ I then ((I.filter (· < j)).card + 1) * ℓ
      else (I.filter (· < j)).card * ℓ + j.1 := rfl

/-- `fillerEmb` sends the `r`-th element `(I.orderIsoOfFin hs r).1` of `I` to `(r.1 + 1) * ℓ`. -/
theorem fillerEmb_orderIsoOfFin {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ)) (hs : I.card = s)
    (hsℓ : s ≤ ℓ) (r : Fin s) :
    (fillerEmb hℓ I hs hsℓ (I.orderIsoOfFin hs r).1).1 = (r.1 + 1) * ℓ := by
  let e : Fin s ≃o I := I.orderIsoOfFin hs
  have hcard : (I.filter (· < (e r).1)).card = r.1 := by
    rw [← Finset.card_range r.1]
    refine Finset.card_bij (fun x hx ↦ (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).1) ?_
      (fun a ha b hb h ↦ congrArg (fun y : I ↦ y.1) (e.symm.injective (Fin.ext h))) ?_
    · intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_range]
      exact show e.symm ⟨x, hx.1⟩ < r from by
        rw [← e.lt_iff_lt, e.apply_symm_apply]; exact hx.2
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨(e ⟨k, hk.trans r.2⟩).1, Finset.mem_filter.mpr ⟨(e ⟨k, hk.trans r.2⟩).2,
        e.strictMono (show (⟨k, hk.trans r.2⟩ : Fin s) < r from hk)⟩, by simp⟩
  rw [fillerEmb_apply, ite_eq_left (e r).2, hcard]

/-- The image of `I` under `fillerEmb` depends only on `s = I.card`. -/
theorem fillerEmb_image_eq {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ)) (hs : I.card = s)
    (hsℓ : s ≤ ℓ) :
    I.image (fillerEmb hℓ I hs hsℓ) =
      (Finset.univ : Finset (Fin s)).image
        (fun r : Fin s ↦ ⟨(r.1 + 1) * ℓ, by nlinarith [r.2]⟩) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hjI, hjx⟩ ↦ ?_, fun ⟨r, hr⟩ ↦
    ⟨(I.orderIsoOfFin hs r).1, (I.orderIsoOfFin hs r).2,
      Fin.ext (by rw [fillerEmb_orderIsoOfFin, ← hr])⟩⟩
  let r : Fin s := (I.orderIsoOfFin hs).symm ⟨j, hjI⟩
  refine ⟨r, Fin.ext ?_⟩
  have heq := fillerEmb_orderIsoOfFin hℓ I hs hsℓ r
  rw [show ((I.orderIsoOfFin hs r).1) = j by simp [r]] at heq
  rw [← hjx, heq]

/-- Outside `I`, indices before the first element of `I` land inside `[0, ℓ)`. -/
theorem fillerEmb_lt_of_notMem_zero {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ))
    (hs : I.card = s) (hsℓ : s ≤ ℓ) {j : Fin ℓ} (hj : j ∉ I)
    (hr : (I.filter (· < j)).card = 0) :
    (fillerEmb hℓ I hs hsℓ j).1 < ℓ := by
  rw [fillerEmb_apply, ite_eq_right hj, hr, zero_mul, zero_add]; exact j.2

/-- Outside `I`, indices after `r ≥ 1` elements of `I` land inside `(r * ℓ, (r + 1) * ℓ)`. -/
theorem fillerEmb_mem_Ioo_of_notMem {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (I : Finset (Fin ℓ))
    (hs : I.card = s) (hsℓ : s ≤ ℓ) {j : Fin ℓ} (hj : j ∉ I)
    (hr : 1 ≤ (I.filter (· < j)).card) :
    let r : ℕ := (I.filter (· < j)).card
    r * ℓ < (fillerEmb hℓ I hs hsℓ j).1 ∧ (fillerEmb hℓ I hs hsℓ j).1 < (r + 1) * ℓ := by
  intro r; rw [fillerEmb_apply, ite_eq_right hj]
  have hr_le_j : r ≤ j.1 := (Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans_eq
    (prefix_finset_card ℓ j.1 j.2.le)
  have hjlt : j.1 < ℓ := j.2
  exact ⟨Nat.lt_add_of_pos_right (lt_of_lt_of_le hr hr_le_j), by nlinarith⟩

/-- Any `(villeMask k ℓ)`-ville `ℱ` on `Fin n` (with `2 ≤ ℓ ≤ k` and `ℓ = 2 ^ t`) satisfies
`ℱ.card < M` whenever `Fin M` satisfies the `ℓ`-uniform hypergraph Ramsey property for
color palette `{J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2` and target `fun _ ↦ 10 * ℓ ^ 2`. -/
theorem card_lt_of_isAlphaVille_of_isHypergraphRamsey {k ℓ M n : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ∃ t : ℕ, ℓ = 2 ^ t)
    (hR : Finset.IsHypergraphRamsey ℓ (Fin M)
      (fun _ : ({J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2) ↦ 10 * ℓ ^ 2))
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsAlphaVille (villeMask k ℓ) ℱ) :
    ℱ.card < M := by
  classical
  by_contra! hle
  obtain ⟨t, ht⟩ := hpow
  let enum : Fin ℱ.card ≃ ℱ := (Fintype.equivFinOfCardEq (by simp)).symm
  let F : Fin M → Finset (Fin n) := fun i ↦ (enum (Fin.castLE hle i)).1
  have hFinj : Function.Injective F :=
    Subtype.coe_injective.comp (enum.injective.comp (Fin.castLE_injective hle))
  have hFmem : ∀ i, F i ∈ ℱ := fun i ↦ (enum (Fin.castLE hle i)).2
  let c : {e : Finset (Fin M) // e.card = ℓ} →
      ({J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2) :=
    fun e J ↦ (((J.1.inf' J.2 (fun r ↦ F (e.1.orderIsoOfFin e.2 r).1)).card : ℕ) : ZMod 2)
  obtain ⟨τ, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hR c
  let g : Fin (10 * ℓ ^ 2) ≃o S := S.orderIsoOfFin hScard
  let G : Fin (10 * ℓ ^ 2) ↪o Fin M :=
    { toFun := fun i ↦ (g i).1
      inj' := fun a b hab ↦ g.injective (Subtype.ext hab)
      map_rel_iff' := fun {a b} ↦ g.le_iff_le }
  have hGmem : ∀ i, G i ∈ S := fun i ↦ (g i).2
  have hτ_symm : ∀ (I₁ I₂ : Finset (Fin ℓ)) (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty),
      I₁.card = I₂.card → τ ⟨I₁, hI₁⟩ = τ ⟨I₂, hI₂⟩ := by
    intro I₁ I₂ hI₁ hI₂ hcard
    let s : ℕ := I₁.card
    have hs1 : 1 ≤ s := hI₁.card_pos
    have hsℓ : s ≤ ℓ := by simpa [s] using Finset.card_le_univ I₁
    have hτ_eq : ∀ (I : Finset (Fin ℓ)) (hI : I.Nonempty) (hs : I.card = s),
        τ ⟨I, hI⟩ = (((Finset.univ : Finset (Fin s)).inf' ⟨⟨0, hs1⟩, Finset.mem_univ _⟩
          (fun r : Fin s ↦ F (G ⟨(r.1 + 1) * ℓ, by nlinarith [r.2]⟩))).card : ZMod 2) := by
      intro I hI hsI
      let emb : Fin ℓ ↪o Fin M := (fillerEmb hℓ2 I hsI hsℓ).trans G
      let eI : Finset (Fin M) := Finset.univ.image emb
      have heIcard : eI.card = ℓ := by
        rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
      have hc_eq : c ⟨eI, heIcard⟩ = τ := Finset.isUniformMono_iff.mp hSmono eI heIcard
        (fun x hx ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hGmem _)
      have hτI := congrFun hc_eq ⟨I, hI⟩
      dsimp only [c] at hτI
      have hord : ∀ r : Fin ℓ, (eI.orderIsoOfFin heIcard r).1 = emb r :=
        orderIsoOfFin_image_orderEmbedding emb heIcard
      simp_rw [hord] at hτI
      have hinf_eq : I.inf' hI (fun r ↦ F (emb r)) =
          (I.image (fillerEmb hℓ2 I hsI hsℓ)).inf' (Finset.image_nonempty.mpr hI)
            (fun x ↦ F (G x)) := by rw [Finset.inf'_image]; rfl
      have hcongr : (I.image (fillerEmb hℓ2 I hsI hsℓ)).inf'
          (Finset.image_nonempty.mpr hI) (fun x ↦ F (G x)) =
          ((Finset.univ : Finset (Fin s)).image
            (fun r : Fin s ↦ ⟨(r.1 + 1) * ℓ, by nlinarith [r.2]⟩)).inf'
            (Finset.image_nonempty.mpr ⟨⟨0, hs1⟩, Finset.mem_univ _⟩) (fun x ↦ F (G x)) :=
        Finset.inf'_congr (Finset.image_nonempty.mpr hI)
          (fillerEmb_image_eq hℓ2 I hsI hsℓ) (fun _ _ ↦ rfl)
      rw [← hτI, hinf_eq, hcongr, Finset.inf'_image]; rfl
    exact (hτ_eq I₁ hI₁ rfl).trans (hτ_eq I₂ hI₂ hcard.symm).symm
  let incEmb : Fin ℓ ↪o Fin (10 * ℓ ^ 2) :=
    OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1, by nlinarith [r.2]⟩) (fun _ _ h ↦ h)
  let emb₀ : Fin ℓ ↪o Fin M := incEmb.trans G
  let e₀ : Finset (Fin M) := Finset.univ.image emb₀
  have he₀card : e₀.card = ℓ := by
    rw [Finset.card_image_of_injective _ emb₀.injective, Finset.card_univ, Fintype.card_fin]
  have hc₀ : c ⟨e₀, he₀card⟩ = τ := Finset.isUniformMono_iff.mp hSmono e₀ he₀card
    (fun x hx ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hGmem _)
  let X : Fin ℓ → Finset (Fin n) := fun r ↦ F (emb₀ r)
  have hXsymm : ∀ (J₁ J₂ : Finset (Fin ℓ)) (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty),
      J₁.card = J₂.card → ((J₁.inf' hJ₁ X).card : ZMod 2) = ((J₂.inf' hJ₂ X).card : ZMod 2) := by
    intro J₁ J₂ hJ₁ hJ₂ hcard
    have h1 := congrFun hc₀ ⟨J₁, hJ₁⟩
    have h2 := congrFun hc₀ ⟨J₂, hJ₂⟩
    dsimp only [c] at h1 h2
    have hord : ∀ r : Fin ℓ, (e₀.orderIsoOfFin he₀card r).1 = emb₀ r :=
      orderIsoOfFin_image_orderEmbedding emb₀ he₀card
    simp_rw [hord] at h1 h2
    exact h1.trans ((hτ_symm J₁ J₂ hJ₁ hJ₂ hcard).trans h2.symm)
  have hzero := card_inf'_add_card_sup_mod_two_eq_zero_of_symm hℓ2 ht X hXsymm
  have hXinj : Function.Injective X := hFinj.comp emb₀.injective
  let sX : Finset (Finset (Fin n)) := Finset.univ.image X
  have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hsXcard : sX.card = ℓ := by
    dsimp only [sX]; rw [Finset.card_image_of_injective _ hXinj, Finset.card_univ, Fintype.card_fin]
  have hone := (isAlphaVille_villeMask_iff_of_le hℓk).mp hℱ sX (huniv_ne.image X)
    (fun A hA ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA; exact hFmem _) hsXcard
  have hinf_eq : sX.inf' (huniv_ne.image X) id = Finset.univ.inf' huniv_ne X := by
    dsimp only [sX]; rw [Finset.inf'_image]; rfl
  have hsup_eq : sX.sup id = Finset.univ.sup X := by
    dsimp only [sX]; rw [Finset.sup_image]; rfl
  rw [hinf_eq, hsup_eq, hzero] at hone
  exact absurd hone (by decide)

/-- Every `(villeMask k ℓ)`-ville `ℱ` on `Fin n` (with `2 ≤ ℓ ≤ k` and `ℓ = 2 ^ t`) has
cardinality strictly less than `hypergraphRamsey ℓ (fun _ ↦ 10 * ℓ ^ 2)`. -/
theorem card_lt_hypergraphRamsey_of_isAlphaVille {k ℓ n : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ∃ t : ℕ, ℓ = 2 ^ t) {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAlphaVille (villeMask k ℓ) ℱ) :
    ℱ.card < Finset.hypergraphRamsey ℓ
      (fun _ : ({J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2) ↦ 10 * ℓ ^ 2) :=
  card_lt_of_isAlphaVille_of_isHypergraphRamsey hℓ2 hℓk hpow
    (Finset.isHypergraphRamsey_hypergraphRamsey ℓ _) hℱ

/-- Explicit Ramsey upper bound on `villeMax (villeMask k ℓ) n` when `ℓ` is a power of `2`
(`2 ≤ ℓ ≤ k`). -/
theorem villeMax_le_of_pow_two {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ∃ t : ℕ, ℓ = 2 ^ t) (n : ℕ) :
    villeMax (villeMask k ℓ) n ≤
      Finset.hypergraphRamsey ℓ
        (fun _ : ({J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2) ↦ 10 * ℓ ^ 2) :=
  villeMax_le_iff.mpr fun _ hℱ ↦
    (card_lt_hypergraphRamsey_of_isAlphaVille hℓ2 hℓk hpow hℱ).le

/-- When `2 ≤ ℓ ≤ k` and `ℓ` is a power of `2`, `Set.range (villeMax (villeMask k ℓ))` is
bounded above. -/
theorem villeMax_bddAbove_of_pow_two {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ∃ t : ℕ, ℓ = 2 ^ t) :
    BddAbove (Set.range (villeMax (villeMask k ℓ))) := by
  obtain ⟨M, hM⟩ := Finset.exists_isHypergraphRamsey ℓ
    (fun _ : ({J : Finset (Fin ℓ) // J.Nonempty} → ZMod 2) ↦ 10 * ℓ ^ 2)
  refine ⟨M, by
    rintro _ ⟨n, rfl⟩
    exact villeMax_le_iff.mpr fun _ hℱ ↦
      (card_lt_of_isAlphaVille_of_isHypergraphRamsey hℓ2 hℓk hpow hM hℱ).le⟩

end RamseyBound

/-! ### 4. Boundedness Dichotomy (`\label{thm:ville}`) -/

section Dichotomy

/-- Boundedness dichotomy (`\label{thm:ville}` over `ℕ`): for `2 ≤ ℓ ≤ k`,
`Set.range (villeMax (villeMask k ℓ))` is bounded above if and only if `ℓ` is a power of `2`. -/
theorem villeMax_bddAbove_iff {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) :
    BddAbove (Set.range (villeMax (villeMask k ℓ))) ↔ ∃ t : ℕ, ℓ = 2 ^ t :=
  ⟨fun hbdd ↦ by_contra fun hnot ↦ villeMax_not_bddAbove_of_not_pow_two hℓ2 hℓk hnot hbdd,
    villeMax_bddAbove_of_pow_two hℓ2 hℓk⟩

/-- Boundedness dichotomy (`\label{thm:ville}` over `ℕ+`): for `2 ≤ ℓ ≤ k`,
`Set.range (fun n : ℕ+ ↦ villeMax (villeMask k ℓ) n.1)` is bounded above if and only if `ℓ` is
a power of `2`. -/
theorem villeMax_pnat_bddAbove_iff {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) :
    BddAbove (Set.range fun n : ℕ+ ↦ villeMax (villeMask k ℓ) n.1) ↔ ∃ t : ℕ, ℓ = 2 ^ t :=
  ⟨fun hbdd ↦ by_contra fun hnot ↦ villeMax_pnat_not_bddAbove_of_not_pow_two hℓ2 hℓk hnot hbdd,
    fun hpow ↦ let ⟨M, hM⟩ := villeMax_bddAbove_of_pow_two hℓ2 hℓk hpow
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨n.1, rfl⟩⟩⟩

end Dichotomy

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Elementary tight upper bound for the smallest power-of-`2` bounded case `ℓ = 2`: for `2 ≤ k`,
every `(villeMask k 2)`-ville has cardinality at most `2` (since `|A ∩ B| + |A ∪ B| = |A| + |B|`
forces distinct members to have opposite cardinalities mod `2`). -/
theorem villeMax_villeMask_two_le_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    villeMax (villeMask k 2) n ≤ 2 := by
  rw [villeMax_le_iff]; intro ℱ hℱ
  have hinj : Function.Injective (fun A : ℱ ↦ (A.1.card : ZMod 2)) := fun A B hAB ↦ by
    by_contra hne
    have hne' : A.1 ≠ B.1 := fun h ↦ hne (Subtype.ext h)
    have hpair := (isAlphaVille_villeMask_iff_of_le hk).mp hℱ {A.1, B.1}
      (Finset.insert_nonempty _ _)
      (Finset.insert_subset_iff.mpr ⟨A.2, Finset.singleton_subset_iff.mpr B.2⟩)
      (Finset.card_pair hne')
    have hinf : ({A.1, B.1} : Finset (Finset (Fin n))).inf' (Finset.insert_nonempty _ _) id =
        A.1 ∩ B.1 := by
      rw [Finset.inf'_insert (Finset.singleton_nonempty _), Finset.inf'_singleton]; rfl
    have hsup : ({A.1, B.1} : Finset (Finset (Fin n))).sup id = A.1 ∪ B.1 := by
      rw [Finset.sup_insert, Finset.sup_singleton]; rfl
    rw [hinf, hsup, Finset.card_inter_add_card_union, Nat.cast_add] at hpair
    change (A.1.card : ZMod 2) + (B.1.card : ZMod 2) = 1 at hpair
    change (A.1.card : ZMod 2) = (B.1.card : ZMod 2) at hAB
    rw [hAB, zmod_two_add_self] at hpair; exact absurd hpair (by decide)
  simpa [ZMod.card] using Fintype.card_le_of_injective _ hinj

/-- Exact value for `ℓ = 2` and `1 ≤ n`: `villeMax (villeMask k 2) n = 2` whenever `2 ≤ k` and
`1 ≤ n`, witnessed by `{∅, {0}}`. -/
theorem villeMax_villeMask_two_eq_two {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    villeMax (villeMask k 2) n = 2 := by
  apply le_antisymm (villeMax_villeMask_two_le_two hk n)
  let x₀ : Fin n := ⟨0, hn⟩
  let ℱ : Finset (Finset (Fin n)) := {∅, {x₀}}
  have hne : (∅ : Finset (Fin n)) ≠ {x₀} := fun h ↦
    Finset.notMem_empty x₀ (h ▸ Finset.mem_singleton_self x₀)
  have hℱ : IsAlphaVille (villeMask k 2) ℱ := by
    rw [isAlphaVille_villeMask_iff_of_le hk]; intro s hs hsSub hscard
    obtain rfl : s = ℱ := Finset.eq_of_subset_of_card_le hsSub
      (by rw [Finset.card_pair hne, hscard])
    have hinf : ℱ.inf' hs id = ∅ := by
      dsimp only [ℱ]; rw [Finset.inf'_insert (Finset.singleton_nonempty _),
        Finset.inf'_singleton]; exact Finset.empty_inter _
    have hsup : ℱ.sup id = {⟨0, hn⟩} := by
      dsimp only [ℱ]; rw [Finset.sup_insert, Finset.sup_singleton]; exact Finset.empty_union _
    rw [hinf, hsup, Finset.card_empty, Finset.card_singleton]; decide
  have hle := hℱ.card_le_villeMax; rwa [Finset.card_pair hne] at hle

/-- Non-vacuity witness for the unbounded case `ℓ = 3`: `canonicalStarFamily 6 1` is a
`(villeMask 3 3)`-ville of cardinality `6` on `6` elements, yielding
`6 ≤ villeMax (villeMask 3 3) 6`. -/
theorem isAlphaVille_canonicalStarFamily_three :
    IsAlphaVille (villeMask 3 3) (canonicalStarFamily 6 1) ∧
      (canonicalStarFamily 6 1).card = 6 ∧ 6 ≤ villeMax (villeMask 3 3) 6 :=
  ⟨isAlphaVille_canonicalStarFamily_of_not_pow_two (m := 6) (t := 1) (k := 3) (ℓ := 3)
      (by omega) (by omega) (by omega) ⟨3, rfl⟩ (by decide) (by omega),
    card_canonicalStarFamily (m := 6) (t := 1) (by omega) (by omega),
    by simpa [show (6 : ℕ).choose 1 = 6 by decide] using
      le_villeMax_canonicalStarFamily_of_not_pow_two (m := 6) (t := 1) (k := 3) (ℓ := 3)
        (by omega) (by omega) (by omega) ⟨3, rfl⟩ (by decide) (by omega)⟩

end Witnesses

end Papers.arxiv_2606_11139
