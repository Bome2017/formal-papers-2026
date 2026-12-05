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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_11139.Basic
public import Papers.arxiv_2606_11139.CanonicalVectors

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Papers.arxiv_2606_11139.ClassicalTowns

/-!
# Canonical Star Families and Asymptotic Lower Bounds for α-Towns

This module formalizes Section 3 (`\label{sec:lower}`) of Dong, Ouyang, and Wei
(`odd_even_town.tex`), establishing the canonical star
and complement-star realizations for canonical vectors and the general asymptotic lower
bounds for `Papers.arxiv_2606_11139.townMax`:

1. **Canonical star families (`SizedSubsets`, `starSet`,
   `canonicalStarFamily`, `canonicalComplStarFamily`)**: the star family
   $\mathcal{F}_{2t}(m)$ and complement-star family $\mathcal{F}_{2t+1}(m)$ on the
   $\binom{m}{t}$ subsets of `Fin m` of size `t`, with injectivity, exact cardinality,
   and exact `j`-wise intersection cardinalities (`Papers.arxiv_2606_11139.card_inf'_starSet`,
   `Papers.arxiv_2606_11139.card_inf'_compl_starSet`).
2. **2-adic binomial congruence and canonical realizations (`padicValNat_factorial_lt`,
   `choose_sub_mod_two_of_pow_two_dvd`)**: proving that whenever $2^t \mid m$
   and $1 \le t$, $\mathcal{F}_{2t}(m)$ is a `canonicalVec (2 * t - 1)`-town
   (`Papers.arxiv_2606_11139.isAlphaTown_canonicalStarFamily`) and $\mathcal{F}_{2t+1}(m)$ is a
   `canonicalVec (2 * t)`-town (`isAlphaTown_canonicalComplStarFamily`), together
   with the level-`0` all-ones bound `Papers.arxiv_2606_11139.le_townMax_canonicalVec_zero`.
3. **Asymptotic lower bounds (`Papers.arxiv_2606_11139.eventually_canonicalVec_lower_bound`,
   `townMax_lower_bound_grade_one`, `townMax_lower_bound_grade_two`,
   `Papers.arxiv_2606_11139.townMax_lower_bound`)**: combining the canonical constructions with the
   Partition--Sum Lemma (`inf'_townMax_le_townMax_sum`) to obtain sharp lower
   bounds for all positive-level vectors $\alpha \in \mathbb{F}_2^k$.
4. **Non-vacuity and sharpness witnesses**: concrete realizations and counterexamples
   demonstrating the necessity of $2^t \mid m$.

## Main declarations

- `Papers.arxiv_2606_11139.SizedSubsets`, `Papers.arxiv_2606_11139.card_sizedSubsets`.
- `starSet`, `starSet_def`, `mem_starSet`, `starSet_injective`,
  `Papers.arxiv_2606_11139.compl_starSet_injective`.
- `Papers.arxiv_2606_11139.canonicalStarFamily`, `Papers.arxiv_2606_11139.canonicalStarFamily_def`,
  `mem_canonicalStarFamily`, `card_canonicalStarFamily`.
- `canonicalComplStarFamily`, `canonicalComplStarFamily_def`,
  `mem_canonicalComplStarFamily`, `card_canonicalComplStarFamily`.
- `Papers.arxiv_2606_11139.card_inf'_starSet`, `Papers.arxiv_2606_11139.card_inf'_compl_starSet`.
- `padicValNat_factorial_lt`, `choose_sub_mod_two_of_pow_two_dvd`,
  `Papers.arxiv_2606_11139.choose_sub_self_mod_two_eq_canonicalVec`,
  `Papers.arxiv_2606_11139.choose_sub_sub_mod_two_eq_canonicalVec`.
- `isAlphaTown_canonicalStarFamily`, `isAlphaTown_canonicalComplStarFamily`,
  `le_townMax_canonicalStarFamily`, `le_townMax_canonicalComplStarFamily`,
  `Papers.arxiv_2606_11139.le_townMax_canonicalVec_zero`.
- `eventually_canonicalVec_lower_bound`, `townMax_lower_bound_grade_one`,
  `townMax_lower_bound_grade_two`, `townMax_lower_bound`.
- Witnesses: `Papers.arxiv_2606_11139.isAlphaTown_canonicalStarFamily_four_two`,
  `Papers.arxiv_2606_11139.not_isAlphaTown_canonicalStarFamily_five_two`,
  `Papers.arxiv_2606_11139.not_isAlphaTown_canonicalComplStarFamily_three_one`,
  `Papers.arxiv_2606_11139.townMax_lower_bound_grade_two_witness`.

## Source correspondence

From `odd_even_town.tex` (`lines 441–521`):

- Section 3 (`\label{sec:lower}`, `lines 458–470`): `SizedSubsets`, `starSet`,
  `canonicalStarFamily`, `canonicalComplStarFamily`, `card_inf'_starSet`,
  `card_inf'_compl_starSet`, `le_townMax_canonicalVec_zero`.
- Realization proposition (`\label{prop:realization}`, `lines 472–492`):
  `padicValNat_factorial_lt`, `choose_sub_mod_two_of_pow_two_dvd`,
  `isAlphaTown_canonicalStarFamily`, `isAlphaTown_canonicalComplStarFamily`,
  `le_townMax_canonicalStarFamily`, `le_townMax_canonicalComplStarFamily`.
- Lower-bound theorem (`\label{thm:main_lower}`, `lines 445–453` and `494–521`):
  `eventually_canonicalVec_lower_bound`, `townMax_lower_bound_grade_one`,
  `townMax_lower_bound_grade_two`, `townMax_lower_bound`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma exists_subset_image_eq {α β : Type*} [DecidableEq β] (f : α → β)
    {s : Finset α} {t : Finset β} (ht : t ⊆ s.image f) :
    ∃ u ⊆ s, u.image f = t := by
  classical
  refine ⟨s.filter (fun a ↦ f a ∈ t), Finset.filter_subset _ _, ?_⟩
  ext b; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb)
  exact ⟨a, ⟨ha, hb⟩, rfl⟩

/-! ### 1. Canonical Star Families on `t`-Subsets of `Fin m` -/

section CanonicalStarFamilies

/-- The ground type of `t`-element subsets of `Fin m`. -/
abbrev SizedSubsets (m t : ℕ) : Type :=
  {X : Finset (Fin m) // X.card = t}

/-- The cardinality of `SizedSubsets m t` is `m.choose t`. -/
theorem card_sizedSubsets (m t : ℕ) : Fintype.card (SizedSubsets m t) = m.choose t := by
  let e : SizedSubsets m t ≃ ((Finset.univ : Finset (Fin m)).powersetCard t) :=
    Equiv.subtypeEquivRight fun X ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The star `A^{(t)}_s` of all `t`-element subsets of `Fin m` containing `s : Fin m`. -/
def starSet (m t : ℕ) (s : Fin m) : Finset {X : Finset (Fin m) // X.card = t} :=
  Finset.univ.filter fun X ↦ s ∈ X.1

/-- Definitional unfolding of `Finset.starSet`. -/
theorem starSet_def (m t : ℕ) (s : Fin m) :
    starSet m t s = Finset.univ.filter fun X : {X : Finset (Fin m) // X.card = t} ↦ s ∈ X.1 :=
  rfl

/-- Membership characterization of `Finset.starSet`. -/
@[simp, grind =]
theorem mem_starSet (m t : ℕ) (s : Fin m) (X : {X : Finset (Fin m) // X.card = t}) :
    X ∈ starSet m t s ↔ s ∈ X.1 := by
  simp [starSet]

/-- The canonical star family `\mathcal{F}_{2t}(m)` of all stars `starSet m t s`. -/
def canonicalStarFamily (m t : ℕ) : Finset (Finset {X : Finset (Fin m) // X.card = t}) :=
  Finset.univ.image (starSet m t)

/-- Definitional unfolding of `Finset.canonicalStarFamily`. -/
theorem canonicalStarFamily_def (m t : ℕ) :
    canonicalStarFamily m t = Finset.univ.image (starSet m t) := rfl

/-- Membership characterization of `Finset.canonicalStarFamily`. -/
@[simp, grind =]
theorem mem_canonicalStarFamily (m t : ℕ) (A : Finset {X : Finset (Fin m) // X.card = t}) :
    A ∈ canonicalStarFamily m t ↔ ∃ s : Fin m, starSet m t s = A := by
  simp [canonicalStarFamily]

/-- The canonical complement-star family `\mathcal{F}_{2t+1}(m)` of complements
`(starSet m t s)ᶜ`. -/
def canonicalComplStarFamily (m t : ℕ) :
    Finset (Finset {X : Finset (Fin m) // X.card = t}) :=
  Finset.univ.image (fun s ↦ (starSet m t s)ᶜ)

/-- Definitional unfolding of `Finset.canonicalComplStarFamily`. -/
theorem canonicalComplStarFamily_def (m t : ℕ) :
    canonicalComplStarFamily m t = Finset.univ.image (fun s ↦ (starSet m t s)ᶜ) := rfl

/-- Membership characterization of `Finset.canonicalComplStarFamily`. -/
@[simp, grind =]
theorem mem_canonicalComplStarFamily (m t : ℕ)
    (A : Finset {X : Finset (Fin m) // X.card = t}) :
    A ∈ canonicalComplStarFamily m t ↔ ∃ s : Fin m, (starSet m t s)ᶜ = A := by
  simp [canonicalComplStarFamily]

/-- For `1 ≤ t` and `t < m`, distinct elements `s : Fin m` induce distinct stars `starSet m t s`. -/
theorem starSet_injective {m t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    Function.Injective (starSet m t) := by
  intro s₁ s₂ hEq; by_contra hne
  let U : Finset (Fin m) := (Finset.univ.erase s₁).erase s₂
  have hs₁U : s₁ ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hs₂U : s₂ ∉ U := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hUcard : U.card = m - 2 := by
    have hs₂mem : s₂ ∈ (Finset.univ : Finset (Fin m)).erase s₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ s₂⟩
    rw [Finset.card_erase_of_mem hs₂mem, Finset.card_erase_of_mem (Finset.mem_univ s₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : t - 1 ≤ U.card)
  let X : SizedSubsets m t := ⟨insert s₁ T, by
    rw [Finset.card_insert_of_notMem (fun h ↦ hs₁U (hTsub h)), hTcard]; omega⟩
  have h1 : X ∈ starSet m t s₁ := (mem_starSet m t s₁ X).mpr (Finset.mem_insert_self s₁ T)
  have h2 : X ∉ starSet m t s₂ := by
    rw [mem_starSet]; intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hT
    · exact hne rfl
    · exact hs₂U (hTsub hT)
  exact h2 (hEq ▸ h1)

/-- For `1 ≤ t` and `t < m`, the complement-star map `s ↦ (starSet m t s)ᶜ` is injective. -/
theorem compl_starSet_injective {m t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    Function.Injective (fun s ↦ (starSet m t s)ᶜ) :=
  compl_injective.comp (starSet_injective ht htm)

/-- For `1 ≤ t` and `t < m`, `canonicalStarFamily m t` has cardinality `m`. -/
theorem card_canonicalStarFamily {m t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    (canonicalStarFamily m t).card = m := by
  rw [canonicalStarFamily, Finset.card_image_of_injective _ (starSet_injective ht htm),
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ t` and `t < m`, `canonicalComplStarFamily m t` has cardinality `m`. -/
theorem card_canonicalComplStarFamily {m t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    (canonicalComplStarFamily m t).card = m := by
  rw [canonicalComplStarFamily, Finset.card_image_of_injective _ (compl_starSet_injective ht htm),
    Finset.card_univ, Fintype.card_fin]

private lemma mem_inf'_starSet_iff {m t : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    (X : SizedSubsets m t) : X ∈ S.inf' hS (starSet m t) ↔ S ⊆ X.1 := by
  simp only [Finset.mem_inf', mem_starSet, Finset.subset_iff]

/-- Exact `j`-wise intersection cardinality in `canonicalStarFamily m t`: for `S` nonempty of
cardinality `j`, the intersection of `starSet m t s` over `s ∈ S` has cardinality
`(m - j).choose (t - j)` when `j ≤ t` and `0` otherwise. -/
theorem card_inf'_starSet {m t j : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    (hScard : S.card = j) :
    (S.inf' hS (starSet m t)).card = if j ≤ t then (m - j).choose (t - j) else 0 := by
  by_cases hjt : j ≤ t
  · rw [ite_eq_left hjt]
    have hbij : (S.inf' hS (starSet m t)).card =
        (((Finset.univ : Finset (Fin m)).powersetCard t).filter (S ⊆ ·)).card := by
      refine Finset.card_bij (fun X _ ↦ X.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro X hX; rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ X.1, X.2⟩, (mem_inf'_starSet_iff hS X).mp hX⟩
      · intro X hX; rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
        exact ⟨⟨X, hX.1.2⟩, (mem_inf'_starSet_iff hS ⟨X, hX.1.2⟩).mpr hX.2, rfl⟩
    rw [hbij, Finset.card_filter_powersetCard_subset S Finset.univ t (Finset.subset_univ S)
      (hScard ▸ hjt), Finset.card_univ, Fintype.card_fin, hScard]
  · rw [ite_eq_right hjt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun X hX ↦ hjt (by
      rw [← hScard, ← X.2]; exact Finset.card_le_card ((mem_inf'_starSet_iff hS X).mp hX))

/-- Exact `j`-wise intersection cardinality in `canonicalComplStarFamily m t`: for `S` nonempty
of cardinality `j`, the intersection of `(starSet m t s)ᶜ` over `s ∈ S` has cardinality
`(m - j).choose t`. -/
theorem card_inf'_compl_starSet {m t j : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty)
    (hScard : S.card = j) :
    (S.inf' hS (fun s ↦ (starSet m t s)ᶜ)).card = (m - j).choose t := by
  have hmem : ∀ X : SizedSubsets m t,
      X ∈ S.inf' hS (fun s ↦ (starSet m t s)ᶜ) ↔ X.1 ⊆ Sᶜ := by
    intro X; simp only [Finset.mem_inf', Finset.mem_compl, mem_starSet, Finset.subset_iff]
    exact ⟨fun h x hx hxS ↦ h x hxS hx, fun h s hs hXs ↦ h hXs hs⟩
  have hbij : (S.inf' hS (fun s ↦ (starSet m t s)ᶜ)).card = ((Sᶜ).powersetCard t).card := by
    refine Finset.card_bij (fun X _ ↦ X.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro X hX; rw [Finset.mem_powersetCard]; exact ⟨(hmem X).mp hX, X.2⟩
    · intro X hX; rw [Finset.mem_powersetCard] at hX
      exact ⟨⟨X, hX.2⟩, (hmem ⟨X, hX.2⟩).mpr hX.1, rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hScard]

end CanonicalStarFamilies

/-! ### 2. 2-adic Binomial Congruence and Canonical Realizations (`\label{prop:realization}`) -/

section Realization

/-- For every `t ≥ 1`, the 2-adic valuation of `t!` is strictly less than `t`. -/
theorem padicValNat_factorial_lt {t : ℕ} (ht : 1 ≤ t) : padicValNat 2 (t !) < t := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_factorial_lt_of_ne_zero 2 (by omega)

private lemma int_cast_descFactorial (n r : ℕ) :
    ((n.descFactorial r : ℕ) : ℤ) = ∏ i ∈ Finset.range r, ((n : ℤ) - (i : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases h : n < r
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt h), Nat.cast_zero,
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_lt h)) (sub_self _)]
    · rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih,
        Nat.cast_sub (not_lt.mp h), mul_comm]

private lemma choose_mul_factorial_int_eq_prod_sub (a r : ℕ) :
    ((a.choose r : ℤ) * (r ! : ℤ)) = ∏ i ∈ Finset.range r, ((a : ℤ) - (i : ℤ)) := by
  rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
    int_cast_descFactorial]

private lemma neg_one_pow_mul_choose_mul_factorial_int (j r : ℕ) (hj1 : 1 ≤ j) :
    (-1 : ℤ) ^ r * ((j + r - 1).choose r : ℤ) * (r ! : ℤ) =
      ∏ i ∈ Finset.range r, (-(j : ℤ) - (i : ℤ)) := by
  rw [mul_assoc, choose_mul_factorial_int_eq_prod_sub]
  have href : (∏ i ∈ Finset.range r, (((j + r - 1 : ℕ) : ℤ) - (i : ℤ))) =
      ∏ i ∈ Finset.range r, ((j : ℤ) + (i : ℤ)) := by
    rw [← Finset.prod_range_reflect (fun i ↦ (((j + r - 1 : ℕ) : ℤ) - (i : ℤ))) r]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; omega
  have hneg : (-1 : ℤ) ^ r = ∏ _i ∈ Finset.range r, (-1 : ℤ) := by simp
  rw [href, hneg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- 2-adic binomial congruence: if `1 ≤ t`, `2 ^ t ∣ m`, `r ≤ t`, and `1 ≤ j ≤ m`, then
`(m - j).choose r ≡ (j + r - 1).choose r (mod 2)`. -/
theorem choose_sub_mod_two_of_pow_two_dvd {m t j r : ℕ} (ht : 1 ≤ t) (hdvd : 2 ^ t ∣ m)
    (hr : r ≤ t) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ((m - j).choose r : ZMod 2) = ((j + r - 1).choose r : ZMod 2) := by
  let v : ℕ := padicValNat 2 (r !)
  have hv_lt : v < t := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hv0 : v = 0 := by dsimp [v]; rw [Nat.padicValNat_def, multiplicity_one_right]
      omega
    · exact lt_of_lt_of_le (padicValNat_factorial_lt hrpos) hr
  let N : ℕ := 2 ^ (v + 1)
  have hmZ : (m : ZMod N) = 0 :=
    (ZMod.natCast_eq_zero_iff m N).mpr ((Nat.pow_dvd_pow 2 hv_lt).trans hdvd)
  have hLHS : ((m - j).choose r : ZMod N) * (r ! : ZMod N) =
      ∏ i ∈ Finset.range r, (-(j : ZMod N) - (i : ZMod N)) := by
    have hprod := congrArg (Int.cast : ℤ → ZMod N) (choose_mul_factorial_int_eq_prod_sub (m - j) r)
    push_cast at hprod; rwa [Nat.cast_sub hjm, hmZ, zero_sub] at hprod
  have hRHS : (-1 : ZMod N) ^ r * ((j + r - 1).choose r : ZMod N) * (r ! : ZMod N) =
      ∏ i ∈ Finset.range r, (-(j : ZMod N) - (i : ZMod N)) := by
    have hprod := congrArg (Int.cast : ℤ → ZMod N)
      (neg_one_pow_mul_choose_mul_factorial_int j r hj1)
    push_cast at hprod; exact hprod
  let Δ : ℤ := ((m - j).choose r : ℤ) - (-1 : ℤ) ^ r * ((j + r - 1).choose r : ℤ)
  have hdvdN : (N : ℤ) ∣ Δ * (r ! : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp <| by
    dsimp [Δ]; push_cast; rw [sub_mul, hLHS, ← hRHS, mul_assoc, sub_self]
  let u : ℕ := (r !).divMaxPow 2
  rw [show (N : ℤ) = 2 * ((2 ^ v : ℕ) : ℤ) by dsimp [N]; push_cast [pow_succ']; ring,
    show (r ! : ℤ) = (u : ℤ) * ((2 ^ v : ℕ) : ℤ) by
      exact_mod_cast (Nat.divMaxPow_mul_pow_padicValNat 2 (r !)).symm, ← mul_assoc] at hdvdN
  have hmod2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    ((Int.mul_dvd_mul_iff_right (by positivity)).mp hdvdN)
  have hu1 : (u : ZMod 2) = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hcases (u : ZMod 2) with hu0 | hu1
    · exact absurd ((ZMod.natCast_eq_zero_iff u 2).mp hu0)
        (Nat.not_dvd_divMaxPow (by omega) (Nat.factorial_ne_zero r))
    · exact hu1
  dsimp [Δ] at hmod2; push_cast at hmod2
  rwa [hu1, mul_one, ZMod.neg_eq_self_mod_two, one_pow, one_mul, sub_eq_zero] at hmod2

/-- Specialization of `choose_sub_mod_two_of_pow_two_dvd` to `r = t`, matching
`canonicalVec (2 * t) (j - 1)`. -/
theorem choose_sub_self_mod_two_eq_canonicalVec {m t j : ℕ} (ht : 1 ≤ t) (hdvd : 2 ^ t ∣ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ((m - j).choose t : ZMod 2) = canonicalVec (2 * t) (j - 1) := by
  rw [choose_sub_mod_two_of_pow_two_dvd ht hdvd le_rfl hj1 hjm, canonicalVec_two_mul]
  rw [show j + t - 1 = t + (j - 1) by omega,
    show (t + (j - 1)).choose t = (t + (j - 1)).choose ((t + (j - 1)) - (j - 1)) by
      rw [show t + (j - 1) - (j - 1) = t by omega],
    Nat.choose_symm (by omega)]

/-- Specialization of `choose_sub_mod_two_of_pow_two_dvd` to `r = t - j` (for `j ≤ t`),
matching `canonicalVec (2 * t - 1) (j - 1)`. -/
theorem choose_sub_sub_mod_two_eq_canonicalVec {m t j : ℕ} (ht : 1 ≤ t) (hdvd : 2 ^ t ∣ m)
    (hj1 : 1 ≤ j) (hjt : j ≤ t) (hjm : j ≤ m) :
    ((m - j).choose (t - j) : ZMod 2) = canonicalVec (2 * t - 1) (j - 1) := by
  rw [choose_sub_mod_two_of_pow_two_dvd ht hdvd (Nat.sub_le t j) hj1 hjm,
    show 2 * t - 1 = 2 * (t - 1) + 1 by omega, canonicalVec_two_mul_add_one]
  rw [show j + (t - j) - 1 = t - 1 by omega,
    show (t - 1).choose (t - j) = (t - 1).choose ((t - 1) - (j - 1)) by
      rw [show t - 1 - (j - 1) = t - j by omega],
    Nat.choose_symm (by omega)]

/-- Proposition (`\label{prop:realization}`, odd-index star part): for `1 ≤ t`, `1 ≤ m`, and
`2 ^ t ∣ m`, `canonicalStarFamily m t` is a `truncVec k (canonicalVec (2 * t - 1))`-town. -/
theorem isAlphaTown_canonicalStarFamily {m t k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hdvd : 2 ^ t ∣ m) :
    IsAlphaTown (truncVec k (canonicalVec (2 * t - 1))) (canonicalStarFamily m t) := by
  have htm : t < m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hm hdvd)
  rw [isAlphaTown_iff]; intro i s hs hsSub hscard
  obtain ⟨S, _, rfl⟩ := exists_subset_image_eq (starSet m t) hsSub
  have hS : S.Nonempty := Finset.image_nonempty.mp hs
  have hScard : S.card = i.1 + 1 := by
    rwa [Finset.card_image_of_injective _ (starSet_injective ht htm)] at hscard
  have hS_le_m : i.1 + 1 ≤ m := by rw [← hScard]; simpa using Finset.card_le_univ S
  rw [show (S.image (starSet m t)).inf' hs id = S.inf' hS (starSet m t) by
    rw [Finset.inf'_image]; rfl, card_inf'_starSet hS hScard, truncVec_apply]
  split_ifs with hle
  · simpa using choose_sub_sub_mod_two_eq_canonicalVec ht hdvd (by omega) hle hS_le_m
  · rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, canonicalVec_two_mul_add_one,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Proposition (`\label{prop:realization}`, even-index complement-star part): for `1 ≤ t`,
`1 ≤ m`, and `2 ^ t ∣ m`, `canonicalComplStarFamily m t` is a
`truncVec k (canonicalVec (2 * t))`-town. -/
theorem isAlphaTown_canonicalComplStarFamily {m t k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hdvd : 2 ^ t ∣ m) :
    IsAlphaTown (truncVec k (canonicalVec (2 * t))) (canonicalComplStarFamily m t) := by
  have htm : t < m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hm hdvd)
  rw [isAlphaTown_iff]; intro i s hs hsSub hscard
  obtain ⟨S, _, rfl⟩ := exists_subset_image_eq (fun a ↦ (starSet m t a)ᶜ) hsSub
  have hS : S.Nonempty := Finset.image_nonempty.mp hs
  have hScard : S.card = i.1 + 1 := by
    rwa [Finset.card_image_of_injective _ (compl_starSet_injective ht htm)] at hscard
  have hS_le_m : i.1 + 1 ≤ m := by rw [← hScard]; simpa using Finset.card_le_univ S
  rw [show (S.image (fun a ↦ (starSet m t a)ᶜ)).inf' hs id =
    S.inf' hS (fun a ↦ (starSet m t a)ᶜ) by rw [Finset.inf'_image]; rfl,
    card_inf'_compl_starSet hS hScard, truncVec_apply]
  simpa using choose_sub_self_mod_two_eq_canonicalVec ht hdvd (by omega) hS_le_m

/-- Lower bound on `townMax (truncVec k (canonicalVec (2 * t - 1))) (m.choose t)` from
`canonicalStarFamily m t`. -/
theorem le_townMax_canonicalStarFamily {m t k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hdvd : 2 ^ t ∣ m) :
    m ≤ townMax (truncVec k (canonicalVec (2 * t - 1))) (m.choose t) := by
  have htm : t < m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hm hdvd)
  have hle := (isAlphaTown_canonicalStarFamily (k := k) ht hm hdvd).card_le_townMax_fintype
  rwa [card_canonicalStarFamily ht htm, card_sizedSubsets] at hle

/-- Lower bound on `townMax (truncVec k (canonicalVec (2 * t))) (m.choose t)` from
`canonicalComplStarFamily m t`. -/
theorem le_townMax_canonicalComplStarFamily {m t k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hdvd : 2 ^ t ∣ m) :
    m ≤ townMax (truncVec k (canonicalVec (2 * t))) (m.choose t) := by
  have htm : t < m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hm hdvd)
  have hle := (isAlphaTown_canonicalComplStarFamily (k := k) ht hm hdvd).card_le_townMax_fintype
  rwa [card_canonicalComplStarFamily ht htm, card_sizedSubsets] at hle

/-- Level-`0` canonical realization bound: for `1 ≤ n`,
`2 ^ ((n - 1) / 2) ≤ townMax (truncVec k (canonicalVec 0)) n`. -/
theorem le_townMax_canonicalVec_zero {k n : ℕ} (hn : 1 ≤ n) :
    2 ^ ((n - 1) / 2) ≤ townMax (truncVec k (canonicalVec 0)) n := by
  rw [show truncVec k (canonicalVec 0) = fun _ : Fin k ↦ (1 : ZMod 2) by ext i; simp,
    ← card_allOnesFamily hn]
  exact (isAlphaTown_one_allOnesFamily k hn).card_le_townMax

end Realization

/-! ### 3. Asymptotic Lower Bounds (`\label{thm:main_lower}`) -/

section LowerBounds

private lemma eventually_le_townMax_of_one_le_eps {k : ℕ} (α : Fin k → ZMod 2)
    {ε c e : ℝ} (hε : 1 ≤ ε) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * c * (n : ℝ) ^ e ≤ (townMax α n : ℝ) := by
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hnn : 0 ≤ c * (n : ℝ) ^ e := mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) e)
  rw [mul_assoc]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn).trans (Nat.cast_nonneg _)

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma tendsto_natFloor_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Nat.floor (c * (n : ℝ))) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  refine ⟨Nat.ceil ((b : ℝ) / c), fun n hn ↦ Nat.le_floor ?_⟩
  simpa [mul_comm] using (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))

private lemma mul_floor_div_le (r : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (n : ℕ) :
    (r : ℝ) * ((if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ)) : ℕ) : ℝ) ≤
      δ * (n : ℝ) := by
  split_ifs with hr0
  · rw [hr0, Nat.cast_zero, zero_mul]; exact mul_nonneg hδ0 (Nat.cast_nonneg n)
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have h1 := mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity : 0 ≤ (δ / (r : ℝ)) * (n : ℝ))) hrpos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hrpos.ne'] at h1

private lemma mul_floor_div_le_nat (r : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    r * (if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ))) ≤ n := by
  exact_mod_cast ((mul_floor_div_le r hδ0 n).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg n) hδ1.le))

/-- Asymptotic lower bound for a single positive-index canonical vector `canonicalVec i`
(`1 ≤ i`). -/
theorem eventually_canonicalVec_lower_bound {k i : ℕ} (hi : 1 ≤ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (((((i + 1) / 2)! : ℕ) : ℝ) ^ (1 / (((i + 1) / 2 : ℕ) : ℝ))) *
          (n : ℝ) ^ (1 / (((i + 1) / 2 : ℕ) : ℝ)) ≤
        (townMax (truncVec k (canonicalVec i)) n : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · exact eventually_le_townMax_of_one_le_eps _ hε1 (by positivity)
  · have hεlt : ε < 1 := lt_of_not_ge hε1
    let t : ℕ := (i + 1) / 2
    have ht : 1 ≤ t := by dsimp [t]; omega
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hfact_pos : (0 : ℝ) < ((t ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    let C : ℝ := (2 ^ t : ℝ) / ε
    have hCpos : 0 < C := div_pos (by positivity) hε
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (C ^ t / ((t ! : ℕ) : ℝ)) + 1)]
      with n hn
    let x : ℝ := (((t ! : ℕ) : ℝ) * (n : ℝ)) ^ (1 / (t : ℝ))
    have hCt_le : C ^ t ≤ ((t ! : ℕ) : ℝ) * (n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ hfact_pos).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn)))
    have hCx : C ≤ x := by
      have hC_eq : C = (C ^ (t : ℕ)) ^ (1 / (t : ℝ)) := by
        rw [← Real.rpow_natCast C t, ← Real.rpow_mul hCpos.le, mul_one_div_cancel htpos.ne',
          Real.rpow_one]
      rw [hC_eq]; exact Real.rpow_le_rpow (by positivity) hCt_le (by positivity)
    have hpow2_lt_x : (2 ^ t : ℝ) < x := lt_of_lt_of_le (by
      dsimp [C]; rw [lt_div_iff₀ hε]; nlinarith [show (0 : ℝ) < 2 ^ t by positivity]) hCx
    let q : ℕ := Nat.floor (x / (2 ^ t : ℝ))
    have hq_ge : 1 ≤ q := Nat.le_floor (by
      rw [Nat.cast_one]; exact (one_le_div (by positivity)).mpr hpow2_lt_x.le)
    let m : ℕ := 2 ^ t * q
    have hm_le_x : (m : ℝ) ≤ x := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ x / (2 ^ t : ℝ)))
        (by positivity : (0 : ℝ) ≤ (2 ^ t : ℝ))
      rw [mul_div_cancel₀ x (by positivity)] at h1; simpa [m] using h1
    have hchoose_le_n : m.choose t ≤ n := by
      have h1 : (m.choose t : ℝ) ≤ (m : ℝ) ^ t / ((t ! : ℕ) : ℝ) := Nat.choose_le_pow_div t m
      have h2 : (m : ℝ) ^ t ≤ x ^ t := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_x t
      have hx_pow : x ^ t = ((t ! : ℕ) : ℝ) * (n : ℝ) := by
        dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel htpos.ne', Real.rpow_one]
      exact Nat.cast_le.mp <| h1.trans <| (div_le_div_of_nonneg_right h2 hfact_pos.le).trans_eq
        (by rw [hx_pow, mul_div_cancel_left₀ _ hfact_pos.ne'])
    have hm_le_townMax : m ≤ townMax (truncVec k (canonicalVec i)) n := by
      have hbase : m ≤ townMax (truncVec k (canonicalVec i)) (m.choose t) := by
        rcases show i = 2 * t - 1 ∨ i = 2 * t by dsimp [t]; omega with hi_eq | hi_eq
        · rw [hi_eq]; exact le_townMax_canonicalStarFamily ht
            (Nat.mul_pos (by positivity) hq_ge) (dvd_mul_right _ _)
        · rw [hi_eq]; exact le_townMax_canonicalComplStarFamily ht
            (Nat.mul_pos (by positivity) hq_ge) (dvd_mul_right _ _)
      exact hbase.trans (townMax_mono_ground hchoose_le_n _)
    have hx_sub_lt_m : x - (2 ^ t : ℝ) < (m : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (x / (2 ^ t : ℝ)))
        (by positivity : (0 : ℝ) < (2 ^ t : ℝ))
      rw [mul_div_cancel₀ x (by positivity)] at hmul
      have hm_real : (m : ℝ) = (2 ^ t : ℝ) * (q : ℝ) := by push_cast [m]; ring
      linarith
    have hpow2_le_eps_x : (2 ^ t : ℝ) ≤ ε * x := by
      have hmul := mul_le_mul_of_nonneg_left hCx hε.le
      dsimp [C] at hmul; rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    have hx_split : x = (((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) :=
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hm_real_le : (m : ℝ) ≤ (townMax (truncVec k (canonicalVec i)) n : ℝ) :=
      Nat.cast_le.mpr hm_le_townMax
    change (1 - ε) * (((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
      (townMax (truncVec k (canonicalVec i)) n : ℝ)
    rw [mul_assoc, ← hx_split]; linarith

private lemma eventually_canonicalVec_budget_lower_bound {k i t d : ℕ} (hi : 1 ≤ i)
    (hit : (i + 1) / 2 = t) (hd : 1 ≤ d) (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let δ : ℝ := (1 - (1 - ε / 2) ^ t) / 2
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
        (townMax (truncVec k (canonicalVec i))
          ((n - r * (if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ)))) / d) : ℝ) := by
  intro δ
  have ht : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbase_pos : 0 < 1 - ε / 2 := by linarith
  let δ' : ℝ := 1 - (1 - ε / 2) ^ t
  have hδ'_pos : 0 < δ' := sub_pos.mpr (pow_lt_one₀ hbase_pos.le (by linarith) (by omega))
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_δ' : δ < δ' := by dsimp [δ, δ']; linarith
  have hδ_lt1 : δ < 1 := hδ_lt_δ'.trans (by dsimp [δ']; linarith [pow_pos hbase_pos t])
  let y : ℕ → ℕ := fun n ↦ if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ))
  let x : ℕ → ℕ := fun n ↦ (n - r * y n) / d
  have hxtend : Filter.Tendsto x Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B
    refine ⟨Nat.ceil (((d : ℝ) * (B : ℝ) + (d : ℝ)) / (1 - δ)), fun n hn ↦ ?_⟩
    have hB_le : (d : ℝ) * (B : ℝ) + (d : ℝ) ≤ (1 - δ) * (n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hδ_lt1)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    have hsub : (1 - δ) * (n : ℝ) ≤ ((n - r * y n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (mul_floor_div_le_nat r hδ_pos.le hδ_lt1 n), Nat.cast_mul]
      linarith [mul_floor_div_le r hδ_pos.le n]
    exact (Nat.le_div_iff_mul_le hd).mpr (by
      rw [mul_comm]; exact_mod_cast (by linarith : (d : ℝ) * B ≤ ((n - r * y n : ℕ) : ℝ)))
  have hev := hxtend.eventually (eventually_canonicalVec_lower_bound (k := k) hi (ε := ε / 2)
    (by linarith))
  filter_upwards [hev, Filter.eventually_ge_atTop (Nat.ceil ((d : ℝ) / (δ' - δ)))] with n hxn hnδ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hge : (((1 - ε / 2) ^ t : ℝ) / (d : ℝ)) * (n : ℝ) ≤ (x n : ℝ) := by
    have hd_le : (d : ℝ) ≤ (δ' - δ) * (n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hδ_lt_δ')).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hnδ))
    have hnat : n - r * y n ≤ d * x n + d := by
      linarith [show n - r * y n < d * (x n + 1) from Nat.lt_mul_div_succ _ hd]
    have hsub : (1 - δ) * (n : ℝ) ≤ ((n - r * y n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (mul_floor_div_le_nat r hδ_pos.le hδ_lt1 n), Nat.cast_mul]
      linarith [mul_floor_div_le r hδ_pos.le n]
    have h2x : ((n - r * y n : ℕ) : ℝ) ≤ (d : ℝ) * (x n : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    rw [show ((1 - ε / 2) ^ t : ℝ) = 1 - δ' by dsimp [δ']; ring, div_mul_eq_mul_div]
    exact (div_le_iff₀ hd_pos).mpr (by linarith)
  have hpow_rpow : (((1 - ε / 2) ^ t : ℝ)) ^ (1 / (t : ℝ)) = 1 - ε / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, one_div,
      mul_inv_cancel₀ htpos.ne', Real.rpow_one]
  have hdiv_rpow : (((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ))) * ((1 / (d : ℝ)) ^ (1 / (t : ℝ))) =
      (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity), mul_one_div]
  have hrpow_x : (1 - ε / 2) * (1 / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
      (x n : ℝ) ^ (1 / (t : ℝ)) := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (Nat.cast_nonneg n), ← hpow_rpow,
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by simpa [div_eq_mul_inv, mul_assoc] using hge)
      (by positivity)
  have hmul_le : (1 - ε) * (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
      (1 - ε / 2) * ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (x n : ℝ) ^ (1 / (t : ℝ)) := by
    have hnn : 0 ≤ (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) := by
      positivity
    calc (1 - ε) * (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))
        = (1 - ε) * ((((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) := by
          ring
      _ ≤ ((1 - ε / 2) * (1 - ε / 2)) *
            ((((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hnn
      _ = (1 - ε / 2) * ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) *
            ((1 - ε / 2) * (1 / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) := by
          rw [← hdiv_rpow]; ring
      _ ≤ (1 - ε / 2) * ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (x n : ℝ) ^ (1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_x (by positivity)
  rw [hit] at hxn; exact hmul_le.trans hxn

private lemma eventually_lower_level_beat {k t : ℕ} (ht : 1 ≤ t) {p : Fin k}
    (hp : (p.1 + 1) / 2 < t) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
        (townMax (truncVec k (canonicalVec p.1)) (Nat.floor (c * (n : ℝ))) : ℝ) := by
  by_cases hp0 : p.1 = 0
  · let C0 : ℝ := ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ))
    let N0 : ℕ := max 1 (max (Nat.ceil (11 / c)) (Nat.ceil (C0 * 16 / (c * c))))
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hcn11 : 11 ≤ c * (n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))))
    let y : ℕ := Nat.floor (c * (n : ℝ))
    have hy11 : 11 ≤ y := Nat.le_floor hcn11
    let u : ℕ := (y - 1) / 2
    have hu_real : c * (n : ℝ) / 4 ≤ (u : ℝ) := by
      have hy_ge : (y : ℝ) ≤ 2 * (u : ℝ) + 2 := by
        exact_mod_cast (show y ≤ 2 * u + 2 by dsimp [u]; omega)
      linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
    have hC0n_le_u2 : C0 * (n : ℝ) ≤ (u : ℝ) ^ 2 := by
      have hC0_le_n : C0 * 16 / (c * c) ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
      have h1 : C0 ≤ (c * c / 16) * (n : ℝ) := by
        have := (div_le_iff₀ (mul_pos hc hc)).mp hC0_le_n; linarith
      calc C0 * (n : ℝ) ≤ ((c * c / 16) * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
        _ = (c * (n : ℝ) / 4) ^ 2 := by ring
        _ ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu_real 2
    have hrpow_le_n : (n : ℝ) ^ (1 / (t : ℝ)) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
        (div_le_one_of_le₀ (Nat.one_le_cast.mpr ht) (Nat.cast_nonneg t))).trans_eq (Real.rpow_one _)
    calc C0 * (n : ℝ) ^ (1 / (t : ℝ)) ≤ C0 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le_n (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (u : ℝ) ^ 2 := hC0n_le_u2
      _ ≤ (2 ^ u : ℝ) := by exact_mod_cast sq_le_two_pow_of_four_le (by dsimp [u]; omega)
      _ ≤ (townMax (truncVec k (canonicalVec p.1)) y : ℝ) := by
          exact_mod_cast (show 2 ^ u ≤ townMax (truncVec k (canonicalVec p.1)) y by
            rw [hp0]; exact le_townMax_canonicalVec_zero (by omega))
  · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
    let s : ℕ := (p.1 + 1) / 2
    have hs : 1 ≤ s := by dsimp [s]; omega
    have hcomp := (tendsto_natFloor_mul_atTop hc).eventually
      (eventually_canonicalVec_lower_bound (k := k) hp1 (ε := 1 / 2) (by norm_num))
    let C₁ : ℝ := (1 / 2 : ℝ) * ((s ! : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (c / 2) ^ (1 / (s : ℝ))
    let C₂ : ℝ := ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ))
    have hexp_pos : 0 < 1 / (s : ℝ) - 1 / (t : ℝ) := by
      rw [sub_pos, one_div_lt_one_div (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hs)]
      exact_mod_cast hp
    have hpow_ge := ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (C₂ / C₁))
    filter_upwards [hcomp, hpow_ge, Filter.eventually_ge_atTop (Nat.ceil (2 / c) + 1)]
      with n hyn hpow hn2
    have hcn2 : 2 ≤ c * (n : ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ hc).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn2)))
    have hy_rpow : (c / 2) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (1 / (s : ℝ)) ≤
        ((Nat.floor (c * (n : ℝ)) : ℝ)) ^ (1 / (s : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity)
        (by linarith [Nat.lt_floor_add_one (c * (n : ℝ))]) (by positivity)
    have hC₂_le_C₁ : C₂ * (n : ℝ) ^ (1 / (t : ℝ)) ≤ C₁ * (n : ℝ) ^ (1 / (s : ℝ)) := by
      have h1 : C₂ ≤ C₁ * (n : ℝ) ^ (1 / (s : ℝ) - 1 / (t : ℝ)) := by
        simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < C₁)).mp hpow
      calc C₂ * (n : ℝ) ^ (1 / (t : ℝ))
          ≤ (C₁ * (n : ℝ) ^ (1 / (s : ℝ) - 1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C₁ * ((n : ℝ) ^ (1 / (s : ℝ) - 1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) := by ring
        _ = C₁ * (n : ℝ) ^ (1 / (s : ℝ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), sub_add_cancel]
    have hC₁_le_yn : C₁ * (n : ℝ) ^ (1 / (s : ℝ)) ≤ (1 - 1 / 2) * ((s ! : ℕ) : ℝ) ^ (1 / (s : ℝ)) *
        ((Nat.floor (c * (n : ℝ)) : ℝ)) ^ (1 / (s : ℝ)) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      dsimp [C₁]; rw [mul_assoc ((1 / 2 : ℝ) * ((s ! : ℕ) : ℝ) ^ (1 / (s : ℝ)))]
      exact mul_le_mul_of_nonneg_left hy_rpow (by positivity)
    exact hC₂_le_C₁.trans (hC₁_le_yn.trans hyn)

private lemma eventually_all_lower_level_beat {k t : ℕ} (ht : 1 ≤ t) (S' : Finset (Fin k))
    (hS' : ∀ p ∈ S', (p.1 + 1) / 2 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ S',
      ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
        (townMax (truncVec k (canonicalVec p.1))
          (if S'.card = 0 then 0 else Nat.floor ((δ / (S'.card : ℝ)) * (n : ℝ))) : ℝ) := by
  by_cases hr0 : S'.card = 0
  · exact Filter.Eventually.of_forall fun n p hp ↦ by
      rw [Finset.card_eq_zero.mp hr0] at hp; exact False.elim (Finset.notMem_empty p hp)
  · have hrpos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    rw [Finset.eventually_all]
    exact fun p hp ↦ by
      simpa [hr0] using eventually_lower_level_beat (k := k) ht (hS' p hp) (div_pos hδ hrpos)

private lemma lower_level_scaled_le {t d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    {val : ℝ} (hval : ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤ val) :
    (1 - ε) * (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤ val := by
  have hrpow := Real.rpow_le_rpow (by positivity)
    (div_le_self (Nat.cast_nonneg (t !)) (Nat.one_le_cast.mpr hd)) (by positivity : 0 ≤ 1 / (t : ℝ))
  have hnn : 0 ≤ (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) := by
    positivity
  calc (1 - ε) * (((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))
      = (1 - ε) * ((((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) := by ring
    _ ≤ 1 * ((((t ! : ℕ) : ℝ) / (d : ℝ)) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ ≤ ((t ! : ℕ) : ℝ) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ ≤ val := hval

private lemma coeff_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  rcases (by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] : x = 0 ∨ x = 1) with rfl | rfl
  · exact absurd rfl hx
  · rfl

private lemma exists_unique_top_of_canonicalGrade_eq_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) :
    ∃ p₀ : Fin k, canonicalCoeff α p₀ ≠ 0 ∧ (p₀.1 + 1) / 2 = canonicalLevel α ∧
      ∀ p : Fin k, canonicalCoeff α p ≠ 0 → p ≠ p₀ → (p.1 + 1) / 2 < canonicalLevel α := by
  let S : Finset (Fin k) := Finset.univ.filter fun p ↦ canonicalCoeff α p ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : canonicalLevel α = 0 := by
      rw [canonicalLevel_def]; change S.sup (fun p ↦ (p.1 + 1) / 2) = 0
      rw [hempty, Finset.sup_empty]; rfl
    omega
  obtain ⟨p₀, hp₀S, hp₀max⟩ := S.exists_mem_eq_sup' hS (fun p ↦ (p.1 + 1) / 2)
  have hp₀_eq : (p₀.1 + 1) / 2 = canonicalLevel α := by
    rw [canonicalLevel_def]; change _ = S.sup (fun p ↦ (p.1 + 1) / 2)
    rw [← Finset.sup'_eq_sup hS]; exact hp₀max.symm
  refine ⟨p₀, (Finset.mem_filter.mp hp₀S).2, hp₀_eq, fun p hp hne ↦ ?_⟩
  have hp_le : (p.1 + 1) / 2 ≤ canonicalLevel α := by
    by_contra hgt
    exact hp ((canonicalLevel_le_iff α (canonicalLevel α)).mp le_rfl p (Nat.lt_of_not_le hgt))
  refine lt_of_le_of_ne hp_le fun hpeq ↦ ?_
  have hg2 : canonicalGrade α = 2 := by
    rw [canonicalGrade_eq_two_iff]
    rcases show p.1 = 2 * canonicalLevel α - 1 ∨ p.1 = 2 * canonicalLevel α by omega with
        h1 | h1 <;>
      rcases show p₀.1 = 2 * canonicalLevel α - 1 ∨ p₀.1 = 2 * canonicalLevel α by omega with
        h2 | h2
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · exact ⟨ht, h2 ▸ p₀.2,
        by convert coeff_eq_one_of_ne_zero _ hp using 2; exact Fin.ext h1.symm,
        by convert coeff_eq_one_of_ne_zero _ (Finset.mem_filter.mp hp₀S).2 using 2
           exact Fin.ext h2.symm⟩
    · exact ⟨ht, h1 ▸ p.2,
        by convert coeff_eq_one_of_ne_zero _ (Finset.mem_filter.mp hp₀S).2 using 2
           exact Fin.ext h2.symm,
        by convert coeff_eq_one_of_ne_zero _ hp using 2; exact Fin.ext h1.symm⟩
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
  omega

private lemma alpha_eq_sum_filter {k : ℕ} (α : Fin k → ZMod 2) :
    α = ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ canonicalCoeff α p ≠ 0),
      truncVec k (canonicalVec p.1) := by
  nth_rw 1 [← sum_canonicalCoeff_smul_canonicalVec α]
  rw [← Finset.sum_filter_ne_zero (f := fun p ↦ canonicalCoeff α p • truncVec k (canonicalVec p.1))]
  have hsub : (Finset.univ.filter fun p : Fin k ↦
        canonicalCoeff α p • truncVec k (canonicalVec p.1) ≠ 0) ⊆
      Finset.univ.filter (fun p : Fin k ↦ canonicalCoeff α p ≠ 0) := by
    intro p hp; rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, fun h0 ↦ hp.2 (by rw [h0, zero_smul])⟩
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [coeff_eq_one_of_ne_zero _ (Finset.mem_filter.mp hp).2, one_smul]
  · intro p hp hnot; rw [Finset.mem_filter] at hp hnot; push Not at hnot; exact hnot hp.1

private lemma townMax_lower_of_allocation {k : ℕ} {α : Fin k → ZMod 2}
    {S : Finset (Fin k)} (hS : S.Nonempty)
    (hα : α = ∑ p ∈ S, truncVec k (canonicalVec p.1))
    {x : Fin k → ℕ} {n : ℕ} (hsum : ∑ p ∈ S, x p ≤ n) {B : ℝ}
    (hall : ∀ p ∈ S, B ≤ (townMax (truncVec k (canonicalVec p.1)) (x p) : ℝ)) :
    B ≤ (townMax α n : ℝ) := by
  obtain ⟨pmin, hpminS, hpmin_eq⟩ := S.exists_mem_eq_inf' hS
    (fun p ↦ townMax (truncVec k (canonicalVec p.1)) (x p))
  have hinf_le : S.inf' hS (fun p ↦ townMax (truncVec k (canonicalVec p.1)) (x p)) ≤
      townMax α n := by
    have h1 := inf'_townMax_le_townMax_sum S hS (fun p ↦ truncVec k (canonicalVec p.1)) x
    rw [← hα] at h1; exact h1.trans (townMax_mono_ground hsum α)
  exact (hall pmin hpminS).trans (Nat.cast_le.mpr (hpmin_eq.symm ▸ hinf_le))

/-- Asymptotic lower bound (`\label{thm:main_lower}`, grade-1 case): if `0 < canonicalLevel α`
and `canonicalGrade α = 1`, then for every `ε > 0`, eventually
`(1 - ε) * ((canonicalLevel α)! : ℝ) ^ (1 / canonicalLevel α) * n ^ (1 / canonicalLevel α) ≤
townMax α n`. -/
theorem townMax_lower_bound_grade_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) ≤
        (townMax α n : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · exact eventually_le_townMax_of_one_le_eps α hε1 (by positivity)
  · have hεlt : ε < 1 := lt_of_not_ge hε1
    let t : ℕ := canonicalLevel α
    obtain ⟨p₀, hp₀_ne, hp₀_lev, hp_lt⟩ := exists_unique_top_of_canonicalGrade_eq_one ht hg
    let S : Finset (Fin k) := Finset.univ.filter fun p ↦ canonicalCoeff α p ≠ 0
    have hp₀S : p₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_ne⟩
    let S' : Finset (Fin k) := S.erase p₀
    let r : ℕ := S'.card
    let δ : ℝ := (1 - (1 - ε / 2) ^ t) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < 1 - (1 - ε / 2) ^ t := sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) ht.ne')
      dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [pow_pos (by linarith : 0 < 1 - ε / 2) t]
    let y : ℕ → ℕ := fun n ↦ if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ))
    have hp₀_ev := eventually_canonicalVec_budget_lower_bound (k := k) (i := p₀.1) (t := t)
      (d := 1) (by omega) hp₀_lev (by omega) r hε hεlt
    have hlower_ev := eventually_all_lower_level_beat (k := k) ht S'
      (fun p hp ↦ hp_lt p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
        (Finset.mem_erase.mp hp).1) hδ_pos
    filter_upwards [hp₀_ev, hlower_ev] with n hp₀_n hlower_n
    let x : Fin k → ℕ := fun p ↦ if p = p₀ then (n - r * y n) / 1 else y n
    have hsum_x : ∑ p ∈ S, x p ≤ n := by
      rw [← Finset.add_sum_erase S x hp₀S]
      have hrest : ∑ p ∈ S', x p = r * y n := by
        calc ∑ p ∈ S', x p = ∑ _p ∈ S', y n := Finset.sum_congr rfl fun p hp ↦ by
              simp [x, (Finset.mem_erase.mp hp).1]
          _ = r * y n := by simp [r, smul_eq_mul]
      rw [show x p₀ = (n - r * y n) / 1 by simp [x], hrest, Nat.div_one,
        Nat.sub_add_cancel (mul_floor_div_le_nat r hδ_pos.le hδ_lt1 n)]
    refine townMax_lower_of_allocation ⟨p₀, hp₀S⟩ (alpha_eq_sum_filter α) hsum_x fun p hp ↦ ?_
    by_cases hpp₀ : p = p₀
    · subst hpp₀; dsimp only [x]; rw [ite_eq_left rfl]
      simpa only [Nat.cast_one, div_one] using hp₀_n
    · dsimp only [x]; rw [ite_eq_right hpp₀]
      simpa only [Nat.cast_one, div_one] using
        lower_level_scaled_le (d := 1) (by omega) hε (hlower_n p (Finset.mem_erase.mpr ⟨hpp₀, hp⟩))

/-- Asymptotic lower bound (`\label{thm:main_lower}`, grade-2 case): if `0 < canonicalLevel α`
and `canonicalGrade α = 2`, then for every `ε > 0`, eventually
`(1 - ε) * (((canonicalLevel α)! : ℝ) / 2) ^ (1 / canonicalLevel α) * n ^ (1 / canonicalLevel α)
≤ townMax α n`. -/
theorem townMax_lower_bound_grade_two {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) ≤
        (townMax α n : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · exact eventually_le_townMax_of_one_le_eps α hε1 (by positivity)
  · have hεlt : ε < 1 := lt_of_not_ge hε1
    let t : ℕ := canonicalLevel α
    obtain ⟨_, hlt, hc1, hc2⟩ := (canonicalGrade_eq_two_iff α).mp hg
    let p₁ : Fin k := ⟨2 * t - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩
    let p₂ : Fin k := ⟨2 * t, hlt⟩
    have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [p₁, p₂] at this; omega
    let S : Finset (Fin k) := Finset.univ.filter fun p ↦ canonicalCoeff α p ≠ 0
    have hp₁S : p₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, by rw [hc1]; decide⟩
    have hp₂S : p₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, by rw [hc2]; decide⟩
    let S' : Finset (Fin k) := (S.erase p₁).erase p₂
    have hp_lt_of_mem : ∀ p ∈ S', (p.1 + 1) / 2 < t := by
      intro p hp
      have hp_ne2 := (Finset.mem_erase.mp hp).1
      have hp_ne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hpS := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      have hle : (p.1 + 1) / 2 ≤ t := by
        by_contra hgt
        exact (Finset.mem_filter.mp hpS).2
          ((canonicalLevel_le_iff α t).mp le_rfl p (Nat.lt_of_not_le hgt))
      refine lt_of_le_of_ne hle fun hpeq ↦ ?_
      rcases show p.1 = 2 * t - 1 ∨ p.1 = 2 * t by omega with h1 | h1
      · exact hp_ne1 (Fin.ext h1)
      · exact hp_ne2 (Fin.ext h1)
    let r : ℕ := S'.card
    let δ : ℝ := (1 - (1 - ε / 2) ^ t) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < 1 - (1 - ε / 2) ^ t := sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) ht.ne')
      dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [pow_pos (by linarith : 0 < 1 - ε / 2) t]
    let y : ℕ → ℕ := fun n ↦ if r = 0 then 0 else Nat.floor ((δ / (r : ℝ)) * (n : ℝ))
    have hp₁_ev := eventually_canonicalVec_budget_lower_bound (k := k) (i := p₁.1) (t := t) (d := 2)
      (by dsimp only [p₁]; omega) (by dsimp only [p₁]; omega) (by omega) r hε hεlt
    have hp₂_ev := eventually_canonicalVec_budget_lower_bound (k := k) (i := p₂.1) (t := t) (d := 2)
      (by dsimp only [p₂]; omega) (by dsimp only [p₂]; omega) (by omega) r hε hεlt
    have hlower_ev := eventually_all_lower_level_beat (k := k) ht S' hp_lt_of_mem hδ_pos
    filter_upwards [hp₁_ev, hp₂_ev, hlower_ev] with n hp₁_n hp₂_n hlower_n
    let x : Fin k → ℕ := fun p ↦ if p = p₁ ∨ p = p₂ then (n - r * y n) / 2 else y n
    have hry_le_n : r * y n ≤ n := mul_floor_div_le_nat r hδ_pos.le hδ_lt1 n
    have hsum_x : ∑ p ∈ S, x p ≤ n := by
      rw [← Finset.add_sum_erase S x hp₁S,
        ← Finset.add_sum_erase (S.erase p₁) x (Finset.mem_erase.mpr ⟨hp₁_ne_p₂.symm, hp₂S⟩)]
      have hrest : ∑ p ∈ S', x p = r * y n := by
        calc ∑ p ∈ S', x p = ∑ _p ∈ S', y n := Finset.sum_congr rfl fun p hp ↦ by
              simp [x, (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1,
                (Finset.mem_erase.mp hp).1]
          _ = r * y n := by simp [r, smul_eq_mul]
      rw [show x p₁ = (n - r * y n) / 2 by simp [x],
        show x p₂ = (n - r * y n) / 2 by simp [x], hrest]
      omega
    refine townMax_lower_of_allocation ⟨p₁, hp₁S⟩ (alpha_eq_sum_filter α) hsum_x fun p hp ↦ ?_
    by_cases h1 : p = p₁
    · subst h1; dsimp only [x]; rw [ite_eq_left (Or.inl rfl)]
      simpa only [Nat.cast_ofNat] using hp₁_n
    · by_cases h2 : p = p₂
      · subst h2; dsimp only [x]; rw [ite_eq_left (Or.inr rfl)]
        simpa only [Nat.cast_ofNat] using hp₂_n
      · dsimp only [x]; rw [ite_eq_right (by rintro (rfl | rfl) <;> contradiction)]
        simpa only [Nat.cast_ofNat] using lower_level_scaled_le (d := 2) (by omega) hε
          (hlower_n p (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hp⟩⟩))

/-- Unified asymptotic lower bound (`\label{thm:main_lower}`): for every `α : Fin k → ZMod 2`
with positive canonical level `t = canonicalLevel α`, and every `ε > 0`, eventually in `n` we
have `(1 - ε) * c ^ (1 / t) * n ^ (1 / t) ≤ townMax α n`, where `c = t!` if
`canonicalGrade α = 1` and `c = t! / 2` if `canonicalGrade α = 2`. -/
theorem townMax_lower_bound {k : ℕ} {α : Fin k → ZMod 2} (ht : 0 < canonicalLevel α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) *
          (if canonicalGrade α = 1 then ((canonicalLevel α)! : ℝ)
            else ((canonicalLevel α)! : ℝ) / 2) ^
            (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) ≤
        (townMax α n : ℝ) := by
  rcases canonicalGrade_eq_one_or_two_of_pos ht with hg1 | hg2
  · simpa [hg1] using townMax_lower_bound_grade_one ht hg1 hε
  · simpa [hg2] using townMax_lower_bound_grade_two ht hg2 hε

end LowerBounds

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Proposition (`\label{prop:realization}`): `canonicalStarFamily 4 2`
is a `truncVec 4 (canonicalVec 3)`-town of cardinality `4` on `6` elements, yielding
`4 ≤ townMax (truncVec 4 (canonicalVec 3)) 6`. -/
theorem isAlphaTown_canonicalStarFamily_four_two :
    IsAlphaTown (truncVec 4 (canonicalVec 3)) (canonicalStarFamily 4 2) ∧
      4 ≤ townMax (truncVec 4 (canonicalVec 3)) 6 := by
  refine ⟨isAlphaTown_canonicalStarFamily (m := 4) (t := 2) (k := 4)
    (by omega) (by omega) ⟨1, rfl⟩, ?_⟩
  simpa [show (4 : ℕ).choose 2 = 6 by decide] using
    le_townMax_canonicalStarFamily (m := 4) (t := 2) (k := 4) (by omega) (by omega) ⟨1, rfl⟩

/-- Sharpness witness for `2 ^ t ∣ m` in `isAlphaTown_canonicalStarFamily`: for `t = 2` and
`m = 5`, `canonicalStarFamily 5 2` is not a `truncVec 2 (canonicalVec 3)`-town because single
stars have size `(5 - 1).choose 1 = 4 ≡ 0 ≠ 1 (mod 2)`. -/
theorem not_isAlphaTown_canonicalStarFamily_five_two :
    ¬ IsAlphaTown (truncVec 2 (canonicalVec 3)) (canonicalStarFamily 5 2) := by
  intro h
  have hS : ({0} : Finset (Fin 5)).Nonempty := Finset.singleton_nonempty 0
  have heq := h 0 {starSet 5 2 0} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr
    ((mem_canonicalStarFamily 5 2 _).mpr ⟨0, rfl⟩)) (Finset.card_singleton _)
  have hinf : ({starSet 5 2 0} : Finset (Finset (SizedSubsets 5 2))).inf'
      (Finset.singleton_nonempty _) id = ({0} : Finset (Fin 5)).inf' hS (starSet 5 2) := by simp
  rw [hinf, card_inf'_starSet hS (Finset.card_singleton 0), ite_eq_left (by omega)] at heq
  exact absurd (heq.trans (by decide : truncVec 2 (canonicalVec 3) 0 = 1)) (by decide)

/-- Sharpness witness for `2 ^ t ∣ m` in `isAlphaTown_canonicalComplStarFamily`: for `t = 1` and
`m = 3`, `canonicalComplStarFamily 3 1` is not a `truncVec 2 (canonicalVec 2)`-town because single
members have size `(3 - 1).choose 1 = 2 ≡ 0 ≠ 1 (mod 2)`. -/
theorem not_isAlphaTown_canonicalComplStarFamily_three_one :
    ¬ IsAlphaTown (truncVec 2 (canonicalVec 2)) (canonicalComplStarFamily 3 1) := by
  intro h
  have hS : ({0} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 0
  have heq := h 0 {(starSet 3 1 0)ᶜ} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr
    ((mem_canonicalComplStarFamily 3 1 _).mpr ⟨0, rfl⟩)) (Finset.card_singleton _)
  have hinf : ({(starSet 3 1 0)ᶜ} : Finset (Finset (SizedSubsets 3 1))).inf'
      (Finset.singleton_nonempty _) id =
      ({0} : Finset (Fin 3)).inf' hS (fun a ↦ (starSet 3 1 a)ᶜ) := by simp
  rw [hinf, card_inf'_compl_starSet hS (Finset.card_singleton 0)] at heq
  exact absurd (heq.trans (by decide : truncVec 2 (canonicalVec 2) 0 = 1)) (by decide)

/-- Non-vacuity witness for `townMax_lower_bound` at grade `2`: for
`α = (![0, 0, 1] : Fin 3 → ZMod 2)`, `canonicalLevel α = 1` and `canonicalGrade α = 2`, giving
`∀ᶠ n, (1 - ε) * (1 / 2) * n ≤ townMax α n`. -/
theorem townMax_lower_bound_grade_two_witness {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (1 / 2 : ℝ) * (n : ℝ) ≤ (townMax (![0, 0, 1] : Fin 3 → ZMod 2) n : ℝ) := by
  have hsharp := canonicalLevel_trunc_sharp
  dsimp only at hsharp
  filter_upwards [townMax_lower_bound (α := (![0, 0, 1] : Fin 3 → ZMod 2))
    (by omega) hε] with n hn
  simpa [hsharp.1, hsharp.2.1] using hn

end Witnesses

end Papers.arxiv_2606_11139

end
