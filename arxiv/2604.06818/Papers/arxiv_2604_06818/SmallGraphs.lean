module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06818.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.Linarith

/-!
# Concrete Evaluations and Upper Bounds on Small Graphs

Exact Roman and strong Roman $k$-domination numbers and strict upper bounds on small base
graphs: `K_1` and `K_2` counterexamples to small-order extensions, stars `starGraph`, double stars
`doubleStar`, paths `pathGraph 4` and `pathGraph 5`, and `cycleGraph 4`.

## Main declarations

- **Small-order counterexamples**: `strongRomanDominationNumber_unique_gt_bound`,
  `romanDominationNumber_unique_gt_bound`, `romanDominationNumber_pathGraph_two`,
  `strongRomanDominationNumber_pathGraph_two`, `romanDominationNumber_pathGraph_two_gt_bound`,
  `strongRomanDominationNumber_pathGraph_two_gt_bound`.
- **Stars and double stars**: `strongRomanDominationNumber_starGraph_le`,
  `strongRomanDominationNumber_starGraph_lt`, `romanDominationNumber_starGraph_lt`,
  `strongRomanDominationNumber_doubleStar_le`, `strongRomanDominationNumber_doubleStar_lt`,
  `romanDominationNumber_doubleStar_lt`.
- **Small paths and `C_4`**: `romanDominationNumber_pathGraph_four`,
  `strongRomanDominationNumber_pathGraph_four`, `romanDominationNumber_pathGraph_five_lt`,
  `strongRomanDominationNumber_pathGraph_five_le_two_mul`,
  `strongRomanDominationNumber_pathGraph_five_lt`, `romanDominationNumber_cycleGraph_four_lt`,
  `strongRomanDominationNumber_cycleGraph_four_lt`.

## Source correspondence

Anchored to `manuscript.tex`:
- Small-order counterexamples (`n = 1, 2`) to `\label{bound}`(4) (lines 179–183).
- Base cases (`diam = 2, 3` and `P_5`) in `\label{3.3}` (lines 308–326).

## Formalization Notes

See `Papers/arxiv_2604_06818/README.md` (`## Formalization Notes`) for `K_1` (`n = 1`) and `K_2`
(`n = 2`) violating `\label{bound}`(4) when the `3 ≤ n` hypothesis is omitted.
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Small-Order Counterexamples (`K_1` and `K_2`) -/

section SmallOrderCounterexamples

/-- On any one-vertex graph (`n = 1`), `γ_k^s` exceeds `(2 * k / 5) * 1` for even `k ≥ 2` and
exceeds `(2 * (k + 1) / 5) * 1` for odd `k ≥ 3`. -/
theorem strongRomanDominationNumber_unique_gt_bound {V : Type*} [Unique V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    (Even k → 2 * k * Fintype.card V < 5 * G.strongRomanDominationNumber k) ∧
      (Odd k → 2 * (k + 1) * Fintype.card V < 5 * G.strongRomanDominationNumber k) := by
  rw [G.strongRomanDominationNumber_of_unique k, Fintype.card_unique]
  exact ⟨fun he ↦ by rcases he with ⟨m, rfl⟩; omega,
    fun ho ↦ by rcases ho with ⟨m, rfl⟩; omega⟩

/-- On any one-vertex graph (`n = 1`), `γ_k` exceeds `(3 * k / 8) * 1` for even `k ≥ 2` and
exceeds `((3 * k + 5) / 8) * 1` for odd `k ≥ 3`. -/
theorem romanDominationNumber_unique_gt_bound {V : Type*} [Unique V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    (Even k → 3 * k * Fintype.card V < 8 * G.romanKDominationNumber k) ∧
      (Odd k → (3 * k + 5) * Fintype.card V < 8 * G.romanKDominationNumber k) := by
  rw [G.romanKDominationNumber_of_unique k, Fintype.card_unique]
  exact ⟨fun he ↦ by rcases he with ⟨m, rfl⟩; omega,
    fun ho ↦ by rcases ho with ⟨m, rfl⟩; omega⟩

/-- Literal disproof of the unguarded even-`k` statement of `\label{bound}`(4) without `3 ≤ n`
(witnessed on `K_1`). -/
theorem not_bound_four_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      (G.romanKDominationNumber k : ℚ) ≤ 3 * (k : ℚ) * Fintype.card V / 8 ∧
      (G.strongRomanDominationNumber k : ℚ) ≤ 2 * (k : ℚ) * Fintype.card V / 5) := by
  intro h
  have hK1 : (⊥ : SimpleGraph Unit).Connected := ⟨fun _ _ ↦ Reachable.refl _⟩
  have h1 := (h (⊥ : SimpleGraph Unit) hK1).1
  have hgt : ((3 * k * Fintype.card Unit : ℕ) : ℚ) <
      ((8 * (⊥ : SimpleGraph Unit).romanKDominationNumber k : ℕ) : ℚ) := by
    exact_mod_cast (romanDominationNumber_unique_gt_bound (⊥ : SimpleGraph Unit) hk).1 he
  rw [le_div_iff₀ (by norm_num)] at h1
  push_cast at hgt
  linarith

/-- Literal disproof of the unguarded odd-`k` statement of `\label{bound}`(4) without `3 ≤ n`
(witnessed on `K_1`). -/
theorem not_bound_four_odd {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
      (G.romanKDominationNumber k : ℚ) ≤ (3 * (k : ℚ) + 5) * Fintype.card V / 8 ∧
      (G.strongRomanDominationNumber k : ℚ) ≤ 2 * ((k : ℚ) + 1) * Fintype.card V / 5) := by
  intro h
  have hK1 : (⊥ : SimpleGraph Unit).Connected := ⟨fun _ _ ↦ Reachable.refl _⟩
  have h1 := (h (⊥ : SimpleGraph Unit) hK1).1
  have hgt : (((3 * k + 5) * Fintype.card Unit : ℕ) : ℚ) <
      ((8 * (⊥ : SimpleGraph Unit).romanKDominationNumber k : ℕ) : ℚ) := by
    exact_mod_cast (romanDominationNumber_unique_gt_bound (⊥ : SimpleGraph Unit) hk).2 ho
  rw [le_div_iff₀ (by norm_num)] at h1
  push_cast at hgt
  linarith

/-- Exact values on `K_2 = pathGraph 2`: `γ_k(P_2) = γ_k^s(P_2) = k` for all `k ≥ 2`. -/
theorem romanDominationNumber_pathGraph_two {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph 2).romanKDominationNumber k = k := by
  classical
  apply le_antisymm
  · let f : Fin 2 → ℕ := fun i ↦ if i = 0 then k else 0
    have hf : (pathGraph 2).IsRomanDomFunc k f := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun v ↦ by fin_cases v <;> simp [f], fun u hu ↦ ?_⟩
      fin_cases u
      · simp [f] at hu; omega
      · rw [sum_eq_of_singleton (a := 0) (by decide)]
        simp [f]
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_two]; simp [f]
  · refine le_romanKDominationNumber_of_forall fun g hg ↦ ?_
    rw [isRomanDomFunc_iff] at hg
    rw [Fin.sum_univ_two]
    by_cases h0 : 2 * g 0 < k
    · have hd0 := hg.2 0 h0
      rwa [sum_eq_of_singleton (a := 1) (by decide)] at hd0
    · by_cases h1 : 2 * g 1 < k
      · have hd1 := hg.2 1 h1
        rwa [sum_eq_of_singleton (a := 0) (by decide), add_comm] at hd1
      · omega

/-- Exact strong Roman $k$-domination number on `K_2 = pathGraph 2`: `γ_k^s(P_2) = k`. -/
theorem strongRomanDominationNumber_pathGraph_two {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph 2).strongRomanDominationNumber k = k := by
  classical
  apply le_antisymm
  · let f : Fin 2 → ℕ := fun i ↦ if i = 0 then k else 0
    have hf : (pathGraph 2).IsStrongRomanDomFunc k f :=
      isStrongRomanDomFunc_of_single_dom
        (fun v ↦ by fin_cases v <;> simp [f])
        (fun u ↦ by
          fin_cases u
          · left; simp [f]; omega
          · right; exact ⟨0, by decide, by simp [f]; omega, by simp [f]⟩)
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_two]; simp [f]
  · exact (romanDominationNumber_pathGraph_two hk).symm.trans_le
      ((pathGraph 2).romanKDominationNumber_le_strongRomanDominationNumber k)

/-- On the connected 2-vertex graph `K_2 = pathGraph 2`, `γ_k(K_2)` exceeds `(3 * k / 8) * 2` for
every `k ≥ 2` (in particular, every even `k ≥ 2`). -/
theorem romanDominationNumber_pathGraph_two_gt_bound {k : ℕ} (hk : 2 ≤ k) :
    3 * k * Fintype.card (Fin 2) < 8 * (pathGraph 2).romanKDominationNumber k := by
  rw [romanDominationNumber_pathGraph_two hk, Fintype.card_fin]
  omega

/-- On the connected 2-vertex graph `K_2 = pathGraph 2`, `γ_k^s(K_2)` exceeds `(2 * k / 5) * 2` for
every even `k ≥ 2`. -/
theorem strongRomanDominationNumber_pathGraph_two_gt_bound {k : ℕ} (hk : 2 ≤ k) :
    2 * k * Fintype.card (Fin 2) < 5 * (pathGraph 2).strongRomanDominationNumber k := by
  rw [strongRomanDominationNumber_pathGraph_two hk, Fintype.card_fin]
  omega

end SmallOrderCounterexamples

/-! ### 2. Stars and Double Stars -/

section StarsAndDoubleStars

/-- Any star graph `starGraph (none : Option (Fin r))` has `γ_k^s ≤ k`. -/
theorem strongRomanDominationNumber_starGraph_le (r k : ℕ) :
    (starGraph (none : Option (Fin r))).strongRomanDominationNumber k ≤ k := by
  classical
  let f : Option (Fin r) → ℕ | none => k | some _ => 0
  have hf : (starGraph (none : Option (Fin r))).IsStrongRomanDomFunc k f :=
    isStrongRomanDomFunc_of_single_dom
      (fun | none => le_rfl | some _ => Nat.zero_le _)
      (fun u ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Or.inl (Nat.zero_le _)
        · rcases u with _ | i
          · left; dsimp [f]; omega
          · right; exact ⟨none, by simp, by dsimp [f]; omega, by dsimp [f]; omega⟩)
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Fintype.sum_option]; simp [f]

/-- For `r ≥ 2` and `k ≥ 2`, `γ_k^s(S_r)` is strictly less than the strong Roman upper bound. -/
theorem strongRomanDominationNumber_starGraph_lt {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    strongRomanDen k * (starGraph (none : Option (Fin r))).strongRomanDominationNumber k <
      strongRomanNumer k * Fintype.card (Option (Fin r)) := by
  have hle := Nat.mul_le_mul_left (strongRomanDen k)
    (strongRomanDominationNumber_starGraph_le r k)
  have hcard : Fintype.card (Option (Fin r)) = r + 1 := by simp
  rw [hcard]
  have hlt := strongRomanDen_mul_lt_numer_mul_three hk
  have hmul : strongRomanNumer k * 3 ≤ strongRomanNumer k * (r + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- For `r ≥ 2` and `k ≥ 2`, `γ_k(S_r)` is strictly less than the Roman upper bound. -/
theorem romanDominationNumber_starGraph_lt {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    8 * (starGraph (none : Option (Fin r))).romanKDominationNumber k <
      romanUpperNum k * Fintype.card (Option (Fin r)) := by
  have hle : (starGraph (none : Option (Fin r))).romanKDominationNumber k ≤ k :=
    ((starGraph (none : Option (Fin r))).romanKDominationNumber_le_strongRomanDominationNumber
      k).trans (strongRomanDominationNumber_starGraph_le r k)
  have hcard : Fintype.card (Option (Fin r)) = r + 1 := by simp
  rw [hcard]
  have hlt := eight_mul_lt_romanUpperNum_mul_three hk
  have hmul : romanUpperNum k * 3 ≤ romanUpperNum k * (r + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Upper bound `γ_k^s(S_{r,s}) ≤ 2 * k` on any double star. -/
theorem strongRomanDominationNumber_doubleStar_le (r s k : ℕ) :
    (doubleStar r s).strongRomanDominationNumber k ≤ 2 * k := by
  classical
  let f : Option (Fin r) ⊕ Option (Fin s) → ℕ
    | .inl none | .inr none => k
    | .inl (some _) | .inr (some _) => 0
  have hf : (doubleStar r s).IsStrongRomanDomFunc k f :=
    isStrongRomanDomFunc_of_single_dom
      (fun | .inl none | .inr none => le_rfl | .inl (some _) | .inr (some _) => Nat.zero_le _)
      (fun u ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Or.inl (Nat.zero_le _)
        · rcases u with (_ | i) | (_ | j)
          · left; dsimp [f]; omega
          · right; exact ⟨.inl none, by simp, by dsimp [f]; omega, by dsimp [f]; omega⟩
          · left; dsimp [f]; omega
          · right; exact ⟨.inr none, by simp, by dsimp [f]; omega, by dsimp [f]; omega⟩)
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]; simp [f, two_mul]

private theorem strongRomanDominationNumber_doubleStar_le_of_left_one {s k : ℕ} (hk : 1 ≤ k) :
    (doubleStar 1 s).strongRomanDominationNumber k ≤ k + (k + 1) / 2 := by
  classical
  let f : Option (Fin 1) ⊕ Option (Fin s) → ℕ
    | .inl none | .inr (some _) => 0
    | .inl (some _) => (k + 1) / 2
    | .inr none => k
  have hf : (doubleStar 1 s).IsStrongRomanDomFunc k f :=
    isStrongRomanDomFunc_of_single_dom
      (fun | .inl none | .inr (some _) => Nat.zero_le _
           | .inl (some _) => by dsimp [f]; omega | .inr none => le_rfl)
      (fun u ↦ by
        rcases u with (_ | i) | (_ | j)
        · right; exact ⟨.inr none, by simp, by dsimp [f]; omega, by dsimp [f]; omega⟩
        · left; dsimp [f]; omega
        · left; dsimp [f]; omega
        · right; exact ⟨.inr none, by simp, by dsimp [f]; omega, by dsimp [f]; omega⟩)
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]; simp [f]; omega

/-- Any double star `doubleStar r s` (`1 ≤ r, 1 ≤ s`) not equal to `P_4` (`¬ (r = 1 ∧ s = 1)`)
satisfies `γ_k^s < strongRomanUpperCoeff k * (r + s + 2)`. -/
theorem strongRomanDominationNumber_doubleStar_lt {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hne : ¬ (r = 1 ∧ s = 1)) (hk : 2 ≤ k) :
    strongRomanDen k * (doubleStar r s).strongRomanDominationNumber k <
      strongRomanNumer k * Fintype.card (Option (Fin r) ⊕ Option (Fin s)) := by
  have hcard : Fintype.card (Option (Fin r) ⊕ Option (Fin s)) = r + s + 2 := by simp; omega
  rw [hcard]
  by_cases h1 : r = 1 ∨ s = 1
  · have h5 : 5 ≤ r + s + 2 := by omega
    have hle : (doubleStar r s).strongRomanDominationNumber k ≤ k + (k + 1) / 2 := by
      rcases h1 with rfl | rfl
      · exact strongRomanDominationNumber_doubleStar_le_of_left_one (by omega)
      · rw [(doubleStarCommIso r 1).strongRomanDominationNumber_eq k]
        exact strongRomanDominationNumber_doubleStar_le_of_left_one (by omega)
    have hden := Nat.mul_le_mul_left (strongRomanDen k) hle
    have halg : strongRomanDen k * (k + (k + 1) / 2) < strongRomanNumer k * 5 := by
      by_cases hmem : k = 2 ∨ k = 4 ∨ k = 6
      · obtain ⟨hnum, hden'⟩ := strongRomanNumer_two_four_six hmem
        rw [hnum, hden']
        rcases hmem with rfl | rfl | rfl <;> omega
      · push Not at hmem
        obtain ⟨hnum, hden'⟩ := strongRomanNumer_not_two_four_six hmem
        rw [hnum, hden']
        have hmul4 : 8 * (k + (k + 1) / 2) = romanUpperNum k * 4 := by
          have := two_mul_add_one_div_two_eq_romanUpperNum k; omega
        have hpos := romanUpperNum_pos (by omega : 1 ≤ k)
        omega
    have hmul : strongRomanNumer k * 5 ≤ strongRomanNumer k * (r + s + 2) :=
      Nat.mul_le_mul_left _ h5
    omega
  · have h6 : 6 ≤ r + s + 2 := by omega
    have hden := Nat.mul_le_mul_left (strongRomanDen k)
      (strongRomanDominationNumber_doubleStar_le r s k)
    have hlt := strongRomanDen_mul_lt_numer_mul_six hk
    have hmul : strongRomanNumer k * 6 ≤ strongRomanNumer k * (r + s + 2) :=
      Nat.mul_le_mul_left _ h6
    omega

/-- Any double star `doubleStar r s` (`1 ≤ r, 1 ≤ s`) not equal to `P_4` (`¬ (r = 1 ∧ s = 1)`)
satisfies `γ_k < romanUpperCoeff k * (r + s + 2)`. -/
theorem romanDominationNumber_doubleStar_lt {r s k : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hne : ¬ (r = 1 ∧ s = 1)) (hk : 2 ≤ k) :
    8 * (doubleStar r s).romanKDominationNumber k <
      romanUpperNum k * Fintype.card (Option (Fin r) ⊕ Option (Fin s)) := by
  have hcard : Fintype.card (Option (Fin r) ⊕ Option (Fin s)) = r + s + 2 := by simp; omega
  rw [hcard]
  have hle_rs := (doubleStar r s).romanKDominationNumber_le_strongRomanDominationNumber k
  by_cases h1 : r = 1 ∨ s = 1
  · have h5 : 5 ≤ r + s + 2 := by omega
    have hle : (doubleStar r s).strongRomanDominationNumber k ≤ k + (k + 1) / 2 := by
      rcases h1 with rfl | rfl
      · exact strongRomanDominationNumber_doubleStar_le_of_left_one (by omega)
      · rw [(doubleStarCommIso r 1).strongRomanDominationNumber_eq k]
        exact strongRomanDominationNumber_doubleStar_le_of_left_one (by omega)
    have hmul4 : 8 * (k + (k + 1) / 2) = romanUpperNum k * 4 := by
      have := two_mul_add_one_div_two_eq_romanUpperNum k; omega
    have hpos := romanUpperNum_pos (by omega : 1 ≤ k)
    nlinarith
  · have h6 : 6 ≤ r + s + 2 := by omega
    have hle := strongRomanDominationNumber_doubleStar_le r s k
    have h3 := three_mul_le_romanUpperNum k
    nlinarith

end StarsAndDoubleStars

/-! ### 3. Small Paths `P_4`, `P_5` and Small Cycles `C_4`, `C_5` -/

section SmallPathsAndCycles

/-- Exact value of `(pathGraph 4).romanKDominationNumber k` for `k ≥ 2`: `(3 * k + 1) / 2`. -/
theorem romanDominationNumber_pathGraph_four {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph 4).romanKDominationNumber k = (3 * k + 1) / 2 := by
  classical
  let f : Fin 4 → ℕ := fun i ↦ if i.val = 0 then (k + 1) / 2 else if i.val = 2 then k else 0
  apply le_antisymm
  · have hf : (pathGraph 4).IsRomanDomFunc k f := by
      rw [isRomanDomFunc_iff]
      refine ⟨fun v ↦ by dsimp only [f]; split_ifs <;> omega, fun u hu ↦ ?_⟩
      fin_cases u
      · dsimp only [f] at hu; split_ifs at hu <;> omega
      · rw [sum_eq_add_of_pair (a := 0) (b := 2) (by decide) (by decide)]
        dsimp only [f]; norm_num
      · dsimp only [f] at hu; norm_num at hu; omega
      · rw [sum_eq_of_singleton (a := 2) (by decide)]
        dsimp only [f]; norm_num
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_four]; dsimp only [f]; norm_num; omega
  · refine le_romanKDominationNumber_of_forall fun g hg ↦ ?_
    rw [isRomanDomFunc_iff] at hg
    rw [Fin.sum_univ_four]
    have hd0 : 2 * g 0 < k → k ≤ g 0 + g 1 := fun h ↦ by
      have := hg.2 0 h
      rwa [sum_eq_of_singleton (a := 1) (by decide)] at this
    have hd2 : 2 * g 2 < k → k ≤ g 2 + (g 1 + g 3) := fun h ↦ by
      have := hg.2 2 h
      rwa [sum_eq_add_of_pair (a := 1) (b := 3) (by decide) (by decide)] at this
    have hd3 : 2 * g 3 < k → k ≤ g 3 + g 2 := fun h ↦ by
      have := hg.2 3 h
      rwa [sum_eq_of_singleton (a := 2) (by decide)] at this
    by_cases h1 : 2 * g 1 < k
    · by_cases h0 : 2 * g 0 < k <;> by_cases h2 : 2 * g 2 < k <;> by_cases h3 : 2 * g 3 < k
      all_goals
        try (have := hd0 h0)
        try (have := hd2 h2)
        try (have := hd3 h3)
        omega
    · by_cases h0 : 2 * g 0 < k <;> by_cases h3 : 2 * g 3 < k
      all_goals
        try (have := hd0 h0)
        try (have := hd3 h3)
        omega

/-- Exact value of `(pathGraph 4).strongRomanDominationNumber k` for `k ≥ 2`: `(3 * k + 1) / 2`. -/
theorem strongRomanDominationNumber_pathGraph_four {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph 4).strongRomanDominationNumber k = (3 * k + 1) / 2 := by
  classical
  apply le_antisymm
  · let f : Fin 4 → ℕ := fun i ↦ if i.val = 0 then (k + 1) / 2 else if i.val = 2 then k else 0
    have hf : (pathGraph 4).IsStrongRomanDomFunc k f :=
      isStrongRomanDomFunc_of_single_dom
        (fun v ↦ by dsimp only [f]; split_ifs <;> omega)
        (fun u ↦ by
          fin_cases u
          · left; dsimp only [f]; norm_num; omega
          · right; refine ⟨2, by decide, ?_, ?_⟩
            · dsimp only [f]; norm_num; omega
            · dsimp only [f]; norm_num
          · left; dsimp only [f]; norm_num; omega
          · right; refine ⟨2, by decide, ?_, ?_⟩
            · dsimp only [f]; norm_num; omega
            · dsimp only [f]; norm_num)
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_four]; dsimp only [f]; norm_num; omega
  · exact (romanDominationNumber_pathGraph_four hk).symm.trans_le
      ((pathGraph 4).romanKDominationNumber_le_strongRomanDominationNumber k)

/-- For all `k ≥ 2`, `γ_k(P_5) < romanUpperCoeff k * 5`. -/
theorem romanDominationNumber_pathGraph_five_lt {k : ℕ} (hk : 2 ≤ k) :
    8 * (pathGraph 5).romanKDominationNumber k < romanUpperNum k * 5 := by
  classical
  let h := (k + 1) / 2
  let f : Fin 5 → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then h else 0
  have hf : (pathGraph 5).IsRomanDomFunc k f := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun v ↦ by dsimp only [f]; split_ifs <;> omega, fun u hu ↦ ?_⟩
    fin_cases u
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · rw [sum_eq_add_of_pair (a := 0) (b := 2) (by decide) (by decide)]
      dsimp only [f]; norm_num; omega
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · rw [sum_eq_add_of_pair (a := 2) (b := 4) (by decide) (by decide)]
      dsimp only [f]; norm_num; omega
    · dsimp only [f, h] at hu; norm_num at hu; omega
  have hle : (pathGraph 5).romanKDominationNumber k ≤ 3 * h := by
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_five]; dsimp only [f]; norm_num; omega
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [romanUpperNum_of_even (even_two_mul m)]; dsimp [h] at hle; omega
  · rw [romanUpperNum_of_odd (odd_two_mul_add_one m)]; dsimp [h] at hle; omega

/-- Upper bound `γ_k^s(P_5) ≤ 2 * k` for even `k ≥ 2`. -/
theorem strongRomanDominationNumber_pathGraph_five_le_two_mul {k : ℕ} (hk : Even k)
    (hk2 : 2 ≤ k) :
    (pathGraph 5).strongRomanDominationNumber k ≤ 2 * k := by
  classical
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hk
  let f : Fin 5 → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 4 then m else if i.val = 2 then 2 * m else 0
  have hf : (pathGraph 5).IsStrongRomanDomFunc (2 * m) f :=
    isStrongRomanDomFunc_of_single_dom
      (fun v ↦ by dsimp only [f]; split_ifs <;> omega)
      (fun u ↦ by
        fin_cases u
        · left; dsimp only [f]; norm_num
        · right; refine ⟨2, by decide, ?_, ?_⟩
          · dsimp only [f]; norm_num; omega
          · dsimp only [f]; norm_num
        · left; dsimp only [f]; norm_num; omega
        · right; refine ⟨2, by decide, ?_, ?_⟩
          · dsimp only [f]; norm_num; omega
          · dsimp only [f]; norm_num
        · left; dsimp only [f]; norm_num)
  refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
  rw [Fin.sum_univ_five]; dsimp only [f]; norm_num; omega

/-- For all `k ≥ 2`, `γ_k(C_4) < romanUpperCoeff k * 4`. -/
theorem romanDominationNumber_cycleGraph_four_lt {k : ℕ} (hk : 2 ≤ k) :
    8 * (cycleGraph 4).romanKDominationNumber k < romanUpperNum k * 4 := by
  classical
  let h := (k + 1) / 2
  let f : Fin 4 → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 2 then h else 0
  have hf : (cycleGraph 4).IsRomanDomFunc k f := by
    rw [isRomanDomFunc_iff]
    refine ⟨fun v ↦ by dsimp only [f]; split_ifs <;> omega, fun u hu ↦ ?_⟩
    fin_cases u
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · rw [sum_eq_add_of_pair (a := 0) (b := 2) (by decide) (by decide)]
      dsimp only [f]; norm_num; omega
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · rw [sum_eq_add_of_pair (a := 0) (b := 2) (by decide) (by decide)]
      dsimp only [f]; norm_num; omega
  have hle : (cycleGraph 4).romanKDominationNumber k ≤ 2 * h := by
    refine (romanKDominationNumber_le_of_isRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_four]; dsimp only [f]; norm_num; omega
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [romanUpperNum_of_even (even_two_mul m)]; dsimp [h] at hle; omega
  · rw [romanUpperNum_of_odd (odd_two_mul_add_one m)]; dsimp [h] at hle; omega

/-- For all `k ≥ 2`, `γ_k^s(C_4) < strongRomanUpperCoeff k * 4`. -/
theorem strongRomanDominationNumber_cycleGraph_four_lt {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * (cycleGraph 4).strongRomanDominationNumber k < strongRomanNumer k * 4 := by
  classical
  by_cases h246 : k = 2 ∨ k = 4 ∨ k = 6
  · obtain ⟨hnum, hden⟩ := strongRomanNumer_two_four_six h246
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
      rcases h246 with rfl | rfl | rfl <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    let f : Fin 4 → ℕ := fun i ↦ if i.val = 0 then 2 * m else if i.val = 2 then m else 0
    have hf : (cycleGraph 4).IsStrongRomanDomFunc (2 * m) f :=
      isStrongRomanDomFunc_of_single_dom
        (fun v ↦ by dsimp only [f]; split_ifs <;> omega)
        (fun u ↦ by
          fin_cases u
          · left; dsimp only [f]; norm_num; omega
          · right; refine ⟨0, by decide, ?_, ?_⟩
            · dsimp only [f]; norm_num; omega
            · dsimp only [f]; norm_num
          · left; dsimp only [f]; norm_num
          · right; refine ⟨0, by decide, ?_, ?_⟩
            · dsimp only [f]; norm_num; omega
            · dsimp only [f]; norm_num)
    have hle : (cycleGraph 4).strongRomanDominationNumber (2 * m) ≤ 3 * m := by
      refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
      rw [Fin.sum_univ_four]; dsimp only [f]; norm_num; omega
    rw [hnum, hden]; omega
  · push Not at h246
    obtain ⟨hnum, hden⟩ := strongRomanNumer_not_two_four_six h246
    let h := k / 2 + 1
    let f : Fin 4 → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 2 then h else 0
    have hf : (cycleGraph 4).IsStrongRomanDomFunc k f := by
      rw [isStrongRomanDomFunc_iff]
      refine ⟨fun v ↦ by dsimp only [f]; split_ifs <;> omega, fun u hu ↦ ?_⟩
      fin_cases u
      · dsimp only [f, h] at hu; norm_num at hu; omega
      · have hs : (cycleGraph 4).neighborFinset ⟨1, by decide⟩ = {0, 2} := by decide
        rw [hs, Finset.sum_pair (by decide)]
        dsimp only [f, h]; norm_num; split_ifs <;> omega
      · dsimp only [f, h] at hu; norm_num at hu; omega
      · have hs : (cycleGraph 4).neighborFinset ⟨3, by decide⟩ = {0, 2} := by decide
        rw [hs, Finset.sum_pair (by decide)]
        dsimp only [f, h]; norm_num; split_ifs <;> omega
    have hle : (cycleGraph 4).strongRomanDominationNumber k ≤ 2 * h := by
      refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
      rw [Fin.sum_univ_four]; dsimp only [f]; norm_num; omega
    rw [hnum, hden]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm4 : 4 ≤ m := by
        by_contra hlt
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp at hk h246
      rw [romanUpperNum_of_even (even_two_mul m)]; dsimp [h] at hle; omega
    · rw [romanUpperNum_of_odd (odd_two_mul_add_one m)]; dsimp [h] at hle; omega

/-- For even `k ≥ 10` or odd `k ≥ 3`, `γ_k^s(P_5) < strongRomanUpperCoeff k * 5`. -/
theorem strongRomanDominationNumber_pathGraph_five_lt {k : ℕ}
    (hk : (Even k ∧ 10 ≤ k) ∨ (Odd k ∧ 3 ≤ k)) :
    strongRomanDen k * (pathGraph 5).strongRomanDominationNumber k < strongRomanNumer k * 5 := by
  classical
  have h2k : 2 ≤ k := by rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  let h := k / 2 + 1
  let f : Fin 5 → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then h else 0
  have hf : (pathGraph 5).IsStrongRomanDomFunc k f := by
    rw [isStrongRomanDomFunc_iff]
    refine ⟨fun v ↦ by dsimp only [f, h]; split_ifs <;> omega, fun u hu ↦ ?_⟩
    fin_cases u
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · have hs : (pathGraph 5).neighborFinset ⟨1, by decide⟩ = {0, 2} := by decide
      rw [hs, Finset.sum_pair (by decide)]
      dsimp only [f, h]; norm_num; split_ifs <;> omega
    · dsimp only [f, h] at hu; norm_num at hu; omega
    · have hs : (pathGraph 5).neighborFinset ⟨3, by decide⟩ = {2, 4} := by decide
      rw [hs, Finset.sum_pair (by decide)]
      dsimp only [f, h]; norm_num; split_ifs <;> omega
    · dsimp only [f, h] at hu; norm_num at hu; omega
  have hle : (pathGraph 5).strongRomanDominationNumber k ≤ 3 * h := by
    refine (strongRomanDominationNumber_le_of_isStrongRomanDomFunc hf).trans_eq ?_
    rw [Fin.sum_univ_five]; dsimp only [f]; norm_num; omega
  rcases hk with ⟨he, hk10⟩ | ⟨ho, hk3⟩
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm5 : 5 ≤ m := by omega
      have hm_div : (2 * m) / 2 = m := by omega
      obtain ⟨hnum, hden⟩ :=
        strongRomanNumer_not_two_four_six (k := 2 * m) ⟨by omega, by omega, by omega⟩
      rw [hnum, hden, romanUpperNum_of_even (even_two_mul m)]
      dsimp only [h] at hle
      rw [hm_div] at hle
      omega
    · exact absurd he (by simp)
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact absurd ho (by simp)
    · have hm1 : 1 ≤ m := by omega
      have hm_div : (2 * m + 1) / 2 = m := by omega
      obtain ⟨hnum, hden⟩ :=
        strongRomanNumer_not_two_four_six (k := 2 * m + 1) ⟨by omega, by omega, by omega⟩
      rw [hnum, hden, romanUpperNum_of_odd (odd_two_mul_add_one m)]
      dsimp only [h] at hle
      rw [hm_div] at hle
      omega

end SmallPathsAndCycles

end Papers.arxiv_2604_06818
