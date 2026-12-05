module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_28808.CyclicInventory

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Total-Ascent Endpoint Reduction and Small-Order Benchmarks

Endpoint-ascent reduction $\Sigma(L_\pi) = n\,\mathrm{asc}(\pi) + \pi(0) - \pi(n - 1)$, uniform
nonzero-residue distribution modulo `n`, zero-residue vanishing for `2 ≤ n` with its `n = 1`
counterexample, and exact small-order computational benchmarks through `n = 4`.

## Main declarations

- **Cyclic total-ascent reduction and residue uniformity**:
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_add_endpoint`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq_mul_factorial`,
  `Papers.arxiv_2609_28808.pred_mul_card_perm_totalAscent_mod_eq`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq_zero`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_one_zero`.
- **Small-order computational benchmarks (`n ≤ 4`)**:
  `Papers.arxiv_2609_28808.directedInventorySupportSize_one`..
    `directedInventorySupportSize_four`,
  `Papers.arxiv_2609_28808.directedInventorySupport_four`,
  `Papers.arxiv_2609_28808.directedInventory_four_profile_003`..
    `directedInventory_four_profile_300`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_one_row`..`cyclicTotalAscentCount_four_row`.

## Source correspondence

`CLEN.tex`, Sections 6 and 8 (lines 512–542, 678–692, and 844–858,
working on `0`-indexed `Fin n` and `Fin (n - 1)` for `1`-indexed $\{1, \dots, n\}$ and
$\{1, \dots, n - 1\}$ in the paper):
- Section 6, `\label{thm:reduction}` (lines 512–528):
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint`,
  `Papers.arxiv_2609_28808.totalAscent_cyclicLatinSquare_add_endpoint`.
- Section 6, `\label{cor:mod-n-exact}` (lines 536–542):
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq_mul_factorial`,
  `Papers.arxiv_2609_28808.pred_mul_card_perm_totalAscent_mod_eq`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq_zero`,
  `Papers.arxiv_2609_28808.card_perm_totalAscent_mod_one_zero`.
- Section 8, $R_1, \dots, R_4$ (lines 678–681), `\label{tab:D4-profiles}` (lines 844–858), and
  $T_1^c, \dots, T_4^c$ (lines 683–692):
  `Papers.arxiv_2609_28808.directedInventorySupportSize_one`..
    `directedInventorySupportSize_four`,
  `Papers.arxiv_2609_28808.directedInventorySupport_four`,
  `Papers.arxiv_2609_28808.directedInventory_four_profile_003`..
    `directedInventory_four_profile_300`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_one_row`..`cyclicTotalAscentCount_four_row`.

## Formalization Notes

In `CLEN.tex` Section 6 (`\label{cor:mod-n-exact}`, lines 536–542), the statement that no
permutation $\pi \in S_n$ satisfies $\Sigma(L_\pi) \equiv 0 \pmod n$ requires the non-degenerate
order assumption $n \ge 2$ (implicitly in force whenever $\{1, \dots, n - 1\}$ is nonempty): at
$n = 1$, the unique permutation on `Fin 1` satisfies $\Sigma(L_\pi) = 0 \equiv 0 \pmod 1$
(`Papers.arxiv_2609_28808.card_perm_totalAscent_mod_one_zero`). Accordingly,
`Papers.arxiv_2609_28808.card_perm_totalAscent_mod_eq_zero` includes `(hn : 2 ≤ n)`.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

/-! ### Endpoint-ascent reduction and uniform nonzero residue distribution -/

section EndpointReduction

private lemma eq_of_zmod_eq_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma sum_fin_sub_telescope_int :
    ∀ (m : ℕ) (f : ℕ → ℤ),
      ∑ j : Fin m, (f (j.val + 1) - f j.val) = f m - f 0
  | 0, _ => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_sub_telescope_int k f]
    ring

/-- Endpoint-ascent reduction identity: for `1 ≤ n` and `π : Equiv.Perm (Fin n)`,
`(totalAscent (cyclicLatinSquare π) : ℤ) = n * π.ascentCount + π(0) - π(n - 1)`. -/
theorem totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (totalAscent (cyclicLatinSquare π) : ℤ) =
      (n : ℤ) * (π.ascentCount : ℤ) + ((π ⟨0, hn⟩).val : ℤ) -
        ((π ⟨n - 1, by omega⟩).val : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simp only [Nat.add_sub_cancel]
  have hadd := congrArg (Nat.cast (R := ℤ)) (totalAscent_cyclicLatinSquare_add_sum_cyclicDiff π)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one] at hadd
  have hdiff_sum :
      (∑ j : Fin m, (cyclicDiff π j : ℤ)) =
        (((π ⟨m, Nat.lt_succ_self m⟩).val : ℤ) - ((π ⟨0, Nat.succ_pos m⟩).val : ℤ)) +
          ((m : ℤ) + 1) *
            ((Finset.univ.filter fun j : Fin m ↦ ¬ π j.castSucc < π j.succ).card : ℤ) := by
    have hterm : ∀ j : Fin m,
        (cyclicDiff π j : ℤ) =
          (((π j.succ).val : ℤ) - ((π j.castSucc).val : ℤ)) +
            if π j.castSucc < π j.succ then 0 else ((m : ℤ) + 1) := fun j ↦ by
      rw [cyclicDiff_eq_ite]
      have hcast0 : (⟨j.val, by omega⟩ : Fin (m + 1)) = j.castSucc := by rfl
      have hcast1 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := by rfl
      rw [hcast0, hcast1]
      split_ifs with hlt
      · have hle : (π j.castSucc).val ≤ (π j.succ).val := le_of_lt (Fin.lt_def.mp hlt)
        rw [Nat.cast_sub hle]
        ring
      · have hle : (π j.castSucc).val ≤ (π j.succ).val + (m + 1) := by
          have := (π j.castSucc).isLt
          omega
        rw [Nat.cast_sub hle, Nat.cast_add]
        push_cast
        ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · let f : ℕ → ℤ := fun x ↦
        ((π ⟨min x m, Nat.lt_succ_of_le (Nat.min_le_right x m)⟩).val : ℤ)
      have hcongr :
          ∑ j : Fin m, (((π j.succ).val : ℤ) - ((π j.castSucc).val : ℤ)) =
            ∑ j : Fin m, (f (j.val + 1) - f j.val) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : min (j.val + 1) m = j.val + 1 := Nat.min_eq_left j.isLt
        have h0 : min j.val m = j.val := Nat.min_eq_left (Nat.le_of_lt j.isLt)
        dsimp [f]
        simp_rw [h1, h0]
        rfl
      rw [hcongr, sum_fin_sub_telescope_int m f]
      simp [f]
    · have hite :
          ∑ j : Fin m, (if π j.castSucc < π j.succ then (0 : ℤ) else (m : ℤ) + 1) =
            ∑ j : Fin m, ((m : ℤ) + 1) * (if ¬ π j.castSucc < π j.succ then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hite, ← Finset.mul_sum]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
  have hpart :
      (Finset.univ.filter fun j : Fin m ↦ π j.castSucc < π j.succ).card +
          (Finset.univ.filter fun j : Fin m ↦ ¬ π j.castSucc < π j.succ).card = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hasc : (Finset.univ.filter fun j : Fin m ↦ π j.castSucc < π j.succ).card = π.ascentCount :=
    (Equiv.Perm.ascentCount_succ_eq_card_filter π).symm
  have hdes :
      ((Finset.univ.filter fun j : Fin m ↦ ¬ π j.castSucc < π j.succ).card : ℤ) =
        (m : ℤ) - (π.ascentCount : ℤ) := by
    omega
  have hdiff_sum' : (∑ x : Fin m, (cyclicDiff π x : ℤ)) =
      (((π ⟨m, by omega⟩).val : ℤ) - ((π ⟨0, hn⟩).val : ℤ)) +
        ((m : ℤ) + 1) * ((m : ℤ) - (π.ascentCount : ℤ)) := by
    rw [hdiff_sum, hdes]
  calc
    (totalAscent (cyclicLatinSquare π) : ℤ) =
        ((m : ℤ) + 1) * (m : ℤ) - ∑ x : Fin m, (cyclicDiff π x : ℤ) := eq_sub_of_add_eq hadd
    _ = ((m : ℤ) + 1) * (m : ℤ) -
          ((((π ⟨m, by omega⟩).val : ℤ) - ((π ⟨0, hn⟩).val : ℤ)) +
            ((m : ℤ) + 1) * ((m : ℤ) - (π.ascentCount : ℤ))) := by rw [hdiff_sum']
    _ = ((m + 1 : ℕ) : ℤ) * (π.ascentCount : ℤ) + ((π ⟨0, hn⟩).val : ℤ) -
          ((π ⟨m, by omega⟩).val : ℤ) := by push_cast; ring

/-- Natural-number form of the endpoint-ascent reduction identity for `1 ≤ n`:
`totalAscent (cyclicLatinSquare π) + (π ⟨n - 1, _⟩).val = n * π.ascentCount + (π ⟨0, hn⟩).val`.
-/
theorem totalAscent_cyclicLatinSquare_add_endpoint {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    totalAscent (cyclicLatinSquare π) + (π ⟨n - 1, by omega⟩).val =
      n * π.ascentCount + (π ⟨0, hn⟩).val := by
  have hz := totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint hn π
  refine Nat.cast_inj (R := ℤ).mp ?_
  push_cast
  linarith

private lemma cast_totalAscent_cyclicLatinSquare_zmod {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (totalAscent (cyclicLatinSquare π) : ZMod n) =
      ((π ⟨0, hn⟩).val : ZMod n) - ((π ⟨n - 1, by omega⟩).val : ZMod n) := by
  have hz := congrArg (Int.cast (R := ZMod n))
    (totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint hn π)
  push_cast at hz
  simpa [CharP.cast_eq_zero (ZMod n) n] using hz

private def twoPointPermEquiv {n : ℕ} {i₀ i₁ a b : Fin n} (hi : i₀ ≠ i₁) (hab : a ≠ b) :
    {π : Equiv.Perm (Fin n) // π i₀ = a ∧ π i₁ = b} ≃
      ({x : Fin n // x ≠ i₀ ∧ x ≠ i₁} ≃ {y : Fin n // y ≠ a ∧ y ≠ b}) where
  toFun π :=
    { toFun := fun x ↦ ⟨π.1 x.1,
        fun h ↦ x.2.1 (π.1.injective (h.trans π.2.1.symm)),
        fun h ↦ x.2.2 (π.1.injective (h.trans π.2.2.symm))⟩
      invFun := fun y ↦ ⟨π.1.symm y.1,
        fun h ↦ y.2.1 (by have h' := congrArg π.1 h; simpa [π.2.1] using h'),
        fun h ↦ y.2.2 (by have h' := congrArg π.1 h; simpa [π.2.2] using h')⟩
      left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.1.apply_symm_apply y.1) }
  invFun e :=
    ⟨{ toFun := fun x ↦
         if h0 : x = i₀ then a else if h1 : x = i₁ then b else (e ⟨x, h0, h1⟩).1
       invFun := fun y ↦ if ha : y = a then i₀ else if hb : y = b then i₁ else
         (e.symm ⟨y, ha, hb⟩).1
       left_inv := fun x ↦ by
         by_cases h0 : x = i₀
         · subst h0; simp
         · by_cases h1 : x = i₁
           · subst h1; simp [hi.symm, hab.symm]
           · simp only [h0, ↓reduceDIte, h1]
             have hmem := (e ⟨x, h0, h1⟩).2
             simp [hmem.1, hmem.2]
       right_inv := fun y ↦ by
         by_cases ha : y = a
         · subst ha; simp
         · by_cases hb : y = b
           · subst hb; simp [hab.symm, hi.symm]
           · simp only [ha, ↓reduceDIte, hb]
             have hmem := (e.symm ⟨y, ha, hb⟩).2
             simp [hmem.1, hmem.2] },
     ⟨by simp, by simp [hi.symm]⟩⟩
  left_inv := fun ⟨π, h₀, h₁⟩ ↦ by
    apply Subtype.ext; ext x
    by_cases hx0 : x = i₀
    · subst hx0; simp [h₀]
    · by_cases hx1 : x = i₁
      · subst hx1; simp [hx0, h₁]
      · simp [hx0, hx1]
  right_inv := fun e ↦ by ext ⟨x, hx0, hx1⟩; simp [hx0, hx1]

private lemma card_subtype_ne_two {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fintype.card {x : Fin n // x ≠ u ∧ x ≠ v} = n - 2 := by
  classical
  rw [Fintype.card_subtype]
  have hcomp :
      (Finset.univ.filter fun x : Fin n ↦ x ≠ u ∧ x ≠ v) = (Finset.univ.erase u).erase v := by
    ext x; simp [and_comm]
  rw [hcomp, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_filter_perm_two_points {n : ℕ} {i₀ i₁ a b : Fin n}
    (hi : i₀ ≠ i₁) (hab : a ≠ b) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i₀ = a ∧ π i₁ = b).card =
      (n - 2).factorial := by
  classical
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i₀ = a ∧ π i₁ = b).card =
      Fintype.card {π : Equiv.Perm (Fin n) // π i₀ = a ∧ π i₁ = b} := by
    rw [Fintype.card_subtype]
  have hcard_dom := card_subtype_ne_two hi
  have hcard_cod := card_subtype_ne_two hab
  let e₀ := Fintype.equivOfCardEq (hcard_dom.trans hcard_cod.symm)
  let ePerm :
      ({x : Fin n // x ≠ i₀ ∧ x ≠ i₁} ≃ {y : Fin n // y ≠ a ∧ y ≠ b}) ≃
        Equiv.Perm {x : Fin n // x ≠ i₀ ∧ x ≠ i₁} :=
    { toFun := fun e ↦ e.trans e₀.symm
      invFun := fun σ ↦ σ.trans e₀
      left_inv := fun e ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  rw [hsub, Fintype.card_congr (twoPointPermEquiv hi hab), Fintype.card_congr ePerm,
    Fintype.card_perm, hcard_dom]

/-- Exact nonzero-residue count modulo `n`: for `1 ≤ k ≤ n - 1`, exactly `n * (n - 2)!`
permutations `π : Equiv.Perm (Fin n)` satisfy `totalAscent (cyclicLatinSquare π) % n = k`. -/
theorem card_perm_totalAscent_mod_eq_mul_factorial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      totalAscent (cyclicLatinSquare π) % n = k).card = n * (n - 2).factorial := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hkn_lt : k < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hmod_iff : ∀ π : Equiv.Perm (Fin n),
      totalAscent (cyclicLatinSquare π) % n = k ↔
        (π ⟨0, hn_pos⟩).val = ((π ⟨n - 1, by omega⟩).val + k) % n := fun π ↦ by
    have hcast := cast_totalAscent_cyclicLatinSquare_zmod hn_pos π
    constructor
    · intro hmod
      have hz : (totalAscent (cyclicLatinSquare π) : ZMod n) = (k : ZMod n) := by
        rw [← ZMod.natCast_mod, hmod]
      rw [hcast] at hz
      have hz' : ((π ⟨0, hn_pos⟩).val : ZMod n) =
          (((π ⟨n - 1, by omega⟩).val + k : ℕ) : ZMod n) := by
        push_cast
        calc
          ((π ⟨0, hn_pos⟩).val : ZMod n) =
              (((π ⟨0, hn_pos⟩).val : ZMod n) - ((π ⟨n - 1, by omega⟩).val : ZMod n)) +
                ((π ⟨n - 1, by omega⟩).val : ZMod n) := by ring
          _ = (k : ZMod n) + ((π ⟨n - 1, by omega⟩).val : ZMod n) := by rw [hz]
          _ = ((π ⟨n - 1, by omega⟩).val : ZMod n) + (k : ZMod n) := by ring
      rw [← ZMod.natCast_mod (((π ⟨n - 1, by omega⟩).val + k : ℕ))] at hz'
      exact eq_of_zmod_eq_of_lt (π ⟨0, hn_pos⟩).isLt (Nat.mod_lt _ hn_pos) hz'
    · intro hv
      have hz : ((π ⟨0, hn_pos⟩).val : ZMod n) =
          ((π ⟨n - 1, by omega⟩).val : ZMod n) + (k : ZMod n) := by
        have hv' : (((π ⟨0, hn_pos⟩).val : ℕ) : ZMod n) =
            (((π ⟨n - 1, by omega⟩).val + k : ℕ) : ZMod n) := by
          rw [hv, ZMod.natCast_mod]
        push_cast at hv'
        exact hv'
      have hk_zmod : (totalAscent (cyclicLatinSquare π) : ZMod n) = (k : ZMod n) := by
        rw [hcast, hz]
        ring
      have hval := congrArg ZMod.val hk_zmod
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hkn_lt] using hval
  let target : Fin n → Fin n := fun b ↦ ⟨(b.val + k) % n, Nat.mod_lt _ hn_pos⟩
  have hi_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hpart :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          totalAscent (cyclicLatinSquare π) % n = k) =
        (Finset.univ : Finset (Fin n)).biUnion fun b ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            π ⟨n - 1, by omega⟩ = b ∧ π ⟨0, hn_pos⟩ = target b := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, target]
    constructor
    · intro hmod
      refine ⟨π ⟨n - 1, by omega⟩, rfl, Fin.ext ((hmod_iff π).mp hmod)⟩
    · rintro ⟨b, rfl, ha⟩
      exact (hmod_iff π).mpr (congrArg Fin.val ha)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun b ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        π ⟨n - 1, by omega⟩ = b ∧ π ⟨0, hn_pos⟩ = target b) := by
    intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun π h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib : ∀ b : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        π ⟨n - 1, by omega⟩ = b ∧ π ⟨0, hn_pos⟩ = target b).card = (n - 2).factorial := by
    intro b
    have hne : b ≠ target b := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only [target] at hv
      have hz : (b.val : ZMod n) = ((b.val + k : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_mod (b.val + k), ← hv]
      push_cast at hz
      have hk0 : (k : ZMod n) = 0 := add_eq_left.mp hz.symm
      have hk_dvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hk0
      have hle := Nat.le_of_dvd hk1 hk_dvd
      omega
    exact card_filter_perm_two_points hi_ne hne
  rw [Finset.sum_congr rfl fun b _ ↦ hfib b]
  simp

/-- Multiplying the uniform nonzero-residue count by `n - 1` recovers `n!`. -/
theorem pred_mul_card_perm_totalAscent_mod_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (n - 1) *
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          totalAscent (cyclicLatinSquare π) % n = k).card =
      n.factorial := by
  rw [card_perm_totalAscent_mod_eq_mul_factorial hk1 hkn]
  rcases n with _ | _ | r
  · omega
  · omega
  · rw [show r + 1 + 1 - 1 = r + 1 from rfl, show r + 1 + 1 - 2 = r from rfl,
      Nat.factorial_succ, Nat.factorial_succ]
    ring

/-- Uniform nonzero-residue distribution modulo `n`: for `1 ≤ k ≤ n - 1`, exactly
`n! / (n - 1)` permutations `π : Equiv.Perm (Fin n)` satisfy
`totalAscent (cyclicLatinSquare π) % n = k`. -/
theorem card_perm_totalAscent_mod_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      totalAscent (cyclicLatinSquare π) % n = k).card = n.factorial / (n - 1) := by
  have hmul := pred_mul_card_perm_totalAscent_mod_eq hk1 hkn
  have hpos : 0 < n - 1 := by omega
  exact (Nat.div_eq_of_eq_mul_right hpos hmul.symm).symm

/-- Zero-residue vanishing modulo `n`: for `n ≥ 2`, no permutation `π : Equiv.Perm (Fin n)`
satisfies `totalAscent (cyclicLatinSquare π) % n = 0`. -/
theorem card_perm_totalAscent_mod_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      totalAscent (cyclicLatinSquare π) % n = 0).card = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hmod
  have hcast := cast_totalAscent_cyclicLatinSquare_zmod (by omega) π
  have hz : (totalAscent (cyclicLatinSquare π) : ZMod n) = 0 := by
    rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
  rw [hz] at hcast
  have hval := eq_of_zmod_eq_of_lt (π ⟨0, by omega⟩).isLt (π ⟨n - 1, by omega⟩).isLt
    (eq_of_sub_eq_zero hcast.symm)
  have hidx := congrArg Fin.val (π.injective (Fin.ext hval))
  dsimp at hidx
  omega

/-- Concrete `n = 1` counterexample showing why the zero-residue vanishing in
`card_perm_totalAscent_mod_eq_zero` requires `2 ≤ n`: the unique permutation on `Fin 1` satisfies
`totalAscent (cyclicLatinSquare π) % 1 = 0`. -/
theorem card_perm_totalAscent_mod_one_zero :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 1) ↦
      totalAscent (cyclicLatinSquare π) % 1 = 0).card = 1 := by
  simp [Nat.mod_one]

end EndpointReduction

/-! ### Small-order computational benchmarks (`n ≤ 4`) -/

section SmallOrderBenchmarks

private lemma cyclicTotalAscentCount_eq_card_filter_cyclicDiff (n : ℕ) (m : ℤ) :
    cyclicTotalAscentCount n m =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ((n * (n - 1) - ∑ j : Fin (n - 1), cyclicDiff π j : ℕ) : ℤ) = m).card := by
  rw [cyclicTotalAscentCount_def]
  congr 1
  ext π
  simp [totalAscent_cyclicLatinSquare_eq_sub_sum_cyclicDiff]

/-- Directed inventory support size `R_1 = 1`. -/
theorem directedInventorySupportSize_one : directedInventorySupportSize 1 = 1 := by decide

/-- Directed inventory support size `R_2 = 1`. -/
theorem directedInventorySupportSize_two : directedInventorySupportSize 2 = 1 := by decide

/-- Directed inventory support size `R_3 = 2`. -/
theorem directedInventorySupportSize_three : directedInventorySupportSize 3 = 2 := by decide

/-- Directed inventory support size `R_4 = 5`. -/
theorem directedInventorySupportSize_four : directedInventorySupportSize 4 = 5 := by decide

/-- Exact list of the five realizable directed cyclic difference profiles at order `4`. -/
theorem directedInventorySupport_four :
    directedInventorySupport 4 =
      {![0, 0, 3], ![0, 2, 1], ![1, 1, 1], ![1, 2, 0], ![3, 0, 0]} := by
  decide

/-- Inventory count `D_4(0, 0, 3) = 4`. -/
theorem directedInventory_four_profile_003 : directedInventory 4 ![0, 0, 3] = 4 := by decide

/-- Inventory count `D_4(0, 2, 1) = 4`. -/
theorem directedInventory_four_profile_021 : directedInventory 4 ![0, 2, 1] = 4 := by decide

/-- Inventory count `D_4(1, 1, 1) = 8`. -/
theorem directedInventory_four_profile_111 : directedInventory 4 ![1, 1, 1] = 8 := by decide

/-- Inventory count `D_4(1, 2, 0) = 4`. -/
theorem directedInventory_four_profile_120 : directedInventory 4 ![1, 2, 0] = 4 := by decide

/-- Inventory count `D_4(3, 0, 0) = 4`. -/
theorem directedInventory_four_profile_300 : directedInventory 4 ![3, 0, 0] = 4 := by decide

/-- Cyclic total-ascent row `T_1^c(0) = 1`. -/
theorem cyclicTotalAscentCount_one_row :
    (fun i : Fin 1 ↦ cyclicTotalAscentCount 1 (i.val : ℤ)) = ![1] := by
  simp_rw [cyclicTotalAscentCount_eq_card_filter_cyclicDiff]
  decide

/-- Cyclic total-ascent row `T_2^c(1) = 2`. -/
theorem cyclicTotalAscentCount_two_row :
    (fun i : Fin 1 ↦ cyclicTotalAscentCount 2 (1 + (i.val : ℤ))) = ![2] := by
  simp_rw [cyclicTotalAscentCount_eq_card_filter_cyclicDiff]
  decide

/-- Cyclic total-ascent row `T_3^c(2..4) = [3, 0, 3]`. -/
theorem cyclicTotalAscentCount_three_row :
    (fun i : Fin 3 ↦ cyclicTotalAscentCount 3 (2 + (i.val : ℤ))) = ![3, 0, 3] := by
  simp_rw [cyclicTotalAscentCount_eq_card_filter_cyclicDiff]
  decide

/-- Cyclic total-ascent row `T_4^c(3..9) = [4, 0, 4, 8, 4, 0, 4]`. -/
theorem cyclicTotalAscentCount_four_row :
    (fun i : Fin 7 ↦ cyclicTotalAscentCount 4 (3 + (i.val : ℤ))) = ![4, 0, 4, 8, 4, 0, 4] := by
  simp_rw [cyclicTotalAscentCount_eq_card_filter_cyclicDiff]
  decide

end SmallOrderBenchmarks

end Papers.arxiv_2609_28808
