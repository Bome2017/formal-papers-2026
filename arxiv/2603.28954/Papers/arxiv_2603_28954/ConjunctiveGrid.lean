module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.BasicEncodings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Conjunctive Grid Compression Encoding for `AtMost_k`

This module formalizes Section 5.1 (`main.tex:602-628`) and Appendix D.1 (`main.tex:728-809`) of
*Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`): Hall-transversal 3-set
families (`lem-hall` / `lem:conjunctivegridcompression2`), the conjunctive grid compression
encoding (`conjunctiveGridCNF`), its unsatisfiability above weight `k`
(`lem:conjunctivegridcompression1`), and the `4n + O((k n²)^{1/3})` encoding theorem
(`thm:conjunctive-compression`).

## Main definitions

* `Papers.arxiv_2603_28954.HasTransversal`: a set family admits an injective system of distinct
  representatives.
* `Papers.arxiv_2603_28954.ConjunctiveGridAux`, `conjunctiveGridCNF`: the conjunctive grid
  compression CNF encoding (`main.tex:590-616`).

## Main results

* `Papers.arxiv_2603_28954.lem_hall` (`lem-hall` / `lem:conjunctivegridcompression2`):
  existence of `m = Θ((k n²)^{1/3})` distinct 3-subsets of `Fin ℓ` (`ℓ = Θ((k² n)^{1/3})`) whose
  subfamilies of size `≤ k` all admit transversals.
* `Papers.arxiv_2603_28954.lem_conjunctive_grid_compression_unsat`
  (`lem:conjunctivegridcompression1`): unsatisfiability when `> k` input variables are true.
* `Papers.arxiv_2603_28954.thm_conjunctive_compression` (`thm:conjunctive-compression`):
  an encoding of `AtMost_k(x₁, ..., xₙ)` using `4n + O((k n²)^{1/3})` clauses and
  `O((k n²)^{1/3})` auxiliary variables.
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Transversals and `lem-hall` (`main.tex:622-624, 729-762`) -/

/-- A finite family `ℱ` of finite sets over `α` admits a *transversal* (system of distinct
representatives) if there is an injective map picking one element from each set in `ℱ`
(`main.tex:619`). -/
def HasTransversal {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∃ f : ℱ → α, Function.Injective f ∧ ∀ F : ℱ, f F ∈ F.1

/-- Hall's marriage theorem specialized to `HasTransversal`. -/
theorem hasTransversal_iff_hall {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    HasTransversal ℱ ↔ ∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ (𝒢.biUnion id).card := by
  rw [HasTransversal, ← Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h 𝒢 h𝒢
    let s : Finset ℱ := Finset.univ.filter fun F : ℱ => F.1 ∈ 𝒢
    have hcard : s.card = 𝒢.card := by
      refine Finset.card_bij (fun F _ => F.1) (fun F hF => (Finset.mem_filter.mp hF).2)
        (fun a _ b _ heq => Subtype.ext heq)
        (fun G hG => ⟨⟨G, h𝒢 hG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, rfl⟩)
    have hbi : s.biUnion Subtype.val = 𝒢.biUnion id := by
      ext x
      simp only [s, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨F, hFG, hxF⟩; exact ⟨F.1, hFG, hxF⟩
      · rintro ⟨G, hG, hxG⟩; exact ⟨⟨G, h𝒢 hG⟩, hG, hxG⟩
    rw [← hcard, ← hbi]
    exact h s
  · intro h s
    let 𝒢 : Finset (Finset α) := s.image Subtype.val
    have hsub : 𝒢 ⊆ ℱ := fun G hG => by
      obtain ⟨F, -, rfl⟩ := Finset.mem_image.mp hG
      exact F.2
    have hcard : 𝒢.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi : 𝒢.biUnion id = s.biUnion Subtype.val := by
      ext x
      simp only [𝒢, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨G, ⟨F, hFs, rfl⟩, hx⟩; exact ⟨F, hFs, hx⟩
      · rintro ⟨F, hFs, hx⟩; exact ⟨F.1, ⟨F, hFs, rfl⟩, hx⟩
    rw [← hcard, ← hbi]
    exact h 𝒢 hsub

/-- Standard Stirling-type upper bound `C(a, γ) ≤ (e · a / γ)^γ` for `1 ≤ γ`. -/
private theorem choose_le_exp_pow (a γ : ℕ) (hγ : 1 ≤ γ) :
    (a.choose γ : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (γ : ℝ)) ^ γ := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := by positivity
  have hfacpos : (0 : ℝ) < (γ.factorial : ℝ) := by positivity
  have hdesc : a.choose γ * γ.factorial ≤ a ^ γ := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a γ
  have hdescR : (a.choose γ : ℝ) * (γ.factorial : ℝ) ≤ (a : ℝ) ^ γ := by exact_mod_cast hdesc
  have hexp : (γ : ℝ) ^ γ / (γ.factorial : ℝ) ≤ (Real.exp 1) ^ γ := by
    have h1 := Real.pow_div_factorial_le_exp (γ : ℝ) (by positivity) γ
    rw [← Real.exp_nat_mul, mul_one]
    exact h1
  have hmul : (a.choose γ : ℝ) * (γ : ℝ) ^ γ ≤ (Real.exp 1 * (a : ℝ)) ^ γ := by
    calc
      (a.choose γ : ℝ) * (γ : ℝ) ^ γ
          = ((a.choose γ : ℝ) * (γ.factorial : ℝ)) * ((γ : ℝ) ^ γ / (γ.factorial : ℝ)) := by
              field_simp
      _ ≤ (a : ℝ) ^ γ * (Real.exp 1) ^ γ :=
            mul_le_mul hdescR hexp (by positivity) (by positivity)
      _ = (Real.exp 1 * (a : ℝ)) ^ γ := by rw [mul_pow, mul_comm]
  rw [div_pow, le_div_iff₀ (pow_pos hγpos γ)]
  exact hmul

/-- Finite geometric series bound `∑ γ ∈ Icc 1 k, (1/2)^γ < 1`. -/
private theorem sum_half_pow_lt_one (k : ℕ) :
    ∑ γ ∈ Finset.Icc 1 k, ((1 : ℝ) / 2) ^ γ < 1 := by
  have heq : ∀ n : ℕ, ∑ γ ∈ Finset.Icc 1 n, ((1 : ℝ) / 2) ^ γ = 1 - ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsub, Finset.sum_insert hnot, ih]
      ring
  rw [heq k]
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ k := by positivity
  linarith

/-- **Lemma `lem-hall` / `lem:conjunctivegridcompression2`** (`main.tex:622-624, 729-762`):
For all `1 ≤ k ≤ n`, choosing `m = ⌊(k n²)^{1/3}⌋` and `ℓ = 4 ⌈(k² n)^{1/3}⌉` yields
`m = Θ((k n²)^{1/3})`, `ℓ = Θ((k² n)^{1/3})`, and a family `ℋ` of `m` distinct 3-subsets of
`Fin ℓ` such that every subfamily `ℱ ⊆ ℋ` of size at most `k` admits a transversal. -/
theorem lem_hall {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (m ℓ : ℕ) (ℋ : Finset (Finset (Fin ℓ))),
      1 ≤ m ∧
      ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) / 2 ≤ (m : ℝ) ∧
      (m : ℝ) ≤ ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ∧
      4 * ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 8 * ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3) ∧
      ℋ.card = m ∧
      (∀ H ∈ ℋ, H.card = 3) ∧
      (∀ ℱ ⊆ ℋ, ℱ.card ≤ k → HasTransversal ℱ) := by
  classical
  let x : ℝ := ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3)
  let y : ℝ := ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  let m : ℕ := Nat.floor x
  let ℓ : ℕ := 4 * Nat.ceil y
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnR : (1 : ℝ) ≤ n := hkR.trans hknR
  have hx_ge_k : (k : ℝ) ≤ x := by
    have hk3 : (k : ℝ) ^ 3 ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
      have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hknR 2
      nlinarith
    calc
      (k : ℝ) = ((k : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ x := Real.rpow_le_rpow (by positivity) hk3 (by positivity)
  have hx_ge1 : (1 : ℝ) ≤ x := hkR.trans hx_ge_k
  have hy_ge_k : (k : ℝ) ≤ y := by
    have hk3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 2 * (n : ℝ) := by
      have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    calc
      (k : ℝ) = ((k : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ y := Real.rpow_le_rpow (by positivity) hk3 (by positivity)
  have hy_ge1 : (1 : ℝ) ≤ y := hkR.trans hy_ge_k
  have hm_ge_k : k ≤ m := Nat.le_floor hx_ge_k
  have hm1 : 1 ≤ m := hk.trans hm_ge_k
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hm_ge_half : x / 2 ≤ (m : ℝ) := by
    have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hℓ_ge : 4 * y ≤ (ℓ : ℝ) := by
    have hc : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
    have : (ℓ : ℝ) = 4 * (Nat.ceil y : ℝ) := by exact_mod_cast rfl
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 8 * y := by
    have hc : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
    have : (ℓ : ℝ) = 4 * (Nat.ceil y : ℝ) := by exact_mod_cast rfl
    linarith
  have hℓ_ge4k : 4 * k ≤ ℓ := by
    have : (4 * k : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hℓ_ge4 : 4 ≤ ℓ := by omega
  -- Verify `m ≤ ℓ.choose 3` so that `m`-element families of 3-subsets exist.
  have hm_le_choose3 : m ≤ ℓ.choose 3 := by
    have hℓ3_ge : 64 * k ^ 2 * n ≤ ℓ ^ 3 := by
      have h1 : (4 * y) ^ 3 ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hℓ_ge 3
      have hy3 : y ^ 3 = (k : ℝ) ^ 2 * (n : ℝ) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h2 : (64 * (k : ℝ) ^ 2 * (n : ℝ)) ≤ (ℓ : ℝ) ^ 3 := by
        calc
          64 * (k : ℝ) ^ 2 * (n : ℝ) = (4 * y) ^ 3 := by rw [mul_pow, hy3]; ring
          _ ≤ (ℓ : ℝ) ^ 3 := h1
      exact_mod_cast h2
    have hch3 : ℓ ^ 3 ≤ 16 * ℓ.choose 3 := by
      have hformula : 6 * ℓ.choose 3 = ℓ * (ℓ - 1) * (ℓ - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose ℓ 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero,
          mul_one] at h
        have h6 : Nat.succ 2 * (Nat.succ 1 * Nat.succ 0) = 6 := rfl
        rw [h6] at h
        linarith
      have h1 : 3 * ℓ ≤ 4 * (ℓ - 1) := by omega
      have h2 : ℓ ≤ 2 * (ℓ - 2) := by omega
      have h3 : 3 * ℓ ^ 3 ≤ 8 * (ℓ * (ℓ - 1) * (ℓ - 2)) := by
        calc
          3 * ℓ ^ 3 = ℓ * (3 * ℓ) * ℓ := by ring
          _ ≤ ℓ * (4 * (ℓ - 1)) * (2 * (ℓ - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left ℓ h1) h2
          _ = 8 * (ℓ * (ℓ - 1) * (ℓ - 2)) := by ring
      omega
    have hm_le_n : m ≤ n := by
      have hx_le_n : x ≤ (n : ℝ) := by
        have hkn3 : (k : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
        calc
          x ≤ ((n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hkn3 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have : (m : ℝ) ≤ (n : ℝ) := hm_le.trans hx_le_n
      exact_mod_cast this
    have hk2_ge1 : 1 ≤ k ^ 2 := by nlinarith
    have h4n : 4 * n ≤ ℓ.choose 3 := by nlinarith [hℓ3_ge, hch3, hk2_ge1]
    omega
  -- Sample uniformly without replacement from `Ω = U.powersetCard m`.
  let U : Finset (Finset (Fin ℓ)) := (Finset.univ : Finset (Fin ℓ)).powersetCard 3
  have hU_card : U.card = ℓ.choose 3 := by simp [U]
  let Ω : Finset (Finset (Finset (Fin ℓ))) := U.powersetCard m
  have hΩ_card : Ω.card = (ℓ.choose 3).choose m := by simp [Ω, hU_card]
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]
    exact Nat.choose_pos hm_le_choose3
  let badAt (γ : ℕ) : Finset (Finset (Finset (Fin ℓ))) :=
    Ω.filter fun ℋ => ∃ ℱ ⊆ ℋ, ℱ.card = γ ∧ (ℱ.biUnion id).card < γ
  let bad : Finset (Finset (Finset (Fin ℓ))) :=
    Ω.filter fun ℋ => ∃ ℱ ⊆ ℋ, 1 ≤ ℱ.card ∧ ℱ.card ≤ k ∧ (ℱ.biUnion id).card < ℱ.card
  have hbad_sub : bad ⊆ (Finset.Icc 1 k).biUnion badAt := by
    intro ℋ hℋ
    obtain ⟨hℋΩ, ℱ, hℱsub, h1, hk', hlt⟩ := Finset.mem_filter.mp hℋ
    exact Finset.mem_biUnion.mpr
      ⟨ℱ.card, Finset.mem_Icc.mpr ⟨h1, hk'⟩, Finset.mem_filter.mpr ⟨hℋΩ, ℱ, hℱsub, rfl, hlt⟩⟩
  -- For each `γ ∈ [1, k]`, bound `(badAt γ).card / Ω.card ≤ (1 / 2)^γ`.
  have hbadAt_ratio : ∀ γ ∈ Finset.Icc 1 k,
      ((badAt γ).card : ℝ) / (Ω.card : ℝ) ≤ ((1 : ℝ) / 2) ^ γ := by
    intro γ hγmem
    obtain ⟨hγ1, hγk⟩ := Finset.mem_Icc.mp hγmem
    have hγm : γ ≤ m := hγk.trans hm_ge_k
    have hγℓ : γ ≤ ℓ := by omega
    -- Covering `badAt γ` by `(ζ, ℱ, ℋ \ ℱ)`.
    have hcov : badAt γ ⊆
        ((Finset.univ : Finset (Fin ℓ)).powersetCard γ).biUnion fun ζ =>
          ((ζ.powersetCard 3).powersetCard γ).biUnion fun ℱ =>
            ((U \ ℱ).powersetCard (m - γ)).image (ℱ ∪ ·) := by
      intro ℋ hℋ
      obtain ⟨hℋΩ, ℱ, hℱℋ, hℱcard, hbi_lt⟩ := Finset.mem_filter.mp hℋ
      obtain ⟨hℋU, hℋcard⟩ := Finset.mem_powersetCard.mp hℋΩ
      have hbi_le : (ℱ.biUnion id).card ≤ γ := le_of_lt hbi_lt
      have hγ_le_card : γ ≤ Fintype.card (Fin ℓ) := by simpa using hγℓ
      obtain ⟨ζ, hbi_sub, hζcard⟩ := Finset.exists_superset_card_eq hbi_le hγ_le_card
      refine Finset.mem_biUnion.mpr
        ⟨ζ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hζcard⟩, ?_⟩
      have hℱ_in_ζ : ℱ ⊆ ζ.powersetCard 3 := by
        intro H hH
        refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp (hℋU (hℱℋ hH))).2⟩
        intro a ha
        exact hbi_sub (Finset.mem_biUnion.mpr ⟨H, hH, ha⟩)
      refine Finset.mem_biUnion.mpr ⟨ℱ, Finset.mem_powersetCard.mpr ⟨hℱ_in_ζ, hℱcard⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨ℋ \ ℱ, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.union_sdiff_of_subset hℱℋ⟩
      · intro H hH
        obtain ⟨hHℋ, hHnot⟩ := Finset.mem_sdiff.mp hH
        exact Finset.mem_sdiff.mpr ⟨hℋU hHℋ, hHnot⟩
      · rw [Finset.card_sdiff_of_subset hℱℋ, hℋcard, hℱcard]
    have hcard_le : (badAt γ).card ≤
        ℓ.choose γ * (γ.choose 3).choose γ * (ℓ.choose 3 - γ).choose (m - γ) := by
      calc
        (badAt γ).card
            ≤ ∑ ζ ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard γ,
                (((ζ.powersetCard 3).powersetCard γ).biUnion fun ℱ =>
                  ((U \ ℱ).powersetCard (m - γ)).image (ℱ ∪ ·)).card :=
              (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ ζ ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard γ,
              ∑ ℱ ∈ (ζ.powersetCard 3).powersetCard γ,
                (((U \ ℱ).powersetCard (m - γ)).image (ℱ ∪ ·)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ ζ ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard γ,
              ∑ _ℱ ∈ (ζ.powersetCard 3).powersetCard γ,
                (ℓ.choose 3 - γ).choose (m - γ) := by
              refine Finset.sum_le_sum fun ζ hζ => Finset.sum_le_sum fun ℱ hℱ => ?_
              have hℱU : ℱ ⊆ U := by
                intro H hH
                have hHζ := Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp hℱ).1 hH)
                exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hHζ.2⟩
              have hcard_diff : (U \ ℱ).card = ℓ.choose 3 - γ := by
                rw [Finset.card_sdiff_of_subset hℱU, hU_card, (Finset.mem_powersetCard.mp hℱ).2]
              calc
                (((U \ ℱ).powersetCard (m - γ)).image (ℱ ∪ ·)).card
                    ≤ ((U \ ℱ).powersetCard (m - γ)).card := Finset.card_image_le
                _ = (ℓ.choose 3 - γ).choose (m - γ) := by rw [Finset.card_powersetCard, hcard_diff]
        _ = ℓ.choose γ * (γ.choose 3).choose γ * (ℓ.choose 3 - γ).choose (m - γ) := by
              have hinner : ∀ ζ ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard γ,
                  ∑ _ℱ ∈ (ζ.powersetCard 3).powersetCard γ,
                    (ℓ.choose 3 - γ).choose (m - γ) =
                  (γ.choose 3).choose γ * (ℓ.choose 3 - γ).choose (m - γ) := by
                intro ζ hζ
                rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                  Finset.card_powersetCard, (Finset.mem_powersetCard.mp hζ).2]
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
                Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              ring
    -- Apply `Nat.choose_mul` to rewrite the hypergeometric ratio.
    have hmul_id : (ℓ.choose 3).choose m * m.choose γ =
        (ℓ.choose 3).choose γ * (ℓ.choose 3 - γ).choose (m - γ) :=
      Nat.choose_mul hγm
    have hNγ_pos : (0 : ℝ) < ((ℓ.choose 3).choose γ : ℝ) := by
      exact_mod_cast Nat.choose_pos (hγm.trans hm_le_choose3)
    have hΩR_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_pos
    have hratio_eq : ((ℓ.choose 3 - γ).choose (m - γ) : ℝ) / (Ω.card : ℝ) =
        (m.choose γ : ℝ) / ((ℓ.choose 3).choose γ : ℝ) := by
      rw [hΩ_card, div_eq_div_iff (by exact_mod_cast hΩ_card ▸ hΩ_pos.ne') hNγ_pos.ne']
      have hR : ((ℓ.choose 3).choose m : ℝ) * (m.choose γ : ℝ) =
          ((ℓ.choose 3).choose γ : ℝ) * ((ℓ.choose 3 - γ).choose (m - γ) : ℝ) := by
        exact_mod_cast hmul_id
      linarith
    -- Apply `Nat.choose_mul_pow_le` twice to bound the ratio by `(γ / ℓ)^(3γ)`.
    have hch3_le : γ.choose 3 ≤ ℓ.choose 3 := Nat.choose_le_choose 3 hγℓ
    have hstep1 : ((γ.choose 3 : ℝ) / (ℓ.choose 3 : ℝ)) ≤ ((γ : ℝ) / (ℓ : ℝ)) ^ 3 := by
      have h1 : (γ.choose 3 : ℝ) * (ℓ : ℝ) ^ 3 ≤ (ℓ.choose 3 : ℝ) * (γ : ℝ) ^ 3 := by
        exact_mod_cast Nat.choose_mul_pow_le hγℓ 3
      have hℓ3pos : (0 : ℝ) < (ℓ.choose 3 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 3 ≤ ℓ)
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      rw [div_pow, div_le_div_iff₀ hℓ3pos (pow_pos hℓpos 3)]
      linarith [h1]
    have hstep2 : (((γ.choose 3).choose γ : ℝ) / ((ℓ.choose 3).choose γ : ℝ)) ≤
        ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) := by
      have h1 : ((γ.choose 3).choose γ : ℝ) * (ℓ.choose 3 : ℝ) ^ γ ≤
          ((ℓ.choose 3).choose γ : ℝ) * (γ.choose 3 : ℝ) ^ γ := by
        exact_mod_cast Nat.choose_mul_pow_le hch3_le γ
      have hℓ3pos : (0 : ℝ) < (ℓ.choose 3 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 3 ≤ ℓ)
      have h2 : (((γ.choose 3).choose γ : ℝ) / ((ℓ.choose 3).choose γ : ℝ)) ≤
          ((γ.choose 3 : ℝ) / (ℓ.choose 3 : ℝ)) ^ γ := by
        rw [div_pow, div_le_div_iff₀ hNγ_pos (pow_pos hℓ3pos γ)]
        linarith [h1]
      calc
        (((γ.choose 3).choose γ : ℝ) / ((ℓ.choose 3).choose γ : ℝ))
            ≤ ((γ.choose 3 : ℝ) / (ℓ.choose 3 : ℝ)) ^ γ := h2
        _ ≤ (((γ : ℝ) / (ℓ : ℝ)) ^ 3) ^ γ := pow_le_pow_left₀ (by positivity) hstep1 γ
        _ = ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) := (pow_mul _ 3 γ).symm
    -- Combine with `choose_le_exp_pow` on `ℓ.choose γ` and `m.choose γ`.
    have hbad_div : ((badAt γ).card : ℝ) / (Ω.card : ℝ) ≤
        (ℓ.choose γ : ℝ) * (m.choose γ : ℝ) * ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) := by
      have hcR : ((badAt γ).card : ℝ) ≤
          (ℓ.choose γ : ℝ) * ((γ.choose 3).choose γ : ℝ) *
            ((ℓ.choose 3 - γ).choose (m - γ) : ℝ) := by exact_mod_cast hcard_le
      calc
        ((badAt γ).card : ℝ) / (Ω.card : ℝ)
            ≤ (ℓ.choose γ : ℝ) * ((γ.choose 3).choose γ : ℝ) *
                (((ℓ.choose 3 - γ).choose (m - γ) : ℝ) / (Ω.card : ℝ)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcR (le_of_lt hΩR_pos)
        _ = (ℓ.choose γ : ℝ) * (m.choose γ : ℝ) *
              (((γ.choose 3).choose γ : ℝ) / ((ℓ.choose 3).choose γ : ℝ)) := by
              rw [hratio_eq]; ring
        _ ≤ (ℓ.choose γ : ℝ) * (m.choose γ : ℝ) * ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) :=
              mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have hbase : Real.exp 1 ^ 2 * (m : ℝ) * (γ : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / 2 := by
      have hγR : (γ : ℝ) ≤ k := by exact_mod_cast hγk
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hxy : x * (k : ℝ) = y ^ 2 := by
        dsimp only [x, y]
        have h1 : (((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) =
            ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h1]
        have h2 : ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * (k : ℝ) =
            ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h2, ← Real.mul_rpow (by positivity) (by positivity)]
        have h3 : (k : ℝ) * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 = ((k : ℝ) ^ 2 * (n : ℝ)) ^ (2 : ℕ) := by ring
        rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hℓ2_ge : 16 * y ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hℓ_ge 2
        linarith
      have he2 : Real.exp 1 ^ 2 < 8 := by
        have h := Real.exp_one_lt_d9
        have h0 : 0 ≤ Real.exp 1 := by positivity
        nlinarith
      have hnum : Real.exp 1 ^ 2 * (m : ℝ) * (γ : ℝ) ≤ 8 * y ^ 2 := by
        have h1 : (m : ℝ) * (γ : ℝ) ≤ x * (k : ℝ) :=
          mul_le_mul hm_le hγR (by positivity) (by positivity)
        rw [hxy] at h1
        have hy2 : 0 ≤ y ^ 2 := by positivity
        nlinarith
      rw [div_le_iff₀ (pow_pos hℓpos 2)]
      linarith
    calc
      ((badAt γ).card : ℝ) / (Ω.card : ℝ)
          ≤ (ℓ.choose γ : ℝ) * (m.choose γ : ℝ) * ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) := hbad_div
      _ ≤ (Real.exp 1 * (ℓ : ℝ) / (γ : ℝ)) ^ γ * (Real.exp 1 * (m : ℝ) / (γ : ℝ)) ^ γ *
            ((γ : ℝ) / (ℓ : ℝ)) ^ (3 * γ) := by
          have h1 := choose_le_exp_pow ℓ γ hγ1
          have h2 := choose_le_exp_pow m γ hγ1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
      _ = (Real.exp 1 ^ 2 * (m : ℝ) * (γ : ℝ) / (ℓ : ℝ) ^ 2) ^ γ := by
          have hγne : (γ : ℝ) ≠ 0 := by positivity
          have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
          rw [show (3 * γ : ℕ) = γ + γ + γ by omega, pow_add, pow_add, ← mul_pow, ← mul_pow,
            ← mul_pow, ← mul_pow]
          congr 1
          field_simp
      _ ≤ ((1 : ℝ) / 2) ^ γ := pow_le_pow_left₀ (by positivity) hbase γ
  -- Union bound: `bad.card < Ω.card`, hence a good family `ℋ ∈ Ω \ bad` exists.
  have hbad_lt : bad.card < Ω.card := by
    have hΩR_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_pos
    have hratio_lt : (bad.card : ℝ) / (Ω.card : ℝ) < 1 := by
      have h1 : (bad.card : ℝ) ≤ ∑ γ ∈ Finset.Icc 1 k, ((badAt γ).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      calc
        (bad.card : ℝ) / (Ω.card : ℝ)
            ≤ (∑ γ ∈ Finset.Icc 1 k, ((badAt γ).card : ℝ)) / (Ω.card : ℝ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hΩR_pos)
        _ = ∑ γ ∈ Finset.Icc 1 k, ((badAt γ).card : ℝ) / (Ω.card : ℝ) := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ ∑ γ ∈ Finset.Icc 1 k, ((1 : ℝ) / 2) ^ γ := Finset.sum_le_sum hbadAt_ratio
        _ < 1 := sum_half_pow_lt_one k
    have hltR : (bad.card : ℝ) < (Ω.card : ℝ) := (div_lt_one hΩR_pos).mp hratio_lt
    exact_mod_cast hltR
  obtain ⟨ℋ, hℋΩ, hℋnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  obtain ⟨hℋU, hℋcard⟩ := Finset.mem_powersetCard.mp hℋΩ
  refine ⟨m, ℓ, ℋ, hm1, hm_ge_half, hm_le, hℓ_ge, hℓ_le, hℋcard, ?_, ?_⟩
  · intro H hH
    exact (Finset.mem_powersetCard.mp (hℋU hH)).2
  · intro ℱ hℱsub hℱcard
    rw [hasTransversal_iff_hall]
    intro 𝒢 h𝒢sub
    by_cases h𝒢0 : 𝒢.card = 0
    · omega
    · by_contra hlt
      push Not at hlt
      exact hℋnotbad (Finset.mem_filter.mpr
        ⟨hℋΩ, 𝒢, h𝒢sub.trans hℱsub, Nat.pos_of_ne_zero h𝒢0,
          (Finset.card_le_card h𝒢sub).trans hℱcard, hlt⟩)

/-! ### Conjunctive Grid Compression Encoding (`main.tex:590-616, 765-809`) -/

/-- Auxiliary variable space for the conjunctive grid compression encoding (`main.tex:590-616`):
- `L (i, p)`: compressed grid variables (`⌈n / m⌉ × ℓ`),
- `amkAux`: auxiliary variables of the `AtMost_k` encoding on `L`,
- `c j`: column-occupancy indicators (`Fin m`),
- `cp (j, p)`: column-copy indicators (`Σ j : Fin m, {p : Fin ℓ // p ∈ H j}`),
- `amoAux (p, r)`: auxiliary variables of the `AtMostOne` encoding on `{cp (j, p) | p ∈ H j}`. -/
def ConjunctiveGridAux (n m ℓ mL : ℕ) (H : Fin m → Finset (Fin ℓ)) : Type :=
  Fin (((n + m - 1) / m) * ℓ) ⊕
  Fin mL ⊕
  Fin m ⊕
  (Σ j : Fin m, { p : Fin ℓ // p ∈ H j }) ⊕
  (Σ p : Fin ℓ, Fin (Finset.univ.filter fun j : Fin m => p ∈ H j).card)

/-- Grid row index `i ∈ [⌈n/m⌉]` of input `r : Fin n`. -/
private def gridRow {n m : ℕ} (hm : 0 < m) (r : Fin n) : Fin ((n + m - 1) / m) :=
  ⟨r.val / m, by
    have hmul := Nat.div_add_mod (n + m - 1) m
    have hmod : (n + m - 1) % m < m := Nat.mod_lt _ hm
    have hbound : n ≤ m * ((n + m - 1) / m) := by omega
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le r.isLt hbound)⟩

/-- Grid column index `j ∈ [m]` of input `r : Fin n`. -/
private def gridCol {n m : ℕ} (hm : 0 < m) (r : Fin n) : Fin m :=
  ⟨r.val % m, Nat.mod_lt _ hm⟩

private theorem gridRow_col_inj {n m : ℕ} (hm : 0 < m) {r₁ r₂ : Fin n}
    (hr : gridRow hm r₁ = gridRow hm r₂) (hc : gridCol hm r₁ = gridCol hm r₂) : r₁ = r₂ := by
  have h1 : r₁.val / m = r₂.val / m := congrArg Fin.val hr
  have h2 : r₁.val % m = r₂.val % m := congrArg Fin.val hc
  have hd1 := Nat.div_add_mod r₁.val m
  have hd2 := Nat.div_add_mod r₂.val m
  exact Fin.ext (by nlinarith)

/-- Flatten `(i, p) : Fin h × Fin ℓ` into `Fin (h * ℓ)`. -/
private def gridCell {h ℓ : ℕ} (i : Fin h) (p : Fin ℓ) : Fin (h * ℓ) :=
  ⟨i.val * ℓ + p.val, by
    have h1 : (i.val + 1) * ℓ ≤ h * ℓ := Nat.mul_le_mul_right ℓ i.isLt
    have h2 : i.val * ℓ + p.val < i.val * ℓ + ℓ := Nat.add_lt_add_left p.isLt _
    linarith⟩

private theorem gridCell_inj {h ℓ : ℕ} {i₁ i₂ : Fin h} {p₁ p₂ : Fin ℓ}
    (heq : gridCell i₁ p₁ = gridCell i₂ p₂) : i₁ = i₂ ∧ p₁ = p₂ := by
  have hv : i₁.val * ℓ + p₁.val = i₂.val * ℓ + p₂.val := congrArg Fin.val heq
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 p₁)
  have hp1 := p₁.isLt
  have hp2 := p₂.isLt
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (i₁.val + 1) * ℓ ≤ i₂.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      nlinarith
    · have : (i₂.val + 1) * ℓ ≤ i₁.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      nlinarith
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

/-- The **conjunctive grid compression encoding** (`main.tex:590-616`, constraints (6)–(10))
parameterized by `H : Fin m → Finset (Fin ℓ)` and an `AtMost_k` encoding `φL` on the compressed
grid `L` of size `⌈n / m⌉ × ℓ`. -/
noncomputable def conjunctiveGridCNF {n m ℓ mL : ℕ} (hm : 0 < m)
    (H : Fin m → Finset (Fin ℓ))
    (φL : CNF (Fin (((n + m - 1) / m) * ℓ) ⊕ Fin mL)) :
    CNF (Fin n ⊕ ConjunctiveGridAux n m ℓ mL H) :=
  let Lvar (idx : Fin (((n + m - 1) / m) * ℓ)) : Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
    Sum.inr (Sum.inl idx)
  let amkVar (a : Fin mL) : Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
    Sum.inr (Sum.inr (Sum.inl a))
  let cVar (j : Fin m) : Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
    Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
  let cpVar (j : Fin m) (p : Fin ℓ) (hp : p ∈ H j) : Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
    Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨p, hp⟩⟩))))
  let amoVar (p : Fin ℓ) (a : Fin (Finset.univ.filter fun j : Fin m => p ∈ H j).card) :
      Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
    Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩))))
  -- (6) `AtMost_k` on `L`.
  let c6 := φL.relabel (Sum.elim Lvar amkVar)
  -- (7) `M_{i,j} → c_j` (`n` clauses).
  let c7 := (List.finRange n).map fun r => [(Sum.inl r, false), (cVar (gridCol hm r), true)]
  -- (8) `M_{i,j} ∧ copy_{j,p} → L_{i,p}` (`∑_r |H_{col r}|` clauses).
  let c8 := (List.finRange n).flatMap fun r =>
    let j := gridCol hm r
    (H j).attach.toList.map fun p =>
      [(Sum.inl r, false), (cpVar j p.1 p.2, false), (Lvar (gridCell (gridRow hm r) p.1), true)]
  -- (9) `c_j → ⋁_{p ∈ H_j} copy_{j,p}` (`m` clauses).
  let c9 := (List.finRange m).map fun j =>
    (cVar j, false) :: (H j).attach.toList.map fun p => (cpVar j p.1 p.2, true)
  -- (10) `⋀_{p ∈ [ℓ]} AMO({copy_{j,p} | p ∈ H_j})`.
  let c10 := (List.finRange ℓ).flatMap fun p =>
    let invP := Finset.univ.filter fun j : Fin m => p ∈ H j
    let eP : invP ≃ Fin invP.card := invP.equivFin
    let mapP : Fin invP.card ⊕ Fin invP.card → Fin n ⊕ ConjunctiveGridAux n m ℓ mL H :=
      Sum.elim
        (fun t =>
          let jSub := eP.symm t
          cpVar jSub.1 p (Finset.mem_filter.mp jSub.2).2)
        (amoVar p)
    (seqCounterAMO invP.card).relabel mapP
  c6 ++ c7 ++ c8 ++ c9 ++ c10

/-- **Lemma `lem:conjunctivegridcompression1`** (`main.tex:765-773`):
The conjunctive grid compression encoding is unsatisfiable whenever more than `k` input variables
are set to `true`. -/
theorem lem_conjunctive_grid_compression_unsat
    {k n m ℓ mL : ℕ} (hm : 0 < m) (H : Fin m → Finset (Fin ℓ))
    {φL : CNF (Fin (((n + m - 1) / m) * ℓ) ⊕ Fin mL)}
    (hL : Encodes (atMostK k (((n + m - 1) / m) * ℓ)) φL)
    {τ : Fin n → Bool} (hgt : k < (Finset.univ.filter fun r : Fin n => τ r = true).card)
    (σ : ConjunctiveGridAux n m ℓ mL H → Bool) :
    (conjunctiveGridCNF hm H φL).eval (Sum.elim τ σ) = false := by
  classical
  cases hev : (conjunctiveGridCNF hm H φL).eval (Sum.elim τ σ)
  · rfl
  · exfalso
    let σAll := Sum.elim τ σ
    simp only [conjunctiveGridCNF, CNF.eval_append, Bool.and_eq_true] at hev
    obtain ⟨⟨⟨⟨hs6, hs7⟩, hs8⟩, hs9⟩, hs10⟩ := hev
    let T : Finset (Fin n) := Finset.univ.filter fun r => τ r = true
    -- By (7), `c_{col r} = true` for every `r ∈ T`.
    have hc_true : ∀ r ∈ T,
        σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inl (gridCol hm r))))) = true := by
      intro r hr
      have hτr : τ r = true := (Finset.mem_filter.mp hr).2
      have hcl := (CNF.eval_eq_true_iff _ _).mp hs7 _
        (List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [hτr] at hval
      · simpa using hval
    -- By (9), for every `r ∈ T`, there exists `p ∈ H (gridCol hm r)` with `cp_{col r, p} = true`.
    have hcp_ex : ∀ r ∈ T, ∃ (p : Fin ℓ) (hp : p ∈ H (gridCol hm r)),
        σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨gridCol hm r, ⟨p, hp⟩⟩))))) = true := by
      intro r hr
      have hcr := hc_true r hr
      have hcl := (CNF.eval_eq_true_iff _ _).mp hs9 _
        (List.mem_map.mpr ⟨gridCol hm r, List.mem_finRange _, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      rcases List.mem_cons.mp hl with rfl | hl'
      · change σAll _ = false at hval
        rw [hcr] at hval
        exact Bool.noConfusion hval
      · obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hl'
        exact ⟨p, hp, by simpa using hval⟩
    -- Pick a target column `pOf j` for each occupied column `j`.
    have hcp_col : ∀ j : Fin m,
        σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = true →
        ∃ (p : Fin ℓ) (hp : p ∈ H j),
          σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨p, hp⟩⟩))))) = true := by
      intro j hcj
      have hcl := (CNF.eval_eq_true_iff _ _).mp hs9 _
        (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      rcases List.mem_cons.mp hl with rfl | hl'
      · change σAll _ = false at hval
        rw [hcj] at hval
        exact Bool.noConfusion hval
      · obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hl'
        exact ⟨p, hp, by simpa using hval⟩
    -- By (10), if `cp_{j₁, p} = true` and `cp_{j₂, p} = true`, then `j₁ = j₂`.
    have hcp_inj : ∀ {j₁ j₂ : Fin m} {p : Fin ℓ} (hp₁ : p ∈ H j₁) (hp₂ : p ∈ H j₂),
        σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j₁, ⟨p, hp₁⟩⟩))))) = true →
        σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j₂, ⟨p, hp₂⟩⟩))))) = true →
        j₁ = j₂ := by
      intro j₁ j₂ p hp₁ hp₂ h1 h2
      have hsp := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs10 p (List.mem_finRange _)
      rw [CNF.eval_relabel] at hsp
      let invP := Finset.univ.filter fun j : Fin m => p ∈ H j
      let eP : invP ≃ Fin invP.card := invP.equivFin
      have hamo : atMostOne invP.card (fun t =>
          σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            ⟨(eP.symm t).1, ⟨p, (Finset.mem_filter.mp (eP.symm t).2).2⟩⟩)))))) = true := by
        refine (encodes_iff.mp (encodes_seqCounterAMO invP.card) _).mpr
          ⟨fun a => σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩))))), ?_⟩
        have hcomp :
            Sum.elim
              (fun t => σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
                ⟨(eP.symm t).1, ⟨p, (Finset.mem_filter.mp (eP.symm t).2).2⟩⟩))))))
              (fun a => σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩)))))) =
            σAll ∘ Sum.elim
              (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
                ⟨(eP.symm t).1, ⟨p, (Finset.mem_filter.mp (eP.symm t).2).2⟩⟩)))))
              (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩))))) := by
          funext v; cases v <;> rfl
        rwa [hcomp]
      let t₁ : Fin invP.card := eP ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩⟩
      let t₂ : Fin invP.card := eP ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩⟩
      have ht1_eq : eP.symm t₁ = ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩⟩ :=
        eP.symm_apply_apply _
      have ht2_eq : eP.symm t₂ = ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩⟩ :=
        eP.symm_apply_apply _
      have ht1 : σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          ⟨(eP.symm t₁).1, ⟨p, (Finset.mem_filter.mp (eP.symm t₁).2).2⟩⟩))))) = true := by
        rw [ht1_eq]; exact h1
      have ht2 : σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          ⟨(eP.symm t₂).1, ⟨p, (Finset.mem_filter.mp (eP.symm t₂).2).2⟩⟩))))) = true := by
        rw [ht2_eq]; exact h2
      have hteq : t₁ = t₂ := (atMostOne_eq_true_iff.mp hamo) t₁ t₂ ht1 ht2
      exact congrArg Subtype.val (eP.injective hteq)
    -- Choose `pOf r` for each `r ∈ T` via `hcp_ex` (depending only on `gridCol hm r`).
    let pickP (j : Fin m) : Fin ℓ :=
      if h : σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = true then
        Classical.choose (hcp_col j h)
      else ⟨0, by
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt)
        obtain ⟨p₀, -, -⟩ := hcp_ex r₀ hr₀
        exact Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 p₀)⟩
    have hpick_spec : ∀ r ∈ T,
        ∃ hp : pickP (gridCol hm r) ∈ H (gridCol hm r),
          σAll (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            ⟨gridCol hm r, ⟨pickP (gridCol hm r), hp⟩⟩))))) = true := by
      intro r hr
      have hcr := hc_true r hr
      have heq : pickP (gridCol hm r) = Classical.choose (hcp_col (gridCol hm r) hcr) := by
        simp [pickP, hcr]
      rw [heq]
      exact Classical.choose_spec (hcp_col (gridCol hm r) hcr)
    -- Map `r ∈ T` injectively to `gridCell (gridRow hm r) (pickP (gridCol hm r))` with `L = true`.
    let target (r : Fin n) : Fin (((n + m - 1) / m) * ℓ) :=
      gridCell (gridRow hm r) (pickP (gridCol hm r))
    have htarget_true : ∀ r ∈ T, σAll (Sum.inr (Sum.inl (target r))) = true := by
      intro r hr
      have hτr : τ r = true := (Finset.mem_filter.mp hr).2
      obtain ⟨hp, hcp⟩ := hpick_spec r hr
      have hs8r := (CNF.eval_flatMap_eq_true_iff _ _ _).mp hs8 r (List.mem_finRange _)
      have hmem_p : (⟨pickP (gridCol hm r), hp⟩ : {p : Fin ℓ // p ∈ H (gridCol hm r)}) ∈
          (H (gridCol hm r)).attach.toList :=
        Finset.mem_toList.mpr (Finset.mem_attach _ _)
      have hcl := (CNF.eval_eq_true_iff _ _).mp hs8r _ (List.mem_map.mpr ⟨_, hmem_p, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hval⟩ := hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [hτr] at hval
      · change σAll _ = false at hval
        rw [hcp] at hval
        exact Bool.noConfusion hval
      · simpa [target] using hval
    have htarget_inj : Set.InjOn target (T : Set (Fin n)) := by
      intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨hrow, hcolP⟩ := gridCell_inj heq
      obtain ⟨hp₁, hcp₁⟩ := hpick_spec r₁ hr₁
      obtain ⟨hp₂, hcp₂⟩ := hpick_spec r₂ hr₂
      generalize pickP (gridCol hm r₁) = p₁ at hp₁ hcp₁ hcolP
      generalize pickP (gridCol hm r₂) = p₂ at hp₂ hcp₂ hcolP
      subst hcolP
      have hcol : gridCol hm r₁ = gridCol hm r₂ := hcp_inj hp₁ hp₂ hcp₁ hcp₂
      exact gridRow_col_inj hm hrow hcol
    -- Contradict (6): `L` satisfies `AtMost_k`.
    have hL_amk : atMostK k (((n + m - 1) / m) * ℓ) (fun idx => σAll (Sum.inr (Sum.inl idx))) =
        true := by
      refine (encodes_iff.mp hL _).mpr ⟨fun a => σAll (Sum.inr (Sum.inr (Sum.inl a))), ?_⟩
      rw [CNF.eval_relabel] at hs6
      have hcomp :
          Sum.elim (fun idx => σAll (Sum.inr (Sum.inl idx)))
            (fun a => σAll (Sum.inr (Sum.inr (Sum.inl a)))) =
          σAll ∘ Sum.elim (fun idx => Sum.inr (Sum.inl idx))
            (fun a => Sum.inr (Sum.inr (Sum.inl a))) := by
        funext v; cases v <;> rfl
      rwa [hcomp]
    have hL_le := atMostK_eq_true_iff.mp hL_amk
    have hsub : T.image target ⊆
        Finset.univ.filter fun idx : Fin (((n + m - 1) / m) * ℓ) =>
          σAll (Sum.inr (Sum.inl idx)) = true := by
      intro idx hidx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hidx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htarget_true r hr⟩
    have hT_le : T.card ≤ k := by
      calc
        T.card = (T.image target).card := (Finset.card_image_of_injOn htarget_inj).symm
        _ ≤ (Finset.univ.filter fun idx => σAll (Sum.inr (Sum.inl idx)) = true).card :=
          Finset.card_le_card hsub
        _ ≤ k := hL_le
    change k < T.card at hgt
    omega

/-- **Theorem `thm:conjunctive-compression`** (`main.tex:210-212, 778-809`):
There exists a universal constant `C > 0` such that for all `k ≥ 1` and `n : ℕ`, there is a CNF
encoding of `AtMost_k(x₁, ..., xₙ)` using at most `4n + C · (k n²)^{1/3}` clauses and at most
`C · (k n²)^{1/3}` auxiliary variables. -/
theorem thm_conjunctive_compression :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, 1 ≤ k →
      ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
        Encodes (atMostK k n) φ ∧
        (φ.length : ℝ) ≤ 4 * (n : ℝ) + C * ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ∧
        (m : ℝ) ≤ C * ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
  classical
  refine ⟨400, by norm_num, fun k n hk => ?_⟩
  by_cases hnk : n ≤ k
  · -- Trivial regime `n ≤ k`: `AtMost_k` holds identically, so the empty CNF encodes it.
    refine ⟨0, [], ?_, ?_, ?_⟩
    · rw [encodes_iff]
      intro τ
      rw [atMostK_eq_true_iff]
      have hle : (Finset.univ.filter fun i : Fin n => τ i = true).card ≤ k :=
        (Finset.card_filter_le _ _).trans (by simpa using hnk)
      simp [hle]
    · simp only [List.length_nil, Nat.cast_zero]; positivity
    · simp only [Nat.cast_zero]; positivity
  · -- Main regime `1 ≤ k < n`: apply `lem_hall` and `conjunctiveGridCNF`.
    have hkn : k ≤ n := by omega
    obtain ⟨m, ℓ, ℋ, hm1, hm_ge, hm_le, hℓ_ge, hℓ_le, hℋcard, hℋ3, hℋhall⟩ := lem_hall hk hkn
    have hm0 : 0 < m := hm1
    let eH : Fin m ≃ ℋ := (ℋ.equivFin.trans (finCongr hℋcard)).symm
    let H : Fin m → Finset (Fin ℓ) := fun j => (eH j).1
    have hH_card3 : ∀ j : Fin m, (H j).card = 3 := fun j => hℋ3 (eH j).1 (eH j).2
    have hH_inj : Function.Injective H := fun j₁ j₂ h => eH.injective (Subtype.ext h)
    let h := (n + m - 1) / m
    obtain ⟨mL, φL, hEncL, hclL, hmL⟩ := exists_linear_amk_encoding k (h * ℓ)
    let φRaw := conjunctiveGridCNF hm0 H φL
    -- Prove `Encodes (atMostK k n) φRaw`.
    have hEncRaw : Encodes (atMostK k n) φRaw := by
      rw [encodes_iff]
      intro τ
      constructor
      · intro hamk
        have hTcard : (Finset.univ.filter fun r : Fin n => τ r = true).card ≤ k :=
          atMostK_eq_true_iff.mp hamk
        let T : Finset (Fin n) := Finset.univ.filter fun r => τ r = true
        let occCols : Finset (Fin m) := T.image (gridCol hm0)
        let ℱ : Finset (Finset (Fin ℓ)) := occCols.image H
        have hℱsub : ℱ ⊆ ℋ := by
          intro S hS
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hS
          exact (eH j).2
        have hℱcard : ℱ.card ≤ k :=
          Finset.card_image_le.trans (Finset.card_image_le.trans hTcard)
        obtain ⟨tr, htr_inj, htr_mem⟩ := hℋhall ℱ hℱsub hℱcard
        -- For each `j ∈ occCols`, pick `pOf j := tr ⟨H j, _⟩ ∈ H j` injectively.
        let cpVal (j : Fin m) (p : Fin ℓ) : Bool :=
          if hj : j ∈ occCols then
            decide (p = tr ⟨H j, Finset.mem_image_of_mem _ hj⟩)
          else false
        let cVal (j : Fin m) : Bool := decide (j ∈ occCols)
        let LVal (idx : Fin (h * ℓ)) : Bool :=
          decide (∃ r ∈ T, ∃ hj : gridCol hm0 r ∈ occCols,
            gridCell (gridRow hm0 r) (tr ⟨H (gridCol hm0 r), Finset.mem_image_of_mem _ hj⟩) = idx)
        -- Check `LVal` has at most `k` true entries.
        have hL_ok : atMostK k (h * ℓ) LVal = true := by
          rw [atMostK_eq_true_iff]
          let g (r : Fin n) : Fin (h * ℓ) :=
            if hr : r ∈ T then
              gridCell (gridRow hm0 r)
                (tr ⟨H (gridCol hm0 r), Finset.mem_image_of_mem _
                  (Finset.mem_image_of_mem _ hr)⟩)
            else ⟨0, by
              have hpos : 0 < h * ℓ := by
                have h1 : 1 ≤ h := Nat.div_pos (by omega) hm0
                have h2 : 1 ≤ ℓ := by
                  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
                    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
                    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
                    have : (0 : ℝ) < 4 * ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
                    linarith
                  have : 0 < ℓ := by exact_mod_cast hℓpos
                  omega
                exact Nat.mul_pos h1 h2
              exact hpos⟩
          have hsub :
              (Finset.univ.filter fun idx : Fin (h * ℓ) => LVal idx = true) ⊆ T.image g := by
            intro idx hidx
            have hL := (Finset.mem_filter.mp hidx).2
            simp only [LVal, decide_eq_true_eq] at hL
            obtain ⟨r, hr, hj, rfl⟩ := hL
            exact Finset.mem_image.mpr ⟨r, hr, by simp [g, hr]⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hTcard)
        obtain ⟨σL, hσL⟩ := (encodes_iff.mp hEncL LVal).mp hL_ok
        -- For each `p : Fin ℓ`, at most one `j ∈ invP` has `cpVal j p = true` since `tr` is inj.
        have hamo_ok : ∀ p : Fin ℓ,
            let invP := Finset.univ.filter fun j : Fin m => p ∈ H j
            let eP : invP ≃ Fin invP.card := invP.equivFin
            atMostOne invP.card (fun t => cpVal (eP.symm t).1 p) = true := by
          intro p invP eP
          rw [atMostOne_eq_true_iff]
          intro t₁ t₂ h1 h2
          simp only [cpVal] at h1 h2
          split_ifs at h1 with hj₁
          split_ifs at h2 with hj₂
          simp only [decide_eq_true_eq] at h1 h2
          have htr_eq : (⟨H (eP.symm t₁).1, Finset.mem_image_of_mem _ hj₁⟩ : ℱ) =
              ⟨H (eP.symm t₂).1, Finset.mem_image_of_mem _ hj₂⟩ :=
            htr_inj (h1.symm.trans h2)
          have hjeq : (eP.symm t₁).1 = (eP.symm t₂).1 :=
            hH_inj (congrArg (Subtype.val : ℱ → Finset (Fin ℓ)) htr_eq)
          exact eP.symm.injective (Subtype.ext hjeq)
        have hexAMO : ∀ p : Fin ℓ,
            let invP := Finset.univ.filter fun j : Fin m => p ∈ H j
            let eP : invP ≃ Fin invP.card := invP.equivFin
            ∃ σ : Fin invP.card → Bool,
              (seqCounterAMO invP.card).eval
                (Sum.elim (fun t => cpVal (eP.symm t).1 p) σ) = true := fun p =>
          (encodes_iff.mp (encodes_seqCounterAMO _) _).mp (hamo_ok p)
        choose σAMO hσAMO using hexAMO
        let σAux : ConjunctiveGridAux n m ℓ mL H → Bool := fun x =>
          match x with
          | Sum.inl idx => LVal idx
          | Sum.inr (Sum.inl a) => σL a
          | Sum.inr (Sum.inr (Sum.inl j)) => cVal j
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨p, _⟩⟩))) => cpVal j p
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩))) => σAMO p a
        refine ⟨σAux, ?_⟩
        let σAll := Sum.elim τ σAux
        simp only [φRaw, conjunctiveGridCNF, CNF.eval_append, Bool.and_eq_true]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · -- (6)
          rw [CNF.eval_relabel]
          have hcomp : σAll ∘ Sum.elim (fun idx => Sum.inr (Sum.inl idx))
              (fun a => Sum.inr (Sum.inr (Sum.inl a))) = Sum.elim LVal σL := by
            funext v; cases v <;> rfl
          rwa [hcomp]
        · -- (7)
          rw [CNF.eval_eq_true_iff]
          intro cl hcl
          obtain ⟨r, -, rfl⟩ := List.mem_map.mp hcl
          rw [Clause.eval_eq_true_iff]
          cases hτr : τ r with
          | false => exact ⟨(Sum.inl r, false), by simp, by simp [hτr]⟩
          | true =>
            refine ⟨(Sum.inr (Sum.inr (Sum.inr (Sum.inl (gridCol hm0 r)))), true), by simp, ?_⟩
            have hrT : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτr⟩
            change cVal (gridCol hm0 r) = true
            simp only [cVal, decide_eq_true_eq]
            exact Finset.mem_image_of_mem _ hrT
        · -- (8)
          rw [CNF.eval_flatMap_eq_true_iff]
          intro r _
          rw [CNF.eval_eq_true_iff]
          intro cl hcl
          obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hcl
          rw [Clause.eval_eq_true_iff]
          cases hτr : τ r with
          | false => exact ⟨(Sum.inl r, false), by simp, by simp [hτr]⟩
          | true =>
            have hrT : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτr⟩
            have hj : gridCol hm0 r ∈ occCols := Finset.mem_image_of_mem _ hrT
            by_cases hp_eq : p = tr ⟨H (gridCol hm0 r), Finset.mem_image_of_mem _ hj⟩
            · refine ⟨(Sum.inr (Sum.inl (gridCell (gridRow hm0 r) p)), true), by simp, ?_⟩
              change LVal (gridCell (gridRow hm0 r) p) = true
              simp only [LVal, decide_eq_true_eq]
              exact ⟨r, hrT, hj, hp_eq ▸ rfl⟩
            · refine ⟨(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨gridCol hm0 r, ⟨p, hp⟩⟩)))),
                  false), by simp, ?_⟩
              change cpVal (gridCol hm0 r) p = false
              simp [cpVal, hj, hp_eq]
        · -- (9)
          rw [CNF.eval_eq_true_iff]
          intro cl hcl
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hcl
          rw [Clause.eval_eq_true_iff]
          by_cases hj : j ∈ occCols
          · let p₀ : Fin ℓ := tr ⟨H j, Finset.mem_image_of_mem _ hj⟩
            have hp₀ : p₀ ∈ H j := htr_mem ⟨H j, Finset.mem_image_of_mem _ hj⟩
            refine ⟨(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, ⟨p₀, hp₀⟩⟩)))), true),
              List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨⟨p₀, hp₀⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩), ?_⟩
            change cpVal j p₀ = true
            simp [cpVal, hj, p₀]
          · refine ⟨(Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), false), by simp, ?_⟩
            change cVal j = false
            simp [cVal, hj]
        · -- (10)
          rw [CNF.eval_flatMap_eq_true_iff]
          intro p _
          rw [CNF.eval_relabel]
          let invP := Finset.univ.filter fun j : Fin m => p ∈ H j
          let eP : invP ≃ Fin invP.card := invP.equivFin
          have hcomp :
              σAll ∘ Sum.elim
                (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
                  ⟨(eP.symm t).1, ⟨p, (Finset.mem_filter.mp (eP.symm t).2).2⟩⟩)))))
                (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩))))) =
              Sum.elim (fun t => cpVal (eP.symm t).1 p) (σAMO p) := by
            funext v; cases v <;> rfl
          rw [hcomp]
          exact hσAMO p
      · -- Soundness: direct application of `lem_conjunctive_grid_compression_unsat`!
        rintro ⟨σ, hσ⟩
        rw [atMostK_eq_true_iff]
        by_contra hgt
        push Not at hgt
        have hfalse := lem_conjunctive_grid_compression_unsat hm0 H hEncL hgt σ
        rw [hσ] at hfalse
        exact Bool.noConfusion hfalse
    -- Package `ConjunctiveGridAux` into `Fin mTot`.
    let instF : Fintype (ConjunctiveGridAux n m ℓ mL H) := by
      unfold ConjunctiveGridAux; infer_instance
    let mTot := @Fintype.card (ConjunctiveGridAux n m ℓ mL H) instF
    let eAux : ConjunctiveGridAux n m ℓ mL H ≃ Fin mTot :=
      @Fintype.equivFin (ConjunctiveGridAux n m ℓ mL H) instF
    let φ : CNF (Fin n ⊕ Fin mTot) := relabelEnc (Equiv.refl (Fin n)) eAux φRaw
    have hEnc : Encodes (atMostK k n) φ :=
      encodes_relabelEnc (Equiv.refl (Fin n)) eAux hEncRaw
    -- Double-counting identity `∑ p : Fin ℓ, (invP p).card = 3 * m`.
    have hsum_inv : ∑ p : Fin ℓ, (Finset.univ.filter fun j : Fin m => p ∈ H j).card = 3 * m := by
      calc
        ∑ p : Fin ℓ, (Finset.univ.filter fun j : Fin m => p ∈ H j).card
            = ∑ p : Fin ℓ, ∑ j : Fin m, if p ∈ H j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ j : Fin m, ∑ p : Fin ℓ, if p ∈ H j then 1 else 0 := Finset.sum_comm
        _ = ∑ j : Fin m, (H j).card := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext p; simp
        _ = 3 * m := by simp [hH_card3, mul_comm]
    -- Count clauses of `φRaw`.
    have hcl_nat : φ.length ≤ 4 * n + 16 * (h * ℓ) + 10 * m := by
      rw [length_relabelEnc]
      simp only [φRaw, conjunctiveGridCNF, List.length_append, CNF.relabel, List.length_map,
        List.length_finRange]
      have h8 : ((List.finRange n).flatMap fun r =>
          ((H (gridCol hm0 r)).attach.toList.map fun p =>
            ([(Sum.inl r, false),
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨gridCol hm0 r, ⟨p.1, p.2⟩⟩)))), false),
              (Sum.inr (Sum.inl (gridCell (gridRow hm0 r) p.1)), true)] :
              Clause (Fin n ⊕ ConjunctiveGridAux n m ℓ mL H)))).length = 3 * n := by
        rw [List.length_flatMap]
        have heach : ∀ r ∈ List.finRange n,
            ((H (gridCol hm0 r)).attach.toList.map fun p =>
              ([(Sum.inl r, false),
                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨gridCol hm0 r, ⟨p.1, p.2⟩⟩)))),
                  false),
                (Sum.inr (Sum.inl (gridCell (gridRow hm0 r) p.1)), true)] :
                Clause (Fin n ⊕ ConjunctiveGridAux n m ℓ mL H))).length = 3 := by
          intro r _
          rw [List.length_map, Finset.length_toList, Finset.card_attach, hH_card3]
        rw [List.map_congr_left heach]
        simp [mul_comm]
      have h10_gen :
          ∀ (f : (p : Fin ℓ) →
              Fin (Finset.univ.filter fun j : Fin m => p ∈ H j).card ⊕
                Fin (Finset.univ.filter fun j : Fin m => p ∈ H j).card →
              Fin n ⊕ ConjunctiveGridAux n m ℓ mL H),
          ((List.finRange ℓ).flatMap fun p =>
            (seqCounterAMO (Finset.univ.filter fun j : Fin m => p ∈ H j).card).map
              (Clause.relabel (f p))).length ≤ 9 * m := by
        intro f
        rw [List.length_flatMap]
        calc
          ((List.finRange ℓ).map fun p =>
              ((seqCounterAMO (Finset.univ.filter fun j : Fin m => p ∈ H j).card).map
                (Clause.relabel (f p))).length).sum
              ≤ ((List.finRange ℓ).map fun p =>
                  3 * (Finset.univ.filter fun j : Fin m => p ∈ H j).card).sum :=
                List.sum_le_sum fun p _ => by
                  rw [List.length_map]; exact length_seqCounterAMO_le _
          _ = ∑ p : Fin ℓ, 3 * (Finset.univ.filter fun j : Fin m => p ∈ H j).card := by
                rw [← Fin.sum_univ_def]
          _ = 3 * ∑ p : Fin ℓ, (Finset.univ.filter fun j : Fin m => p ∈ H j).card := by
                rw [← Finset.mul_sum]
          _ = 9 * m := by rw [hsum_inv]; ring
      have h10 := h10_gen fun p => Sum.elim
        (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          ⟨((Finset.univ.filter fun j : Fin m => p ∈ H j).equivFin.symm t).1,
           ⟨p, (Finset.mem_filter.mp
              ((Finset.univ.filter fun j : Fin m => p ∈ H j).equivFin.symm t).2).2⟩⟩)))))
        (fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, a⟩)))))
      omega
    -- Count auxiliary variables `mTot`.
    have hm_nat : mTot ≤ 4 * (h * ℓ) + 7 * m := by
      have hcard : mTot = h * ℓ + mL + m + (∑ j : Fin m, (H j).card) +
          (∑ p : Fin ℓ, (Finset.univ.filter fun j : Fin m => p ∈ H j).card) := by
        change Fintype.card
          (Fin (h * ℓ) ⊕ Fin mL ⊕ Fin m ⊕ (Σ j : Fin m, { p : Fin ℓ // p ∈ H j }) ⊕
            (Σ p : Fin ℓ, Fin (Finset.univ.filter fun j : Fin m => p ∈ H j).card)) = _
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe]
        omega
      have hsum3 : ∑ j : Fin m, (H j).card = 3 * m := by simp [hH_card3, mul_comm]
      omega
    -- Bound `(h * ℓ : ℝ) ≤ 24 * (k n²)^{1/3}`.
    have hhl_le : ((h * ℓ : ℕ) : ℝ) ≤ 24 * ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
      let X : ℝ := ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3)
      let Y : ℝ := ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3)
      have hXpos : 0 < X := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans hkn)
        positivity
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
      have hh_le : (h : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
        have h1 : h * m ≤ n + m - 1 := Nat.div_mul_le_self _ _
        have h2 : (h : ℝ) * (m : ℝ) ≤ (n : ℝ) + (m : ℝ) := by
          have : h * m ≤ n + m := by omega
          exact_mod_cast this
        rw [le_iff_lt_or_eq] at h2
        have hdiv : (h : ℝ) ≤ ((n : ℝ) + (m : ℝ)) / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by
          rcases h2 with hlt | heq <;> linarith)
        rw [add_div, div_self hmpos.ne'] at hdiv
        exact hdiv
      have hY_le_X : Y ≤ X := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have hkR : (0 : ℝ) ≤ k := by positivity
        have hnR : (0 : ℝ) ≤ n := by positivity
        have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hkn_mul : (k : ℝ) * (k : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hknR hkR
        have h3 := mul_le_mul_of_nonneg_right hkn_mul hnR
        nlinarith
      have hnY_div_X : (n : ℝ) * Y / X = X := by
        rw [div_eq_iff hXpos.ne']
        dsimp only [X, Y]
        have h1 : ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) *
            ((k : ℝ) * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 3) =
            ((k : ℝ) * (n : ℝ) ^ 2) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add (by
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            have : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans hkn)
            positivity)]
          norm_num
        rw [h1]
        have h2 : (n : ℝ) * ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3) =
            ((n : ℝ) ^ 3) ^ ((1 : ℝ) / 3) * ((k : ℝ) ^ 2 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h2, ← Real.mul_rpow (by positivity) (by positivity)]
        have h3 : (n : ℝ) ^ 3 * ((k : ℝ) ^ 2 * (n : ℝ)) =
            ((k : ℝ) * (n : ℝ) ^ 2) ^ (2 : ℕ) := by ring
        rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hnm_le : (n : ℝ) / (m : ℝ) * (ℓ : ℝ) ≤ 16 * X := by
        have h1 : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / (X / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge
        calc
          (n : ℝ) / (m : ℝ) * (ℓ : ℝ) ≤ ((n : ℝ) / (X / 2)) * (8 * Y) :=
            mul_le_mul h1 hℓ_le (by positivity) (by positivity)
          _ = 16 * ((n : ℝ) * Y / X) := by ring
          _ = 16 * X := by rw [hnY_div_X]
      calc
        ((h * ℓ : ℕ) : ℝ) = (h : ℝ) * (ℓ : ℝ) := by push_cast; rfl
        _ ≤ ((n : ℝ) / (m : ℝ) + 1) * (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right hh_le (by positivity)
        _ = (n : ℝ) / (m : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) := by ring
        _ ≤ 16 * X + 8 * X := by linarith
        _ = 24 * X := by ring
    have hclR : (φ.length : ℝ) ≤ 4 * (n : ℝ) + 16 * ((h * ℓ : ℕ) : ℝ) + 10 * (m : ℝ) := by
      exact_mod_cast hcl_nat
    have hmR : (mTot : ℝ) ≤ 4 * ((h * ℓ : ℕ) : ℝ) + 7 * (m : ℝ) := by
      exact_mod_cast hm_nat
    refine ⟨mTot, φ, hEnc, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2603_28954
