module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.MainFPTAS
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Linear Matroid Parity: 2-Cover Duality and Nested Decomposition (§4.1)

Formalizes the 2-cover duality theorem (**Theorem 4.1**, `main.tex:1016-1020`), the sharp repaired
nested 2-cover decomposition (**Lemma 4.2**, `main.tex:1022-1068`), two public Case-1
counterexamples for the literal strict-inequality and zero-weight wording in `main.tex:1025-1035`,
and affine decomposition of the Busemann objective on nested half-pair decompositions, from Hiroshi
Hirai, *Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.IsTwoCover`: nested 2-cover pair `(X, Y)` satisfying `X ≤ Y` and
  `dim (S_k ⊓ X) + dim (S_k ⊓ Y) ≥ 2` for all `k`.
* `Papers.arxiv_2608_13972.halfPairInd`: half-sum indicator `(1_{[α]} + 1_{[β]}) / 2`.

## Main results

* `Papers.arxiv_2608_13972.lemma_4_2_strict_lt_false`: counterexample showing literal strict
  inequality `α₁ < β₁` in `main.tex:1029` fails on feasible `p = (4/5, 2/5)` in `K^2`.
* `Papers.arxiv_2608_13972.lemma_4_2_zero_weight_false`: counterexample showing literal `ρ_i ≥ 0`
  in `main.tex:1029` allows a zero-weight pair `(X_{α_i}, X_{β_i})` that is not a 2-cover.
* `Papers.arxiv_2608_13972.exists_twoCover_decomposition`: sharp repaired **Lemma 4.2**
  (`α_i ≤ β_i`, `0 < ρ_i`, nested, convex combination of 2-covers).
* `Papers.arxiv_2608_13972.theorem_twoCover_duality`: **Theorem 4.1** (`main.tex:1016-1020`).
* `Papers.arxiv_2608_13972.two_mul_tauStarUnweighted_eq_nat`: half-integrality of `τ*`.
* `Papers.arxiv_2608_13972.four_mul_tauStar_eq_nat_of_half_int_cap`: quarter-integrality of
  `τ*_{1, u}` for `u_k ∈ {0, 1/2, 1}`.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

/-! ### 2-covers and basic duality lower bound -/

section TwoCoverBasic

variable {K : Type*} [Field K] {n m : ℕ}

/-- A nested *2-cover* `(X, Y)` for `S_1, …, S_m ⊆ K^n` (`main.tex:1009-1015`): `X ≤ Y` and
`(dim (S_k ⊓ X) + dim (S_k ⊓ Y)) / 2 ≥ 1` (equivalently `≥ 2`) for every `k`. -/
@[expose]
def IsTwoCover (S : Fin m → Submodule K (Fin n → K))
    (X Y : Submodule K (Fin n → K)) : Prop :=
  X ≤ Y ∧ ∀ k : Fin m,
    2 ≤ Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) +
      Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K))

theorem isTwoCover_iff_half (S : Fin m → Submodule K (Fin n → K))
    (X Y : Submodule K (Fin n → K)) :
    IsTwoCover S X Y ↔ X ≤ Y ∧ ∀ k : Fin m,
      (1 : ℝ) ≤ (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) / 2 +
        (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) / 2 := by
  constructor
  · rintro ⟨hXY, hcov⟩
    refine ⟨hXY, fun k => ?_⟩
    have h2 : (2 : ℝ) ≤ (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) := by
      exact_mod_cast hcov k
    linarith
  · rintro ⟨hXY, hcov⟩
    refine ⟨hXY, fun k => ?_⟩
    have h2 : (2 : ℝ) ≤ ((Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) +
        Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℕ) : ℝ) := by
      push_cast; linarith [hcov k]
    exact_mod_cast h2

/-- Any 2-cover `(X, Y)` induces a fractional hitting subspace `(1/2) X + (1/2) Y` of objective
`(dim X + dim Y) / 2`, yielding `τ* ≤ (dim X + dim Y) / 2`. -/
theorem tauStarUnweighted_le_of_isTwoCover {S : Fin m → Submodule K (Fin n → K)}
    {X Y : Submodule K (Fin n → K)} (hXY : IsTwoCover S X Y) :
    tauStarUnweighted S ≤
      ((Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ)) / 2 := by
  classical
  let lam : Submodule K (Fin n → K) →₀ ℝ :=
    Finsupp.single X (1 / 2 : ℝ) + Finsupp.single Y (1 / 2 : ℝ)
  have hsum_lam : ∀ f : Submodule K (Fin n → K) → ℝ,
      ∑ Z ∈ lam.support, lam Z * f Z = (f X + f Y) / 2 := fun f => by
    have hadd : ∑ Z ∈ lam.support, lam Z * f Z =
        (Finsupp.single X (1 / 2 : ℝ)).sum (fun Z r => r * f Z) +
        (Finsupp.single Y (1 / 2 : ℝ)).sum (fun Z r => r * f Z) := by
      simpa [Finsupp.sum, lam] using Finsupp.sum_add_index' (f := Finsupp.single X (1 / 2 : ℝ))
        (g := Finsupp.single Y (1 / 2 : ℝ)) (h := fun Z r => r * f Z)
        (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    rw [hadd, Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    ring
  have hlam_nn : ∀ Z, 0 ≤ lam Z := fun Z => by
    dsimp only [lam]
    rw [Finsupp.add_apply]
    have h1 : 0 ≤ Finsupp.single X (1 / 2 : ℝ) Z := by
      by_cases h : X = Z <;> simp [h]
    have h2 : 0 ≤ Finsupp.single Y (1 / 2 : ℝ) Z := by
      by_cases h : Y = Z <;> simp [h]
    linarith
  have hd : IsDualFeasible S (fun _ => 1) lam (fun _ => 0) := by
    refine ⟨hlam_nn, fun _ => le_rfl, fun k => ?_⟩
    have hmul : ∑ Z ∈ lam.support,
        (Module.finrank K (S k ⊓ Z : Submodule K (Fin n → K)) : ℝ) * lam Z =
        ∑ Z ∈ lam.support, lam Z *
          (Module.finrank K (S k ⊓ Z : Submodule K (Fin n → K)) : ℝ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hmul, hsum_lam, add_zero]
    have h2 : (2 : ℝ) ≤ (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) := by
      exact_mod_cast hXY.2 k
    linarith
  have hobj : dualObj (fun _ : Fin m => (1 : ℝ)) lam (fun _ : Fin m => (0 : ℝ)) =
      ((Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ)) / 2 := by
    change (∑ Z ∈ lam.support, lam Z * (Module.finrank K Z : ℝ)) +
      ∑ _k : Fin m, (1 : ℝ) * (0 : ℝ) = _
    rw [hsum_lam (fun Z => (Module.finrank K Z : ℝ))]
    simp
  have hle := tauStar_le_dualObj (S := S) (c := fun _ => 1) (u := fun _ => 1)
    (fun _ => zero_le_one) hd
  rw [hobj] at hle
  exact hle

/-- Half-sum indicator `((1_{[α]} + 1_{[β]}) / 2)_j` for `α β : Fin (n + 1)` and `j : Fin n`. -/
@[expose]
noncomputable def halfPairInd {n : ℕ} (α β : Fin (n + 1)) (j : Fin n) : ℝ :=
  ((if j.val < α.val then (1 : ℝ) else 0) + (if j.val < β.val then (1 : ℝ) else 0)) / 2

theorem halfPairInd_eq_avg {n : ℕ} (α β : Fin (n + 1)) (j : Fin n) :
    halfPairInd α β j =
      ((if j.val < α.val then (1 : ℝ) else 0) + (if j.val < β.val then (1 : ℝ) else 0)) / 2 := rfl

theorem halfPairInd_sub_half {n : ℕ} {α β : Fin (n + 1)} (hαβ : α ≤ β) (j : Fin n) :
    halfPairInd α β j - 1 / 2 =
      ((if j.val < α.val then (1 : ℝ) else 0) - (if β.val ≤ j.val then (1 : ℝ) else 0)) / 2 := by
  have hle : α.val ≤ β.val := hαβ
  dsimp only [halfPairInd]
  by_cases ha : j.val < α.val
  · have hb : j.val < β.val := lt_of_lt_of_le ha hle
    have hnb : ¬ β.val ≤ j.val := not_le.mpr hb
    simp [ha, hb, hnb]; ring
  · by_cases hb : j.val < β.val
    · have hnb : ¬ β.val ≤ j.val := not_le.mpr hb
      simp [ha, hb, hnb]
    · have hge : β.val ≤ j.val := le_of_not_gt hb
      simp [ha, hb, hge]; ring

theorem halfPairInd_antitone {n : ℕ} (α β : Fin (n + 1)) : Antitone (halfPairInd α β) := by
  intro i j hij
  have hle : i.val ≤ j.val := hij
  dsimp only [halfPairInd]
  have h1 : (if j.val < α.val then (1 : ℝ) else 0) ≤ if i.val < α.val then 1 else 0 := by
    by_cases h : j.val < α.val
    · have h' : i.val < α.val := lt_of_le_of_lt hle h; simp [h, h']
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have h2 : (if j.val < β.val then (1 : ℝ) else 0) ≤ if i.val < β.val then 1 else 0 := by
    by_cases h : j.val < β.val
    · have h' : i.val < β.val := lt_of_le_of_lt hle h; simp [h, h']
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  linarith

theorem halfPairInd_nonneg {n : ℕ} (α β : Fin (n + 1)) (j : Fin n) :
    0 ≤ halfPairInd α β j := by
  dsimp only [halfPairInd]
  split_ifs <;> norm_num

theorem sum_halfPairInd {n : ℕ} (α β : Fin (n + 1)) :
    ∑ j : Fin n, halfPairInd α β j = ((α.val : ℝ) + (β.val : ℝ)) / 2 := by
  have hcount : ∀ a : Fin (n + 1),
      ∑ j : Fin n, (if j.val < a.val then (1 : ℝ) else 0) = (a.val : ℝ) := fun a => by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j : Fin n => j.val < a.val).card = a.val := by
      refine (Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ a.isLt)⟩,
          by simp [Finset.mem_range.mp hk], rfl⟩)).trans (Finset.card_range a.val)
    rw [hcard]
  dsimp only [halfPairInd]
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hcount α, hcount β]

theorem sum_halfPairInd_mul_diff {n : ℕ} (F : CompleteFlag K n)
    (T : Submodule K (Fin n → K)) (α β : Fin (n + 1)) :
    ∑ j : Fin n, halfPairInd α β j *
      ((Module.finrank K (T ⊓ F.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
        (Module.finrank K (T ⊓ F.subspace j.castSucc : Submodule K (Fin n → K)) : ℝ)) =
      ((Module.finrank K (T ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (T ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ)) / 2 := by
  have htele : ∀ a : Fin (n + 1),
      ∑ j : Fin n, (if j.val < a.val then (1 : ℝ) else 0) *
        ((Module.finrank K (T ⊓ F.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
          (Module.finrank K (T ⊓ F.subspace j.castSucc : Submodule K (Fin n → K)) : ℝ)) =
        (Module.finrank K (T ⊓ F.subspace a : Submodule K (Fin n → K)) : ℝ) := by
    intro ⟨a, ha⟩
    induction a with
    | zero =>
      have h0 : (⟨0, ha⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, F.subspace_zero, inf_bot_eq, finrank_bot]
      simp
    | succ a ih =>
      have ha' : a < n := Nat.lt_of_succ_lt_succ ha
      have hsplit : ∀ j : Fin n,
          (if j.val < a + 1 then (1 : ℝ) else 0) =
            (if j.val < a then (1 : ℝ) else 0) + (if j = ⟨a, ha'⟩ then (1 : ℝ) else 0) := by
        intro j
        by_cases hlt : j.val < a
        · have hne : j ≠ ⟨a, ha'⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hlt1 : j.val < a + 1 := by omega
          simp [hlt, hne, hlt1]
        · by_cases heq : j = ⟨a, ha'⟩
          · subst heq; simp
          · have hne_val : j.val ≠ a := fun h => heq (Fin.ext h)
            have hgt : ¬ j.val < a + 1 := by omega
            simp [hlt, heq, hgt]
      simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
      rw [ih (Nat.lt_trans ha' (Nat.lt_succ_self n))]
      have hsing : ∑ j : Fin n, (if j = ⟨a, ha'⟩ then (1 : ℝ) else 0) *
          ((Module.finrank K (T ⊓ F.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (T ⊓ F.subspace j.castSucc : Submodule K (Fin n → K)) : ℝ)) =
          (Module.finrank K (T ⊓ F.subspace ⟨a + 1, ha⟩ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (T ⊓ F.subspace ⟨a, Nat.lt_trans ha' (Nat.lt_succ_self n)⟩ :
              Submodule K (Fin n → K)) : ℝ) := by
        rw [Finset.sum_eq_single ⟨a, ha'⟩]
        · simp
        · intro j _ hj; simp [hj]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      rw [hsing]; ring
  dsimp only [halfPairInd]
  simp_rw [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [htele α, htele β]

end TwoCoverBasic

/-! ### Case-1 disproofs for literal Lemma 4.2 (`main.tex:1022-1035`) -/

section Lemma42Counterexamples

/-- **Case-1 counterexample 1 for literal Lemma 4.2 (`main.tex:1025-1029`)**:
for `n = 2`, `m = 1`, `S_0 = ⊤` (`dim S_0 = 2`), standard complete flag `F`, and feasible
`p = ![4/5, 2/5]` (`p 0 + p 1 = 6/5 ≥ 1`), no convex combination of half-pair indicators
`(1_{[α_i]} + 1_{[β_i]}) / 2` with nested `0 = α_{ℓ+1} ≤ … ≤ α_1 < β_1 ≤ … ≤ β_{ℓ+1} = 2`
(enforcing the literal strict inequality `α_1 < β_1` of `main.tex:1029`) equals `p`. -/
theorem lemma_4_2_strict_lt_false {K : Type*} [Field K] :
    let S : Fin 1 → Submodule K (Fin 2 → K) := fun _ => ⊤
    let F : CompleteFlag K 2 := CompleteFlag.ofBasis (Pi.basisFun K (Fin 2))
    let p : Fin 2 → ℝ := ![4 / 5, 2 / 5]
    (∀ k, Module.finrank K (S k) = 2) ∧
    Antitone p ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    (∃ hp : Antitone p, IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp, F⟩) 0) ∧
    ¬ ∃ (ℓ : ℕ) (α β : Fin (ℓ + 1) → Fin 3) (ρ : Fin (ℓ + 1) → ℝ),
      α (Fin.last ℓ) = 0 ∧ β (Fin.last ℓ) = Fin.last 2 ∧
      Antitone α ∧ Monotone β ∧ α 0 < β 0 ∧
      (∀ i, 0 ≤ ρ i) ∧ (∑ i, ρ i = 1) ∧
      (∀ j : Fin 2, p j = ∑ i, ρ i * halfPairInd (α i) (β i) j) := by
  intro S F p
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
    norm_num
  have hp_box : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    fin_cases i <;> simp [p] <;> norm_num
  have hS_dim : ∀ k, Module.finrank K (S k) = 2 := fun _ => by
    simp [S]
  have hfeas : IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp_anti, F⟩) 0 := by
    refine ⟨dualFinsuppOfRep_nonneg (fun i => (hp_box i).1), fun _ => le_rfl, fun k => ?_⟩
    rw [dualFinsuppOfRep_subspace, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
    dsimp only [S]
    change (1 : ℝ) ≤ (∑ i : Fin 2, p i *
      ((Module.finrank K ((⊤ : Submodule K (Fin 2 → K)) ⊓ F.subspace i.succ :
          Submodule K (Fin 2 → K)) : ℝ) -
        (Module.finrank K ((⊤ : Submodule K (Fin 2 → K)) ⊓ F.subspace i.castSucc :
          Submodule K (Fin 2 → K)) : ℝ))) + 0
    rw [add_zero, Fin.sum_univ_two, top_inf_eq, top_inf_eq, top_inf_eq, top_inf_eq,
      F.finrank_eq, F.finrank_eq, F.finrank_eq, F.finrank_eq]
    have hp0 : p 0 = 4 / 5 := rfl
    have hp1 : p 1 = 2 / 5 := rfl
    rw [hp0, hp1]
    norm_num
  refine ⟨hS_dim, hp_anti, hp_box, ⟨hp_anti, hfeas⟩, ?_⟩
  rintro ⟨ℓ, α, β, ρ, _, _, hα_anti, hβ_mono, hlt, hρ0, hρsum, hp_eq⟩
  have hα0_lt : (α 0).val < (β 0).val := hlt
  have hβ0_le : (β 0).val ≤ 2 := Nat.le_of_lt_succ (β 0).isLt
  have hcases : (α 0).val = 0 ∨ (α 0).val = 1 := by omega
  rcases hcases with h0 | h1
  · have hα_zero : ∀ i : Fin (ℓ + 1), (α i).val = 0 := fun i => by
      have hle : α i ≤ α 0 := hα_anti (Fin.zero_le i)
      have hle' : (α i).val ≤ (α 0).val := hle
      omega
    have hp0 := hp_eq 0
    have hle_half : ∑ i : Fin (ℓ + 1), ρ i * halfPairInd (α i) (β i) 0 ≤ 1 / 2 := by
      calc ∑ i : Fin (ℓ + 1), ρ i * halfPairInd (α i) (β i) 0
          ≤ ∑ i : Fin (ℓ + 1), ρ i * (1 / 2) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hρ0 i)
            dsimp only [halfPairInd]
            rw [hα_zero i]
            have hnot : ¬ (0 : Fin 2).val < 0 := Nat.not_lt_zero _
            simp only [hnot, ↓reduceIte, zero_add]
            split_ifs <;> norm_num
        _ = (∑ i : Fin (ℓ + 1), ρ i) * (1 / 2) := (Finset.sum_mul ..).symm
        _ = 1 / 2 := by rw [hρsum, one_mul]
    have hp0_val : p 0 = 4 / 5 := rfl
    linarith
  · have hβ0_eq : (β 0).val = 2 := by omega
    have hβ_two : ∀ i : Fin (ℓ + 1), (β i).val = 2 := fun i => by
      have hge : β 0 ≤ β i := hβ_mono (Fin.zero_le i)
      have hge' : (β 0).val ≤ (β i).val := hge
      have hle' : (β i).val ≤ 2 := Nat.le_of_lt_succ (β i).isLt
      omega
    have hα_le1 : ∀ i : Fin (ℓ + 1), (α i).val ≤ 1 := fun i => by
      have hle : α i ≤ α 0 := hα_anti (Fin.zero_le i)
      have hle' : (α i).val ≤ (α 0).val := hle
      omega
    have hp1 := hp_eq 1
    have heq_half : ∑ i : Fin (ℓ + 1), ρ i * halfPairInd (α i) (β i) 1 = 1 / 2 := by
      have hterm : ∀ i : Fin (ℓ + 1), halfPairInd (α i) (β i) 1 = 1 / 2 := fun i => by
        dsimp only [halfPairInd]
        have hna : ¬ (1 : ℕ) < (α i).val := by have := hα_le1 i; omega
        have hb : (1 : ℕ) < (β i).val := by rw [hβ_two i]; omega
        simp [hna, hb]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hρsum, one_mul]
    have hp1_val : p 1 = 2 / 5 := rfl
    linarith

/-- **Case-1 counterexample 2 for literal Lemma 4.2 (`main.tex:1025-1035`)**:
for `n = 3`, `m = 1`, `S_0 = span {e_1, e_2}` (`dim S_0 = 2`), standard complete flag `F`, and
feasible `p = ![1/2, 1/2, 1/2]`, the decomposition `ℓ = 1`, `α = ![0, 0]`, `β = ![1, 3]`,
`ρ = ![0, 1]` satisfies every literal condition of `main.tex:1025-1029` (including strict
`α_0 < β_0`), yet `(F.subspace (α 0), F.subspace (β 0))` is not a 2-cover. Thus positivity
`0 < ρ_i` is necessary for every pair in the decomposition to be a 2-cover. -/
theorem lemma_4_2_zero_weight_false {K : Type*} [Field K] :
    let e := Pi.basisFun K (Fin 3)
    let S : Fin 1 → Submodule K (Fin 3 → K) :=
      fun _ => Submodule.span K ({e 1, e 2} : Set (Fin 3 → K))
    let F : CompleteFlag K 3 := CompleteFlag.ofBasis e
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    (∀ k, Module.finrank K (S k) = 2) ∧
    Antitone p ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    (∃ hp : Antitone p, IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp, F⟩) 0) ∧
    ∃ (ℓ : ℕ) (α β : Fin (ℓ + 1) → Fin 4) (ρ : Fin (ℓ + 1) → ℝ),
      α (Fin.last ℓ) = 0 ∧ β (Fin.last ℓ) = Fin.last 3 ∧
      Antitone α ∧ Monotone β ∧ α 0 < β 0 ∧
      (∀ i, 0 ≤ ρ i) ∧ (∑ i, ρ i = 1) ∧
      (∀ j : Fin 3, p j = ∑ i, ρ i * halfPairInd (α i) (β i) j) ∧
      ∃ i, ¬ IsTwoCover S (F.subspace (α i)) (F.subspace (β i)) := by
  intro e S F p
  have hp_anti : Antitone p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p]
  have hp_box : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    fin_cases i <;> simp [p] <;> norm_num
  have hS_mem : ∀ v : Fin 3 → K, v ∈ S 0 ↔ v 0 = 0 := by
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction (p := fun w _ => w 0 = 0) ?_ ?_ ?_ ?_ hv
      · rintro w (rfl | rfl) <;> simp [e]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    · intro hv0
      have hdecomp : v = v 1 • e 1 + v 2 • e 2 := by
        funext i
        fin_cases i
        · simp [e, hv0]
        · simp [e]
        · simp [e]
      rw [hdecomp]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hS_dim : ∀ k, Module.finrank K (S k) = 2 := fun k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    have hli : LinearIndependent K (fun i : Fin 2 => e i.succ) :=
      e.linearIndependent.comp Fin.succ (Fin.succ_injective _)
    have hsp : S 0 = Submodule.span K (Set.range fun i : Fin 2 => e i.succ) := by
      dsimp only [S]
      congr 1; ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hX1_disj : S 0 ⊓ F.subspace 1 = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvS, hvX⟩
    have hv0 : v 0 = 0 := (hS_mem v).mp hvS
    have hX1_le : F.subspace 1 ≤ Submodule.span K ({e 0} : Set (Fin 3 → K)) := by
      simp only [F, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      refine Submodule.span_le.mpr ?_
      rintro w ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Fin.ext (by
        have hlt : i.val < 1 := hi
        omega)
      subst hi0
      exact Submodule.subset_span (Set.mem_singleton _)
    have hv_span : v ∈ Submodule.span K ({e 0} : Set (Fin 3 → K)) := hX1_le hvX
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
    have hc0 : c = 0 := by
      have := congrFun hc 0
      simpa [e, hv0] using this
    subst hc0
    simpa using hc.symm
  have hfeas : IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp_anti, F⟩) 0 := by
    refine ⟨dualFinsuppOfRep_nonneg (fun i => (hp_box i).1), fun _ => le_rfl, fun k => ?_⟩
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rw [dualFinsuppOfRep_subspace, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
    dsimp only
    have hp_const : ∀ i : Fin 3, p i = 1 / 2 := fun i => by fin_cases i <;> rfl
    simp_rw [hp_const]
    rw [← Finset.mul_sum]
    have htele : ∑ i : Fin 3,
        ((Module.finrank K (S 0 ⊓ F.subspace i.succ : Submodule K (Fin 3 → K)) : ℝ) -
          (Module.finrank K (S 0 ⊓ F.subspace i.castSucc : Submodule K (Fin 3 → K)) : ℝ)) =
        (Module.finrank K (S 0) : ℝ) := by
      rw [Fin.sum_univ_three]
      have h0 : F.subspace (0 : Fin 3).castSucc = ⊥ := F.subspace_zero
      have h3 : F.subspace (2 : Fin 3).succ = ⊤ := F.subspace_last
      have h10 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
      have h21 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
      rw [h0, h3, h10, h21, inf_bot_eq, finrank_bot, inf_top_eq]
      simp
    rw [htele, hS_dim 0]
    simp only [Pi.zero_apply, add_zero]
    norm_num
  refine ⟨hS_dim, hp_anti, hp_box, ⟨hp_anti, hfeas⟩,
    1, ![0, 0], ![1, Fin.last 3], ![0, 1], rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢
  · decide
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
  · intro j
    rw [Fin.sum_univ_two]
    have hpj : p j = 1 / 2 := by fin_cases j <;> rfl
    have hlt : j.val < 3 := j.isLt
    have hnot : ¬ j.val < 0 := Nat.not_lt_zero _
    rw [hpj]
    simp [halfPairInd, hnot, hlt]
  · intro hcov
    have h2 : 2 ≤ Module.finrank K (S 0 ⊓ F.subspace 0 : Submodule K (Fin 3 → K)) +
        Module.finrank K (S 0 ⊓ F.subspace 1 : Submodule K (Fin 3 → K)) := hcov.2 0
    rw [F.subspace_zero, inf_bot_eq, hX1_disj, finrank_bot] at h2
    omega

end Lemma42Counterexamples

/-! ### Sharp repaired Lemma 4.2, Busemann affinity, and Theorem 4.1 (`main.tex:1016-1068`) -/

section RepairedLemma42AndTheorem41

variable {K : Type*} [Field K] {n m : ℕ}

/-- Key nesting lemma (`main.tex:1043-1062`): if `dim S_k = 2` and two pairs `(α₁, β₁)` and
`(α₂, β₂)` are nested (`α₁ ≤ β₁`, `α₂ ≤ β₂`, and either `α₂ ≤ α₁ ∧ β₁ ≤ β₂` or
`α₁ ≤ α₂ ∧ β₂ ≤ β₁`), then `dim(S_k ⊓ X_{α₁}) + dim(S_k ⊓ X_{β₁}) < 2` implies
`dim(S_k ⊓ X_{α₂}) + dim(S_k ⊓ X_{β₂}) ≤ 2`. -/
theorem nested_pair_score_le_two_of_lt_two {T : Submodule K (Fin n → K)}
    (hT : Module.finrank K T = 2) (F : CompleteFlag K n)
    {α₁ β₁ α₂ β₂ : Fin (n + 1)} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (hnest : (α₂ ≤ α₁ ∧ β₁ ≤ β₂) ∨ (α₁ ≤ α₂ ∧ β₂ ≤ β₁))
    (hlt : Module.finrank K (T ⊓ F.subspace α₁ : Submodule K (Fin n → K)) +
      Module.finrank K (T ⊓ F.subspace β₁ : Submodule K (Fin n → K)) < 2) :
    Module.finrank K (T ⊓ F.subspace α₂ : Submodule K (Fin n → K)) +
      Module.finrank K (T ⊓ F.subspace β₂ : Submodule K (Fin n → K)) ≤ 2 := by
  have hd_mono : ∀ {a b : Fin (n + 1)}, a ≤ b →
      Module.finrank K (T ⊓ F.subspace a : Submodule K (Fin n → K)) ≤
        Module.finrank K (T ⊓ F.subspace b : Submodule K (Fin n → K)) := fun hab =>
    Submodule.finrank_mono (inf_le_inf_left T (F.mono hab))
  have hd_le2 : ∀ a : Fin (n + 1),
      Module.finrank K (T ⊓ F.subspace a : Submodule K (Fin n → K)) ≤ 2 := fun a => by
    rw [← hT]; exact Submodule.finrank_mono inf_le_left
  have h1_mono := hd_mono h1
  have ha1_0 : Module.finrank K (T ⊓ F.subspace α₁ : Submodule K (Fin n → K)) = 0 := by omega
  have hb1_1 : Module.finrank K (T ⊓ F.subspace β₁ : Submodule K (Fin n → K)) ≤ 1 := by omega
  rcases hnest with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · have hα2 := hd_mono hα
    have hβ2 := hd_le2 β₂
    omega
  · have hα2 := (hd_mono h2).trans (hd_mono hβ)
    have hβ2 := hd_mono hβ
    omega

private lemma pairwise_nested_dichotomy {n : ℕ} {α : Type*}
    {xs : List (Fin (n + 1) × Fin (n + 1) × α)}
    (hpw : xs.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1)) :
    ∀ a ∈ xs, ∀ b ∈ xs, (b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∨ (a.1 ≤ b.1 ∧ b.2.1 ≤ a.2.1) := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl ⟨le_rfl, le_rfl⟩
    · exact Or.inl (hpw.1 b hb')
    · exact Or.inr (hpw.1 a ha')
    · exact ih hpw.2 a ha' b hb'

private lemma list_sum_mul_le_of_le_one {α : Type*} (xs : List α) (w f : α → ℝ)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hf : ∀ x ∈ xs, f x ≤ 1) :
    (xs.map fun x => w x * f x).sum ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : w x * f x ≤ w x := by
      nlinarith [hw x (List.mem_cons_self ..), hf x (List.mem_cons_self ..)]
    have h2 := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
    linarith

private lemma list_sum_mul_lt_of_exists_lt_one {α : Type*} (xs : List α) (w f : α → ℝ)
    (hw : ∀ x ∈ xs, 0 < w x) (hf : ∀ x ∈ xs, f x ≤ 1) (hex : ∃ x ∈ xs, f x < 1) :
    (xs.map fun x => w x * f x).sum < (xs.map w).sum := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨t, ht, hft⟩ := hex
    rcases List.mem_cons.mp ht with rfl | ht'
    · have h1 : w t * f t < w t := by nlinarith [hw t (List.mem_cons_self ..)]
      have h2 := list_sum_mul_le_of_le_one xs w f
        (fun y hy => le_of_lt (hw y (List.mem_cons_of_mem t hy)))
        (fun y hy => hf y (List.mem_cons_of_mem t hy))
      linarith
    · have h1 : w x * f x ≤ w x := by
        nlinarith [hw x (List.mem_cons_self ..), hf x (List.mem_cons_self ..)]
      have h2 := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
        (fun y hy => hf y (List.mem_cons_of_mem x hy)) ⟨t, ht', hft⟩
      linarith

/-- Any positive-weight nested convex decomposition of a dual-feasible `(p, F)` (with
`∀ k, dim S_k = 2`) consists exclusively of 2-covers (**Lemma 4.2** proof, `main.tex:1043-1068`). -/
theorem nested_decomp_isTwoCover {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2)
    (F : CompleteFlag K n) {p : Fin n → ℝ} (hp_anti : Antitone p)
    (hfeas : IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp_anti, F⟩) 0)
    (L : List (Fin (n + 1) × Fin (n + 1) × ℝ))
    (hL_valid : ∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2)
    (hL_nest : L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1))
    (hL_sum : (L.map (fun t => t.2.2)).sum = 1)
    (hL_rep : ∀ j : Fin n, p j = (L.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum) :
    ∀ t ∈ L, IsTwoCover S (F.subspace t.1) (F.subspace t.2.1) := by
  intro t₀ ht₀
  refine ⟨F.mono (hL_valid t₀ ht₀).1, fun k => ?_⟩
  by_contra hnot
  push Not at hnot
  let sc (t : Fin (n + 1) × Fin (n + 1) × ℝ) : ℝ :=
    ((Module.finrank K (S k ⊓ F.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
      (Module.finrank K (S k ⊓ F.subspace t.2.1 : Submodule K (Fin n → K)) : ℝ)) / 2
  have hsc_le1 : ∀ t ∈ L, sc t ≤ 1 := fun t ht => by
    have hle2 := nested_pair_score_le_two_of_lt_two (hdim2 k) F
      (hL_valid t₀ ht₀).1 (hL_valid t ht).1 (pairwise_nested_dichotomy hL_nest t₀ ht₀ t ht) hnot
    have hle2' : (Module.finrank K (S k ⊓ F.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (S k ⊓ F.subspace t.2.1 : Submodule K (Fin n → K)) : ℝ) ≤ 2 := by
      exact_mod_cast hle2
    dsimp only [sc]; linarith
  have hsc_lt1 : sc t₀ < 1 := by
    have hlt2 : (Module.finrank K (S k ⊓ F.subspace t₀.1 : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (S k ⊓ F.subspace t₀.2.1 : Submodule K (Fin n → K)) : ℝ) < 2 := by
      exact_mod_cast hnot
    dsimp only [sc]; linarith
  have hfeas_k := hfeas.2.2 k
  rw [dualFinsuppOfRep_subspace, subspacePairing_mk, repSubspacePairing_eq_sum_diff] at hfeas_k
  simp only [Pi.zero_apply, add_zero] at hfeas_k
  have hdot_eq : ∑ j : Fin n, p j *
      ((Module.finrank K (S k ⊓ F.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
        (Module.finrank K (S k ⊓ F.subspace j.castSucc : Submodule K (Fin n → K)) : ℝ)) =
      (L.map (fun t => t.2.2 * sc t)).sum := by
    simp_rw [hL_rep]
    have hswap : ∀ (xs : List (Fin (n + 1) × Fin (n + 1) × ℝ)),
        ∑ j : Fin n, (xs.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum *
          ((Module.finrank K (S k ⊓ F.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ F.subspace j.castSucc : Submodule K (Fin n → K)) : ℝ)) =
        (xs.map (fun t => t.2.2 * sc t)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons t xs ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
        congr 1
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_halfPairInd_mul_diff F (S k) t.1 t.2.1
    exact hswap L
  have hlt_sum := list_sum_mul_lt_of_exists_lt_one L (fun t => t.2.2) sc
    (fun t ht => (hL_valid t ht).2) hsc_le1 ⟨t₀, ht₀, hsc_lt1⟩
  linarith

private noncomputable def maxRangeR {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  if h : 0 < n then max (max 0 (q ⟨0, h⟩)) (max 0 (-q ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩))
  else 0

theorem antitone_pos_iff_lt_card {n : ℕ} {α : Type*} [LinearOrder α] [Zero α]
    {q : Fin n → α} (hq : Antitone q) (j : Fin n) [DecidablePred fun i : Fin n => 0 < q i] :
    0 < q j ↔ j.val < (Finset.univ.filter fun i : Fin n => 0 < q i).card := by
  set S := Finset.univ.filter fun i : Fin n => 0 < q i
  constructor
  · intro hj
    have hsub : (Finset.univ.filter fun i : Fin n => i.val ≤ j.val) ⊆ S := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hj (hq hi)
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun i : Fin n => i.val ≤ j.val).card = j.val + 1 := by
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
             have := Finset.mem_range.mp hk; omega, rfl⟩)).trans (Finset.card_range (j.val + 1))
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun i : Fin n => i.val < j.val := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hle : j ≤ i := Fin.le_def.mpr (by omega)
      exact hnot (lt_of_lt_of_le hi (hq hle))
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun i : Fin n => i.val < j.val).card = j.val := by
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
             exact Finset.mem_range.mp hk, rfl⟩)).trans (Finset.card_range j.val)
    omega

theorem antitone_nonneg_iff_lt_card {n : ℕ} {α : Type*} [LinearOrder α] [Zero α]
    {q : Fin n → α} (hq : Antitone q) (j : Fin n) [DecidablePred fun i : Fin n => 0 ≤ q i] :
    0 ≤ q j ↔ j.val < (Finset.univ.filter fun i : Fin n => 0 ≤ q i).card := by
  set S := Finset.univ.filter fun i : Fin n => 0 ≤ q i
  constructor
  · intro hj
    have hsub : (Finset.univ.filter fun i : Fin n => i.val ≤ j.val) ⊆ S := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hj (hq hi)
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun i : Fin n => i.val ≤ j.val).card = j.val + 1 := by
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
             have := Finset.mem_range.mp hk; omega, rfl⟩)).trans (Finset.card_range (j.val + 1))
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun i : Fin n => i.val < j.val := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hle : j ≤ i := Fin.le_def.mpr (by omega)
      exact hnot (le_trans hi (hq hle))
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun i : Fin n => i.val < j.val).card = j.val := by
      refine (Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and];
             exact Finset.mem_range.mp hk, rfl⟩)).trans (Finset.card_range j.val)
    omega

/-- Greedy nested half-pair decomposition of any antitone `q : Fin n → ℝ`. -/
private theorem exists_nested_q_decomp {n : ℕ} (q : Fin n → ℝ) (hq : Antitone q) :
    ∃ L : List (Fin (n + 1) × Fin (n + 1) × ℝ),
      (∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2) ∧
      L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
      (L.map (fun t => t.2.2)).sum = 2 * maxRangeR q ∧
      (∀ j : Fin n, q j = (L.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum) := by
  classical
  suffices ∀ (k : ℕ) (q : Fin n → ℝ), Antitone q →
      (Finset.univ.filter fun j : Fin n => q j ≠ 0).card ≤ k →
      ∃ L : List (Fin (n + 1) × Fin (n + 1) × ℝ),
        (∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2 ∧
          t.1.val ≤ (Finset.univ.filter fun i : Fin n => 0 < q i).card ∧
          (Finset.univ.filter fun i : Fin n => 0 ≤ q i).card ≤ t.2.1.val) ∧
        L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
        (L.map (fun t => t.2.2)).sum = 2 * maxRangeR q ∧
        (∀ j : Fin n, q j = (L.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum) by
    obtain ⟨L, hval, hpw, hsum, hrep⟩ :=
      this n q hq (by
        simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun j : Fin n => q j ≠ 0))
    exact ⟨L, fun t ht => ⟨(hval t ht).1, (hval t ht).2.1⟩, hpw, hsum, hrep⟩
  intro k
  induction k with
  | zero =>
    intro q hq hcard
    have hq0 : ∀ j, q j = 0 := fun j => by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun i : Fin n => q i ≠ 0).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    refine ⟨[], by simp, List.Pairwise.nil, ?_, fun j => by simp [hq0 j]⟩
    dsimp only [maxRangeR]
    split_ifs <;> simp [hq0]
  | succ k ih =>
    intro q hq hcard
    by_cases hzero : ∀ j : Fin n, q j = 0
    · refine ⟨[], by simp, List.Pairwise.nil, ?_, fun j => by simp [hzero j]⟩
      dsimp only [maxRangeR]
      split_ifs <;> simp [hzero]
    · push Not at hzero
      obtain ⟨j₀, hj₀⟩ := hzero
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn => by subst hn; exact Fin.elim0 j₀)
      set α := (Finset.univ.filter fun i : Fin n => 0 < q i).card
      set β := (Finset.univ.filter fun i : Fin n => 0 ≤ q i).card
      have hα_le_β : α ≤ β :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact le_of_lt hi
      have hβ_le_n : β ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun i : Fin n => 0 ≤ q i)
      have hα_lt : α < n + 1 := by omega
      have hβ_lt : β < n + 1 := by omega
      have hpos_iff : ∀ j : Fin n, 0 < q j ↔ j.val < α := fun j => antitone_pos_iff_lt_card hq j
      have hnn_iff : ∀ j : Fin n, 0 ≤ q j ↔ j.val < β := fun j => antitone_nonneg_iff_lt_card hq j
      have hne_or : 0 < α ∨ β < n := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · right
          have hnot : ¬ j₀.val < β := fun h => not_le_of_gt hlt ((hnn_iff j₀).mpr h)
          omega
        · left
          have hlt := (hpos_iff j₀).mp hgt
          omega
      let δ : ℝ :=
        if hα : 0 < α then
          if hβ : β < n then min (q ⟨α - 1, by omega⟩) (-q ⟨β, hβ⟩)
          else q ⟨α - 1, by omega⟩
        else
          if hβ : β < n then -q ⟨β, hβ⟩ else 0
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        by_cases hα : 0 < α
        · by_cases hβ : β < n
          · simp only [hα, hβ, ↓reduceDIte]
            exact lt_min ((hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega))
              (neg_pos.mpr (lt_of_not_ge fun h => by
                have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega))
          · simp only [hα, hβ, ↓reduceDIte]
            exact (hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega)
        · have hβ : β < n := by omega
          simp only [hα, hβ, ↓reduceDIte]
          exact neg_pos.mpr (lt_of_not_ge fun h => by
            have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega)
      have hδ_le_pos : ∀ j : Fin n, j.val < α → δ ≤ q j := fun j hj => by
        have hα : 0 < α := by omega
        have hle_j : q ⟨α - 1, by omega⟩ ≤ q j := hq (Fin.le_def.mpr (by dsimp; omega))
        dsimp only [δ]
        by_cases hβ : β < n
        · simp only [hα, hβ, ↓reduceDIte]; exact le_trans (min_le_left _ _) hle_j
        · simp only [hα, hβ, ↓reduceDIte]; exact hle_j
      have hδ_le_neg : ∀ j : Fin n, β ≤ j.val → δ ≤ -q j := fun j hj => by
        have hβ : β < n := by omega
        have hle_j : -q ⟨β, hβ⟩ ≤ -q j := neg_le_neg (hq (Fin.le_def.mpr (by dsimp; omega)))
        dsimp only [δ]
        by_cases hα : 0 < α
        · simp only [hα, hβ, ↓reduceDIte]; exact le_trans (min_le_right _ _) hle_j
        · simp only [hα, hβ, ↓reduceDIte]; exact hle_j
      let q' : Fin n → ℝ := fun j =>
        if j.val < α then q j - δ else if β ≤ j.val then q j + δ else q j
      have hq'_anti : Antitone q' := by
        intro j₁ j₂ hle
        have hj12 : j₁.val ≤ j₂.val := hle
        dsimp only [q']
        by_cases h1a : j₁.val < α
        · simp only [h1a, ↓reduceIte]
          by_cases h2a : j₂.val < α
          · simp only [h2a, ↓reduceIte]; exact sub_le_sub_right (hq hle) δ
          · simp only [h2a, ↓reduceIte]
            by_cases h2b : β ≤ j₂.val
            · simp only [h2b, ↓reduceIte]
              linarith [hδ_le_pos j₁ h1a, hδ_le_neg j₂ h2b]
            · simp only [h2b, ↓reduceIte]
              have hq2_le : q j₂ ≤ 0 := le_of_not_gt fun h => h2a ((hpos_iff j₂).mp h)
              linarith [hδ_le_pos j₁ h1a]
        · have h2a : ¬ j₂.val < α := by omega
          simp only [h1a, h2a, ↓reduceIte]
          by_cases h1b : β ≤ j₁.val
          · have h2b : β ≤ j₂.val := by omega
            simp only [h1b, h2b, ↓reduceIte]
            linarith [hq hle]
          · simp only [h1b, ↓reduceIte]
            by_cases h2b : β ≤ j₂.val
            · simp only [h2b, ↓reduceIte]
              have hq1_ge : 0 ≤ q j₁ := (hnn_iff j₁).mpr (by omega)
              linarith [hδ_le_neg j₂ h2b]
            · simp only [h2b, ↓reduceIte]
              exact hq hle
      have hα'_le : (Finset.univ.filter fun i : Fin n => 0 < q' i).card ≤ α := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        dsimp only [q'] at hi
        by_cases hia : i.val < α
        · exact (hpos_iff i).mpr hia
        · simp only [hia, ↓reduceIte] at hi
          by_cases hib : β ≤ i.val
          · simp only [hib, ↓reduceIte] at hi; linarith [hδ_le_neg i hib]
          · simp only [hib, ↓reduceIte] at hi; exact hi
      have hβ_le' : β ≤ (Finset.univ.filter fun i : Fin n => 0 ≤ q' i).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hlt_β : i.val < β := (hnn_iff i).mp hi
        dsimp only [q']
        by_cases hia : i.val < α
        · simp only [hia, ↓reduceIte]; exact sub_nonneg.mpr (hδ_le_pos i hia)
        · have hnb : ¬ β ≤ i.val := by omega
          simp only [hia, hnb, ↓reduceIte]; exact hi
      have hsupp_lt : (Finset.univ.filter fun j : Fin n => q' j ≠ 0).card <
          (Finset.univ.filter fun j : Fin n => q j ≠ 0).card := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hq0; apply hj; dsimp only [q']
          by_cases hja : j.val < α
          · exfalso; linarith [(hpos_iff j).mpr hja]
          · by_cases hjb : β ≤ j.val
            · exfalso; have := (hnn_iff j).mp (le_of_eq hq0.symm); omega
            · simp [hja, hjb, hq0]
        · intro hsub
          by_cases hα : 0 < α
          · by_cases hβ : β < n
            · rcases le_total (q ⟨α - 1, by omega⟩) (-q ⟨β, hβ⟩) with hmin | hmin
              · have hmem : (⟨α - 1, by omega⟩ : Fin n) ∈
                    Finset.univ.filter fun j : Fin n => q j ≠ 0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ne_of_gt ((hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega))⟩
                have hmem' := hsub hmem
                have hlt1 : (⟨α - 1, by omega⟩ : Fin n).val < α := by dsimp; omega
                have hδ_eq : δ = q ⟨α - 1, by omega⟩ := by
                  dsimp only [δ]; simp only [hα, hβ, ↓reduceDIte, min_eq_left hmin]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hlt1, ↓reduceIte,
                  hδ_eq, sub_self, ne_eq, not_true_eq_false] at hmem'
              · have hmem : (⟨β, hβ⟩ : Fin n) ∈
                    Finset.univ.filter fun j : Fin n => q j ≠ 0 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ne_of_lt (lt_of_not_ge fun h => by
                      have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega)⟩
                have hmem' := hsub hmem
                have hna : ¬ (⟨β, hβ⟩ : Fin n).val < α := by dsimp; omega
                have hge : β ≤ (⟨β, hβ⟩ : Fin n).val := le_rfl
                have hδ_eq : δ = -q ⟨β, hβ⟩ := by
                  dsimp only [δ]; simp only [hα, hβ, ↓reduceDIte, min_eq_right hmin]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hna, hge, ↓reduceIte,
                  hδ_eq, add_neg_cancel, ne_eq, not_true_eq_false] at hmem'
            · have hmem : (⟨α - 1, by omega⟩ : Fin n) ∈
                  Finset.univ.filter fun j : Fin n => q j ≠ 0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ne_of_gt ((hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega))⟩
              have hmem' := hsub hmem
              have hlt1 : (⟨α - 1, by omega⟩ : Fin n).val < α := by dsimp; omega
              have hδ_eq : δ = q ⟨α - 1, by omega⟩ := by
                dsimp only [δ]; simp only [hα, hβ, ↓reduceDIte]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hlt1, ↓reduceIte,
                hδ_eq, sub_self, ne_eq, not_true_eq_false] at hmem'
          · have hβ : β < n := by omega
            have hmem : (⟨β, hβ⟩ : Fin n) ∈
                Finset.univ.filter fun j : Fin n => q j ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ne_of_lt (lt_of_not_ge fun h => by
                  have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega)⟩
            have hmem' := hsub hmem
            have hna : ¬ (⟨β, hβ⟩ : Fin n).val < α := by dsimp; omega
            have hge : β ≤ (⟨β, hβ⟩ : Fin n).val := le_rfl
            have hδ_eq : δ = -q ⟨β, hβ⟩ := by
              dsimp only [δ]; simp only [hα, hβ, ↓reduceDIte]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hna, hge, ↓reduceIte,
              hδ_eq, add_neg_cancel, ne_eq, not_true_eq_false] at hmem'
      have hM_drop : maxRangeR q' + δ = maxRangeR q := by
        dsimp only [maxRangeR]
        simp only [hn_pos, ↓reduceDIte]
        set i0 : Fin n := ⟨0, hn_pos⟩
        set il : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
        by_cases hα : 0 < α
        · have h0_lt : i0.val < α := by dsimp [i0]; omega
          have hq0_pos : 0 < q i0 := (hpos_iff i0).mpr h0_lt
          have hq'0 : q' i0 = q i0 - δ := by simp [q', h0_lt]
          have hq'0_nn : 0 ≤ q' i0 := by rw [hq'0]; linarith [hδ_le_pos i0 h0_lt]
          by_cases hβ : β < n
          · have hl_ge : β ≤ il.val := by dsimp [il]; omega
            have hna : ¬ il.val < α := by dsimp [il]; omega
            have hql_neg : q il < 0 := lt_of_not_ge fun h => by
              have := (hnn_iff il).mp h; dsimp [il] at this; omega
            have hq'l : q' il = q il + δ := by simp [q', hna, hl_ge]
            have hq'l_np : 0 ≤ -q' il := by rw [hq'l]; linarith [hδ_le_neg il hl_ge]
            rw [max_eq_right hq'0_nn, max_eq_right hq'l_np, max_eq_right (le_of_lt hq0_pos),
              max_eq_right (le_of_lt (neg_pos.mpr hql_neg)), hq'0, hq'l]
            rcases le_total (q i0) (-q il) with hle | hle
            · rw [max_eq_right (by linarith), max_eq_right hle]; ring
            · rw [max_eq_left (by linarith), max_eq_left hle]; ring
          · have hl_lt : il.val < β := by dsimp [il]; omega
            have hql_nn : 0 ≤ q il := (hnn_iff il).mpr hl_lt
            have hq'l_nn : 0 ≤ q' il := by
              dsimp only [q']
              by_cases h1 : il.val < α
              · simp only [h1, ↓reduceIte]; linarith [hδ_le_pos il h1]
              · have h2 : ¬ β ≤ il.val := by omega
                simp only [h1, h2, ↓reduceIte]; exact hql_nn
            rw [max_eq_right hq'0_nn, max_eq_left (by linarith : -q' il ≤ 0),
              max_eq_right (le_of_lt hq0_pos), max_eq_left (by linarith : -q il ≤ 0),
              max_eq_left hq'0_nn, max_eq_left (le_of_lt hq0_pos), hq'0]
            ring
        · have hβ : β < n := by omega
          have h0_na : ¬ i0.val < α := by dsimp [i0]; omega
          have hq0_np : q i0 ≤ 0 := le_of_not_gt fun h => h0_na ((hpos_iff i0).mp h)
          have hq'0_np : q' i0 ≤ 0 := by
            dsimp only [q']
            simp only [h0_na, ↓reduceIte]
            by_cases h2 : β ≤ i0.val
            · simp only [h2, ↓reduceIte]; linarith [hδ_le_neg i0 h2]
            · simp only [h2, ↓reduceIte]; exact hq0_np
          have hl_ge : β ≤ il.val := by dsimp [il]; omega
          have hl_na : ¬ il.val < α := by dsimp [il]; omega
          have hql_neg : q il < 0 := lt_of_not_ge fun h => by
            have := (hnn_iff il).mp h; dsimp [il] at this; omega
          have hq'l : q' il = q il + δ := by simp [q', hl_na, hl_ge]
          have hq'l_np : 0 ≤ -q' il := by rw [hq'l]; linarith [hδ_le_neg il hl_ge]
          rw [max_eq_left hq'0_np, max_eq_right hq'l_np, max_eq_left hq0_np,
            max_eq_right (le_of_lt (neg_pos.mpr hql_neg)),
            max_eq_right hq'l_np, max_eq_right (le_of_lt (neg_pos.mpr hql_neg)), hq'l]
          ring
      obtain ⟨L', hL'_val, hL'_pw, hL'_sum, hL'_rep⟩ := ih q' hq'_anti (by omega)
      let head : Fin (n + 1) × Fin (n + 1) × ℝ := (⟨α, hα_lt⟩, ⟨β, hβ_lt⟩, 2 * δ)
      refine ⟨head :: L', ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨hα_le_β, by linarith, le_rfl, le_rfl⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL'_val t ht'
          exact ⟨h1, h2, h3.trans hα'_le, hβ_le'.trans h4⟩
      · rw [List.pairwise_cons]
        refine ⟨fun t ht => ?_, hL'_pw⟩
        obtain ⟨_, _, h3, h4⟩ := hL'_val t ht
        exact ⟨h3.trans hα'_le, hβ_le'.trans h4⟩
      · simp only [List.map_cons, List.sum_cons, head, hL'_sum]
        linarith
      · intro j
        simp only [List.map_cons, List.sum_cons, head, ← hL'_rep j]
        rw [halfPairInd_sub_half (show (⟨α, hα_lt⟩ : Fin (n + 1)) ≤ ⟨β, hβ_lt⟩ from hα_le_β) j]
        dsimp only [q']
        by_cases hja : j.val < α
        · have hnb : ¬ β ≤ j.val := by omega
          simp [hja, hnb]; ring
        · by_cases hjb : β ≤ j.val
          · simp [hja, hjb]; ring
          · simp [hja, hjb]

/-- Nested strictly positive half-pair convex decomposition of any antitone `p : Fin n → ℝ` in
`[0, 1]^n` (vector level, independent of dual feasibility). -/
theorem exists_nested_halfPair_decomp {n : ℕ} {p : Fin n → ℝ} (hp_anti : Antitone p)
    (hp_box : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∃ L : List (Fin (n + 1) × Fin (n + 1) × ℝ),
      L ≠ [] ∧
      (∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2) ∧
      L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
      (L.map (fun t => t.2.2)).sum = 1 ∧
      (∀ j : Fin n, p j = (L.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum) := by
  let q : Fin n → ℝ := fun j => p j - 1 / 2
  have hq_anti : Antitone q := fun i j hij => sub_le_sub_right (hp_anti hij) _
  have hM_le : maxRangeR q ≤ 1 / 2 := by
    dsimp only [maxRangeR]
    split_ifs with h
    · refine max_le (max_le (by norm_num) ?_) (max_le (by norm_num) ?_)
      · dsimp only [q]; linarith [(hp_box ⟨0, h⟩).2]
      · dsimp only [q]; linarith [(hp_box ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).1]
    · norm_num
  obtain ⟨L0, hL0_val, hL0_pw, hL0_sum, hL0_rep⟩ := exists_nested_q_decomp q hq_anti
  set rem : ℝ := 1 - 2 * maxRangeR q
  have hrem_nn : 0 ≤ rem := by dsimp only [rem]; linarith
  let L : List (Fin (n + 1) × Fin (n + 1) × ℝ) :=
    if rem = 0 then L0 else L0 ++ [(0, Fin.last n, rem)]
  have hL_valid : ∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2 := by
    intro t ht
    dsimp only [L] at ht
    split_ifs at ht with hr
    · exact hL0_val t ht
    · rcases List.mem_append.mp ht with ht0 | hts
      · exact hL0_val t ht0
      · rw [List.mem_singleton] at hts; subst hts
        exact ⟨Fin.zero_le _, lt_of_le_of_ne hrem_nn (Ne.symm hr)⟩
  have hL_pw : L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) := by
    dsimp only [L]
    split_ifs with hr
    · exact hL0_pw
    · rw [List.pairwise_append]
      refine ⟨hL0_pw, List.pairwise_singleton _ _, fun a _ b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact ⟨Fin.zero_le _, Fin.le_last _⟩
  have hL_sum : (L.map (fun t => t.2.2)).sum = 1 := by
    dsimp only [L]
    split_ifs with hr
    · dsimp only [rem] at hr; linarith
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, hL0_sum]
      dsimp only [rem]; ring
  have hL_ne : L ≠ [] := by
    intro hnil; rw [hnil] at hL_sum; norm_num at hL_sum
  have hL_rep : ∀ j : Fin n, p j = (L.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum := by
    intro j
    have hshift : (L.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum =
        (L.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum -
          (L.map (fun t => t.2.2)).sum * (1 / 2) := by
      clear hL_valid hL_pw hL_sum hL_ne
      induction L with
      | nil => simp
      | cons t xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hq_eq : q j = (L.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum := by
      dsimp only [L]
      split_ifs with hr
      · exact hL0_rep j
      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, ← hL0_rep j]
        have hhalf : halfPairInd (0 : Fin (n + 1)) (Fin.last n) j = 1 / 2 := by
          dsimp only [halfPairInd]
          have hlt : j.val < n := j.isLt
          have h0 : ¬ j.val < 0 := Nat.not_lt_zero _
          simp [Fin.val_last, h0, hlt]
        rw [hhalf]; ring
    rw [hshift, hL_sum] at hq_eq
    dsimp only [q] at hq_eq
    linarith
  exact ⟨L, hL_ne, hL_valid, hL_pw, hL_sum, hL_rep⟩

/-- **Sharp repaired Lemma 4.2** (`main.tex:1022-1068`):
for any `p : Fin n → ℝ` with `Antitone p` and `∀ j, 0 ≤ p j ∧ p j ≤ 1`, when `∀ k, dim S_k = 2`
and `(p, F)` is dual feasible with `y = 0`, `p` decomposes as a strictly positive nested convex
combination `p = ∑ t ∈ L, t.2.2 * (1_{[t.1]} + 1_{[t.2.1]}) / 2` with `t.1 ≤ t.2.1`, `0 < t.2.2`,
and every pair `(F.subspace t.1, F.subspace t.2.1)` in `L` is a 2-cover. -/
theorem exists_twoCover_decomposition {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2)
    (F : CompleteFlag K n) {p : Fin n → ℝ} (hp_anti : Antitone p)
    (hp_box : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hfeas : IsDualFeasible S (fun _ => 1) (dualFinsuppOfRep ⟨p, hp_anti, F⟩) 0) :
    ∃ L : List (Fin (n + 1) × Fin (n + 1) × ℝ),
      L ≠ [] ∧
      (∀ t ∈ L, t.1 ≤ t.2.1 ∧ 0 < t.2.2) ∧
      L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
      (L.map (fun t => t.2.2)).sum = 1 ∧
      (∀ j : Fin n, p j = (L.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum) ∧
      (∀ t ∈ L, IsTwoCover S (F.subspace t.1) (F.subspace t.2.1)) := by
  obtain ⟨L, hL_ne, hL_val, hL_pw, hL_sum, hL_rep⟩ := exists_nested_halfPair_decomp hp_anti hp_box
  exact ⟨L, hL_ne, hL_val, hL_pw, hL_sum, hL_rep,
    nested_decomp_isTwoCover hdim2 F hp_anti hfeas L hL_val hL_pw hL_sum hL_rep⟩

/-- **Affinity of `busemannObj S 1 u` along nested half-pair decompositions**:
when `dim S_k = 2` for all `k` and `u ≥ 0`, the Busemann objective `busemannObj S 1 u` at `(p, F)`
is achieved by a single half-pair point `(halfPairInd α β, F)` with `α ≤ β`. -/
theorem exists_halfPair_opt_busemannObj {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) {u : Fin m → ℝ} (hu : ∀ k, 0 ≤ u k) :
    ∃ (F : CompleteFlag K n) (α β : Fin (n + 1)),
      α ≤ β ∧
      tauStar S (fun _ => 1) u =
        ((α.val : ℝ) + (β.val : ℝ)) / 2 +
          ∑ k : Fin m, u k * max 0 (1 -
            ((Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
              (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ)) / 2) := by
  obtain ⟨⟨x, hx_box, hx_eq⟩, _⟩ :=
    theorem_busemann_lp S (fun _ => 1) u zero_le_one (fun _ => le_rfl) hu
  induction x using EuclideanBuilding.ind with
  | h r =>
    have hr_box : ∀ j : Fin n, 0 ≤ r.vec j ∧ r.vec j ≤ 1 := fun j => by
      have hj := hx_box j; rw [vec_mk] at hj; exact hj
    obtain ⟨L, hL_ne, hL_val, hL_pw, hL_sum, hL_rep⟩ :=
      exists_nested_halfPair_decomp r.antitone hr_box
    let objPair (t : Fin (n + 1) × Fin (n + 1) × ℝ) : ℝ :=
      ((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2 +
        ∑ k : Fin m, u k * max 0 (1 -
          ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
            (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 : Submodule K (Fin n → K)) : ℝ)) / 2)
    have hsum_vec : ∑ j : Fin n, r.vec j =
        (L.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
      simp_rw [hL_rep]
      have hswap : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
          ∑ j : Fin n, (xs.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum =
            (xs.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons t xs ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1; rw [← Finset.mul_sum, sum_halfPairInd]
      exact hswap L
    have hpen_eq : ∀ k : Fin m,
        max 0 (1 + busemannSubspace (S k) (mk r)) =
          (L.map (fun t => t.2.2 * max 0 (1 -
            ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
              (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 :
                Submodule K (Fin n → K)) : ℝ)) / 2))).sum := by
      intro k
      let sc (t : Fin (n + 1) × Fin (n + 1) × ℝ) : ℝ :=
        ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 : Submodule K (Fin n → K)) : ℝ)) / 2
      have hdot : subspacePairing (S k) (mk r) = (L.map (fun t => t.2.2 * sc t)).sum := by
        rw [subspacePairing_mk, repSubspacePairing_eq_sum_diff]
        simp_rw [hL_rep]
        have hswap : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
            ∑ j : Fin n, (xs.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum *
              ((Module.finrank K (S k ⊓ r.flag.subspace j.succ : Submodule K (Fin n → K)) : ℝ) -
                (Module.finrank K (S k ⊓ r.flag.subspace j.castSucc :
                  Submodule K (Fin n → K)) : ℝ)) =
            (xs.map (fun t => t.2.2 * sc t)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons t xs ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
            congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1; exact sum_halfPairInd_mul_diff r.flag (S k) t.1 t.2.1
        exact hswap L
      rw [busemannSubspace_eq, hdot]
      by_cases hex : ∃ t₀ ∈ L, sc t₀ < 1
      · obtain ⟨t₀, ht₀, hsc₀⟩ := hex
        have hlt2 : Module.finrank K (S k ⊓ r.flag.subspace t₀.1 : Submodule K (Fin n → K)) +
            Module.finrank K (S k ⊓ r.flag.subspace t₀.2.1 : Submodule K (Fin n → K)) < 2 := by
          have h' : (Module.finrank K (S k ⊓ r.flag.subspace t₀.1 : Submodule K (Fin n → K)) : ℝ) +
              (Module.finrank K (S k ⊓ r.flag.subspace t₀.2.1 :
                Submodule K (Fin n → K)) : ℝ) < 2 := by
            dsimp only [sc] at hsc₀; linarith
          exact_mod_cast h'
        have hall_le1 : ∀ t ∈ L, sc t ≤ 1 := fun t ht => by
          have hle2 := nested_pair_score_le_two_of_lt_two (hdim2 k) r.flag
            (hL_val t₀ ht₀).1 (hL_val t ht).1 (pairwise_nested_dichotomy hL_pw t₀ ht₀ t ht) hlt2
          have hle2' : (Module.finrank K (S k ⊓ r.flag.subspace t.1 :
              Submodule K (Fin n → K)) : ℝ) +
              (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 :
                Submodule K (Fin n → K)) : ℝ) ≤ 2 := by
            exact_mod_cast hle2
          dsimp only [sc]; linarith
        have hsum_le1 : (L.map (fun t => t.2.2 * sc t)).sum ≤ 1 := by
          rw [← hL_sum]
          exact list_sum_mul_le_of_le_one L (fun t => t.2.2) sc
            (fun t ht => le_of_lt (hL_val t ht).2) hall_le1
        rw [max_eq_right (by linarith)]
        have hlin : (L.map (fun t => t.2.2 * max 0 (1 - sc t))).sum =
            (L.map (fun t => t.2.2)).sum - (L.map (fun t => t.2.2 * sc t)).sum := by
          have haux : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
              (∀ t ∈ xs, sc t ≤ 1) →
              (xs.map (fun t => t.2.2 * max 0 (1 - sc t))).sum =
                (xs.map (fun t => t.2.2)).sum - (xs.map (fun t => t.2.2 * sc t)).sum := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons t xs ih =>
              intro hle
              simp only [List.map_cons, List.sum_cons,
                max_eq_right (sub_nonneg.mpr (hle t (List.mem_cons_self ..))),
                ih (fun y hy => hle y (List.mem_cons_of_mem t hy))]
              ring
          exact haux L hall_le1
        rw [hlin, hL_sum]; ring
      · push Not at hex
        have hsum_ge1 : 1 ≤ (L.map (fun t => t.2.2 * sc t)).sum := by
          have haux : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
              (∀ t ∈ xs, 0 ≤ t.2.2 ∧ 1 ≤ sc t) →
              (xs.map (fun t => t.2.2)).sum ≤ (xs.map (fun t => t.2.2 * sc t)).sum := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons t xs ih =>
              intro h
              simp only [List.map_cons, List.sum_cons]
              have ht := h t (List.mem_cons_self ..)
              have h1 : t.2.2 ≤ t.2.2 * sc t := by nlinarith
              have h2 := ih fun y hy => h y (List.mem_cons_of_mem t hy)
              linarith
          rw [← hL_sum]
          exact haux L fun t ht => ⟨le_of_lt (hL_val t ht).2, hex t ht⟩
        rw [max_eq_left (by linarith)]
        have hzero : (L.map (fun t => t.2.2 * max 0 (1 - sc t))).sum = 0 := by
          have haux : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
              (∀ t ∈ xs, 1 ≤ sc t) → (xs.map (fun t => t.2.2 * max 0 (1 - sc t))).sum = 0 := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons t xs ih =>
              intro h
              have h1 : 1 - sc t ≤ 0 := by linarith [h t (List.mem_cons_self ..)]
              simp [max_eq_left h1, ih (fun y hy => h y (List.mem_cons_of_mem t hy))]
          exact haux L hex
        exact hzero.symm
    have hobj_avg : tauStar S (fun _ => 1) u = (L.map (fun t => t.2.2 * objPair t)).sum := by
      rw [← hx_eq, busemannObj_eq_add, busemannNegTop_eq, vec_mk, hsum_vec]
      simp_rw [hpen_eq]
      have hcomm : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
          (xs.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum +
            ∑ k : Fin m, u k * (xs.map (fun t => t.2.2 * max 0 (1 -
              ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
                (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 :
                  Submodule K (Fin n → K)) : ℝ)) / 2))).sum =
          (xs.map (fun t => t.2.2 * objPair t)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons t xs ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
          have hpull : ∑ k : Fin m, u k * (t.2.2 * max 0 (1 -
              ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
                (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 :
                  Submodule K (Fin n → K)) : ℝ)) / 2)) =
              t.2.2 * ∑ k : Fin m, u k * max 0 (1 -
                ((Module.finrank K (S k ⊓ r.flag.subspace t.1 : Submodule K (Fin n → K)) : ℝ) +
                  (Module.finrank K (S k ⊓ r.flag.subspace t.2.1 :
                    Submodule K (Fin n → K)) : ℝ)) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          dsimp only [objPair] at ih ⊢
          linarith
      exact hcomm L
    have hge_all : ∀ t ∈ L, tauStar S (fun _ => 1) u ≤ objPair t := fun t _ => by
      let rt : BuildingRep K n := ⟨halfPairInd t.1 t.2.1, halfPairInd_antitone t.1 t.2.1, r.flag⟩
      have hle := tauStar_le_busemannObj (S := S) (c := fun _ => 1) (u := u) hu
        (x := mk rt) (fun j => by rw [vec_mk]; exact halfPairInd_nonneg t.1 t.2.1 j)
      have hbus : busemannObj S (fun _ => 1) u (mk rt) = objPair t := by
        rw [busemannObj_eq_add, busemannNegTop_eq, vec_mk]
        dsimp only [rt, objPair]
        rw [sum_halfPairInd]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [busemannSubspace_eq, subspacePairing_mk, repSubspacePairing_eq_sum_diff,
          sum_halfPairInd_mul_diff, sub_eq_add_neg]
      rwa [hbus] at hle
    have hex_eq : ∃ t ∈ L, objPair t ≤ tauStar S (fun _ => 1) u := by
      by_contra hnone
      push Not at hnone
      have hlt : (L.map (fun t => t.2.2)).sum * tauStar S (fun _ => 1) u <
          (L.map (fun t => t.2.2 * objPair t)).sum := by
        have haux : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ), xs ≠ [] →
            (∀ t ∈ xs, 0 < t.2.2 ∧ tauStar S (fun _ => 1) u < objPair t) →
            (xs.map (fun t => t.2.2)).sum * tauStar S (fun _ => 1) u <
              (xs.map (fun t => t.2.2 * objPair t)).sum := by
          intro xs
          induction xs with
          | nil => intro hne _; exact (hne rfl).elim
          | cons x xs ih =>
            intro _ hall
            simp only [List.map_cons, List.sum_cons, add_mul]
            have hx := hall x (List.mem_cons_self ..)
            have h1 : x.2.2 * tauStar S (fun _ => 1) u < x.2.2 * objPair x :=
              mul_lt_mul_of_pos_left hx.2 hx.1
            cases xs with
            | nil => simp [h1]
            | cons y ys =>
              have h2 := ih (List.cons_ne_nil y ys) (fun u hu => hall u (List.mem_cons_of_mem x hu))
              linarith
        exact haux L hL_ne fun t ht => ⟨(hL_val t ht).2, hnone t ht⟩
      rw [hL_sum, one_mul, ← hobj_avg] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, ht, htle⟩ := hex_eq
    exact ⟨r.flag, t.1, t.2.1, (hL_val t ht).1, le_antisymm (hge_all t ht) htle⟩

/-- **Quarter-integrality of `τ*_{1, u}` for `u_k ∈ {0, 1/2, 1}`**:
when `dim S_k = 2` for all `k` and every capacity `u k` lies in `{0, 1/2, 1}`, `4 * τ*_{1, u}`
is a natural number. -/
theorem four_mul_tauStar_eq_nat_of_half_int_cap {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) {u : Fin m → ℝ}
    (hu : ∀ k, u k = 0 ∨ u k = 1 / 2 ∨ u k = 1) :
    ∃ t : ℕ, 4 * tauStar S (fun _ => 1) u = (t : ℝ) := by
  have hu0 : ∀ k, 0 ≤ u k := fun k => by rcases hu k with h | h | h <;> linarith
  obtain ⟨F, α, β, _, htau⟩ := exists_halfPair_opt_busemannObj hdim2 hu0
  let u2 : Fin m → ℕ := fun k => if u k = 0 then 0 else if u k = 1 / 2 then 1 else 2
  have hu2_cast : ∀ k, (u2 k : ℝ) = 2 * u k := fun k => by
    dsimp only [u2]
    rcases hu k with h | h | h
    · simp [h]
    · simp [h]
    · have hne0 : (1 : ℝ) ≠ 0 := by norm_num
      simp [h, hne0]
  let def2 : Fin m → ℕ := fun k =>
    2 - (Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) +
      Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)))
  have hdef2_cast : ∀ k, (def2 k : ℝ) = 2 * max 0 (1 -
      ((Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
        (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ)) / 2) := fun k => by
    dsimp only [def2]
    set s := Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) +
      Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K))
    by_cases hle : s ≤ 2
    · rw [Nat.cast_sub hle]
      have hle' : (s : ℝ) ≤ 2 := by exact_mod_cast hle
      have hnn : 0 ≤ 1 - ((Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ)) / 2 := by
        have hs : (s : ℝ) = (Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
            (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ) := by
          dsimp only [s]; push_cast; rfl
        linarith
      rw [max_eq_right hnn]
      dsimp only [s]; push_cast; ring
    · have h0 : 2 - s = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero]
      have hgt : (2 : ℝ) < (s : ℝ) := by exact_mod_cast (show 2 < s by omega)
      have hnp : 1 - ((Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ)) / 2 ≤ 0 := by
        have hs : (s : ℝ) = (Module.finrank K (S k ⊓ F.subspace α : Submodule K (Fin n → K)) : ℝ) +
            (Module.finrank K (S k ⊓ F.subspace β : Submodule K (Fin n → K)) : ℝ) := by
          dsimp only [s]; push_cast; rfl
        linarith
      rw [max_eq_left hnp, mul_zero]
  refine ⟨2 * (α.val + β.val) + ∑ k : Fin m, u2 k * def2 k, ?_⟩
  rw [htau, mul_add, Finset.mul_sum]
  push_cast
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu2_cast k, hdef2_cast k]
    ring

/-- **Theorem 4.1** (`main.tex:1016-1020`, Cunningham–Loebl–Vande Vate duality):
when `dim S_k = 2` for all `k ∈ Fin m`, `τ*` equals the minimum of `(dim X + dim Y) / 2` over all
nested 2-covers `(X, Y)`. -/
theorem theorem_twoCover_duality {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) :
    IsLeast
      {v : ℝ | ∃ X Y : Submodule K (Fin n → K),
        IsTwoCover S X Y ∧ v = ((Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ)) / 2}
      (tauStarUnweighted S) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨F, α, β, hαβ, htau⟩ :=
      exists_halfPair_opt_busemannObj hdim2 (u := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    let X := F.subspace α
    let Y0 := F.subspace β
    have hXY0 : X ≤ Y0 := F.mono hαβ
    -- Augment `Y0` by `⊔ S k` for each violated `k` without increasing the penalized objective.
    have haug : ∀ (s : Finset (Fin m)),
        ∃ Y : Submodule K (Fin n → K), Y0 ≤ Y ∧
          (∀ k ∈ s, 2 ≤ Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) +
            Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K))) ∧
          ((Module.finrank K Y : ℝ) - (Module.finrank K Y0 : ℝ)) / 2 ≤
            ∑ k ∈ s, max 0 (1 -
              ((Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
                (Module.finrank K (S k ⊓ Y0 : Submodule K (Fin n → K)) : ℝ)) / 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨Y0, le_rfl, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
      | insert k s hks ih =>
        obtain ⟨Y, hY0_le, hcov_s, hcost_s⟩ := ih
        rw [Finset.sum_insert hks]
        by_cases hk : 2 ≤ Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) +
            Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K))
        · refine ⟨Y, hY0_le, fun j hj => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact hk
            · exact hcov_s j hj'
          · linarith [le_max_left (0 : ℝ) (1 -
              ((Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
                (Module.finrank K (S k ⊓ Y0 : Submodule K (Fin n → K)) : ℝ)) / 2)]
        · push Not at hk
          let Y' := Y ⊔ S k
          have hY_le : Y ≤ Y' := le_sup_left
          have hS_le : S k ≤ Y' := le_sup_right
          have hX_le_Y : X ≤ Y := hXY0.trans hY0_le
          have hdim_X_le_Y : Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) ≤
              Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) :=
            Submodule.finrank_mono (inf_le_inf_left (S k) hX_le_Y)
          have hdim_X0 : Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) = 0 := by omega
          have hdim_Y0_le : Module.finrank K (S k ⊓ Y0 : Submodule K (Fin n → K)) ≤
              Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) :=
            Submodule.finrank_mono (inf_le_inf_left (S k) hY0_le)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq Y (S k)
          rw [inf_comm] at hsup
          have hdim_inc : (Module.finrank K Y' : ℝ) - (Module.finrank K Y : ℝ) =
              2 - (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) := by
            have h1 : (Module.finrank K Y' : ℝ) +
                (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) =
                (Module.finrank K Y : ℝ) + 2 := by
              have h2 := hdim2 k
              dsimp only [Y']
              exact_mod_cast (by omega : Module.finrank K (Y ⊔ S k : Submodule K (Fin n → K)) +
                Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) =
                Module.finrank K Y + 2)
            linarith
          have hdim_Y0_le' : (Module.finrank K (S k ⊓ Y0 : Submodule K (Fin n → K)) : ℝ) ≤
              (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) := by
            exact_mod_cast hdim_Y0_le
          have hmax_ge : ((Module.finrank K Y' : ℝ) - (Module.finrank K Y : ℝ)) / 2 ≤
              max 0 (1 - ((Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
                (Module.finrank K (S k ⊓ Y0 : Submodule K (Fin n → K)) : ℝ)) / 2) := by
            refine le_trans ?_ (le_max_right 0 _)
            rw [hdim_inc, hdim_X0, Nat.cast_zero, zero_add]
            linarith
          refine ⟨Y', hY0_le.trans hY_le, fun j hj => ?_, by linarith⟩
          rcases Finset.mem_insert.mp hj with hjk | hj'
          · subst hjk
            have hinf : S j ⊓ Y' = S j := inf_eq_left.mpr hS_le
            rw [hinf, hdim2 j]; omega
          · have hmono : Module.finrank K (S j ⊓ Y : Submodule K (Fin n → K)) ≤
                Module.finrank K (S j ⊓ Y' : Submodule K (Fin n → K)) :=
              Submodule.finrank_mono (inf_le_inf_left (S j) hY_le)
            have := hcov_s j hj'; omega
    obtain ⟨Y, hY0_le, hcov_all, hcost⟩ := haug Finset.univ
    have hcov : IsTwoCover S X Y := ⟨hXY0.trans hY0_le, fun k => hcov_all k (Finset.mem_univ k)⟩
    have hge := tauStarUnweighted_le_of_isTwoCover hcov
    have hle : ((Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ)) / 2 ≤ tauStarUnweighted S := by
      change _ ≤ tauStar S (fun _ => 1) (fun _ => 1)
      rw [htau]
      simp only [one_mul, ← F.finrank_eq α, ← F.finrank_eq β]
      dsimp only [X, Y0] at hcost ⊢
      linarith
    exact ⟨X, Y, hcov, le_antisymm hge hle⟩
  · rintro v ⟨X, Y, hcov, rfl⟩
    exact tauStarUnweighted_le_of_isTwoCover hcov

/-- Immediate corollary of Theorem 4.1: when `dim S_k = 2` for all `k`, `2 * τ*` is a natural
number. -/
theorem two_mul_tauStarUnweighted_eq_nat {S : Fin m → Submodule K (Fin n → K)}
    (hdim2 : ∀ k, Module.finrank K (S k) = 2) :
    ∃ t : ℕ, 2 * tauStarUnweighted S = (t : ℝ) := by
  obtain ⟨X, Y, _, heq⟩ := (theorem_twoCover_duality hdim2).1
  refine ⟨Module.finrank K X + Module.finrank K Y, ?_⟩
  push_cast; linarith

end RepairedLemma42AndTheorem41

end Papers.arxiv_2608_13972
