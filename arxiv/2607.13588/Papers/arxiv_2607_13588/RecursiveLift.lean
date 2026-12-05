module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton Difference Lifting, Ternary Pair Partitions, and Naive Splice Counterexample

This module formalizes the supporting algebraic and combinatorial ingredients for the recursive
seed lifting construction in Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.exists_nonzero_ternary_weight_pair_partition`:
  partition of all nonzero ternary words of length `n ≥ 1` into equal-Hamming-weight,
  Hamming-distance-`1` pairs witnessing every coordinate `c : Fin n`.
* `Papers.arxiv_2607_13588.newtonBlockZ`, `Papers.arxiv_2607_13588.newtonBlockY`,
  `Papers.arxiv_2607_13588.normLastZ`:
  the Newton binomial basis vectors for polynomial-difference lifting and the constant-shift
  normalization `Z - Z (L - 1)`.
* `Papers.arxiv_2607_13588.polyDiffLift_newton_step`,
  `Papers.arxiv_2607_13588.polyDiffLift_fixed_step`,
  `Papers.arxiv_2607_13588.eq_of_necklace_sdsPolyDiffLift_eq`:
  coordinate-isolation formulas for `polyDiffLift` and necklace injectivity up to constant
  shifts on `Z`.
* `Papers.arxiv_2607_13588.hammingDist_naive_two_way_z_splice_return_eq_six`,
  `Papers.arxiv_2607_13588.naive_two_way_z_splice_counterexample`:
  statement-level sharpness counterexample showing that the naive ternary 2-way `Z`-splice
  `(Z₁, Y₁, X₁) → (Z₂, Y₂, X₂) → ⋯ → (Z₂, Y₂, X₁) → (Z₁, Y₁, X₂)` produces a return jump of
  Hamming distance `6` (`≠ 3`).

## Source correspondence

* Section 3.4 equal-weight ternary pair-partition lemma (`STGC_NoBin.tex:1033–1052`) —
  `exists_nonzero_ternary_weight_pair_partition`.
* Section 3.4 naive 2-way `Z`-splice return transition (`STGC_NoBin.tex:990–1020`) —
  `hammingDist_naive_two_way_z_splice_return_eq_six`,
  `naive_two_way_z_splice_counterexample`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

/-! ### Equal-Weight Nonzero Ternary Word Pair Partition -/

section TernaryPairPartition

private def ternaryPartner : ∀ n : ℕ, (Fin n → ZMod 3) → (Fin n → ZMod 3)
  | 0, w => w
  | n + 1, w =>
    if w (Fin.last n) = 0 then
      Fin.snoc (ternaryPartner n (Fin.init w)) 0
    else
      Fin.snoc (Fin.init w) (-w (Fin.last n))

private lemma ternaryPartner_snoc {n : ℕ} (u : Fin n → ZMod 3) (x : ZMod 3) :
    ternaryPartner (n + 1) (Fin.snoc u x : Fin (n + 1) → ZMod 3) =
      if x = 0 then (Fin.snoc (ternaryPartner n u) 0 : Fin (n + 1) → ZMod 3)
      else (Fin.snoc u (-x) : Fin (n + 1) → ZMod 3) := by
  simp [ternaryPartner]

private lemma ternaryPartner_zero : ∀ n : ℕ, ternaryPartner n 0 = 0
  | 0 => rfl
  | n + 1 => by
    have h0 : (0 : Fin (n + 1) → ZMod 3) = Fin.snoc (0 : Fin n → ZMod 3) 0 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [h0, ternaryPartner_snoc]
    simp [ternaryPartner_zero n]

private lemma ternaryPartner_involutive :
    ∀ (n : ℕ) (w : Fin n → ZMod 3), ternaryPartner n (ternaryPartner n w) = w
  | 0, _ => rfl
  | n + 1, w => by
    refine Fin.snocCases (fun u x ↦ ?_) w
    by_cases hx : x = 0
    · simp [ternaryPartner_snoc, hx, ternaryPartner_involutive n]
    · have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
      simp [ternaryPartner_snoc, hx, hneg]

private lemma hammingNorm_snoc {n : ℕ} (u : Fin n → ZMod 3) (x : ZMod 3) :
    hammingNorm (Fin.snoc u x : Fin (n + 1) → ZMod 3) =
      hammingNorm u + if x = 0 then 0 else 1 := by
  change (Finset.univ.filter
      (fun i : Fin (n + 1) ↦ (Fin.snoc u x : Fin (n + 1) → ZMod 3) i ≠ 0)).card =
    (Finset.univ.filter (fun j : Fin n ↦ u j ≠ 0)).card + if x = 0 then 0 else 1
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq]
  congr 1
  by_cases hx : x = 0 <;> simp [hx]

private lemma hammingDist_snoc {n : ℕ} (u v : Fin n → ZMod 3) (x y : ZMod 3) :
    hammingDist (Fin.snoc u x : Fin (n + 1) → ZMod 3)
        (Fin.snoc v y : Fin (n + 1) → ZMod 3) =
      hammingDist u v + if x = y then 0 else 1 := by
  change (Finset.univ.filter (fun i : Fin (n + 1) ↦
      (Fin.snoc u x : Fin (n + 1) → ZMod 3) i ≠
        (Fin.snoc v y : Fin (n + 1) → ZMod 3) i)).card =
    (Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j)).card + if x = y then 0 else 1
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq]
  congr 1
  by_cases hxy : x = y <;> simp [hxy]

private lemma hammingNorm_ternaryPartner :
    ∀ (n : ℕ) (w : Fin n → ZMod 3), hammingNorm (ternaryPartner n w) = hammingNorm w
  | 0, _ => rfl
  | n + 1, w => by
    refine Fin.snocCases (fun u x ↦ ?_) w
    rw [ternaryPartner_snoc]
    by_cases hx : x = 0
    · simp [hx, hammingNorm_snoc, hammingNorm_ternaryPartner n]
    · have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
      simp [hx, hneg, hammingNorm_snoc]

private lemma zmod3_ne_neg_of_ne_zero : ∀ {x : ZMod 3}, x ≠ 0 → x ≠ -x := by decide

private lemma hammingDist_ternaryPartner :
    ∀ {n : ℕ} {w : Fin n → ZMod 3}, w ≠ 0 → hammingDist w (ternaryPartner n w) = 1
  | 0, w, hw => False.elim (hw (Subsingleton.elim w 0))
  | n + 1, w, hw => by
    revert hw
    refine Fin.snocCases (fun u x hw ↦ ?_) w
    rw [ternaryPartner_snoc]
    by_cases hx : x = 0
    · subst hx
      have hu : u ≠ 0 := by
        intro h0; subst h0; apply hw
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      simp [hammingDist_snoc, hammingDist_ternaryPartner hu]
    · have hne : x ≠ -x := zmod3_ne_neg_of_ne_zero hx
      simp [hx, hammingDist_snoc, hne]

private lemma ternaryPartner_single_one :
    ∀ (n : ℕ) (c : Fin n),
      ternaryPartner n (Pi.single c (1 : ZMod 3)) = Pi.single c (-1 : ZMod 3)
  | 0, c => Fin.elim0 c
  | n + 1, c => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · have hsnoc : (Pi.single (Fin.last n) (1 : ZMod 3) : Fin (n + 1) → ZMod 3) =
          Fin.snoc (0 : Fin n → ZMod 3) 1 := by
        ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k
        · simp
        · simp [Fin.castSucc_ne_last]
      rw [hsnoc, ternaryPartner_snoc]
      ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k
      · simp
      · simp [Fin.castSucc_ne_last]
    · have hsnoc : (Pi.single j.castSucc (1 : ZMod 3) : Fin (n + 1) → ZMod 3) =
          Fin.snoc (Pi.single j (1 : ZMod 3)) 0 := by
        ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k
        · simp [(Fin.castSucc_ne_last j).symm]
        · by_cases hmj : m = j <;> simp [hmj, Fin.castSucc_inj]
      rw [hsnoc, ternaryPartner_snoc]
      simp only [↓reduceIte, ternaryPartner_single_one n j]
      ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k
      · simp [(Fin.castSucc_ne_last j).symm]
      · by_cases hmj : m = j <;> simp [hmj, Fin.castSucc_inj]

/-- For every length `n ≥ 1`, the nonzero ternary words `v : Fin n → ZMod 3` (`v ≠ 0`) admit a
fixed-point-free involution `π` and an equivalent partition `P` into `2`-element pairs `{u, v}`
such that paired words have equal Hamming weight, Hamming distance `1`, and for every coordinate
`c : Fin n` at least one pair differs at `c`. -/
theorem exists_nonzero_ternary_weight_pair_partition {n : ℕ} (hn : 1 ≤ n) :
    (∃ π : (Fin n → ZMod 3) → (Fin n → ZMod 3),
      π 0 = 0 ∧
      (∀ w : Fin n → ZMod 3, π (π w) = w) ∧
      (∀ w : Fin n → ZMod 3, w ≠ 0 →
        π w ≠ 0 ∧ π w ≠ w ∧ hammingNorm (π w) = hammingNorm w ∧
          hammingDist w (π w) = 1) ∧
      (∀ c : Fin n, ∃ w : Fin n → ZMod 3, w ≠ 0 ∧ w c ≠ π w c)) ∧
    ∃ P : Finset (Finset (Fin n → ZMod 3)),
      P.Nonempty ∧
      (∀ B ∈ P, B.card = 2) ∧
      (P : Set (Finset (Fin n → ZMod 3))).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ.filter (fun v : Fin n → ZMod 3 ↦ v ≠ 0) ∧
      (∀ B ∈ P, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        hammingNorm u = hammingNorm v ∧ hammingDist u v = 1) ∧
      (∀ c : Fin n, ∃ B ∈ P, ∃ u ∈ B, ∃ v ∈ B, u c ≠ v c) := by
  let π := ternaryPartner n
  have hπ_zero : π 0 = 0 := ternaryPartner_zero n
  have hπ_inv : ∀ w, π (π w) = w := ternaryPartner_involutive n
  have hπ_prop : ∀ w : Fin n → ZMod 3, w ≠ 0 →
      π w ≠ 0 ∧ π w ≠ w ∧ hammingNorm (π w) = hammingNorm w ∧ hammingDist w (π w) = 1 := by
    intro w hw
    have hdist : hammingDist w (π w) = 1 := hammingDist_ternaryPartner hw
    have hne0 : π w ≠ 0 := fun h0 ↦ hw (by rw [← hπ_inv w, h0, hπ_zero])
    have hnew : π w ≠ w := fun heq ↦ by
      rw [heq, hammingDist_self] at hdist; exact zero_ne_one hdist
    exact ⟨hne0, hnew, hammingNorm_ternaryPartner n w, hdist⟩
  have hπ_coord : ∀ c : Fin n, ∃ w : Fin n → ZMod 3, w ≠ 0 ∧ w c ≠ π w c := by
    intro c
    refine ⟨Pi.single c 1, ?_, ?_⟩
    · intro h0
      have hc := congrFun h0 c
      simp at hc
    · dsimp [π]
      rw [ternaryPartner_single_one n c]
      simp only [Pi.single_eq_same]
      decide
  refine ⟨⟨π, hπ_zero, hπ_inv, hπ_prop, hπ_coord⟩, ?_⟩
  let S : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun v ↦ v ≠ 0)
  let P : Finset (Finset (Fin n → ZMod 3)) := S.image (fun w ↦ ({w, π w} : Finset _))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, -⟩ := hπ_coord ⟨0, hn⟩
    exact ⟨{w, π w},
      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩⟩
  · intro B hB
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hB
    have hw : w ≠ 0 := (Finset.mem_filter.mp hwS).2
    exact Finset.card_pair (hπ_prop w hw).2.1.symm
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨w₁, hw₁S, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨w₂, hw₂S, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · subst h; rfl
    · rw [h, hπ_inv, Finset.pair_comm]
    · subst h; rw [hπ_inv, Finset.pair_comm]
    · have hw : w₁ = w₂ := by rw [← hπ_inv w₁, h, hπ_inv]
      subst hw; rfl
  · ext v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨B, hB, hv⟩
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hB
      have hw : w ≠ 0 := (Finset.mem_filter.mp hwS).2
      change v ∈ ({w, π w} : Finset _) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hwS
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hπ_prop w hw).1⟩
    · intro hvS
      exact ⟨{v, π v}, Finset.mem_image.mpr ⟨v, hvS, rfl⟩, Finset.mem_insert_self _ _⟩
  · intro B hB u hu v hv huv
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hB
    have hw : w ≠ 0 := (Finset.mem_filter.mp hwS).2
    obtain ⟨-, -, hnorm, hdist⟩ := hπ_prop w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact ⟨hnorm.symm, hdist⟩
    · exact ⟨hnorm, by rwa [hammingDist_comm]⟩
    · exact False.elim (huv rfl)
  · intro c
    obtain ⟨w, hw, hwc⟩ := hπ_coord c
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    refine ⟨{w, π w}, Finset.mem_image.mpr ⟨w, hwS, rfl⟩, w, by simp, π w, by simp, hwc⟩

end TernaryPairPartition

/-! ### Newton Difference Increments and Necklace Projection Lemmas -/

section NewtonAndNecklaceLemmas

/-- Linearity of `polyDiffLift` under subtraction of triples `(Z, Y, X)`. -/
theorem polyDiffLift_sub {p L : ℕ} (Z₁ Z₂ : Fin L → ZMod p)
    (Y₁ Y₂ : Fin (p - 2) → Fin L → ZMod p) (X₁ X₂ : Fin L → ZMod p) :
    polyDiffLift p L Z₂ Y₂ X₂ - polyDiffLift p L Z₁ Y₁ X₁ =
      polyDiffLift p L (Z₂ - Z₁) (Y₂ - Y₁) (X₂ - X₁) := by
  ext j
  rw [Pi.sub_apply, polyDiffLift_apply, polyDiffLift_apply, polyDiffLift_apply]
  by_cases hL : 0 < L
  · simp only [hL, ↓reduceDIte, Pi.sub_apply]
    set S₂ := ∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ j.1 / L) Finset.univ,
      (Nat.choose (j.1 / L) (i.1 + 1) : ZMod p) * Y₂ i ⟨j.1 % L, Nat.mod_lt _ hL⟩
    set S₁ := ∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ j.1 / L) Finset.univ,
      (Nat.choose (j.1 / L) (i.1 + 1) : ZMod p) * Y₁ i ⟨j.1 % L, Nat.mod_lt _ hL⟩
    set S₀ := ∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ j.1 / L) Finset.univ,
      (Nat.choose (j.1 / L) (i.1 + 1) : ZMod p) *
        (Y₂ i ⟨j.1 % L, Nat.mod_lt _ hL⟩ - Y₁ i ⟨j.1 % L, Nat.mod_lt _ hL⟩)
    have hsum : S₂ - S₁ = S₀ := by
      dsimp only [S₂, S₁, S₀]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
    rw [← hsum]; by_cases hk : j.1 / L = p - 1 <;> simp only [hk, ↓reduceIte] <;> abel
  · simp only [hL, ↓reduceDIte, sub_self]

/-- If `v - u = Pi.single j α` with `α ≠ 0`, then `hammingDist u v = 1` and `u j ≠ v j`. -/
theorem hammingDist_eq_one_of_sub_eq_single {N p : ℕ} {u v : Fin N → ZMod p}
    {j : Fin N} {α : ZMod p} (hsub : v - u = Pi.single j α) (hα : α ≠ 0) :
    hammingDist u v = 1 ∧ u j ≠ v j := by
  have hdiff : ∀ q : Fin N, u q ≠ v q ↔ q = j := fun q ↦ by
    have hq := congrFun hsub q; rw [Pi.sub_apply] at hq; rw [ne_comm, ← sub_ne_zero, hq]
    by_cases hqj : q = j <;> simp [hqj, hα]
  refine ⟨?_, (hdiff j).mpr rfl⟩
  change (Finset.univ.filter (fun q : Fin N ↦ u q ≠ v q)).card = 1
  rw [show Finset.univ.filter (fun q : Fin N ↦ u q ≠ v q) = {j} by ext q; simp [hdiff]]
  exact Finset.card_singleton j

/-- If `hammingDist u v = 1` and `u c ≠ v c`, then `v - u = Pi.single c (v c - u c)` with nonzero
increment. -/
theorem sub_eq_single_of_hammingDist_eq_one {N p : ℕ} {u v : Fin N → ZMod p}
    {c : Fin N} (hdist : hammingDist u v = 1) (hne : u c ≠ v c) :
    v - u = Pi.single c (v c - u c) ∧ v c - u c ≠ 0 := by
  refine ⟨?_, sub_ne_zero.mpr hne.symm⟩
  change (Finset.univ.filter (fun q : Fin N ↦ u q ≠ v q)).card = 1 at hdist
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hdist
  have hc_eq : c = c₀ := by
    have hmem : c ∈ Finset.univ.filter (fun q : Fin N ↦ u q ≠ v q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
    rwa [hc₀, Finset.mem_singleton] at hmem
  subst hc_eq; ext q; rw [Pi.sub_apply]
  by_cases hqc : q = c
  · subst hqc; simp
  · have heq : u q = v q := by
      by_contra hneq
      have hmem : q ∈ Finset.univ.filter (fun r : Fin N ↦ u r ≠ v r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hneq⟩
      rw [hc₀, Finset.mem_singleton] at hmem; exact hqc hmem
    simp [hqc, heq]

private lemma choose_pred_prime_cast {p : ℕ} (hp : p.Prime) :
    ∀ {k₀ : ℕ}, k₀ < p → (Nat.choose (p - 1) k₀ : ZMod p) = (-1 : ZMod p) ^ k₀
  | 0, _ => by simp
  | k₀ + 1, hk₀ => by
    have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hpascal : Nat.choose p (k₀ + 1) =
        Nat.choose (p - 1) k₀ + Nat.choose (p - 1) (k₀ + 1) := by
      conv_lhs => rw [← hp_eq]; exact Nat.choose_succ_succ (p - 1) k₀
    have hdvd : (Nat.choose p (k₀ + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) hk₀)
    have hcast : (Nat.choose (p - 1) k₀ : ZMod p) +
        (Nat.choose (p - 1) (k₀ + 1) : ZMod p) = 0 := by
      rw [← Nat.cast_add, ← hpascal, hdvd]
    rw [choose_pred_prime_cast hp (Nat.lt_of_succ_lt hk₀)] at hcast
    rw [eq_neg_of_add_eq_zero_right hcast, pow_succ]; ring

/-- `Z`-block coefficient of the `k₀`-th Newton basis vector isolating block `k₀` in
`polyDiffLift`. -/
def newtonBlockZ {p : ℕ} (k₀ : ℕ) (α : ZMod p) : ZMod p :=
  if k₀ = 0 then α else 0

/-- Defining equation for `newtonBlockZ`. -/
theorem newtonBlockZ_def {p : ℕ} (k₀ : ℕ) (α : ZMod p) :
    newtonBlockZ k₀ α = if k₀ = 0 then α else 0 := by rfl

/-- Evaluation of `newtonBlockZ` at `k₀ = 0`. -/
@[simp]
theorem newtonBlockZ_zero {p : ℕ} (α : ZMod p) : newtonBlockZ 0 α = α := by
  simp [newtonBlockZ_def]

/-- Vanishing of `newtonBlockZ` for nonzero `k₀`. -/
@[simp]
theorem newtonBlockZ_succ {p : ℕ} (k₀ : ℕ) (α : ZMod p) : newtonBlockZ (k₀ + 1) α = 0 := by
  simp [newtonBlockZ_def]

/-- Scalar multiplicativity of `newtonBlockZ`. -/
@[simp]
theorem newtonBlockZ_mul {p : ℕ} (k₀ : ℕ) (c α : ZMod p) :
    newtonBlockZ k₀ (c * α) = c * newtonBlockZ k₀ α := by
  rw [newtonBlockZ_def, newtonBlockZ_def]; split_ifs <;> ring

/-- Negation equivariance of `newtonBlockZ`. -/
@[simp]
theorem newtonBlockZ_neg {p : ℕ} (k₀ : ℕ) (α : ZMod p) :
    newtonBlockZ k₀ (-α) = -newtonBlockZ k₀ α := by
  rw [newtonBlockZ_def, newtonBlockZ_def]; split_ifs <;> ring

/-- `Y`-block coefficients of the `k₀`-th Newton basis vector isolating block `k₀` in
`polyDiffLift`. -/
def newtonBlockY {p : ℕ} (k₀ : ℕ) (α : ZMod p) (s : Fin (p - 2)) : ZMod p :=
  if k₀ ≤ s.1 + 1 then
    (-1 : ZMod p) ^ (s.1 + 1 - k₀) * (Nat.choose (s.1 + 1) k₀ : ZMod p) * α
  else 0

/-- Defining equation for `newtonBlockY`. -/
theorem newtonBlockY_def {p : ℕ} (k₀ : ℕ) (α : ZMod p) (s : Fin (p - 2)) :
    newtonBlockY k₀ α s =
      if k₀ ≤ s.1 + 1 then
        (-1 : ZMod p) ^ (s.1 + 1 - k₀) * (Nat.choose (s.1 + 1) k₀ : ZMod p) * α
      else 0 := by rfl

/-- Scalar multiplicativity of `newtonBlockY`. -/
@[simp]
theorem newtonBlockY_mul {p : ℕ} (k₀ : ℕ) (c α : ZMod p) (s : Fin (p - 2)) :
    newtonBlockY k₀ (c * α) s = c * newtonBlockY k₀ α s := by
  rw [newtonBlockY_def, newtonBlockY_def]; split_ifs <;> ring

/-- Negation equivariance of `newtonBlockY`. -/
@[simp]
theorem newtonBlockY_neg {p : ℕ} (k₀ : ℕ) (α : ZMod p) (s : Fin (p - 2)) :
    newtonBlockY k₀ (-α) s = -newtonBlockY k₀ α s := by
  rw [newtonBlockY_def, newtonBlockY_def]; split_ifs <;> ring

/-- Diagonal value `newtonBlockY (s.1 + 1) α s = α`. -/
@[simp]
theorem newtonBlockY_self {p : ℕ} (α : ZMod p) (s : Fin (p - 2)) :
    newtonBlockY (s.1 + 1) α s = α := by
  simp [newtonBlockY_def]

/-- Lower-diagonal evaluation `newtonBlockY 0 α s` when `s.1 = 0`. -/
@[simp]
theorem newtonBlockY_zero_of_val_zero {p : ℕ} (α : ZMod p) {s : Fin (p - 2)} (hs : s.1 = 0) :
    newtonBlockY 0 α s = -α := by
  simp [newtonBlockY_def, hs]

/-- Strict upper-triangular vanishing of `newtonBlockY` for `s.1 + 1 < k₀`. -/
theorem newtonBlockY_eq_zero_of_lt {p : ℕ} {k₀ : ℕ} (α : ZMod p) {s : Fin (p - 2)}
    (hlt : s.1 + 1 < k₀) : newtonBlockY k₀ α s = 0 := by
  rw [newtonBlockY_def, ite_eq_right_iff]; intro h; omega

private lemma newton_scalar_identity {p k₀ k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk₀ : k₀ < p - 1) (hk : k < p) (α : ZMod p) :
    newtonBlockZ k₀ α +
        (∑ s : Fin (p - 2), (Nat.choose k (s.1 + 1) : ZMod p) * newtonBlockY k₀ α s) +
        (if k = p - 1 then α else 0) =
      if k = k₀ then α else 0 := by
  let term : ℕ → ZMod p := fun r ↦
    if k₀ ≤ r then (-1 : ZMod p) ^ (r - k₀) * (Nat.choose k r : ZMod p) *
      (Nat.choose r k₀ : ZMod p) * α
    else 0
  have hlhs :
      newtonBlockZ k₀ α +
          (∑ s : Fin (p - 2), (Nat.choose k (s.1 + 1) : ZMod p) * newtonBlockY k₀ α s) +
          (if k = p - 1 then α else 0) =
        ∑ r ∈ Finset.range p, term r := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hp2 : p - 1 = (p - 2) + 1 := by omega
    rw [congrArg Finset.range hp1, Finset.sum_range_succ, congrArg Finset.range hp2,
      Finset.sum_range_succ']
    have h0 : term 0 = newtonBlockZ k₀ α := by
      dsimp [term]; rw [newtonBlockZ_def]
      by_cases hk0 : k₀ = 0
      · subst hk0; simp
      · simp [hk0, show ¬ k₀ ≤ 0 by omega]
    have hmid : (∑ i ∈ Finset.range (p - 2), term (i + 1)) =
        ∑ s : Fin (p - 2), (Nat.choose k (s.1 + 1) : ZMod p) * newtonBlockY k₀ α s := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ term (i + 1)) (p - 2)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [term]; rw [newtonBlockY_def]; split_ifs <;> ring
    have hlast : term (p - 1) = if k = p - 1 then α else 0 := by
      dsimp [term]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
      by_cases hkp : k = p - 1
      · subst hkp
        simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
        have hpow :
            (-1 : ZMod p) ^ (p - 1 - k₀) * (-1 : ZMod p) ^ k₀ = (-1 : ZMod p) ^ (p - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have heven : Even (p - 1) := by
          obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega); exact ⟨m, by omega⟩
        rw [choose_pred_prime_cast hp (by omega), hpow, heven.neg_one_pow, one_mul]
      · simp [hkp, Nat.choose_eq_zero_of_lt (show k < p - 1 by omega)]
    rw [h0, hmid, hlast]; ring
  rw [hlhs]
  by_cases hle : k₀ ≤ k
  · have htrunc : ∑ r ∈ Finset.range p, term r = ∑ r ∈ Finset.range (k + 1), term r := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ p by omega)
      rw [congrArg Finset.range hd, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range d, term (k + 1 + x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          dsimp [term]; split_ifs
          · simp [Nat.choose_eq_zero_of_lt (show k < k + 1 + x by omega)]
          · rfl
      rw [hzero, add_zero]
    rw [htrunc, show k + 1 = k₀ + (k - k₀ + 1) by omega, Finset.sum_range_add]
    have hlow : ∑ r ∈ Finset.range k₀, term r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        dsimp [term]; simp [Nat.not_le_of_lt (Finset.mem_range.mp hr)]
    rw [hlow, zero_add]
    have hshift :
        (∑ j ∈ Finset.range (k - k₀ + 1), term (k₀ + j)) =
          (Nat.choose k k₀ : ZMod p) * α *
            ∑ j ∈ Finset.range (k - k₀ + 1),
              (-1 : ZMod p) ^ j * (Nat.choose (k - k₀) j : ZMod p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [term]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.le_add_right k₀ j))]
      have hsub_eq : k₀ + j - k₀ = j := Nat.add_sub_cancel_left k₀ j
      have hcmul : (Nat.choose k (k₀ + j) : ZMod p) * (Nat.choose (k₀ + j) k₀ : ZMod p) =
          (Nat.choose k k₀ : ZMod p) * (Nat.choose (k - k₀) j : ZMod p) := by
        have h := Nat.choose_mul (n := k) (k := k₀ + j) (s := k₀) (Nat.le_add_right k₀ j)
        rw [hsub_eq] at h; rw [← Nat.cast_mul, ← Nat.cast_mul, h]
      rw [hsub_eq]
      calc (-1 : ZMod p) ^ j * (Nat.choose k (k₀ + j) : ZMod p) *
            (Nat.choose (k₀ + j) k₀ : ZMod p) * α
          = (-1 : ZMod p) ^ j * ((Nat.choose k (k₀ + j) : ZMod p) *
            (Nat.choose (k₀ + j) k₀ : ZMod p)) * α := by ring
        _ = (-1 : ZMod p) ^ j * ((Nat.choose k k₀ : ZMod p) *
            (Nat.choose (k - k₀) j : ZMod p)) * α := by rw [hcmul]
        _ = (Nat.choose k k₀ : ZMod p) * α *
            ((-1 : ZMod p) ^ j * (Nat.choose (k - k₀) j : ZMod p)) := by ring
    rw [hshift]
    have halt : (∑ j ∈ Finset.range (k - k₀ + 1),
        (-1 : ZMod p) ^ j * (Nat.choose (k - k₀) j : ZMod p)) =
        if k - k₀ = 0 then 1 else 0 := by
      have hcast :=
        congrArg (Int.cast : ℤ → ZMod p) (Int.alternating_sum_range_choose (n := k - k₀))
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, apply_ite (Int.cast : ℤ → ZMod p), Int.cast_zero] using hcast
    rw [halt]
    by_cases heq : k = k₀
    · subst heq; simp
    · simp [heq, show k - k₀ ≠ 0 by omega]
  · have hne : k ≠ k₀ := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp [term]; split_ifs
    · simp [Nat.choose_eq_zero_of_lt (show k < r by omega)]
    · rfl

/-- Coordinate isolation for `polyDiffLift`: adding `(newtonBlockZ k₀ α, newtonBlockY k₀ α)` at
coordinate `c` together with `Pi.single c α` in `X` flips only position `k₀ * L + c` in
`polyDiffLift p L`. -/
theorem polyDiffLift_newton_step {p L k₀ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 0 < L) (hk₀ : k₀ < p - 1) (c : Fin L) (α : ZMod p) :
    polyDiffLift p L (Pi.single c (newtonBlockZ k₀ α))
        (fun s ↦ Pi.single c (newtonBlockY k₀ α s)) (Pi.single c α) =
      Pi.single ⟨k₀ * L + c.1, by
        calc k₀ * L + c.1 < (k₀ + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
          _ ≤ p * L := Nat.mul_le_mul_right L (by omega)⟩ α := by
  ext j; rw [polyDiffLift_apply]; simp only [hL, ↓reduceDIte]
  let r : Fin L := ⟨j.1 % L, Nat.mod_lt _ hL⟩
  let k : ℕ := j.1 / L
  have hk_lt : k < p := (Nat.div_lt_iff_lt_mul hL).mpr j.2
  have hj_eq : L * k + r.1 = j.1 := Nat.div_add_mod j.1 L
  let idx : Fin (p * L) := ⟨k₀ * L + c.1, by
    calc k₀ * L + c.1 < (k₀ + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
      _ ≤ p * L := Nat.mul_le_mul_right L (by omega)⟩
  change (Pi.single c (newtonBlockZ k₀ α) : Fin L → ZMod p) r +
      (∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ k) Finset.univ,
        (Nat.choose k (i.1 + 1) : ZMod p) *
          (Pi.single c (newtonBlockY k₀ α i) : Fin L → ZMod p) r) +
      (if k = p - 1 then (Pi.single c α : Fin L → ZMod p) r else 0) =
      (Pi.single idx α : Fin (p * L) → ZMod p) j
  by_cases hrc : r = c
  · rw [hrc]; simp only [Pi.single_eq_same]
    have hunfilt :
        (∑ i ∈ Finset.filter (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ k) Finset.univ,
          (Nat.choose k (i.1 + 1) : ZMod p) * newtonBlockY k₀ α i) =
        ∑ i : Fin (p - 2), (Nat.choose k (i.1 + 1) : ZMod p) * newtonBlockY k₀ α i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (p - 2) ↦ i.1 + 1 ≤ k)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (p - 2) ↦ ¬ i.1 + 1 ≤ k),
          (Nat.choose k (i.1 + 1) : ZMod p) * newtonBlockY k₀ α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)]
      rw [hzero, add_zero]
    rw [hunfilt, newton_scalar_identity hp hp3 hk₀ hk_lt α]
    have hrc_val : r.1 = c.1 := congrArg Fin.val hrc
    by_cases hkk₀ : k = k₀
    · have hj_idx : j = idx := Fin.ext (by dsimp [idx]; nlinarith)
      simp [hj_idx, hkk₀]
    · have hj_ne : j ≠ idx := fun heq ↦ by
        have hval : j.1 = k₀ * L + c.1 := congrArg Fin.val heq
        exact hkk₀ (Nat.eq_of_mul_eq_mul_left hL (by linarith))
      simp [hj_ne, hkk₀]
  · have hj_ne : j ≠ idx := fun heq ↦ hrc (Fin.ext (by
      dsimp [r]; rw [congrArg Fin.val heq, Nat.mul_add_mod', Nat.mod_eq_of_lt c.2]))
    simp [hrc, hj_ne]

/-- Fixing `Z = 0` and `Y = 0` while perturbing `X` by `Pi.single c α` isolates block `p - 1` at
position `(p - 1) * L + c` in `polyDiffLift p L`. -/
theorem polyDiffLift_fixed_step {p L : ℕ} (hp3 : 3 ≤ p) (hL : 0 < L)
    (c : Fin L) (α : ZMod p) :
    polyDiffLift p L 0 0 (Pi.single c α) =
      Pi.single ⟨(p - 1) * L + c.1, by
        calc (p - 1) * L + c.1 < ((p - 1) + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
          _ = p * L := by rw [Nat.sub_add_cancel (by omega)]⟩ α := by
  ext j; rw [polyDiffLift_apply]
  simp only [hL, ↓reduceDIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  let r : Fin L := ⟨j.1 % L, Nat.mod_lt _ hL⟩
  let k : ℕ := j.1 / L
  have hj_eq : L * k + r.1 = j.1 := Nat.div_add_mod j.1 L
  let idx : Fin (p * L) := ⟨(p - 1) * L + c.1, by
    calc (p - 1) * L + c.1 < ((p - 1) + 1) * L := by rw [Nat.succ_mul]; linarith [c.2]
      _ = p * L := by rw [Nat.sub_add_cancel (by omega)]⟩
  change (if k = p - 1 then (Pi.single c α : Fin L → ZMod p) r else 0) =
    (Pi.single idx α : Fin (p * L) → ZMod p) j
  by_cases hrc : r = c
  · rw [hrc, Pi.single_eq_same]
    have hrc_val : r.1 = c.1 := congrArg Fin.val hrc
    by_cases hk : k = p - 1
    · have hj_idx : j = idx := Fin.ext (by dsimp [idx]; nlinarith)
      simp [hk, hj_idx]
    · have hj_ne : j ≠ idx := fun heq ↦ by
        have hval : j.1 = (p - 1) * L + c.1 := congrArg Fin.val heq
        exact hk (Nat.eq_of_mul_eq_mul_left hL (by linarith))
      simp [hk, hj_ne]
  · have hj_ne : j ≠ idx := fun heq ↦ hrc (Fin.ext (by
      dsimp [r]; rw [congrArg Fin.val heq, Nat.mul_add_mod', Nat.mod_eq_of_lt c.2]))
    simp [hrc, hj_ne]

/-- Constant-shift normalization `normLastZ Z c = Z c - Z (L - 1)` fixing coordinate `L - 1` to
zero when `0 < L`. -/
def normLastZ {p L : ℕ} (Z : Fin L → ZMod p) : Fin L → ZMod p :=
  if hL : 0 < L then fun c ↦ Z c - Z ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ else 0

/-- Defining equation for `normLastZ`. -/
theorem normLastZ_def {p L : ℕ} (Z : Fin L → ZMod p) :
    normLastZ Z =
      if hL : 0 < L then fun c ↦ Z c - Z ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ else 0 := by rfl

/-- Coordinate evaluation of `normLastZ` when `0 < L`. -/
theorem normLastZ_apply_of_pos {p L : ℕ} (hL : 0 < L) (Z : Fin L → ZMod p) (c : Fin L) :
    normLastZ Z c = Z c - Z ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  simp [normLastZ_def, hL]

/-- Normalization of `0` vanishes. -/
@[simp]
theorem normLastZ_zero {p L : ℕ} : normLastZ (0 : Fin L → ZMod p) = 0 := by
  ext c; rw [normLastZ_def]; split_ifs <;> simp

/-- Normalization at the last coordinate `⟨L - 1, _⟩` is zero. -/
@[simp]
theorem normLastZ_last {p L : ℕ} (hL : 0 < L) (Z : Fin L → ZMod p) :
    normLastZ Z ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 := by
  simp [normLastZ_apply_of_pos hL]

/-- Additivity of `normLastZ`. -/
theorem normLastZ_add {p L : ℕ} (Z₁ Z₂ : Fin L → ZMod p) :
    normLastZ (Z₁ + Z₂) = normLastZ Z₁ + normLastZ Z₂ := by
  ext c; rw [normLastZ_def, Pi.add_apply, normLastZ_def, normLastZ_def]
  split_ifs <;> simp [Pi.add_apply]; ring

/-- Subtraction equivariance of `normLastZ`. -/
theorem normLastZ_sub {p L : ℕ} (Z₁ Z₂ : Fin L → ZMod p) :
    normLastZ (Z₁ - Z₂) = normLastZ Z₁ - normLastZ Z₂ := by
  ext c; rw [normLastZ_def, Pi.sub_apply, normLastZ_def, normLastZ_def]
  split_ifs <;> simp [Pi.sub_apply]; ring

/-- Scalar equivariance of `normLastZ`. -/
theorem normLastZ_smul {p L : ℕ} (a : ZMod p) (Z : Fin L → ZMod p) :
    normLastZ (fun c ↦ a * Z c) = fun c ↦ a * normLastZ Z c := by
  ext c; rw [normLastZ_def, normLastZ_def]; split_ifs <;> simp; ring

/-- If `Z ⟨L - 1, _⟩ = 0` then `normLastZ Z = Z`. -/
theorem normLastZ_eq_self_of_last_zero {p L : ℕ} (hL : 0 < L) {Z : Fin L → ZMod p}
    (hZ : Z ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0) : normLastZ Z = Z := by
  ext c; rw [normLastZ_apply_of_pos hL, hZ, sub_zero]

private lemma leftCyclicShift_mul_sdsExtend {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (W : Fin N → ZMod m) :
    ∀ q : ℕ, leftCyclicShift (m * N) (q * N) (sdsExtend m W) =
      fun j ↦ sdsExtend m W j + (q : ZMod m)
  | 0 => by ext j; rw [Nat.zero_mul, leftCyclicShift_zero, Nat.cast_zero, add_zero]
  | q + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, leftCyclicShift_add, leftCyclicShift_mul_sdsExtend hm hN W q]
    have h1 := leftCyclicShift_sdsExtend hm hN W
    ext j; rw [leftCyclicShift_apply]
    have hj := congrFun h1 j; rw [leftCyclicShift_apply] at hj
    simp only [hj, Nat.cast_add, Nat.cast_one]; ring

private lemma necklace_sdsExtend_add_const {p N : ℕ} [NeZero p] (hp : 0 < p) (hN : 0 < N)
    (W : Fin N → ZMod p) (b : ZMod p) :
    Necklace.mk (sdsExtend p (fun j ↦ W j + b)) = Necklace.mk (sdsExtend p W) := by
  have hext : sdsExtend p (fun j ↦ W j + b) = fun q ↦ sdsExtend p W q + b := by
    ext q; rw [sdsExtend_apply_of_pos hN, sdsExtend_apply_of_pos hN]; ring
  rw [hext]; conv_lhs => rw [← ZMod.natCast_zmod_val b]
  rw [← leftCyclicShift_mul_sdsExtend hp hN W b.val, necklace_mk_leftCyclicShift]

private lemma necklace_sdsPolyDiffLift_add_const {p L : ℕ} [NeZero p] (hp : 0 < p) (hL : 0 < L)
    (Z : Fin L → ZMod p) (Y : Fin (p - 2) → Fin L → ZMod p) (X : Fin L → ZMod p) (b : ZMod p) :
    Necklace.mk (sdsPolyDiffLift p L (fun c ↦ Z c + b) Y X) =
      Necklace.mk (sdsPolyDiffLift p L Z Y X) := by
  have hpoly : polyDiffLift p L (fun c ↦ Z c + b) Y X =
      fun j ↦ polyDiffLift p L Z Y X j + b := by
    ext j; rw [polyDiffLift_apply, polyDiffLift_apply]; simp only [hL, ↓reduceDIte]; ring
  rw [sdsPolyDiffLift_def, sdsPolyDiffLift_def, hpoly]
  exact necklace_sdsExtend_add_const hp (Nat.mul_pos hp hL) _ b

/-- Given pairwise necklace-inequivalent seed words `X : Fin r → Fin (p ^ (t - 1)) → ZMod p`
(`1 ≤ t`, `p` prime), two lifted self-dual sequences `sdsPolyDiffLift p (p ^ (t - 1)) Z₁ Y₁ (X i₁)`
and `sdsPolyDiffLift p (p ^ (t - 1)) Z₂ Y₂ (X i₂)` define the same necklace only if
`normLastZ Z₁ = normLastZ Z₂`, `Y₁ = Y₂`, and `i₁ = i₂`. -/
theorem eq_of_necklace_sdsPolyDiffLift_eq {p t r : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {X : Fin r → Fin (p ^ (t - 1)) → ZMod p}
    (hineq :
      Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X i)) ≠ Necklace.mk (sdsExtend p (X j))))
    {Z₁ Z₂ : Fin (p ^ (t - 1)) → ZMod p}
    {Y₁ Y₂ : Fin (p - 2) → Fin (p ^ (t - 1)) → ZMod p}
    {i₁ i₂ : Fin r}
    (hneck : Necklace.mk (sdsPolyDiffLift p (p ^ (t - 1)) Z₁ Y₁ (X i₁)) =
      Necklace.mk (sdsPolyDiffLift p (p ^ (t - 1)) Z₂ Y₂ (X i₂))) :
    normLastZ Z₁ = normLastZ Z₂ ∧ Y₁ = Y₂ ∧ i₁ = i₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let L := p ^ (t - 1)
  have hL : 0 < L := pow_pos hp.pos _
  have hi_eq : i₁ = i₂ := by
    by_contra hne; exact hineq hne (necklace_sdsExtend_eq_of_sdsPolyDiffLift p hL hneck)
  subst hi_eq
  let Z₁' : Fin L → ZMod p := fun c ↦ Z₁ c + (-Z₁ ⟨0, hL⟩)
  let Z₂' : Fin L → ZMod p := fun c ↦ Z₂ c + (-Z₂ ⟨0, hL⟩)
  have hneck' : Necklace.mk (sdsPolyDiffLift p L Z₁' Y₁ (X i₁)) =
      Necklace.mk (sdsPolyDiffLift p L Z₂' Y₂ (X i₁)) := by
    rw [necklace_sdsPolyDiffLift_add_const hp.pos hL, hneck,
      ← necklace_sdsPolyDiffLift_add_const hp.pos hL]
  obtain ⟨hZ_eq, hY_eq⟩ :=
    sdsPolyDiffLift_inj_of_eq_rep p ht (by simp [Z₁']) (by simp [Z₂']) hneck'
  refine ⟨?_, hY_eq, rfl⟩
  ext c
  rw [normLastZ_apply_of_pos hL, normLastZ_apply_of_pos hL]
  let clast : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  have hdiff : Z₁' c - Z₁' clast = Z₂' c - Z₂' clast := by rw [hZ_eq]
  change Z₁ c - Z₁ clast = Z₂ c - Z₂ clast
  calc Z₁ c - Z₁ clast
      = Z₁' c - Z₁' clast := by dsimp [Z₁']; abel
    _ = Z₂' c - Z₂' clast := hdiff
    _ = Z₂ c - Z₂ clast := by dsimp [Z₂']; abel

end NewtonAndNecklaceLemmas

/-! ### Naive Two-Way `Z`-Splice Return-Jump Counterexample -/

section NaiveZSpliceCounterexample

/-- Universal return-jump failure for the naive ternary 2-way `Z`-splice: for any block length `L`
and words `Z₁, Z₂, Y₁, Y₂, X₁, X₂ : Fin L → ZMod 3` satisfying `hammingDist Z₁ Z₂ = 1`,
`Y₂ - Y₁ = Z₁ - Z₂`, and `X₂ - X₁ = Y₁ - Y₂`, the forward transition `(Z₁, Y₁, X₁) → (Z₂, Y₂, X₂)`
has lifted Hamming distance `3`, whereas the return transition `(Z₂, Y₂, X₁) → (Z₁, Y₁, X₂)`
always has lifted Hamming distance `6` (`≠ 3`). -/
theorem hammingDist_naive_two_way_z_splice_return_eq_six {L : ℕ}
    {Z₁ Z₂ Y₁ Y₂ X₁ X₂ : Fin L → ZMod 3}
    (hZ : hammingDist Z₁ Z₂ = 1) (hY : Y₂ - Y₁ = Z₁ - Z₂) (hX : X₂ - X₁ = Y₁ - Y₂) :
    hammingDist (sdsPolyDiffLift 3 L Z₁ (fun _ ↦ Y₁) X₁)
        (sdsPolyDiffLift 3 L Z₂ (fun _ ↦ Y₂) X₂) = 3 ∧
      hammingDist (sdsPolyDiffLift 3 L Z₂ (fun _ ↦ Y₂) X₁)
        (sdsPolyDiffLift 3 L Z₁ (fun _ ↦ Y₁) X₂) = 6 := by
  have hZ' : (Finset.univ.filter (fun c : Fin L ↦ Z₁ c ≠ Z₂ c)).card = 1 := hZ
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hZ'
  have hL : 0 < L := Nat.zero_lt_of_lt c₀.2
  have hc_ne : Z₁ c₀ ≠ Z₂ c₀ :=
    (Finset.mem_filter.mp (by simp [hc₀] : c₀ ∈ Finset.univ.filter (fun c ↦ Z₁ c ≠ Z₂ c))).2
  obtain ⟨hdZ, hδ_ne⟩ := sub_eq_single_of_hammingDist_eq_one hZ hc_ne
  set δ : ZMod 3 := Z₂ c₀ - Z₁ c₀
  have hneg : ∀ α : ZMod 3, -(Pi.single c₀ α : Fin L → ZMod 3) = Pi.single c₀ (-α) := fun α ↦ by
    ext c; by_cases hc : c = c₀ <;> simp [hc]
  have hdY : Y₂ - Y₁ = Pi.single c₀ (-δ) := by
    rw [hY, show Z₁ - Z₂ = -(Z₂ - Z₁) by abel, hdZ, hneg]
  have hdX : X₂ - X₁ = Pi.single c₀ δ := by
    rw [hX, show Y₁ - Y₂ = -(Y₂ - Y₁) by abel, hdY, hneg, neg_neg]
  rw [sdsPolyDiffLift_def, sdsPolyDiffLift_def, sdsPolyDiffLift_def, sdsPolyDiffLift_def,
    hammingDist_sdsExtend (Nat.mul_pos (by decide) hL),
    hammingDist_sdsExtend (Nat.mul_pos (by decide) hL)]
  let j₀ : Fin (3 * L) := ⟨0 * L + c₀.1, by linarith [c₀.2]⟩
  let j₂ : Fin (3 * L) := ⟨(3 - 1) * L + c₀.1, by linarith [c₀.2]⟩
  have hfwd_sub :
      polyDiffLift 3 L Z₂ (fun _ ↦ Y₂) X₂ - polyDiffLift 3 L Z₁ (fun _ ↦ Y₁) X₁ =
        Pi.single j₀ δ := by
    rw [polyDiffLift_sub]
    have hz : Z₂ - Z₁ = Pi.single c₀ (newtonBlockZ 0 δ) := hdZ
    have hy : (fun _ : Fin (3 - 2) ↦ Y₂) - (fun _ ↦ Y₁) =
        fun s ↦ Pi.single c₀ (newtonBlockY 0 δ s) := by
      ext s c; fin_cases s; simp [newtonBlockY_def, congrFun hdY c]
    rw [hz, hy, hdX]
    exact polyDiffLift_newton_step Nat.prime_three le_rfl hL (by decide) c₀ δ
  constructor
  · rw [(hammingDist_eq_one_of_sub_eq_single hfwd_sub hδ_ne).1]
  · have hretY : Y₁ - Y₂ = Pi.single c₀ δ := by
      rw [show Y₁ - Y₂ = -(Y₂ - Y₁) by abel, hdY, hneg, neg_neg]
    have hret_sub :
        polyDiffLift 3 L Z₁ (fun _ ↦ Y₁) X₂ - polyDiffLift 3 L Z₂ (fun _ ↦ Y₂) X₁ =
          Pi.single j₀ (-δ) + Pi.single j₂ (2 * δ) := by
      rw [polyDiffLift_sub]
      have hz' : Z₁ - Z₂ = Pi.single c₀ (newtonBlockZ 0 (-δ)) := by
        rw [show Z₁ - Z₂ = -(Z₂ - Z₁) by abel, hdZ, hneg]; rfl
      have hy' : (fun _ : Fin (3 - 2) ↦ Y₁) - (fun _ ↦ Y₂) =
          fun s ↦ Pi.single c₀ (newtonBlockY 0 (-δ) s) := by
        ext s c; fin_cases s; simp [newtonBlockY_def, congrFun hretY c]
      have hx_split : X₂ - X₁ = Pi.single c₀ (-δ) - (-(Pi.single c₀ (2 * δ))) := by
        rw [hdX]; ext c
        by_cases hc : c = c₀
        · subst hc; simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same, sub_neg_eq_add]
          exact (by decide : ∀ x : ZMod 3, x = -x + 2 * x) δ
        · simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne hc, sub_neg_eq_add, add_zero]
      have hlin := polyDiffLift_sub (p := 3) (L := L) 0 (Z₁ - Z₂) 0
        ((fun _ ↦ Y₁) - (fun _ ↦ Y₂)) (-(Pi.single c₀ (2 * δ))) (Pi.single c₀ (-δ))
      simp only [sub_zero] at hlin
      rw [hx_split, ← hlin, hz', hy',
        polyDiffLift_newton_step Nat.prime_three le_rfl hL (by decide) c₀ (-δ),
        hneg (2 * δ), polyDiffLift_fixed_step le_rfl hL c₀ (-(2 * δ))]
      ext j
      change (Pi.single j₀ (-δ) : Fin (3 * L) → ZMod 3) j -
          (Pi.single j₂ (-(2 * δ)) : Fin (3 * L) → ZMod 3) j =
        (Pi.single j₀ (-δ) : Fin (3 * L) → ZMod 3) j +
          (Pi.single j₂ (2 * δ) : Fin (3 * L) → ZMod 3) j
      by_cases hj : j = j₂ <;> simp [hj]
    have hj_ne : j₀ ≠ j₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₀, j₂] at this; omega
    have h2δ_ne : (2 : ZMod 3) * δ ≠ 0 := mul_ne_zero (by decide) hδ_ne
    have hset : Finset.univ.filter (fun j : Fin (3 * L) ↦
        polyDiffLift 3 L Z₂ (fun _ ↦ Y₂) X₁ j ≠ polyDiffLift 3 L Z₁ (fun _ ↦ Y₁) X₂ j) =
        {j₀, j₂} := by
      ext j
      have hj := congrFun hret_sub j; rw [Pi.sub_apply] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [ne_comm, ← sub_ne_zero, hj, Pi.add_apply]
      by_cases h0 : j = j₀
      · subst h0; simp [hj_ne, hδ_ne]
      · by_cases h2 : j = j₂
        · subst h2; simp [hj_ne.symm, h2δ_ne]
        · simp [h0, h2]
    change 3 * (Finset.univ.filter _).card = 6
    rw [hset, Finset.card_pair hj_ne]

/-- Concrete length-`3` witness (`Z₁ = ![0, 1, 0]`, `Z₂ = ![0, 2, 0]`, `Y₁ = ![0, 0, 0]`,
`Y₂ = ![0, 2, 0]`, `X₁ = ![0, 0, 0]`, `X₂ = ![0, 1, 0]`) where the naive 2-way `Z`-splice
equations hold and the forward jump has Hamming distance `3`, yet the return jump
`(Z₂, Y₂, X₁) → (Z₁, Y₁, X₂)` has Hamming distance `6` (`≠ 3`). -/
theorem naive_two_way_z_splice_counterexample :
    ∃ Z₁ Z₂ Y₁ Y₂ X₁ X₂ : Fin 3 → ZMod 3,
      Z₁ 0 = 0 ∧ Z₂ 0 = 0 ∧
      hammingDist Z₁ Z₂ = 1 ∧
      Y₂ - Y₁ = Z₁ - Z₂ ∧ hammingDist Y₁ Y₂ = 1 ∧
      X₂ - X₁ = Y₁ - Y₂ ∧ hammingDist X₁ X₂ = 1 ∧
      hammingDist (sdsPolyDiffLift 3 3 Z₁ (fun _ ↦ Y₁) X₁)
        (sdsPolyDiffLift 3 3 Z₂ (fun _ ↦ Y₂) X₂) = 3 ∧
      hammingDist (sdsPolyDiffLift 3 3 Z₂ (fun _ ↦ Y₂) X₁)
        (sdsPolyDiffLift 3 3 Z₁ (fun _ ↦ Y₁) X₂) = 6 := by
  let Z₁ : Fin 3 → ZMod 3 := ![0, 1, 0]
  let Z₂ : Fin 3 → ZMod 3 := ![0, 2, 0]
  let Y₁ : Fin 3 → ZMod 3 := ![0, 0, 0]
  let Y₂ : Fin 3 → ZMod 3 := ![0, 2, 0]
  let X₁ : Fin 3 → ZMod 3 := ![0, 0, 0]
  let X₂ : Fin 3 → ZMod 3 := ![0, 1, 0]
  have hZ : hammingDist Z₁ Z₂ = 1 := by decide
  have hY : Y₂ - Y₁ = Z₁ - Z₂ := by ext i; fin_cases i <;> decide
  have hX : X₂ - X₁ = Y₁ - Y₂ := by ext i; fin_cases i <;> decide
  obtain ⟨hfwd, hret⟩ := hammingDist_naive_two_way_z_splice_return_eq_six hZ hY hX
  exact ⟨Z₁, Z₂, Y₁, Y₂, X₁, X₂, rfl, rfl, hZ, hY, by decide, hX, by decide, hfwd, hret⟩

end NaiveZSpliceCounterexample

end Papers.arxiv_2607_13588
