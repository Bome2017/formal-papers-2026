module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Elementary Symmetric Polynomial Bounds for Constant-Gadget Lifting

Formalization of Section 4.4 (`sec:polynomial-analysis`, `lifting.tex:328-588`), including
Maclaurin's inequality for nonnegative real tuples, Claim 4.3 (`claim:coefficient-ratio`),
Lemma 4.2 (`lemma:elementary-polynomial-bound`), and the block-counting Jensen argument showing
`∑ Pᵢ < 0 → L ≥ n² / 5000` from Chirag Pabbaraju,
*Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main definitions

* `esymmFin`: the `k`-th elementary symmetric polynomial `e_k(y₁, …, y_n)`.
* `mixedVec`: the `n`-tuple `(t₁, …, t_ℓ, 1, …, 1)`.
* `polyF`, `coeffC`: the generating polynomial `(1 + z)^s (1 - (3/5) z)^r` and its coefficients.

## Main results

* `esymmFin_le_choose_mul_mean_pow`: Maclaurin's inequality
  `e_k(y₁, …, y_n) ≤ C(n, k) * ((∑ y_i) / n)^k` for `y_i ≥ 0`.
* `claim_coefficient_ratio` (`claim:coefficient-ratio`): `C_j^(r) ≥ (4/5) C_{j-1}^(r) > 0`.
* `lemma_elementary_polynomial_bound_a` & `lemma_elementary_polynomial_bound_b`
  (`lemma:elementary-polynomial-bound`): `|P| ≤ (0.88)^ℓ` and `P ≥ (0.12)^ℓ > 0`.
* `sum_blocks_neg_imp_large_L`: `∑ Pᵢ < 0 → n² ≤ 5000 * ∑ ℓᵢ`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2608_02533

/-! ### Elementary symmetric polynomials and Maclaurin's inequality -/

section ElementarySymmetric

/-- The `k`-th elementary symmetric polynomial `e_k(y₁, …, y_n)` on `y : Fin n → ℝ`. -/
@[expose] def esymmFin {n : ℕ} (k : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i

@[simp] theorem esymmFin_zero {n : ℕ} (y : Fin n → ℝ) : esymmFin 0 y = 1 := by
  simp [esymmFin]

theorem esymmFin_one {n : ℕ} (y : Fin n → ℝ) : esymmFin 1 y = ∑ i : Fin n, y i := by
  simp [esymmFin, Finset.powersetCard_one]

theorem esymmFin_const {n : ℕ} (k : ℕ) (c : ℝ) :
    esymmFin k (fun _ : Fin n => c) = (n.choose k : ℝ) * c ^ k := by
  simp only [esymmFin]
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ _i ∈ S, c
      = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, c ^ k := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    _ = (n.choose k : ℝ) * c ^ k := by
        simp [Finset.card_powersetCard]

theorem esymmFin_smul {n : ℕ} (k : ℕ) (c : ℝ) (y : Fin n → ℝ) :
    esymmFin k (fun i => c * y i) = c ^ k * esymmFin k y := by
  simp only [esymmFin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

theorem esymmFin_comp_equiv {n : ℕ} (k : ℕ) (e : Fin n ≃ Fin n) (y : Fin n → ℝ) :
    esymmFin k (y ∘ e) = esymmFin k y := by
  simp only [esymmFin]
  refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
  · intro S₁ _ S₂ _ h
    ext x
    have := Finset.ext_iff.mp h (e x)
    simpa [Finset.mem_map] using this
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map, hT.2]⟩, ?_⟩
    ext x
    simp
  · intro S _
    rw [Finset.prod_map]
    rfl

theorem abs_esymmFin_le {n : ℕ} (k : ℕ) (y : Fin n → ℝ) :
    |esymmFin k y| ≤ esymmFin k (fun i => |y i|) := by
  simp only [esymmFin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [Finset.abs_prod]

theorem esymmFin_mono_nonneg {n : ℕ} (k : ℕ) {y z : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hyz : ∀ i, y i ≤ z i) :
    esymmFin k y ≤ esymmFin k z := by
  simp only [esymmFin]
  refine Finset.sum_le_sum fun S _ => ?_
  exact Finset.prod_le_prod₀ (fun i _ => hy i) (fun i _ => hyz i)

theorem esymmFin_nonneg {n : ℕ} (k : ℕ) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    0 ≤ esymmFin k y :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hy i

/-- Generating function identity: `e_k(y)` is the coefficient of `X^k` in
`∏ i, (1 + C (y i) * X)`. -/
theorem esymmFin_eq_coeff_prod {n : ℕ} (k : ℕ) (y : Fin n → ℝ) :
    esymmFin k y = (∏ i : Fin n, (1 + Polynomial.C (y i) * Polynomial.X)).coeff k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [esymmFin]
    | succ k =>
      have hemp : ((Finset.univ : Finset (Fin 0)).powersetCard (k + 1)) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp
      rw [esymmFin, hemp, Finset.sum_empty, Finset.univ_eq_empty, Finset.prod_empty,
        Polynomial.coeff_one]
      simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have hmul : ((1 + Polynomial.C (y 0) * Polynomial.X) *
        ∏ i : Fin n, (1 + Polynomial.C (y i.succ) * Polynomial.X)).coeff k =
        (∏ i : Fin n, (1 + Polynomial.C (y i.succ) * Polynomial.X)).coeff k +
          if hk : k = 0 then 0 else
            y 0 * (∏ i : Fin n, (1 + Polynomial.C (y i.succ) * Polynomial.X)).coeff (k - 1) := by
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    rw [hmul]
    -- Partition `powersetCard k` of `Fin (n + 1)` into sets with and without `0`.
    let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard k
    let P0 := P.filter fun S => (0 : Fin (n + 1)) ∉ S
    let P1 := P.filter fun S => (0 : Fin (n + 1)) ∈ S
    have hpart : esymmFin k y = (∑ S ∈ P0, ∏ i ∈ S, y i) + ∑ S ∈ P1, ∏ i ∈ S, y i := by
      rw [esymmFin, ← Finset.sum_filter_add_sum_filter_not P (fun S => (0 : Fin (n + 1)) ∈ S),
        add_comm]
    rw [hpart]
    have hP0 : ∑ S ∈ P0, ∏ i ∈ S, y i = esymmFin k (fun i : Fin n => y i.succ) := by
      rw [esymmFin]
      symm
      refine Finset.sum_bij (fun S _ => S.map (Fin.succEmb n)) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]⟩,
          ?_⟩
        simp [Finset.mem_map]
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective (Fin.succEmb n) h
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ T
        have hmap : S.map (Fin.succEmb n) = T := by
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp [Finset.mem_map, hT.2]
          · simp [Finset.mem_map, S]
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
        have := congrArg Finset.card hmap
        rw [Finset.card_map, hT.1.2] at this
        exact this
      · intro S _
        rw [Finset.prod_map]
        rfl
    rw [hP0, ih k (fun i => y i.succ)]
    congr 1
    cases k with
    | zero =>
      simp only [↓reduceDIte]
      have hemp : P1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hS.1.2
        rw [hS0] at hS
        exact Finset.notMem_empty _ hS.2
      simp [hemp]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [← ih k (fun i => y i.succ), esymmFin, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun S _ => insert (0 : Fin (n + 1)) (S.map (Fin.succEmb n)))
        ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Finset.mem_map]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map,
          (Finset.mem_powersetCard.mp hS).2]
      · intro S₁ _ S₂ _ h
        have h01 : (0 : Fin (n + 1)) ∉ S₁.map (Fin.succEmb n) := by simp [Finset.mem_map]
        have h02 : (0 : Fin (n + 1)) ∉ S₂.map (Fin.succEmb n) := by simp [Finset.mem_map]
        have herase := congrArg (fun A => A.erase (0 : Fin (n + 1))) h
        rw [Finset.erase_insert h01, Finset.erase_insert h02] at herase
        exact Finset.map_injective (Fin.succEmb n) herase
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ T
        have hmap : insert (0 : Fin (n + 1)) (S.map (Fin.succEmb n)) = T := by
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp [hT.2]
          · simp [Finset.mem_map, S]
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
        have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Finset.mem_map]
        have := congrArg Finset.card hmap
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hT.1.2] at this
        omega
      · intro S _
        have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Finset.mem_map]
        rw [Finset.prod_insert h0not, Finset.prod_map]
        rfl

/-- Affine-linearity of `esymmFin k` in a single coordinate `j`: changing coordinate `j` from `b`
to `a` changes `esymmFin k` by `(a - b)` times the `(k - 1)`-th elementary symmetric polynomial of
the remaining `n - 1` coordinates. -/
theorem esymmFin_update_sub {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (y : Fin n → ℝ) (j : Fin n) (a b : ℝ) :
    esymmFin k (Function.update y j a) - esymmFin k (Function.update y j b) =
      (a - b) * ∑ S ∈ (Finset.univ.erase j).powersetCard (k - 1), ∏ i ∈ S, y i := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  rw [esymmFin, esymmFin, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not P (fun S => j ∈ S)]
  have hnot : ∑ S ∈ P.filter (fun S => j ∉ S),
      ((∏ i ∈ S, Function.update y j a i) - ∏ i ∈ S, Function.update y j b i) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hjS : j ∉ S := (Finset.mem_filter.mp hS).2
    have h1 : ∏ i ∈ S, Function.update y j a i = ∏ i ∈ S, y i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact hjS hi) a y
    have h2 : ∏ i ∈ S, Function.update y j b i = ∏ i ∈ S, y i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact hjS hi) b y
    rw [h1, h2, sub_self]
  rw [hnot, add_zero, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun S _ => insert j S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjS, hS.2]; omega⟩,
      Finset.mem_insert_self j S⟩
  · intro S₁ hS₁ S₂ hS₂ h
    have hj₁ : j ∉ S₁ := fun hm =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 hm)).1 rfl
    have hj₂ : j ∉ S₂ := fun hm =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 hm)).1 rfl
    have := congrArg (fun A => A.erase j) h
    rwa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] at this
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.erase j, Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase j (Finset.subset_univ T),
        by rw [Finset.card_erase_of_mem hT.2, hT.1.2]⟩, Finset.insert_erase hT.2⟩
  · intro S hS
    have hjS : j ∉ S := fun hm =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hm)).1 rfl
    rw [Finset.prod_insert hjS, Finset.prod_insert hjS, Function.update_self, Function.update_self]
    have h1 : ∏ i ∈ S, Function.update y j a i = ∏ i ∈ S, y i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact hjS hi) a y
    have h2 : ∏ i ∈ S, Function.update y j b i = ∏ i ∈ S, y i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact hjS hi) b y
    rw [h1, h2]
    ring

/-- Averaging two coordinates `i ≠ j` in `y` increases `esymmFin k y` by
`((y i - y j)² / 4) * e_{k-2}(y_{\setminus {i, j}})`. -/
private theorem esymmFin_avg_two_sub {n k : ℕ} (hk : 2 ≤ k) (y : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    let m := (y i + y j) / 2
    esymmFin k (Function.update (Function.update y i m) j m) - esymmFin k y =
      (y i - y j) ^ 2 / 4 *
        ∑ S ∈ ((Finset.univ.erase i).erase j).powersetCard (k - 2), ∏ u ∈ S, y u := by
  intro m
  set y' := Function.update (Function.update y i m) j m
  have hy'i : y' i = m := by
    simp [y', Function.update_of_ne hij]
  have hy'j : y' j = m := by
    simp [y']
  have hy'_other : ∀ u, u ≠ i → u ≠ j → y' u = y u := fun u hui huj => by
    simp [y', Function.update_of_ne huj, Function.update_of_ne hui]
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  -- Split `P` into 4 parts by membership of `i` and `j`.
  let P00 := P.filter fun S => i ∉ S ∧ j ∉ S
  let P10 := P.filter fun S => i ∈ S ∧ j ∉ S
  let P01 := P.filter fun S => i ∉ S ∧ j ∈ S
  let P11 := P.filter fun S => i ∈ S ∧ j ∈ S
  have hsplit : ∀ f : Finset (Fin n) → ℝ,
      ∑ S ∈ P, f S = (∑ S ∈ P00, f S) + (∑ S ∈ P10, f S) + (∑ S ∈ P01, f S) + ∑ S ∈ P11, f S := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun S => i ∈ S) f).symm
    have h2 :=
      (Finset.sum_filter_add_sum_filter_not (P.filter fun S => i ∈ S) (fun S => j ∈ S) f).symm
    have h3 :=
      (Finset.sum_filter_add_sum_filter_not (P.filter fun S => i ∉ S) (fun S => j ∈ S) f).symm
    simp only [Finset.filter_filter] at h2 h3
    rw [h1, h2, h3]
    have hP00 : P.filter (fun S => i ∉ S ∧ j ∉ S) = P00 := rfl
    have hP10 : P.filter (fun S => i ∈ S ∧ j ∉ S) = P10 := rfl
    have hP01 : P.filter (fun S => i ∉ S ∧ j ∈ S) = P01 := rfl
    have hP11 : P.filter (fun S => i ∈ S ∧ j ∈ S) = P11 := rfl
    linarith
  rw [esymmFin, esymmFin, ← Finset.sum_sub_distrib, hsplit]
  have h00 : ∑ S ∈ P00, ((∏ u ∈ S, y' u) - ∏ u ∈ S, y u) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have ⟨hiS, hjS⟩ := (Finset.mem_filter.mp hS).2
    have heq : ∏ u ∈ S, y' u = ∏ u ∈ S, y u :=
      Finset.prod_congr rfl fun u hu => hy'_other u (fun h => hiS (h ▸ hu)) (fun h => hjS (h ▸ hu))
    rw [heq, sub_self]
  -- Pair `P10` and `P01` via swapping `i` and `j`: `(m + m) = y i + y j`, so their sum cancels!
  have h10_01 : (∑ S ∈ P10, ((∏ u ∈ S, y' u) - ∏ u ∈ S, y u)) +
      ∑ S ∈ P01, ((∏ u ∈ S, y' u) - ∏ u ∈ S, y u) = 0 := by
    have hbij : ∑ S ∈ P01, ((∏ u ∈ S, y' u) - ∏ u ∈ S, y u) =
        ∑ S ∈ P10, ((∏ u ∈ insert j (S.erase i), y' u) - ∏ u ∈ insert j (S.erase i), y u) := by
      symm
      refine Finset.sum_bij (fun S _ => insert j (S.erase i)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        have hjnot : j ∉ S.erase i := fun h => hS.2.2 (Finset.mem_of_mem_erase h)
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, Finset.mem_insert_self _ _⟩
        · rw [Finset.card_insert_of_notMem hjnot, Finset.card_erase_of_mem hS.2.1, hS.1.2]
          omega
        · simp [hij]
      · intro S₁ hS₁ S₂ hS₂ h
        have hi₁ := (Finset.mem_filter.mp hS₁).2.1
        have hj₁ := (Finset.mem_filter.mp hS₁).2.2
        have hi₂ := (Finset.mem_filter.mp hS₂).2.1
        have hj₂ := (Finset.mem_filter.mp hS₂).2.2
        have hjnot₁ : j ∉ S₁.erase i := fun hm => hj₁ (Finset.mem_of_mem_erase hm)
        have hjnot₂ : j ∉ S₂.erase i := fun hm => hj₂ (Finset.mem_of_mem_erase hm)
        have her := congrArg (fun A => A.erase j) h
        rw [Finset.erase_insert hjnot₁, Finset.erase_insert hjnot₂] at her
        have hins := congrArg (fun A => insert i A) her
        rwa [Finset.insert_erase hi₁, Finset.insert_erase hi₂] at hins
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        have hinot : i ∉ T.erase j := fun h => hT.2.1 (Finset.mem_of_mem_erase h)
        refine ⟨insert i (T.erase j), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
          · rw [Finset.card_insert_of_notMem hinot, Finset.card_erase_of_mem hT.2.2, hT.1.2]
            omega
          · simp [Ne.symm hij]
        · rw [Finset.erase_insert hinot, Finset.insert_erase hT.2.2]
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS => ?_
    have ⟨hiS, hjS⟩ := (Finset.mem_filter.mp hS).2
    have hjnot : j ∉ S.erase i := fun hm => hjS (Finset.mem_of_mem_erase hm)
    have hprod_rest : ∏ u ∈ S.erase i, y' u = ∏ u ∈ S.erase i, y u :=
      Finset.prod_congr rfl fun u hu =>
        hy'_other u (Finset.mem_erase.mp hu).1 (fun h => hjS (h ▸ Finset.mem_of_mem_erase hu))
    have hA : ∏ u ∈ S, y' u = m * ∏ u ∈ S.erase i, y u := by
      rw [← Finset.mul_prod_erase S y' hiS, hy'i, hprod_rest]
    have hB : ∏ u ∈ S, y u = y i * ∏ u ∈ S.erase i, y u := by
      rw [← Finset.mul_prod_erase S y hiS]
    have hC : ∏ u ∈ insert j (S.erase i), y' u = m * ∏ u ∈ S.erase i, y u := by
      rw [Finset.prod_insert hjnot, hy'j, hprod_rest]
    have hD : ∏ u ∈ insert j (S.erase i), y u = y j * ∏ u ∈ S.erase i, y u := by
      rw [Finset.prod_insert hjnot]
    rw [hA, hB, hC, hD]
    simp only [m]
    ring
  rw [h00, zero_add, h10_01, zero_add, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun S _ => insert i (insert j S)) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hjS : j ∉ S := fun hm => (Finset.mem_erase.mp (hS.1 hm)).1 rfl
    have hiS : i ∉ S := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hS.1 hm))).1 rfl
    have hiSj : i ∉ insert j S := fun hm => by
      rcases Finset.mem_insert.mp hm with rfl | h
      · exact hij rfl
      · exact hiS h
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_insert_of_notMem hiSj, Finset.card_insert_of_notMem hjS, hS.2]
    omega
  · intro S₁ hS₁ S₂ hS₂ h
    have hj₁ : j ∉ S₁ := fun hm =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 hm)).1 rfl
    have hi₁ : i ∉ S₁ := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hS₁).1 hm))).1 rfl
    have hj₂ : j ∉ S₂ := fun hm =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 hm)).1 rfl
    have hi₂ : i ∉ S₂ := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hS₂).1 hm))).1 rfl
    have hi₁' : i ∉ insert j S₁ := by simp [hij, hi₁]
    have hi₂' : i ∉ insert j S₂ := by simp [hij, hi₂]
    have h1 := congrArg (fun A => (A.erase i).erase j) h
    rwa [Finset.erase_insert hi₁', Finset.erase_insert hj₁,
      Finset.erase_insert hi₂', Finset.erase_insert hj₂] at h1
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hjTi : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hT.2.2⟩
    refine ⟨(T.erase i).erase j, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1,
          Finset.mem_univ u⟩⟩
    · rw [Finset.card_erase_of_mem hjTi, Finset.card_erase_of_mem hT.2.1, hT.1.2]
      omega
    · rw [Finset.insert_erase hjTi, Finset.insert_erase hT.2.1]
  · intro S hS
    have hjS : j ∉ S := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hm)).1 rfl
    have hiS : i ∉ S := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hS).1 hm))).1 rfl
    have hiSj : i ∉ insert j S := by simp [hij, hiS]
    have hrest : ∏ u ∈ S, y' u = ∏ u ∈ S, y u :=
      Finset.prod_congr rfl fun u hu =>
        hy'_other u (fun h => hiS (h ▸ hu)) (fun h => hjS (h ▸ hu))
    rw [Finset.prod_insert hiSj, Finset.prod_insert hjS, hy'i, hy'j, hrest,
      Finset.prod_insert hiSj, Finset.prod_insert hjS]
    simp only [m]
    ring

/-- **Maclaurin's inequality**: for `n ≥ 1`, any `y : Fin n → ℝ` with `y i ≥ 0`, and any `k : ℕ`,
`e_k(y) ≤ C(n, k) * ((∑ i, y i) / n)^k`. -/
theorem esymmFin_le_choose_mul_mean_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    esymmFin k y ≤ (n.choose k : ℝ) * ((∑ i : Fin n, y i) / n) ^ k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [esymmFin_one, Nat.choose_one_right, pow_one, mul_div_cancel₀ _ hn_pos.ne']
  · set S := ∑ i : Fin n, y i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hy i
    let K : Set (Fin n → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i : Fin n, z i = S}
    have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc 0 S := by
      intro z ⟨hz0, hzS⟩ i _
      exact ⟨hz0 i, hzS ▸ Finset.single_le_sum (fun j _ => hz0 j) (Finset.mem_univ i)⟩
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {z : Fin n → ℝ | ∀ i, 0 ≤ z i} := by
        have : {z : Fin n → ℝ | ∀ i, 0 ≤ z i} = ⋂ i : Fin n, {z : Fin n → ℝ | 0 ≤ z i} := by
          ext z; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {z : Fin n → ℝ | ∑ i : Fin n, z i = S} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := ⟨y, hy, rfl⟩
    have hcont_e : Continuous (esymmFin k : (Fin n → ℝ) → ℝ) := by
      unfold esymmFin
      fun_prop
    obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_e.continuousOn
    set M := esymmFin k z₀
    let K' : Set (Fin n → ℝ) := {z ∈ K | esymmFin k z = M}
    have hK'_compact : IsCompact K' :=
      hK_compact.of_isClosed_subset (hK_closed.inter (isClosed_eq hcont_e continuous_const))
        fun _ hz => hz.1
    have hK'_ne : K'.Nonempty := ⟨z₀, hz₀K, rfl⟩
    have hcont_sq : Continuous (fun z : Fin n → ℝ => ∑ i : Fin n, (z i) ^ 2) := by
      fun_prop
    obtain ⟨z, ⟨hzK, hzM⟩, hzmin⟩ := hK'_compact.exists_isMinOn hK'_ne hcont_sq.continuousOn
    -- All coordinates of `z` must be equal!
    have hconst : ∀ i j : Fin n, z i = z j := by
      intro i j
      by_contra hij_val
      have hij : i ≠ j := fun h => hij_val (h ▸ rfl)
      let m := (z i + z j) / 2
      let z' := Function.update (Function.update z i m) j m
      have hz'i : z' i = m := by simp [z', Function.update_of_ne hij]
      have hz'j : z' j = m := by simp [z']
      have hz'_other : ∀ u, u ≠ i → u ≠ j → z' u = z u := fun u hui huj => by
        simp [z', Function.update_of_ne huj, Function.update_of_ne hui]
      have hz'K : z' ∈ K := by
        refine ⟨fun u => ?_, ?_⟩
        · by_cases hui : u = i
          · subst hui; rw [hz'i]; simp only [m]; linarith [hzK.1 u, hzK.1 j]
          · by_cases huj : u = j
            · subst huj; rw [hz'j]; simp only [m]; linarith [hzK.1 i, hzK.1 u]
            · rw [hz'_other u hui huj]; exact hzK.1 u
        · have hsum_diff : (∑ u : Fin n, z' u) - ∑ u : Fin n, z u = 0 := by
            rw [← Finset.sum_sub_distrib,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
            have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, (z' u - z u) = 0 :=
              Finset.sum_eq_zero fun u hu => by
                have huj := (Finset.mem_erase.mp hu).1
                have hui := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
                rw [hz'_other u hui huj, sub_self]
            rw [hrest, add_zero, hz'i, hz'j]
            simp only [m]
            ring
          linarith [hzK.2]
      have hge : esymmFin k z ≤ esymmFin k z' := by
        have hdiff := esymmFin_avg_two_sub hk2 z hij
        have hnn : 0 ≤ (z i - z j) ^ 2 / 4 *
            ∑ T ∈ ((Finset.univ.erase i).erase j).powersetCard (k - 2), ∏ u ∈ T, z u :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun u _ => hzK.1 u)
        linarith
      have hle : esymmFin k z' ≤ M := hz₀max hz'K
      have hz'K' : z' ∈ K' := ⟨hz'K, le_antisymm hle (hzM ▸ hge)⟩
      have hsq_le : (∑ u : Fin n, (z u) ^ 2) ≤ ∑ u : Fin n, (z' u) ^ 2 := hzmin hz'K'
      have hsq_diff : (∑ u : Fin n, (z u) ^ 2) - ∑ u : Fin n, (z' u) ^ 2 =
          (z i - z j) ^ 2 / 2 := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, ((z u) ^ 2 - (z' u) ^ 2) = 0 :=
          Finset.sum_eq_zero fun u hu => by
            have huj := (Finset.mem_erase.mp hu).1
            have hui := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
            rw [hz'_other u hui huj, sub_self]
        rw [hrest, add_zero, hz'i, hz'j]
        simp only [m]
        ring
      have hpos : 0 < (z i - z j) ^ 2 / 2 := by
        have hne : z i - z j ≠ 0 := sub_ne_zero.mpr hij_val
        positivity
      linarith
    have hz_eq : z = fun _ => S / n := by
      funext i
      have hsum : ∑ j : Fin n, z j = n * z i := by
        calc ∑ j : Fin n, z j = ∑ _j : Fin n, z i := Finset.sum_congr rfl fun j _ => hconst j i
          _ = n * z i := by simp
      rw [hzK.2] at hsum
      field_simp [hn_pos.ne'] at hsum ⊢
      linarith
    calc esymmFin k y
        ≤ M := hz₀max ⟨hy, rfl⟩
      _ = esymmFin k z := hzM.symm
      _ = (n.choose k : ℝ) * (S / n) ^ k := by rw [hz_eq, esymmFin_const]

end ElementarySymmetric

/-! ### Polynomial `F_r(z) = (1 + z)^s (1 - (3/5) z)^r` and Claim 4.3 -/

section ClaimCoefficientRatio

/-- The auxiliary polynomial `F_r(z) = (1 + z)^s (1 - (3/5) z)^r` from `lifting.tex:400`. -/
noncomputable def polyF (s r : ℕ) : Polynomial ℝ :=
  (1 + Polynomial.X) ^ s * (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) ^ r

/-- The `j`-th coefficient `C_j^(r)` of `F_r(z)`. -/
noncomputable def coeffC (s r j : ℕ) : ℝ :=
  (polyF s r).coeff j

@[simp] theorem coeffC_zero (s r : ℕ) : coeffC s r 0 = 1 := by
  simp [coeffC, polyF, Polynomial.coeff_zero_eq_eval_zero]

theorem coeffC_zero_r (s j : ℕ) : coeffC s 0 j = (s.choose j : ℝ) := by
  simp only [coeffC, polyF, pow_zero, mul_one]
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

theorem coeffC_one (s r : ℕ) : coeffC s r 1 = (s : ℝ) - (r : ℝ) * (3 / 5 : ℝ) := by
  have h1 : ((1 + Polynomial.X : Polynomial ℝ) ^ s).coeff 0 = 1 := by
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have h2 : ((1 + Polynomial.X : Polynomial ℝ) ^ s).coeff 1 = (s : ℝ) := by
    rw [add_comm, Polynomial.coeff_X_add_one_pow, Nat.choose_one_right]
  have h3 : ((1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) ^ r).coeff 0 = 1 := by
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have h4 : ∀ m : ℕ, ((1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) ^ m).coeff 1 =
      -(m : ℝ) * (3 / 5 : ℝ) := by
    intro m
    induction m with
    | zero => simp [Polynomial.coeff_one]
    | succ m ih =>
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih,
        mul_comm ((1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) ^ m), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have h0 : ((1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) ^ m).coeff 0 = 1 := by
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0, Nat.cast_succ]
      ring
  rw [coeffC, polyF, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1, h2, h3, h4 r]
  ring

/-- Formal differential identity `(1 + z)(1 - θ z) F'_r(z) = (s - r θ - θ(s + r) z) F_r(z)`
(`lifting.tex:434`). -/
private theorem polyF_deriv_identity (s r : ℕ) :
    (1 + Polynomial.X) * (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) *
        Polynomial.derivative (polyF s r) =
      (Polynomial.C ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ)) -
        Polynomial.C ((3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ))) * Polynomial.X) * polyF s r := by
  let A : Polynomial ℝ := 1 + Polynomial.X
  let B : Polynomial ℝ := 1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X
  have hA' : Polynomial.derivative A = 1 := by simp [A]
  have hB' : Polynomial.derivative B = -Polynomial.C (3 / 5 : ℝ) := by simp [B]
  have hA_pow : A * Polynomial.derivative (A ^ s) = Polynomial.C (s : ℝ) * A ^ s := by
    cases s with
    | zero => simp
    | succ s =>
      rw [Polynomial.derivative_pow, hA', mul_one, Nat.add_sub_cancel, Nat.cast_succ]
      simp only [Polynomial.C_add, Polynomial.C_1]
      ring
  have hB_pow : B * Polynomial.derivative (B ^ r) =
      -Polynomial.C (3 / 5 : ℝ) * Polynomial.C (r : ℝ) * B ^ r := by
    cases r with
    | zero => simp
    | succ r =>
      rw [Polynomial.derivative_pow, hB', Nat.add_sub_cancel, Nat.cast_succ]
      simp only [Polynomial.C_add, Polynomial.C_1]
      ring
  change A * B * Polynomial.derivative (A ^ s * B ^ r) = _
  rw [Polynomial.derivative_mul]
  calc A * B * (Polynomial.derivative (A ^ s) * B ^ r + A ^ s * Polynomial.derivative (B ^ r))
      = B * (A * Polynomial.derivative (A ^ s)) * B ^ r +
          A * (B * Polynomial.derivative (B ^ r)) * A ^ s := by ring
    _ = B * (Polynomial.C (s : ℝ) * A ^ s) * B ^ r +
          A * (-Polynomial.C (3 / 5 : ℝ) * Polynomial.C (r : ℝ) * B ^ r) * A ^ s := by
        rw [hA_pow, hB_pow]
    _ = (Polynomial.C ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ)) -
          Polynomial.C ((3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ))) * Polynomial.X) * (A ^ s * B ^ r) := by
        simp only [A, B, map_sub, map_mul, map_add]
        ring

/-- Three-term recurrence for `C_j^(r)` from `polyF_deriv_identity` (`lifting.tex:446`). -/
private theorem coeffC_recurrence (s r j : ℕ) (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) * coeffC s r (j + 1) =
      ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ) - (2 / 5 : ℝ) * (j : ℝ)) * coeffC s r j -
        (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ) - (j : ℝ) + 1) * coeffC s r (j - 1) := by
  have hid := congrArg (fun p => p.coeff j) (polyF_deriv_identity s r)
  have hquad : (1 + Polynomial.X) * (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) =
      1 + Polynomial.C (2 / 5 : ℝ) * Polynomial.X -
        Polynomial.C (3 / 5 : ℝ) * Polynomial.X ^ 2 := by
    have h25 : (1 : Polynomial ℝ) - Polynomial.C (3 / 5 : ℝ) = Polynomial.C (2 / 5 : ℝ) := by
      rw [← map_one Polynomial.C, ← map_sub]; norm_num
    calc (1 + Polynomial.X) * (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X)
        = 1 + (1 - Polynomial.C (3 / 5 : ℝ)) * Polynomial.X -
            Polynomial.C (3 / 5 : ℝ) * Polynomial.X ^ 2 := by ring
      _ = 1 + Polynomial.C (2 / 5 : ℝ) * Polynomial.X -
            Polynomial.C (3 / 5 : ℝ) * Polynomial.X ^ 2 := by rw [h25]
  rw [hquad] at hid
  set F := polyF s r
  set F' := Polynomial.derivative F
  have hlhs : ((1 + Polynomial.C (2 / 5 : ℝ) * Polynomial.X -
      Polynomial.C (3 / 5 : ℝ) * Polynomial.X ^ 2) * F').coeff j =
      ((j + 1 : ℕ) : ℝ) * coeffC s r (j + 1) +
        (2 / 5 : ℝ) * (j : ℝ) * coeffC s r j -
        (3 / 5 : ℝ) * ((j - 1 : ℕ) : ℝ) * coeffC s r (j - 1) := by
    rw [sub_mul, add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hX : (Polynomial.X * F').coeff j = F'.coeff (j - 1) := by
      cases j with
      | zero => omega
      | succ m => simp [Polynomial.coeff_X_mul]
    have hX2 : (Polynomial.X ^ 2 * F').coeff j =
        if 2 ≤ j then F'.coeff (j - 2) else 0 := by
      rw [sq, mul_assoc]
      cases j with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [Polynomial.coeff_X_mul]
        | succ m => simp [Polynomial.coeff_X_mul]
    rw [hX, hX2]
    have hd0 : F'.coeff j = ((j + 1 : ℕ) : ℝ) * coeffC s r (j + 1) := by
      rw [Polynomial.coeff_derivative, coeffC]; push_cast; ring
    have hd1 : F'.coeff (j - 1) = (j : ℝ) * coeffC s r j := by
      cases j with
      | zero => omega
      | succ m => rw [Nat.add_sub_cancel, Polynomial.coeff_derivative, coeffC]; push_cast; ring
    rw [hd0, hd1]
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp
    · have h2j : 2 ≤ j := hj2
      simp only [h2j, ↓reduceIte]
      have hd2 : F'.coeff (j - 2) = ((j - 1 : ℕ) : ℝ) * coeffC s r (j - 1) := by
        have hsub : j - 2 + 1 = j - 1 := by omega
        rw [Polynomial.coeff_derivative, hsub, coeffC]
        have hc : ((j - 2 : ℕ) : ℝ) + 1 = ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        rw [hc]
        ring
      rw [hd2]
      ring
  have hrhs : ((Polynomial.C ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ)) -
      Polynomial.C ((3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ))) * Polynomial.X) * F).coeff j =
      ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ)) * coeffC s r j -
        (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ)) * coeffC s r (j - 1) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
    have hX : (Polynomial.X * F).coeff j = F.coeff (j - 1) := by
      cases j with
      | zero => omega
      | succ m => simp [Polynomial.coeff_X_mul]
    rw [hX, coeffC, coeffC]
  rw [hlhs, hrhs] at hid
  have hjcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  rw [hjcast] at hid
  linarith

/-- **Claim 4.3 (`claim:coefficient-ratio`, `lifting.tex:403-464`)**: For `n ≥ 88`, `128 * ℓ ≤ n`,
`s = n - ℓ`, `r ≤ ℓ`, `2 * k ≤ n`, and `1 ≤ j ≤ k`,
`C_j^(r) ≥ (4/5) C_{j-1}^(r) > 0`. -/
theorem claim_coefficient_ratio {n ℓ r k : ℕ} (hn : 88 ≤ n) (hℓ : 128 * ℓ ≤ n) (hr : r ≤ ℓ)
    (hk : 2 * k ≤ n) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (4 / 5 : ℝ) * coeffC (n - ℓ) r (j - 1) ≤ coeffC (n - ℓ) r j ∧
        0 < coeffC (n - ℓ) r (j - 1) := by
  set s := n - ℓ
  have hs_le : ℓ ≤ n := by omega
  have hs_real : (127 : ℝ) / 128 * (n : ℝ) ≤ (s : ℝ) := by
    have h1 : 127 * n ≤ 128 * s := by omega
    have h2 : (127 : ℝ) * (n : ℝ) ≤ 128 * (s : ℝ) := by exact_mod_cast h1
    linarith
  have hr_real : (r : ℝ) ≤ (n : ℝ) / 128 := by
    have h1 : 128 * r ≤ n := by omega
    have h2 : (128 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hn_real : (88 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  intro j hj1 hjk
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- Base case `j = 1`
      rw [Nat.add_sub_cancel, coeffC_zero, coeffC_one]
      constructor
      · linarith
      · norm_num
    · -- Inductive step `j = m + 1` from `m` (`1 ≤ m ≤ k - 1`)
      obtain ⟨hih_ratio, hih_pos⟩ := ih hm (by omega)
      have hm_pos : 0 < coeffC s r m := by linarith
      rw [Nat.add_sub_cancel]
      refine ⟨?_, hm_pos⟩
      have hrec := coeffC_recurrence s r m hm
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 - 1 := by
        have : 2 * (m + 1) ≤ n := by omega
        have : (2 : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hcoeff_pos : 0 ≤ (s : ℝ) + (r : ℝ) - (m : ℝ) + 1 := by linarith
      have hprev_le : coeffC s r (m - 1) ≤ (5 / 4 : ℝ) * coeffC s r m := by linarith
      have hstep1 : ((m + 1 : ℕ) : ℝ) * coeffC s r (m + 1) ≥
          ((s : ℝ) - (r : ℝ) * (3 / 5 : ℝ) - (2 / 5 : ℝ) * (m : ℝ) -
            (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ) - (m : ℝ) + 1) * (5 / 4 : ℝ)) * coeffC s r m := by
        have hmul : (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ) - (m : ℝ) + 1) * coeffC s r (m - 1) ≤
            (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ) - (m : ℝ) + 1) * ((5 / 4 : ℝ) * coeffC s r m) := by
          gcongr
        linarith
      have hstep2 : (4 / 5 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
          (s : ℝ) - (r : ℝ) * (3 / 5 : ℝ) - (2 / 5 : ℝ) * (m : ℝ) -
            (3 / 5 : ℝ) * ((s : ℝ) + (r : ℝ) - (m : ℝ) + 1) * (5 / 4 : ℝ) := by
        push_cast
        linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hfinal : ((m + 1 : ℕ) : ℝ) * ((4 / 5 : ℝ) * coeffC s r m) ≤
          ((m + 1 : ℕ) : ℝ) * coeffC s r (m + 1) := by
        nlinarith
      exact le_of_mul_le_mul_left hfinal hm1_pos

/-- Step recurrence `C_j^(r + 1) = C_j^(r) - (3/5) C_{j-1}^(r)` (`lifting.tex:482-486`). -/
private theorem coeffC_succ_r (s r j : ℕ) (hj : 1 ≤ j) :
    coeffC s (r + 1) j = coeffC s r j - (3 / 5 : ℝ) * coeffC s r (j - 1) := by
  have hmul : polyF s (r + 1) = (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X) * polyF s r := by
    simp only [polyF, pow_succ]
    ring
  rw [coeffC, hmul, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  have hX : (Polynomial.X * polyF s r).coeff j = (polyF s r).coeff (j - 1) := by
    cases j with
    | zero => omega
    | succ m => simp [Polynomial.coeff_X_mul]
  rw [hX, coeffC, coeffC]

/-- Iterated coefficient lower bound `C_k^(ℓ) ≥ (1/4)^ℓ * C(n - ℓ, k)` (`lifting.tex:494`). -/
private theorem coeffC_iterated_ge {n ℓ k : ℕ} (hn : 88 ≤ n) (hℓ : 128 * ℓ ≤ n) (hk : 2 * k ≤ n) :
    (1 / 4 : ℝ) ^ ℓ * ((n - ℓ).choose k : ℝ) ≤ coeffC (n - ℓ) ℓ k := by
  have hstep : ∀ r : ℕ, r ≤ ℓ →
      (1 / 4 : ℝ) ^ r * ((n - ℓ).choose k : ℝ) ≤ coeffC (n - ℓ) r k := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [pow_zero, one_mul, coeffC_zero_r]
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [coeffC_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · have hratio := claim_coefficient_ratio hn hℓ (by omega : r ≤ ℓ) hk k hkpos le_rfl
        rw [coeffC_succ_r (n - ℓ) r k hkpos]
        have hge : (1 / 4 : ℝ) * coeffC (n - ℓ) r k ≤
            coeffC (n - ℓ) r k - (3 / 5 : ℝ) * coeffC (n - ℓ) r (k - 1) := by
          linarith
        calc (1 / 4 : ℝ) ^ (r + 1) * ((n - ℓ).choose k : ℝ)
            = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ r * ((n - ℓ).choose k : ℝ)) := by ring
          _ ≤ (1 / 4 : ℝ) * coeffC (n - ℓ) r k := by gcongr
          _ ≤ coeffC (n - ℓ) r k - (3 / 5 : ℝ) * coeffC (n - ℓ) r (k - 1) := hge
  exact hstep ℓ le_rfl

/-- Binomial ratio product identity: `C(n - ℓ, k) / C(n, k) = ∏_{p < ℓ} (n - k - p) / (n - p)`. -/
private theorem choose_sub_div_choose {n ℓ k : ℕ} (h : k + ℓ ≤ n) :
    ((n - ℓ).choose k : ℝ) / (n.choose k : ℝ) =
      ∏ p ∈ Finset.range ℓ, (((n - k - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
  induction ℓ with
  | zero =>
    have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    simp [div_self hpos.ne']
  | succ ℓ ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hnp_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by
      have : 0 < n - ℓ := by omega
      exact_mod_cast this
    -- Use `(n - (ℓ + 1)).choose k * (n - ℓ) = (n - ℓ).choose k * (n - k - ℓ)`.
    set m := n - ℓ - 1
    have hm1 : n - ℓ = m + 1 := by omega
    have hm2 : n - (ℓ + 1) = m := by omega
    have hmk : n - k - ℓ = m + 1 - k := by omega
    have hid : m.choose k * (m + 1) = (m + 1).choose k * (m + 1 - k) := by
      have hk' : k ≤ m := by omega
      have hmul : m.choose k * (Nat.factorial k * Nat.factorial (m - k)) = Nat.factorial m := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk']
      have hmul2 : (m + 1).choose k * (Nat.factorial k * Nat.factorial (m + 1 - k)) =
          Nat.factorial (m + 1) := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + 1)]
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hfac : Nat.factorial (m + 1 - k) = (m + 1 - k) * Nat.factorial (m - k) := by
        rw [hsub, Nat.factorial_succ]
      have hpos : 0 < Nat.factorial k * Nat.factorial (m - k) := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc m.choose k * (m + 1) * (Nat.factorial k * Nat.factorial (m - k))
          = (m + 1) * (m.choose k * (Nat.factorial k * Nat.factorial (m - k))) := by ring
        _ = (m + 1) * Nat.factorial m := by rw [hmul]
        _ = Nat.factorial (m + 1) := (Nat.factorial_succ m).symm
        _ = (m + 1).choose k * (Nat.factorial k * Nat.factorial (m + 1 - k)) := hmul2.symm
        _ = (m + 1).choose k * (Nat.factorial k * ((m + 1 - k) * Nat.factorial (m - k))) := by
            rw [hfac]
        _ = (m + 1).choose k * (m + 1 - k) * (Nat.factorial k * Nat.factorial (m - k)) := by ring
    have hidr : ((n - (ℓ + 1)).choose k : ℝ) * ((n - ℓ : ℕ) : ℝ) =
        ((n - ℓ).choose k : ℝ) * ((n - k - ℓ : ℕ) : ℝ) := by
      rw [hm1, hm2, hmk]
      exact_mod_cast hid
    field_simp [hch_pos.ne', hnp_pos.ne']
    linarith

end ClaimCoefficientRatio

/-! ### Lemma 4.2: Symmetric Polynomial Bound -/

section SymmetricPolynomialBound

/-- The `n`-tuple `(t₁, …, t_ℓ, 1, …, 1)` with `ℓ ≤ n`. -/
@[expose] def mixedVec (n ℓ : ℕ) (t : Fin ℓ → ℝ) : Fin n → ℝ :=
  fun i => if h : i.val < ℓ then t ⟨i.val, h⟩ else 1

/-- Coordinate evaluation of `mixedVec`. -/
theorem mixedVec_apply (n ℓ : ℕ) (t : Fin ℓ → ℝ) (i : Fin n) :
    mixedVec n ℓ t i = if h : i.val < ℓ then t ⟨i.val, h⟩ else 1 :=
  rfl

/-- Special case `t₁ = … = t_ℓ = -3/5`: `e_k(1^{n-ℓ}, (-3/5)^ℓ) = C_k^(ℓ)`. -/
private theorem esymmFin_mixedVec_neg_theta {n ℓ k : ℕ} (hℓ : ℓ ≤ n) :
    esymmFin k (mixedVec n ℓ fun _ => -(3 / 5 : ℝ)) = coeffC (n - ℓ) ℓ k := by
  rw [esymmFin_eq_coeff_prod, coeffC, polyF]
  congr 1
  have hsplit : ∏ i : Fin n, (1 + Polynomial.C (mixedVec n ℓ (fun _ => -(3 / 5 : ℝ)) i) *
        Polynomial.X) =
      (∏ i ∈ Finset.univ.filter fun i : Fin n => i.val < ℓ,
          (1 - Polynomial.C (3 / 5 : ℝ) * Polynomial.X)) *
        (∏ i ∈ Finset.univ.filter fun i : Fin n => ¬ i.val < ℓ,
          (1 + Polynomial.X)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.val < ℓ)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hlt : i.val < ℓ := (Finset.mem_filter.mp hi).2
      simp [mixedVec, hlt, sub_eq_add_neg]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hge : ¬ i.val < ℓ := (Finset.mem_filter.mp hi).2
      simp [mixedVec, hge]
  have hcard1 : (Finset.univ.filter fun i : Fin n => i.val < ℓ).card = ℓ := by
    have himg : (Finset.univ.filter fun i : Fin n => i.val < ℓ).image Fin.val = Finset.range ℓ := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hcard2 : (Finset.univ.filter fun i : Fin n => ¬ i.val < ℓ).card = n - ℓ := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => i.val < ℓ)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at hsum
    omega
  rw [hsplit, Finset.prod_const, Finset.prod_const, hcard1, hcard2, mul_comm]

/-- Part (a) of **Lemma 4.2 (`lemma:elementary-polynomial-bound`, `lifting.tex:349-394`)**:
for `n ≥ 1`, `ℓ ≤ n`, `n ≤ 3 * k`, `k ≤ n`, and `|t_i| ≤ 3/5`,
`|e_k(1^{n-ℓ}, t₁, …, t_ℓ) / C(n, k)| ≤ (0.88)^ℓ`. -/
theorem lemma_elementary_polynomial_bound_a {n ℓ k : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n)
    (hk_lo : n ≤ 3 * k) (hk_hi : k ≤ n) {t : Fin ℓ → ℝ} (ht : ∀ i, |t i| ≤ 3 / 5) :
    |esymmFin k (mixedVec n ℓ t) / (n.choose k : ℝ)| ≤ (88 / 100 : ℝ) ^ ℓ := by
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : |esymmFin k (mixedVec n ℓ t)| ≤ esymmFin k (mixedVec n ℓ fun _ => (3 / 5 : ℝ)) := by
    refine (abs_esymmFin_le k _).trans (esymmFin_mono_nonneg k (fun _ => abs_nonneg _) fun i => ?_)
    simp only [mixedVec]
    split_ifs with hi
    · exact ht ⟨i.val, hi⟩
    · simp
  have hsum : ∑ i : Fin n, mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i =
      (n : ℝ) - (2 / 5 : ℝ) * (ℓ : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < ℓ)]
    have hcard1 : (Finset.univ.filter fun i : Fin n => i.val < ℓ).card = ℓ := by
      have himg : (Finset.univ.filter fun i : Fin n => i.val < ℓ).image Fin.val =
          Finset.range ℓ := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hcard2 : (Finset.univ.filter fun i : Fin n => ¬ i.val < ℓ).card = n - ℓ := by
      have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => i.val < ℓ)
      rw [Finset.card_univ, Fintype.card_fin, hcard1] at hs
      omega
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < ℓ),
        mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i = (ℓ : ℝ) * (3 / 5 : ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < ℓ),
            mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < ℓ), (3 / 5 : ℝ) :=
            Finset.sum_congr rfl fun i hi => by simp [mixedVec, (Finset.mem_filter.mp hi).2]
        _ = (ℓ : ℝ) * (3 / 5 : ℝ) := by rw [Finset.sum_const, hcard1, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < ℓ),
        mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i = ((n - ℓ : ℕ) : ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < ℓ),
            mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < ℓ), (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => by simp [mixedVec, (Finset.mem_filter.mp hi).2]
        _ = ((n - ℓ : ℕ) : ℝ) := by rw [Finset.sum_const, hcard2, nsmul_eq_mul, mul_one]
    rw [hs1, hs2, Nat.cast_sub hℓ]
    ring
  have hmac : esymmFin k (mixedVec n ℓ fun _ => (3 / 5 : ℝ)) / (n.choose k : ℝ) ≤
      (1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ k := by
    rw [div_le_iff₀ hch_pos]
    have hnn : ∀ i : Fin n, 0 ≤ mixedVec n ℓ (fun _ => (3 / 5 : ℝ)) i := fun i => by
      simp only [mixedVec]; split_ifs <;> norm_num
    have hm := esymmFin_le_choose_mul_mean_pow hn k hnn
    rw [hsum] at hm
    have hmean : ((n : ℝ) - (2 / 5 : ℝ) * (ℓ : ℝ)) / (n : ℝ) =
        1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hmean] at hm
    linarith
  have hbase_nn : 0 ≤ 1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
    have hℓn : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ
    have hdiv : (ℓ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hℓn
    have heq : (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ) = (2 / 5 : ℝ) * ((ℓ : ℝ) / (n : ℝ)) := by ring
    linarith
  have hexp1 : (1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ k ≤
      Real.exp (-((2 / 5 : ℝ) * (k : ℝ) * (ℓ : ℝ) / (n : ℝ))) := by
    have hle : 1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ) ≤
        Real.exp (-((2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-((2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)))]
    calc (1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ k
        ≤ (Real.exp (-((2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)))) ^ k :=
          pow_le_pow_left₀ hbase_nn hle k
      _ = Real.exp ((k : ℝ) * (-((2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-((2 / 5 : ℝ) * (k : ℝ) * (ℓ : ℝ) / (n : ℝ))) := by congr 1; ring
  have hexp2 : Real.exp (-((2 / 5 : ℝ) * (k : ℝ) * (ℓ : ℝ) / (n : ℝ))) ≤
      (Real.exp (-(2 / 15 : ℝ))) ^ ℓ := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk_real : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk_lo
    have hkn : (1 / 3 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith
    have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    have hmul : (2 / 5 : ℝ) * (1 / 3 : ℝ) * (ℓ : ℝ) ≤
        (2 / 5 : ℝ) * ((k : ℝ) / (n : ℝ)) * (ℓ : ℝ) := by
      gcongr
    have heq : (2 / 5 : ℝ) * ((k : ℝ) / (n : ℝ)) * (ℓ : ℝ) =
        (2 / 5 : ℝ) * (k : ℝ) * (ℓ : ℝ) / (n : ℝ) := by ring
    linarith
  have he88 : Real.exp (-(2 / 15 : ℝ)) ≤ 88 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have hsum3 := Real.sum_le_exp_of_nonneg (x := (2 / 15 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum3
    norm_num at hsum3 ⊢
    linarith
  rw [abs_div, abs_of_pos hch_pos]
  calc |esymmFin k (mixedVec n ℓ t)| / (n.choose k : ℝ)
      ≤ esymmFin k (mixedVec n ℓ fun _ => (3 / 5 : ℝ)) / (n.choose k : ℝ) := by gcongr
    _ ≤ (1 - (2 / 5 : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ k := hmac
    _ ≤ Real.exp (-((2 / 5 : ℝ) * (k : ℝ) * (ℓ : ℝ) / (n : ℝ))) := hexp1
    _ ≤ (Real.exp (-(2 / 15 : ℝ))) ^ ℓ := hexp2
    _ ≤ (88 / 100 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le he88 ℓ

/-- Special case of Part (b) of Lemma 4.2 at the boundary `t₁ = … = t_ℓ = -3/5`
(`lifting.tex:465-505`). -/
private theorem lemma_elementary_polynomial_bound_b_corner {n ℓ k : ℕ} (hn : 88 ≤ n)
    (hℓ : 128 * ℓ ≤ n) (hk : 2 * k ≤ n) :
    (12 / 100 : ℝ) ^ ℓ ≤
      esymmFin k (mixedVec n ℓ fun _ => -(3 / 5 : ℝ)) / (n.choose k : ℝ) := by
  have hℓn : ℓ ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  rw [esymmFin_mixedVec_neg_theta hℓn]
  have h1 := coeffC_iterated_ge hn hℓ hk
  have h2 : (1 / 4 : ℝ) ^ ℓ * (((n - ℓ).choose k : ℝ) / (n.choose k : ℝ)) ≤
      coeffC (n - ℓ) ℓ k / (n.choose k : ℝ) := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hch_pos).mpr h1
  have hprod : (63 / 127 : ℝ) ^ ℓ ≤ ((n - ℓ).choose k : ℝ) / (n.choose k : ℝ) := by
    rw [choose_sub_div_choose (by omega)]
    calc (63 / 127 : ℝ) ^ ℓ
        = ∏ _p ∈ Finset.range ℓ, (63 / 127 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ p ∈ Finset.range ℓ, (((n - k - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
          have hpℓ : p < ℓ := Finset.mem_range.mp hp
          have hnp : 0 < n - p := by omega
          have hnp_pos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by exact_mod_cast hnp
          rw [div_le_div_iff₀ (by norm_num) hnp_pos]
          have hnat : 63 * (n - p) ≤ (n - k - p) * 127 := by omega
          exact_mod_cast hnat
  calc (12 / 100 : ℝ) ^ ℓ
      ≤ ((1 / 4 : ℝ) * (63 / 127 : ℝ)) ^ ℓ := pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
    _ = (1 / 4 : ℝ) ^ ℓ * (63 / 127 : ℝ) ^ ℓ := mul_pow _ _ ℓ
    _ ≤ (1 / 4 : ℝ) ^ ℓ * (((n - ℓ).choose k : ℝ) / (n.choose k : ℝ)) := by gcongr
    _ ≤ coeffC (n - ℓ) ℓ k / (n.choose k : ℝ) := h2

/-- Helper reindexing: removing one coordinate `j` (`j.val < ℓ`) from `mixedVec n ℓ t` produces
a permutation of `mixedVec (n - 1) (ℓ - 1) t'`. -/
private theorem sum_erase_mixedVec_eq_esymmFin {n ℓ k : ℕ} (hℓn : ℓ ≤ n) (hℓ1 : 1 ≤ ℓ)
    (t : Fin ℓ → ℝ) (j : Fin ℓ) :
    let jn : Fin n := ⟨j.val, by omega⟩
    let t' : Fin (ℓ - 1) → ℝ := fun r =>
      if h : r.val < j.val then t ⟨r.val, by omega⟩ else t ⟨r.val + 1, by omega⟩
    ∑ S ∈ (Finset.univ.erase jn).powersetCard k, ∏ i ∈ S, mixedVec n ℓ t i =
      esymmFin k (mixedVec (n - 1) (ℓ - 1) t') := by
  intro jn t'
  let emb : Fin (n - 1) ↪ Fin n :=
    ⟨fun r => ⟨if r.val < j.val then r.val else r.val + 1, by split_ifs <;> omega⟩,
      fun r₁ r₂ h => by
        apply Fin.ext
        have := congrArg Fin.val h
        dsimp only at this
        split_ifs at this <;> omega⟩
  have hemb_val : ∀ r : Fin (n - 1),
      (emb r).val = if r.val < j.val then r.val else r.val + 1 := fun _ => rfl
  have hemb_ne : ∀ r : Fin (n - 1), emb r ≠ jn := fun r h => by
    have := congrArg Fin.val h
    rw [hemb_val] at this
    dsimp only [jn] at this
    split_ifs at this <;> omega
  have hval : ∀ r : Fin (n - 1),
      mixedVec n ℓ t (emb r) = mixedVec (n - 1) (ℓ - 1) t' r := by
    intro r
    by_cases hr : r.val < j.val
    · have hv : (emb r).val = r.val := by simp only [hemb_val, hr, ↓reduceIte]
      have h1 : (emb r).val < ℓ := by omega
      have h2 : r.val < ℓ - 1 := by omega
      simp only [mixedVec, h1, h2, t', hr, ↓reduceDIte]
      congr 1
      exact Fin.ext hv
    · have hv : (emb r).val = r.val + 1 := by simp only [hemb_val, hr, ↓reduceIte]
      by_cases hrl : r.val < ℓ - 1
      · have h1 : (emb r).val < ℓ := by omega
        simp only [mixedVec, h1, hrl, t', hr, ↓reduceDIte]
        congr 1
        exact Fin.ext hv
      · have h1 : ¬ (emb r).val < ℓ := by omega
        simp only [mixedVec, h1, hrl, ↓reduceDIte]
  rw [esymmFin]
  symm
  refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun x hx => ?_, by rw [Finset.card_map, hS.2]⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_erase.mpr ⟨hemb_ne r, Finset.mem_univ _⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective emb h
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    let S : Finset (Fin (n - 1)) := Finset.univ.filter fun r => emb r ∈ T
    have hmap : S.map emb = T := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hxT
        have hxne : x ≠ jn := (Finset.mem_erase.mp (hT.1 hxT)).1
        have hxne_val : x.val ≠ j.val := fun h => hxne (Fin.ext h)
        let r : Fin (n - 1) := ⟨if x.val < j.val then x.val else x.val - 1, by
          split_ifs <;> omega⟩
        have her : emb r = x := by
          apply Fin.ext
          rw [hemb_val]
          dsimp only [r]
          split_ifs <;> omega
        exact ⟨r, her.symm ▸ hxT, her⟩
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
    have := congrArg Finset.card hmap
    rw [Finset.card_map, hT.2] at this
    exact this
  · intro S _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun r _ => (hval r).symm

/-- Part (b) of **Lemma 4.2 (`lemma:elementary-polynomial-bound`, `lifting.tex:349-534`)**:
for `n ≥ 88`, `128 * ℓ ≤ n`, `2 * k ≤ n`, and `t_i ∈ [-3/5, 3/5]`,
`e_k(1^{n-ℓ}, t₁, …, t_ℓ) / C(n, k) ≥ (0.12)^ℓ > 0`. -/
theorem lemma_elementary_polynomial_bound_b {n ℓ k : ℕ} (hn : 88 ≤ n) (hℓ : 128 * ℓ ≤ n)
    (hk : 2 * k ≤ n) {t : Fin ℓ → ℝ} (ht : ∀ i, |t i| ≤ 3 / 5) :
    (12 / 100 : ℝ) ^ ℓ ≤ esymmFin k (mixedVec n ℓ t) / (n.choose k : ℝ) := by
  suffices hmain : ∀ m : ℕ, ∀ (n ℓ k : ℕ), k + ℓ = m → 88 ≤ n → 128 * ℓ ≤ n → 2 * k ≤ n →
      ∀ t : Fin ℓ → ℝ, (∀ i, |t i| ≤ 3 / 5) →
      (12 / 100 : ℝ) ^ ℓ ≤ esymmFin k (mixedVec n ℓ t) / (n.choose k : ℝ) from
    hmain (k + ℓ) n ℓ k rfl hn hℓ hk t ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n ℓ k hm hn hℓ hk t ht
    have hℓn : ℓ ≤ n := by omega
    have hkn : k ≤ n := by omega
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [esymmFin_zero, Nat.choose_zero_right, Nat.cast_one, div_one]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · have hall1 : mixedVec n 0 t = fun _ => (1 : ℝ) := by
          funext i; simp [mixedVec]
        rw [hall1, esymmFin_const, one_pow, mul_one, div_self hch_pos.ne', pow_zero]
      · -- Both `k ≥ 1` and `ℓ ≥ 1` (hence `n ≥ 128`, `n - 1 ≥ 88`).
        -- Replace `t_0, ..., t_{ℓ-1}` by `-3/5` one by one; each step weakly decreases
        -- `esymmFin k` because `e_{k-1}` on the remaining coordinates is positive by IH.
        have hstep_dec : ∀ r : ℕ, r ≤ ℓ →
            let tr : Fin ℓ → ℝ := fun i => if i.val < r then -(3 / 5 : ℝ) else t i
            esymmFin k (mixedVec n ℓ tr) ≤ esymmFin k (mixedVec n ℓ t) := by
          intro r
          induction r with
          | zero =>
            intro _
            have h0 : (fun i : Fin ℓ => if i.val < 0 then -(3 / 5 : ℝ) else t i) = t := by
              funext i; simp
            dsimp only
            rw [h0]
          | succ r ihr =>
            intro hrℓ
            set tr : Fin ℓ → ℝ := fun i => if i.val < r then -(3 / 5 : ℝ) else t i
            set tr1 : Fin ℓ → ℝ := fun i => if i.val < r + 1 then -(3 / 5 : ℝ) else t i
            have htr_le := ihr (by omega)
            refine le_trans ?_ htr_le
            have hrl : r < ℓ := by omega
            let j : Fin ℓ := ⟨r, hrℓ⟩
            let jn : Fin n := ⟨r, by omega⟩
            have hupd : mixedVec n ℓ tr1 = Function.update (mixedVec n ℓ tr) jn (-(3 / 5 : ℝ)) := by
              funext u
              by_cases hu : u = jn
              · subst hu
                simp [mixedVec, tr1, jn, hrl]
              · rw [Function.update_of_ne hu]
                simp only [mixedVec]
                split_ifs with hlt
                · have hne : u.val ≠ r := fun h => hu (Fin.ext h)
                  simp only [tr1, tr]
                  by_cases hur : u.val < r
                  · simp only [hur, show u.val < r + 1 by omega, ↓reduceIte]
                  · simp only [hur, show ¬ u.val < r + 1 by omega, ↓reduceIte]
                · rfl
            have hupd0 : mixedVec n ℓ tr = Function.update (mixedVec n ℓ tr) jn (t j) := by
              funext u
              by_cases hu : u = jn
              · subst hu
                simp [mixedVec, tr, jn, j, hrl]
              · rw [Function.update_of_ne hu]
            have hdiff := esymmFin_update_sub hkpos (mixedVec n ℓ tr) jn (t j) (-(3 / 5 : ℝ))
            rw [← hupd, ← hupd0] at hdiff
            have hcoeff_eq := sum_erase_mixedVec_eq_esymmFin (k := k - 1) hℓn hℓpos tr j
            dsimp only at hcoeff_eq
            rw [hcoeff_eq] at hdiff
            -- Apply IH to `(n - 1, ℓ - 1, k - 1)`!
            let t' : Fin (ℓ - 1) → ℝ := fun i =>
              if h : i.val < j.val then tr ⟨i.val, by omega⟩ else tr ⟨i.val + 1, by omega⟩
            have ht' : ∀ i : Fin (ℓ - 1), |t' i| ≤ 3 / 5 := fun i => by
              simp only [t', tr]
              split_ifs <;> first | (norm_num; done) | exact ht _
            have hih_val := ih ((k - 1) + (ℓ - 1)) (by omega) (n - 1) (ℓ - 1) (k - 1) rfl
              (by omega) (by omega) (by omega) t' ht'
            have hch'_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
            have he_pos : 0 ≤ esymmFin (k - 1) (mixedVec (n - 1) (ℓ - 1) t') := by
              have h012 : (0 : ℝ) ≤ (12 / 100 : ℝ) ^ (ℓ - 1) := by positivity
              exact (div_nonneg_iff.mp (h012.trans hih_val)).elim
                (fun h => h.1) (fun h => by linarith)
            have ht_ge : -(3 / 5 : ℝ) ≤ t j := (abs_le.mp (ht j)).1
            have hprod_nn : 0 ≤ (t j - -(3 / 5 : ℝ)) *
                esymmFin (k - 1) (mixedVec (n - 1) (ℓ - 1) t') :=
              mul_nonneg (by linarith) he_pos
            linarith
        have hcorner := lemma_elementary_polynomial_bound_b_corner hn hℓ hk
        have hall_neg : (fun i : Fin ℓ => if i.val < ℓ then -(3 / 5 : ℝ) else t i) =
            fun _ => -(3 / 5 : ℝ) := by
          funext i; simp [i.isLt]
        have hle := hstep_dec ℓ le_rfl
        dsimp only at hle
        rw [hall_neg] at hle
        exact hcorner.trans ((div_le_div_iff_of_pos_right hch_pos).mpr hle)

end SymmetricPolynomialBound

/-! ### Block-counting and Jensen bound (`lifting.tex:539-587`) -/

section BlockCounting

/-- Log-ratio numerical inequality `2500 * log(1 / 0.88) ≥ 128 * log(1 / 0.12)`
(`lifting.tex:576`). -/
private theorem log_ratio_bound :
    128 * Real.log (100 / 12 : ℝ) ≤ 2500 * Real.log (100 / 88 : ℝ) := by
  have h1 : (3 / 25 : ℝ) ≤ Real.log (100 / 88 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (100 / 88 : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  have h2 : Real.log (100 / 12 : ℝ) ≤ 23 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsum4 := Real.sum_le_exp_of_nonneg (x := (23 / 10 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two] at hsum4
    norm_num [Nat.factorial] at hsum4 ⊢
    linarith
  linarith

/-- Block-counting and Jensen's inequality (`lifting.tex:539-587`): if `n ≥ 88`, every block
satisfies `|Pᵢ| ≤ 0.88^{ℓᵢ}`, every good block (`128 * ℓᵢ ≤ n`) satisfies `Pᵢ ≥ 0.12^{ℓᵢ}`,
and `∑ Pᵢ < 0`, then `n² ≤ 5000 * ∑ ℓᵢ`. -/
theorem sum_blocks_neg_imp_large_L {n : ℕ} (hn : 88 ≤ n) (ℓ : Fin n → ℕ) (P : Fin n → ℝ)
    (habs : ∀ i, |P i| ≤ (88 / 100 : ℝ) ^ (ℓ i))
    (hgood : ∀ i, 128 * ℓ i ≤ n → (12 / 100 : ℝ) ^ (ℓ i) ≤ P i)
    (hneg : ∑ i : Fin n, P i < 0) :
    n ^ 2 ≤ 5000 * ∑ i : Fin n, ℓ i := by
  classical
  let bad : Finset (Fin n) := Finset.univ.filter fun i => n < 128 * ℓ i
  let good : Finset (Fin n) := Finset.univ.filter fun i => 128 * ℓ i ≤ n
  set R := bad.card
  set G := good.card
  have hRG : R + G = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => n < 128 * ℓ i)
    have hgood_eq : good = Finset.univ.filter fun i => ¬ n < 128 * ℓ i := by
      ext i; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [← hgood_eq, Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_cases hR : n ≤ 2 * R
  · -- Case 1: at least `n / 2` bad blocks, so `128 * L ≥ R * n`, giving `256 * L ≥ n²`.
    have h1 : R * n ≤ 128 * ∑ i ∈ bad, ℓ i := by
      calc R * n = ∑ _i ∈ bad, n := by simp [R]
        _ ≤ ∑ i ∈ bad, 128 * ℓ i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
        _ = 128 * ∑ i ∈ bad, ℓ i := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ i ∈ bad, ℓ i ≤ ∑ i : Fin n, ℓ i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    nlinarith
  · -- Case 2: fewer than `n / 2` bad blocks (`2 * R < n`, so `2 * G > n`).
    push Not at hR
    have hG_gt : n < 2 * G := by omega
    have hG_pos : (0 : ℝ) < (G : ℝ) := by
      have : 0 < G := by omega
      exact_mod_cast this
    -- Must have at least one bad block (otherwise all `P i > 0`, contradicting `∑ P i < 0`).
    have hR_pos : 0 < R := by
      by_contra hR0
      have hbad_emp : bad = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall_good : ∀ i : Fin n, 128 * ℓ i ≤ n := fun i => by
        by_contra hlt
        push Not at hlt
        have : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hbad_emp] at this
        exact Finset.notMem_empty i this
      have hpos : 0 ≤ ∑ i : Fin n, P i :=
        Finset.sum_nonneg fun i _ => le_trans (by positivity) (hgood i (hall_good i))
      linarith
    -- Split `∑ P i` into good and bad blocks.
    have hsplit : ∑ i : Fin n, P i = (∑ i ∈ good, P i) + ∑ i ∈ bad, P i := by
      have hgood_eq : good = Finset.univ.filter fun i => ¬ n < 128 * ℓ i := by
        ext i; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hgood_eq, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- Lower bound good blocks via Jensen's inequality for `x ↦ exp (x * log 0.12)`.
    set LG : ℕ := ∑ i ∈ good, ℓ i
    have hgood_lb : (G : ℝ) * (12 / 100 : ℝ) ^ ((LG : ℝ) / (G : ℝ)) ≤ ∑ i ∈ good, P i := by
      have h1 : ∑ i ∈ good, (12 / 100 : ℝ) ^ (ℓ i) ≤ ∑ i ∈ good, P i :=
        Finset.sum_le_sum fun i hi => hgood i (Finset.mem_filter.mp hi).2
      refine le_trans ?_ h1
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (x * Real.log (12 / 100 : ℝ))) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        have h := convexOn_exp.2 (Set.mem_univ (x * Real.log (12 / 100 : ℝ)))
          (Set.mem_univ (y * Real.log (12 / 100 : ℝ))) ha hb hab
        simp only [smul_eq_mul] at h
        convert h using 2
        ring
      have hjensen := hconv.map_sum_le (t := good) (w := fun _ => (1 : ℝ) / (G : ℝ))
        (p := fun i => (ℓ i : ℝ)) (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hG_pos.ne'])
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hjensen
      have hsum_eq : ∑ i ∈ good, (1 : ℝ) / (G : ℝ) * (ℓ i : ℝ) = (LG : ℝ) / (G : ℝ) := by
        rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
        congr 1
        simp [LG]
      rw [hsum_eq, ← Finset.mul_sum] at hjensen
      have hrpow_lhs : Real.exp ((LG : ℝ) / (G : ℝ) * Real.log (12 / 100 : ℝ)) =
          (12 / 100 : ℝ) ^ ((LG : ℝ) / (G : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hrpow_rhs : ∀ i ∈ good,
          Real.exp ((ℓ i : ℝ) * Real.log (12 / 100 : ℝ)) = (12 / 100 : ℝ) ^ (ℓ i) := fun i _ => by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [hrpow_lhs, Finset.sum_congr rfl hrpow_rhs] at hjensen
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hG_pos] at hjensen
      linarith
    -- Upper bound bad blocks: `∑_{i ∈ bad} |P i| < (n / 2) * (0.88)^(n / 128)`.
    have hbad_ub : ∑ i ∈ bad, (-P i) < (n : ℝ) / 2 * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by
      have h1 : ∑ i ∈ bad, (-P i) ≤ ∑ i ∈ bad, (88 / 100 : ℝ) ^ (ℓ i) :=
        Finset.sum_le_sum fun i _ => (neg_le_abs (P i)).trans (habs i)
      have h2 : ∑ i ∈ bad, (88 / 100 : ℝ) ^ (ℓ i) <
          (R : ℝ) * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by
        have hbad_ne : bad.Nonempty := Finset.card_pos.mp hR_pos
        calc ∑ i ∈ bad, (88 / 100 : ℝ) ^ (ℓ i)
            < ∑ _i ∈ bad, (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by
              refine Finset.sum_lt_sum_of_nonempty hbad_ne fun i hi => ?_
              rw [← Real.rpow_natCast]
              refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
              have hlt : n < 128 * ℓ i := (Finset.mem_filter.mp hi).2
              have hltr : (n : ℝ) < 128 * (ℓ i : ℝ) := by exact_mod_cast hlt
              linarith
          _ = (R : ℝ) * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by simp [R]
      have h3 : (R : ℝ) * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) <
          (n : ℝ) / 2 * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by
        have hRn : (R : ℝ) < (n : ℝ) / 2 := by
          have : (2 : ℝ) * (R : ℝ) < (n : ℝ) := by exact_mod_cast hR
          linarith
        have hpow_pos : 0 < (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by positivity
        exact mul_lt_mul_of_pos_right hRn hpow_pos
      linarith
    have hcomp : (12 / 100 : ℝ) ^ ((LG : ℝ) / (G : ℝ)) < (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by
      have hneg' : ∑ i ∈ good, P i < ∑ i ∈ bad, (-P i) := by
        rw [Finset.sum_neg_distrib]
        linarith
      have hGn : (n : ℝ) / 2 < (G : ℝ) := by
        have : (n : ℝ) < 2 * (G : ℝ) := by exact_mod_cast hG_gt
        linarith
      have hlt1 : (G : ℝ) * (12 / 100 : ℝ) ^ ((LG : ℝ) / (G : ℝ)) <
          (n : ℝ) / 2 * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) := by linarith
      have hlt2 : (n : ℝ) / 2 * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) <
          (G : ℝ) * (88 / 100 : ℝ) ^ ((n : ℝ) / 128) :=
        mul_lt_mul_of_pos_right hGn (by positivity)
      exact lt_of_mul_lt_mul_left (hlt1.trans hlt2) hG_pos.le
    -- Take logs!
    have hlog := Real.log_lt_log (by positivity) hcomp
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hlog12 : Real.log (12 / 100 : ℝ) = -Real.log (100 / 12 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hlog88 : Real.log (88 / 100 : ℝ) = -Real.log (100 / 88 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hlog12, hlog88] at hlog
    have hlog12_pos : 0 < Real.log (100 / 12 : ℝ) := Real.log_pos (by norm_num)
    have hlog88_pos : 0 < Real.log (100 / 88 : ℝ) := Real.log_pos (by norm_num)
    have hLG_div : (n : ℝ) / 2500 < (LG : ℝ) / (G : ℝ) := by
      have hlr := log_ratio_bound
      have h1 : (n : ℝ) / 128 * Real.log (100 / 88 : ℝ) <
          (LG : ℝ) / (G : ℝ) * Real.log (100 / 12 : ℝ) := by linarith
      have h2 : (n : ℝ) / 2500 * Real.log (100 / 12 : ℝ) ≤
          (n : ℝ) / 128 * Real.log (100 / 88 : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        nlinarith
      exact lt_of_mul_lt_mul_right (h2.trans_lt h1) hlog12_pos.le
    have hLG_real : (n : ℝ) ^ 2 / 5000 < (LG : ℝ) := by
      have hGn : (n : ℝ) / 2 < (G : ℝ) := by
        have : (n : ℝ) < 2 * (G : ℝ) := by exact_mod_cast hG_gt
        linarith
      have h1 : (n : ℝ) / 2500 * (G : ℝ) < (LG : ℝ) := (lt_div_iff₀ hG_pos).mp hLG_div
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have hLG_le : LG ≤ ∑ i : Fin n, ℓ i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hfinal : (n : ℝ) ^ 2 ≤ 5000 * (∑ i : Fin n, ℓ i : ℝ) := by
      have hLG_r : (LG : ℝ) ≤ (∑ i : Fin n, ℓ i : ℝ) := by exact_mod_cast hLG_le
      linarith
    exact_mod_cast hfinal

end BlockCounting

end Papers.arxiv_2608_02533
