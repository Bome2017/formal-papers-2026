module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.FishySetup
public import Papers.arxiv_2604_02894.PlanarSumFree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Nonincreasing Enumerations and Large-Value Fishy Functions

This module formalizes nonincreasing enumerations of real-valued functions on $\mathbb{F}_5^2$
and the first stage of the classification of fishy functions under standard Lean axioms,
following Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"*
(`arXiv:2604.02894`):

1. **Nonincreasing enumerations (`exists_nonincreasing_enum`)**: Every real-valued function on
   $\mathbb{F}_5^2$ admits an enumeration $P \colon \mathrm{Fin}\,25 \simeq \mathbb{F}_5^2$ with
   $f(P_0) \ge f(P_1) \ge \dots \ge f(P_{24})$.
2. **Top-5 and top-6 bounds (`lem_P4P5`, `lem_P4P5_subset`)**: If $f$ is fishy, its support is
   not covered by three parallel lines, and $f$ is not linearly equivalent to $f_\alpha$, then
   $f(P_3) + f(P_4) \le 5$, the top $5$ values sum to at most $20$, the top $6$ values sum to
   strictly less than $22.5$, and at most $4$ points satisfy $f(Q) > 2.5$.
3. **Large-support covering (`lem_albern`)**: If $f$ is fishy, at least $6$ points satisfy
   $f(P) > 2$, and the sum of $f$ over $\{P : f(P) > 1\}$ exceeds $25$, then $\mathrm{supp}(f)$
   is covered by three parallel lines.
4. **Classification when $\|f\|_\infty > 4$ (`lem_fish4`)**: Any fishy function taking a value
   strictly greater than $4$ whose support is not covered by three parallel lines is linearly
   equivalent to $f_\alpha$.

## Source correspondence

- `VL-configurations.tex`:
  - `\label{lem:P4P5}`: `exists_nonincreasing_enum`, `lem_P4P5`, `lem_P4P5_subset`
  - `\label{lem:albern}`: `lem_albern`
  - `\label{lem:fish4}`, `\label{T>5gross}`: `lem_fish4`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

/-! ### 1. Nonincreasing Enumerations and Subset Sum Bounds -/

section NonincreasingEnumeration

/-- Every real-valued function on $\mathbb{F}_5^2$ admits a nonincreasing enumeration indexed by
$\mathrm{Fin}\,25$. -/
theorem exists_nonincreasing_enum (f : (Fin 2 → ZMod 5) → ℝ) :
    ∃ P : Fin 25 ≃ (Fin 2 → ZMod 5), ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i) := by
  classical
  let le : (Fin 2 → ZMod 5) → (Fin 2 → ZMod 5) → Bool := fun a b ↦ decide (f b ≤ f a)
  let L : List (Fin 2 → ZMod 5) := (Finset.univ : Finset (Fin 2 → ZMod 5)).toList.mergeSort le
  have hperm : L.Perm (Finset.univ : Finset (Fin 2 → ZMod 5)).toList :=
    List.mergeSort_perm _ _
  have hcard25 : (Finset.univ : Finset (Fin 2 → ZMod 5)).card = 25 := by decide
  have hL_len : L.length = 25 := by
    rw [hperm.length_eq, Finset.length_toList, hcard25]
  have hL_nodup : L.Nodup := (Finset.univ.nodup_toList).perm hperm.symm
  have hL_sorted : L.Pairwise (fun a b ↦ le a b = true) := by
    refine List.pairwise_mergeSort (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) _
    · exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · rcases le_total (f b) (f a) with h | h <;> simp [le, h]
  let toFun : Fin 25 → (Fin 2 → ZMod 5) := fun i ↦ L[i.val]'(by omega)
  have hinj : Function.Injective toFun := by
    intro i j hij
    have hidx := List.nodup_iff_injective_getElem.mp hL_nodup
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj hidx)
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by decide⟩
  refine ⟨Equiv.ofBijective toFun hbij, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hr := List.pairwise_iff_getElem.mp hL_sorted i.val j.val (by omega) (by omega) hlt
    exact of_decide_eq_true hr

private lemma fin_le_orderEmbOfFin {m : ℕ} (I : Finset (Fin 25)) (hI : I.card = m)
    (k : Fin m) : k.val ≤ (I.orderEmbOfFin hI k).val := by
  obtain ⟨n, hn⟩ := k
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn' : n < m := by omega
    have hlt : I.orderEmbOfFin hI ⟨n, hn'⟩ < I.orderEmbOfFin hI ⟨n + 1, hn⟩ :=
      (I.orderEmbOfFin hI).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    have hlt_val : (I.orderEmbOfFin hI ⟨n, hn'⟩).val < (I.orderEmbOfFin hI ⟨n + 1, hn⟩).val :=
      hlt
    have ih' := ih hn'
    have hfn : (⟨n + 1, hn⟩ : Fin m).val = n + 1 := rfl
    have hfn' : (⟨n, hn'⟩ : Fin m).val = n := rfl
    omega

private lemma sum_eq_sum_orderEmbOfFin {f : (Fin 2 → ZMod 5) → ℝ}
    (P : Fin 25 ≃ (Fin 2 → ZMod 5)) (U : Finset (Fin 2 → ZMod 5))
    {m : ℕ} (hI : (U.image P.symm).card = m) :
    ∑ Q ∈ U, f Q = ∑ k : Fin m, f (P ((U.image P.symm).orderEmbOfFin hI k)) := by
  let I := U.image P.symm
  have hsum1 : ∑ Q ∈ U, f Q = ∑ i ∈ I, f (P i) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ P.symm.injective h)]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    simp
  rw [hsum1]
  symm
  refine Finset.sum_bij (fun k _ ↦ I.orderEmbOfFin hI k)
    (fun k _ ↦ Finset.orderEmbOfFin_mem I hI k)
    (fun k₁ _ k₂ _ h ↦ (I.orderEmbOfFin hI).injective h)
    (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)
  have hmem : i ∈ Set.range (I.orderEmbOfFin hI) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, rfl⟩ := hmem
  exact ⟨k, Finset.mem_univ k, rfl⟩

private lemma sum_le_prefix_of_nonincreasing {f : (Fin 2 → ZMod 5) → ℝ}
    (hf_nonneg : ∀ Q, 0 ≤ f Q)
    {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i))
    (U : Finset (Fin 2 → ZMod 5)) {k : ℕ} (hk : k ≤ 25) (hUk : U.card ≤ k) :
    ∑ Q ∈ U, f Q ≤ ∑ j : Fin k, f (P ⟨j.val, by omega⟩) := by
  let m := U.card
  let I := U.image P.symm
  have hI : I.card = m := Finset.card_image_of_injective U P.symm.injective
  rw [sum_eq_sum_orderEmbOfFin P U hI]
  have h1 : ∑ j : Fin m, f (P (I.orderEmbOfFin hI j)) ≤
      ∑ j : Fin m, f (P ⟨j.val, by omega⟩) := by
    refine Finset.sum_le_sum fun j _ ↦ hP ⟨j.val, by omega⟩ (I.orderEmbOfFin hI j) ?_
    exact fin_le_orderEmbOfFin I hI j
  refine h1.trans ?_
  let emb : Fin m ↪ Fin k := ⟨Fin.castLE hUk, Fin.castLE_injective hUk⟩
  have h2 : ∑ j : Fin m, f (P ⟨j.val, by omega⟩) =
      ∑ j ∈ Finset.univ.map emb, f (P ⟨j.val, by omega⟩) := by
    rw [Finset.sum_map]
    rfl
  rw [h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ ↦ hf_nonneg (P ⟨j.val, by omega⟩))

end NonincreasingEnumeration

/-! ### 2. Coordinate Automorphisms and Fishy Function Helpers -/

section FishyHelpers

private lemma nat_add_one_le_ceil {x : ℝ} (n : ℕ) (hx : (n : ℝ) < x) :
    ((n + 1 : ℕ) : ℝ) ≤ (Int.ceil x : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ Int.ceil x := by
    rw [Int.le_ceil_iff]
    push_cast
    linarith
  exact_mod_cast h1

private lemma sum_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (X : Finset (Fin 2 → ZMod 5)) (hle : ∑ Q ∈ X, f Q ≤ 2.5) :
    ∑ Q ∈ X, f Q < 2.5 := by
  refine lt_of_le_of_ne hle fun heq ↦ hf.not_sum_eq_half_odd ⟨X, 5, ⟨2, rfl⟩, ?_⟩
  linarith

private lemma apply_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (Q : Fin 2 → ZMod 5) (hle : f Q ≤ 2.5) :
    f Q < 2.5 := by
  simpa using sum_lt_five_halves hf {Q} (by simpa using hle)

private lemma add_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P + Q) = 0 := by
  by_contra hne
  have hpos : 0 < f (P + Q) := lt_of_le_of_ne (hf.nonneg (P + Q)) (Ne.symm hne)
  have hceil := hf.add_ceil_le hP hQ hpos
  have h1 : (1 : ℝ) ≤ (Int.ceil (f (P + Q)) : ℝ) := by
    simpa using nat_add_one_le_ceil 0 (by simpa using hpos)
  linarith

private lemma sub_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P - Q) = 0 := by
  by_contra hne
  have hpos : 0 < f (P - Q) := lt_of_le_of_ne (hf.nonneg (P - Q)) (Ne.symm hne)
  have hceil := hf.sub_ceil_le hP hQ hpos
  have h1 : (1 : ℝ) ≤ (Int.ceil (f (P - Q)) : ℝ) := by
    simpa using nat_add_one_le_ceil 0 (by simpa using hpos)
  linarith

private lemma double_eq_zero_of_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) :
    f (2 • P) = 0 := by
  have hpos : 0 < f P := by linarith
  have hsum : 5 < f P + f P := by linarith
  have hadd := add_eq_zero_of_sum_gt_five hf hpos hpos hsum
  rwa [← two_nsmul] at hadd

private lemma zero_eq_zero_of_exists_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) :
    f 0 = 0 := by
  have hpos : 0 < f P := by linarith
  have hsum : 5 < f P + f P := by linarith
  have hsub := sub_eq_zero_of_sum_gt_five hf hpos hpos hsum
  rwa [sub_self] at hsub

private def mat2Equiv (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun v := vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  invFun w :=
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Δ := a * d - b * c
    vec2 (Δ⁻¹ * (d * w 0 - b * w 1)) (Δ⁻¹ * (-c * w 0 + a * w 1))
  map_add' u v := by
    ext i; fin_cases i
    · change a * (u 0 + v 0) + b * (u 1 + v 1) = (a * u 0 + b * u 1) + (a * v 0 + b * v 1); ring
    · change c * (u 0 + v 0) + d * (u 1 + v 1) = (c * u 0 + d * u 1) + (c * v 0 + d * v 1); ring
  map_smul' r v := by
    ext i; fin_cases i
    · change a * (r * v 0) + b * (r * v 1) = r * (a * v 0 + b * v 1); ring
    · change c * (r * v 0) + d * (r * v 1) = r * (c * v 0 + d * v 1); ring
  left_inv v := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc (a * d - b * c)⁻¹ * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 0) := by ring
        _ = v 0 := inv_mul_cancel_left₀ hdet (v 0)
    · calc (a * d - b * c)⁻¹ * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 1) := by ring
        _ = v 1 := inv_mul_cancel_left₀ hdet (v 1)
  right_inv w := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc a * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            b * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 0) := by ring
        _ = w 0 := inv_mul_cancel_left₀ hdet (w 0)
    · calc c * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            d * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 1) := by ring
        _ = w 1 := inv_mul_cancel_left₀ hdet (w 1)

private lemma support_comp_linearEquiv (f : (Fin 2 → ZMod 5) → ℝ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    Function.support (f ∘ e.symm) = e '' Function.support f := by
  ext Q
  simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
  constructor
  · intro h; exact ⟨e.symm Q, h, e.apply_symm_apply Q⟩
  · rintro ⟨P, hP, rfl⟩; simpa using hP

private lemma not_covered_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (f ∘ e.symm)) := by
  rw [support_comp_linearEquiv]
  intro h; apply hcov
  have himg : Function.support f = e.symm '' (e '' Function.support f) := by ext P; simp
  rw [himg]; exact h.linearEquiv e.symm

private lemma not_iso_fAlpha_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), (f ∘ e.symm) = fAlpha ∘ φ := by
  rintro ⟨φ, hφ⟩; apply halpha; refine ⟨e.trans φ, ?_⟩; ext Q; simpa using congr_fun hφ (e Q)

private lemma zmod5_three_distinct_ap :
    ∀ x₁ x₂ x₃ : ZMod 5, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      ∃ a b : ZMod 5, a ≠ 0 ∧
        (x₁ = b - a ∨ x₁ = b ∨ x₁ = b + a) ∧
        (x₂ = b - a ∨ x₂ = b ∨ x₂ = b + a) ∧
        (x₃ = b - a ∨ x₃ = b ∨ x₃ = b + a) := by
  decide

private lemma exists_linearEquiv_three_on_y_one {A : Set (Fin 2 → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 5 ≤ A.ncard) :
    ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      vec2 (-1) 1 ∈ e '' A ∧ vec2 0 1 ∈ e '' A ∧ vec2 1 1 ∈ e '' A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨L, hL, h0L, h3⟩ := three_collinear_of_isSumFree_fin_two hA hcard
  obtain ⟨φ, _, c, hc0, hL_coe⟩ :=
    isAffineLine_and_zero_notMem_iff_exists_linearMap_fin_two.mp ⟨hL, h0L⟩
  let S := A ∩ (L : Set (Fin 2 → ZMod 5))
  have hS3 : 3 ≤ S.ncard := h3
  obtain ⟨p₁, hp₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hS1 : 2 ≤ (S \ {p₁}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {p₁}).ncard ≠ 0)
  have hp₂₁ : p₂ ≠ p₁ := by simpa using hp₂.2
  have hS2 : 1 ≤ ((S \ {p₁}) \ {p₂}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem hp₂]; omega
  obtain ⟨p₃, hp₃⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {p₁}) \ {p₂}).ncard ≠ 0)
  have hp₃₁ : p₃ ≠ p₁ := by simpa using hp₃.1.2
  have hp₃₂ : p₃ ≠ p₂ := by simpa using hp₃.2
  let α : ZMod 5 := φ (vec2 1 0)
  let β : ZMod 5 := φ (vec2 0 1)
  have hφ_eq : ∀ v : Fin 2 → ZMod 5, φ v = α * v 0 + β * v 1 := fun v ↦ by
    have hv : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hp₁_L : φ p₁ = c := by
    have hmem : p₁ ∈ (L : Set _) := hp₁.2; rwa [hL_coe, Set.mem_ofPred_eq] at hmem
  have hp₂_L : φ p₂ = c := by
    have hmem : p₂ ∈ (L : Set _) := hp₂.1.2; rwa [hL_coe, Set.mem_ofPred_eq] at hmem
  have hp₃_L : φ p₃ = c := by
    have hmem : p₃ ∈ (L : Set _) := hp₃.1.1.2; rwa [hL_coe, Set.mem_ofPred_eq] at hmem
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h; push Not at h
    rw [hφ_eq p₁, h.1, h.2, zero_mul, zero_mul, add_zero] at hp₁_L
    exact hc0 hp₁_L.symm
  have he1_exists : ∃ e₁ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      ∀ p : Fin 2 → ZMod 5, φ p = c → (e₁ p) 1 = 1 := by
    rcases hαβ with hα | hβ
    · refine ⟨mat2Equiv 0 1 (c⁻¹ * α) (c⁻¹ * β) (by simp [inv_ne_zero hc0, hα]), fun p hp ↦ ?_⟩
      change c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = 1
      rw [show c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = c⁻¹ * φ p by rw [hφ_eq p]; ring,
        hp, inv_mul_cancel₀ hc0]
    · refine ⟨mat2Equiv 1 0 (c⁻¹ * α) (c⁻¹ * β) (by simp [inv_ne_zero hc0, hβ]), fun p hp ↦ ?_⟩
      change c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = 1
      rw [show c⁻¹ * α * p 0 + c⁻¹ * β * p 1 = c⁻¹ * φ p by rw [hφ_eq p]; ring,
        hp, inv_mul_cancel₀ hc0]
  obtain ⟨e₁, he₁⟩ := he1_exists
  have hq₁_1 : (e₁ p₁) 1 = 1 := he₁ p₁ hp₁_L
  have hq₂_1 : (e₁ p₂) 1 = 1 := he₁ p₂ hp₂_L
  have hq₃_1 : (e₁ p₃) 1 = 1 := he₁ p₃ hp₃_L
  have hq12 : (e₁ p₁) 0 ≠ (e₁ p₂) 0 := fun h ↦ hp₂₁.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [h, hq₁_1, hq₂_1]))
  have hq13 : (e₁ p₁) 0 ≠ (e₁ p₃) 0 := fun h ↦ hp₃₁.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [h, hq₁_1, hq₃_1]))
  have hq23 : (e₁ p₂) 0 ≠ (e₁ p₃) 0 := fun h ↦ hp₃₂.symm (e₁.injective (by
    ext i; fin_cases i <;> simp [h, hq₂_1, hq₃_1]))
  obtain ⟨a, b, ha0, hx₁, hx₂, hx₃⟩ :=
    zmod5_three_distinct_ap ((e₁ p₁) 0) ((e₁ p₂) 0) ((e₁ p₃) 0) hq12 hq13 hq23
  let e₂ := mat2Equiv a⁻¹ (-a⁻¹ * b) 0 1 (by simp [ha0])
  let e := e₁.trans e₂
  have he_map : ∀ q : Fin 2 → ZMod 5, q 1 = 1 →
      (q 0 = b - a ∨ q 0 = b ∨ q 0 = b + a) →
      e₂ q = vec2 (-1) 1 ∨ e₂ q = vec2 0 1 ∨ e₂ q = vec2 1 1 := by
    intro q hq1 hq0
    have h2 : (e₂ q) 1 = 1 := by change 0 * q 0 + 1 * q 1 = 1; rw [hq1]; ring
    rcases hq0 with h | h | h
    · left; ext i; fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = -1; rw [h, hq1]
        calc a⁻¹ * (b - a) + (-a⁻¹ * b) * 1 = -(a⁻¹ * a) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ ha0]
      · exact h2
    · right; left; ext i; fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = 0; rw [h, hq1]; ring
      · exact h2
    · right; right; ext i; fin_cases i
      · change a⁻¹ * q 0 + (-a⁻¹ * b) * q 1 = 1; rw [h, hq1]
        calc a⁻¹ * (b + a) + (-a⁻¹ * b) * 1 = a⁻¹ * a := by ring
          _ = 1 := inv_mul_cancel₀ ha0
      · exact h2
  have hc1 := he_map (e₁ p₁) hq₁_1 hx₁
  have hc2 := he_map (e₁ p₂) hq₂_1 hx₂
  have hc3 := he_map (e₁ p₃) hq₃_1 hx₃
  have he12 : e p₁ ≠ e p₂ := fun h ↦ hp₂₁.symm (e.injective h)
  have he13 : e p₁ ≠ e p₃ := fun h ↦ hp₃₁.symm (e.injective h)
  have he23 : e p₂ ≠ e p₃ := fun h ↦ hp₃₂.symm (e.injective h)
  have hin1 : e p₁ ∈ e '' A := ⟨p₁, hp₁.1, rfl⟩
  have hin2 : e p₂ ∈ e '' A := ⟨p₂, hp₂.1.1, rfl⟩
  have hin3 : e p₃ ∈ e '' A := ⟨p₃, hp₃.1.1.1, rfl⟩
  rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 <;>
    rcases hc3 with h3 | h3 | h3
  all_goals
    first
    | exact absurd (h1.trans h2.symm) he12
    | exact absurd (h1.trans h3.symm) he13
    | exact absurd (h2.trans h3.symm) he23
    | exact ⟨e, by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3,
        by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3,
        by first | exact h1 ▸ hin1 | exact h2 ▸ hin2 | exact h3 ▸ hin3⟩

end FishyHelpers

/-! ### 3. Top-5 and Top-6 Bounds (`lem_P4P5` and `lem_P4P5_subset`) -/

section TopFiveBounds

private lemma fAlpha_eq_five_of {P : Fin 2 → ZMod 5}
    (h : decide (P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1]) = true) :
    fAlpha P = 5 := by
  have h' : P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] := of_decide_eq_true h
  change (if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then (5 : ℝ) else _) = 5
  rw [ite_eq_left_of_eq_true _ _ (eq_true h')]

private lemma fAlpha_eq_two_of {P : Fin 2 → ZMod 5}
    (h1 : decide (P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1]) = false)
    (h2 : decide (P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1]) = true) :
    fAlpha P = 2 := by
  have h1' : ¬ (P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1]) :=
    of_decide_eq_false h1
  have h2' : P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1] :=
    of_decide_eq_true h2
  change (if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then (5 : ℝ)
    else if P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1] then 2 else 0) = 2
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_left_of_eq_true _ _ (eq_true h2')]

private lemma fAlpha_eq_zero_of {P : Fin 2 → ZMod 5}
    (h1 : decide (P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1]) = false)
    (h2 : decide (P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1]) = false) :
    fAlpha P = 0 := by
  have h1' : ¬ (P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1]) :=
    of_decide_eq_false h1
  have h2' : ¬ (P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1]) :=
    of_decide_eq_false h2
  change (if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then (5 : ℝ)
    else if P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1] then 2 else 0) = 0
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2')]

private lemma row0_and_midRow2_zero {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h0 : f 0 = 0)
    (hm11_pos : 0 < f (vec2 (-1) 1)) (h01_pos : 0 < f (vec2 0 1)) (hp11_pos : 0 < f (vec2 1 1))
    (h12 : 5 < f (vec2 (-1) 1) + f (vec2 0 1))
    (h13 : 5 < f (vec2 (-1) 1) + f (vec2 1 1))
    (h23 : 5 < f (vec2 0 1) + f (vec2 1 1)) :
    (∀ x : ZMod 5, f (vec2 x 0) = 0) ∧
      f (vec2 (-1) 2) = 0 ∧ f (vec2 0 2) = 0 ∧ f (vec2 1 2) = 0 := by
  have hm20 : f (vec2 (-2) 0) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf hm11_pos hp11_pos h13
    rwa [show vec2 (-1) 1 - vec2 1 1 = vec2 (-2) 0 by decide] at h
  have hm10 : f (vec2 (-1) 0) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf hm11_pos h01_pos h12
    rwa [show vec2 (-1) 1 - vec2 0 1 = vec2 (-1) 0 by decide] at h
  have h00 : f (vec2 0 0) = 0 := by rwa [show vec2 (0 : ZMod 5) 0 = 0 by decide]
  have h10 : f (vec2 1 0) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf h01_pos hm11_pos (by linarith)
    rwa [show vec2 0 1 - vec2 (-1) 1 = vec2 1 0 by decide] at h
  have h20 : f (vec2 2 0) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf hp11_pos hm11_pos (by linarith)
    rwa [show vec2 1 1 - vec2 (-1) 1 = vec2 2 0 by decide] at h
  have hm12 : f (vec2 (-1) 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf hm11_pos h01_pos h12
    rwa [show vec2 (-1) 1 + vec2 0 1 = vec2 (-1) 2 by decide] at h
  have h02 : f (vec2 0 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf hm11_pos hp11_pos h13
    rwa [show vec2 (-1) 1 + vec2 1 1 = vec2 0 2 by decide] at h
  have h12' : f (vec2 1 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf h01_pos hp11_pos h23
    rwa [show vec2 0 1 + vec2 1 1 = vec2 1 2 by decide] at h
  refine ⟨fun x ↦ ?_, hm12, h02, h12'⟩
  have hz5 : ∀ y : ZMod 5, y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases hz5 x with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma sum_univ_fin_two_eq_rows (g : (Fin 2 → ZMod 5) → ℝ) :
    ∑ Q : Fin 2 → ZMod 5, g Q =
      (g (vec2 (-2) 2) + g (vec2 (-1) 2) + g (vec2 0 2) + g (vec2 1 2) + g (vec2 2 2)) +
      (g (vec2 (-2) 1) + g (vec2 (-1) 1) + g (vec2 0 1) + g (vec2 1 1) + g (vec2 2 1)) +
      (g (vec2 (-2) 0) + g (vec2 (-1) 0) + g (vec2 0 0) + g (vec2 1 0) + g (vec2 2 0)) +
      (g (vec2 (-2) (-1)) + g (vec2 (-1) (-1)) + g (vec2 0 (-1)) +
        g (vec2 1 (-1)) + g (vec2 2 (-1))) +
      (g (vec2 (-2) (-2)) + g (vec2 (-1) (-2)) + g (vec2 0 (-2)) +
        g (vec2 1 (-2)) + g (vec2 2 (-2))) := by
  let pts : List (Fin 2 → ZMod 5) :=
    [vec2 (-2) 2, vec2 (-1) 2, vec2 0 2, vec2 1 2, vec2 2 2,
     vec2 (-2) 1, vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 2 1,
     vec2 (-2) 0, vec2 (-1) 0, vec2 0 0, vec2 1 0, vec2 2 0,
     vec2 (-2) (-1), vec2 (-1) (-1), vec2 0 (-1), vec2 1 (-1), vec2 2 (-1),
     vec2 (-2) (-2), vec2 (-1) (-2), vec2 0 (-2), vec2 1 (-2), vec2 2 (-2)]
  have hnd : pts.Nodup := by decide
  have huniv : Finset.univ = pts.toFinset := by decide
  rw [huniv, List.sum_toFinset _ hnd]
  dsimp only [pts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma zmod5_pair_split_20 :
    ∀ Q : Fin 2 → ZMod 5,
      Q ∉ ({vec2 (-1) 1, vec2 0 1, vec2 (-1) (-2), vec2 0 (-1), vec2 1 (-1)} : Finset _) →
      Q ∈ ({vec2 (-2) 0, vec2 (-1) 0, vec2 0 0, vec2 1 0, vec2 2 0,
        vec2 (-2) 2, vec2 (-1) 2, vec2 0 2, vec2 1 2, vec2 2 2, vec2 1 1,
        vec2 0 (-2), vec2 2 (-2), vec2 (-2) 1, vec2 2 1, vec2 (-2) (-1),
        vec2 (-1) (-1), vec2 2 (-1), vec2 (-2) (-2), vec2 1 (-2)} : Finset _) := by
  decide

private lemma zmod5_pair_split_17 :
    ∀ Q : Fin 2 → ZMod 5,
      Q ∉ ({vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)} : Finset _) →
      Q ∉ ({vec2 1 1, vec2 2 2, vec2 (-2) (-2), vec2 (-1) (-1)} : Finset _) →
      Q ∈ ({vec2 (-2) 0, vec2 (-1) 0, vec2 0 0, vec2 1 0, vec2 2 0,
        vec2 (-2) 2, vec2 (-1) 2, vec2 0 2, vec2 1 2,
        vec2 (-1) (-2), vec2 0 (-2), vec2 1 (-2), vec2 2 (-2),
        vec2 2 1, vec2 (-2) 1, vec2 2 (-1), vec2 (-2) (-1)} : Finset _) := by
  decide

private lemma zmod5_phi_zero_cond1 :
    ∀ Q : Fin 2 → ZMod 5,
      Q ∉ ({vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)} : Finset _) →
      Q ∉ ({vec2 1 1, vec2 2 2, vec2 (-2) (-2), vec2 (-1) (-1)} : Finset _) →
      decide (vec2 (-Q 0) (Q 0 + Q 1) = ![1, 0] ∨ vec2 (-Q 0) (Q 0 + Q 1) = ![-1, 0] ∨
        vec2 (-Q 0) (Q 0 + Q 1) = ![0, 1] ∨ vec2 (-Q 0) (Q 0 + Q 1) = ![0, -1]) = false := by
  decide

private lemma zmod5_phi_zero_cond2 :
    ∀ Q : Fin 2 → ZMod 5,
      Q ∉ ({vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)} : Finset _) →
      Q ∉ ({vec2 1 1, vec2 2 2, vec2 (-2) (-2), vec2 (-1) (-1)} : Finset _) →
      decide (vec2 (-Q 0) (Q 0 + Q 1) = ![-1, 2] ∨ vec2 (-Q 0) (Q 0 + Q 1) = ![2, 1] ∨
        vec2 (-Q 0) (Q 0 + Q 1) = ![1, -2] ∨ vec2 (-Q 0) (Q 0 + Q 1) = ![-2, -1]) = false := by
  decide

private lemma lem_P4P5_normalized {f : (Fin 2 → ZMod 5) → ℝ}
    {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i))
    (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (hgt5 : 5 < f (P 3) + f (P 4))
    (hm11 : vec2 (-1) 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)))
    (h01 : vec2 0 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)))
    (hp11 : vec2 1 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)))
    (h22 : 0 < f (vec2 2 2)) :
    False := by
  let S : Finset (Fin 2 → ZMod 5) := {P 0, P 1, P 2, P 3, P 4}
  let T : Finset (Fin 2 → ZMod 5) := {P 0, P 1, P 2, P 3}
  have mem_S_of_mem_T : ∀ Q ∈ T, Q ∈ S := fun Q hQ ↦ by
    simp only [T, S, mem_insert, mem_singleton] at hQ ⊢
    rcases hQ with rfl | rfl | rfl | rfl <;> simp
  have hP4_pos : 0 < f (P 4) := by have := hf.le_five (P 3); linarith
  have hP3_gt : 2.5 < f (P 3) := by have := hP 3 4 (by decide); linarith
  have hT_ge : ∀ Q ∈ T, f (P 3) ≤ f Q := fun Q hQ ↦ by
    simp only [T, mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hP 0 3 (by decide)
    · exact hP 1 3 (by decide)
    · exact hP 2 3 (by decide)
    · exact le_rfl
  have hS_ge : ∀ Q ∈ S, f (P 4) ≤ f Q := fun Q hQ ↦ by
    simp only [S, mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact hP 0 4 (by decide)
    · exact hP 1 4 (by decide)
    · exact hP 2 4 (by decide)
    · exact hP 3 4 (by decide)
    · exact le_rfl
  have hT_gt : ∀ Q ∈ T, 2.5 < f Q := fun Q hQ ↦ lt_of_lt_of_le hP3_gt (hT_ge Q hQ)
  have hS_pos : ∀ Q ∈ S, 0 < f Q := fun Q hQ ↦ lt_of_lt_of_le hP4_pos (hS_ge Q hQ)
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf hP3_gt
  have hdouble : ∀ Q ∈ T, f (2 • Q) = 0 :=
    fun Q hQ ↦ double_eq_zero_of_gt_five_halves hf (hT_gt Q hQ)
  have hneg2 : ∀ Q ∈ T, -2 • Q ∉ T := fun Q hQ hn2Q ↦ by
    have hz5 : ∀ x : ZMod 5, (2 : ℕ) • ((-2 : ℤ) • x) = x := by decide
    have h1 : (2 : ℕ) • ((-2 : ℤ) • Q) = Q := funext fun i ↦ hz5 (Q i)
    have hzero := hdouble (-2 • Q) hn2Q
    rw [h1] at hzero
    linarith [hT_gt Q hQ]
  have hpair_zero : ∀ Q ∈ T, ∀ R ∈ S, Q ≠ R →
      f (Q + R) = 0 ∧ f (Q - R) = 0 ∧ f (R - Q) = 0 := by
    intro Q hQ R hR _
    have hQpos : 0 < f Q := by linarith [hT_gt Q hQ]
    have hRpos : 0 < f R := hS_pos R hR
    have hsum5 : 5 < f Q + f R := by linarith [hT_ge Q hQ, hS_ge R hR]
    exact ⟨add_eq_zero_of_sum_gt_five hf hQpos hRpos hsum5,
      sub_eq_zero_of_sum_gt_five hf hQpos hRpos hsum5,
      sub_eq_zero_of_sum_gt_five hf hRpos hQpos (by linarith)⟩
  have hp11_not_T : vec2 1 1 ∉ T := fun hmem ↦ by
    have h2 : (2 : ℕ) • vec2 (1 : ZMod 5) 1 = vec2 2 2 := by decide
    have hz := hdouble (vec2 1 1) hmem
    rw [h2] at hz; linarith
  have hp11_eq_P4 : vec2 1 1 = P 4 := by
    have hmem : vec2 1 1 ∈ S := hp11
    simp only [S, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exact absurd (h ▸ mem_insert_self _ _) hp11_not_T
    · exact absurd (h ▸ mem_insert_of_mem (mem_insert_self _ _)) hp11_not_T
    · exact absurd (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hp11_not_T
    · exact absurd (h ▸ mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_singleton_self _)))) hp11_not_T
    · exact h
  have mem_T_of_mem_S_ne : ∀ Q ∈ S, Q ≠ vec2 1 1 → Q ∈ T := fun Q hQ hne ↦ by
    simp only [S, mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · exact absurd hp11_eq_P4.symm hne
  have hm11_T : vec2 (-1) 1 ∈ T := mem_T_of_mem_S_ne _ hm11 (by decide)
  have h01_T : vec2 0 1 ∈ T := mem_T_of_mem_S_ne _ h01 (by decide)
  have hm11_pos : 0 < f (vec2 (-1) 1) := hS_pos _ hm11
  have h01_pos : 0 < f (vec2 0 1) := hS_pos _ h01
  have hp11_pos : 0 < f (vec2 1 1) := hS_pos _ hp11
  have h12_5 : 5 < f (vec2 (-1) 1) + f (vec2 0 1) := by
    linarith [hT_gt _ hm11_T, hT_gt _ h01_T]
  have h13_5 : 5 < f (vec2 (-1) 1) + f (vec2 1 1) := by
    have h1 := hT_ge _ hm11_T
    have h2 : f (vec2 1 1) = f (P 4) := congrArg f hp11_eq_P4
    linarith
  have h23_5 : 5 < f (vec2 0 1) + f (vec2 1 1) := by
    have h1 := hT_ge _ h01_T
    have h2 : f (vec2 1 1) = f (P 4) := congrArg f hp11_eq_P4
    linarith
  obtain ⟨hrow0, hm12, h02, h12⟩ :=
    row0_and_midRow2_zero hf h0 hm11_pos h01_pos hp11_pos h12_5 h13_5 h23_5
  have hm22 : f (vec2 (-2) 2) = 0 := by
    have h1 := hdouble _ hm11_T
    rwa [show (2 : ℕ) • vec2 (-1) 1 = vec2 (-2) 2 by decide] at h1
  have hnotT_of_zero : ∀ Q : Fin 2 → ZMod 5, f Q = 0 → Q ∉ T := fun Q hQ0 hQT ↦
    by linarith [hT_gt Q hQT]
  have h22_not_T : vec2 2 2 ∉ T := fun hmem ↦ by
    have h1 := (hpair_zero _ hmem _ hp11 (by decide)).2.1
    rw [show vec2 2 2 - vec2 1 1 = vec2 1 1 by decide] at h1; linarith
  have h0m2_not_T : vec2 0 (-2) ∉ T := by
    have h1 := hneg2 _ h01_T
    rwa [show (-2 : ℤ) • vec2 0 1 = vec2 0 (-2) by decide] at h1
  have h2m2_not_T : vec2 2 (-2) ∉ T := by
    have h1 := hneg2 _ hm11_T
    rwa [show (-2 : ℤ) • vec2 (-1) 1 = vec2 2 (-2) by decide] at h1
  have not_T_of_22 : ∀ Q R : Fin 2 → ZMod 5, R ∈ S → Q ≠ R →
      (Q + R = vec2 2 2 ∨ Q - R = vec2 2 2 ∨ R - Q = vec2 2 2) → Q ∉ T := by
    intro Q R hR hne h22_eq hQT
    have hp := hpair_zero Q hQT R hR hne
    rcases h22_eq with h | h | h
    · rw [h] at hp; linarith [hp.1]
    · rw [h] at hp; linarith [hp.2.1]
    · rw [h] at hp; linarith [hp.2.2]
  have hm21_not_T := not_T_of_22 (vec2 (-2) 1) _ hm11 (by decide) (Or.inl (by decide))
  have h21_not_T := not_T_of_22 (vec2 2 1) _ h01 (by decide) (Or.inl (by decide))
  have hm1m1_not_T :=
    not_T_of_22 (vec2 (-1) (-1)) _ hp11 (by decide) (Or.inr (Or.inr (by decide)))
  have hm2m2_not_T :=
    not_T_of_22 (vec2 (-2) (-2)) _ hp11 (by decide) (Or.inr (Or.inl (by decide)))
  have h1m2_not_T := not_T_of_22 (vec2 1 (-2)) _ hm11 (by decide) (Or.inr (Or.inl (by decide)))
  have hm2m1_not_T : vec2 (-2) (-1) ∉ T := fun h ↦
    not_T_of_22 (vec2 0 1) _ (mem_S_of_mem_T _ h) (by decide)
      (Or.inr (Or.inl (by decide))) h01_T
  have h2m1_not_T : vec2 2 (-1) ∉ T := fun h ↦
    not_T_of_22 (vec2 (-1) 1) _ (mem_S_of_mem_T _ h) (by decide)
      (Or.inr (Or.inl (by decide))) hm11_T
  have hT_sub5 : T ⊆ {vec2 (-1) 1, vec2 0 1, vec2 (-1) (-2), vec2 0 (-1), vec2 1 (-1)} := by
    intro Q hQT
    by_contra hnot
    have hex := zmod5_pair_split_20 Q hnot
    simp only [mem_insert, mem_singleton] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hnotT_of_zero _ (hrow0 _) hQT
      | exact hnotT_of_zero _ hm22 hQT
      | exact hnotT_of_zero _ hm12 hQT
      | exact hnotT_of_zero _ h02 hQT
      | exact hnotT_of_zero _ h12 hQT
      | exact h22_not_T hQT
      | exact hp11_not_T hQT
      | exact h0m2_not_T hQT
      | exact h2m2_not_T hQT
      | exact hm21_not_T hQT
      | exact h21_not_T hQT
      | exact hm2m1_not_T hQT
      | exact hm1m1_not_T hQT
      | exact h2m1_not_T hQT
      | exact hm2m2_not_T hQT
      | exact h1m2_not_T hQT
  have hT_card : T.card = 4 := by
    have himg : ({0, 1, 2, 3} : Finset (Fin 25)).image P = T := by ext Q; simp [T]
    rw [← himg, Finset.card_image_of_injective _ P.injective]; decide
  by_cases hm1m2_T : vec2 (-1) (-2) ∈ T
  · have hm1m2_S : vec2 (-1) (-2) ∈ S := mem_S_of_mem_T _ hm1m2_T
    have h0m1_zero : f (vec2 0 (-1)) = 0 := by
      have h1 := (hpair_zero _ hm1m2_T _ hp11 (by decide)).1
      rwa [show vec2 (-1) (-2) + vec2 1 1 = vec2 0 (-1) by decide] at h1
    have hT_sub4 : T ⊆ {vec2 (-1) 1, vec2 0 1, vec2 (-1) (-2), vec2 1 (-1)} := fun Q hQ ↦ by
      have hmem := hT_sub5 hQ
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hQ (hnotT_of_zero _ h0m1_zero)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hT_eq : T = {vec2 (-1) 1, vec2 0 1, vec2 (-1) (-2), vec2 1 (-1)} :=
      Finset.eq_of_subset_of_card_le hT_sub4 (by rw [hT_card]; exact card_le_four)
    have h1m1_T : vec2 1 (-1) ∈ T := by rw [hT_eq]; simp
    have h21_zero : f (vec2 2 1) = 0 := by
      have h1 := (hpair_zero _ h1m1_T _ hm1m2_S (by decide)).2.1
      rwa [show vec2 1 (-1) - vec2 (-1) (-2) = vec2 2 1 by decide] at h1
    have h1m2_zero : f (vec2 1 (-2)) = 0 := by
      have h1 := (hpair_zero _ h01_T _ hm1m2_S (by decide)).2.1
      rwa [show vec2 0 1 - vec2 (-1) (-2) = vec2 1 (-2) by decide] at h1
    have hm2m1_zero : f (vec2 (-2) (-1)) = 0 := by
      have h1 := (hpair_zero _ hm11_T _ hm1m2_S (by decide)).1
      rwa [show vec2 (-1) 1 + vec2 (-1) (-2) = vec2 (-2) (-1) by decide] at h1
    have hm21_zero : f (vec2 (-2) 1) = 0 := by
      have h1 := hdouble _ hm1m2_T
      rwa [show (2 : ℕ) • vec2 (-1) (-2) = vec2 (-2) 1 by decide] at h1
    have h2m2_zero : f (vec2 2 (-2)) = 0 := by
      have h1 := hdouble _ h1m1_T
      rwa [show (2 : ℕ) • vec2 1 (-1) = vec2 2 (-2) by decide] at h1
    have hm1m1_zero : f (vec2 (-1) (-1)) = 0 := by
      have h1 := (hpair_zero _ h01_T _ hm1m2_S (by decide)).1
      rwa [show vec2 0 1 + vec2 (-1) (-2) = vec2 (-1) (-1) by decide] at h1
    apply hcov
    rw [coveredByThreeParallelLines_iff_exists_linearMap]
    let ψ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      { toFun := fun Q ↦ Q 0 - 2 * Q 1
        map_add' := fun Q₁ Q₂ ↦ by simp; ring
        map_smul' := fun a Q ↦ by simp; ring }
    refine ⟨ψ, fun c ↦ ⟨vec2 c 0, by simp [ψ]⟩, 2, 3, 4, fun Q hQ ↦ ?_⟩
    rw [Function.mem_support] at hQ
    have hnot0 : ψ Q ≠ 0 := fun hψ ↦ by
      have hcases : ∀ R : Fin 2 → ZMod 5, R 0 - 2 * R 1 = 0 →
          R = vec2 0 0 ∨ R = vec2 2 1 ∨ R = vec2 (-1) 2 ∨
          R = vec2 1 (-2) ∨ R = vec2 (-2) (-1) := by decide
      rcases hcases Q hψ with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hQ (hrow0 _) | exact hQ h21_zero | exact hQ hm12 |
          exact hQ h1m2_zero | exact hQ hm2m1_zero
    have hnot1 : ψ Q ≠ 1 := fun hψ ↦ by
      have hcases : ∀ R : Fin 2 → ZMod 5, R 0 - 2 * R 1 = 1 →
          R = vec2 1 0 ∨ R = vec2 (-2) 1 ∨ R = vec2 0 2 ∨
          R = vec2 2 (-2) ∨ R = vec2 (-1) (-1) := by decide
      rcases hcases Q hψ with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hQ (hrow0 _) | exact hQ hm21_zero | exact hQ h02 |
          exact hQ h2m2_zero | exact hQ hm1m1_zero
    have hz5 : ∀ x : ZMod 5, x ≠ 0 → x ≠ 1 → x = 2 ∨ x = 3 ∨ x = 4 := by decide
    exact hz5 (ψ Q) hnot0 hnot1
  · have hT_sub4 : T ⊆ {vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)} := fun Q hQ ↦ by
      have hmem := hT_sub5 hQ
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hQ hm1m2_T
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hT_eq : T = {vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)} :=
      Finset.eq_of_subset_of_card_le hT_sub4 (by rw [hT_card]; exact card_le_four)
    have h0m1_T : vec2 0 (-1) ∈ T := by rw [hT_eq]; simp
    have h1m1_T : vec2 1 (-1) ∈ T := by rw [hT_eq]; simp
    have h0m1_S : vec2 0 (-1) ∈ S := mem_S_of_mem_T _ h0m1_T
    have h1m1_S : vec2 1 (-1) ∈ S := mem_S_of_mem_T _ h1m1_T
    have hm1m2_zero : f (vec2 (-1) (-2)) = 0 := by
      have h1 := (hpair_zero _ h0m1_T _ hp11 (by decide)).2.1
      rwa [show vec2 0 (-1) - vec2 1 1 = vec2 (-1) (-2) by decide] at h1
    have h0m2_zero : f (vec2 0 (-2)) = 0 := by
      have h1 := hdouble _ h0m1_T
      rwa [show (2 : ℕ) • vec2 0 (-1) = vec2 0 (-2) by decide] at h1
    have h1m2_zero : f (vec2 1 (-2)) = 0 := by
      have h1 := (hpair_zero _ h0m1_T _ h1m1_S (by decide)).1
      rwa [show vec2 0 (-1) + vec2 1 (-1) = vec2 1 (-2) by decide] at h1
    have h2m2_zero : f (vec2 2 (-2)) = 0 := by
      have h1 := hdouble _ h1m1_T
      rwa [show (2 : ℕ) • vec2 1 (-1) = vec2 2 (-2) by decide] at h1
    have hpair_le5 : ∀ A B : Fin 2 → ZMod 5, A - B = vec2 2 2 → f A + f B ≤ 5 := by
      intro A B hAB
      by_cases hApos : 0 < f A
      · by_cases hBpos : 0 < f B
        · have hceil := hf.sub_ceil_le hApos hBpos (hAB ▸ h22)
          have h1 : (1 : ℝ) ≤ (Int.ceil (f (A - B)) : ℝ) := by
            simpa using nat_add_one_le_ceil 0 (by simpa using (hAB ▸ h22))
          linarith
        · have hB0 : f B = 0 := le_antisymm (not_lt.mp hBpos) (hf.nonneg B)
          linarith [hf.le_five A]
      · have hA0 : f A = 0 := le_antisymm (not_lt.mp hApos) (hf.nonneg A)
        linarith [hf.le_five B]
    have hb1 : f (vec2 2 1) + f (vec2 0 (-1)) ≤ 5 := hpair_le5 _ _ (by decide)
    have hb2 : f (vec2 (-2) 1) + f (vec2 1 (-1)) ≤ 5 := hpair_le5 _ _ (by decide)
    have hb3 : f (vec2 (-1) 1) + f (vec2 2 (-1)) ≤ 5 := hpair_le5 _ _ (by decide)
    have hb4 : f (vec2 0 1) + f (vec2 (-2) (-1)) ≤ 5 := hpair_le5 _ _ (by decide)
    have h22_smul : (2 : ℕ) • vec2 (1 : ZMod 5) 1 = vec2 2 2 := by decide
    have hn22_smul : (-2 : ℤ) • vec2 (1 : ZMod 5) 1 = vec2 (-2) (-2) := by decide
    have hn11_neg : -vec2 (1 : ZMod 5) 1 = vec2 (-1) (-1) := by decide
    have hped := lem_pedantic hf hp11_pos (h22_smul ▸ h22)
    rw [h22_smul, hn22_smul, hn11_neg] at hped
    have hsum_ge : 28 ≤ ∑ Q : Fin 2 → ZMod 5, f Q := hf.sum_univ_ge
    rw [sum_univ_fin_two_eq_rows, hrow0 (-2), hrow0 (-1), hrow0 0, hrow0 1, hrow0 2] at hsum_ge
    have hsum_eq28 :
        f (vec2 (-2) (-2)) + f (vec2 (-1) (-1)) + f (vec2 1 1) + f (vec2 2 2) = 8 := by
      linarith
    obtain ⟨h_m2m2, h_m1m1, h_11, h_22⟩ := hped.2 hsum_eq28
    have h_21_0m1 : f (vec2 2 1) + f (vec2 0 (-1)) = 5 := by linarith
    have h_m21_1m1 : f (vec2 (-2) 1) + f (vec2 1 (-1)) = 5 := by linarith
    have h_m11_2m1 : f (vec2 (-1) 1) + f (vec2 2 (-1)) = 5 := by linarith
    have h_01_m2m1 : f (vec2 0 1) + f (vec2 (-2) (-1)) = 5 := by linarith
    have hzero_of_diff22 : ∀ A B : Fin 2 → ZMod 5,
        (A - B = vec2 2 2 ∨ B - A = vec2 2 2) → 0 < f B → f A + f B = 5 → f A = 0 := by
      intro A B hAB hBpos hAB5
      by_contra hAne
      have hApos : 0 < f A := lt_of_le_of_ne (hf.nonneg A) (Ne.symm hAne)
      have hceil2 : (Int.ceil (2 : ℝ) : ℝ) = 2 := by norm_num
      rcases hAB with h | h
      · have hceil := hf.sub_ceil_le hApos hBpos (h ▸ h22)
        rw [h, h_22, hceil2] at hceil; linarith
      · have hceil := hf.sub_ceil_le hBpos hApos (h ▸ h22)
        rw [h, h_22, hceil2] at hceil; linarith
    have h21_zero := hzero_of_diff22 (vec2 2 1) (vec2 0 (-1))
      (Or.inl (by decide)) (by linarith [hT_gt _ h0m1_T]) h_21_0m1
    have hm21_zero := hzero_of_diff22 (vec2 (-2) 1) (vec2 1 (-1))
      (Or.inl (by decide)) (by linarith [hT_gt _ h1m1_T]) h_m21_1m1
    have h2m1_zero := hzero_of_diff22 (vec2 2 (-1)) (vec2 (-1) 1)
      (Or.inr (by decide)) (by linarith [hT_gt _ hm11_T]) (by linarith)
    have hm2m1_zero := hzero_of_diff22 (vec2 (-2) (-1)) (vec2 0 1)
      (Or.inr (by decide)) (by linarith [hT_gt _ h01_T]) (by linarith)
    have h_0m1 : f (vec2 0 (-1)) = 5 := by linarith
    have h_1m1 : f (vec2 1 (-1)) = 5 := by linarith
    have h_m11 : f (vec2 (-1) 1) = 5 := by linarith
    have h_01 : f (vec2 0 1) = 5 := by linarith
    let φ := mat2Equiv (-1) 0 1 1 (by decide)
    apply halpha
    refine ⟨φ, ?_⟩
    ext Q
    let U5 : Finset (Fin 2 → ZMod 5) := {vec2 (-1) 1, vec2 0 1, vec2 0 (-1), vec2 1 (-1)}
    let U2 : Finset (Fin 2 → ZMod 5) := {vec2 1 1, vec2 2 2, vec2 (-2) (-2), vec2 (-1) (-1)}
    by_cases hQ5 : Q ∈ U5
    · simp only [U5, mem_insert, mem_singleton] at hQ5
      rcases hQ5 with rfl | rfl | rfl | rfl <;>
        first
        | (rw [h_m11]; exact (fAlpha_eq_five_of (by decide)).symm)
        | (rw [h_01]; exact (fAlpha_eq_five_of (by decide)).symm)
        | (rw [h_0m1]; exact (fAlpha_eq_five_of (by decide)).symm)
        | (rw [h_1m1]; exact (fAlpha_eq_five_of (by decide)).symm)
    · by_cases hQ2 : Q ∈ U2
      · simp only [U2, mem_insert, mem_singleton] at hQ2
        rcases hQ2 with rfl | rfl | rfl | rfl <;>
          first
          | (rw [h_11]; exact (fAlpha_eq_two_of (by decide) (by decide)).symm)
          | (rw [h_22]; exact (fAlpha_eq_two_of (by decide) (by decide)).symm)
          | (rw [h_m2m2]; exact (fAlpha_eq_two_of (by decide) (by decide)).symm)
          | (rw [h_m1m1]; exact (fAlpha_eq_two_of (by decide) (by decide)).symm)
      · have hzeroQ : f Q = 0 := by
          have hex := zmod5_pair_split_17 Q hQ5 hQ2
          simp only [mem_insert, mem_singleton] at hex
          rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact hrow0 _
            | exact hm22
            | exact hm12
            | exact h02
            | exact h12
            | exact hm1m2_zero
            | exact h0m2_zero
            | exact h1m2_zero
            | exact h2m2_zero
            | exact h21_zero
            | exact hm21_zero
            | exact h2m1_zero
            | exact hm2m1_zero
        have hphi_eq : φ Q = vec2 (-Q 0) (Q 0 + Q 1) := by
          ext i; fin_cases i <;> simp [φ, mat2Equiv]
        change f Q = fAlpha (φ Q)
        rw [hzeroQ, hphi_eq]
        exact (fAlpha_eq_zero_of (zmod5_phi_zero_cond1 Q hQ5 hQ2)
          (zmod5_phi_zero_cond2 Q hQ5 hQ2)).symm

private lemma lem_P4P5_three_on_y1 {f : (Fin 2 → ZMod 5) → ℝ}
    {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i))
    (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (hgt5 : 5 < f (P 3) + f (P 4))
    (hm11 : vec2 (-1) 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)))
    (h01 : vec2 0 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)))
    (hp11 : vec2 1 1 ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5))) :
    False := by
  have hrow2_or : 0 < f (vec2 2 2) ∨ 0 < f (vec2 (-2) 2) := by
    by_contra hzero2
    push Not at hzero2
    have h22_0 : f (vec2 2 2) = 0 := le_antisymm hzero2.1 (hf.nonneg _)
    have hm22_0 : f (vec2 (-2) 2) = 0 := le_antisymm hzero2.2 (hf.nonneg _)
    have hP3_gt : 2.5 < f (P 3) := by have := hP 3 4 (by decide); linarith
    have hP4_pos : 0 < f (P 4) := by have := hf.le_five (P 3); linarith
    have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf hP3_gt
    have hex_idx : ∀ A ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)),
        ∃ i : Fin 25, i ≤ 4 ∧ P i = A := fun A hA ↦ by
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    have hpos_of_mem : ∀ A ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)),
        0 < f A := fun A hA ↦ by
      obtain ⟨i, hi4, rfl⟩ := hex_idx A hA
      exact lt_of_lt_of_le hP4_pos (hP i 4 hi4)
    have hpair5_of_mem : ∀ A B : Fin 2 → ZMod 5,
        A ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset _) →
        B ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset _) → A ≠ B →
        5 < f A + f B := fun A B hA hB hne ↦ by
      obtain ⟨i, hi4, rfl⟩ := hex_idx A hA
      obtain ⟨j, hj4, rfl⟩ := hex_idx B hB
      have hij : i ≠ j := fun h ↦ hne (congrArg P h)
      rcases lt_or_gt_of_ne hij with h | h
      · have hi3 : i ≤ 3 := by omega
        linarith [hP i 3 hi3, hP j 4 hj4]
      · have hj3 : j ≤ 3 := by omega
        linarith [hP i 4 hi4, hP j 3 hj3]
    obtain ⟨hrow0, hm12, h02, h12⟩ := row0_and_midRow2_zero hf h0
      (hpos_of_mem _ hm11) (hpos_of_mem _ h01) (hpos_of_mem _ hp11)
      (hpair5_of_mem _ _ hm11 h01 (by decide))
      (hpair5_of_mem _ _ hm11 hp11 (by decide))
      (hpair5_of_mem _ _ h01 hp11 (by decide))
    apply hcov
    rw [coveredByThreeParallelLines_iff_exists_linearMap]
    refine ⟨LinearMap.proj 1, fun c ↦ ⟨vec2 0 c, rfl⟩, -2, -1, 1, fun Q hQ ↦ ?_⟩
    rw [Function.mem_support] at hQ
    have hnot0 : Q 1 ≠ 0 := fun hy ↦ by
      have hcases : ∀ R : Fin 2 → ZMod 5, R 1 = 0 →
          R = vec2 (-2) 0 ∨ R = vec2 (-1) 0 ∨ R = vec2 0 0 ∨
          R = vec2 1 0 ∨ R = vec2 2 0 := by decide
      rcases hcases Q hy with rfl | rfl | rfl | rfl | rfl <;> exact hQ (hrow0 _)
    have hnot2 : Q 1 ≠ 2 := fun hy ↦ by
      have hcases : ∀ R : Fin 2 → ZMod 5, R 1 = 2 →
          R = vec2 (-2) 2 ∨ R = vec2 (-1) 2 ∨ R = vec2 0 2 ∨
          R = vec2 1 2 ∨ R = vec2 2 2 := by decide
      rcases hcases Q hy with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hQ hm22_0 | exact hQ hm12 | exact hQ h02 | exact hQ h12 | exact hQ h22_0
    have hz5 : ∀ y : ZMod 5, y ≠ 0 → y ≠ 2 → y = -2 ∨ y = -1 ∨ y = 1 := by decide
    exact hz5 (Q 1) hnot0 hnot2
  rcases hrow2_or with h22_pos | hm22_pos
  · exact lem_P4P5_normalized hP hf hcov halpha hgt5 hm11 h01 hp11 h22_pos
  · let erefl := mat2Equiv (-1) 0 0 1 (by decide)
    let f₂ := f ∘ erefl.symm
    let P₂ := P.trans erefl.toEquiv
    have hmem2 : ∀ v : Fin 2 → ZMod 5,
        v ∈ ({P 0, P 1, P 2, P 3, P 4} : Finset (Fin 2 → ZMod 5)) →
        erefl v ∈ ({P₂ 0, P₂ 1, P₂ 2, P₂ 3, P₂ 4} : Finset (Fin 2 → ZMod 5)) := fun v hv ↦ by
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [P₂, Equiv.trans_apply]
    have h22_2 : 0 < f₂ (vec2 2 2) := by
      have heq : erefl.symm (vec2 2 2) = vec2 (-2) 2 := by
        apply erefl.injective; rw [erefl.apply_symm_apply]; decide
      simpa [f₂, heq] using hm22_pos
    exact lem_P4P5_normalized (P := P₂)
      (fun i j hij ↦ by simpa [f₂, P₂] using hP i j hij)
      (hf.comp_linearEquiv erefl.symm) (not_covered_comp hcov erefl)
      (not_iso_fAlpha_comp halpha erefl) (by simpa [f₂, P₂] using hgt5)
      ((by decide : erefl (vec2 1 1) = vec2 (-1) 1) ▸ hmem2 _ hp11)
      ((by decide : erefl (vec2 0 1) = vec2 0 1) ▸ hmem2 _ h01)
      ((by decide : erefl (vec2 (-1) 1) = vec2 1 1) ▸ hmem2 _ hm11) h22_2

/-- If $f$ is a fishy function whose support cannot be covered by three parallel lines and $f$ is
not linearly equivalent to $f_\alpha$, then for any nonincreasing enumeration $P$ of $f$,
$f(P_3) + f(P_4) \le 5$, the top $5$ values sum to at most $20$, and the top $6$ values sum to
strictly less than $22.5$. -/
theorem lem_P4P5 {f : (Fin 2 → ZMod 5) → ℝ}
    {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i))
    (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ) :
    f (P 3) + f (P 4) ≤ 5 ∧
      (∑ i : Fin 5, f (P ⟨i, by omega⟩)) ≤ 20 ∧
      (∑ i : Fin 6, f (P ⟨i, by omega⟩)) < 22.5 := by
  have h34 : f (P 3) + f (P 4) ≤ 5 := by
    by_contra hgt
    push Not at hgt
    let S : Finset (Fin 2 → ZMod 5) := {P 0, P 1, P 2, P 3, P 4}
    have hP4_pos : 0 < f (P 4) := by have := hf.le_five (P 3); linarith
    have hP3_gt : 2.5 < f (P 3) := by have := hP 3 4 (by decide); linarith
    have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf hP3_gt
    have mem_S_of_le4 : ∀ k : Fin 25, k ≤ 4 → P k ∈ S := fun k hk ↦ by
      fin_cases k <;> simp_all [S]
    have hS_pos : ∀ Q ∈ S, 0 < f Q := fun Q hQ ↦ by
      simp only [S, mem_insert, mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl
      · exact lt_of_lt_of_le hP4_pos (hP 0 4 (by decide))
      · exact lt_of_lt_of_le hP4_pos (hP 1 4 (by decide))
      · exact lt_of_lt_of_le hP4_pos (hP 2 4 (by decide))
      · exact lt_of_lt_of_le hP4_pos (hP 3 4 (by decide))
      · exact hP4_pos
    have hS_sf : (S : Set (Fin 2 → ZMod 5)).IsSumFree := by
      intro x hx y hy hxy
      rw [mem_coe] at hx hy hxy
      have hge3 : ∀ i : Fin 25, i ≤ 3 → f (P 3) ≤ f (P i) := fun i hi ↦ hP i 3 hi
      have hge4 : ∀ i : Fin 25, i ≤ 4 → f (P 4) ≤ f (P i) := fun i hi ↦ hP i 4 hi
      have hne_add : ∀ i j : Fin 25, i ≤ 4 → j ≤ 4 → P i + P j ∉ S := fun i j hi hj hmem ↦ by
        have hpos_sum : 0 < f (P i + P j) := hS_pos _ hmem
        have hiS : P i ∈ S := mem_S_of_le4 i hi
        have hjS : P j ∈ S := mem_S_of_le4 j hj
        by_cases hij : i = j
        · subst hij
          by_cases hi3 : i ≤ 3
          · have hz := double_eq_zero_of_gt_five_halves hf (lt_of_lt_of_le hP3_gt (hge3 i hi3))
            rw [two_nsmul] at hz; linarith
          · have hi4 : i = 4 := by omega
            subst hi4
            have hnot_lt4 : ∀ k : Fin 25, k ≤ 3 → P 4 + P 4 ≠ P k := fun k hk heq ↦ by
              have hsub := sub_eq_zero_of_sum_gt_five hf
                (hS_pos _ (mem_S_of_le4 k (by omega))) hP4_pos (by linarith [hge3 k hk])
              have hdiff : P k - P 4 = P 4 := by linear_combination -heq
              rw [hdiff] at hsub; linarith
            simp only [S, mem_insert, mem_singleton] at hmem
            rcases hmem with hk | hk | hk | hk | hk <;>
              first
              | exact hnot_lt4 0 (by decide) hk
              | exact hnot_lt4 1 (by decide) hk
              | exact hnot_lt4 2 (by decide) hk
              | exact hnot_lt4 3 (by decide) hk
              | (have hp0 : P 4 = 0 := by linear_combination hk
                 rw [hp0, h0] at hP4_pos; linarith)
        · have h5 : 5 < f (P i) + f (P j) := by
            rcases lt_or_gt_of_ne hij with hlt | hlt
            · have hi3 : i ≤ 3 := by omega
              linarith [hge3 i hi3, hge4 j hj]
            · have hj3 : j ≤ 3 := by omega
              linarith [hge4 i hi, hge3 j hj3]
          have hz := add_eq_zero_of_sum_gt_five hf (hS_pos _ hiS) (hS_pos _ hjS) h5
          linarith
      simp only [S, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        exact hne_add _ _ (by decide) (by decide) hxy
    have hS_card : 5 ≤ (S : Set (Fin 2 → ZMod 5)).ncard := by
      have himg : ({0, 1, 2, 3, 4} : Finset (Fin 25)).image P = S := by ext Q; simp [S]
      rw [Set.ncard_coe_finset, ← himg, Finset.card_image_of_injective _ P.injective]; decide
    obtain ⟨e₁, hm11_1, h01_1, hp11_1⟩ := exists_linearEquiv_three_on_y_one hS_sf hS_card
    let f₁ := f ∘ e₁.symm
    let P₁ := P.trans e₁.toEquiv
    have himgS : e₁ '' (S : Set (Fin 2 → ZMod 5)) =
        ({P₁ 0, P₁ 1, P₁ 2, P₁ 3, P₁ 4} : Finset (Fin 2 → ZMod 5)) := by
      ext Q; simp [S, P₁, Equiv.trans_apply]
    rw [himgS, mem_coe] at hm11_1 h01_1 hp11_1
    exact lem_P4P5_three_on_y1 (P := P₁) (fun i j hij ↦ by simpa [f₁, P₁] using hP i j hij)
      (hf.comp_linearEquiv e₁.symm) (not_covered_comp hcov e₁)
      (not_iso_fAlpha_comp halpha e₁) (by simpa [f₁, P₁] using hgt) hm11_1 h01_1 hp11_1
  have h0 := hf.le_five (P 0); have h1 := hf.le_five (P 1); have h2 := hf.le_five (P 2)
  have htop5 : (∑ i : Fin 5, f (P ⟨i, by omega⟩)) ≤ 20 := by
    rw [Fin.sum_univ_five]; change f (P 0) + f (P 1) + f (P 2) + f (P 3) + f (P 4) ≤ 20; linarith
  have hP5_lt : f (P 5) < 2.5 :=
    apply_lt_five_halves hf (P 5) (by linarith [hP 4 5 (by decide), hP 3 4 (by decide)])
  have htop6 : (∑ i : Fin 6, f (P ⟨i, by omega⟩)) < 22.5 := by
    rw [Fin.sum_univ_six]
    change f (P 0) + f (P 1) + f (P 2) + f (P 3) + f (P 4) + f (P 5) < 22.5; linarith
  exact ⟨h34, htop5, htop6⟩

/-- Subset formulation of the top-5 and top-6 bounds: for any fishy function $f$ whose support
is not covered by three parallel lines and which is not linearly equivalent to $f_\alpha$, every
subset of size at most $6$ has sum strictly less than $22.5$, every subset of size at most $5$ has
sum at most $20$, and at most $4$ points satisfy $2.5 < f(Q)$. -/
theorem lem_P4P5_subset {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ) :
    (∀ U : Finset (Fin 2 → ZMod 5), U.card ≤ 6 → ∑ Q ∈ U, f Q < 22.5) ∧
      (∀ U : Finset (Fin 2 → ZMod 5), U.card ≤ 5 → ∑ Q ∈ U, f Q ≤ 20) ∧
      (Finset.univ.filter fun Q ↦ 2.5 < f Q).card ≤ 4 := by
  obtain ⟨P, hP⟩ := exists_nonincreasing_enum f
  obtain ⟨h34, htop5, htop6⟩ := lem_P4P5 hP hf hcov halpha
  refine ⟨fun U hU6 ↦ lt_of_le_of_lt
      (sum_le_prefix_of_nonincreasing hf.nonneg hP U (by decide) hU6) htop6,
    fun U hU5 ↦ (sum_le_prefix_of_nonincreasing hf.nonneg hP U (by decide) hU5).trans htop5, ?_⟩
  let F := Finset.univ.filter fun Q ↦ 2.5 < f Q
  let I := F.image P.symm
  have hI_card : I.card = F.card := Finset.card_image_of_injective F P.symm.injective
  have hsub : I ⊆ ({0, 1, 2, 3} : Finset (Fin 25)) := by
    intro i hi
    rw [mem_image] at hi
    obtain ⟨Q, hQF, rfl⟩ := hi
    rw [mem_filter] at hQF
    have hgt : 2.5 < f (P (P.symm Q)) := by simpa using hQF.2
    by_contra hnot
    have h4 : ∀ j : Fin 25, j ∉ ({0, 1, 2, 3} : Finset (Fin 25)) → (4 : Fin 25) ≤ j := by decide
    have hi4 := h4 (P.symm Q) hnot
    have hle3 : f (P (P.symm Q)) ≤ f (P 3) := hP 3 (P.symm Q) (le_trans (by decide) hi4)
    have hle4 : f (P (P.symm Q)) ≤ f (P 4) := hP 4 (P.symm Q) hi4
    linarith
  rw [← hI_card]
  exact (card_le_card hsub).trans (by decide)

end TopFiveBounds

/-! ### 4. Large Support of `{f > 2}` and `{f > 1}` (`lem_albern`) -/

section LargeSupportCovering

private lemma exists_pair_gt_five_of_rows_gt_25 {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hR_gt25 : 25 < (∑ x : ZMod 5, f (vec2 x 1)) + (∑ x : ZMod 5, f (vec2 x (-1))))
    (x : ZMod 5) :
    ∃ i : ZMod 5, 0 < f (vec2 i 1) ∧ 0 < f (vec2 (i - x) (-1)) ∧
      5 < f (vec2 i 1) + f (vec2 (i - x) (-1)) := by
  have hshift : ∑ i : ZMod 5, f (vec2 (i - x) (-1)) = ∑ j : ZMod 5, f (vec2 j (-1)) :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ ↦ rfl)
  have hsum_pair : 25 < ∑ i : ZMod 5, (f (vec2 i 1) + f (vec2 (i - x) (-1))) := by
    rw [Finset.sum_add_distrib, hshift]; exact hR_gt25
  have hex_i : ∃ i : ZMod 5, 5 < f (vec2 i 1) + f (vec2 (i - x) (-1)) := by
    by_contra hle; push Not at hle
    have hle25 : ∑ i : ZMod 5, (f (vec2 i 1) + f (vec2 (i - x) (-1))) ≤ 25 := by
      calc ∑ i : ZMod 5, (f (vec2 i 1) + f (vec2 (i - x) (-1)))
          ≤ ∑ _i : ZMod 5, (5 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
        _ = 25 := by norm_num
    linarith
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨i, by linarith [hf.le_five (vec2 (i - x) (-1))],
    by linarith [hf.le_five (vec2 i 1)], hi⟩

private lemma zmod5_diff_univ_of_sum_ge_six {C D : Finset (ZMod 5)}
    (hCD : 6 ≤ C.card + D.card) (z : ZMod 5) :
    ∃ c ∈ C, ∃ d ∈ D, c - d = z := by
  have hneg : (-(D : Set (ZMod 5))).ncard = D.card := by
    have himg : -(D : Set (ZMod 5)) = (fun x : ZMod 5 ↦ -x) '' (D : Set (ZMod 5)) := by
      ext x; exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
    rw [himg, Set.ncard_image_of_injective _ neg_injective, Set.ncard_coe_finset]
  have hgt5 : Nat.card (ZMod 5) <
      (C : Set (ZMod 5)).ncard + (-(D : Set (ZMod 5))).ncard := by
    rw [Set.ncard_coe_finset, hneg, Nat.card_zmod 5]; omega
  have huniv := add_eq_univ_of_ncard_add_ncard_gt hgt5
  have hz : z ∈ (C : Set (ZMod 5)) + -(D : Set (ZMod 5)) := by rw [huniv]; exact Set.mem_univ z
  rcases hz with ⟨c, hc, nd, hnd, rfl⟩
  exact ⟨c, hc, -nd, Set.mem_neg.mp hnd, by ring⟩

private lemma lem_albern_normalized {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hS : 6 ≤ (Finset.univ.filter fun P ↦ 2 < f P).card)
    (hT : 25 < ∑ P ∈ Finset.univ.filter (fun P ↦ 1 < f P), f P)
    (hS_rows : ∀ P : Fin 2 → ZMod 5, 2 < f P → P 1 = 1 ∨ P 1 = -1) :
    CoveredByThreeParallelLines (Function.support f) := by
  let S : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun P ↦ 2 < f P
  let T : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun P ↦ 1 < f P
  have hST_disj : ∀ P ∈ S, ∀ Q ∈ S, P + Q ∉ T ∧ P - Q ∉ T := fun P hP Q hQ ↦ by
    rw [mem_filter] at hP hQ
    have hPpos : 0 < f P := by linarith [hP.2]
    have hQpos : 0 < f Q := by linarith [hQ.2]
    refine ⟨fun hadd ↦ ?_, fun hsub ↦ ?_⟩
    · rw [mem_filter] at hadd
      have hceil := hf.add_ceil_le hPpos hQpos (by linarith [hadd.2])
      have h2 := nat_add_one_le_ceil 1 (by simpa using hadd.2); norm_num at h2
      linarith [hP.2, hQ.2]
    · rw [mem_filter] at hsub
      have hceil := hf.sub_ceil_le hPpos hQpos (by linarith [hsub.2])
      have h2 := nat_add_one_le_ceil 1 (by simpa using hsub.2); norm_num at h2
      linarith [hP.2, hQ.2]
  let A : Finset (ZMod 5) := Finset.univ.filter fun x ↦ vec2 x 1 ∈ S
  let B : Finset (ZMod 5) := Finset.univ.filter fun x ↦ vec2 x (-1) ∈ S
  have hS_sub : S ⊆ A.image (fun x ↦ vec2 x 1) ∪ B.image (fun x ↦ vec2 x (-1)) := fun P hP ↦ by
    rw [mem_union, mem_image, mem_image]
    have hPvec : vec2 (P 0) (P 1) = P := by ext i; fin_cases i <;> rfl
    rcases hS_rows P (mem_filter.mp hP).2 with h1 | hm1
    · left; exact ⟨P 0, mem_filter.mpr ⟨mem_univ _, by rwa [← h1, hPvec]⟩, by rw [← h1, hPvec]⟩
    · right; exact ⟨P 0, mem_filter.mpr ⟨mem_univ _, by rwa [← hm1, hPvec]⟩, by rw [← hm1, hPvec]⟩
  have hAB_card : 6 ≤ A.card + B.card := by
    have h1 := card_le_card hS_sub
    have h2 := card_union_le (A.image (fun x ↦ vec2 x 1)) (B.image (fun x ↦ vec2 x (-1)))
    have h3 : (A.image (fun x ↦ vec2 x 1)).card ≤ A.card := card_image_le
    have h4 : (B.image (fun x ↦ vec2 x (-1))).card ≤ B.card := card_image_le
    change 6 ≤ S.card at hS; omega
  have hdiff_AB : ∀ z : ZMod 5, ∃ a ∈ A, ∃ b ∈ B, a - b = z :=
    zmod5_diff_univ_of_sum_ge_six hAB_card
  have hdiff_AA_BB : ∀ z : ZMod 5,
      (∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ - a₂ = z) ∨ (∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ - b₂ = z) := fun z ↦ by
    rcases le_or_gt 3 A.card with hA3 | hAlt
    · left; exact zmod5_diff_univ_of_sum_ge_six (by omega) z
    · right; exact zmod5_diff_univ_of_sum_ge_six (by omega) z
  have hT_rows : ∀ P ∈ T, P 1 = 1 ∨ P 1 = -1 := fun P hPT ↦ by
    have hPvec : vec2 (P 0) (P 1) = P := by ext i; fin_cases i <;> rfl
    have hnot2 : P 1 ≠ 2 := fun h2 ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hdiff_AB (P 0)
      have hsub : vec2 a 1 - vec2 b (-1) = P := by
        rw [← hPvec, h2]; ext i; fin_cases i <;> simp [hab]; ring
      exact (hST_disj _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2).2 (hsub ▸ hPT)
    have hnotm2 : P 1 ≠ -2 := fun hm2 ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hdiff_AB (-P 0)
      have hsub : vec2 b (-1) - vec2 a 1 = P := by
        rw [← hPvec, hm2]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
        · linear_combination -hab
        · ring
      exact (hST_disj _ (mem_filter.mp hb).2 _ (mem_filter.mp ha).2).2 (hsub ▸ hPT)
    have hnot0 : P 1 ≠ 0 := fun h0 ↦ by
      rcases hdiff_AA_BB (P 0) with ⟨a₁, ha₁, a₂, ha₂, ha⟩ | ⟨b₁, hb₁, b₂, hb₂, hb⟩
      · have hsub : vec2 a₁ 1 - vec2 a₂ 1 = P := by
          rw [← hPvec, h0]
          ext i
          fin_cases i
          · simp [ha]
          · simp
        exact (hST_disj _ (mem_filter.mp ha₁).2 _ (mem_filter.mp ha₂).2).2 (hsub ▸ hPT)
      · have hsub : vec2 b₁ (-1) - vec2 b₂ (-1) = P := by
          rw [← hPvec, h0]
          ext i
          fin_cases i
          · simp [hb]
          · simp
        exact (hST_disj _ (mem_filter.mp hb₁).2 _ (mem_filter.mp hb₂).2).2 (hsub ▸ hPT)
    have hz5 : ∀ y : ZMod 5, y ≠ 0 → y ≠ 2 → y ≠ -2 → y = 1 ∨ y = -1 := by decide
    exact hz5 (P 1) hnot0 hnot2 hnotm2
  let R1 : Finset (Fin 2 → ZMod 5) := Finset.univ.image (fun x : ZMod 5 ↦ vec2 x 1)
  let Rm1 : Finset (Fin 2 → ZMod 5) := Finset.univ.image (fun x : ZMod 5 ↦ vec2 x (-1))
  have hT_sub : T ⊆ R1 ∪ Rm1 := fun P hP ↦ by
    rw [mem_union, mem_image, mem_image]
    have hPvec : vec2 (P 0) (P 1) = P := by ext i; fin_cases i <;> rfl
    rcases hT_rows P hP with h1 | hm1
    · left; exact ⟨P 0, mem_univ _, by rw [← h1, hPvec]⟩
    · right; exact ⟨P 0, mem_univ _, by rw [← hm1, hPvec]⟩
  have hdisj_R : Disjoint R1 Rm1 := by
    rw [Finset.disjoint_left]
    intro P h1 hm1; rw [mem_image] at h1 hm1
    obtain ⟨x, _, rfl⟩ := h1; obtain ⟨y, _, heq⟩ := hm1
    exact absurd (by simpa using (congr_fun heq 1).symm : (1 : ZMod 5) = -1) (by decide)
  have hsum_R1 : ∑ P ∈ R1, f P = ∑ x : ZMod 5, f (vec2 x 1) :=
    Finset.sum_image (fun x _ y _ h ↦ by simpa using congr_fun h 0)
  have hsum_Rm1 : ∑ P ∈ Rm1, f P = ∑ x : ZMod 5, f (vec2 x (-1)) :=
    Finset.sum_image (fun x _ y _ h ↦ by simpa using congr_fun h 0)
  have hR_gt25 : 25 < (∑ x : ZMod 5, f (vec2 x 1)) + (∑ x : ZMod 5, f (vec2 x (-1))) := by
    rw [← hsum_R1, ← hsum_Rm1, ← Finset.sum_union hdisj_R]
    exact lt_of_lt_of_le hT (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun Q _ _ ↦ hf.nonneg Q)
  have hrow2_zero : ∀ x : ZMod 5, f (vec2 x 2) = 0 := fun x ↦ by
    obtain ⟨i, hp1, hp2, hi⟩ := exists_pair_gt_five_of_rows_gt_25 hf hR_gt25 x
    have hz := sub_eq_zero_of_sum_gt_five hf hp1 hp2 hi
    have hsub_eq : vec2 i 1 - vec2 (i - x) (-1) = vec2 x 2 := by
      ext k
      fin_cases k
      · simp
      · simp; ring
    rwa [hsub_eq] at hz
  have hrowm2_zero : ∀ y : ZMod 5, f (vec2 y (-2)) = 0 := fun y ↦ by
    obtain ⟨i, hp1, hp2, hi⟩ := exists_pair_gt_five_of_rows_gt_25 hf hR_gt25 (-y)
    have hz := sub_eq_zero_of_sum_gt_five hf hp2 hp1 (by linarith)
    have hsub_eq : vec2 (i - (-y)) (-1) - vec2 i 1 = vec2 y (-2) := by
      ext k
      fin_cases k
      · simp
      · simp; ring
    rwa [hsub_eq] at hz
  rw [coveredByThreeParallelLines_iff_exists_linearMap]
  refine ⟨LinearMap.proj 1, fun c ↦ ⟨vec2 0 c, rfl⟩, -1, 0, 1, fun P hP ↦ ?_⟩
  rw [Function.mem_support] at hP
  have hPvec : vec2 (P 0) (P 1) = P := by ext i; fin_cases i <;> rfl
  have hnot2 : P 1 ≠ 2 := fun h2 ↦ hP (by rw [← hPvec, h2]; exact hrow2_zero (P 0))
  have hnotm2 : P 1 ≠ -2 := fun hm2 ↦ hP (by rw [← hPvec, hm2]; exact hrowm2_zero (P 0))
  have hz5 : ∀ y : ZMod 5, y ≠ 2 → y ≠ -2 → y = -1 ∨ y = 0 ∨ y = 1 := by decide
  exact hz5 (P 1) hnot2 hnotm2

/-- If $f$ is a fishy function such that at least $6$ points satisfy $f(P) > 2$ and the sum of
$f$ over $\{P : f(P) > 1\}$ exceeds $25$, then $\mathrm{supp}(f)$ is covered by three parallel
lines. -/
theorem lem_albern {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hS : 6 ≤ (Finset.univ.filter fun P ↦ 2 < f P).card)
    (hT : 25 < ∑ P ∈ Finset.univ.filter (fun P ↦ 1 < f P), f P) :
    CoveredByThreeParallelLines (Function.support f) := by
  let S : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun P ↦ 2 < f P
  have hS_sf : (S : Set (Fin 2 → ZMod 5)).IsSumFree := fun P hP Q hQ hPQ ↦ by
    rw [mem_coe, mem_filter] at hP hQ hPQ
    have hPpos : 0 < f P := by linarith [hP.2]
    have hQpos : 0 < f Q := by linarith [hQ.2]
    have hceil := hf.add_ceil_le hPpos hQpos (by linarith [hPQ.2])
    have h3 := nat_add_one_le_ceil 2 (by simpa using hPQ.2); norm_num at h3
    linarith [hP.2, hQ.2]
  have hS_norm : IsNormalSumFree (S : Set (Fin 2 → ZMod 5)) :=
    isNormalSumFree_of_isSumFree_card_ge_six hS_sf (by rw [Set.ncard_coe_finset]; exact hS)
  obtain ⟨φ, hφ_surj, hφ_vals⟩ := isNormalSumFree_iff_exists_linearMap.mp hS_norm
  let a : ZMod 5 := φ (vec2 1 0)
  let b : ZMod 5 := φ (vec2 0 1)
  have hφ_eq : ∀ P : Fin 2 → ZMod 5, φ P = a * P 0 + b * P 1 := fun P ↦ by
    have hPvec : P = P 0 • vec2 1 0 + P 1 • vec2 0 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hPvec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨P, hP1⟩ := hφ_surj 1
    rw [hφ_eq P, h.1, h.2, zero_mul, zero_mul, add_zero] at hP1
    exact absurd hP1 (by decide)
  have he_exists : ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      ∀ P : Fin 2 → ZMod 5, (e P) 1 = φ P := by
    rcases hab with ha | hb
    · exact ⟨mat2Equiv 0 1 a b (by simp [ha]), fun P ↦ (hφ_eq P).symm⟩
    · exact ⟨mat2Equiv 1 0 a b (by simp [hb]), fun P ↦ (hφ_eq P).symm⟩
  obtain ⟨e, he⟩ := he_exists
  let f' := f ∘ e.symm
  have hf' : IsFishy f' := hf.comp_linearEquiv e.symm
  have hfilter_img : ∀ c : ℝ,
      (Finset.univ.filter fun Q ↦ c < f' Q) = (Finset.univ.filter fun P ↦ c < f P).image e := by
    intro c; ext Q
    simp only [mem_filter, mem_univ, true_and, mem_image, f', Function.comp_apply]
    exact ⟨fun h ↦ ⟨e.symm Q, h, e.apply_symm_apply Q⟩,
      fun ⟨P₀, hP₀, hQ⟩ ↦ hQ ▸ by simpa using hP₀⟩
  have hS' : 6 ≤ (Finset.univ.filter fun P ↦ 2 < f' P).card := by
    rw [hfilter_img 2, Finset.card_image_of_injective _ e.injective]; exact hS
  have hT' : 25 < ∑ P ∈ Finset.univ.filter (fun P ↦ 1 < f' P), f' P := by
    rw [hfilter_img 1, Finset.sum_image (fun x _ y _ h ↦ e.injective h)]; simpa [f'] using hT
  have hS_rows' : ∀ Q : Fin 2 → ZMod 5, 2 < f' Q → Q 1 = 1 ∨ Q 1 = -1 := fun Q hQ ↦ by
    have hval := hφ_vals (e.symm Q) (by rw [mem_coe, mem_filter]; exact ⟨mem_univ _, hQ⟩)
    have h := he (e.symm Q)
    rw [LinearEquiv.apply_symm_apply] at h
    rwa [h]
  have hcov' := lem_albern_normalized hf' hS' hT' hS_rows'
  rw [support_comp_linearEquiv] at hcov'
  have himg : Function.support f = e.symm '' (e '' Function.support f) := by ext P; simp
  rw [himg]
  exact hcov'.linearEquiv e.symm

end LargeSupportCovering

end Papers.arxiv_2604_02894

