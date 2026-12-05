module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Papers.arxiv_2606_24693.EquationSolutions

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Integer Quadrilaterals Realizing Pairs of Quadratic Number Field Elements

This module formalizes Section 6.3 and the mixed-rationality remark in Section 8 of Kari, Labbé,
and Mostert:
1. For any field $K$ of characteristic zero with $[K : \mathbb{Q}] = 2$ and any pair
   $(\alpha, \beta) \in K^2$, there exist four non-collinear integer points
   $A, B, C, D \in \mathbb{Z}^2$ solving $E(\alpha, \beta) = (0, 0)$.
2. Such non-collinear integer vertices $A, B, C, D \in \mathbb{Z}^2$ can be chosen with
   non-parallel opposite sides (`HasNonParallelOppositeSides`) if and only if $\alpha$ and
   $\beta$ are either both in $\mathbb{Q}$ (explicitly constructed by shifting and scaling Ammann's
   quadrilateral) or both outside $\mathbb{Q}$ (where **every** non-collinear integer solution
   automatically has non-parallel opposite sides).
3. Specializations to real quadratic intermediate fields `K : IntermediateField ℚ ℝ` with
   `Module.finrank ℚ K = 2` in terms of `Irrational`, together with infinitude of
   `quadSolSet` whenever an integer quadrilateral admits a real solution with one rational
   and one irrational coordinate.

## Main declarations

* `exists_noncollinear_int_quad_of_finrank_two`:
  for any `[Field K] [CharZero K]` with `Module.finrank ℚ K = 2` and `α, β : K`, existence of
  non-collinear `A, B, C, D : ℤ × ℤ` solving `quadEvalRing ... α β = (0, 0)`.
* `exists_generic_int_quad_of_mem_range_rat`,
  `hasNonParallelOppositeSides_of_notMem_range_rat`,
  `not_hasNonParallelOppositeSides_of_mixed_mem_range_rat`,
  `exists_generic_int_quad_iff_of_finrank_two`:
  explicit rational-shift construction from Ammann's quadrilateral, automatic generic position when
  both coordinates are irrational, obstruction when one is rational and one is irrational, and the
  complete equivalence over `[Field K] [CharZero K]` of degree $2$.
* `exists_noncollinear_int_quad_of_quadraticField`,
  `exists_generic_int_quad_iff_same_irrationality`:
  real `IntermediateField ℚ ℝ` specializations for `quadEval` and `Irrational`.
* `infinite_quadSolSet_of_mixed_irrationality`:
  if an integer quadrilateral $ABDC$ admits a real solution $(\alpha, \beta)$ with exactly one of
  $\alpha, \beta$ irrational, then `quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)`
  is infinite.

## Source correspondence

* `main.tex`:
  -  (Section 6.3):
    `exists_noncollinear_int_quad_of_finrank_two`,
    `exists_generic_int_quad_of_mem_range_rat`,
    `hasNonParallelOppositeSides_of_notMem_range_rat`,
    `not_hasNonParallelOppositeSides_of_mixed_mem_range_rat`,
    `exists_generic_int_quad_iff_of_finrank_two`,
    `exists_noncollinear_int_quad_of_quadraticField`,
    `exists_generic_int_quad_iff_same_irrationality`.
  - Remark following the proof of
    (`main.tex` lines 4083–4085): `infinite_quadSolSet_of_mixed_irrationality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

/-! ### General characteristic-zero quadratic fields (`Module.finrank ℚ K = 2`) -/

section GeneralField

/-- For every pair $(\alpha, \beta)$ of elements in a field $K$ of characteristic zero with
$[K : \mathbb{Q}] = 2$, there exist four non-collinear integer points $A, B, C, D \in \mathbb{Z}^2$
solving $E(\alpha, \beta) = (0, 0)$. -/
theorem exists_noncollinear_int_quad_of_finrank_two {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (α β : K) :
    ∃ A B C D : ℤ × ℤ,
      ¬ AreCollinearFour A B C D ∧
        quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
          (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0) := by
  have : Module.Finite ℚ K := Module.finite_of_finrank_eq_succ hK
  let ξ : Fin 4 → K
    | 0 => (1 - α) * (1 - β)
    | 1 => (1 - α) * β
    | 2 => α * (1 - β)
    | 3 => α * β
  have hξ_sum : ∑ j : Fin 4, ξ j = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [ξ]
    ring
  let evalXi : (Fin 4 → ℚ) →ₗ[ℚ] K :=
    { toFun := fun v ↦ ∑ j : Fin 4, v j • ξ j
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hker_dim : 2 ≤ Module.finrank ℚ (LinearMap.ker evalXi) := by
    have hrn := evalXi.finrank_range_add_finrank_ker
    have hle : Module.finrank ℚ (LinearMap.range evalXi) ≤ Module.finrank ℚ K :=
      (LinearMap.range evalXi).finrank_le
    have hdom : Module.finrank ℚ (Fin 4 → ℚ) = 4 := Module.finrank_fin_fun ℚ
    omega
  let bKer := Module.finBasis ℚ (LinearMap.ker evalXi)
  let i₀ : Fin (Module.finrank ℚ (LinearMap.ker evalXi)) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℚ (LinearMap.ker evalXi)) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := ne_of_apply_ne Fin.val (by simp [i₀, i₁])
  let r₁ : Fin 4 → ℚ := (bKer i₀ : Fin 4 → ℚ)
  let r₂ : Fin 4 → ℚ := (bKer i₁ : Fin 4 → ℚ)
  have hr₁_ker : evalXi r₁ = 0 := (bKer i₀).2
  have hr₂_ker : evalXi r₂ = 0 := (bKer i₁).2
  have hli_r : ∀ c₁ c₂ : ℚ, c₁ • r₁ + c₂ • r₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have hsub : c₁ • bKer i₀ + c₂ • bKer i₁ = 0 := Subtype.ext hc
    have h0 := congrArg (fun x ↦ bKer.repr x i₀) hsub
    have h1 := congrArg (fun x ↦ bKer.repr x i₁) hsub
    simp only [map_add, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Finsupp.single_eq_of_ne hi01, Finsupp.single_eq_of_ne hi01.symm, mul_zero,
      add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  let d₁ : ℕ := ∏ j : Fin 4, (r₁ j).den
  let d₂ : ℕ := ∏ j : Fin 4, (r₂ j).den
  have hd₁_ne : (d₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (r₁ j).den_pos).ne'
  have hd₂_ne : (d₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (r₂ j).den_pos).ne'
  let w₁ : Fin 4 → ℤ := fun j ↦ (r₁ j).num * ∏ k ∈ Finset.univ.erase j, ((r₁ k).den : ℤ)
  let w₂ : Fin 4 → ℤ := fun j ↦ (r₂ j).num * ∏ k ∈ Finset.univ.erase j, ((r₂ k).den : ℤ)
  let w₁Q : Fin 4 → ℚ := fun j ↦ (w₁ j : ℚ)
  let w₂Q : Fin 4 → ℚ := fun j ↦ (w₂ j : ℚ)
  have hw₁Q : w₁Q = (d₁ : ℚ) • r₁ := by
    ext j
    simp only [w₁Q, w₁, d₁, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod,
      Pi.smul_apply, smul_eq_mul]
    have hprod := Finset.mul_prod_erase Finset.univ (fun k : Fin 4 ↦ ((r₁ k).den : ℚ))
      (Finset.mem_univ j)
    have hnum : ((r₁ j).num : ℚ) = r₁ j * ((r₁ j).den : ℚ) := (Rat.mul_den_eq_num (r₁ j)).symm
    rw [hnum, ← hprod]
    ring
  have hw₂Q : w₂Q = (d₂ : ℚ) • r₂ := by
    ext j
    simp only [w₂Q, w₂, d₂, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod,
      Pi.smul_apply, smul_eq_mul]
    have hprod := Finset.mul_prod_erase Finset.univ (fun k : Fin 4 ↦ ((r₂ k).den : ℚ))
      (Finset.mem_univ j)
    have hnum : ((r₂ j).num : ℚ) = r₂ j * ((r₂ j).den : ℚ) := (Rat.mul_den_eq_num (r₂ j)).symm
    rw [hnum, ← hprod]
    ring
  have hw₁_ker : evalXi w₁Q = 0 := by rw [hw₁Q, map_smul, hr₁_ker, smul_zero]
  have hw₂_ker : evalXi w₂Q = 0 := by rw [hw₂Q, map_smul, hr₂_ker, smul_zero]
  have hli_w : ∀ c₁ c₂ : ℚ, c₁ • w₁Q + c₂ • w₂Q = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    rw [hw₁Q, hw₂Q, smul_smul, smul_smul] at hc
    rcases hli_r (c₁ * (d₁ : ℚ)) (c₂ * (d₂ : ℚ)) hc with ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_right hd₁_ne, (mul_eq_zero.mp h2).resolve_right hd₂_ne⟩
  refine ⟨(w₁ 0, w₂ 0), (w₁ 1, w₂ 1), (w₁ 2, w₂ 2), (w₁ 3, w₂ 3), ?_, ?_⟩
  · intro hcol
    let fQ := Int.castRingHom ℚ
    have hcolQ : AreCollinearFour (castPoint fQ (w₁ 0, w₂ 0)) (castPoint fQ (w₁ 1, w₂ 1))
        (castPoint fQ (w₁ 2, w₂ 2)) (castPoint fQ (w₁ 3, w₂ 3)) := by
      rcases areCollinearFour_iff.mp hcol with ⟨hc1, hc2, hc3⟩
      rw [areCollinearFour_iff]
      simp only [← castPoint_sub, det2_castPoint, hc1, hc2, hc3, map_zero, and_self]
    rcases areCollinearSet_iff.mp ((areCollinearSet_four_iff _ _ _ _).mpr hcolQ) with ⟨P, V, hPV⟩
    obtain ⟨t₀, ht₀⟩ := hPV (castPoint fQ (w₁ 0, w₂ 0)) (by simp)
    obtain ⟨t₁, ht₁⟩ := hPV (castPoint fQ (w₁ 1, w₂ 1)) (by simp)
    obtain ⟨t₂, ht₂⟩ := hPV (castPoint fQ (w₁ 2, w₂ 2)) (by simp)
    obtain ⟨t₃, ht₃⟩ := hPV (castPoint fQ (w₁ 3, w₂ 3)) (by simp)
    let t : Fin 4 → ℚ
      | 0 => t₀
      | 1 => t₁
      | 2 => t₂
      | 3 => t₃
    have hcoord : ∀ j : Fin 4, w₁Q j = P.1 + t j * V.1 ∧ w₂Q j = P.2 + t j * V.2 := by
      rintro ⟨_ | _ | _ | _ | k, hk⟩
      · exact ⟨by simpa [w₁Q, fQ, t] using congrArg Prod.fst ht₀,
          by simpa [w₂Q, fQ, t] using congrArg Prod.snd ht₀⟩
      · exact ⟨by simpa [w₁Q, fQ, t] using congrArg Prod.fst ht₁,
          by simpa [w₂Q, fQ, t] using congrArg Prod.snd ht₁⟩
      · exact ⟨by simpa [w₁Q, fQ, t] using congrArg Prod.fst ht₂,
          by simpa [w₂Q, fQ, t] using congrArg Prod.snd ht₂⟩
      · exact ⟨by simpa [w₁Q, fQ, t] using congrArg Prod.fst ht₃,
          by simpa [w₂Q, fQ, t] using congrArg Prod.snd ht₃⟩
      · omega
    have hconst : V.2 • w₁Q + (-V.1) • w₂Q = fun _ ↦ P.1 * V.2 - P.2 * V.1 := by
      ext j
      rcases hcoord j with ⟨hj1, hj2⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1, hj2]
      ring
    have heval : evalXi (V.2 • w₁Q + (-V.1) • w₂Q) = 0 := by
      rw [map_add, map_smul, map_smul, hw₁_ker, hw₂_ker, smul_zero, smul_zero, add_zero]
    rw [hconst] at heval
    have hsmul_one : (P.1 * V.2 - P.2 * V.1) • (1 : K) = 0 := by
      rw [← hξ_sum, Finset.smul_sum]
      exact heval
    have hpv0 : P.1 * V.2 - P.2 * V.1 = 0 := (smul_eq_zero.mp hsmul_one).resolve_right one_ne_zero
    rw [hpv0] at hconst
    rcases hli_w V.2 (-V.1) hconst with ⟨hV2, hnegV1⟩
    have hV1 : V.1 = 0 := neg_eq_zero.mp hnegV1
    have hPconst : P.2 • w₁Q + (-P.1) • w₂Q = 0 := by
      ext j
      rcases hcoord j with ⟨hj1, hj2⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hj1, hj2, hV1, hV2]
      ring
    rcases hli_w P.2 (-P.1) hPconst with ⟨hP2, hnegP1⟩
    have hP1 : P.1 = 0 := neg_eq_zero.mp hnegP1
    have hw₁0 : (1 : ℚ) • w₁Q + (0 : ℚ) • w₂Q = 0 := by
      ext j
      rcases hcoord j with ⟨hj1, _⟩
      simp [hj1, hP1, hV1]
    exact one_ne_zero (hli_w 1 0 hw₁0).1
  · have hcast : ∀ z : ℤ, ∀ x : K, ((z : ℚ) • x : K) = (z : K) * x := by
      intro z x
      rw [Rat.smul_def, Rat.cast_intCast]
    ext
    · have h1 := hw₁_ker
      dsimp [evalXi, w₁Q] at h1
      rw [Fin.sum_univ_four] at h1
      dsimp [ξ] at h1
      simp only [hcast] at h1
      simp only [quadEvalRing_fst, castPoint_fst, Int.coe_castRingHom]
      linear_combination h1
    · have h2 := hw₂_ker
      dsimp [evalXi, w₂Q] at h2
      rw [Fin.sum_univ_four] at h2
      dsimp [ξ] at h2
      simp only [hcast] at h2
      simp only [quadEvalRing_snd, castPoint_snd, Int.coe_castRingHom]
      linear_combination h2

/-- Explicit shift-and-scale construction from Ammann's quadrilateral: whenever $\alpha$ and $\beta$
both lie in the rational image `Set.range (algebraMap ℚ K)`, there exist non-collinear integer
points $A, B, C, D \in \mathbb{Z}^2$ with non-parallel opposite sides solving
$E(\alpha, \beta) = (0, 0)$. -/
theorem exists_generic_int_quad_of_mem_range_rat {K : Type*} [Field K] [CharZero K] {α β : K}
    (hα : α ∈ Set.range (algebraMap ℚ K)) (hβ : β ∈ Set.range (algebraMap ℚ K)) :
    ∃ A B C D : ℤ × ℤ,
      ¬ AreCollinearFour A B C D ∧
        HasNonParallelOppositeSides A B C D ∧
        quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
          (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0) := by
  rcases hα with ⟨q₁, rfl⟩
  rcases hβ with ⟨q₂, rfl⟩
  let p₁ : ℤ := q₁.num
  let d₁ : ℤ := q₁.den
  let p₂ : ℤ := q₂.num
  let d₂ : ℤ := q₂.den
  have hd₁_pos : 0 < d₁ := Int.natCast_pos.mpr q₁.den_pos
  have hd₂_pos : 0 < d₂ := Int.natCast_pos.mpr q₂.den_pos
  let N : ℤ := d₁ * d₂
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hd₁_pos hd₂_pos).ne'
  let s₁ : ℤ := (d₁ - p₁) * (d₂ - p₂) + p₁ * (d₂ - p₂) - p₁ * p₂
  let s₂ : ℤ := (d₁ - p₁) * p₂ - p₁ * (d₂ - p₂)
  let A : ℤ × ℤ := (N - s₁, -s₂)
  let B : ℤ × ℤ := (-s₁, N - s₂)
  let C : ℤ × ℤ := (N - s₁, -N - s₂)
  let D : ℤ × ℤ := (-N - s₁, -s₂)
  have hBC : det2 (B - A) (C - A) = N ^ 2 := by
    rw [det2_def]; dsimp [A, B, C]; ring
  have hAB_CD : det2 (A - B) (C - D) = N ^ 2 := by
    rw [det2_def]; dsimp [A, B, C, D]; ring
  have hAC_BD : det2 (A - C) (B - D) = -(N ^ 2) := by
    rw [det2_def]; dsimp [A, B, C, D]; ring
  refine ⟨A, B, C, D, ?_, ?_, ?_⟩
  · rw [areCollinearFour_iff]
    intro h
    exact hN2 (hBC ▸ h.1)
  · rw [hasNonParallelOppositeSides_iff, hAB_CD, hAC_BD]
    exact ⟨hN2, neg_ne_zero.mpr hN2⟩
  · have hq₁ : algebraMap ℚ K q₁ * (d₁ : K) = (p₁ : K) := by
      have hmap := congrArg (algebraMap ℚ K) (Rat.mul_den_eq_num q₁)
      rw [map_mul, map_natCast, map_intCast] at hmap
      dsimp [d₁, p₁]
      rw [Int.cast_natCast]
      exact hmap
    have hq₂ : algebraMap ℚ K q₂ * (d₂ : K) = (p₂ : K) := by
      have hmap := congrArg (algebraMap ℚ K) (Rat.mul_den_eq_num q₂)
      rw [map_mul, map_natCast, map_intCast] at hmap
      dsimp [d₂, p₂]
      rw [Int.cast_natCast]
      exact hmap
    have hq₁' : (1 - algebraMap ℚ K q₁) * (d₁ : K) = (d₁ : K) - (p₁ : K) := by
      linear_combination -hq₁
    have hq₂' : (1 - algebraMap ℚ K q₂) * (d₂ : K) = (d₂ : K) - (p₂ : K) := by
      linear_combination -hq₂
    have hdK : (d₁ : K) * (d₂ : K) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd₁_pos.ne') (Int.cast_ne_zero.mpr hd₂_pos.ne')
    have hfactor : ∀ a b c d : K,
        ((1 - algebraMap ℚ K q₁) * ((1 - algebraMap ℚ K q₂) * a + algebraMap ℚ K q₂ * b) +
          algebraMap ℚ K q₁ * ((1 - algebraMap ℚ K q₂) * c + algebraMap ℚ K q₂ * d)) *
          ((d₁ : K) * (d₂ : K)) =
        ((1 - algebraMap ℚ K q₁) * (d₁ : K)) *
            (((1 - algebraMap ℚ K q₂) * (d₂ : K)) * a + (algebraMap ℚ K q₂ * (d₂ : K)) * b) +
          (algebraMap ℚ K q₁ * (d₁ : K)) *
            (((1 - algebraMap ℚ K q₂) * (d₂ : K)) * c + (algebraMap ℚ K q₂ * (d₂ : K)) * d) := by
      intros; ring
    ext
    · apply mul_right_cancel₀ hdK
      rw [zero_mul, quadEvalRing_fst, castPoint_fst, castPoint_fst, castPoint_fst, castPoint_fst,
        hfactor, hq₁, hq₂, hq₁', hq₂']
      dsimp [A, B, C, D, N, s₁]
      push_cast
      ring
    · apply mul_right_cancel₀ hdK
      rw [zero_mul, quadEvalRing_snd, castPoint_snd, castPoint_snd, castPoint_snd, castPoint_snd,
        hfactor, hq₁, hq₂, hq₁', hq₂']
      dsimp [A, B, C, D, N, s₂]
      push_cast
      ring

/-- When neither $\alpha$ nor $\beta$ lies in `Set.range (algebraMap ℚ K)`, **every** non-collinear
integer quadrilateral $A, B, C, D \in \mathbb{Z}^2$ solving $E(\alpha, \beta) = (0, 0)$
automatically has non-parallel opposite sides. -/
theorem hasNonParallelOppositeSides_of_notMem_range_rat {K : Type*} [Field K] [CharZero K]
    {α β : K} (hα : α ∉ Set.range (algebraMap ℚ K)) (hβ : β ∉ Set.range (algebraMap ℚ K))
    {A B C D : ℤ × ℤ} (hnc : ¬ AreCollinearFour A B C D)
    (hsol : quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
      (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0)) :
    HasNonParallelOppositeSides A B C D := by
  let f := Int.castRingHom K
  have hV : det2 (quadEvalRing (castPoint f A) (castPoint f B) (castPoint f C) (castPoint f D) α β)
      (castPoint f A - castPoint f B - castPoint f C + castPoint f D) = 0 := by
    rw [hsol]
    exact det2_zero_left _
  rw [det2_quadEvalRing_fourAlt] at hV
  simp only [← castPoint_sub, det2_castPoint, f, Int.coe_castRingHom] at hV
  rw [hasNonParallelOppositeSides_iff]
  have hnot_both : ¬ (det2 (A - B) (C - D) = 0 ∧ det2 (A - C) (B - D) = 0) := by
    rintro ⟨hAB, hAC⟩
    rcases (parallelogram_iff A B C D).mp ⟨hnc, areParallel_iff.mpr hAB,
      areParallel_iff.mpr hAC⟩ with ⟨hBC, hZ⟩
    have hZK : castPoint f A - castPoint f B - castPoint f C + castPoint f D = (0, 0) := by
      have hm := congrArg (castPoint f) hZ
      rw [castPoint_add, castPoint_sub, castPoint_sub, Prod.mk_zero_zero, castPoint_zero] at hm
      rw [hm, Prod.mk_zero_zero]
    have hbil := hsol
    rw [quadEvalRing_eq_bilinear, hZK, Prod.mk_zero_zero, smul_zero, add_zero] at hbil
    have hpair : det2 (castPoint f A + α • (castPoint f C - castPoint f A) +
        β • (castPoint f B - castPoint f A)) (castPoint f B - castPoint f A) = 0 := by
      rw [hbil]
      exact det2_zero_left _
    rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero,
      add_zero] at hpair
    have hAB' : det2 (castPoint f A) (castPoint f B - castPoint f A) = ((det2 A B : ℤ) : K) := by
      rw [← castPoint_sub, det2_castPoint, Int.coe_castRingHom]
      congr 1
      rw [det2_sub_right, det2_self, sub_zero]
    have hCB' : det2 (castPoint f C - castPoint f A) (castPoint f B - castPoint f A) =
        -((det2 (B - A) (C - A) : ℤ) : K) := by
      rw [← castPoint_sub, ← castPoint_sub, det2_castPoint, det2_swap, map_neg,
        Int.coe_castRingHom]
    rw [hAB', hCB'] at hpair
    have hdenK : ((det2 (B - A) (C - A) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hBC
    apply hα
    refine ⟨((det2 A B : ℤ) : ℚ) / ((det2 (B - A) (C - A) : ℤ) : ℚ), ?_⟩
    simp only [map_div₀, map_intCast]
    rw [div_eq_iff hdenK]
    linear_combination hpair
  refine ⟨?_, ?_⟩
  · intro hAB
    have hAC : det2 (A - C) (B - D) ≠ 0 := fun hAC ↦ hnot_both ⟨hAB, hAC⟩
    rw [hAB, Int.cast_zero, mul_zero, add_zero] at hV
    have hdenK : ((det2 (A - C) (B - D) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hAC
    apply hα
    refine ⟨((det2 A B + det2 A C + det2 D A : ℤ) : ℚ) / ((det2 (A - C) (B - D) : ℤ) : ℚ), ?_⟩
    simp only [map_div₀, map_intCast]
    push_cast
    rw [div_eq_iff hdenK]
    linear_combination -hV
  · intro hAC
    have hAB : det2 (A - B) (C - D) ≠ 0 := fun hAB ↦ hnot_both ⟨hAB, hAC⟩
    rw [hAC, Int.cast_zero, mul_zero, add_zero] at hV
    have hdenK : ((det2 (A - B) (C - D) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hAB
    apply hβ
    refine ⟨((det2 A B + det2 A C + det2 D A : ℤ) : ℚ) / ((det2 (A - B) (C - D) : ℤ) : ℚ), ?_⟩
    simp only [map_div₀, map_intCast]
    push_cast
    rw [div_eq_iff hdenK]
    linear_combination -hV

private lemma rat_comb_eq_zero_of_notMem_range {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : α ∉ Set.range (algebraMap ℚ K)) {r s : ℚ}
    (h : (1 - α) * algebraMap ℚ K r + α * algebraMap ℚ K s = 0) :
    r = 0 ∧ s = 0 := by
  have hsub : α * algebraMap ℚ K (s - r) = -algebraMap ℚ K r := by
    rw [map_sub]
    linear_combination h
  have hsr : s - r = 0 := by
    by_contra hne
    have hneK : algebraMap ℚ K (s - r) ≠ 0 := by
      simpa using (RingHom.injective (algebraMap ℚ K)).ne hne
    apply hα
    refine ⟨-r / (s - r), ?_⟩
    rw [map_div₀, map_neg, div_eq_iff hneK]
    exact hsub.symm
  rw [hsr, map_zero, mul_zero] at hsub
  have hr : r = 0 := (RingHom.injective (algebraMap ℚ K)) (by simpa using hsub.symm)
  exact ⟨hr, by linarith⟩

private lemma det2_AC_BD_eq_zero_of_irrational_rat {K : Type*} [Field K] [CharZero K]
    {α β : K} (hα : α ∉ Set.range (algebraMap ℚ K)) (hβ : β ∈ Set.range (algebraMap ℚ K))
    {A B C D : ℤ × ℤ}
    (hsol : quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
      (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0)) :
    det2 (A - C) (B - D) = 0 := by
  rcases hβ with ⟨q, rfl⟩
  let R : ℚ × ℚ := ((1 - q) * (A.1 : ℚ) + q * (B.1 : ℚ), (1 - q) * (A.2 : ℚ) + q * (B.2 : ℚ))
  let S : ℚ × ℚ := ((1 - q) * (C.1 : ℚ) + q * (D.1 : ℚ), (1 - q) * (C.2 : ℚ) + q * (D.2 : ℚ))
  have h1 : (1 - α) * algebraMap ℚ K R.1 + α * algebraMap ℚ K S.1 = 0 := by
    have hf := congrArg Prod.fst hsol
    dsimp [R, S]
    simp only [map_add, map_mul, map_sub, map_one, map_intCast]
    simpa [quadEvalRing_fst] using hf
  have h2 : (1 - α) * algebraMap ℚ K R.2 + α * algebraMap ℚ K S.2 = 0 := by
    have hs := congrArg Prod.snd hsol
    dsimp [R, S]
    simp only [map_add, map_mul, map_sub, map_one, map_intCast]
    simpa [quadEvalRing_snd] using hs
  rcases rat_comb_eq_zero_of_notMem_range hα h1 with ⟨hR1, hS1⟩
  rcases rat_comb_eq_zero_of_notMem_range hα h2 with ⟨hR2, hS2⟩
  let u : ℚ × ℚ := ((A.1 - C.1 : ℚ), (A.2 - C.2 : ℚ))
  let v : ℚ × ℚ := ((B.1 - D.1 : ℚ), (B.2 - D.2 : ℚ))
  have huv : (1 - q) • u + q • v = (0, 0) := by
    dsimp [u, v]
    dsimp [R, S] at hR1 hS1 hR2 hS2
    ext <;> dsimp <;> linarith
  have hdetQ : det2 u v = 0 := by
    have hd1 : det2 ((1 - q) • u + q • v) v = 0 := by rw [huv]; exact det2_zero_left v
    have hd2 : det2 u ((1 - q) • u + q • v) = 0 := by rw [huv]; exact det2_zero_right u
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at hd1
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add] at hd2
    linarith
  have hcast : ((det2 (A - C) (B - D) : ℤ) : ℚ) = det2 u v := by
    dsimp [u, v]
    simp [det2_def]
  exact Int.cast_injective (α := ℚ) (hcast.trans hdetQ)

/-- If one of $\alpha, \beta \in K$ lies in `Set.range (algebraMap ℚ K)` and the other does not,
then no integer quadrilateral $A, B, C, D \in \mathbb{Z}^2$ with non-parallel opposite sides solves
$E(\alpha, \beta) = (0, 0)$. -/
theorem not_hasNonParallelOppositeSides_of_mixed_mem_range_rat {K : Type*} [Field K] [CharZero K]
    {α β : K}
    (hmix : (α ∈ Set.range (algebraMap ℚ K) ∧ β ∉ Set.range (algebraMap ℚ K)) ∨
      (α ∉ Set.range (algebraMap ℚ K) ∧ β ∈ Set.range (algebraMap ℚ K)))
    {A B C D : ℤ × ℤ}
    (hsol : quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
      (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0)) :
    ¬ HasNonParallelOppositeSides A B C D := by
  rw [hasNonParallelOppositeSides_iff]
  rcases hmix with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · have hswap : quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) C)
        (castPoint (Int.castRingHom K) B) (castPoint (Int.castRingHom K) D) β α = (0, 0) := by
      rw [quadEvalRing_swap]
      exact hsol
    have h0 := det2_AC_BD_eq_zero_of_irrational_rat hβ hα hswap
    exact fun h ↦ h.1 h0
  · have h0 := det2_AC_BD_eq_zero_of_irrational_rat hα hβ hsol
    exact fun h ↦ h.2 h0

/-- Complete quadratic-field characterization: for `[Field K] [CharZero K]` with
`Module.finrank ℚ K = 2` and `α, β : K`, there exist non-collinear `A, B, C, D : ℤ × ℤ` with
non-parallel opposite sides solving `quadEvalRing ... α β = (0, 0)` if and only if $\alpha$ and
$\beta$ are either both outside `Set.range (algebraMap ℚ K)` or both in
`Set.range (algebraMap ℚ K)`. -/
theorem exists_generic_int_quad_iff_of_finrank_two {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (α β : K) :
    (∃ A B C D : ℤ × ℤ,
      ¬ AreCollinearFour A B C D ∧
        HasNonParallelOppositeSides A B C D ∧
        quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
          (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) α β = (0, 0)) ↔
      ((α ∉ Set.range (algebraMap ℚ K) ∧ β ∉ Set.range (algebraMap ℚ K)) ∨
        (α ∈ Set.range (algebraMap ℚ K) ∧ β ∈ Set.range (algebraMap ℚ K))) := by
  constructor
  · rintro ⟨A, B, C, D, _, hnp, hsol⟩
    by_cases hα : α ∈ Set.range (algebraMap ℚ K) <;>
      by_cases hβ : β ∈ Set.range (algebraMap ℚ K)
    · exact Or.inr ⟨hα, hβ⟩
    · exact False.elim (not_hasNonParallelOppositeSides_of_mixed_mem_range_rat
        (Or.inl ⟨hα, hβ⟩) hsol hnp)
    · exact False.elim (not_hasNonParallelOppositeSides_of_mixed_mem_range_rat
        (Or.inr ⟨hα, hβ⟩) hsol hnp)
    · exact Or.inl ⟨hα, hβ⟩
  · rintro (⟨hα, hβ⟩ | ⟨hα, hβ⟩)
    · obtain ⟨A, B, C, D, hnc, hsol⟩ := exists_noncollinear_int_quad_of_finrank_two hK α β
      exact ⟨A, B, C, D, hnc, hasNonParallelOppositeSides_of_notMem_range_rat hα hβ hnc hsol, hsol⟩
    · exact exists_generic_int_quad_of_mem_range_rat hα hβ

end GeneralField

/-! ### Real `IntermediateField ℚ ℝ` formulation and mixed-irrationality infinitude -/

private lemma mem_range_algebraMap_iff_not_irrational {K : IntermediateField ℚ ℝ} {x : ℝ}
    (hx : x ∈ K) :
    (⟨x, hx⟩ : K) ∈ Set.range (algebraMap ℚ K) ↔ ¬ Irrational x := by
  constructor
  · rintro ⟨q, hq⟩ h_irr
    apply h_irr
    refine ⟨q, ?_⟩
    have hval := congrArg Subtype.val hq
    simpa using hval
  · intro h_rat
    rcases exists_rat_of_not_irrational h_rat with ⟨q, rfl⟩
    exact ⟨q, Subtype.ext (by simp)⟩

private lemma quadEvalRing_intermediateField_eq_zero_iff (K : IntermediateField ℚ ℝ)
    (A B C D : ℤ × ℤ) {α β : ℝ} (hα : α ∈ K) (hβ : β ∈ K) :
    quadEvalRing (castPoint (Int.castRingHom K) A) (castPoint (Int.castRingHom K) B)
        (castPoint (Int.castRingHom K) C) (castPoint (Int.castRingHom K) D) ⟨α, hα⟩ ⟨β, hβ⟩ =
      (0, 0) ↔
      quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0) := by
  let incl : K →+* ℝ := K.toSubfield.subtype
  have hinj : Function.Injective (castPoint incl) := castPoint_injective Subtype.val_injective
  have hcomp : incl.comp (Int.castRingHom K) = Int.castRingHom ℝ :=
    RingHom.ext fun _ ↦ by simp [incl]
  rw [quadEval_eq_quadEvalRing, ← castPoint_intCast A, ← castPoint_intCast B,
    ← castPoint_intCast C, ← castPoint_intCast D, ← hcomp,
    castPoint_comp, castPoint_comp, castPoint_comp, castPoint_comp]
  change _ ↔ quadEvalRing _ _ _ _ (incl ⟨α, hα⟩) (incl ⟨β, hβ⟩) = castPoint incl (0, 0)
  rw [quadEvalRing_castPoint, hinj.eq_iff]

/-- For every real quadratic number field `K : IntermediateField ℚ ℝ` (`Module.finrank ℚ K = 2`)
and every pair `α, β ∈ K`, there exist four non-collinear integer points `A, B, C, D : ℤ × ℤ`
solving `quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem exists_noncollinear_int_quad_of_quadraticField (K : IntermediateField ℚ ℝ)
    (hK : Module.finrank ℚ K = 2) {α β : ℝ} (hα : α ∈ K) (hβ : β ∈ K) :
    ∃ A B C D : ℤ × ℤ,
      ¬ AreCollinearFour A B C D ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0) := by
  obtain ⟨A, B, C, D, hnc, hsol⟩ :=
    exists_noncollinear_int_quad_of_finrank_two hK ⟨α, hα⟩ ⟨β, hβ⟩
  exact ⟨A, B, C, D, hnc, (quadEvalRing_intermediateField_eq_zero_iff K A B C D hα hβ).mp hsol⟩

/-- For a real quadratic number field `K : IntermediateField ℚ ℝ` (`Module.finrank ℚ K = 2`) and
`α, β ∈ K`, there exist non-collinear integer vertices `A, B, C, D : ℤ × ℤ` with non-parallel
opposite sides solving `quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`
if and only if `α` and `β` are either both irrational or both rational. -/
theorem exists_generic_int_quad_iff_same_irrationality (K : IntermediateField ℚ ℝ)
    (hK : Module.finrank ℚ K = 2) {α β : ℝ} (hα : α ∈ K) (hβ : β ∈ K) :
    (∃ A B C D : ℤ × ℤ,
      ¬ AreCollinearFour A B C D ∧
        HasNonParallelOppositeSides A B C D ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) ↔
      ((Irrational α ∧ Irrational β) ∨ (¬ Irrational α ∧ ¬ Irrational β)) := by
  have hiff := exists_generic_int_quad_iff_of_finrank_two hK ⟨α, hα⟩ ⟨β, hβ⟩
  simp only [mem_range_algebraMap_iff_not_irrational, not_not,
    quadEvalRing_intermediateField_eq_zero_iff] at hiff
  exact hiff

/-- If an integer quadrilateral $ABDC$ admits a real solution $(\alpha, \beta)$ to
$E(\alpha, \beta) = (0, 0)$ in which one coordinate is irrational and the other is rational, then
the real solution set `quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)` is
infinite. -/
theorem infinite_quadSolSet_of_mixed_irrationality {A B C D : ℤ × ℤ} {α β : ℝ}
    (hmix : (Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β))
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    (quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)).Infinite := by
  rcases hmix with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · rcases exists_rat_of_not_irrational hβ with ⟨q, rfl⟩
    let R : ℚ × ℚ := ((1 - q) * (A.1 : ℚ) + q * (B.1 : ℚ), (1 - q) * (A.2 : ℚ) + q * (B.2 : ℚ))
    let S : ℚ × ℚ := ((1 - q) * (C.1 : ℚ) + q * (D.1 : ℚ), (1 - q) * (C.2 : ℚ) + q * (D.2 : ℚ))
    have h1 : (1 - α) * algebraMap ℚ ℝ R.1 + α * algebraMap ℚ ℝ S.1 = 0 := by
      have hf := congrArg Prod.fst hsol
      dsimp [R, S]
      simp only [map_add, map_mul, map_sub, map_one, map_intCast]
      simpa using hf
    have h2 : (1 - α) * algebraMap ℚ ℝ R.2 + α * algebraMap ℚ ℝ S.2 = 0 := by
      have hs := congrArg Prod.snd hsol
      dsimp [R, S]
      simp only [map_add, map_mul, map_sub, map_one, map_intCast]
      simpa using hs
    rcases rat_comb_eq_zero_of_notMem_range hα h1 with ⟨hR1, hS1⟩
    rcases rat_comb_eq_zero_of_notMem_range hα h2 with ⟨hR2, hS2⟩
    refine Set.infinite_of_injective_forall_mem (f := fun γ : ℝ ↦ (γ, (q : ℝ)))
      (fun _ _ hxy ↦ congrArg Prod.fst hxy) (fun γ ↦ ?_)
    rw [mem_quadSolSet_iff]
    dsimp [R, S] at hR1 hS1 hR2 hS2
    have hR1R : (1 - (q : ℝ)) * (A.1 : ℝ) + (q : ℝ) * (B.1 : ℝ) = 0 := by exact_mod_cast hR1
    have hS1R : (1 - (q : ℝ)) * (C.1 : ℝ) + (q : ℝ) * (D.1 : ℝ) = 0 := by exact_mod_cast hS1
    have hR2R : (1 - (q : ℝ)) * (A.2 : ℝ) + (q : ℝ) * (B.2 : ℝ) = 0 := by exact_mod_cast hR2
    have hS2R : (1 - (q : ℝ)) * (C.2 : ℝ) + (q : ℝ) * (D.2 : ℝ) = 0 := by exact_mod_cast hS2
    ext
    · simp only [quadEval_fst, intPoint_fst, hR1R, hS1R, mul_zero, add_zero]
    · simp only [quadEval_snd, intPoint_snd, hR2R, hS2R, mul_zero, add_zero]
  · rcases exists_rat_of_not_irrational hα with ⟨q, rfl⟩
    have hswap : quadEval (intPoint A) (intPoint C) (intPoint B) (intPoint D) β (q : ℝ) =
        (0, 0) := by
      rw [quadEval_eq_quadEvalRing, quadEvalRing_swap, ← quadEval_eq_quadEvalRing]
      exact hsol
    let P : ℚ × ℚ := ((1 - q) * (A.1 : ℚ) + q * (C.1 : ℚ), (1 - q) * (A.2 : ℚ) + q * (C.2 : ℚ))
    let Q : ℚ × ℚ := ((1 - q) * (B.1 : ℚ) + q * (D.1 : ℚ), (1 - q) * (B.2 : ℚ) + q * (D.2 : ℚ))
    have h1 : (1 - β) * algebraMap ℚ ℝ P.1 + β * algebraMap ℚ ℝ Q.1 = 0 := by
      have hf := congrArg Prod.fst hswap
      dsimp [P, Q]
      simp only [map_add, map_mul, map_sub, map_one, map_intCast]
      simpa using hf
    have h2 : (1 - β) * algebraMap ℚ ℝ P.2 + β * algebraMap ℚ ℝ Q.2 = 0 := by
      have hs := congrArg Prod.snd hswap
      dsimp [P, Q]
      simp only [map_add, map_mul, map_sub, map_one, map_intCast]
      simpa using hs
    rcases rat_comb_eq_zero_of_notMem_range hβ h1 with ⟨hP1, hQ1⟩
    rcases rat_comb_eq_zero_of_notMem_range hβ h2 with ⟨hP2, hQ2⟩
    refine Set.infinite_of_injective_forall_mem (f := fun γ : ℝ ↦ ((q : ℝ), γ))
      (fun _ _ hxy ↦ congrArg Prod.snd hxy) (fun γ ↦ ?_)
    rw [mem_quadSolSet_iff, quadEval_eq_beta_outer]
    dsimp [P, Q] at hP1 hQ1 hP2 hQ2
    have hP1R : (1 - (q : ℝ)) * (A.1 : ℝ) + (q : ℝ) * (C.1 : ℝ) = 0 := by exact_mod_cast hP1
    have hQ1R : (1 - (q : ℝ)) * (B.1 : ℝ) + (q : ℝ) * (D.1 : ℝ) = 0 := by exact_mod_cast hQ1
    have hP2R : (1 - (q : ℝ)) * (A.2 : ℝ) + (q : ℝ) * (C.2 : ℝ) = 0 := by exact_mod_cast hP2
    have hQ2R : (1 - (q : ℝ)) * (B.2 : ℝ) + (q : ℝ) * (D.2 : ℝ) = 0 := by exact_mod_cast hQ2
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, intPoint_fst, hP1R, hQ1R, mul_zero,
        add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, intPoint_snd, hP2R, hQ2R, mul_zero,
        add_zero]

end Papers.arxiv_2606_24693
