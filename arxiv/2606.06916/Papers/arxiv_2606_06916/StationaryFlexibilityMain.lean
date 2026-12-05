module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.StationaryFlexibility
public import Papers.arxiv_2606_06916.StationaryAbsSummability

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Stationary $k$-gKdV Flexibility (`thm:stat-gkdv-flex`)

Completes the proof of Theorem `\label{thm:stat-gkdv-flex}`
(`gkdv.tex`, L3491–3525): for every integer $k \ge 2$,
nonzero real parameters $a, b$ (`a * b ≠ 0`), and $0 < \varepsilon < 1$, there exists a
periodic weak singular stationary $k$-gKdV solution $u \in L^{k - \varepsilon}(\mathbb{T})
\setminus L^k(\mathbb{T})$ (additionally belonging to $H^{1/2 - 1/k - \varepsilon}(\mathbb{T})$
when $k \ge 3$).

## Main declarations

* `Papers.arxiv_2606_06916.stationary_gkdv_flexibility`: Theorem `\label{thm:stat-gkdv-flex}`
  for all $k \ge 2$, $a b \neq 0$, and $0 < \varepsilon < 1$.
* `Papers.arxiv_2606_06916.stationary_gkdv_flexibility_sobolev`: Sobolev-space corollary of
  Theorem `\label{thm:stat-gkdv-flex}` for $k \ge 3$.

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * Theorem `\label{thm:stat-gkdv-flex}` (L3491–3525).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti PeriodicGKdV
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Mixed Product Bound and Stationary Item 5 Closure -/

private theorem exists_statFreqBox_of_bound {f : ℤ → ℂ}
    (hf : ∃ R : ℝ, ∀ ξ : ℤ, R < |(ξ : ℝ)| → f ξ = 0) :
    ∃ S : Finset ℤ, ∀ ξ ∉ S, f ξ = 0 := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨Finset.Icc (-⌈max R 0⌉) ⌈max R 0⌉, fun ξ hξ ↦ hR ξ ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at hξ
  have hceil : R ≤ (⌈max R 0⌉ : ℝ) := (le_max_left R 0).trans (Int.le_ceil _)
  rcases hξ with h | h
  · have h1 : (⌈max R 0⌉ : ℝ) < -(ξ : ℝ) := by exact_mod_cast (by omega : ⌈max R 0⌉ < -ξ)
    linarith [neg_le_abs (ξ : ℝ)]
  · have h1 : (⌈max R 0⌉ : ℝ) < (ξ : ℝ) := by exact_mod_cast h
    linarith [le_abs_self (ξ : ℝ)]

private def statMixedProd (j r : ℕ) (w u : ℤ → ℂ) : ℝ :=
  ∑' p : (Fin j → ℤ) × (Fin r → ℤ),
    if (∑ i, p.1 i) + (∑ l, p.2 l) = 0 then (0 : ℝ)
    else (∏ i : Fin j, ‖w (p.1 i)‖) * (∏ l : Fin r, ‖u (p.2 l)‖) *
      |(((∑ i, p.1 i) + (∑ l, p.2 l) : ℤ) : ℝ)| ^ (-4 : ℝ)

private theorem statAF_add_le {k : ℕ} (hk : 2 ≤ k) {u w : ℤ → ℂ} {Su Sw : Finset ℤ}
    (hu : ∀ ξ ∉ Su, u ξ = 0) (hw : ∀ ξ ∉ Sw, w ξ = 0) :
    statAF 4 k (fun ξ ↦ u ξ + w ξ) ≤
      statAF 4 k u +
      (∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ) * statMixedProd j (k - j) w u) +
      statAF 4 k w := by
  let S := Fintype.piFinset fun _ : Fin k ↦ Su ∪ Sw
  have hvan : ∀ f : ℤ → ℂ, (∀ ξ ∉ Su ∪ Sw, f ξ = 0) →
      statAF 4 k f = ∑ ξ ∈ S, if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i : Fin k, ‖f (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := fun f hf ↦ by
    rw [statAF_def]; refine tsum_eq_sum fun ξ hξ ↦ ?_
    rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
    have h0 : ∏ i : Fin k, ‖f (ξ i)‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hf _ hi₀])
    simp [h0]
  have hsplit : ∀ A : Finset (Fin k),
      (∑ ξ ∈ S, if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) =
      statMixedProd A.card (k - A.card) w u := fun A ↦ by
    have hAc : Aᶜ.card = k - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    let e1 : Fin A.card ≃ ↥A := A.equivFin.symm
    let e2 : Fin (k - A.card) ≃ ↥(Aᶜ) :=
      (Fin.castOrderIso hAc.symm).toEquiv.trans (Aᶜ).equivFin.symm
    let ψ : (Fin k → ℤ) → (Fin A.card → ℤ) × (Fin (k - A.card) → ℤ) :=
      fun ξ ↦ (fun i ↦ ξ (e1 i).1, fun l ↦ ξ (e2 l).1)
    let φ : (Fin A.card → ℤ) × (Fin (k - A.card) → ℤ) → (Fin k → ℤ) :=
      fun p x ↦ if hx : x ∈ A then p.1 (e1.symm ⟨x, hx⟩)
        else p.2 (e2.symm ⟨x, Finset.mem_compl.2 hx⟩)
    let e : (Fin k → ℤ) ≃ (Fin A.card → ℤ) × (Fin (k - A.card) → ℤ) :=
      ⟨ψ, φ, fun ξ ↦ funext fun x ↦ by
          dsimp [ψ, φ]; split_ifs with hx
          · exact congrArg ξ (congrArg Subtype.val (e1.apply_symm_apply ⟨x, hx⟩))
          · exact congrArg ξ (congrArg Subtype.val
              (e2.apply_symm_apply ⟨x, Finset.mem_compl.2 hx⟩)),
        fun p ↦ Prod.ext
          (funext fun i ↦ by dsimp [ψ, φ]; simp [(e1 i).2])
          (funext fun l ↦ by
            have hnot : (e2 l).1 ∉ A := Finset.mem_compl.1 (e2 l).2
            dsimp [ψ, φ]; simp [hnot])⟩
    have hsum_eq : ∀ ξ : Fin k → ℤ, (∑ i, ξ i) = (∑ i, (e ξ).1 i) + (∑ l, (e ξ).2 l) := fun ξ ↦ by
      rw [← Finset.sum_add_sum_compl A ξ, ← Finset.sum_attach A, ← Finset.sum_attach Aᶜ]
      exact congrArg₂ (· + ·) (e1.sum_comp (fun x : ↥A ↦ ξ x.1)).symm
        (e2.sum_comp (fun x : ↥(Aᶜ) ↦ ξ x.1)).symm
    have hprod_eq : ∀ ξ : Fin k → ℤ,
        (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) =
          (∏ i : Fin A.card, ‖w ((e ξ).1 i)‖) * (∏ l : Fin (k - A.card), ‖u ((e ξ).2 l)‖) :=
      fun ξ ↦ by
        rw [← Finset.prod_attach A (fun x ↦ ‖w (ξ x)‖),
          ← Finset.prod_attach Aᶜ (fun x ↦ ‖u (ξ x)‖)]
        exact congrArg₂ (· * ·) (e1.prod_comp (fun x : ↥A ↦ ‖w (ξ x.1)‖)).symm
          (e2.prod_comp (fun x : ↥(Aᶜ) ↦ ‖u (ξ x.1)‖)).symm
    rw [statMixedProd, ← e.tsum_eq, tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hsum_eq ξ, hprod_eq ξ]
    · intro ξ hξ
      rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
      rw [Finset.mem_union, not_or] at hi₀; rw [← hprod_eq ξ]
      by_cases hA : i₀ ∈ A
      · rw [Finset.prod_eq_zero (f := fun i ↦ ‖w (ξ i)‖) hA (by simp [hw _ hi₀.2]), zero_mul]; simp
      · rw [Finset.prod_eq_zero (f := fun i ↦ ‖u (ξ i)‖) (Finset.mem_compl.2 hA)
          (by simp [hu _ hi₀.1]), mul_zero]; simp
  rw [hvan _ (fun ξ hξ ↦ by
    rw [Finset.mem_union, not_or] at hξ; rw [hu _ hξ.1, hw _ hξ.2, add_zero])]
  have hpt : ∀ ξ ∈ S, (if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i : Fin k, ‖u (ξ i) + w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) ≤
      ∑ A : Finset (Fin k), if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) :=
    fun ξ _ ↦ by
      split_ifs with hz
      · simp
      · rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ∏ i : Fin k, ‖u (ξ i) + w (ξ i)‖
            ≤ ∏ i : Fin k, (‖w (ξ i)‖ + ‖u (ξ i)‖) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                (norm_add_le _ _).trans_eq (add_comm _ _)
          _ = ∑ A : Finset (Fin k), (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) := by
              rw [Finset.prod_add]; exact Finset.sum_congr rfl fun A _ ↦ by
                rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  calc _ ≤ ∑ ξ ∈ S, ∑ A : Finset (Fin k), if (∑ i, ξ i) = 0 then (0 : ℝ)
            else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) *
              |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := Finset.sum_le_sum hpt
    _ = ∑ A : Finset (Fin k), ∑ ξ ∈ S, if (∑ i, ξ i) = 0 then (0 : ℝ)
          else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) *
            |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (k + 1), ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
          ∑ ξ ∈ S, if (∑ i, ξ i) = 0 then (0 : ℝ)
            else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) *
              |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
          (fun A _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using A.card_le_univ)))]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr
          (by ext A; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
    _ = _ := by
        let F : ℕ → ℝ := fun j ↦
          if j = 0 then statAF 4 k u else if j = k then statAF 4 k w
          else (Nat.choose k j : ℝ) * statMixedProd j (k - j) w u
        have hterm : ∀ j ∈ Finset.range (k + 1),
            (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
              ∑ ξ ∈ S, if (∑ i, ξ i) = 0 then (0 : ℝ)
                else (∏ i ∈ A, ‖w (ξ i)‖) * (∏ i ∈ Aᶜ, ‖u (ξ i)‖) *
                  |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) = F j := fun j _ ↦ by
          dsimp only [F]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte, Finset.powersetCard_zero, Finset.sum_singleton,
              Finset.prod_empty, one_mul, Finset.compl_empty]
            exact (hvan u fun ξ hξ ↦ hu _ fun h ↦ hξ (Finset.mem_union_left _ h)).symm
          · by_cases hjk : j = k
            · rw [hjk]; simp only [show k ≠ 0 by omega, ↓reduceIte]
              rw [show (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} by
                ext A; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
                  Finset.mem_singleton]
                exact ⟨fun h ↦ Finset.eq_univ_of_card A (by simpa using h), fun h ↦ by simp [h]⟩]
              simp only [Finset.sum_singleton, Finset.compl_univ, Finset.prod_empty, mul_one]
              exact (hvan w fun ξ hξ ↦ hw _ fun h ↦ hξ (Finset.mem_union_right _ h)).symm
            · simp only [hj0, hjk, ↓reduceIte]
              calc _ = ∑ _A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
                        statMixedProd j (k - j) w u :=
                      Finset.sum_congr rfl fun A hA ↦ by
                        simpa [(Finset.mem_powersetCard.1 hA).2] using hsplit A
                _ = (Nat.choose k j : ℝ) * statMixedProd j (k - j) w u := by
                      simp [Finset.card_powersetCard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ,
          show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ']
        have hmid : ∑ x ∈ Finset.range (k - 1), F (x + 1) =
            ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ) * statMixedProd j (k - j) w u :=
          Finset.sum_nbij' (fun x ↦ x + 1) (fun j ↦ j - 1)
            (fun x hx ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hx; omega⟩)
            (fun j hj ↦ Finset.mem_range.2 (by rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩; omega))
            (fun _ _ ↦ by omega) (fun j hj ↦ by have := (Finset.mem_Icc.1 hj).1; omega)
            fun x hx ↦ by
              have hlt : x + 1 ≠ k := by have := Finset.mem_range.1 hx; omega
              dsimp only [F]; simp [hlt]
        rw [hmid]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]; ring

private theorem statMixedProd_le_af_zf {j r : ℕ} {w u : ℤ → ℂ} {Sw Su : Finset ℤ}
    (hw : ∀ ξ ∉ Sw, w ξ = 0) (hu : ∀ ξ ∉ Su, u ξ = 0) :
    statMixedProd j r w u ≤
      (2 : ℝ) ^ ((4 : ℝ) / 2) * statAF 4 j w *
        (∑ η ∈ Fintype.piFinset (fun _ : Fin r ↦ Su),
          (∏ l : Fin r, ‖u (η l)‖) * japaneseBracket (∑ l, η l) ^ (4 : ℝ)) +
      statZF j w * statAF 4 r u := by
  let Sj := Fintype.piFinset fun _ : Fin j ↦ Sw
  let Sr := Fintype.piFinset fun _ : Fin r ↦ Su
  have hmix : statMixedProd j r w u = ∑ ξ ∈ Sj, ∑ η ∈ Sr,
      if (∑ i, ξ i) + (∑ l, η l) = 0 then (0 : ℝ)
      else (∏ i : Fin j, ‖w (ξ i)‖) * (∏ l : Fin r, ‖u (η l)‖) *
        |(((∑ i, ξ i) + (∑ l, η l) : ℤ) : ℝ)| ^ (-4 : ℝ) := by
    rw [statMixedProd, tsum_eq_sum (s := Sj ×ˢ Sr) fun p hp ↦ ?_, Finset.sum_product]
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h1 | h2
    · rw [Fintype.mem_piFinset] at h1; push Not at h1; obtain ⟨i₀, hi₀⟩ := h1
      simp [Finset.prod_eq_zero (f := fun i ↦ ‖w (p.1 i)‖) (Finset.mem_univ i₀)
        (by simp [hw _ hi₀])]
    · rw [Fintype.mem_piFinset] at h2; push Not at h2; obtain ⟨l₀, hl₀⟩ := h2
      simp [Finset.prod_eq_zero (f := fun l ↦ ‖u (p.2 l)‖) (Finset.mem_univ l₀)
        (by simp [hu _ hl₀])]
  have haf_w : statAF 4 j w = ∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then (0 : ℝ)
      else (∏ i : Fin j, ‖w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) := by
    rw [statAF_def]; refine tsum_eq_sum fun ξ hξ ↦ ?_
    rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
    simp [Finset.prod_eq_zero (f := fun i ↦ ‖w (ξ i)‖) (Finset.mem_univ i₀) (by simp [hw _ hi₀])]
  have hzf_w : statZF j w = ∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then ∏ i : Fin j, ‖w (ξ i)‖ else 0 := by
    rw [statZF_def]; refine tsum_eq_sum fun ξ hξ ↦ ?_
    rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
    simp [Finset.prod_eq_zero (f := fun i ↦ ‖w (ξ i)‖) (Finset.mem_univ i₀) (by simp [hw _ hi₀])]
  have haf_u : statAF 4 r u = ∑ η ∈ Sr, if (∑ l, η l) = 0 then (0 : ℝ)
      else (∏ l : Fin r, ‖u (η l)‖) * |((∑ l, η l : ℤ) : ℝ)| ^ (-4 : ℝ) := by
    rw [statAF_def]; refine tsum_eq_sum fun η hη ↦ ?_
    rw [Fintype.mem_piFinset] at hη; push Not at hη; obtain ⟨l₀, hl₀⟩ := hη
    simp [Finset.prod_eq_zero (f := fun l ↦ ‖u (η l)‖) (Finset.mem_univ l₀) (by simp [hu _ hl₀])]
  rw [hmix, haf_w, hzf_w, haf_u]
  have hrhs : (2 : ℝ) ^ ((4 : ℝ) / 2) * (∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i : Fin j, ‖w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) *
        (∑ η ∈ Sr, (∏ l : Fin r, ‖u (η l)‖) * japaneseBracket (∑ l, η l) ^ (4 : ℝ)) +
      (∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then ∏ i : Fin j, ‖w (ξ i)‖ else 0) *
        (∑ η ∈ Sr, if (∑ l, η l) = 0 then (0 : ℝ)
          else (∏ l : Fin r, ‖u (η l)‖) * |((∑ l, η l : ℤ) : ℝ)| ^ (-4 : ℝ)) =
      ∑ ξ ∈ Sj, ∑ η ∈ Sr,
        ((2 : ℝ) ^ ((4 : ℝ) / 2) * (if (∑ i, ξ i) = 0 then (0 : ℝ)
            else (∏ i : Fin j, ‖w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) *
          ((∏ l : Fin r, ‖u (η l)‖) * japaneseBracket (∑ l, η l) ^ (4 : ℝ)) +
         (if (∑ i, ξ i) = 0 then ∏ i : Fin j, ‖w (ξ i)‖ else 0) *
          (if (∑ l, η l) = 0 then (0 : ℝ)
            else (∏ l : Fin r, ‖u (η l)‖) * |((∑ l, η l : ℤ) : ℝ)| ^ (-4 : ℝ))) := by
    have hA : (2 : ℝ) ^ ((4 : ℝ) / 2) * (∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then (0 : ℝ)
          else (∏ i : Fin j, ‖w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) *
          (∑ η ∈ Sr, (∏ l : Fin r, ‖u (η l)‖) * japaneseBracket (∑ l, η l) ^ (4 : ℝ)) =
        ∑ ξ ∈ Sj, ∑ η ∈ Sr, (2 : ℝ) ^ ((4 : ℝ) / 2) * (if (∑ i, ξ i) = 0 then (0 : ℝ)
            else (∏ i : Fin j, ‖w (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) *
          ((∏ l : Fin r, ‖u (η l)‖) * japaneseBracket (∑ l, η l) ^ (4 : ℝ)) := by
      rw [Finset.mul_sum (s := Sj), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hB : (∑ ξ ∈ Sj, if (∑ i, ξ i) = 0 then ∏ i : Fin j, ‖w (ξ i)‖ else 0) *
          (∑ η ∈ Sr, if (∑ l, η l) = 0 then (0 : ℝ)
            else (∏ l : Fin r, ‖u (η l)‖) * |((∑ l, η l : ℤ) : ℝ)| ^ (-4 : ℝ)) =
        ∑ ξ ∈ Sj, ∑ η ∈ Sr, (if (∑ i, ξ i) = 0 then ∏ i : Fin j, ‖w (ξ i)‖ else 0) *
          (if (∑ l, η l) = 0 then (0 : ℝ)
            else (∏ l : Fin r, ‖u (η l)‖) * |((∑ l, η l : ℤ) : ℝ)| ^ (-4 : ℝ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hA, hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
  rw [hrhs]
  refine Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
  by_cases hsum : (∑ i, ξ i) + (∑ l, η l) = 0
  · simp only [hsum, ↓reduceIte]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_pos _).le _)))
      (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
  · simp only [hsum, ↓reduceIte]
    by_cases hξ : ∑ i, ξ i = 0
    · have hη : ∑ l, η l ≠ 0 := by omega
      simp only [hξ, zero_add, hη, ↓reduceIte, mul_zero, zero_mul, zero_add]
      exact le_of_eq (by ring)
    · simp only [hξ, ↓reduceIte, zero_mul, add_zero]
      have hpeet := peetre_dot_ineq (by norm_num : (0 : ℝ) ≤ 4) hsum hξ
      rw [show (∑ i, ξ i) + (∑ l, η l) - (∑ i, ξ i) = ∑ l, η l by ring] at hpeet
      calc _ ≤ ((∏ i : Fin j, ‖w (ξ i)‖) * (∏ l : Fin r, ‖u (η l)‖)) *
                ((2 : ℝ) ^ ((4 : ℝ) / 2) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ) *
                  japaneseBracket (∑ l, η l) ^ (4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpeet
                (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        _ = _ := by ring

private theorem exists_A_and_N_stat_item5 {k m q : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {b C : ℝ}
    (hb : b ≠ 0) (u E : SmoothPeriodicFun)
    (hu_supp : ∃ R : ℝ, ∀ ξ : ℤ, R < |(ξ : ℝ)| → realFourierCoeff u.eval ξ = 0)
    (hE_err : dotWienerNorm (-4) (realFourierCoeff E.eval) < |b| * (2 : ℝ) ^ (-(q : ℤ) - 200))
    (hC : statAF 4 k (realFourierCoeff u.eval) < C - (2 : ℝ) ^ (-(q : ℤ) - 100)) :
    ∃ (A : ℝ) (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
      ∀ᶠ N in atTop,
        let w := statIncrement k m N (by omega) (statAmp k b A E hpos)
        IsAbsSummableStationaryProduct k (-4) (fun _ ↦ realFourierCoeff (spAdd u w).eval) ∧
          statAF 4 k (realFourierCoeff (spAdd u w).eval) <
            C - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  have hm1 : 1 ≤ m := by omega
  let E' := spSmul b⁻¹ E
  obtain ⟨Su, hSu⟩ := exists_statFreqBox_of_bound hu_supp
  obtain ⟨Ck, hCk, hpure⟩ := statAF_increment_k_le hk b E
  have hE'_err : dotWienerNorm (-4) (realFourierCoeff E'.eval) < (2 : ℝ) ^ (-(q : ℤ) - 200) := by
    have heq : realFourierCoeff E'.eval = fun ξ ↦ ((b⁻¹ : ℝ) : ℂ) * realFourierCoeff E.eval ξ :=
      funext (realFourierCoeff_spSmul b⁻¹ E)
    rw [heq, dotWienerNorm_smul, abs_inv]
    have hbpos : 0 < |b| := abs_pos.2 hb
    calc |b|⁻¹ * dotWienerNorm (-4) (realFourierCoeff E.eval)
        < |b|⁻¹ * (|b| * (2 : ℝ) ^ (-(q : ℤ) - 200)) :=
          mul_lt_mul_of_pos_left hE_err (inv_pos.2 hbpos)
      _ = (2 : ℝ) ^ (-(q : ℤ) - 200) := inv_mul_cancel_left₀ hbpos.ne' _
  have hmix_j : ∀ j : ℕ, ∃ c > 0, 1 ≤ j →
      ∀ (N : ℕ), 4 * j ≤ 2 ^ N →
        ∀ {A : ℝ}, max (2 * wienerNorm 0 (realFourierCoeff E'.eval)) 1 ≤ A →
          ∀ (hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x),
            statMixedProd j (k - j)
                (realFourierCoeff (statIncrement k m N hm1 (statAmp k b A E hpos)).eval)
                (realFourierCoeff u.eval) ≤
              c * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
                A ^ ((j : ℝ) / (k : ℝ)) := by
    intro j; by_cases hj : 1 ≤ j
    · obtain ⟨Caf, hCaf, haf⟩ := statAF_increment_le (k := k) (j := j) (by omega) hj b E
      obtain ⟨Czf, hCzf, hzf⟩ := statZF_increment_le (k := k) (j := j) (by omega) hj b E
      let Bu : ℝ := ∑ η ∈ Fintype.piFinset (fun _ : Fin (k - j) ↦ Su),
        (∏ l : Fin (k - j), ‖realFourierCoeff u.eval (η l)‖) *
          japaneseBracket (∑ l, η l) ^ (4 : ℝ)
      have hBu0 : 0 ≤ Bu := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      let c : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 2) * Caf * (Bu + 1) +
        Czf * (statAF 4 (k - j) (realFourierCoeff u.eval) + 1)
      refine ⟨c, by have := statAF_nonneg 4 (k - j) (realFourierCoeff u.eval); positivity,
        fun _ N hN A hA_max hpos ↦ ?_⟩
      let w := statIncrement k m N hm1 (statAmp k b A E hpos)
      have hw_supp : ∀ ζ ∉ statFreqBox (sNu m N + (sMuSqrt N : ℝ)),
          realFourierCoeff w.eval ζ = 0 :=
        fun _ hζ ↦ statIncrement_coeff_eq_zero_of_notMem_box k m N hm1 _ hζ
      have hA_pos : 0 < A := zero_lt_one.trans_le ((le_max_right _ _).trans hA_max)
      have h1 := haf hm1 N hN hA_max hpos
      have h2 := hzf hm1 N hA_pos ((le_max_left _ _).trans hA_max) hpos
      have hlam_nn : 0 ≤ sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) :=
        Real.rpow_nonneg (sLam_pos m N).le _
      have hAj_nn : 0 ≤ A ^ ((j : ℝ) / (k : ℝ)) := Real.rpow_nonneg hA_pos.le _
      calc statMixedProd j (k - j) (realFourierCoeff w.eval) (realFourierCoeff u.eval)
          ≤ (2 : ℝ) ^ ((4 : ℝ) / 2) * statAF 4 j (realFourierCoeff w.eval) * Bu +
              statZF j (realFourierCoeff w.eval) * statAF 4 (k - j) (realFourierCoeff u.eval) :=
            statMixedProd_le_af_zf hw_supp hSu
        _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 2) *
              (Caf * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
                A ^ ((j : ℝ) / (k : ℝ))) * (Bu + 1) +
            (Czf * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
                A ^ ((j : ℝ) / (k : ℝ))) * (statAF 4 (k - j) (realFourierCoeff u.eval) + 1) :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith) hBu0
                (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hCaf.le hlam_nn) hAj_nn)))
              (mul_le_mul h2 (by linarith) (statAF_nonneg _ _ _)
                (mul_nonneg (mul_nonneg hCzf.le hlam_nn) hAj_nn))
        _ = c * sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) *
              A ^ ((j : ℝ) / (k : ℝ)) := by dsimp only [c]; ring
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hj⟩
  choose cf hcf_pos hcf using hmix_j
  let Cm : ℝ := 1 + ∑ j ∈ Finset.Icc 1 (k - 1), cf j
  have hCm : 0 < Cm := by
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 (k - 1), cf j := Finset.sum_nonneg fun j _ ↦ (hcf_pos j).le
    dsimp only [Cm]; linarith
  let A : ℝ := max (max (2 * wienerNorm 0 (realFourierCoeff E'.eval) + 2) 1)
    (Ck * (2 : ℝ) ^ ((q : ℤ) + 105))
  have hA_ge1 : 1 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hA_2E2 : 2 * wienerNorm 0 (realFourierCoeff E'.eval) + 2 ≤ A :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hA_2E : 2 * wienerNorm 0 (realFourierCoeff E'.eval) ≤ A := by linarith
  have hA_max : max (2 * wienerNorm 0 (realFourierCoeff E'.eval)) 1 ≤ A := max_le hA_2E hA_ge1
  have hpos : ∀ x : ℝ, 1 ≤ A - b⁻¹ * E.liftFun x := fun x ↦ by
    have hE' : |b⁻¹ * E.liftFun x| ≤ wienerNorm 0 (realFourierCoeff E'.eval) := by
      have h := abs_eval_le_wienerNorm_zero E' (x : UnitCircle)
      dsimp only [E'] at h; rw [spSmul_eval, SmoothPeriodicFun.eval_coe] at h; exact h
    linarith [le_abs_self (b⁻¹ * E.liftFun x), wienerNorm_nonneg 0 (realFourierCoeff E'.eval)]
  have hA_inv : Ck * A⁻¹ ≤ (2 : ℝ) ^ (-(q : ℤ) - 105) := by
    have hA_ck : Ck * (2 : ℝ) ^ ((q : ℤ) + 105) ≤ A := le_max_right _ _
    rw [show -(q : ℤ) - 105 = -((q : ℤ) + 105) by ring, zpow_neg,
      show Ck * A⁻¹ = Ck / A by ring, div_le_iff₀ hA_pos]
    calc Ck = (2 : ℝ) ^ (-((q : ℤ) + 105)) * (Ck * (2 : ℝ) ^ ((q : ℤ) + 105)) := by
            rw [zpow_neg]; field_simp
      _ ≤ (2 : ℝ) ^ (-((q : ℤ) + 105)) * A := mul_le_mul_of_nonneg_left hA_ck (by positivity)
      _ = ((2 : ℝ) ^ ((q : ℤ) + 105))⁻¹ * A := by rw [zpow_neg]
  have hθ_pure : -4 * sDelta m < 0 := mul_neg_of_neg_of_pos (by norm_num) (sDelta_pos m)
  let θ_mix : ℝ := (1 - sDelta m) * (((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1)
  have hθ_mix : θ_mix < 0 := mul_neg_of_pos_of_neg (by linarith [sDelta_le_quarter hm]) (by
    rw [sub_neg, div_lt_one (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast (by omega : k - 1 < k))
  let Bmix : ℝ := (∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ)) * Cm * A + 1
  have hBmix_pos : 0 < Bmix := by
    have : 0 ≤ (∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ)) * Cm * A :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hCm.le) hA_pos.le
    dsimp only [Bmix]; linarith
  have hev1 : ∀ᶠ N in atTop, 4 * k ≤ 2 ^ N := by
    filter_upwards [eventually_ge_atTop (4 * k)] with N hN
    exact le_trans hN Nat.lt_two_pow_self.le
  have hev2 := rpow_neg_eventually_le (B := Ck * (A + 1)) (by positivity) hθ_pure
    (zpow_pos zero_lt_two (-(q : ℤ) - 105)) (tendsto_sLam m)
  have hev3 := rpow_neg_eventually_le (B := Bmix) hBmix_pos.le hθ_mix
    (zpow_pos zero_lt_two (-(q : ℤ) - 103)) (tendsto_sLam m)
  refine ⟨A, hpos, ?_⟩
  filter_upwards [hev1, hev2, hev3] with N hN1 hN2 hN3
  intro w
  have hw_supp : ∀ ζ ∉ statFreqBox (sNu m N + (sMuSqrt N : ℝ)), realFourierCoeff w.eval ζ = 0 :=
    fun _ hζ ↦ statIncrement_coeff_eq_zero_of_notMem_box k m N hm1 _ hζ
  have huw_supp : ∀ ζ ∉ Su ∪ statFreqBox (sNu m N + (sMuSqrt N : ℝ)),
      realFourierCoeff (spAdd u w).eval ζ = 0 := fun ζ hζ ↦ by
    rw [Finset.mem_union, not_or] at hζ
    rw [realFourierCoeff_spAdd, hSu _ hζ.1, hw_supp _ hζ.2, add_zero]
  refine ⟨isAbsSummableStationaryProduct_of_finite_support huw_supp, ?_⟩
  have hadd_eq : realFourierCoeff (spAdd u w).eval =
      fun ξ ↦ realFourierCoeff u.eval ξ + realFourierCoeff w.eval ξ :=
    funext (realFourierCoeff_spAdd u w)
  have hexp := statAF_add_le hk hSu hw_supp
  have hpure_le : statAF 4 k (realFourierCoeff w.eval) ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have hpk := hpure hm1 N hN1 hA_pos hA_2E hpos
    have hpow_cmp : (2 : ℝ) ^ (-(q : ℤ) - 200) + (2 : ℝ) ^ (-(q : ℤ) - 105) +
        (2 : ℝ) ^ (-(q : ℤ) - 105) ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
      have h200 : (2 : ℝ) ^ (-(q : ℤ) - 200) ≤ (2 : ℝ) ^ (-(q : ℤ) - 105) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have h105 : (2 : ℝ) ^ (-(q : ℤ) - 105) = (2 : ℝ) ^ (-(q : ℤ) - 103) / 4 := by
        rw [show -(q : ℤ) - 105 = (-(q : ℤ) - 103) - 2 by ring, zpow_sub₀ two_ne_zero]; norm_num
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ) - 103) := zpow_pos zero_lt_two _
      linarith
    have hsplit : Ck * (sLam m N ^ (-4 * sDelta m) * A + sLam m N ^ (-4 * sDelta m) + A⁻¹) =
        Ck * (A + 1) * sLam m N ^ (-4 * sDelta m) + Ck * A⁻¹ := by ring
    linarith
  have hmix_le : (∑ j ∈ Finset.Icc 1 (k - 1),
      (Nat.choose k j : ℝ) * statMixedProd j (k - j) (realFourierCoeff w.eval)
        (realFourierCoeff u.eval)) ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have hterm_le : ∀ j ∈ Finset.Icc 1 (k - 1),
        (Nat.choose k j : ℝ) * statMixedProd j (k - j) (realFourierCoeff w.eval)
          (realFourierCoeff u.eval) ≤ (Nat.choose k j : ℝ) * (Cm * sLam m N ^ θ_mix * A) := by
      intro j hj; rcases Finset.mem_Icc.1 hj with ⟨hj1, hjk⟩
      have h1 := hcf j hj1 N (by omega) hA_max hpos
      have hcf_le : cf j ≤ Cm := by
        have := Finset.single_le_sum (f := cf) (fun i _ ↦ (hcf_pos i).le) hj
        dsimp only [Cm]; linarith
      have hlam_j : sLam m N ^ ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1)) ≤ sLam m N ^ θ_mix := by
        refine Real.rpow_le_rpow_of_exponent_le (one_le_sLam m N) ?_
        dsimp only [θ_mix]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [sDelta_le_quarter hm])
        have hjk' : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hjk
        have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
        linarith [div_le_div_of_nonneg_right hjk' hk0.le]
      have hA_j : A ^ ((j : ℝ) / (k : ℝ)) ≤ A :=
        (Real.rpow_le_rpow_of_exponent_le hA_ge1
          (div_le_one_of_le₀ (show (j : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : j ≤ k))
            (by positivity))).trans_eq (Real.rpow_one A)
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Nat.cast_nonneg _)
      have hlam_j_nn :=
        Real.rpow_nonneg (sLam_pos m N).le ((1 - sDelta m) * ((j : ℝ) / (k : ℝ) - 1))
      have hlam_nn := Real.rpow_nonneg (sLam_pos m N).le θ_mix
      have hAj_nn := Real.rpow_nonneg hA_pos.le ((j : ℝ) / (k : ℝ))
      gcongr
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ) * (Cm * sLam m N ^ θ_mix * A) :=
            Finset.sum_le_sum hterm_le
      _ = ((∑ j ∈ Finset.Icc 1 (k - 1), (Nat.choose k j : ℝ)) * Cm * A) * sLam m N ^ θ_mix := by
            rw [← Finset.sum_mul]; ring
      _ ≤ Bmix * sLam m N ^ θ_mix :=
            mul_le_mul_of_nonneg_right (by dsimp only [Bmix]; linarith)
              (Real.rpow_nonneg (sLam_pos m N).le _)
      _ ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := hN3
  have hgap : (2 : ℝ) ^ (-(q : ℤ) - 103) + (2 : ℝ) ^ (-(q : ℤ) - 103) ≤
      (2 : ℝ) ^ (-(q : ℤ) - 100) - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
    have h103 : (2 : ℝ) ^ (-(q : ℤ) - 103) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 8 := by
      rw [show -(q : ℤ) - 103 = (-(q : ℤ) - 100) - 3 by ring, zpow_sub₀ two_ne_zero]; norm_num
    have hq1 : (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 2 := by
      rw [show -((q + 1 : ℕ) : ℤ) - 100 = (-(q : ℤ) - 100) - 1 by push_cast; ring,
        zpow_sub₀ two_ne_zero]; norm_num
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ) - 100) := zpow_pos zero_lt_two _
    linarith
  rw [hadd_eq]; linarith

/-! ### 2. Inductive Stationary Convex Integration Sequence -/

private structure StatIterState (k : ℕ) (a b : ℝ) (q : ℕ) where
  u : SmoothPeriodicFun
  E : SmoothPeriodicFun
  R : ℕ
  hR1 : 1 ≤ R
  hrel : IsRelaxedStat k a b u E
  hsupp : ∀ ξ : ℤ, (R : ℝ) < |(ξ : ℝ)| → realFourierCoeff u.eval ξ = 0
  hE : dotWienerNorm (-4) (realFourierCoeff E.eval) < |b| * (2 : ℝ) ^ (-(q : ℤ) - 200)
  hAF : statAF 4 k (realFourierCoeff u.eval) < 1 - (2 : ℝ) ^ (-(q : ℤ) - 100)

private def statIterBase {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (hb : b ≠ 0) :
    StatIterState k a b 0 where
  u := spZero
  E := spZero
  R := 1
  hR1 := le_rfl
  hrel := isRelaxedStat_zero k a b
  hsupp ξ _ := realFourierCoeff_spZero ξ
  hE := by
    have h0 : dotWienerNorm (-4) (realFourierCoeff spZero.eval) = 0 := by
      rw [dotWienerNorm_def]; simp [realFourierCoeff_spZero]
    rw [h0]; exact mul_pos (abs_pos.2 hb) (zpow_pos zero_lt_two _)
  hAF := by
    have h0 : statAF 4 k (realFourierCoeff spZero.eval) = 0 := by
      rw [statAF_def]
      refine (tsum_congr fun ξ ↦ ?_).trans tsum_zero
      have hp0 : ∏ i : Fin k, ‖realFourierCoeff spZero.eval (ξ i)‖ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
          (by simp [realFourierCoeff_spZero])
      simp [hp0]
    rw [h0, Nat.cast_zero]
    have hlt : (2 : ℝ) ^ (-(0 : ℤ) - 100) < 1 := by
      rw [show -(0 : ℤ) - 100 = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by norm_num))
    linarith

private theorem exists_intermittency_param {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    let α : ℝ := if 3 ≤ k then max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) else 0
    ∃ m : ℕ, 2 ≤ m ∧
      (3 ≤ k → (1 + sDelta m) * α + (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2) < 0) := by
  intro α
  by_cases hk3 : 3 ≤ k
  · have hα_eq : α = max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) := by simp [α, hk3]
    set β : ℝ := (1 : ℝ) / 2 - 1 / (k : ℝ)
    have hβ_pos : 0 < β := by
      dsimp only [β]; have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3'
      linarith
    have hα_lt : α < β := by rw [hα_eq]; exact max_lt hβ_pos (by linarith)
    have hgap : 0 < β - α := sub_pos.2 hα_lt
    have hα0 : 0 ≤ α := by rw [hα_eq]; exact le_max_left _ _
    let m : ℕ := max 2 (Nat.ceil ((α + β) / (β - α)) + 1)
    refine ⟨m, le_max_left _ _, fun _ ↦ ?_⟩
    have hm_gt : (α + β) / (β - α) < (2 : ℝ) ^ m := by
      have h1 : (α + β) / (β - α) ≤ (Nat.ceil ((α + β) / (β - α)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((α + β) / (β - α)) : ℝ) < (m : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 2 _))
      have h3 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hδ : sDelta m * (α + β) < β - α := by
      rw [sDelta_def, zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hgap).1 hm_gt
    have hrew : (1 + sDelta m) * α + (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2) =
        sDelta m * (α + β) - (β - α) := by dsimp only [β]; ring
    linarith
  · exact ⟨2, le_rfl, fun h ↦ absurd h hk3⟩

private theorem statIterStep {k m q : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) {a b ε : ℝ}
    (hb : b ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_neg : 3 ≤ k →
      (1 + sDelta m) * (if 3 ≤ k then max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) else 0) +
        (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / 2) < 0)
    (st : StatIterState k a b q) :
    ∃ (w : SmoothPeriodicFun) (st' : StatIterState k a b (q + 1)),
      st'.u = spAdd st.u w ∧
      2 * st.R < st'.R ∧
      (∀ ξ : ℤ, realFourierCoeff w.eval ξ ≠ 0 →
        2 * (st.R : ℝ) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| ≤ (st'.R : ℝ)) ∧
      (eLpNorm w.eval (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure).toReal ≤
        (1 / 2 : ℝ) ^ (q + 1) ∧
      (3 ≤ k → dotSobolevNorm (if 3 ≤ k then max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) else 0)
        (realFourierCoeff w.eval) ≤ (1 / 2 : ℝ) ^ (q + 1)) ∧
      (1 / 2 : ℝ) ≤ (eLpNorm w.eval (k : ℝ≥0∞) circleMeasure).toReal := by
  have hm1 : 1 ≤ m := by omega
  let α : ℝ := if 3 ≤ k then max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) else 0
  have hα0 : 0 ≤ α := by dsimp only [α]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  let p_r : ℝ := (k : ℝ) - ε
  have hp_r_gt1 : 1 < p_r := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p_r]; linarith
  let p : ℝ≥0∞ := ENNReal.ofReal p_r
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_r_gt1.le
  have hp_toReal : p.toReal = p_r := ENNReal.toReal_ofReal (by linarith)
  obtain ⟨A, hpos, hev_AF⟩ := exists_A_and_N_stat_item5 (C := 1) hk hm hb st.u st.E
    ⟨(st.R : ℝ), st.hsupp⟩ st.hE st.hAF
  let c := statAmp k b A st.E hpos
  let Mc : ℝ := wienerNorm 0 (realFourierCoeff c.eval) + 1
  have hMc : 0 < Mc := by linarith [wienerNorm_nonneg 0 (realFourierCoeff c.eval)]
  have hcM : ∀ x, |c.eval x| ≤ Mc := fun x ↦ (abs_eval_le_wienerNorm_zero c x).trans (by linarith)
  have hev_E := statNextError_dotWiener_eventually_le hk hm (a := a) hb st.u st.E hpos
    (η := |b| * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 201))
    (mul_pos (abs_pos.2 hb) (zpow_pos zero_lt_two _))
  have hev_Lk := statIncrement_Lk_lower hk hm hpos
  have hev_sep : ∀ᶠ N in atTop, 2 * (st.R : ℝ) < (sMu N : ℝ) - 2 * (sMuSqrt N : ℝ) := by
    filter_upwards [tendsto_sMuSqrt.eventually_ge_atTop (max 4 (2 * (st.R : ℝ) + 1))] with N hN
    have h4 : (4 : ℝ) ≤ (sMuSqrt N : ℝ) := (le_max_left _ _).trans hN
    have hR : 2 * (st.R : ℝ) + 1 ≤ (sMuSqrt N : ℝ) := (le_max_right _ _).trans hN
    have hsq : (sMuSqrt N : ℝ) ^ 2 = (sMu N : ℝ) := by
      rw [sMuSqrt_def, sMu_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
    nlinarith
  obtain ⟨CLp, hCLp, hLp_bd⟩ := statIncrement_eLpNorm_le k
  have hθ_Lp : (1 - sDelta m) * ((1 : ℝ) / (k : ℝ) - 1 / p_r) < 0 := by
    refine mul_neg_of_pos_of_neg (by linarith [sDelta_le_quarter hm]) ?_
    rw [sub_neg]
    exact one_div_lt_one_div_of_lt (by linarith) (by dsimp only [p_r]; linarith)
  have hev_Lp : ∀ᶠ N in atTop,
      (eLpNorm (statIncrement k m N hm1 c).eval p circleMeasure).toReal ≤
        (1 / 2 : ℝ) ^ (q + 1) := by
    filter_upwards [rpow_neg_eventually_le (B := CLp * Mc) (by positivity) hθ_Lp
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (q + 1)) (tendsto_sLam m)] with N hN
    have h1 := hLp_bd (m := m) (N := N) hm1 c hMc.le hcM hp1
    rw [hp_toReal] at h1
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hCLp.le hMc.le)
        (Real.rpow_nonneg (sLam_pos m N).le _)))).trans hN
  have hev_H : ∀ᶠ N in atTop,
      3 ≤ k → dotSobolevNorm α (realFourierCoeff (statIncrement k m N hm1 c).eval) ≤
        (1 / 2 : ℝ) ^ (q + 1) := by
    by_cases hk3 : 3 ≤ k
    · obtain ⟨CH, hCH, hH_bd⟩ := statIncrement_dotSobolevNorm_le k
      filter_upwards [rpow_neg_eventually_le (B := CH * Mc * (4 : ℝ) ^ α) (by positivity)
        (hα_neg hk3) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (q + 1)) (tendsto_sLam m)] with N hN
      intro _; exact (hH_bd (m := m) (N := N) hm1 c hMc.le hcM hα0).trans hN
    · exact Eventually.of_forall fun _ h ↦ absurd h hk3
  obtain ⟨N, hAF_N, hE_N, hLk_N, hsep_N, hLp_N, hH_N⟩ :=
    (hev_AF.and (hev_E.and (hev_Lk.and (hev_sep.and (hev_Lp.and hev_H))))).exists
  let w := statIncrement k m N hm1 c
  let R' : ℕ := max (2 * st.R + 1) (Nat.ceil (2 * (sNu m N + (sMuSqrt N : ℝ))) + 1)
  have hR'_gt : 2 * st.R < R' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hR'_ge_w : 2 * (sNu m N + (sMuSqrt N : ℝ)) ≤ (R' : ℝ) := by
    calc 2 * (sNu m N + (sMuSqrt N : ℝ))
        ≤ (Nat.ceil (2 * (sNu m N + (sMuSqrt N : ℝ))) : ℝ) := Nat.le_ceil _
      _ ≤ ((Nat.ceil (2 * (sNu m N + (sMuSqrt N : ℝ))) + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (R' : ℝ) := by exact_mod_cast le_max_right (2 * st.R + 1) _
  have hw_supp : ∀ ξ : ℤ, realFourierCoeff w.eval ξ ≠ 0 →
      2 * (st.R : ℝ) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| ≤ (R' : ℝ) := fun ξ hξ ↦ by
    have ⟨hlow, hhi⟩ := statIncrement_freq_support k m N hm1 c hξ
    exact ⟨lt_of_lt_of_le hsep_N hlow, hhi.trans hR'_ge_w⟩
  have hE_lt : dotWienerNorm (-4) (realFourierCoeff (statNextError k a b st.u st.E w).eval) <
      |b| * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 200) := by
    refine lt_of_le_of_lt hE_N (mul_lt_mul_of_pos_left ?_ (abs_pos.2 hb))
    exact zpow_lt_zpow_right₀ one_lt_two (by omega)
  refine ⟨w, ⟨spAdd st.u w, statNextError k a b st.u st.E w, R', by have := st.hR1; omega,
    isRelaxedStat_step (by omega) st.hrel, fun ξ hξ ↦ ?_, hE_lt, hAF_N.2⟩,
    rfl, hR'_gt, hw_supp, hLp_N, hH_N, hLk_N⟩
  have hu0 : realFourierCoeff st.u.eval ξ = 0 :=
    st.hsupp ξ (lt_of_le_of_lt (by exact_mod_cast (by omega : st.R ≤ R')) hξ)
  have hw0 : realFourierCoeff w.eval ξ = 0 := by
    by_contra hne; linarith [(hw_supp ξ hne).2]
  rw [realFourierCoeff_spAdd, hu0, hw0, add_zero]

/-! ### 3. Limit Passage Helpers -/

private theorem norm_realFourierCoeff_sub_le_lp {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g : Lp ℝ p circleMeasure) (ξ : ℤ) :
    ‖realFourierCoeff (f : UnitCircle → ℝ) ξ - realFourierCoeff (g : UnitCircle → ℝ) ξ‖ ≤
      ‖f - g‖ := by
  have hf1 : Integrable (f : UnitCircle → ℝ) circleMeasure :=
    memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent hp)
  have hg1 : Integrable (g : UnitCircle → ℝ) circleMeasure :=
    memLp_one_iff_integrable.1 ((Lp.memLp g).mono_exponent hp)
  have hdiff : realFourierCoeff (f : UnitCircle → ℝ) ξ - realFourierCoeff (g : UnitCircle → ℝ) ξ =
      realFourierCoeff ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) ξ := by
    have hf_int : Integrable (fun t : UnitCircle ↦
        fourier (-ξ) t • (((f : UnitCircle → ℝ) t : ℂ))) circleMeasure :=
      (Complex.ofRealCLM.integrable_comp hf1).fourier_smul (-ξ)
    have hg_int : Integrable (fun t : UnitCircle ↦
        fourier (-ξ) t • (((g : UnitCircle → ℝ) t : ℂ))) circleMeasure :=
      (Complex.ofRealCLM.integrable_comp hg1).fourier_smul (-ξ)
    rw [realFourierCoeff_congr_ae (Lp.coeFn_sub f g) ξ, realFourierCoeff_apply,
      realFourierCoeff_apply, realFourierCoeff_apply, fourierCoeff, fourierCoeff, fourierCoeff,
      ← integral_sub hf_int hg_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [Pi.sub_apply, Complex.ofReal_sub]; ring)
  rw [hdiff]
  have hfg1 : Integrable ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) circleMeasure :=
    memLp_one_iff_integrable.1 ((Lp.memLp (f - g)).mono_exponent hp)
  calc ‖realFourierCoeff ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) ξ‖
      ≤ ∫ x : UnitCircle, |((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) x| ∂circleMeasure :=
        norm_realFourierCoeff_le _ ξ
    _ = (eLpNorm ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) 1 circleMeasure).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
          ← ofReal_integral_norm_eq_lintegral_eNorm hfg1,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm)
    _ ≤ (eLpNorm ((f - g : Lp ℝ p circleMeasure) : UnitCircle → ℝ) p circleMeasure).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top (f - g)) (eLpNorm_le_eLpNorm_of_exponent_le hp)
    _ = ‖f - g‖ := (Lp.norm_def (f - g)).symm

private theorem abs_rpow_mul_norm_coeff_le_derivN (ψ : SmoothPeriodicFun) (n : ℕ) :
    ∃ C > 0, ∀ ξ : ℤ, |(ξ : ℝ)| ^ n * ‖realFourierCoeff ψ.eval ξ‖ ≤ C := by
  let B : ℝ := (∫ x : UnitCircle, |(ψ.derivN n).eval x| ∂circleMeasure) + 1
  refine ⟨B, by
    have h0 : 0 ≤ ∫ x : UnitCircle, |(ψ.derivN n).eval x| ∂circleMeasure :=
      integral_nonneg fun x ↦ abs_nonneg _
    dsimp only [B]; linarith, fun ξ ↦ ?_⟩
  have hd := ψ.realFourierCoeff_derivN n ξ
  have hle_B : ‖realFourierCoeff (ψ.derivN n).eval ξ‖ ≤ B :=
    (norm_realFourierCoeff_le _ ξ).trans (by dsimp only [B]; linarith)
  rw [hd, norm_mul, norm_pow, show ‖(2 * Real.pi * I * (ξ : ℂ))‖ = 2 * Real.pi * |(ξ : ℝ)| by
    simp [abs_of_pos Real.pi_pos]] at hle_B
  have h1 : |(ξ : ℝ)| ≤ 2 * Real.pi * |(ξ : ℝ)| := by
    nlinarith [Real.two_le_pi, abs_nonneg (ξ : ℝ)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 n)
    (norm_nonneg _)).trans hle_B

private theorem isAbsSummableStationaryProduct_mono {k : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {f : Fin k → ℤ → ℂ} (hf : IsAbsSummableStationaryProduct k (-s₁) f) :
    IsAbsSummableStationaryProduct k (-s₂) f := by
  rw [isAbsSummableStationaryProduct_def] at hf ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ ?_) hf
  split_ifs with hz
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hz) (by linarith)

private theorem tendsto_nonZeroStationaryProdCoeff_of_dom {k : ℕ} {c : ℕ → ℤ → ℂ} {u : ℤ → ℂ}
    (hu : IsAbsSummableStationaryProduct k (-4) (fun _ ↦ u))
    (hdom : ∀ q ξ, ‖c q ξ‖ ≤ ‖u ξ‖)
    (hlim : ∀ ξ, Tendsto (fun q ↦ c q ξ) atTop (𝓝 (u ξ)))
    {η : ℤ} (hη : η ≠ 0) :
    Tendsto (fun q ↦ nonZeroStationaryProdCoeff k (fun _ ↦ c q) η) atTop
      (𝓝 (nonZeroStationaryProdCoeff k (fun _ ↦ u) η)) := by
  simp_rw [nonZeroStationaryProdCoeff_of_ne_zero _ _ hη]
  have hfib : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ ∏ i : Fin k, ‖u (ξ.1 i)‖ := by
    have hsub := ((isAbsSummableStationaryProduct_def k (-4) _).1 hu).subtype
      (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η)
    refine (hsub.mul_right (|(η : ℝ)| ^ (-4 : ℝ))⁻¹).congr fun ξ ↦ ?_
    change (if ∑ i, ξ.1 i = 0 then (0 : ℝ) else
      (∏ i, ‖u (ξ.1 i)‖) * |((∑ i, ξ.1 i : ℤ) : ℝ)| ^ (-4 : ℝ)) * (|(η : ℝ)| ^ (-4 : ℝ))⁻¹ = _
    rw [ξ.2]; simp [hη]
  refine tendsto_tsum_of_dominated_convergence hfib (fun ξ ↦ ?_)
    (Eventually.of_forall fun q ξ ↦ ?_)
  · have hprod : ∀ s : Finset (Fin k),
        Tendsto (fun q ↦ ∏ i ∈ s, c q (ξ.1 i)) atTop (𝓝 (∏ i ∈ s, u (ξ.1 i))) := fun s ↦
      Finset.induction_on s (by simp) fun i s his ih ↦ by
        simpa [Finset.prod_insert his] using (hlim (ξ.1 i)).mul ih
    exact hprod Finset.univ
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hdom q (ξ.1 i)

private theorem norm_nonZeroStationaryProdCoeff_le_fiber {k : ℕ} {c u : ℤ → ℂ}
    (hu : IsAbsSummableStationaryProduct k (-4) (fun _ ↦ u))
    (hdom : ∀ ξ, ‖c ξ‖ ≤ ‖u ξ‖) {η : ℤ} (hη : η ≠ 0) :
    ‖nonZeroStationaryProdCoeff k (fun _ ↦ c) η‖ ≤
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i : Fin k, ‖u (ξ.1 i)‖ := by
  rw [nonZeroStationaryProdCoeff_of_ne_zero _ _ hη]
  have hfib : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ ∏ i : Fin k, ‖u (ξ.1 i)‖ := by
    have hsub := ((isAbsSummableStationaryProduct_def k (-4) _).1 hu).subtype
      (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η)
    refine (hsub.mul_right (|(η : ℝ)| ^ (-4 : ℝ))⁻¹).congr fun ξ ↦ ?_
    change (if ∑ i, ξ.1 i = 0 then (0 : ℝ) else
      (∏ i, ‖u (ξ.1 i)‖) * |((∑ i, ξ.1 i : ℤ) : ℝ)| ^ (-4 : ℝ)) * (|(η : ℝ)| ^ (-4 : ℝ))⁻¹ = _
    rw [ξ.2]; simp [hη]
  have hpt : ∀ ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
      ‖∏ i : Fin k, c (ξ.1 i)‖ ≤ ∏ i : Fin k, ‖u (ξ.1 i)‖ := fun ξ ↦ by
    rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hdom (ξ.1 i)
  have hsum_c : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ ‖∏ i : Fin k, c (ξ.1 i)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hfib
  exact (norm_tsum_le_tsum_norm hsum_c).trans (hsum_c.tsum_le_tsum hpt hfib)

private theorem summable_fiber_rpow_neg4 {k : ℕ} {u : ℤ → ℂ}
    (hu : IsAbsSummableStationaryProduct k (-4) (fun _ ↦ u)) :
    Summable fun η : ℤ ↦ if η = 0 then (0 : ℝ)
      else (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i : Fin k, ‖u (ξ.1 i)‖) *
        |(η : ℝ)| ^ (-4 : ℝ) := by
  let e : (Σ η : ℤ, {ξ : Fin k → ℤ // ∑ i, ξ i = η}) ≃ (Fin k → ℤ) :=
    ⟨fun p ↦ p.2.1, fun ξ ↦ ⟨∑ i, ξ i, ⟨ξ, rfl⟩⟩,
      fun ⟨η, ⟨ξ, hξ⟩⟩ ↦ by cases hξ; rfl, fun _ ↦ rfl⟩
  have hsig : Summable fun p : (Σ η : ℤ, {ξ : Fin k → ℤ // ∑ i, ξ i = η}) ↦
      if p.1 = 0 then (0 : ℝ) else (∏ i : Fin k, ‖u (p.2.1 i)‖) * |(p.1 : ℝ)| ^ (-4 : ℝ) := by
    refine (e.summable_iff.2 ((isAbsSummableStationaryProduct_def k (-4) _).1 hu)).congr fun p ↦ ?_
    change (if ∑ i, p.2.1 i = 0 then (0 : ℝ) else
      (∏ i, ‖u (p.2.1 i)‖) * |((∑ i, p.2.1 i : ℤ) : ℝ)| ^ (-4 : ℝ)) = _
    rw [p.2.2]
  refine hsig.sigma.congr fun η ↦ ?_
  by_cases hη : η = 0
  · simp [hη]
  · simp only [hη, ↓reduceIte, tsum_mul_right]

private theorem mem_realCircleSobolev_of_memDotSobolev {s α : ℝ} (hs : s ≤ α) (hα : 0 ≤ α)
    {u : UnitCircle → ℝ} (hdot : MemDotSobolev α (realFourierCoeff u)) :
    ∃ u_H : RealCircleSobolev s, ∀ ξ : ℤ, u_H.toCircleSobolev.coeff ξ = realFourierCoeff u ξ := by
  let M : ℝ := max ((2 : ℝ) ^ (2 * α)) 1
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hmem : Memℓp (fun n : ℤ ↦ (CircleSobolev.weight s n : ℝ) • realFourierCoeff u n) 2 := by
    rw [CircleSobolev.memℓp_weight_smul_iff]
    let g0 : ℤ → ℝ := fun n ↦ if n = 0 then (CircleSobolev.weight s 0 * ‖realFourierCoeff u 0‖) ^ 2
      else 0
    have hs0 : Summable g0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [g0, Finset.notMem_singleton.1 hn]
    have hdot' : Summable fun n : ℤ ↦
        M * (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (2 * α) * ‖realFourierCoeff u n‖ ^ 2) :=
      ((memDotSobolev_def α _).1 hdot).mul_left M
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hs0.add hdot')
    by_cases hn : n = 0
    · subst hn; simp [g0]
    · simp only [g0, hn, ↓reduceIte, zero_add]
      rw [mul_pow, ← Real.rpow_natCast (CircleSobolev.weight s n), CircleSobolev.weight_def,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |(n : ℝ)|), Nat.cast_ofNat, mul_comm s 2]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hw : (1 + |(n : ℝ)|) ^ (2 * s) ≤ M * |(n : ℝ)| ^ (2 * α) := by
        by_cases hs0' : 0 ≤ s
        · calc (1 + |(n : ℝ)|) ^ (2 * s)
              ≤ (2 * |(n : ℝ)|) ^ (2 * s) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
            _ = (2 : ℝ) ^ (2 * s) * |(n : ℝ)| ^ (2 * s) :=
                Real.mul_rpow zero_le_two (abs_nonneg _)
            _ ≤ (2 : ℝ) ^ (2 * α) * |(n : ℝ)| ^ (2 * α) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
                  (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
                  (by positivity) (by positivity)
            _ ≤ M * |(n : ℝ)| ^ (2 * α) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · push Not at hs0'
          calc (1 + |(n : ℝ)|) ^ (2 * s)
              ≤ (1 : ℝ) ^ (2 * s) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg (n : ℝ)])
                  (by linarith)
            _ = 1 := Real.one_rpow _
            _ ≤ M * |(n : ℝ)| ^ (2 * α) := by
                have h1 : (1 : ℝ) ≤ M := le_max_right _ _
                have h2 : (1 : ℝ) ≤ |(n : ℝ)| ^ (2 * α) := Real.one_le_rpow hn1 (by linarith)
                nlinarith
      calc (1 + |(n : ℝ)|) ^ (2 * s) * ‖realFourierCoeff u n‖ ^ 2
          ≤ (M * |(n : ℝ)| ^ (2 * α)) * ‖realFourierCoeff u n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = M * (|(n : ℝ)| ^ (2 * α) * ‖realFourierCoeff u n‖ ^ 2) := by ring
  exact ⟨⟨⟨realFourierCoeff u, hmem⟩, realFourierCoeff_neg u⟩, fun _ ↦ rfl⟩

/-! ### 4. Main Theorems -/

/-- **Theorem:** For every integer $k \ge 2$, nonzero real
coefficients $a, b$ (`a * b ≠ 0`), and $0 < \varepsilon < 1$, there exists a periodic weak
singular stationary $k$-gKdV solution $u \in L^{k - \varepsilon}(\mathbb{T}) \setminus
L^k(\mathbb{T})$. When $k \ge 3$, $u$ additionally belongs to
$H^{1/2 - 1/k - \varepsilon}(\mathbb{T})$. -/
theorem stationary_gkdv_flexibility {k : ℕ} (hk : 2 ≤ k) {a b ε : ℝ} (hab : a * b ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (u : Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure)
      (u_sob : RealCircleSobolev (-1)),
      (∀ ξ : ℤ, u_sob.toCircleSobolev.coeff ξ = realFourierCoeff (u : UnitCircle → ℝ) ξ) ∧
      ¬ MemLp (u : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure ∧
      IsWeakSingularStationaryGKdVSol k a b (-1) u_sob ∧
      (3 ≤ k → ∃ u_H : RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε),
        (∀ ξ : ℤ, u_H.toCircleSobolev.coeff ξ = realFourierCoeff (u : UnitCircle → ℝ) ξ) ∧
        IsWeakSingularStationaryGKdVSol k a b ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) u_H) := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  let α : ℝ := if 3 ≤ k then max 0 ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) else 0
  have hα0 : 0 ≤ α := by dsimp only [α]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  obtain ⟨m, hm, hα_neg⟩ := exists_intermittency_param (k := k) hε0
  let p_r : ℝ := (k : ℝ) - ε
  have hp_r_gt1 : 1 < p_r := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [p_r]; linarith
  let p : ℝ≥0∞ := ENNReal.ofReal p_r
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_r_gt1.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  let stepFun : ∀ (q : ℕ) (st : StatIterState k a b q),
      Σ' (w : SmoothPeriodicFun) (st' : StatIterState k a b (q + 1)),
        st'.u = spAdd st.u w ∧ 2 * st.R < st'.R ∧
        (∀ ξ : ℤ, realFourierCoeff w.eval ξ ≠ 0 →
          2 * (st.R : ℝ) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| ≤ (st'.R : ℝ)) ∧
        (eLpNorm w.eval p circleMeasure).toReal ≤ (1 / 2 : ℝ) ^ (q + 1) ∧
        (3 ≤ k → dotSobolevNorm α (realFourierCoeff w.eval) ≤ (1 / 2 : ℝ) ^ (q + 1)) ∧
        (1 / 2 : ℝ) ≤ (eLpNorm w.eval (k : ℝ≥0∞) circleMeasure).toReal := fun q st ↦
    let h := statIterStep hk hm hb hε0 hε1 hα_neg st
    ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose_spec (Classical.choose_spec h)⟩
  let S : ∀ q : ℕ, StatIterState k a b q := fun q ↦
    Nat.rec (statIterBase hk hb) (fun n prev ↦ (stepFun n prev).2.1) q
  let w : ℕ → SmoothPeriodicFun := fun q ↦ (stepFun q (S q)).1
  have hSu_succ : ∀ q : ℕ, (S (q + 1)).u = spAdd (S q).u (w q) :=
    fun q ↦ (stepFun q (S q)).2.2.1
  have hSR_step : ∀ q : ℕ, 2 * (S q).R < (S (q + 1)).R :=
    fun q ↦ (stepFun q (S q)).2.2.2.1
  have hw_supp : ∀ q : ℕ, ∀ ξ : ℤ, realFourierCoeff (w q).eval ξ ≠ 0 →
      2 * ((S q).R : ℝ) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| ≤ ((S (q + 1)).R : ℝ) :=
    fun q ↦ (stepFun q (S q)).2.2.2.2.1
  have hw_Lp : ∀ q : ℕ, (eLpNorm (w q).eval p circleMeasure).toReal ≤ (1 / 2 : ℝ) ^ (q + 1) :=
    fun q ↦ (stepFun q (S q)).2.2.2.2.2.1
  have hw_H : ∀ q : ℕ, 3 ≤ k → dotSobolevNorm α (realFourierCoeff (w q).eval) ≤
      (1 / 2 : ℝ) ^ (q + 1) :=
    fun q ↦ (stepFun q (S q)).2.2.2.2.2.2.1
  have hw_Lk : ∀ q : ℕ, (1 / 2 : ℝ) ≤ (eLpNorm (w q).eval (k : ℝ≥0∞) circleMeasure).toReal :=
    fun q ↦ (stepFun q (S q)).2.2.2.2.2.2.2
  have hSR_mono : ∀ {q₁ q₂ : ℕ}, q₁ ≤ q₂ → (S q₁).R ≤ (S q₂).R := by
    intro q₁ q₂ hle; induction hle with
    | refl => exact le_rfl
    | @step m _ ih => change (S q₁).R ≤ (S (m + 1)).R; have := hSR_step m; omega
  have hSR_ge : ∀ q : ℕ, q + 1 ≤ (S q).R := by
    intro q; induction q with
    | zero => exact (S 0).hR1
    | succ n ih => have := hSR_step n; omega
  -- 1. Extract the limit `u ∈ L^{k - ε}(𝕋)` via completeness of `Lp`.
  let uLp : ℕ → Lp ℝ p circleMeasure := fun q ↦
    ((S q).u.continuous_eval.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp (S q).u.eval
  have huLp_cauchy : CauchySeq uLp := by
    refine cauchySeq_of_le_geometric_two (C := 1) fun q ↦ ?_
    rw [dist_eq_norm, Lp.norm_def]
    have hae : ((uLp q - uLp (q + 1) : Lp ℝ p circleMeasure) : UnitCircle → ℝ) =ᵐ[circleMeasure]
        -(w q).eval := by
      filter_upwards [Lp.coeFn_sub (uLp q) (uLp (q + 1)), MemLp.coeFn_toLp
        ((S q).u.continuous_eval.memLp_of_hasCompactSupport (.of_compactSpace _)),
        MemLp.coeFn_toLp
          ((S (q + 1)).u.continuous_eval.memLp_of_hasCompactSupport (.of_compactSpace _))]
        with x hsub hq hq1
      rw [hsub, Pi.sub_apply, Pi.neg_apply, hq, hq1, hSu_succ q, spAdd_eval]; ring
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
    exact (hw_Lp q).trans_eq (by rw [pow_succ', one_div, inv_pow]; ring)
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete huLp_cauchy
  -- 2. Exact Fourier coefficient stabilization on `|ξ| ≤ 2 R_q`.
  have hcoeff_tend : ∀ ξ : ℤ,
      Tendsto (fun q ↦ realFourierCoeff (S q).u.eval ξ) atTop
        (𝓝 (realFourierCoeff (u : UnitCircle → ℝ) ξ)) := fun ξ ↦ by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_tend δ hδ
    refine ⟨N, fun q hq ↦ ?_⟩
    rw [dist_eq_norm]
    have hcoe : realFourierCoeff (uLp q : UnitCircle → ℝ) ξ =
        realFourierCoeff (S q).u.eval ξ :=
      realFourierCoeff_congr_ae (MemLp.coeFn_toLp
        ((S q).u.continuous_eval.memLp_of_hasCompactSupport (.of_compactSpace _))) ξ
    rw [← hcoe]
    exact (norm_realFourierCoeff_sub_le_lp hp1 (uLp q) u ξ).trans_lt
      (by simpa [dist_eq_norm] using hN q hq)
  have hcoeff_const : ∀ q n : ℕ, ∀ ξ : ℤ, |(ξ : ℝ)| ≤ 2 * ((S q).R : ℝ) →
      realFourierCoeff (S (q + n)).u.eval ξ = realFourierCoeff (S q).u.eval ξ := by
    intro q n ξ hξ; induction n with
    | zero => rfl
    | succ r ih =>
      rw [← Nat.add_assoc, hSu_succ, realFourierCoeff_spAdd, ih]
      have hw0 : realFourierCoeff (w (q + r)).eval ξ = 0 := by
        by_contra hne
        have hlow := (hw_supp (q + r) ξ hne).1
        have hmono : ((S q).R : ℝ) ≤ ((S (q + r)).R : ℝ) := by
          exact_mod_cast hSR_mono (Nat.le_add_right q r)
        linarith
      rw [hw0, add_zero]
  have hcoeff_eq : ∀ q : ℕ, ∀ ξ : ℤ, |(ξ : ℝ)| ≤ 2 * ((S q).R : ℝ) →
      realFourierCoeff (u : UnitCircle → ℝ) ξ = realFourierCoeff (S q).u.eval ξ := fun q ξ hξ ↦
    tendsto_nhds_unique ((hcoeff_tend ξ).comp (tendsto_add_atTop_nat q))
      (tendsto_const_nhds.congr fun n ↦ by
        simpa [Function.comp_apply, Nat.add_comm] using (hcoeff_const q n ξ hξ).symm)
  have hcoeff_dom : ∀ q : ℕ, ∀ ξ : ℤ,
      ‖realFourierCoeff (S q).u.eval ξ‖ ≤ ‖realFourierCoeff (u : UnitCircle → ℝ) ξ‖ := fun q ξ ↦ by
    by_cases hle : |(ξ : ℝ)| ≤ ((S q).R : ℝ)
    · rw [hcoeff_eq q ξ (by linarith [show (0 : ℝ) ≤ ((S q).R : ℝ) by positivity])]
    · push Not at hle; rw [(S q).hsupp ξ hle, norm_zero]; exact norm_nonneg _
  -- 3. Construct `u_sob : RealCircleSobolev (-1)` and prove absolute summability.
  let u1 : Lp ℝ 1 circleMeasure :=
    ((Lp.memLp u).mono_exponent hp1).toLp (u : UnitCircle → ℝ)
  let u_sob : RealCircleSobolev (-1) := lpOneToRealCircleSobolev u1
  have hu_sob_coeff : ∀ ξ : ℤ,
      u_sob.toCircleSobolev.coeff ξ = realFourierCoeff (u : UnitCircle → ℝ) ξ := fun ξ ↦ by
    rw [lpOneToRealCircleSobolev_coeff]
    exact realFourierCoeff_congr_ae (MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent hp1)) ξ
  have hu_abs4 : IsAbsSummableStationaryProduct k (-4)
      (fun _ ↦ realFourierCoeff (u : UnitCircle → ℝ)) := by
    rw [isAbsSummableStationaryProduct_def]
    refine summable_of_sum_le (c := 1) (fun _ ↦ by split_ifs <;> positivity) fun F ↦ ?_
    let M : ℕ := F.sup fun ξ ↦ Finset.univ.sup fun i : Fin k ↦ (ξ i).natAbs
    have hbound : ∀ ξ ∈ F, ∀ i : Fin k, |(ξ i : ℝ)| ≤ 2 * ((S M).R : ℝ) := fun ξ hξ i ↦ by
      have h1 : (ξ i).natAbs ≤ M :=
        (Finset.le_sup (f := fun i : Fin k ↦ (ξ i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun ξ ↦ Finset.univ.sup fun i : Fin k ↦ (ξ i).natAbs) hξ)
      have h2 : |(ξ i : ℝ)| = ((ξ i).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h3 : (M : ℝ) ≤ ((S M).R : ℝ) := by
        exact_mod_cast (by have := hSR_ge M; omega : M ≤ (S M).R)
      rw [h2]; linarith [show ((ξ i).natAbs : ℝ) ≤ (M : ℝ) by exact_mod_cast h1]
    have heq : ∑ ξ ∈ F, (if (∑ i, ξ i) = 0 then (0 : ℝ)
          else (∏ i : Fin k, ‖realFourierCoeff (u : UnitCircle → ℝ) (ξ i)‖) *
            |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) =
        ∑ ξ ∈ F, (if (∑ i, ξ i) = 0 then (0 : ℝ)
          else (∏ i : Fin k, ‖realFourierCoeff (S M).u.eval (ξ i)‖) *
            |((∑ i, ξ i : ℤ) : ℝ)| ^ (-4 : ℝ)) :=
      Finset.sum_congr rfl fun ξ hξ ↦ by
        split_ifs
        · rfl
        · congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hcoeff_eq M (ξ i) (hbound ξ hξ i)]
    obtain ⟨SM, hSM⟩ := exists_statFreqBox_of_bound ⟨((S M).R : ℝ), (S M).hsupp⟩
    have hsum_M := (isAbsSummableStationaryProduct_def k (-4) _).1
      (isAbsSummableStationaryProduct_of_finite_support (k := k) (s := -4) hSM)
    rw [heq]
    calc _ ≤ statAF 4 k (realFourierCoeff (S M).u.eval) := by
            rw [statAF_def]; exact hsum_M.sum_le_tsum F fun _ _ ↦ by split_ifs <;> positivity
      _ ≤ 1 := by linarith [(S M).hAF, zpow_pos (zero_lt_two (α := ℝ)) (-(M : ℤ) - 100)]
  -- 4. Pass to the limit in the weak singular stationary equation.
  have hweak_u : ∀ ψ : SmoothPeriodicFun,
      -a * fourierPairing (realFourierCoeff (u : UnitCircle → ℝ))
          (realFourierCoeff (ψ.derivN 3).eval) -
        b * dotFourierPairing
          (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (u : UnitCircle → ℝ)))
          (realFourierCoeff (ψ.derivN 1).eval) = 0 := fun ψ ↦ by
    have hlin : Tendsto (fun q ↦ fourierPairing (realFourierCoeff (S q).u.eval)
        (realFourierCoeff (ψ.derivN 3).eval)) atTop
        (𝓝 (fourierPairing (realFourierCoeff (u : UnitCircle → ℝ))
          (realFourierCoeff (ψ.derivN 3).eval))) := by
      simp_rw [fourierPairing_def]
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      have hCu : ∀ ξ : ℤ, ‖realFourierCoeff (u : UnitCircle → ℝ) ξ‖ ≤
          ∫ x : UnitCircle, |(u : UnitCircle → ℝ) x| ∂circleMeasure :=
        fun ξ ↦ norm_realFourierCoeff_le _ ξ
      refine tendsto_tsum_of_dominated_convergence
        ((summable_norm_coeff (ψ.derivN 3)).mul_left
          (∫ x : UnitCircle, |(u : UnitCircle → ℝ) x| ∂circleMeasure))
        (fun ξ ↦ (hcoeff_tend ξ).mul tendsto_const_nhds)
        (Eventually.of_forall fun q ξ ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right ((hcoeff_dom q ξ).trans (hCu ξ)) (norm_nonneg _)
    have hnl : Tendsto (fun q ↦ dotFourierPairing
        (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (S q).u.eval))
        (realFourierCoeff (ψ.derivN 1).eval)) atTop
        (𝓝 (dotFourierPairing
          (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (u : UnitCircle → ℝ)))
          (realFourierCoeff (ψ.derivN 1).eval))) := by
      simp_rw [dotFourierPairing_def]
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      obtain ⟨Cψ, hCψ, hψ_dec⟩ := abs_rpow_mul_norm_coeff_le_derivN (ψ.derivN 1) 4
      refine tendsto_tsum_of_dominated_convergence
        ((summable_fiber_rpow_neg4 hu_abs4).mul_left Cψ)
        (fun η ↦ by
          by_cases hη : η = 0
          · simp [hη]
          · simp only [hη, ↓reduceIte]
            exact (tendsto_nonZeroStationaryProdCoeff_of_dom hu_abs4 hcoeff_dom hcoeff_tend hη).mul
              tendsto_const_nhds)
        (Eventually.of_forall fun q η ↦ ?_)
      by_cases hη : η = 0
      · simp [hη]
      · simp only [hη, ↓reduceIte, norm_mul, Complex.norm_conj]
        have hη_pos : (0 : ℝ) < |(η : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hη)
        have hψ_b : ‖realFourierCoeff (ψ.derivN 1).eval η‖ ≤ Cψ * |(η : ℝ)| ^ (-4 : ℝ) := by
          have h1 := hψ_dec η
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη_pos.le,
            Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hη_pos 4), mul_comm]
          exact h1
        calc ‖nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (S q).u.eval) η‖ *
              ‖realFourierCoeff (ψ.derivN 1).eval η‖
            ≤ (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
                ∏ i : Fin k, ‖realFourierCoeff (u : UnitCircle → ℝ) (ξ.1 i)‖) *
              (Cψ * |(η : ℝ)| ^ (-4 : ℝ)) :=
              mul_le_mul (norm_nonZeroStationaryProdCoeff_le_fiber hu_abs4 (hcoeff_dom q) hη)
                hψ_b (norm_nonneg _)
                (tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = _ := by ring
    have hrhs : Tendsto (fun q ↦ -dotFourierPairing (realFourierCoeff (S q).E.eval)
        (realFourierCoeff (ψ.derivN 1).eval)) atTop (𝓝 0) := by
      obtain ⟨Cψ, hCψ, hψ_dec⟩ := abs_rpow_mul_norm_coeff_le_derivN (ψ.derivN 1) 4
      refine squeeze_zero_norm (fun q ↦ ?_)
        (show Tendsto (fun q : ℕ ↦ (Cψ * |b| * (2 : ℝ) ^ (-200 : ℤ)) * (1 / 2 : ℝ) ^ q)
          atTop (𝓝 0) by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (Cψ * |b| * (2 : ℝ) ^ (-200 : ℤ)))
      rw [Real.norm_eq_abs, abs_neg, dotFourierPairing_def]
      have hE_sum := (memDotWiener_def (-4) (realFourierCoeff (S q).E.eval)).1
        ((S q).E.memDotWiener (-4))
      have hpt : ∀ ξ : ℤ, ‖if ξ = 0 then (0 : ℂ) else realFourierCoeff (S q).E.eval ξ *
            starRingEnd ℂ (realFourierCoeff (ψ.derivN 1).eval ξ)‖ ≤
          Cψ * (if ξ = 0 then (0 : ℝ) else
            |(ξ : ℝ)| ^ (-4 : ℝ) * ‖realFourierCoeff (S q).E.eval ξ‖) := fun ξ ↦ by
        split_ifs with hξ
        · simp
        · rw [norm_mul, Complex.norm_conj]
          have hξ_pos : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hξ)
          have hψ_b : ‖realFourierCoeff (ψ.derivN 1).eval ξ‖ ≤ Cψ * |(ξ : ℝ)| ^ (-4 : ℝ) := by
            have h1 := hψ_dec ξ
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ_pos.le,
              Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hξ_pos 4), mul_comm]
            exact h1
          exact (mul_le_mul_of_nonneg_left hψ_b (norm_nonneg _)).trans_eq (by ring)
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hE_sum.mul_left Cψ)
      calc |(∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else realFourierCoeff (S q).E.eval ξ *
              starRingEnd ℂ (realFourierCoeff (ψ.derivN 1).eval ξ)).re|
          ≤ ‖∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else realFourierCoeff (S q).E.eval ξ *
              starRingEnd ℂ (realFourierCoeff (ψ.derivN 1).eval ξ)‖ := Complex.abs_re_le_norm _
        _ ≤ ∑' ξ : ℤ, ‖if ξ = 0 then (0 : ℂ) else realFourierCoeff (S q).E.eval ξ *
              starRingEnd ℂ (realFourierCoeff (ψ.derivN 1).eval ξ)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' ξ : ℤ, Cψ * (if ξ = 0 then (0 : ℝ) else
              |(ξ : ℝ)| ^ (-4 : ℝ) * ‖realFourierCoeff (S q).E.eval ξ‖) :=
            hnorm_sum.tsum_le_tsum hpt (hE_sum.mul_left Cψ)
        _ = Cψ * dotWienerNorm (-4) (realFourierCoeff (S q).E.eval) := by
            rw [tsum_mul_left, dotWienerNorm_def]
        _ ≤ Cψ * (|b| * (2 : ℝ) ^ (-(q : ℤ) - 200)) :=
            mul_le_mul_of_nonneg_left (S q).hE.le hCψ.le
        _ = (Cψ * |b| * (2 : ℝ) ^ (-200 : ℤ)) * (1 / 2 : ℝ) ^ q := by
            rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow]
            ring
    have hlhs : Tendsto (fun q ↦
        -a * fourierPairing (realFourierCoeff (S q).u.eval) (realFourierCoeff (ψ.derivN 3).eval) -
        b * dotFourierPairing
          (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (S q).u.eval))
          (realFourierCoeff (ψ.derivN 1).eval)) atTop
        (𝓝 (-a * fourierPairing (realFourierCoeff (u : UnitCircle → ℝ))
            (realFourierCoeff (ψ.derivN 3).eval) -
          b * dotFourierPairing
            (nonZeroStationaryProdCoeff k (fun _ ↦ realFourierCoeff (u : UnitCircle → ℝ)))
            (realFourierCoeff (ψ.derivN 1).eval))) :=
      (hlin.const_mul (-a)).sub (hnl.const_mul b)
    exact tendsto_nhds_unique hlhs (hrhs.congr fun q ↦ (isRelaxedStat_weak (S q).hrel ψ).symm)
  -- 5. Show `u ∉ L^k(𝕋)` via Littlewood-Paley projection convergence.
  have hnot_Lk : ¬ MemLp (u : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure := by
    intro huk_mem
    have : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ k)⟩
    let uk : Lp ℝ (k : ℝ≥0∞) circleMeasure := huk_mem.toLp (u : UnitCircle → ℝ)
    have huk_ae : (uk : UnitCircle → ℝ) =ᵐ[circleMeasure] (u : UnitCircle → ℝ) :=
      MemLp.coeFn_toLp huk_mem
    have hproj_eq : ∀ q : ℕ, lpProj ((S q).R : ℝ) (uk : UnitCircle → ℝ) = (S q).u.eval := by
      intro q
      have hRpos : (0 : ℝ) < ((S q).R : ℝ) := by
        exact_mod_cast (by have := (S q).hR1; omega : 0 < (S q).R)
      have hsame : lpProj ((S q).R : ℝ) (uk : UnitCircle → ℝ) =
          lpProj ((S q).R : ℝ) (S q).u.eval := by
        ext x; apply Complex.ofReal_injective
        rw [ofReal_lpProj, ofReal_lpProj]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        by_cases hmult : lpCutoffMult ((S q).R : ℝ) ξ = 0
        · simp [hmult]
        · have hle : |(ξ : ℝ)| ≤ 2 * ((S q).R : ℝ) :=
            le_of_not_ge fun hge ↦ hmult (lpCutoffMult_eq_zero hRpos hge)
          rw [realFourierCoeff_congr_ae huk_ae ξ, hcoeff_eq q ξ hle]
      rw [hsame]
      refine lpProj_eq_self_of_coeff_support (S q).u.continuous_eval fun ξ hξ ↦ ?_
      exact lpCutoffMult_eq_one_of_le hRpos (le_of_not_gt fun hgt ↦ hξ ((S q).hsupp ξ hgt))
    have hdiff_norm : ∀ q : ℕ, (1 / 2 : ℝ) ≤
        ‖lpProjLp ((S (q + 1)).R : ℝ) (k : ℝ≥0∞) uk - lpProjLp ((S q).R : ℝ) (k : ℝ≥0∞) uk‖ := by
      intro q
      rw [Lp.norm_def]
      have hae : ((lpProjLp ((S (q + 1)).R : ℝ) (k : ℝ≥0∞) uk -
            lpProjLp ((S q).R : ℝ) (k : ℝ≥0∞) uk : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
            UnitCircle → ℝ) =ᵐ[circleMeasure] (w q).eval := by
        filter_upwards [Lp.coeFn_sub (lpProjLp ((S (q + 1)).R : ℝ) (k : ℝ≥0∞) uk)
            (lpProjLp ((S q).R : ℝ) (k : ℝ≥0∞) uk),
          lpProjLp_coeFn ((S (q + 1)).R : ℝ) (k : ℝ≥0∞) uk,
          lpProjLp_coeFn ((S q).R : ℝ) (k : ℝ≥0∞) uk] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, hproj_eq (q + 1), hproj_eq q, hSu_succ q, spAdd_eval]; ring
      rw [eLpNorm_congr_ae hae]
      exact hw_Lk q
    have hR_tend : Tendsto (fun q : ℕ ↦ (S q).R) atTop atTop :=
      tendsto_atTop_mono hSR_ge (tendsto_add_atTop_nat 1)
    have hP_tend : Tendsto (fun q : ℕ ↦ lpProjLp ((S q).R : ℝ) (k : ℝ≥0∞) uk) atTop (𝓝 uk) :=
      (lpProj_lp_tendsto (ENNReal.natCast_ne_top k) uk).comp hR_tend
    have hsub_tend : Tendsto (fun q : ℕ ↦
        ‖lpProjLp ((S (q + 1)).R : ℝ) (k : ℝ≥0∞) uk - lpProjLp ((S q).R : ℝ) (k : ℝ≥0∞) uk‖)
        atTop (𝓝 0) := by
      have h := ((hP_tend.comp (tendsto_add_atTop_nat 1)).sub hP_tend).norm
      simpa [sub_self] using h
    have hle0 : (1 / 2 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsub_tend (Eventually.of_forall hdiff_norm)
    linarith
  -- 6. Assemble `u_sob` and the conditional Sobolev lift `u_H` for `k ≥ 3`.
  have hweak_of_coeff : ∀ {s : ℝ} (v : RealCircleSobolev s),
      (∀ ξ : ℤ, v.toCircleSobolev.coeff ξ = realFourierCoeff (u : UnitCircle → ℝ) ξ) →
      IsWeakSingularStationaryGKdVSol k a b s v := fun {s} v hv ↦ by
    rw [isWeakSingularStationaryGKdVSol_def, funext hv]
    exact ⟨⟨4, fun s' hs' ↦ isAbsSummableStationaryProduct_mono hs' hu_abs4⟩, hweak_u⟩
  refine ⟨u, u_sob, hu_sob_coeff, hnot_Lk, hweak_of_coeff u_sob hu_sob_coeff, fun hk3 ↦ ?_⟩
  have hdot_sq : ∀ q : ℕ, dotSobolevNormSq α (realFourierCoeff (S q).u.eval) ≤ 1 := by
    have hrec : ∀ q : ℕ, dotSobolevNormSq α (realFourierCoeff (S q).u.eval) ≤
        1 - (1 / 2 : ℝ) ^ q := by
      intro q; induction q with
      | zero =>
        have h0 : dotSobolevNormSq α (realFourierCoeff (S 0).u.eval) = 0 := by
          change dotSobolevNormSq α (realFourierCoeff spZero.eval) = 0
          rw [dotSobolevNormSq_def]; simp [realFourierCoeff_spZero]
        rw [h0]; norm_num
      | succ n ih =>
        have hdisj : ∀ ξ : ℤ,
            ‖realFourierCoeff (S (n + 1)).u.eval ξ‖ ^ 2 =
              ‖realFourierCoeff (S n).u.eval ξ‖ ^ 2 + ‖realFourierCoeff (w n).eval ξ‖ ^ 2 :=
          fun ξ ↦ by
            rw [hSu_succ n, realFourierCoeff_spAdd]
            by_cases hle : |(ξ : ℝ)| ≤ ((S n).R : ℝ)
            · have hw0 : realFourierCoeff (w n).eval ξ = 0 := by
                by_contra hne
                have := (hw_supp n ξ hne).1
                linarith [show (0 : ℝ) ≤ ((S n).R : ℝ) by positivity]
              simp [hw0]
            · push Not at hle; rw [(S n).hsupp ξ hle]; simp
        have hadd_sq : dotSobolevNormSq α (realFourierCoeff (S (n + 1)).u.eval) =
            dotSobolevNormSq α (realFourierCoeff (S n).u.eval) +
              dotSobolevNormSq α (realFourierCoeff (w n).eval) := by
          have hs_u : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else
              |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff (S n).u.eval ξ‖ ^ 2 := by
            obtain ⟨Su, hSu⟩ := exists_statFreqBox_of_bound ⟨((S n).R : ℝ), (S n).hsupp⟩
            exact summable_of_ne_finset_zero (s := Su) fun ξ hξ ↦ by simp [hSu ξ hξ]
          have hs_w : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else
              |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff (w n).eval ξ‖ ^ 2 := by
            obtain ⟨Sw, hSw⟩ := exists_statFreqBox_of_bound
              ⟨((S (n + 1)).R : ℝ), fun ξ hξ ↦ by by_contra hne; linarith [(hw_supp n ξ hne).2]⟩
            exact summable_of_ne_finset_zero (s := Sw) fun ξ hξ ↦ by simp [hSw ξ hξ]
          rw [dotSobolevNormSq_def, dotSobolevNormSq_def, dotSobolevNormSq_def,
            ← hs_u.tsum_add hs_w]
          exact tsum_congr fun ξ ↦ by split_ifs <;> [simp; (rw [hdisj ξ]; ring)]
        have hw_sq : dotSobolevNormSq α (realFourierCoeff (w n).eval) ≤
            ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
          rw [← dotSobolevNorm_sq]
          exact pow_le_pow_left₀ (dotSobolevNorm_nonneg _ _) (hw_H n hk3) 2
        have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1) := by
          rw [sq, pow_succ]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          have hle1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        linarith
    intro q; linarith [hrec q, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q by positivity]
  have hdot_u : MemDotSobolev α (realFourierCoeff (u : UnitCircle → ℝ)) := by
    rw [memDotSobolev_def]
    refine summable_of_sum_le (c := 1) (fun _ ↦ by split_ifs <;> positivity) fun F ↦ ?_
    let M : ℕ := F.sup Int.natAbs
    have heq : ∑ ξ ∈ F, (if ξ = 0 then (0 : ℝ) else
          |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff (u : UnitCircle → ℝ) ξ‖ ^ 2) =
        ∑ ξ ∈ F, (if ξ = 0 then (0 : ℝ) else
          |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff (S M).u.eval ξ‖ ^ 2) :=
      Finset.sum_congr rfl fun ξ hξ ↦ by
        have h1 : |(ξ : ℝ)| ≤ 2 * ((S M).R : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have hleM : ξ.natAbs ≤ M := Finset.le_sup hξ
          have hMR : M ≤ (S M).R := by have := hSR_ge M; omega
          have : (ξ.natAbs : ℝ) ≤ ((S M).R : ℝ) := by exact_mod_cast hleM.trans hMR
          linarith
        rw [hcoeff_eq M ξ h1]
    obtain ⟨SM, hSM⟩ := exists_statFreqBox_of_bound ⟨((S M).R : ℝ), (S M).hsupp⟩
    have hsM : Summable fun ξ : ℤ ↦
        if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff (S M).u.eval ξ‖ ^ 2 :=
      summable_of_ne_finset_zero (s := SM) fun ξ hξ ↦ by simp [hSM ξ hξ]
    rw [heq]
    exact (hsM.sum_le_tsum F fun _ _ ↦ by split_ifs <;> positivity).trans
      (by rw [← dotSobolevNormSq_def]; exact hdot_sq M)
  have hs_le_α : (1 : ℝ) / 2 - 1 / (k : ℝ) - ε ≤ α := by
    dsimp only [α]; simp only [hk3, ↓reduceIte]; exact le_max_right _ _
  obtain ⟨u_H, hu_H⟩ := mem_realCircleSobolev_of_memDotSobolev hs_le_α hα0 hdot_u
  exact ⟨u_H, hu_H, hweak_of_coeff u_H hu_H⟩

/-- Sobolev-space corollary of Theorem `\label{thm:stat-gkdv-flex}` for $k \ge 3$: produces
$u \in (L^{k - \varepsilon}(\mathbb{T}) \cap H^{1/2 - 1/k - \varepsilon}(\mathbb{T}))
\setminus L^k(\mathbb{T})$ solving the stationary $k$-gKdV equation in the weak singular
sense. -/
theorem stationary_gkdv_flexibility_sobolev {k : ℕ} (hk : 3 ≤ k) {a b ε : ℝ} (hab : a * b ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (u : Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure)
      (u_H : RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
      (∀ ξ : ℤ, u_H.toCircleSobolev.coeff ξ = realFourierCoeff (u : UnitCircle → ℝ) ξ) ∧
      ¬ MemLp (u : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure ∧
      IsWeakSingularStationaryGKdVSol k a b ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) u_H := by
  obtain ⟨u, _, _, hnot_Lk, _, hsobo⟩ :=
    stationary_gkdv_flexibility (show 2 ≤ k by omega) hab hε0 hε1
  obtain ⟨u_H, hu_H, hweak_H⟩ := hsobo hk
  exact ⟨u, u_H, hu_H, hnot_Lk, hweak_H⟩

end Papers.arxiv_2606_06916
