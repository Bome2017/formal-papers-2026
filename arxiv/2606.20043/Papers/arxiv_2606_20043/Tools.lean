module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Papers.arxiv_2606_20043.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Combinatorial and Probabilistic Tools for Symmetric Differences

Formalization of the three foundational tools in Section 2 of L. Feng, Z. Huang, Q. Wang, and
Y. Wu, *Improved bound on symmetric differences of intersecting families* (`arXiv:2606.20043`),
proved under standard Lean axioms.

## Main declarations

- `theorem_L79`: Theorem 2.1 (`\ref{L79}`, Lovász's form of the Kruskal–Katona theorem).
- `theorem_cros`: Theorem 2.2 (`\ref{cros}`, Katona–Lovász cross-intersecting shadow bound).
- `card_avoidFamily_concentration`, `theorem_concen`: Theorem 2.3 (`\ref{concen}`, the
  Frankl–Kiselev–Kupavskii concentration inequality for `|𝒢(\overline{H})|`), proved from scratch
  via finite-set exponential moment induction, Cauchy–Schwarz variance control on the Johnson
  incidence operator, and the Freedman quadratic exponential bound.
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Theorem 2.1 (`\ref{L79}`): Lovász's Kruskal–Katona Theorem -/

/-- Lovász's Kruskal–Katona shadow bound: on any finite ground type `α`, if a `k`-uniform family
`ℱ` satisfies `Ring.choose x k ≤ (#ℱ : ℝ)` for some real `x ≥ k`, then for every integer `p ≤ k`,
`Ring.choose x p ≤ (#(shadowLevel p ℱ) : ℝ)`. -/
theorem theorem_L79 {α : Type*} [Fintype α] [DecidableEq α] {k p : ℕ} (hp : p ≤ k)
    {x : ℝ} (hx : (k : ℝ) ≤ x) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : Ring.choose x k ≤ (#ℱ : ℝ)) :
    Ring.choose x p ≤ (#(shadowLevel p ℱ) : ℝ) := by
  rw [shadowLevel_eq_shadow_iterate hp hℱ]
  have hiter := Finset.choose_sub_le_card_shadow_iterate (k := k - p) (Nat.sub_le k p) hx hℱ hcard
  simpa [Nat.sub_sub_self hp] using hiter

/-! ### Theorem 2.2 (`\ref{cros}`): Cross-Intersecting Shadow Bound -/

/-- Cross-intersecting shadow bound: for `k + ℓ ≤ |α|`, if a `k`-uniform family `ℱ` and an
`ℓ`-uniform family `𝒢` on `α` are cross-intersecting and `Ring.choose x (|α| - k) ≤ (#ℱ : ℝ)` for
some real `x ≥ |α| - k`, then `(#𝒢 : ℝ) ≤ (|α|).choose ℓ - Ring.choose x ℓ`. -/
theorem theorem_cros {α : Type*} [Fintype α] [DecidableEq α] {k ℓ : ℕ}
    (hkl : k + ℓ ≤ Fintype.card α) {x : ℝ} (hx : ((Fintype.card α - k : ℕ) : ℝ) ≤ x)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)))
    (hFcard : Ring.choose x (Fintype.card α - k) ≤ (#ℱ : ℝ)) :
    (#𝒢 : ℝ) ≤ ((Fintype.card α).choose ℓ : ℝ) - Ring.choose x ℓ := by
  set n := Fintype.card α
  have haddNat : #𝒢 + #(∂^[n - k - ℓ] ℱᶜˢ) ≤ n.choose ℓ :=
    Finset.card_add_card_shadow_iterate_compls_le_choose hkl hℱ h𝒢 hcross
  have haddR : (#𝒢 : ℝ) + (#(∂^[n - k - ℓ] ℱᶜˢ) : ℝ) ≤ (n.choose ℓ : ℝ) := by
    exact_mod_cast haddNat
  have hcomplCard : (#(ℱᶜˢ) : ℝ) = (#ℱ : ℝ) := by
    exact_mod_cast Finset.card_compls ℱ
  have hshad : Ring.choose x ℓ ≤ (#(∂^[n - k - ℓ] ℱᶜˢ) : ℝ) := by
    have hiter := Finset.choose_sub_le_card_shadow_iterate (r := n - k) (k := n - k - ℓ)
      (by omega) hx hℱ.compls (by rwa [hcomplCard])
    simpa [show n - k - (n - k - ℓ) = ℓ by omega] using hiter
  linarith

/-! ### Theorem 2.3 (`\ref{concen}`): Frankl–Kiselev–Kupavskii Concentration Inequality -/

/-- Finite Cauchy–Schwarz inequality on a `Finset`. -/
private lemma sum_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  by_cases hg : ∑ i ∈ s, g i ^ 2 = 0
  · have hzero : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hnonneg : ∀ j ∈ s, 0 ≤ g j ^ 2 := fun j _ ↦ sq_nonneg (g j)
      have hsq : g i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hg i hi
      exact sq_eq_zero_iff.mp hsq
    have hlhs : ∑ i ∈ s, f i * g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
    rw [hlhs, hg, mul_zero]
    norm_num
  · have hgpos : 0 < ∑ i ∈ s, g i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)) (Ne.symm hg)
    set c : ℝ := (∑ i ∈ s, f i * g i) / (∑ i ∈ s, g i ^ 2)
    have h0 : 0 ≤ ∑ i ∈ s, (f i - c * g i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (f i - c * g i) ^ 2 =
        (∑ i ∈ s, f i ^ 2) - 2 * c * (∑ i ∈ s, f i * g i) + c ^ 2 * (∑ i ∈ s, g i ^ 2) := by
      calc
        ∑ i ∈ s, (f i - c * g i) ^ 2
            = ∑ i ∈ s, (f i ^ 2 - 2 * c * (f i * g i) + c ^ 2 * g i ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = (∑ i ∈ s, f i ^ 2) - 2 * c * (∑ i ∈ s, f i * g i) + c ^ 2 * (∑ i ∈ s, g i ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum]
    rw [hexp] at h0
    have hmul : 0 ≤ ((∑ i ∈ s, f i ^ 2) - 2 * c * (∑ i ∈ s, f i * g i) +
        c ^ 2 * (∑ i ∈ s, g i ^ 2)) * (∑ i ∈ s, g i ^ 2) :=
      mul_nonneg h0 hgpos.le
    have hsimp : ((∑ i ∈ s, f i ^ 2) - 2 * c * (∑ i ∈ s, f i * g i) +
        c ^ 2 * (∑ i ∈ s, g i ^ 2)) * (∑ i ∈ s, g i ^ 2) =
        (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2 := by
      dsimp [c]
      field_simp [hgpos.ne']
      ring
    linarith

/-- Number of `ℓ`-subsets of `W` containing a fixed element `x ∈ W`. -/
private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α] {W : Finset α}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : α} (hx : x ∈ W) :
    #{G ∈ W.powersetCard ℓ | x ∈ G} = (#W - 1).choose (ℓ - 1) := by
  have hbi : (W.powersetCard ℓ).filter (fun G ↦ x ∈ G) =
      ((W.erase x).powersetCard (ℓ - 1)).image (insert x) := by
    ext G
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hGW, hGcard⟩, hxG⟩
      refine ⟨G.erase x, ⟨?_, ?_⟩, insert_erase hxG⟩
      · exact erase_subset_erase x hGW
      · rw [card_erase_of_mem hxG, hGcard]
    · rintro ⟨T, ⟨hTW, hTcard⟩, rfl⟩
      have hxT : x ∉ T := fun h ↦ (notMem_erase x W) (hTW h)
      refine ⟨⟨insert_subset_iff.mpr ⟨hx, hTW.trans (erase_subset x W)⟩, ?_⟩,
        mem_insert_self x T⟩
      rw [card_insert_of_notMem hxT, hTcard]
      omega
  rw [hbi, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem hx]
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hx1 : x ∉ T₁ := fun h ↦ (notMem_erase x W) ((mem_powersetCard.mp hT₁).1 h)
    have hx2 : x ∉ T₂ := fun h ↦ (notMem_erase x W) ((mem_powersetCard.mp hT₂).1 h)
    have := congrArg (fun S : Finset α ↦ S.erase x) hEq
    simpa [erase_insert hx1, erase_insert hx2] using this

/-- Number of `ℓ`-subsets of `W` containing two distinct elements `x, y ∈ W`. -/
private lemma card_powersetCard_filter_mem_mem {α : Type*} [DecidableEq α] {W : Finset α}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x y : α} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    #{G ∈ W.powersetCard ℓ | x ∈ G ∧ y ∈ G} =
      if ℓ = 1 then 0 else (#W - 2).choose (ℓ - 2) := by
  split_ifs with h1
  · subst h1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro G hG ⟨hxG, hyG⟩
    have hcard : #G = 1 := (mem_powersetCard.mp hG).2
    have h2 : ({x, y} : Finset α) ⊆ G := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxG
      · exact (mem_singleton.mp hz') ▸ hyG
    have hle := card_le_card h2
    rw [card_pair hxy, hcard] at hle
    omega
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hbi : (W.powersetCard ℓ).filter (fun G ↦ x ∈ G ∧ y ∈ G) =
        (((W.erase x).erase y).powersetCard (ℓ - 2)).image (fun T ↦ insert x (insert y T)) := by
      ext G
      simp only [mem_filter, mem_powersetCard, mem_image]
      constructor
      · rintro ⟨⟨hGW, hGcard⟩, hxG, hyG⟩
        refine ⟨(G.erase x).erase y, ⟨?_, ?_⟩, ?_⟩
        · exact erase_subset_erase y (erase_subset_erase x hGW)
        · have hyGx : y ∈ G.erase x := mem_erase.mpr ⟨hxy.symm, hyG⟩
          rw [card_erase_of_mem hyGx, card_erase_of_mem hxG, hGcard]
          omega
        · have hyGx : y ∈ G.erase x := mem_erase.mpr ⟨hxy.symm, hyG⟩
          rw [insert_erase hyGx, insert_erase hxG]
      · rintro ⟨T, ⟨hTW, hTcard⟩, rfl⟩
        have hyT : y ∉ T := fun h ↦ (notMem_erase y (W.erase x)) (hTW h)
        have hxT : x ∉ T := fun h ↦ (notMem_erase x W) ((erase_subset y (W.erase x)) (hTW h))
        have hxins : x ∉ insert y T := by simp [hxy, hxT]
        have hTsub : T ⊆ W := hTW.trans ((erase_subset y (W.erase x)).trans (erase_subset x W))
        refine ⟨⟨insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hy, hTsub⟩⟩, ?_⟩,
          mem_insert_self x _, mem_insert_of_mem (mem_insert_self y _)⟩
        rw [card_insert_of_notMem hxins, card_insert_of_notMem hyT, hTcard]
        omega
    rw [hbi, card_image_of_injOn]
    · have hyWx : y ∈ W.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [card_powersetCard, card_erase_of_mem hyWx, card_erase_of_mem hx, Nat.sub_sub]
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hy1 : y ∉ T₁ := fun h ↦ (notMem_erase y (W.erase x)) ((mem_powersetCard.mp hT₁).1 h)
      have hx1 : x ∉ T₁ := fun h ↦
        (notMem_erase x W) ((erase_subset y (W.erase x)) ((mem_powersetCard.mp hT₁).1 h))
      have hy2 : y ∉ T₂ := fun h ↦ (notMem_erase y (W.erase x)) ((mem_powersetCard.mp hT₂).1 h)
      have hx2 : x ∉ T₂ := fun h ↦
        (notMem_erase x W) ((erase_subset y (W.erase x)) ((mem_powersetCard.mp hT₂).1 h))
      have h1' : x ∉ insert y T₁ := by simp [hxy, hx1]
      have h2' : x ∉ insert y T₂ := by simp [hxy, hx2]
      have := congrArg (fun S : Finset α ↦ (S.erase x).erase y) hEq
      simpa [erase_insert h1', erase_insert h2', erase_insert hy1, erase_insert hy2] using this

/-- Degree sum identity on a `ℓ`-uniform family `𝒢 ⊆ W.powersetCard ℓ`. -/
private lemma sum_deg_eq {α : Type*} [DecidableEq α] {W : Finset α} {ℓ : ℕ}
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢 ⊆ W.powersetCard ℓ) :
    ∑ x ∈ W, (#{G ∈ 𝒢 | x ∈ G} : ℝ) = (ℓ : ℝ) * (#𝒢 : ℝ) := by
  have hNat : ∑ x ∈ W, #{G ∈ 𝒢 | x ∈ G} = ℓ * #𝒢 := by
    calc
      ∑ x ∈ W, #{G ∈ 𝒢 | x ∈ G}
          = ∑ x ∈ W, ∑ G ∈ 𝒢, if x ∈ G then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ G ∈ 𝒢, ∑ x ∈ W, if x ∈ G then 1 else 0 := Finset.sum_comm
      _ = ∑ G ∈ 𝒢, #G := by
            refine Finset.sum_congr rfl fun G hG ↦ ?_
            have hGW : G ⊆ W := (mem_powersetCard.mp (h𝒢 hG)).1
            rw [← Finset.card_filter]
            congr 1
            ext x
            simp only [mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hGW h, h⟩⟩
      _ = ∑ _G ∈ 𝒢, ℓ := Finset.sum_congr rfl fun G hG ↦ (mem_powersetCard.mp (h𝒢 hG)).2
      _ = ℓ * #𝒢 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hNat

/-- One-step density removal: for `𝒢 ⊆ W.powersetCard ℓ` with `1 ≤ ℓ < w = #W`, the centered
one-step density change `Δ(x) = f(W) - f(W \ {x})` satisfies zero mean, pointwise upper bound
`ℓ / (w - ℓ)`, and second-moment bound `(1/4) * ℓ / ((w - ℓ) * (w - 1))`. -/
private lemma one_step_density_stats {α : Type*} [DecidableEq α] {W : Finset α} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓw : ℓ < #W) {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢 ⊆ W.powersetCard ℓ) :
    let w := #W
    let α₀ : ℝ := (#𝒢 : ℝ) / (w.choose ℓ : ℝ)
    let Δ : α → ℝ := fun x ↦ α₀ - (#(avoidElem 𝒢 x) : ℝ) / ((w - 1).choose ℓ : ℝ)
    (∑ x ∈ W, Δ x = 0) ∧
    (∀ x ∈ W, Δ x ≤ (ℓ : ℝ) / ((w - ℓ : ℕ) : ℝ)) ∧
    ((∑ x ∈ W, (Δ x) ^ 2) / (w : ℝ) ≤
      (1 / 4 : ℝ) * (ℓ : ℝ) / (((w - ℓ : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ))) := by
  intro w α₀ Δ
  have hw2 : 2 ≤ w := by omega
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hwm1_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - 1 by omega)
  have hwl_pos : (0 : ℝ) < ((w - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - ℓ by omega)
  have hcw : (0 : ℝ) < (w.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcw1 : (0 : ℝ) < ((w - 1).choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcw1_pred : (0 : ℝ) < ((w - 1).choose (ℓ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- Binomial relations
  have hRel1 : ((w - 1).choose ℓ : ℝ) * (w : ℝ) = (w.choose ℓ : ℝ) * ((w - ℓ : ℕ) : ℝ) := by
    have hNat : (w - 1).choose ℓ * w = w.choose ℓ * (w - ℓ) := by
      have h1 := Nat.add_one_mul_choose_eq (w - 1) (w - ℓ - 1)
      have hw1 : w - 1 + 1 = w := by omega
      have hwl1 : w - ℓ - 1 + 1 = w - ℓ := by omega
      rw [hw1, hwl1] at h1
      have hs1 : (w - 1).choose (w - ℓ - 1) = (w - 1).choose ℓ := by
        rw [← Nat.choose_symm (show ℓ ≤ w - 1 by omega)]
        congr 1; omega
      have hs2 : w.choose (w - ℓ) = w.choose ℓ := Nat.choose_symm (by omega)
      rw [hs1, hs2] at h1
      linarith
    exact_mod_cast hNat
  have hRel2 : ((w - 1).choose (ℓ - 1) : ℝ) * (w : ℝ) = (w.choose ℓ : ℝ) * (ℓ : ℝ) := by
    have hNat : w * (w - 1).choose (ℓ - 1) = w.choose ℓ * ℓ := by
      have h1 := Nat.add_one_mul_choose_eq (w - 1) (ℓ - 1)
      have hw1 : w - 1 + 1 = w := by omega
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      rw [hw1, hℓ1] at h1
      exact h1
    have : (w : ℝ) * ((w - 1).choose (ℓ - 1) : ℝ) = (w.choose ℓ : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast hNat
    linarith
  have hRel3 : ((w - 1).choose (ℓ - 1) : ℝ) * ((w - ℓ : ℕ) : ℝ) =
      ((w - 1).choose ℓ : ℝ) * (ℓ : ℝ) := by
    have hNat : (w - 1).choose (ℓ - 1) * (w - ℓ) = (w - 1).choose ℓ * ℓ := by
      have h1 := Nat.choose_succ_right_eq (w - 1) (ℓ - 1)
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      have hsub : w - 1 - (ℓ - 1) = w - ℓ := by omega
      rw [hℓ1, hsub] at h1
      exact h1.symm
    exact_mod_cast hNat
  have hRel4 : ((w - 2).choose (ℓ - 1) : ℝ) * ((w - 1 : ℕ) : ℝ) =
      ((w - 1).choose ℓ : ℝ) * (ℓ : ℝ) := by
    have hNat : (w - 1) * (w - 2).choose (ℓ - 1) = (w - 1).choose ℓ * ℓ := by
      have h1 := Nat.add_one_mul_choose_eq (w - 2) (ℓ - 1)
      have hw1 : w - 2 + 1 = w - 1 := by omega
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      rw [hw1, hℓ1] at h1
      exact h1
    have : ((w - 1 : ℕ) : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ) =
        ((w - 1).choose ℓ : ℝ) * (ℓ : ℝ) := by exact_mod_cast hNat
    linarith
  -- Centered degree function h(x) = d(x) - (ℓ / w) * |𝒢|
  let deg : α → ℝ := fun x ↦ (#{G ∈ 𝒢 | x ∈ G} : ℝ)
  let h : α → ℝ := fun x ↦ deg x - (ℓ : ℝ) / (w : ℝ) * (#𝒢 : ℝ)
  have hDelta_eq : ∀ x : α, Δ x = h x / ((w - 1).choose ℓ : ℝ) := by
    intro x
    have hpart : #(avoidElem 𝒢 x) + #{G ∈ 𝒢 | x ∈ G} = #𝒢 := by
      have := card_linkElem_add_card_avoidElem 𝒢 x
      rw [card_linkElem] at this
      omega
    have hAvoid : (#(avoidElem 𝒢 x) : ℝ) = (#𝒢 : ℝ) - deg x := by
      have hcast : (#(avoidElem 𝒢 x) : ℝ) + (#{G ∈ 𝒢 | x ∈ G} : ℝ) = (#𝒢 : ℝ) := by
        exact_mod_cast hpart
      dsimp [deg]
      linarith
    dsimp [Δ, α₀, h]
    rw [hAvoid]
    have hsub : (w : ℝ) - ((w - ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; ring
    have hcw_ne : (w.choose ℓ : ℝ) ≠ 0 := hcw.ne'
    have hcw1_ne : ((w - 1).choose ℓ : ℝ) ≠ 0 := hcw1.ne'
    have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
    field_simp [hcw_ne, hcw1_ne, hw_ne]
    linear_combination (#𝒢 : ℝ) * hRel1 - (#𝒢 : ℝ) * (w.choose ℓ : ℝ) * hsub
  have hsum_h : ∑ x ∈ W, h x = 0 := by
    dsimp [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_deg_eq h𝒢]
    change (ℓ : ℝ) * (#𝒢 : ℝ) - (w : ℝ) * ((ℓ : ℝ) / (w : ℝ) * (#𝒢 : ℝ)) = 0
    field_simp [hw_pos.ne']
    ring
  -- Property 1: Zero mean
  have hmean : ∑ x ∈ W, Δ x = 0 := by
    calc
      ∑ x ∈ W, Δ x = ∑ x ∈ W, h x / ((w - 1).choose ℓ : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ hDelta_eq x
      _ = (∑ x ∈ W, h x) / ((w - 1).choose ℓ : ℝ) := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [hsum_h, zero_div]
  -- Property 2: Upper bound Δ(x) ≤ ℓ / (w - ℓ)
  have hupper : ∀ x ∈ W, Δ x ≤ (ℓ : ℝ) / ((w - ℓ : ℕ) : ℝ) := by
    intro x hx
    rw [hDelta_eq x]
    have hdeg_le : deg x ≤ ((w - 1).choose (ℓ - 1) : ℝ) := by
      have hSub : 𝒢.filter (fun G ↦ x ∈ G) ⊆ (W.powersetCard ℓ).filter (fun G ↦ x ∈ G) :=
        Finset.filter_subset_filter _ h𝒢
      have hNat := (card_le_card hSub).trans_eq (card_powersetCard_filter_mem hℓ hx)
      dsimp [deg]
      exact_mod_cast hNat
    have hh_le : h x ≤ ((w - 1).choose (ℓ - 1) : ℝ) := by
      dsimp [h]
      have : 0 ≤ (ℓ : ℝ) / (w : ℝ) * (#𝒢 : ℝ) := by positivity
      linarith
    have hdiv_eq : ((w - 1).choose (ℓ - 1) : ℝ) / ((w - 1).choose ℓ : ℝ) =
        (ℓ : ℝ) / ((w - ℓ : ℕ) : ℝ) := by
      rw [div_eq_div_iff hcw1.ne' hwl_pos.ne']
      linarith [hRel3]
    calc
      h x / ((w - 1).choose ℓ : ℝ)
          ≤ ((w - 1).choose (ℓ - 1) : ℝ) / ((w - 1).choose ℓ : ℝ) :=
            div_le_div_of_nonneg_right hh_le hcw1.le
      _ = (ℓ : ℝ) / ((w - ℓ : ℕ) : ℝ) := hdiv_eq
  -- Property 3: Variance bound via Cauchy–Schwarz on the Johnson incidence operator
  have hvar : (∑ x ∈ W, (Δ x) ^ 2) / (w : ℝ) ≤
      (1 / 4 : ℝ) * (ℓ : ℝ) / (((w - ℓ : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ)) := by
    set P := W.powersetCard ℓ
    -- Identity A: ∑_{G ∈ P} (1_{G ∈ 𝒢} - α₀) * (∑_{x ∈ G} h x) = ∑_{x ∈ W} (h x)^2
    have hIdA : ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * (∑ x ∈ G, h x) =
        ∑ x ∈ W, (h x) ^ 2 := by
      have hSwap :
          ∑ G ∈ P, ∑ x ∈ G, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x =
            ∑ x ∈ W, ∑ G ∈ P.filter (fun G ↦ x ∈ G),
              ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x := by
        calc
          ∑ G ∈ P, ∑ x ∈ G, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x
              = ∑ G ∈ P, ∑ x ∈ W,
                  if x ∈ G then ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x else 0 := by
                refine Finset.sum_congr rfl fun G hG ↦ ?_
                have hGW : G ⊆ W := (mem_powersetCard.mp hG).1
                rw [← Finset.sum_filter]
                congr 1
                ext x; simp only [mem_filter]
                exact ⟨fun hx ↦ ⟨hGW hx, hx⟩, fun hx ↦ hx.2⟩
          _ = ∑ x ∈ W, ∑ G ∈ P,
                if x ∈ G then ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x else 0 :=
                Finset.sum_comm
          _ = ∑ x ∈ W, ∑ G ∈ P.filter (fun G ↦ x ∈ G),
                ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_filter]
      calc
        ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * (∑ x ∈ G, h x)
            = ∑ G ∈ P, ∑ x ∈ G, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x := by
              refine Finset.sum_congr rfl fun G _ ↦ Finset.mul_sum G _ _
        _ = ∑ x ∈ W, ∑ G ∈ P.filter (fun G ↦ x ∈ G),
              ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) * h x := hSwap
        _ = ∑ x ∈ W, (h x) ^ 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              have hFilt : ∑ G ∈ P.filter (fun G ↦ x ∈ G),
                  (if G ∈ 𝒢 then (1 : ℝ) else 0) = deg x := by
                rw [← Finset.sum_filter]
                have hEq : (P.filter (fun G ↦ x ∈ G)).filter (fun G ↦ G ∈ 𝒢) =
                    𝒢.filter (fun G ↦ x ∈ G) := by
                  ext G; simp only [mem_filter]
                  exact ⟨fun ⟨⟨_, hxG⟩, hG⟩ ↦ ⟨hG, hxG⟩, fun ⟨hG, hxG⟩ ↦ ⟨⟨h𝒢 hG, hxG⟩, hG⟩⟩
                rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hFilt, card_powersetCard_filter_mem hℓ hx]
              have hαc : ((w - 1).choose (ℓ - 1) : ℝ) * α₀ = (ℓ : ℝ) / (w : ℝ) * (#𝒢 : ℝ) := by
                dsimp [α₀]
                have hcw_ne : (w.choose ℓ : ℝ) ≠ 0 := hcw.ne'
                have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
                field_simp [hcw_ne, hw_ne]
                nlinarith [hRel2]
              rw [hαc]
              dsimp [h]; ring
    -- Identity B: ∑_{G ∈ P} (∑_{x ∈ G} h x)^2 = (w - 2).choose (ℓ - 1) * ∑_{x ∈ W} (h x)^2
    have hIdB : ∑ G ∈ P, (∑ x ∈ G, h x) ^ 2 =
        ((w - 2).choose (ℓ - 1) : ℝ) * ∑ x ∈ W, (h x) ^ 2 := by
      have hSq : ∀ G : Finset α,
          (∑ x ∈ G, h x) ^ 2 = (∑ x ∈ G, (h x) ^ 2) +
            ∑ x ∈ G, ∑ y ∈ G.erase x, h x * h y := by
        intro G
        rw [sq, Finset.sum_mul]
        have h1 : ∀ x ∈ G, h x * ∑ y ∈ G, h y = (h x) ^ 2 + ∑ y ∈ G.erase x, h x * h y := by
          intro x hx
          rw [← Finset.add_sum_erase G h hx, mul_add, ← sq, Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun G _ ↦ hSq G, Finset.sum_add_distrib]
      have hDiag : ∑ G ∈ P, ∑ x ∈ G, (h x) ^ 2 =
          ((w - 1).choose (ℓ - 1) : ℝ) * ∑ x ∈ W, (h x) ^ 2 := by
        calc
          ∑ G ∈ P, ∑ x ∈ G, (h x) ^ 2
              = ∑ G ∈ P, ∑ x ∈ W, if x ∈ G then (h x) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun G hG ↦ ?_
                have hGW : G ⊆ W := (mem_powersetCard.mp hG).1
                rw [← Finset.sum_filter]
                congr 1; ext x; simp only [mem_filter]
                exact ⟨fun hx ↦ ⟨hGW hx, hx⟩, fun hx ↦ hx.2⟩
          _ = ∑ x ∈ W, ∑ G ∈ P, if x ∈ G then (h x) ^ 2 else 0 := Finset.sum_comm
          _ = ∑ x ∈ W, ((w - 1).choose (ℓ - 1) : ℝ) * (h x) ^ 2 := by
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                  card_powersetCard_filter_mem hℓ hx]
          _ = ((w - 1).choose (ℓ - 1) : ℝ) * ∑ x ∈ W, (h x) ^ 2 := (Finset.mul_sum _ _ _).symm
      set c₂ : ℝ := if ℓ = 1 then 0 else ((w - 2).choose (ℓ - 2) : ℝ)
      have hOff : ∑ G ∈ P, ∑ x ∈ G, ∑ y ∈ G.erase x, h x * h y =
          c₂ * ∑ x ∈ W, ∑ y ∈ W.erase x, h x * h y := by
        have hInner : ∀ G ∈ P, ∑ x ∈ G, ∑ y ∈ G.erase x, h x * h y =
            ∑ x ∈ W, ∑ y ∈ W.erase x, if x ∈ G ∧ y ∈ G then h x * h y else 0 := by
          intro G hG
          have hGW : G ⊆ W := (mem_powersetCard.mp hG).1
          calc
            ∑ x ∈ G, ∑ y ∈ G.erase x, h x * h y
                = ∑ x ∈ G, ∑ y ∈ W.erase x, if y ∈ G then h x * h y else 0 := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [← Finset.sum_filter]
                  congr 1; ext y; simp only [mem_filter, mem_erase]
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hGW h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
            _ = ∑ x ∈ W, if x ∈ G then ∑ y ∈ W.erase x, if y ∈ G then h x * h y else 0 else 0 := by
                  rw [← Finset.sum_filter]
                  congr 1; ext x; simp only [mem_filter]
                  exact ⟨fun hx ↦ ⟨hGW hx, hx⟩, fun hx ↦ hx.2⟩
            _ = ∑ x ∈ W, ∑ y ∈ W.erase x, if x ∈ G ∧ y ∈ G then h x * h y else 0 := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  by_cases hxG : x ∈ G <;> simp [hxG]
        rw [Finset.sum_congr rfl hInner, Finset.sum_comm]
        have hSwap2 :
            ∑ x ∈ W, ∑ G ∈ P, ∑ y ∈ W.erase x, (if x ∈ G ∧ y ∈ G then h x * h y else 0) =
              ∑ x ∈ W, ∑ y ∈ W.erase x, ∑ G ∈ P, (if x ∈ G ∧ y ∈ G then h x * h y else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hSwap2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyW : y ∈ W := (mem_erase.mp hy).2
        have hxy : x ≠ y := (mem_erase.mp hy).1.symm
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_filter_mem_mem hℓ hx hyW hxy]
        dsimp [c₂, w]
        split_ifs <;> simp
      have hOffSum : ∑ x ∈ W, ∑ y ∈ W.erase x, h x * h y = -(∑ x ∈ W, (h x) ^ 2) := by
        have h0 : (∑ x ∈ W, h x) ^ 2 = 0 := by rw [hsum_h]; norm_num
        have hsqW := hSq W
        linarith
      have hPascal : ((w - 1).choose (ℓ - 1) : ℝ) - c₂ = ((w - 2).choose (ℓ - 1) : ℝ) := by
        dsimp [c₂]
        split_ifs with h1
        · subst h1; simp
        · have hNat : (w - 2).choose (ℓ - 1) + (w - 2).choose (ℓ - 2) = (w - 1).choose (ℓ - 1) := by
            have h := Nat.choose_succ_succ (w - 2) (ℓ - 2)
            simp only [Nat.succ_eq_add_one] at h
            have hw1 : w - 2 + 1 = w - 1 := by omega
            have hℓ1 : ℓ - 2 + 1 = ℓ - 1 := by omega
            rw [hw1, hℓ1] at h
            omega
          have hR : ((w - 2).choose (ℓ - 1) : ℝ) + ((w - 2).choose (ℓ - 2) : ℝ) =
              ((w - 1).choose (ℓ - 1) : ℝ) := by exact_mod_cast hNat
          linarith
      rw [hDiag, hOff, hOffSum]
      linear_combination (∑ x ∈ W, (h x) ^ 2) * hPascal
    -- Identity C: ∑_{G ∈ P} (1_{G ∈ 𝒢} - α₀)^2 = C(w, ℓ) * α₀ * (1 - α₀) ≤ (1/4) * C(w, ℓ)
    have hIdC : ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) ^ 2 ≤
        (1 / 4 : ℝ) * (w.choose ℓ : ℝ) := by
      have hEq : ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) ^ 2 =
          (w.choose ℓ : ℝ) * (α₀ * (1 - α₀)) := by
        have hPcard : (#P : ℝ) = (w.choose ℓ : ℝ) := by
          exact_mod_cast card_powersetCard ℓ W
        have hSum1 : ∑ G ∈ P, (if G ∈ 𝒢 then (1 : ℝ) else 0) = (#𝒢 : ℝ) := by
          rw [← Finset.sum_filter]
          have hF : P.filter (fun G ↦ G ∈ 𝒢) = 𝒢 := by
            ext G; simp only [mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h𝒢 h, h⟩⟩
          rw [hF, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hSumSq : ∑ G ∈ P, (if G ∈ 𝒢 then (1 : ℝ) else 0) ^ 2 = (#𝒢 : ℝ) := by
          calc
            ∑ G ∈ P, (if G ∈ 𝒢 then (1 : ℝ) else 0) ^ 2
                = ∑ G ∈ P, if G ∈ 𝒢 then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun G _ ↦ by split_ifs <;> norm_num
            _ = (#𝒢 : ℝ) := hSum1
        have hExpand : ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) ^ 2 =
            (∑ G ∈ P, (if G ∈ 𝒢 then (1 : ℝ) else 0) ^ 2) -
              2 * α₀ * (∑ G ∈ P, if G ∈ 𝒢 then (1 : ℝ) else 0) +
              α₀ ^ 2 * (#P : ℝ) := by
          calc
            ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀) ^ 2
                = ∑ G ∈ P, ((if G ∈ 𝒢 then (1 : ℝ) else 0) ^ 2 -
                    2 * α₀ * (if G ∈ 𝒢 then (1 : ℝ) else 0) + α₀ ^ 2) := by
                  refine Finset.sum_congr rfl fun G _ ↦ by ring
            _ = (∑ G ∈ P, (if G ∈ 𝒢 then (1 : ℝ) else 0) ^ 2) -
                  2 * α₀ * (∑ G ∈ P, if G ∈ 𝒢 then (1 : ℝ) else 0) +
                  α₀ ^ 2 * (#P : ℝ) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                    Finset.sum_const, nsmul_eq_mul]
                  ring
        rw [hExpand, hSumSq, hSum1, hPcard]
        have hGeq : (#𝒢 : ℝ) = α₀ * (w.choose ℓ : ℝ) := by
          dsimp [α₀]; field_simp [hcw.ne']
        rw [hGeq]; ring
      rw [hEq]
      have hquad : α₀ * (1 - α₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (α₀ - 1 / 2)]
      nlinarith [hcw]
    -- Apply Cauchy–Schwarz and cancel ∑ (h x)^2
    have hCS := sum_mul_sq_le P
      (fun G ↦ (if G ∈ 𝒢 then (1 : ℝ) else 0) - α₀)
      (fun G ↦ ∑ x ∈ G, h x)
    rw [hIdA, hIdB] at hCS
    have hH2_le : ∑ x ∈ W, (h x) ^ 2 ≤
        (1 / 4 : ℝ) * (w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ) := by
      set S := ∑ x ∈ W, (h x) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ sq_nonneg (h x)
      by_cases hS0 : S = 0
      · rw [hS0]; positivity
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        have h1 : S ^ 2 ≤ ((1 / 4 : ℝ) * (w.choose ℓ : ℝ)) *
            (((w - 2).choose (ℓ - 1) : ℝ) * S) := by
          have h2 : 0 ≤ ((w - 2).choose (ℓ - 1) : ℝ) * S := by positivity
          exact hCS.trans (mul_le_mul_of_nonneg_right hIdC h2)
        have h2 : S * S ≤ ((1 / 4 : ℝ) * (w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ)) * S := by
          nlinarith
        exact le_of_mul_le_mul_right h2 hSpos
    -- Convert ∑ (Δ x)^2 / w from ∑ (h x)^2
    have hDsum : ∑ x ∈ W, (Δ x) ^ 2 = (∑ x ∈ W, (h x) ^ 2) / ((w - 1).choose ℓ : ℝ) ^ 2 := by
      calc
        ∑ x ∈ W, (Δ x) ^ 2
            = ∑ x ∈ W, (h x) ^ 2 / ((w - 1).choose ℓ : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ ↦ by rw [hDelta_eq x, div_pow]
        _ = (∑ x ∈ W, (h x) ^ 2) / ((w - 1).choose ℓ : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
    rw [hDsum]
    have hRatio : (w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ) /
        (((w - 1).choose ℓ : ℝ) ^ 2 * (w : ℝ)) =
        (ℓ : ℝ) / (((w - ℓ : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc
        (w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ) *
            (((w - ℓ : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ))
            = ((w.choose ℓ : ℝ) * ((w - ℓ : ℕ) : ℝ)) *
                (((w - 2).choose (ℓ - 1) : ℝ) * ((w - 1 : ℕ) : ℝ)) := by ring
        _ = (((w - 1).choose ℓ : ℝ) * (w : ℝ)) * (((w - 1).choose ℓ : ℝ) * (ℓ : ℝ)) := by
              rw [← hRel1, hRel4]
        _ = (ℓ : ℝ) * (((w - 1).choose ℓ : ℝ) ^ 2 * (w : ℝ)) := by ring
    calc
      (∑ x ∈ W, (h x) ^ 2) / ((w - 1).choose ℓ : ℝ) ^ 2 / (w : ℝ)
          = (∑ x ∈ W, (h x) ^ 2) / (((w - 1).choose ℓ : ℝ) ^ 2 * (w : ℝ)) := by rw [div_div]
      _ ≤ ((1 / 4 : ℝ) * (w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ)) /
            (((w - 1).choose ℓ : ℝ) ^ 2 * (w : ℝ)) :=
          div_le_div_of_nonneg_right hH2_le (by positivity)
      _ = (1 / 4 : ℝ) * ((w.choose ℓ : ℝ) * ((w - 2).choose (ℓ - 1) : ℝ) /
            (((w - 1).choose ℓ : ℝ) ^ 2 * (w : ℝ))) := by ring
      _ = (1 / 4 : ℝ) * (ℓ : ℝ) / (((w - ℓ : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ)) := by
          rw [hRatio]; ring
  exact ⟨hmean, hupper, hvar⟩

/-- Double-counting average over `i`-subsets followed by a uniform extra element equals the
average over `(i + 1)`-subsets. -/
private lemma avg_powersetCard_succ {α : Type*} [Fintype α] [DecidableEq α]
    {i : ℕ} (hi : i < Fintype.card α) (g : Finset α → ℝ) :
    (∑ H ∈ (Finset.univ : Finset α).powersetCard i,
      (∑ x ∈ (Finset.univ \ H), g (insert x H)) / ((Fintype.card α - i : ℕ) : ℝ)) /
        ((Fintype.card α).choose i : ℝ) =
      (∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), g H') /
        ((Fintype.card α).choose (i + 1) : ℝ) := by
  set m := Fintype.card α
  have hmi_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - i by omega)
  have hcm_i : (0 : ℝ) < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hcm_i1 : (0 : ℝ) < (m.choose (i + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hSumEq :
      ∑ H ∈ (Finset.univ : Finset α).powersetCard i, ∑ x ∈ (Finset.univ \ H), g (insert x H) =
        ((i + 1 : ℕ) : ℝ) * ∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), g H' := by
    have hL :
        ∑ H ∈ (Finset.univ : Finset α).powersetCard i, ∑ x ∈ (Finset.univ \ H), g (insert x H) =
          ∑ p ∈ ((Finset.univ : Finset α).powersetCard i).sigma (fun H ↦ Finset.univ \ H),
            g (insert p.2 p.1) := by
      rw [Finset.sum_sigma]
    have hR :
        ((i + 1 : ℕ) : ℝ) * ∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), g H' =
          ∑ q ∈ ((Finset.univ : Finset α).powersetCard (i + 1)).sigma (fun H' ↦ H'), g q.1 := by
      rw [Finset.sum_sigma]
      calc
        ((i + 1 : ℕ) : ℝ) * ∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), g H'
            = ∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), ((i + 1 : ℕ) : ℝ) * g H' :=
              Finset.mul_sum _ _ _
        _ = ∑ H' ∈ (Finset.univ : Finset α).powersetCard (i + 1), ∑ _x ∈ H', g H' := by
              refine Finset.sum_congr rfl fun H' hH' ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hH').2]
    rw [hL, hR]
    refine Finset.sum_nbij'
      (fun p ↦ ⟨insert p.2 p.1, p.2⟩)
      (fun q ↦ ⟨q.1.erase q.2, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_sigma.mp hp with ⟨hH, hx⟩
      have hHcard : #p.1 = i := (mem_powersetCard.mp hH).2
      have hxH : p.2 ∉ p.1 := (mem_sdiff.mp hx).2
      rw [mem_sigma]
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self p.2 p.1⟩
      rw [card_insert_of_notMem hxH, hHcard]
    · intro q hq
      rcases mem_sigma.mp hq with ⟨hH', hx⟩
      have hH'card : #q.1 = i + 1 := (mem_powersetCard.mp hH').2
      rw [mem_sigma]
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        mem_sdiff.mpr ⟨mem_univ _, notMem_erase q.2 q.1⟩⟩
      rw [card_erase_of_mem hx, hH'card]; omega
    · intro p hp
      rcases mem_sigma.mp hp with ⟨_, hx⟩
      have hxH : p.2 ∉ p.1 := (mem_sdiff.mp hx).2
      exact Sigma.ext (erase_insert hxH) HEq.rfl
    · intro q hq
      rcases mem_sigma.mp hq with ⟨_, hx⟩
      exact Sigma.ext (insert_erase hx) HEq.rfl
    · intro p _
      rfl
  have hRel : (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) =
      (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
    have hNat : m.choose i * (m - i) = m.choose (i + 1) * (i + 1) :=
      (Nat.choose_succ_right_eq m i).symm
    exact_mod_cast hNat
  rw [← Finset.sum_div, div_div, mul_comm ((m - i : ℕ) : ℝ), hSumEq, hRel]
  have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hcm_i1.ne', hi1_ne]

/-- Telescoping upper bound on the summed per-step variance bounds. -/
private lemma vstep_sum_le {m ℓ ℓ' t : ℕ} (ht : 6 ≤ t) (hℓ : 1 ≤ ℓ)
    (hm : t * ℓ + ℓ' ≤ m) :
    ∑ j ∈ Finset.range ℓ',
      (1 / 4 : ℝ) * (ℓ : ℝ) / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ)) ≤
      1 / (4 * ((t - 1 : ℕ) : ℝ)) := by
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
  have h2ℓ : 2 * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  have hterm : ∀ j ∈ Finset.range ℓ',
      (1 / 4 : ℝ) * (ℓ : ℝ) / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ)) ≤
        (ℓ : ℝ) / 4 *
          (1 / ((m - j - ℓ - 1 : ℕ) : ℝ) - 1 / ((m - j - ℓ : ℕ) : ℝ)) := by
    intro j hj
    have hj' : j < ℓ' := mem_range.mp hj
    have ha_pos : (0 : ℝ) < ((m - j - ℓ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - j - ℓ - 1 by omega)
    have hb_pos : (0 : ℝ) < ((m - j - ℓ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - j - ℓ by omega)
    have hc_pos : (0 : ℝ) < ((m - j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - j - 1 by omega)
    have hsub1 : ((m - j - ℓ : ℕ) : ℝ) - ((m - j - ℓ - 1 : ℕ) : ℝ) = 1 := by
      have hEq : m - j - ℓ = (m - j - ℓ - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      push_cast; ring
    have hdiff : 1 / ((m - j - ℓ - 1 : ℕ) : ℝ) - 1 / ((m - j - ℓ : ℕ) : ℝ) =
        1 / (((m - j - ℓ - 1 : ℕ) : ℝ) * ((m - j - ℓ : ℕ) : ℝ)) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    rw [hdiff]
    have hden : ((m - j - ℓ - 1 : ℕ) : ℝ) * ((m - j - ℓ : ℕ) : ℝ) ≤
        ((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ) := by
      have hle : ((m - j - ℓ - 1 : ℕ) : ℝ) ≤ ((m - j - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m - j - ℓ - 1 ≤ m - j - 1 by omega)
      nlinarith
    have hinv : 1 / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ)) ≤
        1 / (((m - j - ℓ - 1 : ℕ) : ℝ) * ((m - j - ℓ : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hrew1 : (1 / 4 : ℝ) * (ℓ : ℝ) / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ)) =
        (ℓ : ℝ) / 4 * (1 / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ))) := by ring
    rw [hrew1]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have htele : ∀ k : ℕ, k ≤ ℓ' →
      ∑ j ∈ Finset.range k,
        (1 / ((m - j - ℓ - 1 : ℕ) : ℝ) - 1 / ((m - j - ℓ : ℕ) : ℝ)) =
        1 / ((m - k - ℓ : ℕ) : ℝ) - 1 / ((m - ℓ : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hk
      rw [Finset.sum_range_succ, ihk (by omega)]
      have hEq : m - k - ℓ - 1 = m - (k + 1) - ℓ := by omega
      rw [hEq]; ring
  have hsum_le :
      ∑ j ∈ Finset.range ℓ',
        (1 / 4 : ℝ) * (ℓ : ℝ) / (((m - j - ℓ : ℕ) : ℝ) * ((m - j - 1 : ℕ) : ℝ)) ≤
        (ℓ : ℝ) / 4 * (1 / ((m - ℓ' - ℓ : ℕ) : ℝ) - 1 / ((m - ℓ : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range ℓ', (ℓ : ℝ) / 4 *
            (1 / ((m - j - ℓ - 1 : ℕ) : ℝ) - 1 / ((m - j - ℓ : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (ℓ : ℝ) / 4 * ∑ j ∈ Finset.range ℓ',
            (1 / ((m - j - ℓ - 1 : ℕ) : ℝ) - 1 / ((m - j - ℓ : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (ℓ : ℝ) / 4 * (1 / ((m - ℓ' - ℓ : ℕ) : ℝ) - 1 / ((m - ℓ : ℕ) : ℝ)) := by
          rw [htele ℓ' le_rfl]
  have htl_le : ((t - 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤ ((m - ℓ' - ℓ : ℕ) : ℝ) := by
    have hNat : (t - 1) * ℓ ≤ m - ℓ' - ℓ := by
      have : (t - 1) * ℓ + ℓ = t * ℓ := by
        have hsub : t - 1 + 1 = t := by omega
        calc (t - 1) * ℓ + ℓ = ((t - 1) + 1) * ℓ := by ring
        _ = t * ℓ := by rw [hsub]
      omega
    exact_mod_cast hNat
  have hinv : 1 / ((m - ℓ' - ℓ : ℕ) : ℝ) ≤ 1 / (((t - 1 : ℕ) : ℝ) * (ℓ : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) htl_le
  have hsub_le : 1 / ((m - ℓ' - ℓ : ℕ) : ℝ) - 1 / ((m - ℓ : ℕ) : ℝ) ≤
      1 / (((t - 1 : ℕ) : ℝ) * (ℓ : ℝ)) := by
    have : 0 ≤ 1 / ((m - ℓ : ℕ) : ℝ) := by positivity
    linarith
  have hfinal : (ℓ : ℝ) / 4 * (1 / (((t - 1 : ℕ) : ℝ) * (ℓ : ℝ))) =
      1 / (4 * ((t - 1 : ℕ) : ℝ)) := by
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
    field_simp [hℓ_ne, htm1_pos.ne']
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq hfinal)

/-- Exponent comparison turning the Freedman bound into `2 * exp (-a^2 / 2)`. -/
private lemma freedman_exp_lt {t : ℕ} (ht6 : 6 ≤ t) {a : ℝ} (ha : 0 < a)
    (hε1 : (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ) < 1) :
    let b : ℝ := 1 / ((t - 1 : ℕ) : ℝ)
    let V : ℝ := 1 / (4 * ((t - 1 : ℕ) : ℝ))
    let ε : ℝ := (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ)
    let θ : ℝ := ε / (V + b * ε / 3)
    let c_q : ℝ := 1 / (2 * (1 - θ * b / 3))
    Real.exp (-θ * ε + c_q * θ ^ 2 * V) < 2 * Real.exp (-a ^ 2 / 2) := by
  intro b V ε θ c_q
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hrt : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hnum : 0 < 2 * a + Real.sqrt (8 * Real.log 2) := by positivity
    exact div_pos hnum hrt
  have hV_pos : 0 < V := by positivity
  have hb_pos : 0 < b := by positivity
  have hden_pos : 0 < V + b * ε / 3 := by positivity
  have hExpEq : -θ * ε + c_q * θ ^ 2 * V = -(ε ^ 2 / (2 * (V + b * ε / 3))) := by
    have h1 : 1 - θ * b / 3 = V / (V + b * ε / 3) := by
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    dsimp [c_q]
    rw [h1]
    dsimp [θ]
    field_simp [hden_pos.ne', hV_pos.ne']
    ring
  have hden_le : 2 * (V + b * ε / 3) ≤ 7 / (5 * (t : ℝ)) := by
    have ht_rel : (5 : ℝ) * (t : ℝ) ≤ 6 * ((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
      linarith
    have h1 : 2 * (V + b * ε / 3) ≤ 7 / (6 * ((t - 1 : ℕ) : ℝ)) := by
      dsimp [V, b]
      have hε_le : ε ≤ 1 := hε1.le
      have hle : 2 * (1 / (4 * ((t - 1 : ℕ) : ℝ)) + 1 / ((t - 1 : ℕ) : ℝ) * ε / 3) ≤
          2 * (1 / (4 * ((t - 1 : ℕ) : ℝ)) + 1 / ((t - 1 : ℕ) : ℝ) * 1 / 3) := by
        have : 0 ≤ 1 / ((t - 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hEq : 2 * (1 / (4 * ((t - 1 : ℕ) : ℝ)) + 1 / ((t - 1 : ℕ) : ℝ) * 1 / 3) =
          7 / (6 * ((t - 1 : ℕ) : ℝ)) := by
        field_simp [htm1_pos.ne']; ring
      linarith
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht_rel)
  have hεsq : ε ^ 2 * (t : ℝ) = (2 * a + Real.sqrt (8 * Real.log 2)) ^ 2 := by
    dsimp [ε]
    rw [div_pow, Real.sq_sqrt ht_pos.le]
    field_simp [ht_pos.ne']
  have hεsq_gt : 4 * a ^ 2 < ε ^ 2 * (t : ℝ) := by
    rw [hεsq]
    have hs : 0 < Real.sqrt (8 * Real.log 2) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hdiv_gt : a ^ 2 / 2 < ε ^ 2 / (2 * (V + b * ε / 3)) := by
    have h1 : ε ^ 2 / (7 / (5 * (t : ℝ))) ≤ ε ^ 2 / (2 * (V + b * ε / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden_le
    have h2 : ε ^ 2 / (7 / (5 * (t : ℝ))) = 5 / 7 * (ε ^ 2 * (t : ℝ)) := by
      field_simp [ht_pos.ne']
    have h3 : a ^ 2 / 2 < 5 / 7 * (ε ^ 2 * (t : ℝ)) := by nlinarith
    linarith
  have hExpStep : Real.exp (-θ * ε + c_q * θ ^ 2 * V) < Real.exp (-a ^ 2 / 2) := by
    rw [hExpEq]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith [Real.exp_pos (-a ^ 2 / 2)]

/-- Cardinality form of the avoiding-family concentration inequality: on a finite ground type `α`
with `m = |α| ≥ t * ℓ + ℓ'`, `1 ≤ t`, `a > 0`, and `ε = (2 a + √(8 ln 2)) / √t`, for any
`ℓ`-uniform family `𝒢`, the fraction of `ℓ'`-subsets `H` satisfying
`|𝒢(\overline{H})| < (α₀ - ε) * C(m - ℓ', ℓ)` is strictly less than `2 * exp (-a^2 / 2)`. -/
theorem card_avoidFamily_concentration {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ ℓ' t : ℕ} (ht : 1 ≤ t) (hm : t * ℓ + ℓ' ≤ Fintype.card α)
    {a : ℝ} (ha : 0 < a) {𝒢 : Finset (Finset α)} (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ) :
    let m := Fintype.card α
    let α₀ : ℝ := (#𝒢 : ℝ) / (m.choose ℓ : ℝ)
    let ε : ℝ := (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ)
    (#{H ∈ (Finset.univ : Finset α).powersetCard ℓ' |
        (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)} : ℝ) /
      (m.choose ℓ' : ℝ) < 2 * Real.exp (-a ^ 2 / 2) := by
  intro m α₀ ε
  have hRHS_pos : 0 < 2 * Real.exp (-a ^ 2 / 2) := by positivity
  have hcm'_pos : (0 : ℝ) < (m.choose ℓ' : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hℓm : ℓ ≤ m := by
    have : 1 * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ ht
    omega
  have hcm_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have ht_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnum_pos : 0 < 2 * a + Real.sqrt (8 * Real.log 2) := by positivity
    exact div_pos hnum_pos ht_pos
  -- Trivial case 1: ε ≥ 1
  by_cases hε1 : 1 ≤ ε
  · have hα_le1 : α₀ ≤ 1 := by
      have hSub : 𝒢 ⊆ (Finset.univ : Finset α).powersetCard ℓ := fun G hG ↦
        mem_powersetCard.mpr ⟨subset_univ G, h𝒢 hG⟩
      have hcard_le : (#𝒢 : ℝ) ≤ (m.choose ℓ : ℝ) := by
        have hNat := (card_le_card hSub).trans_eq (by rw [card_powersetCard, card_univ])
        exact_mod_cast hNat
      exact (div_le_one hcm_pos).mpr hcard_le
    have hempty : ((Finset.univ : Finset α).powersetCard ℓ').filter
        (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H _
      have h1 : (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      exact not_lt.mpr (h1.trans (Nat.cast_nonneg _))
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hRHS_pos
  have hεlt : ε < 1 := lt_of_not_ge hε1
  -- Trivial case 2: ℓ = 0
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hempty : ((Finset.univ : Finset α).powersetCard ℓ').filter
        (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose 0 : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H _
      apply not_lt.mpr
      have hav : avoidFamily 𝒢 H = 𝒢 := by
        ext G; simp only [mem_avoidFamily]
        refine ⟨fun h ↦ h.1, fun hG ↦ ⟨hG, ?_⟩⟩
        rw [Finset.card_eq_zero.mp (h𝒢 hG)]
        exact Finset.disjoint_empty_left H
      rw [hav]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      dsimp [α₀]
      simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hRHS_pos
  -- Trivial case 3: ℓ' = 0
  by_cases hℓ'0 : ℓ' = 0
  · subst hℓ'0
    have hempty : ((Finset.univ : Finset α).powersetCard 0).filter
        (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - 0).choose ℓ : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H hH
      apply not_lt.mpr
      have hHeq : H = ∅ := Finset.card_eq_zero.mp (mem_powersetCard.mp hH).2
      subst hHeq
      have hav : avoidFamily 𝒢 ∅ = 𝒢 := by
        ext G; simp [Finset.disjoint_empty_right]
      rw [hav, Nat.sub_zero]
      have hEq : α₀ * (m.choose ℓ : ℝ) = (#𝒢 : ℝ) := by
        dsimp [α₀]; exact div_mul_cancel₀ _ hcm_pos.ne'
      nlinarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hRHS_pos
  -- Main case: 1 ≤ ℓ, 1 ≤ ℓ', ε < 1, which forces 6 ≤ t
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
  have hℓ'1 : 1 ≤ ℓ' := Nat.pos_of_ne_zero hℓ'0
  have ht6 : 6 ≤ t := by
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hrt_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnum_lt : 2 * a + Real.sqrt (8 * Real.log 2) < Real.sqrt (t : ℝ) := by
      dsimp [ε] at hεlt
      exact (div_lt_one hrt_pos).mp hεlt
    have hsq_lt : Real.sqrt (8 * Real.log 2) < Real.sqrt (t : ℝ) := by linarith
    have h8log : 8 * Real.log 2 < (t : ℝ) := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 * Real.log 2)]) hsq_lt
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have ht_gt5 : (5 : ℝ) < (t : ℝ) := by linarith
    have ht5 : 5 < t := by exact_mod_cast ht_gt5
    omega
  have h2ℓ : 2 * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  set b : ℝ := 1 / ((t - 1 : ℕ) : ℝ)
  set V : ℝ := 1 / (4 * ((t - 1 : ℕ) : ℝ))
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
  have hb_pos : 0 < b := by positivity
  have hV_pos : 0 < V := by positivity
  set θ : ℝ := ε / (V + b * ε / 3)
  have hθ_pos : 0 < θ := by positivity
  have hθb_lt3 : θ * b < 3 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have hθb_nn : 0 ≤ θ * b := by positivity
  set c_q : ℝ := 1 / (2 * (1 - θ * b / 3))
  have hc_q_pos : 0 < c_q := by
    dsimp [c_q]
    have : 0 < 1 - θ * b / 3 := by linarith
    positivity
  let f : Finset α → ℝ := fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) / ((m - #H).choose ℓ : ℝ)
  let vstep : ℕ → ℝ := fun i ↦
    (1 / 4 : ℝ) * (ℓ : ℝ) / (((m - i - ℓ : ℕ) : ℝ) * ((m - i - 1 : ℕ) : ℝ))
  have hMGF : ∀ i : ℕ, i ≤ ℓ' →
      (∑ H ∈ (Finset.univ : Finset α).powersetCard i, Real.exp (θ * (α₀ - f H))) /
        (m.choose i : ℝ) ≤
        Real.exp (c_q * θ ^ 2 * ∑ j ∈ Finset.range i, vstep j) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        div_one, Finset.range_zero, Finset.sum_empty, mul_zero]
      have hf0 : f ∅ = α₀ := by
        dsimp [f, α₀]
        have hav : avoidFamily 𝒢 ∅ = 𝒢 := by
          ext G; simp [Finset.disjoint_empty_right]
        rw [hav]
      rw [hf0, sub_self, mul_zero]
    | succ i ih =>
      intro hi_le
      have hi_lt : i < ℓ' := by omega
      have hi_m : i < m := by omega
      rw [← avg_powersetCard_succ hi_m (fun H ↦ Real.exp (θ * (α₀ - f H)))]
      have hstep_pt : ∀ H ∈ (Finset.univ : Finset α).powersetCard i,
          (∑ x ∈ (Finset.univ \ H), Real.exp (θ * (α₀ - f (insert x H)))) /
            ((m - i : ℕ) : ℝ) ≤
            Real.exp (c_q * θ ^ 2 * vstep i) * Real.exp (θ * (α₀ - f H)) := by
        intro H hH
        have hHcard : #H = i := (mem_powersetCard.mp hH).2
        set W : Finset α := Finset.univ \ H
        have hWcard : #W = m - i := by
          rw [card_sdiff_of_subset (subset_univ H), card_univ, hHcard]
        have hℓw : ℓ < #W := by omega
        have h𝒢H_sub : avoidFamily 𝒢 H ⊆ W.powersetCard ℓ := by
          intro G hG
          rcases mem_avoidFamily.mp hG with ⟨hGmem, hGdisj⟩
          refine mem_powersetCard.mpr ⟨?_, h𝒢 hGmem⟩
          intro y hy
          exact mem_sdiff.mpr ⟨mem_univ y, Finset.disjoint_left.mp hGdisj hy⟩
        have hstats := one_step_density_stats hℓ1 hℓw h𝒢H_sub
        dsimp only at hstats
        rcases hstats with ⟨hmean, hup, hvar⟩
        let Δ : α → ℝ := fun x ↦
          (#(avoidFamily 𝒢 H) : ℝ) / ((#W).choose ℓ : ℝ) -
            (#(avoidElem (avoidFamily 𝒢 H) x) : ℝ) / ((#W - 1).choose ℓ : ℝ)
        have hDiff_eq : ∀ x ∈ W, f H - f (insert x H) = Δ x := by
          intro x hx
          have hxH : x ∉ H := (mem_sdiff.mp hx).2
          have hins_card : #(insert x H) = i + 1 := by rw [card_insert_of_notMem hxH, hHcard]
          have hav_eq : avoidFamily 𝒢 (insert x H) = avoidElem (avoidFamily 𝒢 H) x := by
            ext G
            simp only [mem_avoidFamily, mem_avoidElem, Finset.disjoint_insert_right]
            tauto
          dsimp [f, Δ]
          rw [hHcard, hWcard, hins_card, hav_eq, show m - (i + 1) = m - i - 1 by omega]
        have hW_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < m - i by omega)
        have hstep_b : (ℓ : ℝ) / ((#W - ℓ : ℕ) : ℝ) ≤ b := by
          dsimp [b]
          have hden_le : ((t - 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤ ((#W - ℓ : ℕ) : ℝ) := by
            have hNat : (t - 1) * ℓ ≤ #W - ℓ := by
              rw [hWcard]
              have : (t - 1) * ℓ + ℓ = t * ℓ := by
                have := Nat.sub_add_cancel ht
                calc (t - 1) * ℓ + ℓ = ((t - 1) + 1) * ℓ := by ring
                _ = t * ℓ := by rw [this]
              omega
            exact_mod_cast hNat
          rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < #W - ℓ by omega)) htm1_pos]
          linarith
        have hQuad : ∀ x ∈ W,
            Real.exp (θ * Δ x) ≤ 1 + θ * Δ x + c_q * θ ^ 2 * (Δ x) ^ 2 := by
          intro x hx
          have hle : θ * Δ x ≤ θ * b :=
            mul_le_mul_of_nonneg_left ((hup x hx).trans hstep_b) hθ_pos.le
          have hq := Real.exp_le_one_add_add_sq_div_of_le hle hθb_nn hθb_lt3
          have hrew : (θ * Δ x) ^ 2 / (2 * (1 - θ * b / 3)) = c_q * θ ^ 2 * (Δ x) ^ 2 := by
            dsimp [c_q]; ring
          linarith
        have hAvgExp : (∑ x ∈ W, Real.exp (θ * Δ x)) / ((m - i : ℕ) : ℝ) ≤
            Real.exp (c_q * θ ^ 2 * vstep i) := by
          have hsum_le : ∑ x ∈ W, Real.exp (θ * Δ x) ≤
              ∑ x ∈ W, (1 + θ * Δ x + c_q * θ ^ 2 * (Δ x) ^ 2) :=
            Finset.sum_le_sum hQuad
          have hRHS_eq : ∑ x ∈ W, (1 + θ * Δ x + c_q * θ ^ 2 * (Δ x) ^ 2) =
              ((m - i : ℕ) : ℝ) + c_q * θ ^ 2 * ∑ x ∈ W, (Δ x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_one, ← Finset.mul_sum, ← Finset.mul_sum, hWcard, hmean, mul_zero, add_zero]
          have hdiv_le : (∑ x ∈ W, Real.exp (θ * Δ x)) / ((m - i : ℕ) : ℝ) ≤
              1 + c_q * θ ^ 2 * ((∑ x ∈ W, (Δ x) ^ 2) / ((m - i : ℕ) : ℝ)) := by
            rw [div_le_iff₀ hW_pos]
            have h1 : (1 + c_q * θ ^ 2 * ((∑ x ∈ W, (Δ x) ^ 2) / ((m - i : ℕ) : ℝ))) *
                ((m - i : ℕ) : ℝ) =
                ((m - i : ℕ) : ℝ) + c_q * θ ^ 2 * ∑ x ∈ W, (Δ x) ^ 2 := by
              field_simp [hW_pos.ne']
            linarith
          have hvar' : (∑ x ∈ W, (Δ x) ^ 2) / ((m - i : ℕ) : ℝ) ≤ vstep i := by
            dsimp [Δ, vstep]
            rw [← hWcard]
            exact hvar
          have h1 : 1 + c_q * θ ^ 2 * ((∑ x ∈ W, (Δ x) ^ 2) / ((m - i : ℕ) : ℝ)) ≤
              1 + c_q * θ ^ 2 * vstep i := by
            have : 0 ≤ c_q * θ ^ 2 := by positivity
            nlinarith
          exact hdiv_le.trans (h1.trans (by linarith [Real.add_one_le_exp (c_q * θ ^ 2 * vstep i)]))
        have hFactor : ∑ x ∈ W, Real.exp (θ * (α₀ - f (insert x H))) =
            Real.exp (θ * (α₀ - f H)) * ∑ x ∈ W, Real.exp (θ * Δ x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Real.exp_add]
          congr 1
          have := hDiff_eq x hx
          linear_combination θ * this
        rw [hFactor, mul_div_assoc, mul_comm (Real.exp (θ * (α₀ - f H)))]
        exact mul_le_mul_of_nonneg_right hAvgExp (Real.exp_pos _).le
      have hSumBound :
          (∑ H ∈ (Finset.univ : Finset α).powersetCard i,
            (∑ x ∈ (Finset.univ \ H), Real.exp (θ * (α₀ - f (insert x H)))) /
              ((m - i : ℕ) : ℝ)) / (m.choose i : ℝ) ≤
            Real.exp (c_q * θ ^ 2 * vstep i) *
              ((∑ H ∈ (Finset.univ : Finset α).powersetCard i, Real.exp (θ * (α₀ - f H))) /
                (m.choose i : ℝ)) := by
        have hcm_i : (0 : ℝ) < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        calc
          (∑ H ∈ (Finset.univ : Finset α).powersetCard i,
            (∑ x ∈ (Finset.univ \ H), Real.exp (θ * (α₀ - f (insert x H)))) /
              ((m - i : ℕ) : ℝ)) / (m.choose i : ℝ)
              ≤ (∑ H ∈ (Finset.univ : Finset α).powersetCard i,
                  Real.exp (c_q * θ ^ 2 * vstep i) * Real.exp (θ * (α₀ - f H))) /
                  (m.choose i : ℝ) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum hstep_pt) hcm_i.le
          _ = Real.exp (c_q * θ ^ 2 * vstep i) *
                ((∑ H ∈ (Finset.univ : Finset α).powersetCard i, Real.exp (θ * (α₀ - f H))) /
                  (m.choose i : ℝ)) := by
                rw [← Finset.mul_sum, mul_div_assoc]
      calc
        _ ≤ Real.exp (c_q * θ ^ 2 * vstep i) *
              Real.exp (c_q * θ ^ 2 * ∑ j ∈ Finset.range i, vstep j) :=
          hSumBound.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
        _ = Real.exp (c_q * θ ^ 2 * ∑ j ∈ Finset.range (i + 1), vstep j) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1; ring
  have hVsum : ∑ j ∈ Finset.range ℓ', vstep j ≤ V := vstep_sum_le ht6 hℓ1 hm
  set B := ((Finset.univ : Finset α).powersetCard ℓ').filter
    (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ))
  have hMarkov : (#B : ℝ) / (m.choose ℓ' : ℝ) ≤ Real.exp (-θ * ε + c_q * θ ^ 2 * V) := by
    have h1 : (#B : ℝ) * Real.exp (θ * ε) ≤
        ∑ H ∈ (Finset.univ : Finset α).powersetCard ℓ', Real.exp (θ * (α₀ - f H)) := by
      calc
        (#B : ℝ) * Real.exp (θ * ε)
            = ∑ _H ∈ B, Real.exp (θ * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ H ∈ B, Real.exp (θ * (α₀ - f H)) := by
              refine Finset.sum_le_sum fun H hH ↦ ?_
              rcases mem_filter.mp hH with ⟨hHpow, hHlt⟩
              have hHcard : #H = ℓ' := (mem_powersetCard.mp hHpow).2
              have hcm_sub : (0 : ℝ) < ((m - ℓ').choose ℓ : ℝ) := by
                exact_mod_cast Nat.choose_pos (show ℓ ≤ m - ℓ' by omega)
              have hf_lt : f H < α₀ - ε := by
                dsimp [f]
                rw [hHcard, div_lt_iff₀ hcm_sub]
                exact hHlt
              exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ H ∈ (Finset.univ : Finset α).powersetCard ℓ', Real.exp (θ * (α₀ - f H)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ (Real.exp_pos _).le
    have h2 : (#B : ℝ) / (m.choose ℓ' : ℝ) * Real.exp (θ * ε) ≤ Real.exp (c_q * θ ^ 2 * V) := by
      calc
        (#B : ℝ) / (m.choose ℓ' : ℝ) * Real.exp (θ * ε)
            = ((#B : ℝ) * Real.exp (θ * ε)) / (m.choose ℓ' : ℝ) := by ring
        _ ≤ (∑ H ∈ (Finset.univ : Finset α).powersetCard ℓ', Real.exp (θ * (α₀ - f H))) /
              (m.choose ℓ' : ℝ) := div_le_div_of_nonneg_right h1 hcm'_pos.le
        _ ≤ Real.exp (c_q * θ ^ 2 * ∑ j ∈ Finset.range ℓ', vstep j) := hMGF ℓ' le_rfl
        _ ≤ Real.exp (c_q * θ ^ 2 * V) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVsum (by positivity))
    have h3 : (#B : ℝ) / (m.choose ℓ' : ℝ) ≤
        Real.exp (c_q * θ ^ 2 * V) * Real.exp (-(θ * ε)) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(θ * ε))).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    rw [← Real.exp_add] at h3
    simpa [show c_q * θ ^ 2 * V + -(θ * ε) = -θ * ε + c_q * θ ^ 2 * V by ring] using h3
  exact hMarkov.trans_lt (freedman_exp_lt ht6 ha hεlt)

/-- Uniform-measure concentration inequality on `([m] choose ℓ')`: for `m ≥ t * ℓ + ℓ'`,
`1 ≤ t`, `a > 0`, and `ε = (2 a + √(8 ln 2)) / √t`, for any `ℓ`-uniform family `𝒢` on `Fin m`,
the uniform probability that `|𝒢(\overline{H})| < (α₀ - ε) * C(m - ℓ', ℓ)` is strictly less than
`2 * exp (-a^2 / 2)`. -/
theorem theorem_concen {m ℓ ℓ' t : ℕ} (ht : 1 ≤ t) (hm : t * ℓ + ℓ' ≤ m)
    {a : ℝ} (ha : 0 < a) {𝒢 : Finset (Finset (Fin m))}
    (h𝒢 : (𝒢 : Set (Finset (Fin m))).Sized ℓ)
    [MeasurableSpace (Finset (Fin m))] [MeasurableSingletonClass (Finset (Fin m))] :
    let α₀ : ℝ := (#𝒢 : ℝ) / (m.choose ℓ : ℝ)
    let ε : ℝ := (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ)
    let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard ℓ'
    (ProbabilityTheory.uniformOn (S : Set (Finset (Fin m)))).real
      {H | (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)} <
      2 * Real.exp (-a ^ 2 / 2) := by
  intro α₀ ε S
  set B : Finset (Finset (Fin m)) := S.filter
    (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ))
  have hInter : (S : Set (Finset (Fin m))) ∩
      {H | (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)} =
      (B : Set (Finset (Fin m))) := by
    ext H
    simp [B]
  have hMeas : ProbabilityTheory.uniformOn (S : Set (Finset (Fin m)))
      {H | (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)} =
      (#B : ENNReal) / (#S : ENNReal) := by
    have h1 : ProbabilityTheory.uniformOn (S : Set (Finset (Fin m)))
        {H | (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)} =
        ProbabilityTheory.uniformOn (S : Set (Finset (Fin m)))
          ((S : Set (Finset (Fin m))) ∩
            {H | (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((m - ℓ').choose ℓ : ℝ)}) := by
      rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply S.measurableSet,
        ProbabilityTheory.cond_apply S.measurableSet, ← Set.inter_assoc, Set.inter_self]
    rw [h1, hInter, ProbabilityTheory.uniformOn_apply_finset]
    have hSB : S ∩ B = B := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hSB]
  rw [MeasureTheory.measureReal_def, hMeas, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hScard : #S = m.choose ℓ' := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hScard]
  simpa [Fintype.card_fin, α₀, ε, B, S] using
    card_avoidFamily_concentration (α := Fin m) ht (by simpa using hm) ha h𝒢

end

end Papers.arxiv_2606_20043
