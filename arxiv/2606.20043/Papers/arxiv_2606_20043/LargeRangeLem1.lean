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

public import Papers.arxiv_2606_20043.Defs
public import Papers.arxiv_2606_20043.Estimates
public import Papers.arxiv_2606_20043.Tools

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Range Lemma 3.1 (`n ≥ 60 k^(3/2)`) for Symmetric Differences of Intersecting Families

Formalization of Section 3.2 (concentration step, Claims 3.1–3.3, and Lemma 3.1) of L. Feng,
Z. Huang, Q. Wang, and Y. Wu, *Improved bound on symmetric differences of intersecting families*
(`arXiv:2606.20043`), proved under standard Lean axioms.

## Main declarations

- `exists_shade_avoidFamily_large`, `exists_partition_avoidFamily`: concentration step and
  pairwise cross-intersecting partition of `𝒮𝒟(ℱ)^(2k-2)` disjoint from `F' ∈ ∇^(2k-1) ℱ`.
- `claim_cl1_ceil`, `claim_cl1`: Claim 3.1 (`\ref{cl1}`) and its integer-ceiling strengthening.
- `claim_cl2_of_ge_sqrt`, `claim_cl2_empty_of_lt_sqrt`, `claim_cl2_ceil`,
  `claim_cl2_literal_counterexample`: Claim 3.2 (`\ref{cl2}`), boundary counterexample, and sharp
  integer-ceiling repair.
- `claim_cl3`, `lemma_lem1`: Claim 3.3 (`\ref{cl3}`) and Lemma 3.1 (`\ref{lem1}`).
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Elementary Parameter and Complement Helpers -/

private lemma sqrt_ge_seven_large {k : ℕ} (hk : 50 ≤ k) : (7 : ℝ) ≤ Real.sqrt k := by
  have hk' : (49 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 49 ≤ k)
  calc
    (7 : ℝ) = Real.sqrt (7 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt 49 := by norm_num
    _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk'

private lemma nat_ge_420_mul {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) : 420 * k ≤ n := by
  have hs := sqrt_ge_seven_large hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hR : ((420 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hR

private lemma ceil_sqrt_le_self {k : ℕ} (hk : 50 ≤ k) : Nat.ceil (Real.sqrt k) ≤ k := by
  rw [Nat.ceil_le]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  calc
    Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = (k : ℝ) := Real.sqrt_sq (by linarith)

private lemma exp_one_div_20_lt : Real.exp (1 / 20 : ℝ) < 12 / 11 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp (1 / 20 : ℝ)) ^ 20 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h12 : (2.7182818286 : ℝ) < (12 / 11 : ℝ) ^ 20 := by norm_num
  by_contra h
  push Not at h
  have hle : (12 / 11 : ℝ) ^ 20 ≤ (Real.exp (1 / 20 : ℝ)) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h 20
  linarith

private lemma subtype_card_eq_of_disjoint {α : Type*} [DecidableEq α] {F' S : Finset α}
    (hS : Disjoint S F') : #(S.subtype (· ∉ F')) = #S := by
  rw [Finset.card_subtype]
  congr 1
  rw [Finset.filter_eq_self]
  intro x hx
  exact Finset.disjoint_left.mp hS hx

private lemma toCompl_card {α : Type*} [DecidableEq α] {F' : Finset α}
    {ℋ : Finset (Finset α)} (hℋ : ∀ S ∈ ℋ, Disjoint S F') :
    #(ℋ.image (fun S ↦ S.subtype (· ∉ F'))) = #ℋ := by
  rw [card_image_of_injOn]
  intro S hS T hT hEq
  ext x
  by_cases hxF : x ∈ F'
  · exact iff_of_false (fun hx ↦ Finset.disjoint_left.mp (hℋ S hS) hx hxF)
      (fun hx ↦ Finset.disjoint_left.mp (hℋ T hT) hx hxF)
  · have hmem := Finset.ext_iff.mp hEq ⟨x, hxF⟩
    simpa [Finset.mem_subtype] using hmem

private lemma toCompl_sized {α : Type*} [DecidableEq α] {F' : Finset α} {r : ℕ}
    {ℋ : Finset (Finset α)} (hℋ : ∀ S ∈ ℋ, Disjoint S F')
    (hsz : (ℋ : Set (Finset α)).Sized r) :
    ((ℋ.image (fun S ↦ S.subtype (· ∉ F')) : Finset (Finset {x : α // x ∉ F'})) :
      Set (Finset {x : α // x ∉ F'})).Sized r := by
  intro A hA
  rcases mem_image.mp (mem_coe.mp hA) with ⟨S, hS, rfl⟩
  rw [subtype_card_eq_of_disjoint (hℋ S hS)]
  exact hsz hS

private lemma toCompl_crossIntersecting {α : Type*} [DecidableEq α] {F' : Finset α}
    {ℋ₁ ℋ₂ : Finset (Finset α)}
    (h₁ : ∀ S ∈ ℋ₁, Disjoint S F')
    (hcross : Set.CrossIntersecting (ℋ₁ : Set (Finset α)) (ℋ₂ : Set (Finset α))) :
    Set.CrossIntersecting
      ((ℋ₁.image (fun S ↦ S.subtype (· ∉ F')) : Finset (Finset {x : α // x ∉ F'})) :
        Set (Finset {x : α // x ∉ F'}))
      ((ℋ₂.image (fun S ↦ S.subtype (· ∉ F')) : Finset (Finset {x : α // x ∉ F'})) :
        Set (Finset {x : α // x ∉ F'})) := by
  intro A hA B hB hDisj
  rcases mem_image.mp (mem_coe.mp hA) with ⟨S, hS, rfl⟩
  rcases mem_image.mp (mem_coe.mp hB) with ⟨T, hT, rfl⟩
  refine hcross hS hT ?_
  rw [Finset.disjoint_left]
  intro x hxS hxT
  have hxF : x ∉ F' := Finset.disjoint_left.mp (h₁ S hS) hxS
  have h1 : (⟨x, hxF⟩ : {y : α // y ∉ F'}) ∈ S.subtype (· ∉ F') := Finset.mem_subtype.mpr hxS
  have h2 : (⟨x, hxF⟩ : {y : α // y ∉ F'}) ∈ T.subtype (· ∉ F') := Finset.mem_subtype.mpr hxT
  exact Finset.disjoint_left.mp hDisj h1 h2

/-! ### Concentration Step and Partition of `𝒮𝒟(ℱ)^(2k-2)` Disjoint from `F'` -/

/-- Concentration step in the large range: under `n ≥ 60 k √k`, `k ≥ 50`, and
`|𝒮𝒟(ℱ)| ≥ ∑_{l < k} C(n - 1, 2l)`, there exists `F' ∈ ∇^(2k-1) ℱ` avoiding at least
`(1/10) C(n - 2k + 1, 2k - 2)` members of `𝒮𝒟(ℱ)^(2k-2)`. -/
theorem exists_shade_avoidFamily_large {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    ∃ F' ∈ shade (2 * k - 1) ℱ,
      (1 / 10 : ℝ) * ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) ≤
        (#(avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F') : ℝ) := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set C : ℝ := (n : ℝ) / (k : ℝ)
  have hCge : 420 ≤ C := by
    rw [le_div_iff₀ hkpos]
    exact_mod_cast hn420
  set t : ℕ := Nat.floor (C / 2) - 1
  have hfl_ge : 210 ≤ Nat.floor (C / 2) := Nat.le_floor (by push_cast; linarith)
  have ht1 : 1 ≤ t := by omega
  have htm : t * (2 * k - 2) + (2 * k - 1) ≤ n := by
    have hfl_le : (Nat.floor (C / 2) : ℝ) ≤ C / 2 := Nat.floor_le (by linarith)
    have hmulR : ((Nat.floor (C / 2) * (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hCeq : C / 2 * (2 * (k : ℝ)) = (n : ℝ) := by dsimp [C]; field_simp
      nlinarith
    have hmulN : Nat.floor (C / 2) * (2 * k) ≤ n := by exact_mod_cast hmulR
    have ht_succ : t + 1 = Nat.floor (C / 2) := by omega
    have hstep : t * (2 * k - 2) + (2 * k - 1) ≤ (t + 1) * (2 * k) := by
      have h1 : t * (2 * k - 2) ≤ t * (2 * k) := Nat.mul_le_mul_left t (by omega)
      have h2 : (t + 1) * (2 * k) = t * (2 * k) + 2 * k := by ring
      omega
    rw [ht_succ] at hstep
    exact hstep.trans hmulN
  set a : ℝ := Real.sqrt (2 * Real.log (8 * (n : ℝ)))
  have h8n_gt : (1 : ℝ) < 8 * (n : ℝ) := by
    have : (21000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 21000 ≤ n by omega)
    linarith
  have hlog_pos : 0 < Real.log (8 * (n : ℝ)) := Real.log_pos h8n_gt
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  set 𝒢 := levelSlice (symmDiffSet ℱ) (2 * k - 2)
  have h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized (2 * k - 2) := sized_levelSlice _ _
  have hconc := card_avoidFamily_concentration (α := Fin n) (ℓ := 2 * k - 2)
    (ℓ' := 2 * k - 1) ht1 (by simpa [Fintype.card_fin] using htm) ha_pos h𝒢
  simp only [Fintype.card_fin] at hconc
  set α₀ : ℝ := (#𝒢 : ℝ) / (n.choose (2 * k - 2) : ℝ)
  set ε : ℝ := (2 * a + Real.sqrt (8 * Real.log 2)) / Real.sqrt (t : ℝ)
  set B : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * k - 1)).filter
      (fun H ↦ (#(avoidFamily 𝒢 H) : ℝ) < (α₀ - ε) * ((n - (2 * k - 1)).choose (2 * k - 2) : ℝ))
  have hdens : 1 - 3 / C ≤ α₀ :=
    density_symmDiffSet_top_lower (by omega) (by omega) hℱ hInt hSD
  have heps : ε < 9 / 10 - 3 / C := by
    simpa [ε, a, t, C, div_div] using section3_eps_bound hk hn
  have hdiff : (1 / 10 : ℝ) < α₀ - ε := by linarith
  have hexp_eq : 2 * Real.exp (-a ^ 2 / 2) = 1 / (4 * (n : ℝ)) := by
    have ha2 : a ^ 2 = 2 * Real.log (8 * (n : ℝ)) := Real.sq_sqrt (by linarith)
    rw [ha2, show -(2 * Real.log (8 * (n : ℝ))) / 2 = -Real.log (8 * (n : ℝ)) by ring,
      Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
    ring
  rw [hexp_eq] at hconc
  have hch_pos : (0 : ℝ) < (n.choose (2 * k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k - 1 ≤ n)
  have hB_lt : (#B : ℝ) < (1 / (4 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) := by
    exact (div_lt_iff₀ hch_pos).mp hconc
  have hshade_ge : (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) ≤
      (#(shade (2 * k - 1) ℱ) : ℝ) :=
    card_shade_lower (by omega) (by omega) hℱ hInt hSD
  have hquarter_lt : (1 / (4 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) <
      (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) := by
    have h1 : 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact mul_lt_mul_of_pos_right h1 hch_pos
  have hcard_lt : #B < #(shade (2 * k - 1) ℱ) := by
    have hR : (#B : ℝ) < (#(shade (2 * k - 1) ℱ) : ℝ) := by linarith
    exact_mod_cast hR
  obtain ⟨F', hF'shade, hF'notB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hF'pow : F' ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * k - 1) :=
    mem_powersetCard.mpr ⟨subset_univ F', (mem_shade.mp hF'shade).1⟩
  have hnotlt : ¬ (#(avoidFamily 𝒢 F') : ℝ) <
      (α₀ - ε) * ((n - (2 * k - 1)).choose (2 * k - 2) : ℝ) := by
    intro hlt
    exact hF'notB (mem_filter.mpr ⟨hF'pow, hlt⟩)
  have hge : (α₀ - ε) * ((n - (2 * k - 1)).choose (2 * k - 2) : ℝ) ≤
      (#(avoidFamily 𝒢 F') : ℝ) := le_of_not_gt hnotlt
  have hsub_eq : n - (2 * k - 1) = n - 2 * k + 1 := by omega
  rw [hsub_eq] at hge
  refine ⟨F', hF'shade, ?_⟩
  have hnn : (0 : ℝ) ≤ ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Partition of `avoidFamily (levelSlice (symmDiffSet ℱ) (2*k - 2)) F'` into pairwise disjoint,
pairwise cross-intersecting subfamilies `ℰ x` indexed by `x ∈ F'` with
`insert x S ∈ ∇^(2k-1) ℱ`. -/
theorem exists_partition_avoidFamily {n k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ) :
    let 𝒜 := avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F'
    ∃ ℰ : Fin n → Finset (Finset (Fin n)),
      (∀ x ∈ F', ℰ x ⊆ 𝒜) ∧
      (∀ x ∈ F', ∀ S ∈ ℰ x, insert x S ∈ shade (2 * k - 1) ℱ) ∧
      (F'.biUnion ℰ = 𝒜) ∧
      (F' : Set (Fin n)).PairwiseDisjoint ℰ ∧
      (∀ x ∈ F', ∀ y ∈ F', x ≠ y →
        Set.CrossIntersecting (ℰ x : Set (Finset (Fin n))) (ℰ y : Set (Finset (Fin n)))) := by
  intro 𝒜
  have hInt' : (shade (2 * k - 1) ℱ : Set (Finset (Fin n))).Intersecting :=
    intersecting_shade (2 * k - 1) hInt
  have hex : ∀ S ∈ 𝒜, (F'.filter (fun x ↦ insert x S ∈ shade (2 * k - 1) ℱ)).Nonempty := by
    intro S hS
    rcases mem_avoidFamily.mp hS with ⟨hSslice, hSdisj⟩
    rcases mem_levelSlice.mp hSslice with ⟨hSsd, hScard⟩
    rcases mem_symmDiffSet.mp hSsd with ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := card_sdiff_add_card_inter F₁ F₂
    have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := card_sdiff_add_card_inter F₂ F₁
    rw [inter_comm] at h2
    have hSDcard : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
      rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hF₁c := hℱ hF₁
    have hF₂c := hℱ hF₂
    have hIntCard : #(F₁ ∩ F₂) = 1 := by omega
    obtain ⟨x, hxEq⟩ := card_eq_one.mp hIntCard
    have hxInt : x ∈ F₁ ∩ F₂ := hxEq ▸ mem_singleton_self x
    have hUeq : F₁ ∪ F₂ = insert x (symmDiff F₁ F₂) := by
      ext a
      simp only [mem_union, mem_insert, Finset.mem_symmDiff]
      constructor
      · intro ha
        by_cases hboth : a ∈ F₁ ∧ a ∈ F₂
        · left
          have : a ∈ ({x} : Finset (Fin n)) := hxEq ▸ mem_inter.mpr hboth
          exact mem_singleton.mp this
        · right
          rcases ha with ha1 | ha2
          · exact Or.inl ⟨ha1, fun ha2 ↦ hboth ⟨ha1, ha2⟩⟩
          · exact Or.inr ⟨ha2, fun ha1 ↦ hboth ⟨ha1, ha2⟩⟩
      · rintro (rfl | ⟨ha1, _⟩ | ⟨ha2, _⟩)
        · exact Or.inl (mem_inter.mp hxInt).1
        · exact Or.inl ha1
        · exact Or.inr ha2
    have hUshade : insert x (symmDiff F₁ F₂) ∈ shade (2 * k - 1) ℱ := by
      rw [← hUeq, mem_shade]
      have := card_union_add_card_inter F₁ F₂
      exact ⟨by omega, F₁, hF₁, subset_union_left⟩
    have hnotDisj : ¬ Disjoint (insert x (symmDiff F₁ F₂)) F' := hInt' hUshade hF'
    obtain ⟨y, hy1, hyF'⟩ := Finset.not_disjoint_iff.mp hnotDisj
    have hyx : y = x := by
      rcases mem_insert.mp hy1 with rfl | hyS
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hSdisj hyS hyF')
    subst hyx
    exact ⟨y, mem_filter.mpr ⟨hyF', hUshade⟩⟩
  let ℰ : Fin n → Finset (Finset (Fin n)) := fun x ↦
    𝒜.filter (fun S ↦ ∃ h : (F'.filter (fun z ↦ insert z S ∈ shade (2 * k - 1) ℱ)).Nonempty,
      (F'.filter (fun z ↦ insert z S ∈ shade (2 * k - 1) ℱ)).min' h = x)
  refine ⟨ℰ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact Finset.filter_subset _ _
  · intro x _ S hS
    rcases (mem_filter.mp hS).2 with ⟨hne, hmin⟩
    have hmem := Finset.min'_mem _ hne
    rw [hmin] at hmem
    exact (mem_filter.mp hmem).2
  · ext S
    simp only [mem_biUnion, ℰ, mem_filter]
    constructor
    · rintro ⟨_, _, hS, _⟩
      exact hS
    · intro hS
      have hne := hex S hS
      set x := (F'.filter (fun z ↦ insert z S ∈ shade (2 * k - 1) ℱ)).min' hne
      have hxF' : x ∈ F' := (mem_filter.mp (Finset.min'_mem _ hne)).1
      exact ⟨x, hxF', hS, hne, rfl⟩
  · intro x _ y _ hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSx hSy
    rcases (mem_filter.mp hSx).2 with ⟨_, hminx⟩
    rcases (mem_filter.mp hSy).2 with ⟨_, hminy⟩
    exact hxy (hminx.symm.trans hminy)
  · intro x hx y hy hxy S hS T hT hDisj
    rcases (mem_filter.mp hS).2 with ⟨hnex, hminx⟩
    rcases (mem_filter.mp hT).2 with ⟨hney, hminy⟩
    have hSx : insert x S ∈ shade (2 * k - 1) ℱ := by
      have hm := Finset.min'_mem _ hnex
      rw [hminx] at hm
      exact (mem_filter.mp hm).2
    have hTy : insert y T ∈ shade (2 * k - 1) ℱ := by
      have hm := Finset.min'_mem _ hney
      rw [hminy] at hm
      exact (mem_filter.mp hm).2
    have hSF' : Disjoint S F' := (mem_avoidFamily.mp (mem_filter.mp hS).1).2
    have hTF' : Disjoint T F' := (mem_avoidFamily.mp (mem_filter.mp hT).1).2
    refine hInt' hSx hTy ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases mem_insert.mp hz1 with rfl | hzS
    · rcases mem_insert.mp hz2 with hEq | hzT
      · exact hxy hEq
      · exact Finset.disjoint_left.mp hTF' hzT hx
    · rcases mem_insert.mp hz2 with rfl | hzT
      · exact Finset.disjoint_left.mp hSF' hzS hy
      · exact Finset.disjoint_left.mp hDisj hzS hzT

/-! ### Claim 3.1 (`\ref{cl1}`) and Integer-Ceiling Strengthening -/

private lemma choose_ratio_ceil_lt {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) :
    let m := n - 2 * k + 1
    let ℓ := 2 * k - 2
    let r₀ := Nat.ceil (Real.sqrt k)
    (11 / 12 : ℝ) * (m.choose ℓ : ℝ) < ((m - r₀).choose ℓ : ℝ) := by
  intro m ℓ r₀
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hr₀_le_k : r₀ ≤ k := ceil_sqrt_le_self hk
  have hs_ge : (7 : ℝ) ≤ Real.sqrt k := sqrt_ge_seven_large hk
  have hmr₀_ge : ℓ ≤ m - r₀ := by omega
  have hpos_mr₀ : (0 : ℝ) < ((m - r₀).choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos hmr₀_ge
  suffices hratio : (m.choose ℓ : ℝ) / ((m - r₀).choose ℓ : ℝ) < 12 / 11 by
    rw [div_lt_iff₀ hpos_mr₀] at hratio
    linarith
  have hprod_eq : (m.choose ℓ : ℝ) / ((m - r₀).choose ℓ : ℝ) =
      ∏ j ∈ range ℓ, (((m : ℝ) - (j : ℝ)) / (((m - r₀ : ℕ) : ℝ) - (j : ℝ))) := by
    rw [← Ring.choose_natCast (R := ℝ), ← Ring.choose_natCast (R := ℝ),
      Ring.choose_real_eq_prod, Ring.choose_real_eq_prod]
    have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    rw [div_div_div_cancel_right₀ hfac, Finset.prod_div_distrib]
  rw [hprod_eq]
  set D : ℝ := (m : ℝ) - (r₀ : ℝ) - (ℓ : ℝ) + 1
  have hr₀_lt : (r₀ : ℝ) < Real.sqrt k + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h20 : 20 * (ℓ : ℝ) * (r₀ : ℝ) ≤ D := by
    have hmR : (m : ℝ) = (n : ℝ) - 2 * (k : ℝ) + 1 := by
      dsimp [m]
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast; ring
    have hℓR : (ℓ : ℝ) = 2 * (k : ℝ) - 2 := by
      dsimp [ℓ]
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h1 : (r₀ : ℝ) ≤ (8 / 7 : ℝ) * Real.sqrt k := by linarith
    have h2 : 20 * (ℓ : ℝ) * (r₀ : ℝ) ≤ 46 * (k : ℝ) * Real.sqrt k := by
      have hℓ_le : (ℓ : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hr₀_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      calc
        20 * (ℓ : ℝ) * (r₀ : ℝ) ≤ 20 * (2 * (k : ℝ)) * ((8 / 7 : ℝ) * Real.sqrt k) := by
          nlinarith
        _ ≤ 46 * (k : ℝ) * Real.sqrt k := by nlinarith
    have h3 : (r₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr₀_le_k
    have h4 : 5 * (k : ℝ) ≤ (k : ℝ) * Real.sqrt k := by nlinarith
    have hD_ge : 46 * (k : ℝ) * Real.sqrt k ≤ D := by
      dsimp [D]
      rw [hmR, hℓR]
      linarith
    exact h2.trans hD_ge
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < 20 * (ℓ : ℝ) * (r₀ : ℝ) := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
        have : (0 : ℝ) < Real.sqrt k := by linarith
        exact lt_of_lt_of_le this (Nat.le_ceil _)
      positivity
    linarith
  have hterm : ∀ j ∈ range ℓ,
      ((m : ℝ) - (j : ℝ)) / (((m - r₀ : ℕ) : ℝ) - (j : ℝ)) ≤ Real.exp ((r₀ : ℝ) / D) := by
    intro j hj
    have hjlt : j < ℓ := mem_range.mp hj
    have hmr₀_cast : ((m - r₀ : ℕ) : ℝ) = (m : ℝ) - (r₀ : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hmr₀_cast]
    have hden_ge : D ≤ (m : ℝ) - (r₀ : ℝ) - (j : ℝ) := by
      have hj_le : (j : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : j + 1 ≤ ℓ := hjlt
        have hR : ((j + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      dsimp [D]; linarith
    have hden_pos : 0 < (m : ℝ) - (r₀ : ℝ) - (j : ℝ) := by linarith
    have hsplit : ((m : ℝ) - (j : ℝ)) / ((m : ℝ) - (r₀ : ℝ) - (j : ℝ)) =
        1 + (r₀ : ℝ) / ((m : ℝ) - (r₀ : ℝ) - (j : ℝ)) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsplit]
    have hfrac : (r₀ : ℝ) / ((m : ℝ) - (r₀ : ℝ) - (j : ℝ)) ≤ (r₀ : ℝ) / D :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg r₀) hD_pos hden_ge
    linarith [Real.add_one_le_exp ((r₀ : ℝ) / D)]
  have hprod_le :
      ∏ j ∈ range ℓ, (((m : ℝ) - (j : ℝ)) / (((m - r₀ : ℕ) : ℝ) - (j : ℝ))) ≤
        (Real.exp ((r₀ : ℝ) / D)) ^ ℓ := by
    calc
      ∏ j ∈ range ℓ, (((m : ℝ) - (j : ℝ)) / (((m - r₀ : ℕ) : ℝ) - (j : ℝ)))
          ≤ ∏ _j ∈ range ℓ, Real.exp ((r₀ : ℝ) / D) := by
            refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) hterm
            have hjlt : j < ℓ := mem_range.mp hj
            have hnum : (0 : ℝ) ≤ (m : ℝ) - (j : ℝ) := by
              have : j ≤ m := by omega
              have hR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
              linarith
            have hden : (0 : ℝ) ≤ ((m - r₀ : ℕ) : ℝ) - (j : ℝ) := by
              have : j ≤ m - r₀ := by omega
              have hR : (j : ℝ) ≤ ((m - r₀ : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            exact div_nonneg hnum hden
      _ = (Real.exp ((r₀ : ℝ) / D)) ^ ℓ := by rw [Finset.prod_const, Finset.card_range]
  have hexp_le : (Real.exp ((r₀ : ℝ) / D)) ^ ℓ ≤ Real.exp (1 / 20 : ℝ) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc', div_le_iff₀ hD_pos]
    linarith
  exact (hprod_le.trans hexp_le).trans_lt exp_one_div_20_lt

/-- Integer-ceiling strengthening of the dominant-part lower bound: there exists `i ∈ F'` with
`C(m, ℓ) - C(m - ⌈√k⌉, ℓ) < |ℰ_i|`. -/
theorem claim_cl1_ceil {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {ℰ : Fin n → Finset (Finset (Fin n))}
    (hsub : ∀ x ∈ F', ℰ x ⊆ avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F')
    (hpart : F'.biUnion ℰ = avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F')
    (hdisj : (F' : Set (Fin n)).PairwiseDisjoint ℰ)
    (hcross : ∀ x ∈ F', ∀ y ∈ F', x ≠ y →
      Set.CrossIntersecting (ℰ x : Set (Finset (Fin n))) (ℰ y : Set (Finset (Fin n))))
    (hlarge : (1 / 10 : ℝ) * ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) ≤
      (#(avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F') : ℝ)) :
    let m := n - 2 * k + 1
    let ℓ := 2 * k - 2
    ∃ i ∈ F', ((m.choose ℓ : ℝ) - ((m - Nat.ceil (Real.sqrt k)).choose ℓ : ℝ)) < (#(ℰ i) : ℝ) := by
  intro m ℓ
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  set 𝒜 := avoidFamily (levelSlice (symmDiffSet ℱ) ℓ) F'
  have hsum_eq : ∑ x ∈ F', #(ℰ x) = #𝒜 := by
    rw [← hpart, card_biUnion hdisj]
  -- Binomial relation: m * C(m-1, ℓ-1) = ℓ * C(m, ℓ)
  have hbin : ((m - 1).choose (ℓ - 1) : ℝ) * (m : ℝ) = (m.choose ℓ : ℝ) * (ℓ : ℝ) := by
    have hNat : m * (m - 1).choose (ℓ - 1) = m.choose ℓ * ℓ := by
      have h1 := Nat.add_one_mul_choose_eq (m - 1) (ℓ - 1)
      have hm1 : m - 1 + 1 = m := by omega
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      rw [hm1, hℓ1] at h1
      exact h1
    have hR : (m : ℝ) * ((m - 1).choose (ℓ - 1) : ℝ) = (m.choose ℓ : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast hNat
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hℓ_over_m : (ℓ : ℝ) / (m : ℝ) < 1 / 60 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have hNat : 60 * ℓ < m := by omega
    have hR : ((60 * ℓ : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hNat
    push_cast at hR
    linarith
  have hch_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (show ℓ ≤ m by omega)
  have hpred_lt : ((m - 1).choose (ℓ - 1) : ℝ) < (1 / 60 : ℝ) * (m.choose ℓ : ℝ) := by
    have heq : ((m - 1).choose (ℓ - 1) : ℝ) = ((ℓ : ℝ) / (m : ℝ)) * (m.choose ℓ : ℝ) := by
      field_simp [hm_pos.ne']
      linarith [hbin]
    rw [heq]
    exact mul_lt_mul_of_pos_right hℓ_over_m hch_pos
  -- Step 1: ∃ i ∈ F', #𝒜 - C(m-1, ℓ-1) ≤ #(ℰ i)
  have hex_dom : ∃ i ∈ F', #𝒜 - (m - 1).choose (ℓ - 1) ≤ #(ℰ i) := by
    by_contra hno
    push Not at hno
    have herase_gt : ∀ i ∈ F', (m - 1).choose (ℓ - 1) < ∑ j ∈ F'.erase i, #(ℰ j) := by
      intro i hi
      have h1 : #(ℰ i) + ∑ j ∈ F'.erase i, #(ℰ j) = #𝒜 := by
        rw [Finset.add_sum_erase F' (fun j ↦ #(ℰ j)) hi, hsum_eq]
      have h2 := hno i hi
      omega
    have hpart2 : ∃ I₁ I₂ : Finset (Fin n), I₁ ⊆ F' ∧ I₂ ⊆ F' ∧ Disjoint I₁ I₂ ∧
        (m - 1).choose (ℓ - 1) < ∑ j ∈ I₁, #(ℰ j) ∧
        (m - 1).choose (ℓ - 1) < ∑ j ∈ I₂, #(ℰ j) := by
      by_cases hbig : ∃ j ∈ F', (m - 1).choose (ℓ - 1) < #(ℰ j)
      · rcases hbig with ⟨j, hjF', hjgt⟩
        refine ⟨{j}, F'.erase j, singleton_subset_iff.mpr hjF', erase_subset j F',
          Finset.disjoint_singleton_left.mpr (notMem_erase j F'), ?_, herase_gt j hjF'⟩
        simpa using hjgt
      · push Not at hbig
        let 𝒞 : Finset (Finset (Fin n)) :=
          F'.powerset.filter (fun I ↦ (m - 1).choose (ℓ - 1) < ∑ j ∈ I, #(ℰ j))
        have h𝒞ne : 𝒞.Nonempty := by
          refine ⟨F', mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ?_⟩⟩
          rw [hsum_eq]
          have hR : ((m - 1).choose (ℓ - 1) : ℝ) < (#𝒜 : ℝ) := by linarith
          exact_mod_cast hR
        obtain ⟨I₁, hI₁mem, hI₁min⟩ := Finset.exists_min_image 𝒞 Finset.card h𝒞ne
        rcases mem_filter.mp hI₁mem with ⟨hI₁pow, hI₁gt⟩
        have hI₁sub : I₁ ⊆ F' := mem_powerset.mp hI₁pow
        have hI₁ne : I₁.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, sum_empty] at hI₁gt
          omega
        obtain ⟨x₀, hx₀⟩ := hI₁ne
        have herase_le : ∑ j ∈ I₁.erase x₀, #(ℰ j) ≤ (m - 1).choose (ℓ - 1) := by
          by_contra hgt
          push Not at hgt
          have hmem : I₁.erase x₀ ∈ 𝒞 :=
            mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x₀ I₁).trans hI₁sub), hgt⟩
          have hle := hI₁min (I₁.erase x₀) hmem
          have hlt : #(I₁.erase x₀) < #I₁ := card_erase_lt_of_mem hx₀
          omega
        have hI₁_le : ∑ j ∈ I₁, #(ℰ j) ≤ 2 * (m - 1).choose (ℓ - 1) := by
          rw [← Finset.add_sum_erase I₁ (fun j ↦ #(ℰ j)) hx₀]
          have := hbig x₀ (hI₁sub hx₀)
          omega
        refine ⟨I₁, F' \ I₁, hI₁sub, sdiff_subset, disjoint_sdiff, hI₁gt, ?_⟩
        have hsplit : (∑ j ∈ I₁, #(ℰ j)) + (∑ j ∈ F' \ I₁, #(ℰ j)) = #𝒜 := by
          rw [← Finset.sum_union disjoint_sdiff, union_sdiff_of_subset hI₁sub, hsum_eq]
        have h3lt : 3 * (m - 1).choose (ℓ - 1) < #𝒜 := by
          have hR : (3 : ℝ) * ((m - 1).choose (ℓ - 1) : ℝ) < (#𝒜 : ℝ) := by linarith
          exact_mod_cast hR
        omega
    rcases hpart2 with ⟨I₁, I₂, hI₁F', hI₂F', hI₁₂, hsum1, hsum2⟩
    set ℬ₁ := I₁.biUnion ℰ
    set ℬ₂ := I₂.biUnion ℰ
    have hℬ₁card : #ℬ₁ = ∑ j ∈ I₁, #(ℰ j) :=
      card_biUnion (hdisj.subset (by exact_mod_cast hI₁F'))
    have hℬ₂card : #ℬ₂ = ∑ j ∈ I₂, #(ℰ j) :=
      card_biUnion (hdisj.subset (by exact_mod_cast hI₂F'))
    have hℬ₁disj : ∀ S ∈ ℬ₁, Disjoint S F' := by
      intro S hS
      rcases mem_biUnion.mp hS with ⟨j, hj, hSj⟩
      exact (mem_avoidFamily.mp (hsub j (hI₁F' hj) hSj)).2
    have hℬ₂disj : ∀ S ∈ ℬ₂, Disjoint S F' := by
      intro S hS
      rcases mem_biUnion.mp hS with ⟨j, hj, hSj⟩
      exact (mem_avoidFamily.mp (hsub j (hI₂F' hj) hSj)).2
    have hℬ₁sz : (ℬ₁ : Set (Finset (Fin n))).Sized ℓ := by
      intro S hS
      rcases mem_biUnion.mp (mem_coe.mp hS) with ⟨j, hj, hSj⟩
      exact (mem_levelSlice.mp (mem_avoidFamily.mp (hsub j (hI₁F' hj) hSj)).1).2
    have hℬ₂sz : (ℬ₂ : Set (Finset (Fin n))).Sized ℓ := by
      intro S hS
      rcases mem_biUnion.mp (mem_coe.mp hS) with ⟨j, hj, hSj⟩
      exact (mem_levelSlice.mp (mem_avoidFamily.mp (hsub j (hI₂F' hj) hSj)).1).2
    have hℬcross : Set.CrossIntersecting (ℬ₁ : Set (Finset (Fin n)))
        (ℬ₂ : Set (Finset (Fin n))) := by
      intro S hS T hT
      rcases mem_biUnion.mp (mem_coe.mp hS) with ⟨i, hi, hSi⟩
      rcases mem_biUnion.mp (mem_coe.mp hT) with ⟨j, hj, hTj⟩
      have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hI₁₂ hi (h ▸ hj)
      exact hcross i (hI₁F' hi) j (hI₂F' hj) hij hSi hTj
    have hcard_sub : Fintype.card {x : Fin n // x ∉ F'} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, (mem_shade.mp hF').1]
      omega
    set 𝒞₁ := ℬ₁.image (fun S ↦ S.subtype (· ∉ F'))
    set 𝒞₂ := ℬ₂.image (fun S ↦ S.subtype (· ∉ F'))
    have h𝒞₁card : #𝒞₁ = #ℬ₁ := toCompl_card hℬ₁disj
    have h𝒞₂card : #𝒞₂ = #ℬ₂ := toCompl_card hℬ₂disj
    have h𝒞₁sz : (𝒞₁ : Set (Finset {x : Fin n // x ∉ F'})).Sized ℓ :=
      toCompl_sized hℬ₁disj hℬ₁sz
    have h𝒞₂sz : (𝒞₂ : Set (Finset {x : Fin n // x ∉ F'})).Sized ℓ :=
      toCompl_sized hℬ₂disj hℬ₂sz
    have h𝒞cross : Set.CrossIntersecting (𝒞₁ : Set (Finset {x : Fin n // x ∉ F'}))
        (𝒞₂ : Set (Finset {x : Fin n // x ∉ F'})) :=
      toCompl_crossIntersecting hℬ₁disj hℬcross
    have hFcard : Ring.choose ((m - 1 : ℕ) : ℝ) (Fintype.card {x : Fin n // x ∉ F'} - ℓ) ≤
        (#𝒞₁ : ℝ) := by
      rw [hcard_sub, Ring.choose_natCast, h𝒞₁card, hℬ₁card]
      have hsym : (m - 1).choose (m - ℓ) = (m - 1).choose (ℓ - 1) := by
        have h1 := Nat.choose_symm (show m - ℓ ≤ m - 1 by omega)
        have h2 : m - 1 - (m - ℓ) = ℓ - 1 := by omega
        rw [h2] at h1
        exact h1.symm
      rw [hsym]
      exact_mod_cast hsum1.le
    have hbound := theorem_cros (α := {x : Fin n // x ∉ F'}) (k := ℓ) (ℓ := ℓ)
      (by rw [hcard_sub]; omega)
      (x := ((m - 1 : ℕ) : ℝ))
      (by rw [hcard_sub]; exact_mod_cast (show m - ℓ ≤ m - 1 by omega))
      h𝒞₁sz h𝒞₂sz h𝒞cross hFcard
    rw [hcard_sub, Ring.choose_natCast, h𝒞₂card, hℬ₂card] at hbound
    have hpascal : (m.choose ℓ : ℝ) - ((m - 1).choose ℓ : ℝ) = ((m - 1).choose (ℓ - 1) : ℝ) := by
      have hNat : (m - 1).choose (ℓ - 1) + (m - 1).choose ℓ = m.choose ℓ := by
        have h := Nat.choose_succ_succ (m - 1) (ℓ - 1)
        simp only [Nat.succ_eq_add_one] at h
        have hm1 : m - 1 + 1 = m := by omega
        have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
        rw [hm1, hℓ1] at h
        omega
      have hR : ((m - 1).choose (ℓ - 1) : ℝ) + ((m - 1).choose ℓ : ℝ) = (m.choose ℓ : ℝ) := by
        exact_mod_cast hNat
      linarith
    rw [hpascal] at hbound
    have hsum2R : ((m - 1).choose (ℓ - 1) : ℝ) < (∑ j ∈ I₂, #(ℰ j) : ℕ) := by
      exact_mod_cast hsum2
    linarith
  -- Step 2: deduce the quantitative bound using choose_ratio_ceil_lt
  rcases hex_dom with ⟨i, hiF', hi_ge⟩
  refine ⟨i, hiF', ?_⟩
  have hpred_le_A : (m - 1).choose (ℓ - 1) ≤ #𝒜 := by
    have hR : ((m - 1).choose (ℓ - 1) : ℝ) ≤ (#𝒜 : ℝ) := by linarith
    exact_mod_cast hR
  have hiR : (#𝒜 : ℝ) - ((m - 1).choose (ℓ - 1) : ℝ) ≤ (#(ℰ i) : ℝ) := by
    have h1 : ((#𝒜 - (m - 1).choose (ℓ - 1) : ℕ) : ℝ) ≤ (#(ℰ i) : ℝ) := by exact_mod_cast hi_ge
    rwa [Nat.cast_sub hpred_le_A] at h1
  have h11 : (11 / 12 : ℝ) * (m.choose ℓ : ℝ) < ((m - Nat.ceil (Real.sqrt k)).choose ℓ : ℝ) :=
    choose_ratio_ceil_lt hk hn
  linarith

/-- Dominant-part lower bound in the pairwise cross-intersecting partition: there exists `i ∈ F'`
with `C(m, ℓ) - Ring.choose (m - √k) ℓ < |ℰ_i|`. -/
theorem claim_cl1 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {ℰ : Fin n → Finset (Finset (Fin n))}
    (hsub : ∀ x ∈ F', ℰ x ⊆ avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F')
    (hpart : F'.biUnion ℰ = avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F')
    (hdisj : (F' : Set (Fin n)).PairwiseDisjoint ℰ)
    (hcross : ∀ x ∈ F', ∀ y ∈ F', x ≠ y →
      Set.CrossIntersecting (ℰ x : Set (Finset (Fin n))) (ℰ y : Set (Finset (Fin n))))
    (hlarge : (1 / 10 : ℝ) * ((n - 2 * k + 1).choose (2 * k - 2) : ℝ) ≤
      (#(avoidFamily (levelSlice (symmDiffSet ℱ) (2 * k - 2)) F') : ℝ)) :
    let m := n - 2 * k + 1
    let ℓ := 2 * k - 2
    ∃ i ∈ F', ((m.choose ℓ : ℝ) - Ring.choose ((m : ℝ) - Real.sqrt k) ℓ) < (#(ℰ i) : ℝ) := by
  intro m ℓ
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hr₀_le : Nat.ceil (Real.sqrt k) ≤ k := ceil_sqrt_le_self hk
  obtain ⟨i, hiF', hi⟩ := claim_cl1_ceil hk hn hF' hsub hpart hdisj hcross hlarge
  refine ⟨i, hiF', ?_⟩
  have hmono : ((m - Nat.ceil (Real.sqrt k)).choose ℓ : ℝ) ≤
      Ring.choose ((m : ℝ) - Real.sqrt k) ℓ := by
    rw [← Ring.choose_natCast (R := ℝ)]
    have hle : ((m - Nat.ceil (Real.sqrt k) : ℕ) : ℝ) ≤ (m : ℝ) - Real.sqrt k := by
      rw [Nat.cast_sub (by omega)]
      linarith [Nat.le_ceil (Real.sqrt k)]
    have hmem1 : ((m - Nat.ceil (Real.sqrt k) : ℕ) : ℝ) ∈ Set.Ici ((ℓ - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      exact_mod_cast (show ℓ - 1 ≤ m - Nat.ceil (Real.sqrt k) by omega)
    have hmem2 : (m : ℝ) - Real.sqrt k ∈ Set.Ici ((ℓ - 1 : ℕ) : ℝ) :=
      Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hmem1) hle)
    exact (Ring.strictMonoOn_choose_real (show 1 ≤ ℓ by omega)).monotoneOn hmem1 hmem2 hle
  linarith

/-! ### Claim 3.2 (`\ref{cl2}`): Valid Regime, Empty Regime, Sharp Repair, and Counterexample -/

private lemma sectionFamily_cross_setup {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} {i : Fin n} (hiF' : i ∈ F')
    {ℰi : Finset (Finset (Fin n))}
    (hℰi_disj : ∀ S ∈ ℰi, Disjoint S F')
    (hℰi_shade : ∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ)
    {A : Finset (Fin n)} (hAF' : A ⊆ F') (hiA : i ∉ A) :
    (∀ T ∈ sectionFamily (shade (2 * k - 1) ℱ) A F', Disjoint T F') ∧
    ((sectionFamily (shade (2 * k - 1) ℱ) A F' : Set (Finset (Fin n))).Sized (2 * k - 1 - #A)) ∧
    Set.CrossIntersecting
      (sectionFamily (shade (2 * k - 1) ℱ) A F' : Set (Finset (Fin n)))
      (ℰi : Set (Finset (Fin n))) := by
  have hInt' : (shade (2 * k - 1) ℱ : Set (Finset (Fin n))).Intersecting :=
    intersecting_shade (2 * k - 1) hInt
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    exact ((mem_sectionFamily hAF').mp hT).1
  · intro T hT
    rcases (mem_sectionFamily hAF').mp (mem_coe.mp hT) with ⟨hTF', hTA⟩
    have hTA_disj : Disjoint T A := hTF'.mono_right hAF'
    have hcard : #(T ∪ A) = 2 * k - 1 := (mem_shade.mp hTA).1
    rw [card_union_of_disjoint hTA_disj] at hcard
    omega
  · intro T hT H hH hDisj
    rcases (mem_sectionFamily hAF').mp (mem_coe.mp hT) with ⟨hTF', hTA⟩
    have hHshade : insert i H ∈ shade (2 * k - 1) ℱ := hℰi_shade H hH
    have hHF' : Disjoint H F' := hℰi_disj H hH
    refine hInt' hTA hHshade ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases mem_union.mp hz1 with hzT | hzA
    · rcases mem_insert.mp hz2 with rfl | hzH
      · exact Finset.disjoint_left.mp hTF' hzT hiF'
      · exact Finset.disjoint_left.mp hDisj hzT hzH
    · rcases mem_insert.mp hz2 with rfl | hzH
      · exact hiA hzA
      · exact Finset.disjoint_left.mp hHF' hzH (hAF' hzA)

/-- Section-family upper bound in the real-binomial regime `2k - 1 - |A| ≥ √k`:
`|ℱ'(A, F')| ≤ Ring.choose (m - √k) (m - 2k + 1 + |A|)`. -/
theorem claim_cl2_of_ge_sqrt {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {i : Fin n} (hiF' : i ∈ F')
    {ℰi : Finset (Finset (Fin n))}
    (hℰi_disj : ∀ S ∈ ℰi, Disjoint S F')
    (hℰi_sz : (ℰi : Set (Finset (Fin n))).Sized (2 * k - 2))
    (hℰi_shade : ∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ)
    (hℰi_gt : (((n - 2 * k + 1).choose (2 * k - 2) : ℝ) -
      Ring.choose (((n - 2 * k + 1 : ℕ) : ℝ) - Real.sqrt k) (2 * k - 2)) < (#ℰi : ℝ))
    {A : Finset (Fin n)} (hAF' : A ⊆ F') (hiA : i ∉ A)
    (hAge : Real.sqrt k ≤ ((2 * k - 1 - #A : ℕ) : ℝ)) :
    let m := n - 2 * k + 1
    (#(sectionFamily (shade (2 * k - 1) ℱ) A F') : ℝ) ≤
      Ring.choose ((m : ℝ) - Real.sqrt k) (m - 2 * k + 1 + #A) := by
  intro m
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hAcard_le : #A ≤ 2 * k - 2 := by
    have hsub : A ⊆ F'.erase i := subset_erase.mpr ⟨hAF', hiA⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hiF', (mem_shade.mp hF').1] at h1
    omega
  set s := 2 * k - 1 - #A
  set ℓ := 2 * k - 2
  obtain ⟨hSdisj, hSsz, hScross⟩ :=
    sectionFamily_cross_setup hInt hiF' hℰi_disj hℰi_shade hAF' hiA
  have hcard_sub : Fintype.card {x : Fin n // x ∉ F'} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, (mem_shade.mp hF').1]
    omega
  have hms_eq : m - s = m - 2 * k + 1 + #A := by omega
  by_contra hlt
  push Not at hlt
  set 𝒞₁ := (sectionFamily (shade (2 * k - 1) ℱ) A F').image (fun S ↦ S.subtype (· ∉ F'))
  set 𝒞₂ := ℰi.image (fun S ↦ S.subtype (· ∉ F'))
  have h𝒞₁card : #𝒞₁ = #(sectionFamily (shade (2 * k - 1) ℱ) A F') := toCompl_card hSdisj
  have h𝒞₂card : #𝒞₂ = #ℰi := toCompl_card hℰi_disj
  have hx : ((Fintype.card {x : Fin n // x ∉ F'} - s : ℕ) : ℝ) ≤ (m : ℝ) - Real.sqrt k := by
    rw [hcard_sub, Nat.cast_sub (by omega)]
    linarith
  have hFcard : Ring.choose ((m : ℝ) - Real.sqrt k)
      (Fintype.card {x : Fin n // x ∉ F'} - s) ≤ (#𝒞₁ : ℝ) := by
    rw [hcard_sub, hms_eq, h𝒞₁card]
    exact hlt.le
  have hbound := theorem_cros (α := {x : Fin n // x ∉ F'}) (k := s) (ℓ := ℓ)
    (by rw [hcard_sub]; omega) hx
    (toCompl_sized hSdisj hSsz) (toCompl_sized hℰi_disj hℰi_sz)
    (toCompl_crossIntersecting hSdisj hScross) hFcard
  rw [hcard_sub, h𝒞₂card] at hbound
  linarith

/-- Empty-section boundary regime `2k - 1 - |A| < √k`: the section family `ℱ'(A, F')` is
necessarily empty. -/
theorem claim_cl2_empty_of_lt_sqrt {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {i : Fin n} (hiF' : i ∈ F')
    {ℰi : Finset (Finset (Fin n))}
    (hℰi_disj : ∀ S ∈ ℰi, Disjoint S F')
    (hℰi_sz : (ℰi : Set (Finset (Fin n))).Sized (2 * k - 2))
    (hℰi_shade : ∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ)
    (hℰi_gt : (((n - 2 * k + 1).choose (2 * k - 2) : ℝ) -
      Ring.choose (((n - 2 * k + 1 : ℕ) : ℝ) - Real.sqrt k) (2 * k - 2)) < (#ℰi : ℝ))
    {A : Finset (Fin n)} (hAF' : A ⊆ F') (hiA : i ∉ A)
    (hAlt : ((2 * k - 1 - #A : ℕ) : ℝ) < Real.sqrt k) :
    sectionFamily (shade (2 * k - 1) ℱ) A F' = ∅ := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hAcard_le : #A ≤ 2 * k - 2 := by
    have hsub : A ⊆ F'.erase i := subset_erase.mpr ⟨hAF', hiA⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hiF', (mem_shade.mp hF').1] at h1
    omega
  set m := n - 2 * k + 1
  set s := 2 * k - 1 - #A
  set ℓ := 2 * k - 2
  obtain ⟨hSdisj, hSsz, hScross⟩ :=
    sectionFamily_cross_setup hInt hiF' hℰi_disj hℰi_shade hAF' hiA
  by_contra hne
  have hpos : 1 ≤ #(sectionFamily (shade (2 * k - 1) ℱ) A F') :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
  have hcard_sub : Fintype.card {x : Fin n // x ∉ F'} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, (mem_shade.mp hF').1]
    omega
  set 𝒞₁ := (sectionFamily (shade (2 * k - 1) ℱ) A F').image (fun S ↦ S.subtype (· ∉ F'))
  set 𝒞₂ := ℰi.image (fun S ↦ S.subtype (· ∉ F'))
  have h𝒞₁card : #𝒞₁ = #(sectionFamily (shade (2 * k - 1) ℱ) A F') := toCompl_card hSdisj
  have h𝒞₂card : #𝒞₂ = #ℰi := toCompl_card hℰi_disj
  have hFcard : Ring.choose ((m - s : ℕ) : ℝ)
      (Fintype.card {x : Fin n // x ∉ F'} - s) ≤ (#𝒞₁ : ℝ) := by
    rw [hcard_sub, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, h𝒞₁card]
    exact_mod_cast hpos
  have hbound := theorem_cros (α := {x : Fin n // x ∉ F'}) (k := s) (ℓ := ℓ)
    (by rw [hcard_sub]; omega)
    (x := ((m - s : ℕ) : ℝ))
    (by rw [hcard_sub])
    (toCompl_sized hSdisj hSsz) (toCompl_sized hℰi_disj hℰi_sz)
    (toCompl_crossIntersecting hSdisj hScross) hFcard
  rw [hcard_sub, h𝒞₂card] at hbound
  have hsqrt_le_k : Real.sqrt k ≤ (k : ℝ) := by
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast ceil_sqrt_le_self hk)
  have hmono : Ring.choose ((m : ℝ) - Real.sqrt k) ℓ < Ring.choose ((m - s : ℕ) : ℝ) ℓ := by
    have hlt : (m : ℝ) - Real.sqrt k < ((m - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    have hmem1 : (m : ℝ) - Real.sqrt k ∈ Set.Ici ((ℓ - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      have hNat : ℓ - 1 + k ≤ m := by omega
      have hR : ((ℓ - 1 : ℕ) : ℝ) + (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNat
      linarith
    have hmem2 : ((m - s : ℕ) : ℝ) ∈ Set.Ici ((ℓ - 1 : ℕ) : ℝ) :=
      Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hmem1) hlt.le)
    exact Ring.strictMonoOn_choose_real (show 1 ≤ ℓ by omega) hmem1 hmem2 hlt
  linarith

/-- Uniform integer-ceiling section bound: for all `A ⊆ F'` with `i ∉ A`,
`|ℱ'(A, F')| ≤ (m - ⌈√k⌉).choose (m - 2k + 1 + |A|)`. -/
theorem claim_cl2_ceil {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {i : Fin n} (hiF' : i ∈ F')
    {ℰi : Finset (Finset (Fin n))}
    (hℰi_disj : ∀ S ∈ ℰi, Disjoint S F')
    (hℰi_sz : (ℰi : Set (Finset (Fin n))).Sized (2 * k - 2))
    (hℰi_shade : ∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ)
    (hℰi_gt : (((n - 2 * k + 1).choose (2 * k - 2) : ℝ) -
      (((n - 2 * k + 1) - Nat.ceil (Real.sqrt k)).choose (2 * k - 2) : ℝ)) < (#ℰi : ℝ))
    {A : Finset (Fin n)} (hAF' : A ⊆ F') (hiA : i ∉ A) :
    let m := n - 2 * k + 1;
    #(sectionFamily (shade (2 * k - 1) ℱ) A F') ≤
      (m - Nat.ceil (Real.sqrt k)).choose (m - 2 * k + 1 + #A) := by
  intro m
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hr₀_le : Nat.ceil (Real.sqrt k) ≤ k := ceil_sqrt_le_self hk
  have hAcard_le : #A ≤ 2 * k - 2 := by
    have hsub : A ⊆ F'.erase i := subset_erase.mpr ⟨hAF', hiA⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hiF', (mem_shade.mp hF').1] at h1
    omega
  set r₀ := Nat.ceil (Real.sqrt k)
  set s := 2 * k - 1 - #A
  set ℓ := 2 * k - 2
  obtain ⟨hSdisj, hSsz, hScross⟩ :=
    sectionFamily_cross_setup hInt hiF' hℰi_disj hℰi_shade hAF' hiA
  have hcard_sub : Fintype.card {x : Fin n // x ∉ F'} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, (mem_shade.mp hF').1]
    omega
  have hms_eq : m - s = m - 2 * k + 1 + #A := by omega
  set 𝒞₁ := (sectionFamily (shade (2 * k - 1) ℱ) A F').image (fun S ↦ S.subtype (· ∉ F'))
  set 𝒞₂ := ℰi.image (fun S ↦ S.subtype (· ∉ F'))
  have h𝒞₁card : #𝒞₁ = #(sectionFamily (shade (2 * k - 1) ℱ) A F') := toCompl_card hSdisj
  have h𝒞₂card : #𝒞₂ = #ℰi := toCompl_card hℰi_disj
  by_cases hrs : r₀ ≤ s
  · by_contra hgt
    push Not at hgt
    have hFcard : Ring.choose ((m - r₀ : ℕ) : ℝ)
        (Fintype.card {x : Fin n // x ∉ F'} - s) ≤ (#𝒞₁ : ℝ) := by
      rw [hcard_sub, hms_eq, Ring.choose_natCast, h𝒞₁card]
      exact_mod_cast hgt.le
    have hbound := theorem_cros (α := {x : Fin n // x ∉ F'}) (k := s) (ℓ := ℓ)
      (by rw [hcard_sub]; omega)
      (x := ((m - r₀ : ℕ) : ℝ))
      (by rw [hcard_sub]; exact_mod_cast (show m - s ≤ m - r₀ by omega))
      (toCompl_sized hSdisj hSsz) (toCompl_sized hℰi_disj hℰi_sz)
      (toCompl_crossIntersecting hSdisj hScross) hFcard
    rw [hcard_sub, Ring.choose_natCast, h𝒞₂card] at hbound
    linarith
  · push Not at hrs
    have hzero : #(sectionFamily (shade (2 * k - 1) ℱ) A F') = 0 := by
      by_contra hne
      have hpos : 1 ≤ #(sectionFamily (shade (2 * k - 1) ℱ) A F') := Nat.pos_of_ne_zero hne
      have hFcard : Ring.choose ((m - s : ℕ) : ℝ)
          (Fintype.card {x : Fin n // x ∉ F'} - s) ≤ (#𝒞₁ : ℝ) := by
        rw [hcard_sub, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, h𝒞₁card]
        exact_mod_cast hpos
      have hbound := theorem_cros (α := {x : Fin n // x ∉ F'}) (k := s) (ℓ := ℓ)
        (by rw [hcard_sub]; omega)
        (x := ((m - s : ℕ) : ℝ))
        (by rw [hcard_sub])
        (toCompl_sized hSdisj hSsz) (toCompl_sized hℰi_disj hℰi_sz)
        (toCompl_crossIntersecting hSdisj hScross) hFcard
      rw [hcard_sub, Ring.choose_natCast, h𝒞₂card] at hbound
      have hmono : ((m - r₀).choose ℓ : ℝ) ≤ ((m - s).choose ℓ : ℝ) := by
        exact_mod_cast Nat.choose_le_choose ℓ (by omega : m - r₀ ≤ m - s)
      linarith
    rw [hzero]
    exact Nat.zero_le _

/-- Boundary counterexample to the literal real-binomial section upper bound:
for `k = 50`, `n = 24000`, `m = n - 2k + 1 = 23901`, `a = 93 ≤ 2k - 2`, we have
`n ≥ 60 k √k` while `Ring.choose (m - √k) (m - 2k + 1 + a) < 0`. -/
theorem claim_cl2_literal_counterexample :
    let k : ℕ := 50
    let n : ℕ := 24000
    let m : ℕ := n - 2 * k + 1
    let a : ℕ := 93
    50 ≤ k ∧
    60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ) ∧
    a ≤ 2 * k - 2 ∧
    Ring.choose ((m : ℝ) - Real.sqrt k) (m - 2 * k + 1 + a) < 0 := by
  refine ⟨le_rfl, ?_, by decide, ?_⟩
  · have hsqrt_le : Real.sqrt (50 : ℝ) ≤ 8 := by
      calc
        Real.sqrt (50 : ℝ) ≤ Real.sqrt (8 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 8 := Real.sqrt_sq (by norm_num)
    push_cast
    linarith
  · have hsqrt_gt : (7 : ℝ) < Real.sqrt (50 : ℝ) := by
      calc
        (7 : ℝ) = Real.sqrt (7 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (50 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt : Real.sqrt (50 : ℝ) < 8 := by
      calc
        Real.sqrt (50 : ℝ) < Real.sqrt (8 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 8 := Real.sqrt_sq (by norm_num)
    change Ring.choose ((23901 : ℝ) - Real.sqrt 50) (23894 + 1) < 0
    rw [Ring.choose_real_eq_prod, Finset.prod_range_succ]
    refine div_neg_of_neg_of_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _))
    refine mul_neg_of_pos_of_neg (Finset.prod_pos fun j hj ↦ ?_) (by push_cast; linarith)
    have hjlt : j < 23894 := mem_range.mp hj
    have hjle : (j : ℝ) ≤ 23893 := by exact_mod_cast (show j ≤ 23893 by omega)
    linarith

/-! ### Claim 3.3 (`\ref{cl3}`) and Lemma 3.1 (`\ref{lem1}`) -/

/-- Upper bound on avoiding shade members via section summation:
`|ℱ'(\overline{i})| ≤ Ring.choose (n - √k - 1) (n - 2k)`. -/
theorem claim_cl3 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    {F' : Finset (Fin n)} (hF' : F' ∈ shade (2 * k - 1) ℱ)
    {i : Fin n} (hiF' : i ∈ F')
    {ℰi : Finset (Finset (Fin n))}
    (hℰi_disj : ∀ S ∈ ℰi, Disjoint S F')
    (hℰi_sz : (ℰi : Set (Finset (Fin n))).Sized (2 * k - 2))
    (hℰi_shade : ∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ)
    (hℰi_gt : (((n - 2 * k + 1).choose (2 * k - 2) : ℝ) -
      (((n - 2 * k + 1) - Nat.ceil (Real.sqrt k)).choose (2 * k - 2) : ℝ)) < (#ℰi : ℝ)) :
    (#(avoidElem (shade (2 * k - 1) ℱ) i) : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k - 1) (n - 2 * k) := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul hk hn
  have hr₀_le : Nat.ceil (Real.sqrt k) ≤ k := ceil_sqrt_le_self hk
  set ℱ' := shade (2 * k - 1) ℱ
  set m := n - 2 * k + 1
  set r₀ := Nat.ceil (Real.sqrt k)
  have hdecomp : #(avoidElem ℱ' i) =
      ∑ A ∈ (F'.erase i).powerset, #(sectionFamily ℱ' A F') := by
    have hbi : avoidElem ℱ' i =
        (F'.erase i).powerset.biUnion (fun A ↦ ℱ'.filter (fun G ↦ G ∩ F' = A)) := by
      ext G
      simp only [mem_avoidElem, mem_biUnion, mem_powerset, mem_filter]
      constructor
      · rintro ⟨hG, hiG⟩
        refine ⟨G ∩ F', ?_, hG, rfl⟩
        exact subset_erase.mpr ⟨inter_subset_right, fun h ↦ hiG (mem_inter.mp h).1⟩
      · rintro ⟨A, hAsub, hG, hEq⟩
        refine ⟨hG, fun hiG ↦ ?_⟩
        have : i ∈ A := hEq ▸ mem_inter.mpr ⟨hiG, hiF'⟩
        exact (notMem_erase i F') (hAsub this)
    rw [hbi, card_biUnion]
    · refine sum_congr rfl fun A _ ↦ (card_sectionFamily ℱ' A F').symm
    · intro A₁ _ A₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro G hG₁ hG₂
      exact hne ((mem_filter.mp hG₁).2.symm.trans (mem_filter.mp hG₂).2)
  have hsum_le : #(avoidElem ℱ' i) ≤
      ∑ A ∈ (F'.erase i).powerset, (m - r₀).choose (m - 2 * k + 1 + #A) := by
    rw [hdecomp]
    refine sum_le_sum fun A hA ↦ ?_
    have hAsub : A ⊆ F'.erase i := mem_powerset.mp hA
    exact claim_cl2_ceil hk hn hInt hF' hiF' hℰi_disj hℰi_sz hℰi_shade hℰi_gt
      (hAsub.trans (erase_subset i F')) (fun hiA ↦ (notMem_erase i F') (hAsub hiA))
  have herase_card : #(F'.erase i) = 2 * k - 2 := by
    rw [card_erase_of_mem hiF', (mem_shade.mp hF').1]
    omega
  have hgroup : ∑ A ∈ (F'.erase i).powerset, (m - r₀).choose (m - 2 * k + 1 + #A) =
      ∑ a ∈ range (2 * k - 1), (2 * k - 2).choose a * (m - r₀).choose (m - 2 * k + 1 + a) := by
    have hpow : (F'.erase i).powerset =
        (range (2 * k - 1)).biUnion (fun a ↦ (F'.erase i).powersetCard a) := by
      ext A
      simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · intro hA
        have hle : #A ≤ 2 * k - 2 := (card_le_card hA).trans_eq herase_card
        exact ⟨#A, by omega, hA, rfl⟩
      · rintro ⟨_, _, hA, _⟩
        exact hA
    rw [hpow, sum_biUnion]
    · refine sum_congr rfl fun a _ ↦ ?_
      calc
        ∑ A ∈ (F'.erase i).powersetCard a, (m - r₀).choose (m - 2 * k + 1 + #A)
            = ∑ _A ∈ (F'.erase i).powersetCard a, (m - r₀).choose (m - 2 * k + 1 + a) := by
              refine sum_congr rfl fun A hA ↦ by rw [(mem_powersetCard.mp hA).2]
        _ = (2 * k - 2).choose a * (m - r₀).choose (m - 2 * k + 1 + a) := by
              rw [sum_const, smul_eq_mul, card_powersetCard, herase_card]
    · intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      exact hne ((mem_powersetCard.mp hA₁).2.symm.trans (mem_powersetCard.mp hA₂).2)
  have hvand : ∑ a ∈ range (2 * k - 1),
      (2 * k - 2).choose a * (m - r₀).choose (m - 2 * k + 1 + a) =
      (n - 1 - r₀).choose (n - 2 * k) := by
    have hsum_top : (2 * k - 2) + (m - r₀) = n - 1 - r₀ := by omega
    rw [← hsum_top, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b c ↦ (2 * k - 2).choose b * (m - r₀).choose c)]
    have htrunc : ∑ b ∈ range (n - 2 * k + 1),
        (2 * k - 2).choose b * (m - r₀).choose (n - 2 * k - b) =
        ∑ b ∈ range (2 * k - 1),
          (2 * k - 2).choose b * (m - r₀).choose (n - 2 * k - b) := by
      refine (Finset.sum_subset (range_mono (by omega)) fun b _ hbnot ↦ ?_).symm
      have hgt : 2 * k - 2 < b := by
        rw [mem_range] at hbnot; omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    rw [htrunc]
    refine Finset.sum_nbij' (fun a ↦ 2 * k - 2 - a) (fun b ↦ 2 * k - 2 - b)
      ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [mem_range] at ha ⊢; omega
    · intro b hb; rw [mem_range] at hb ⊢; omega
    · intro a ha; rw [mem_range] at ha; omega
    · intro b hb; rw [mem_range] at hb; omega
    · intro a ha
      rw [mem_range] at ha
      have hsym : (2 * k - 2).choose (2 * k - 2 - a) = (2 * k - 2).choose a :=
        Nat.choose_symm (by omega)
      have hidx : n - 2 * k - (2 * k - 2 - a) = m - 2 * k + 1 + a := by omega
      rw [hsym, hidx]
  have hnat_bound : #(avoidElem ℱ' i) ≤ (n - 1 - r₀).choose (n - 2 * k) :=
    hsum_le.trans (hgroup.trans hvand).le
  have hreal_bound : (#(avoidElem ℱ' i) : ℝ) ≤ ((n - 1 - r₀).choose (n - 2 * k) : ℝ) := by
    exact_mod_cast hnat_bound
  refine hreal_bound.trans ?_
  rw [← Ring.choose_natCast (R := ℝ)]
  have hle : ((n - 1 - r₀ : ℕ) : ℝ) ≤ (n : ℝ) - Real.sqrt k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Nat.le_ceil (Real.sqrt k)]
  have hmem1 : ((n - 1 - r₀ : ℕ) : ℝ) ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := by
    rw [Set.mem_Ici]
    exact_mod_cast (show n - 2 * k - 1 ≤ n - 1 - r₀ by omega)
  have hmem2 : (n : ℝ) - Real.sqrt k - 1 ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) :=
    Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hmem1) hle)
  exact (Ring.strictMonoOn_choose_real (show 1 ≤ n - 2 * k by omega)).monotoneOn hmem1 hmem2 hle

/-- Large-range diversity upper bound: if `n ≥ 60 k √k`, `k ≥ 50`, `ℱ ⊆ ([n] choose k)`
is intersecting, and `|𝒮𝒟(ℱ)| ≥ ∑_{l=0}^{k-1} C(n - 1, 2l)`, then
`γ(∇^(2k-1) ℱ) ≤ Ring.choose (n - √k - 1) (n - 2k)`. -/
theorem lemma_lem1 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    ((shade (2 * k - 1) ℱ).diversity : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k - 1) (n - 2 * k) := by
  obtain ⟨F', hF', hlarge⟩ := exists_shade_avoidFamily_large hk hn hℱ hInt hSD
  obtain ⟨ℰ, hsub, hshade, hpart, hdisj, hcross⟩ :=
    exists_partition_avoidFamily (by omega) hℱ hInt hF'
  obtain ⟨i, hiF', hi_gt⟩ := claim_cl1_ceil hk hn hF' hsub hpart hdisj hcross hlarge
  have hℰi_disj : ∀ S ∈ ℰ i, Disjoint S F' := fun S hS ↦
    (mem_avoidFamily.mp (hsub i hiF' hS)).2
  have hℰi_sz : (ℰ i : Set (Finset (Fin n))).Sized (2 * k - 2) := fun S hS ↦
    (mem_levelSlice.mp (mem_avoidFamily.mp (hsub i hiF' (mem_coe.mp hS))).1).2
  have hcl3 := claim_cl3 hk hn hInt hF' hiF' hℰi_disj hℰi_sz (hshade i hiF') hi_gt
  have hdiv_le : (shade (2 * k - 1) ℱ).diversity ≤ #(avoidElem (shade (2 * k - 1) ℱ) i) := by
    rw [avoidElem_def]
    exact Finset.diversity_le_card_filter_notMem _ i
  exact (Nat.cast_le.mpr hdiv_le).trans hcl3

end

end Papers.arxiv_2606_20043
