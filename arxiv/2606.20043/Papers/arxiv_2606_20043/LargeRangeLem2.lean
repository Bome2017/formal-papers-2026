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
public import Papers.arxiv_2606_20043.LargeRangeLem1

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Range Lemma 3.2 and Theorem 1.2 (`n ≥ 60 k^(3/2)`)

Formalization of Section 3.3 (Claims 3.4–3.5 and Lemma 3.2) and the large-range deduction of
Theorem 1.2 (`\ref{M1}`) from Section 3.1 of L. Feng, Z. Huang, Q. Wang, and Y. Wu,
*Improved bound on symmetric differences of intersecting families* (`arXiv:2606.20043`), proved
under standard Lean axioms.

## Main declarations

- `claim_cl4`, `claim_cl6`: Claims 3.4–3.5 (`\ref{cl4}`, `\ref{cl6}`) bounding shadow levels of
  the complement family `𝒢`.
- `lemma_lem2`: Lemma 3.2 (`\ref{lem2}`), strict upper bound on `|𝒮𝒟(ℱ)|` under small positive
  shade diversity.
- `card_symmDiffSet_lt_of_diversity_pos_large`, `theorem_M1_large`: Theorem 1.2 (`\ref{M1}`) in
  the large range `n ≥ 60 k^(3/2)`.
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Elementary Parameter and Complement-in-`U` Helpers -/

private lemma sqrt_ge_seven_lem2 {k : ℕ} (hk : 50 ≤ k) : (7 : ℝ) ≤ Real.sqrt k := by
  have hk' : (49 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 49 ≤ k)
  calc
    (7 : ℝ) = Real.sqrt (7 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt 49 := by norm_num
    _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk'

private lemma nat_ge_420_mul_lem2 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) : 420 * k ≤ n := by
  have hs := sqrt_ge_seven_lem2 hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hR : ((420 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hR

private lemma sqrt_le_self_lem2 {k : ℕ} (hk : 50 ≤ k) : Real.sqrt k ≤ (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  calc
    Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = (k : ℝ) := Real.sqrt_sq (by linarith)

private lemma card_image_sdiff_of_subset {α : Type*} [DecidableEq α] {U : Finset α}
    {ℋ : Finset (Finset α)} (hℋ : ∀ T ∈ ℋ, T ⊆ U) :
    #(ℋ.image (fun T ↦ U \ T)) = #ℋ := by
  rw [card_image_of_injOn]
  intro T₁ hT₁ T₂ hT₂ hEq
  dsimp only at hEq
  have h1 := Finset.sdiff_sdiff_eq_self (hℋ T₁ hT₁)
  have h2 := Finset.sdiff_sdiff_eq_self (hℋ T₂ hT₂)
  rw [← h1, ← h2, hEq]

private lemma sized_image_sdiff {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
    {ℋ : Finset (Finset α)} (hℋ : ∀ T ∈ ℋ, T ⊆ U) (hsz : (ℋ : Set (Finset α)).Sized r) :
    ((ℋ.image (fun T ↦ U \ T) : Finset (Finset α)) : Set (Finset α)).Sized (#U - r) := by
  intro S hS
  rcases mem_image.mp (mem_coe.mp hS) with ⟨T, hT, rfl⟩
  rw [card_sdiff_of_subset (hℋ T hT), hsz hT]

private lemma shadowLevel_compl_shade_eq {n k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k - 1)
    (h2k : 2 * k ≤ n) {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (x₀ : Fin n) :
    let U := Finset.univ.erase x₀
    shadowLevel (n - 2 * k) ((avoidElem (shade (k + t) ℱ) x₀).image (fun T ↦ U \ T)) =
      (avoidElem (shade (2 * k - 1) ℱ) x₀).image (fun T ↦ U \ T) := by
  intro U
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  ext P
  simp only [mem_shadowLevel, mem_image, mem_avoidElem, mem_shade]
  constructor
  · rintro ⟨hPcard, Q, ⟨T, ⟨⟨hTcard, F, hF, hFT⟩, hxT⟩, rfl⟩, hPQ⟩
    have hTU : T ⊆ U := subset_erase.mpr ⟨subset_univ T, hxT⟩
    have hPU : P ⊆ U := hPQ.trans sdiff_subset
    refine ⟨U \ P, ⟨⟨?_, F, hF, ?_⟩, ?_⟩, Finset.sdiff_sdiff_eq_self hPU⟩
    · rw [card_sdiff_of_subset hPU, hUcard, hPcard]; omega
    · intro a haF
      have haT : a ∈ T := hFT haF
      refine mem_sdiff.mpr ⟨hTU haT, fun haP ↦ (mem_sdiff.mp (hPQ haP)).2 haT⟩
    · exact fun hx ↦ (notMem_erase x₀ Finset.univ) (sdiff_subset hx)
  · rintro ⟨R, ⟨⟨hRcard, F, hF, hFR⟩, hxR⟩, rfl⟩
    have hRU : R ⊆ U := subset_erase.mpr ⟨subset_univ R, hxR⟩
    have hcard : #(U \ R) = n - 2 * k := by
      rw [card_sdiff_of_subset hRU, hUcard, hRcard]; omega
    refine ⟨hcard, ?_⟩
    have hdiff_card : t ≤ #(R \ F) := by
      rw [card_sdiff_of_subset hFR, hRcard, hℱ hF]; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hdiff_card
    have hFS_disj : Disjoint F S := Finset.disjoint_right.mpr fun a haS haF ↦
      (mem_sdiff.mp (hSsub haS)).2 haF
    set T := F ∪ S
    have hTR : T ⊆ R := union_subset hFR (hSsub.trans sdiff_subset)
    have hTcard : #T = k + t := by rw [card_union_of_disjoint hFS_disj, hℱ hF, hScard]
    refine ⟨U \ T, ⟨T, ⟨⟨hTcard, F, hF, subset_union_left⟩, fun hxT ↦ hxR (hTR hxT)⟩, rfl⟩, ?_⟩
    exact sdiff_subset_sdiff Subset.rfl hTR

private lemma shadowLevel_shadowLevel_eq {α : Type*} [Fintype α] [DecidableEq α]
    {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) {ℋ : Finset (Finset α)}
    (hℋ : (ℋ : Set (Finset α)).Sized r) :
    shadowLevel p (shadowLevel q ℋ) = shadowLevel p ℋ := by
  ext A
  simp only [mem_shadowLevel]
  constructor
  · rintro ⟨hA, B, ⟨_, C, hC, hBC⟩, hAB⟩
    exact ⟨hA, C, hC, hAB.trans hBC⟩
  · rintro ⟨hA, C, hC, hAC⟩
    have hrem : q - p ≤ #(C \ A) := by
      rw [card_sdiff_of_subset hAC, hℋ hC, hA]; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hrem
    have hAS : Disjoint A S := Finset.disjoint_right.mpr fun a haS haA ↦
      (mem_sdiff.mp (hSsub haS)).2 haA
    refine ⟨hA, A ∪ S, ⟨?_, C, hC, union_subset hAC (hSsub.trans sdiff_subset)⟩, subset_union_left⟩
    rw [card_union_of_disjoint hAS, hA, hScard]; omega

private lemma choose_real_div_eq_prod {x : ℝ} {a b : ℕ} (hab : a ≤ b)
    (hapos : Ring.choose x a ≠ 0) :
    Ring.choose x b / Ring.choose x a =
      ∏ i ∈ Icc (a + 1) b, (x - (i : ℝ) + 1) / (i : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hempty : Icc (a + 1) a = ∅ := by
      ext i; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [div_self hapos, hempty, prod_empty]
  | succ m hm ih =>
    have hIcc : Icc (a + 1) (m + 1) = insert (m + 1) (Icc (a + 1) m) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : m + 1 ∉ Icc (a + 1) m := by simp only [mem_Icc]; omega
    rw [hIcc, prod_insert hnotmem, ← ih]
    have hstep := Ring.choose_real_sub_one_add_one x m
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrec : Ring.choose x (m + 1) =
        ((x - ((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) * Ring.choose x m := by
      push_cast at hstep hm1 ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hm1]
      linarith
    rw [hrec, mul_div_assoc]

/-! ### Claim 3.4 (`\ref{cl4}`) and Claim 3.5 (`\ref{cl6}`) -/

/-- Exponential shadow-ratio bound on complement shades: for `0 ≤ t ≤ k - 1`,
`|𝒢^{k+t}| / |Δ^{k+t-1} 𝒢| ≤ exp (-√k)` with `0 < |Δ^{k+t-1} 𝒢|`. -/
theorem claim_cl4 {n k t : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)) (ht : t ≤ k - 1)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity)
    {x₀ : Fin n}
    (hx₀_le : (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k)) :
    let U := Finset.univ.erase x₀
    let 𝒢 := (avoidElem ℱ x₀).image (fun T ↦ U \ T)
    let 𝒢t := (avoidElem (shade (k + t) ℱ) x₀).image (fun T ↦ U \ T)
    (#𝒢t : ℝ) / (#(shadowLevel (k + t - 1) 𝒢) : ℝ) ≤ Real.exp (-Real.sqrt k) ∧
      0 < #(shadowLevel (k + t - 1) 𝒢) := by
  intro U 𝒢 𝒢t
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have hs_ge : (7 : ℝ) ≤ Real.sqrt k := sqrt_ge_seven_lem2 hk
  have hsqrt_le_k : Real.sqrt k ≤ (k : ℝ) := sqrt_le_self_lem2 hk
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  set 𝒢' := (avoidElem (shade (2 * k - 1) ℱ) x₀).image (fun T ↦ U \ T)
  have hsub' : ∀ T ∈ avoidElem (shade (2 * k - 1) ℱ) x₀, T ⊆ U := fun T hT ↦
    subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
  have hsub0 : ∀ T ∈ avoidElem ℱ x₀, T ⊆ U := fun T hT ↦
    subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
  have hsubt : ∀ T ∈ avoidElem (shade (k + t) ℱ) x₀, T ⊆ U := fun T hT ↦
    subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
  have h𝒢'card : #𝒢' = #(avoidElem (shade (2 * k - 1) ℱ) x₀) :=
    card_image_sdiff_of_subset hsub'
  have h𝒢'sz : (𝒢' : Set (Finset (Fin n))).Sized (n - 2 * k) := by
    have hsz : (avoidElem (shade (2 * k - 1) ℱ) x₀ : Set (Finset (Fin n))).Sized (2 * k - 1) :=
      fun T hT ↦ (mem_shade.mp (mem_avoidElem.mp (mem_coe.mp hT)).1).1
    have h1 := sized_image_sdiff hsub' hsz
    rwa [hUcard, show n - 1 - (2 * k - 1) = n - 2 * k by omega] at h1
  have h𝒢sz : (𝒢 : Set (Finset (Fin n))).Sized (n - 1 - k) := by
    have hsz : (avoidElem ℱ x₀ : Set (Finset (Fin n))).Sized k :=
      fun T hT ↦ hℱ (mem_avoidElem.mp (mem_coe.mp hT)).1
    have h1 := sized_image_sdiff hsub0 hsz
    rwa [hUcard] at h1
  have h𝒢tsz : (𝒢t : Set (Finset (Fin n))).Sized (n - k - t - 1) := by
    have hsz : (avoidElem (shade (k + t) ℱ) x₀ : Set (Finset (Fin n))).Sized (k + t) :=
      fun T hT ↦ (mem_shade.mp (mem_avoidElem.mp (mem_coe.mp hT)).1).1
    have h1 := sized_image_sdiff hsubt hsz
    rwa [hUcard, show n - 1 - (k + t) = n - k - t - 1 by omega] at h1
  have hshad_t : shadowLevel (n - 2 * k) 𝒢t = 𝒢' :=
    shadowLevel_compl_shade_eq (by omega) ht (by omega) hℱ x₀
  have hshad_0 : shadowLevel (n - 2 * k) 𝒢 = 𝒢' := by
    have h := shadowLevel_compl_shade_eq (t := 0) (by omega) (by omega) (by omega) hℱ x₀
    have hshade0 : shade k ℱ = ℱ := by
      simpa using shade_eq_upShadow_iterate (q := k) le_rfl hℱ
    simpa [hshade0] using h
  have hshad_eq : shadowLevel (k + t - 1) 𝒢 = shadowLevel (k + t - 1) 𝒢' := by
    rw [← hshad_0, shadowLevel_shadowLevel_eq (by omega) (by omega) h𝒢sz]
  -- Lower bound on #𝒢' via diversity_shade_ge_of_diversity_pos
  have hFdiv : 1 ≤ ℱ.diversity := by
    by_contra h0
    have hF0 : ℱ.diversity = 0 := by omega
    have hS0 := (diversity_shade_eq_zero_iff (k := k) (q := 2 * k - 1) (by omega)
      (by rw [Fintype.card_fin]; omega) hℱ).mpr hF0
    omega
  have h𝒢'_lo_nat : (n - k - 1).choose (n - 2 * k) ≤ #𝒢' := by
    have h1 := diversity_shade_ge_of_diversity_pos (q := 2 * k - 1) (by omega) hℱ hFdiv
    rw [Fintype.card_fin, show 2 * k - 1 - k = k - 1 by omega] at h1
    have hsym : (n - k - 1).choose (k - 1) = (n - k - 1).choose (n - 2 * k) := by
      rw [← Nat.choose_symm (show k - 1 ≤ n - k - 1 by omega)]
      congr 1; omega
    rw [hsym] at h1
    have h2 : (shade (2 * k - 1) ℱ).diversity ≤ #(avoidElem (shade (2 * k - 1) ℱ) x₀) := by
      rw [avoidElem_def]; exact Finset.diversity_le_card_filter_notMem _ x₀
    omega
  -- Choose real x with Ring.choose x (n - 2k) = #𝒢' and n - k - 1 ≤ x ≤ n - √k
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    Ring.exists_choose_real_eq (r := n - 2 * k) (by omega) (Nat.cast_nonneg (#𝒢'))
  have hx_ge : ((n - k - 1 : ℕ) : ℝ) ≤ x := by
    by_contra hlt
    push Not at hlt
    have hm1 : ((n - k - 1 : ℕ) : ℝ) ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]; exact_mod_cast (show n - 2 * k - 1 ≤ n - k - 1 by omega)
    have hlt' := Ring.strictMonoOn_choose_real (show 1 ≤ n - 2 * k by omega)
      (Set.mem_Ici.mpr hx_mem) hm1 hlt
    dsimp only at hlt'
    rw [hx_eq, Ring.choose_natCast] at hlt'
    have hlo : ((n - k - 1).choose (n - 2 * k) : ℝ) ≤ (#𝒢' : ℝ) := by exact_mod_cast h𝒢'_lo_nat
    linarith
  have hx_le : x ≤ (n : ℝ) - Real.sqrt k := by
    by_contra hlt
    push Not at hlt
    have hm1 : (n : ℝ) - Real.sqrt k ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      have hNat : n - 2 * k - 1 + k ≤ n := by omega
      have hR : ((n - 2 * k - 1 : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNat
      linarith
    have hlt' := Ring.strictMonoOn_choose_real (show 1 ≤ n - 2 * k by omega)
      hm1 (Set.mem_Ici.mpr hx_mem) hlt
    dsimp only at hlt'
    rw [hx_eq, h𝒢'card] at hlt'
    linarith
  -- Upper bound on #𝒢t via Lovasz shadow theorem
  have h𝒢t_le : (#𝒢t : ℝ) ≤ Ring.choose x (n - k - t - 1) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      Ring.exists_choose_real_eq (r := n - k - t - 1) (by omega) (Nat.cast_nonneg (#𝒢t))
    have hxm : x ∈ Set.Ici ((n - k - t - 1 - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      have hNat : n - k - t - 1 - 1 ≤ n - k - 1 := by omega
      exact le_trans (by exact_mod_cast hNat) hx_ge
    have hxy : x < y := by
      by_contra hge
      push Not at hge
      have hle := (Ring.strictMonoOn_choose_real (show 1 ≤ n - k - t - 1 by omega)).monotoneOn
        (Set.mem_Ici.mpr hy_mem) hxm hge
      linarith
    have hy_ge_r : ((n - k - t - 1 : ℕ) : ℝ) ≤ y := by
      have h1 : ((n - k - t - 1 : ℕ) : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n - k - t - 1 ≤ n - k - 1 by omega)
      linarith
    have hL79 := theorem_L79 (k := n - k - t - 1) (p := n - 2 * k) (by omega) hy_ge_r h𝒢tsz hy_eq.le
    rw [hshad_t, ← hx_eq] at hL79
    have hlt' := Ring.strictMonoOn_choose_real (show 1 ≤ n - 2 * k by omega)
      (Set.mem_Ici.mpr hx_mem) (Set.mem_Ici.mpr (le_trans hx_mem hxy.le)) hxy
    linarith
  -- Lower bound on #Δ^{k+t-1} 𝒢 via Lovasz shadow theorem on 𝒢'
  have hsh_ge : Ring.choose x (k + t - 1) ≤ (#(shadowLevel (k + t - 1) 𝒢) : ℝ) := by
    rw [hshad_eq]
    have hx_ge' : ((n - 2 * k : ℕ) : ℝ) ≤ x := by
      exact le_trans (by exact_mod_cast (show n - 2 * k ≤ n - k - 1 by omega)) hx_ge
    exact theorem_L79 (k := n - 2 * k) (p := k + t - 1) (by omega) hx_ge' h𝒢'sz hx_eq.le
  have hch_pos : 0 < Ring.choose x (k + t - 1) := by
    apply Ring.choose_real_pos_of_sub_one_lt (by omega)
    have hNat : k + t - 1 - 1 < n - k - 1 := by omega
    exact lt_of_lt_of_le (by exact_mod_cast hNat) hx_ge
  have hsh_posR : (0 : ℝ) < (#(shadowLevel (k + t - 1) 𝒢) : ℝ) := lt_of_lt_of_le hch_pos hsh_ge
  have hsh_pos : 0 < #(shadowLevel (k + t - 1) 𝒢) := by exact_mod_cast hsh_posR
  refine ⟨?_, hsh_pos⟩
  have hratio_le : (#𝒢t : ℝ) / (#(shadowLevel (k + t - 1) 𝒢) : ℝ) ≤
      Ring.choose x (n - k - t - 1) / Ring.choose x (k + t - 1) := by
    calc
      (#𝒢t : ℝ) / (#(shadowLevel (k + t - 1) 𝒢) : ℝ)
          ≤ Ring.choose x (n - k - t - 1) / (#(shadowLevel (k + t - 1) 𝒢) : ℝ) :=
            div_le_div_of_nonneg_right h𝒢t_le hsh_posR.le
      _ ≤ Ring.choose x (n - k - t - 1) / Ring.choose x (k + t - 1) :=
            div_le_div_of_nonneg_left (le_trans (Nat.cast_nonneg _) h𝒢t_le) hch_pos hsh_ge
  refine hratio_le.trans ?_
  rw [choose_real_div_eq_prod (by omega : k + t - 1 ≤ n - k - t - 1) hch_pos.ne']
  have hidx_eq : k + t - 1 + 1 = k + t := by omega
  rw [hidx_eq]
  set I := Icc (k + t) (n - k - t - 1)
  have hstep1 : ∏ i ∈ I, (x - (i : ℝ) + 1) / (i : ℝ) ≤
      ∏ i ∈ I, ((n : ℝ) - Real.sqrt k - (i : ℝ) + 1) / (i : ℝ) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hi' := mem_Icc.mp hi
      have hnum : 0 ≤ x - (i : ℝ) + 1 := by
        have : (i : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ n - k - 1 by omega)
        linarith
      exact div_nonneg hnum (Nat.cast_nonneg i)
    · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg i)
  have hstep2 : ∏ i ∈ I, ((n : ℝ) - Real.sqrt k - (i : ℝ) + 1) / (i : ℝ) =
      ∏ i ∈ I, ((i : ℝ) - Real.sqrt k + 2) / (i : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_nbij' (fun i ↦ n - 1 - i) (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro j hj; rw [mem_Icc] at hj; omega
    · intro i hi
      rw [mem_Icc] at hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
  have hstep3 : ∏ i ∈ I, ((i : ℝ) - Real.sqrt k + 2) / (i : ℝ) ≤
      Real.exp (-(Real.sqrt k - 2) * ∑ i ∈ I, (1 : ℝ) / (i : ℝ)) := by
    calc
      ∏ i ∈ I, ((i : ℝ) - Real.sqrt k + 2) / (i : ℝ)
          ≤ ∏ i ∈ I, Real.exp (-(Real.sqrt k - 2) * ((1 : ℝ) / (i : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            · have hi1 : k ≤ i := by have := (mem_Icc.mp hi).1; omega
              have hiR : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
              exact div_nonneg (by linarith) (Nat.cast_nonneg i)
            · have hi_pos : (0 : ℝ) < (i : ℝ) := by
                have := (mem_Icc.mp hi).1; exact_mod_cast (show 0 < i by omega)
              have heq : ((i : ℝ) - Real.sqrt k + 2) / (i : ℝ) =
                  1 + -(Real.sqrt k - 2) * ((1 : ℝ) / (i : ℝ)) := by
                field_simp [hi_pos.ne']
                ring
              rw [heq]
              linarith [Real.add_one_le_exp (-(Real.sqrt k - 2) * ((1 : ℝ) / (i : ℝ)))]
      _ = Real.exp (∑ i ∈ I, -(Real.sqrt k - 2) * ((1 : ℝ) / (i : ℝ))) :=
            (Real.exp_sum I _).symm
      _ = Real.exp (-(Real.sqrt k - 2) * ∑ i ∈ I, (1 : ℝ) / (i : ℝ)) := by
            rw [← Finset.mul_sum]
  have hharm : Real.log (((n - k - t : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)) ≤
      ∑ i ∈ I, (1 : ℝ) / (i : ℝ) := by
    have h := harmonic_sum_ge_log_div (a := k + t) (b := n - k - t - 1) (by omega) (by omega)
    rwa [show n - k - t - 1 + 1 = n - k - t by omega] at h
  have hexp_bound := section3_claim4_exp_bound hk hn ht
  have hstep4 : Real.exp (-(Real.sqrt k - 2) * ∑ i ∈ I, (1 : ℝ) / (i : ℝ)) ≤
      Real.exp (-Real.sqrt k) := by
    apply Real.exp_le_exp.mpr
    have hmul : (Real.sqrt k - 2) * Real.log (((n - k - t : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)) ≤
        (Real.sqrt k - 2) * ∑ i ∈ I, (1 : ℝ) / (i : ℝ) :=
      mul_le_mul_of_nonneg_left hharm (by linarith)
    linarith
  exact (hstep1.trans_eq hstep2).trans (hstep3.trans hstep4)

/-- One-step and iterated shadow-ratio bounds for `𝒢 = {U \ F : F ∈ ℱ(\overline{x₀})}`:
`|Δ^(i-1) 𝒢| ≤ (1 / (4 √k)) * |Δ^i 𝒢|` for `1 ≤ i ≤ 2k - 2`. -/
theorem claim_cl6 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (x₀ : Fin n) :
    let U := Finset.univ.erase x₀
    let 𝒢 := (avoidElem ℱ x₀).image (fun T ↦ U \ T)
    (∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 2 →
      (#(shadowLevel (i - 1) 𝒢) : ℝ) ≤ (1 / (4 * Real.sqrt k)) * (#(shadowLevel i 𝒢) : ℝ)) ∧
    (∀ t : ℕ, t ≤ k - 1 →
      (#(shadowLevel (k + t - 1) 𝒢) : ℝ) ≤
        (1 / (4 * Real.sqrt k)) ^ (k - t - 1) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ)) := by
  intro U 𝒢
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have hs_ge : (7 : ℝ) ≤ Real.sqrt k := sqrt_ge_seven_lem2 hk
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  have h𝒢sz : (𝒢 : Set (Finset (Fin n))).Sized (n - 1 - k) := by
    have hsub0 : ∀ T ∈ avoidElem ℱ x₀, T ⊆ U := fun T hT ↦
      subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
    have hsz : (avoidElem ℱ x₀ : Set (Finset (Fin n))).Sized k :=
      fun T hT ↦ hℱ (mem_avoidElem.mp (mem_coe.mp hT)).1
    have h1 := sized_image_sdiff hsub0 hsz
    rwa [hUcard] at h1
  have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * k - 2 →
      (#(shadowLevel (i - 1) 𝒢) : ℝ) ≤ (1 / (4 * Real.sqrt k)) * (#(shadowLevel i 𝒢) : ℝ) := by
    intro i hi1 hi2
    set 𝒜 := shadowLevel (i - 1) 𝒢
    set ℬ := shadowLevel i 𝒢
    have hcount_eq : ∑ A ∈ 𝒜, #{B ∈ ℬ | A ⊆ B} = ∑ B ∈ ℬ, #{A ∈ 𝒜 | A ⊆ B} := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hright : ∑ B ∈ ℬ, #{A ∈ 𝒜 | A ⊆ B} = i * #ℬ := by
      calc
        ∑ B ∈ ℬ, #{A ∈ 𝒜 | A ⊆ B}
            = ∑ B ∈ ℬ, #(B.powersetCard (i - 1)) := by
              refine sum_congr rfl fun B hB ↦ ?_
              rcases mem_shadowLevel.mp hB with ⟨_, G, hG, hBG⟩
              congr 1
              ext A
              simp only [mem_filter, mem_powersetCard, mem_shadowLevel, 𝒜]
              exact ⟨fun ⟨⟨hAcard, _⟩, hAB⟩ ↦ ⟨hAB, hAcard⟩,
                fun ⟨hAB, hAcard⟩ ↦ ⟨⟨hAcard, G, hG, hAB.trans hBG⟩, hAB⟩⟩
        _ = ∑ _B ∈ ℬ, i := by
              refine sum_congr rfl fun B hB ↦ ?_
              rw [card_powersetCard, (mem_shadowLevel.mp hB).1,
                ← Nat.choose_symm (show i - 1 ≤ i by omega),
                show i - (i - 1) = 1 by omega, Nat.choose_one_right]
        _ = i * #ℬ := by rw [sum_const, smul_eq_mul, mul_comm]
    have hleft : (n - k - i) * #𝒜 ≤ ∑ A ∈ 𝒜, #{B ∈ ℬ | A ⊆ B} := by
      calc
        (n - k - i) * #𝒜 = ∑ _A ∈ 𝒜, (n - k - i) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ A ∈ 𝒜, #{B ∈ ℬ | A ⊆ B} := by
              refine sum_le_sum fun A hA ↦ ?_
              rcases mem_shadowLevel.mp hA with ⟨hAcard, G, hG, hAG⟩
              have hGcard : #G = n - 1 - k := h𝒢sz hG
              have hdiff : #(G \ A) = n - k - i := by
                rw [card_sdiff_of_subset hAG, hGcard, hAcard]; omega
              have hmap : (G \ A).image (fun x ↦ insert x A) ⊆ ℬ.filter (fun B ↦ A ⊆ B) := by
                intro B hB
                rcases mem_image.mp hB with ⟨x, hx, rfl⟩
                have hxG : x ∈ G := (mem_sdiff.mp hx).1
                have hxA : x ∉ A := (mem_sdiff.mp hx).2
                rw [mem_filter, mem_shadowLevel]
                refine ⟨⟨?_, G, hG, insert_subset_iff.mpr ⟨hxG, hAG⟩⟩, subset_insert x A⟩
                rw [card_insert_of_notMem hxA, hAcard]; omega
              have hinj : Set.InjOn (fun x ↦ insert x A) ((G \ A : Finset (Fin n)) : Set (Fin n)) :=
                by
                intro x₁ hx₁ x₂ hx₂ hEq
                dsimp only at hEq
                have h1 : x₁ ∈ insert x₂ A := hEq ▸ mem_insert_self x₁ A
                rcases mem_insert.mp h1 with h | h
                · exact h
                · exact False.elim ((mem_sdiff.mp (mem_coe.mp hx₁)).2 h)
              rw [← hdiff, ← card_image_of_injOn hinj]
              exact card_le_card hmap
    have hNat : (n - k - i) * #𝒜 ≤ i * #ℬ := hleft.trans_eq (hcount_eq.trans hright)
    have hR : ((n - k - i : ℕ) : ℝ) * (#𝒜 : ℝ) ≤ (i : ℝ) * (#ℬ : ℝ) := by exact_mod_cast hNat
    have hden_ge : 8 * (k : ℝ) * Real.sqrt k ≤ ((n - k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hiR : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show i ≤ 2 * k by omega)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hi_le : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show i ≤ 2 * k by omega)
    have h1 : 8 * (k : ℝ) * Real.sqrt k * (#𝒜 : ℝ) ≤ 2 * (k : ℝ) * (#ℬ : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (#𝒜), Nat.cast_nonneg (α := ℝ) (#ℬ)]
    have h4s_pos : 0 < 4 * Real.sqrt k := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [one_div_mul_eq_div, le_div_iff₀ h4s_pos]
    nlinarith
  refine ⟨hstep, ?_⟩
  intro t ht
  have hind : ∀ d : ℕ, d ≤ k - 1 →
      (#(shadowLevel (2 * k - 2 - d) 𝒢) : ℝ) ≤
        (1 / (4 * Real.sqrt k)) ^ d * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := hstep (2 * k - 2 - d) (by omega) (by omega)
      rw [show 2 * k - 2 - d - 1 = 2 * k - 2 - (d + 1) by omega] at h1
      have h2 := ih (by omega)
      have hnn : (0 : ℝ) ≤ 1 / (4 * Real.sqrt k) := by positivity
      calc
        (#(shadowLevel (2 * k - 2 - (d + 1)) 𝒢) : ℝ)
            ≤ (1 / (4 * Real.sqrt k)) * (#(shadowLevel (2 * k - 2 - d) 𝒢) : ℝ) := h1
        _ ≤ (1 / (4 * Real.sqrt k)) *
              ((1 / (4 * Real.sqrt k)) ^ d * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hnn
        _ = (1 / (4 * Real.sqrt k)) ^ (d + 1) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
            rw [pow_succ']; ring
  simpa [show 2 * k - 2 - (k - t - 1) = k + t - 1 by omega] using hind (k - t - 1) (by omega)

/-! ### Lemma 3.2 (`\ref{lem2}`) and Theorem 1.2 (`\ref{M1}`) for `n ≥ 60 k^(3/2)` -/

/-- Upper bound on `|𝒮𝒟(\overline{x₀})|` via shadow exclusion at the top even slice. -/
private lemma card_avoidElem_symmDiffSet_le {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity)
    {x₀ : Fin n}
    (hx₀_le : (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k)) :
    let U := Finset.univ.erase x₀
    let 𝒢 := (avoidElem ℱ x₀).image (fun T ↦ U \ T)
    (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) ≤
      (∑ i ∈ range k, ((n - 1).choose (2 * i) : ℝ)) -
        (2 / 3 : ℝ) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
  intro U 𝒢
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have hUcard : #U = n - 1 := by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
  have hInt' : (shade (2 * k - 1) ℱ : Set (Finset (Fin n))).Intersecting :=
    intersecting_shade (2 * k - 1) hInt
  have hpart : avoidElem (symmDiffSet ℱ) x₀ =
      (range k).biUnion (fun i ↦ levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) := by
    ext D
    simp only [mem_biUnion, mem_range, mem_levelSlice, mem_avoidElem]
    constructor
    · rintro ⟨hD, hxD⟩
      obtain ⟨i, hik, hDi⟩ := card_symmDiff_of_intersecting hℱ hInt hD
      exact ⟨i, hik, ⟨hD, hxD⟩, hDi⟩
    · rintro ⟨_, _, ⟨hD, hxD⟩, _⟩
      exact ⟨hD, hxD⟩
  have hcard_sum : #(avoidElem (symmDiffSet ℱ) x₀) =
      (∑ i ∈ range (k - 1), #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i))) +
        #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)) := by
    conv_lhs => rw [hpart]
    rw [card_biUnion]
    · have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, sum_range_succ]
      rw [show 2 * (k - 1) = 2 * k - 2 by omega]
    · intro i₁ _ i₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro D h1 h2
      have c1 := (mem_levelSlice.mp h1).2
      have c2 := (mem_levelSlice.mp h2).2
      exact hne (by omega)
  have hlow : ∑ i ∈ range (k - 1), #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) ≤
      ∑ i ∈ range (k - 1), (n - 1).choose (2 * i) := by
    refine sum_le_sum fun i _ ↦ ?_
    have hsub : levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i) ⊆ U.powersetCard (2 * i) := by
      intro D hD
      rcases mem_levelSlice.mp hD with ⟨hDav, hDcard⟩
      exact mem_powersetCard.mpr
        ⟨subset_erase.mpr ⟨subset_univ D, (mem_avoidElem.mp hDav).2⟩, hDcard⟩
    exact (card_le_card hsub).trans_eq (by rw [card_powersetCard, hUcard])
  set S_av := levelSlice (symmDiffSet (avoidElem ℱ x₀)) (2 * k - 2)
  set S_in := (levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)).filter
    (fun H ↦ insert x₀ H ∈ shade (2 * k - 1) ℱ)
  have htop_sub : levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2) ⊆ S_av ∪ S_in := by
    intro D hD
    rcases mem_levelSlice.mp hD with ⟨hDav, hDcard⟩
    rcases mem_avoidElem.mp hDav with ⟨hDsd, hxD⟩
    rcases mem_symmDiffSet.mp hDsd with ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    by_cases hx1 : x₀ ∈ F₁
    · have hx2 : x₀ ∈ F₂ := by
        by_contra hx2
        exact hxD (Finset.mem_symmDiff.mpr (Or.inl ⟨hx1, hx2⟩))
      rw [mem_union]; right
      rw [mem_filter]
      refine ⟨hD, ?_⟩
      have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := card_sdiff_add_card_inter F₁ F₂
      have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := card_sdiff_add_card_inter F₂ F₁
      rw [inter_comm] at h2
      have hSDcard : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      have hF₁c := hℱ hF₁
      have hF₂c := hℱ hF₂
      have hInt1 : #(F₁ ∩ F₂) = 1 := by omega
      have hIntEq : F₁ ∩ F₂ = {x₀} := by
        obtain ⟨y, hy⟩ := card_eq_one.mp hInt1
        have hxmem : x₀ ∈ ({y} : Finset (Fin n)) := hy ▸ mem_inter.mpr ⟨hx1, hx2⟩
        have hxy : x₀ = y := mem_singleton.mp hxmem
        rw [← hxy] at hy
        exact hy
      have hUeq : F₁ ∪ F₂ = insert x₀ (symmDiff F₁ F₂) := by
        ext a
        simp only [mem_union, mem_insert, Finset.mem_symmDiff]
        constructor
        · intro ha
          by_cases hboth : a ∈ F₁ ∧ a ∈ F₂
          · left
            have : a ∈ ({x₀} : Finset (Fin n)) := hIntEq ▸ mem_inter.mpr hboth
            exact mem_singleton.mp this
          · right
            rcases ha with ha1 | ha2
            · exact Or.inl ⟨ha1, fun ha2 ↦ hboth ⟨ha1, ha2⟩⟩
            · exact Or.inr ⟨ha2, fun ha1 ↦ hboth ⟨ha1, ha2⟩⟩
        · rintro (rfl | ⟨ha1, _⟩ | ⟨ha2, _⟩)
          · exact Or.inl hx1
          · exact Or.inl ha1
          · exact Or.inr ha2
      rw [← hUeq, mem_shade]
      have := card_union_add_card_inter F₁ F₂
      exact ⟨by omega, F₁, hF₁, subset_union_left⟩
    · have hx2 : x₀ ∉ F₂ := by
        intro hx2
        exact hxD (Finset.mem_symmDiff.mpr (Or.inr ⟨hx2, hx1⟩))
      rw [mem_union]; left
      exact mem_levelSlice.mpr ⟨mem_symmDiffSet.mpr
        ⟨F₁, mem_avoidElem.mpr ⟨hF₁, hx1⟩, F₂, mem_avoidElem.mpr ⟨hF₂, hx2⟩, rfl⟩, hDcard⟩
  have hSav_le_nat : #S_av ≤ (2 * k - 1) * #(avoidElem (shade (2 * k - 1) ℱ) x₀) := by
    have hsub : S_av ⊆
        (avoidElem (shade (2 * k - 1) ℱ) x₀).biUnion (fun Q ↦ Q.powersetCard (2 * k - 2)) := by
      intro D hD
      rcases mem_levelSlice.mp hD with ⟨hDsd, hDcard⟩
      rcases mem_symmDiffSet.mp hDsd with ⟨F₁, hF₁, F₂, hF₂, rfl⟩
      rcases mem_avoidElem.mp hF₁ with ⟨hF₁', hx1⟩
      rcases mem_avoidElem.mp hF₂ with ⟨hF₂', hx2⟩
      have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := card_sdiff_add_card_inter F₁ F₂
      have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := card_sdiff_add_card_inter F₂ F₁
      rw [inter_comm] at h2
      have hSDcard : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      have hF₁c := hℱ hF₁'
      have hF₂c := hℱ hF₂'
      have hInt1 : #(F₁ ∩ F₂) = 1 := by omega
      have hUcard' : #(F₁ ∪ F₂) = 2 * k - 1 := by
        have := card_union_add_card_inter F₁ F₂; omega
      rw [mem_biUnion]
      refine ⟨F₁ ∪ F₂, mem_avoidElem.mpr
        ⟨mem_shade.mpr ⟨hUcard', F₁, hF₁', subset_union_left⟩, by simp [hx1, hx2]⟩,
        mem_powersetCard.mpr ⟨?_, hDcard⟩⟩
      intro a ha
      rw [Finset.mem_symmDiff] at ha
      exact mem_union.mpr (ha.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
    calc
      #S_av ≤ #((avoidElem (shade (2 * k - 1) ℱ) x₀).biUnion
            (fun Q ↦ Q.powersetCard (2 * k - 2))) := card_le_card hsub
      _ ≤ ∑ Q ∈ avoidElem (shade (2 * k - 1) ℱ) x₀, #(Q.powersetCard (2 * k - 2)) :=
            card_biUnion_le
      _ = ∑ _Q ∈ avoidElem (shade (2 * k - 1) ℱ) x₀, (2 * k - 1) := by
            refine sum_congr rfl fun Q hQ ↦ ?_
            rw [card_powersetCard, (mem_shade.mp (mem_avoidElem.mp hQ).1).1,
              ← Nat.choose_symm (show 2 * k - 2 ≤ 2 * k - 1 by omega),
              show 2 * k - 1 - (2 * k - 2) = 1 by omega, Nat.choose_one_right]
      _ = (2 * k - 1) * #(avoidElem (shade (2 * k - 1) ℱ) x₀) := by
            rw [sum_const, smul_eq_mul, mul_comm]
  have hcl4 := claim_cl4 hk hn (t := k - 1) le_rfl hℱ hdiv1 hx₀_le
  have hkt_pred : k + (k - 1) - 1 = 2 * k - 2 := by omega
  have hkt_eq : k + (k - 1) = 2 * k - 1 := by omega
  rw [hkt_pred, hkt_eq] at hcl4
  have hsub' : ∀ T ∈ avoidElem (shade (2 * k - 1) ℱ) x₀, T ⊆ U := fun T hT ↦
    subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
  have h𝒢'card : #((avoidElem (shade (2 * k - 1) ℱ) x₀).image (fun T ↦ U \ T)) =
      #(avoidElem (shade (2 * k - 1) ℱ) x₀) := card_image_sdiff_of_subset hsub'
  have hSav_le : (#S_av : ℝ) ≤ (1 / 3 : ℝ) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
    have h1 : (#S_av : ℝ) ≤ (2 * (k : ℝ)) * (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) := by
      have hcast : (#S_av : ℝ) ≤
          ((2 * k - 1 : ℕ) : ℝ) * (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) := by
        exact_mod_cast hSav_le_nat
      have h2k : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (#(avoidElem (shade (2 * k - 1) ℱ) x₀))]
    have hsh_pos : (0 : ℝ) < (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by exact_mod_cast hcl4.2
    have h2 : (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) ≤
        Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
      rw [← h𝒢'card]
      exact (div_le_iff₀ hsh_pos).mp hcl4.1
    have h3 : (2 * (k : ℝ)) * Real.exp (-Real.sqrt k) ≤ 1 / 3 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact two_mul_le_third_exp_sqrt hk
    calc
      (#S_av : ℝ) ≤ (2 * (k : ℝ)) * (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) := h1
      _ ≤ (2 * (k : ℝ)) * (Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((2 * (k : ℝ)) * Real.exp (-Real.sqrt k)) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
            ring
      _ ≤ (1 / 3 : ℝ) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hsh_pos.le
  have hSin_le : #S_in + #(shadowLevel (2 * k - 2) 𝒢) ≤ (n - 1).choose (2 * k - 2) := by
    have hsub1 : S_in ⊆ U.powersetCard (2 * k - 2) := by
      intro H hH
      rcases mem_levelSlice.mp (mem_filter.mp hH).1 with ⟨hHav, hHcard⟩
      exact mem_powersetCard.mpr
        ⟨subset_erase.mpr ⟨subset_univ H, (mem_avoidElem.mp hHav).2⟩, hHcard⟩
    have hsub2 : shadowLevel (2 * k - 2) 𝒢 ⊆ U.powersetCard (2 * k - 2) := by
      intro H hH
      rcases mem_shadowLevel.mp hH with ⟨hHcard, Q, hQ, hHQ⟩
      rcases mem_image.mp hQ with ⟨T, _, rfl⟩
      exact mem_powersetCard.mpr ⟨hHQ.trans sdiff_subset, hHcard⟩
    have hdisj : Disjoint S_in (shadowLevel (2 * k - 2) 𝒢) := by
      rw [Finset.disjoint_left]
      intro H hH1 hH2
      have hHshade : insert x₀ H ∈ shade (2 * k - 1) ℱ := (mem_filter.mp hH1).2
      have h𝒢sz : (𝒢 : Set (Finset (Fin n))).Sized (n - 1 - k) := by
        have hsub0 : ∀ T ∈ avoidElem ℱ x₀, T ⊆ U := fun T hT ↦
          subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
        have hsz : (avoidElem ℱ x₀ : Set (Finset (Fin n))).Sized k :=
          fun T hT ↦ hℱ (mem_avoidElem.mp (mem_coe.mp hT)).1
        have h1 := sized_image_sdiff hsub0 hsz
        rwa [hUcard] at h1
      have hshad0 : shadowLevel (n - 2 * k) 𝒢 =
          (avoidElem (shade (2 * k - 1) ℱ) x₀).image (fun T ↦ U \ T) := by
        have h := shadowLevel_compl_shade_eq (t := 0) (by omega) (by omega) (by omega) hℱ x₀
        have hshade0 : shade k ℱ = ℱ := by
          simpa using shade_eq_upShadow_iterate (q := k) le_rfl hℱ
        simpa [hshade0] using h
      have hH2' : H ∈ shadowLevel (2 * k - 2)
          ((avoidElem (shade (2 * k - 1) ℱ) x₀).image (fun T ↦ U \ T)) := by
        rwa [← hshad0, shadowLevel_shadowLevel_eq (by omega) (by omega) h𝒢sz]
      rcases mem_shadowLevel.mp hH2' with ⟨_, Q, hQ, hHQ⟩
      rcases mem_image.mp hQ with ⟨F', hF', rfl⟩
      rcases mem_avoidElem.mp hF' with ⟨hF'shade, hxF'⟩
      refine hInt' hHshade hF'shade ?_
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases mem_insert.mp hz1 with rfl | hzH
      · exact hxF' hz2
      · exact (mem_sdiff.mp (hHQ hzH)).2 hz2
    calc
      #S_in + #(shadowLevel (2 * k - 2) 𝒢)
          = #(S_in ∪ shadowLevel (2 * k - 2) 𝒢) := (card_union_of_disjoint hdisj).symm
      _ ≤ #(U.powersetCard (2 * k - 2)) := card_le_card (union_subset hsub1 hsub2)
      _ = (n - 1).choose (2 * k - 2) := by rw [card_powersetCard, hUcard]
  have htop_card : #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)) ≤ #S_av + #S_in :=
    (card_le_card htop_sub).trans (card_union_le S_av S_in)
  have hRHS_split : ∑ i ∈ range k, ((n - 1).choose (2 * i) : ℝ) =
      (∑ i ∈ range (k - 1), ((n - 1).choose (2 * i) : ℝ)) + ((n - 1).choose (2 * k - 2) : ℝ) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, sum_range_succ]
    rw [show 2 * (k - 1) = 2 * k - 2 by omega]
  have hcard_R : (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) =
      (∑ i ∈ range (k - 1), (#(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) : ℝ)) +
        (#(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)) : ℝ) := by
    exact_mod_cast hcard_sum
  have hlow_R : ∑ i ∈ range (k - 1), (#(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) : ℝ) ≤
      ∑ i ∈ range (k - 1), ((n - 1).choose (2 * i) : ℝ) := by exact_mod_cast hlow
  have htop_R : (#(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)) : ℝ) ≤
      (#S_av : ℝ) + (#S_in : ℝ) := by exact_mod_cast htop_card
  have hSin_R : (#S_in : ℝ) + (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) ≤
      ((n - 1).choose (2 * k - 2) : ℝ) := by exact_mod_cast hSin_le
  linarith

/-- Upper bound on `|𝒮𝒟(x₀)|` via the shadow-ratio bounds on complement shades. -/
private lemma card_linkElem_symmDiffSet_lt {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity)
    {x₀ : Fin n}
    (hx₀_le : (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k)) :
    let U := Finset.univ.erase x₀
    let 𝒢 := (avoidElem ℱ x₀).image (fun T ↦ U \ T)
    (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) <
      (1 / 6 : ℝ) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
  intro U 𝒢
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have hs_ge : (7 : ℝ) ≤ Real.sqrt k := sqrt_ge_seven_lem2 hk
  have hs_pos : (0 : ℝ) < Real.sqrt k := by linarith
  have hpart : linkElem (symmDiffSet ℱ) x₀ =
      (range (k - 1)).biUnion (fun i ↦ levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) := by
    ext D
    simp only [mem_biUnion, mem_range, mem_levelSlice, mem_linkElem]
    constructor
    · rintro ⟨hxD, hDsd⟩
      rcases mem_symmDiffSet.mp hDsd with ⟨F₁, hF₁, F₂, hF₂, hEq⟩
      have hne : (F₁ ∩ F₂).Nonempty := Finset.not_disjoint_iff.mp (hInt hF₁ hF₂) |>.elim
        fun y ⟨hy1, hy2⟩ ↦ ⟨y, mem_inter.mpr ⟨hy1, hy2⟩⟩
      have hIntPos : 1 ≤ #(F₁ ∩ F₂) := card_pos.mpr hne
      have hxSD : x₀ ∈ symmDiff F₁ F₂ := hEq ▸ mem_insert_self x₀ D
      have hIntLe : #(F₁ ∩ F₂) ≤ k - 1 := by
        rcases Finset.mem_symmDiff.mp hxSD with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
        · have hsub : F₁ ∩ F₂ ⊆ F₁.erase x₀ :=
            subset_erase.mpr ⟨inter_subset_left, fun h ↦ hx2 (mem_inter.mp h).2⟩
          have h1 := card_le_card hsub
          rw [card_erase_of_mem hx1, hℱ hF₁] at h1; exact h1
        · have hsub : F₁ ∩ F₂ ⊆ F₂.erase x₀ :=
            subset_erase.mpr ⟨inter_subset_right, fun h ↦ hx1 (mem_inter.mp h).1⟩
          have h1 := card_le_card hsub
          rw [card_erase_of_mem hx2, hℱ hF₂] at h1; exact h1
      have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := card_sdiff_add_card_inter F₁ F₂
      have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := card_sdiff_add_card_inter F₂ F₁
      rw [inter_comm] at h2
      have hSDcard : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      have hF₁c := hℱ hF₁
      have hF₂c := hℱ hF₂
      have hDcard : #D + 1 = #(symmDiff F₁ F₂) := by
        rw [hEq, card_insert_of_notMem hxD]
      refine ⟨k - #(F₁ ∩ F₂) - 1, by omega, ⟨hxD, hDsd⟩, by omega⟩
    · rintro ⟨_, _, ⟨hxD, hDsd⟩, _⟩
      exact ⟨hxD, hDsd⟩
  have hcard_sum : #(linkElem (symmDiffSet ℱ) x₀) =
      ∑ i ∈ range (k - 1), #(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) := by
    conv_lhs => rw [hpart]
    rw [card_biUnion]
    intro i₁ _ i₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro D h1 h2
    have c1 := (mem_levelSlice.mp h1).2
    have c2 := (mem_levelSlice.mp h2).2
    exact hne (by omega)
  have hslice_le : ∀ i ∈ range (k - 1),
      #(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) ≤
        (k + i).choose (k - i - 1) *
          #((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) := by
    intro i hi
    have hik : i < k - 1 := mem_range.mp hi
    have hsub_u : ∀ T ∈ avoidElem (shade (k + i) ℱ) x₀, T ⊆ U := fun T hT ↦
      subset_erase.mpr ⟨subset_univ T, (mem_avoidElem.mp hT).2⟩
    rw [card_image_sdiff_of_subset hsub_u]
    have hsub : levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1) ⊆
        (avoidElem (shade (k + i) ℱ) x₀).biUnion (fun Q ↦ Q.powersetCard (2 * i + 1)) := by
      intro D hD
      rcases mem_levelSlice.mp hD with ⟨hDlink, hDcard⟩
      rcases mem_linkElem.mp hDlink with ⟨hxD, hDsd⟩
      rcases mem_symmDiffSet.mp hDsd with ⟨F₁, hF₁, F₂, hF₂, hEq⟩
      have hxSD : x₀ ∈ symmDiff F₁ F₂ := hEq ▸ mem_insert_self x₀ D
      have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := card_sdiff_add_card_inter F₁ F₂
      have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := card_sdiff_add_card_inter F₂ F₁
      rw [inter_comm] at h2
      have hSDcard : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
      have hF₁c := hℱ hF₁
      have hF₂c := hℱ hF₂
      have hDcard' : #D + 1 = #(symmDiff F₁ F₂) := by rw [hEq, card_insert_of_notMem hxD]
      have hUcard' : #(F₁ ∪ F₂) = k + i + 1 := by
        have := card_union_add_card_inter F₁ F₂; omega
      have hxU : x₀ ∈ F₁ ∪ F₂ := by
        rcases Finset.mem_symmDiff.mp hxSD with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · exact mem_union_left F₂ hx1
        · exact mem_union_right F₁ hx2
      set Q := (F₁ ∪ F₂).erase x₀
      have hQcard : #Q = k + i := by rw [card_erase_of_mem hxU, hUcard']; omega
      have hQshade : Q ∈ avoidElem (shade (k + i) ℱ) x₀ := by
        rw [mem_avoidElem, mem_shade]
        refine ⟨⟨hQcard, ?_⟩, notMem_erase x₀ _⟩
        rcases Finset.mem_symmDiff.mp hxSD with ⟨_, hx2⟩ | ⟨_, hx1⟩
        · exact ⟨F₂, hF₂, subset_erase.mpr ⟨subset_union_right, hx2⟩⟩
        · exact ⟨F₁, hF₁, subset_erase.mpr ⟨subset_union_left, hx1⟩⟩
      rw [mem_biUnion]
      refine ⟨Q, hQshade, mem_powersetCard.mpr ⟨?_, hDcard⟩⟩
      intro a haD
      have haSD : a ∈ symmDiff F₁ F₂ := hEq ▸ mem_insert_of_mem haD
      have hax : a ≠ x₀ := fun h ↦ hxD (h ▸ haD)
      refine mem_erase.mpr ⟨hax, ?_⟩
      rcases Finset.mem_symmDiff.mp haSD with ⟨h, _⟩ | ⟨h, _⟩
      · exact mem_union_left F₂ h
      · exact mem_union_right F₁ h
    calc
      #(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1))
          ≤ #((avoidElem (shade (k + i) ℱ) x₀).biUnion (fun Q ↦ Q.powersetCard (2 * i + 1))) :=
            card_le_card hsub
      _ ≤ ∑ Q ∈ avoidElem (shade (k + i) ℱ) x₀, #(Q.powersetCard (2 * i + 1)) := card_biUnion_le
      _ = ∑ _Q ∈ avoidElem (shade (k + i) ℱ) x₀, (k + i).choose (k - i - 1) := by
            refine sum_congr rfl fun Q hQ ↦ ?_
            rw [card_powersetCard, (mem_shade.mp (mem_avoidElem.mp hQ).1).1]
            have hsym := Nat.choose_symm (show 2 * i + 1 ≤ k + i by omega)
            rw [show k + i - (2 * i + 1) = k - i - 1 by omega] at hsym
            exact hsym.symm
      _ = (k + i).choose (k - i - 1) * #(avoidElem (shade (k + i) ℱ) x₀) := by
            rw [sum_const, smul_eq_mul, mul_comm]
  have hcl6 := (claim_cl6 hk hn hℱ x₀).2
  have hsh_pos : (0 : ℝ) < (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
    have h := (claim_cl4 hk hn (t := k - 1) le_rfl hℱ hdiv1 hx₀_le).2
    rw [show k + (k - 1) - 1 = 2 * k - 2 by omega] at h
    exact_mod_cast h
  have hterm : ∀ i ∈ range (k - 1),
      (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) : ℝ) ≤
        Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) *
          (((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1)) := by
    intro i hi
    have hik : i < k - 1 := mem_range.mp hi
    have h1 : (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) : ℝ) ≤
        ((k + i).choose (k - i - 1) : ℝ) *
          (#((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) : ℝ) := by
      exact_mod_cast hslice_le i hi
    have hch : ((k + i).choose (k - i - 1) : ℝ) ≤ ((2 * k).choose (k - i - 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k - i - 1) (by omega)
    have hcl4i := claim_cl4 hk hn (t := i) (by omega) hℱ hdiv1 hx₀_le
    have hsh_i_pos : (0 : ℝ) < (#(shadowLevel (k + i - 1) 𝒢) : ℝ) := by exact_mod_cast hcl4i.2
    have h2 : (#((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) : ℝ) ≤
        Real.exp (-Real.sqrt k) * (#(shadowLevel (k + i - 1) 𝒢) : ℝ) :=
      (div_le_iff₀ hsh_i_pos).mp hcl4i.1
    have h3 : (#(shadowLevel (k + i - 1) 𝒢) : ℝ) ≤
        (1 / (4 * Real.sqrt k)) ^ (k - i - 1) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) :=
      hcl6 i (by omega)
    have h23 : (#((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) : ℝ) ≤
        Real.exp (-Real.sqrt k) *
          ((1 / (4 * Real.sqrt k)) ^ (k - i - 1) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    calc
      (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) : ℝ)
          ≤ ((k + i).choose (k - i - 1) : ℝ) *
              (#((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) : ℝ) := h1
      _ ≤ ((2 * k).choose (k - i - 1) : ℝ) *
            (#((avoidElem (shade (k + i) ℱ) x₀).image (fun T ↦ U \ T)) : ℝ) :=
          mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)
      _ ≤ ((2 * k).choose (k - i - 1) : ℝ) *
            (Real.exp (-Real.sqrt k) *
              ((1 / (4 * Real.sqrt k)) ^ (k - i - 1) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ))) :=
          mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg _)
      _ = Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) *
            (((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1)) := by
          ring
  have hsum_bin :
      ∑ i ∈ range (k - 1),
        ((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1) ≤
      Real.exp (Real.sqrt k / 2) := by
    have hreindex :
        ∑ i ∈ range (k - 1),
          ((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1) =
        ∑ j ∈ Icc 1 (k - 1),
          ((2 * k).choose j : ℝ) * (1 / (4 * Real.sqrt k)) ^ j := by
      refine Finset.sum_nbij' (fun i ↦ k - i - 1) (fun j ↦ k - j - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro i hi; rw [mem_range] at hi; omega
      · intro j hj; rw [mem_Icc] at hj; omega
      · intro _ _; rfl
    rw [hreindex]
    have hsub_sum : ∑ j ∈ Icc 1 (k - 1), ((2 * k).choose j : ℝ) * (1 / (4 * Real.sqrt k)) ^ j ≤
        ∑ j ∈ range (2 * k + 1), ((2 * k).choose j : ℝ) * (1 / (4 * Real.sqrt k)) ^ j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    have hbinom :
        ∑ j ∈ range (2 * k + 1), ((2 * k).choose j : ℝ) * (1 / (4 * Real.sqrt k)) ^ j =
        (1 + 1 / (4 * Real.sqrt k)) ^ (2 * k) := by
      rw [add_comm (1 : ℝ), add_pow]
      refine sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
    have hexp_step : (1 + 1 / (4 * Real.sqrt k)) ^ (2 * k) ≤ Real.exp (Real.sqrt k / 2) := by
      calc
        (1 + 1 / (4 * Real.sqrt k)) ^ (2 * k)
            ≤ (Real.exp (1 / (4 * Real.sqrt k))) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (4 * Real.sqrt k))]) (2 * k)
        _ = Real.exp (((2 * k : ℕ) : ℝ) * (1 / (4 * Real.sqrt k))) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp (Real.sqrt k / 2) := by
              congr 1
              have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) :=
                Real.mul_self_sqrt (Nat.cast_nonneg k)
              push_cast
              field_simp [hs_pos.ne']
              nlinarith [hsq]
    exact hsub_sum.trans (hbinom.trans_le hexp_step)
  have hcast_sum : (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) =
      ∑ i ∈ range (k - 1), (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) : ℝ) := by
    exact_mod_cast hcard_sum
  have hexp_comb : Real.exp (-Real.sqrt k) * Real.exp (Real.sqrt k / 2) =
      1 / Real.exp (Real.sqrt k / 2) := by
    rw [← Real.exp_add, show -Real.sqrt k + Real.sqrt k / 2 = -(Real.sqrt k / 2) by ring,
      Real.exp_neg, one_div]
  calc
    (#(linkElem (symmDiffSet ℱ) x₀) : ℝ)
        = ∑ i ∈ range (k - 1),
            (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * i + 1)) : ℝ) := hcast_sum
    _ ≤ ∑ i ∈ range (k - 1),
          Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) *
            (((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1)) :=
          sum_le_sum hterm
    _ = Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) *
          ∑ i ∈ range (k - 1),
            ((2 * k).choose (k - i - 1) : ℝ) * (1 / (4 * Real.sqrt k)) ^ (k - i - 1) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-Real.sqrt k) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) *
          Real.exp (Real.sqrt k / 2) :=
          mul_le_mul_of_nonneg_left hsum_bin (mul_nonneg (Real.exp_pos _).le hsh_pos.le)
    _ = (1 / Real.exp (Real.sqrt k / 2)) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) := by
          rw [mul_right_comm, hexp_comb]
    _ < (1 / 6 : ℝ) * (#(shadowLevel (2 * k - 2) 𝒢) : ℝ) :=
          mul_lt_mul_of_pos_right (inv_exp_half_sqrt_lt_sixth hk) hsh_pos

/-- Large-range strict upper bound under small positive shade diversity: if `n ≥ 60 k √k`,
`k ≥ 50`, `ℱ ⊆ ([n] choose k)` is intersecting, and
`1 ≤ γ(∇^(2k-1) ℱ) ≤ Ring.choose (n - √k) (n - 2k)`, then `|𝒮𝒟(ℱ)| < ∑_{l=0}^{k-1} C(n - 1, 2l)`. -/
theorem lemma_lem2 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity)
    (hdiv2 : ((shade (2 * k - 1) ℱ).diversity : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k)) :
    #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := Finset.exists_card_filter_notMem_eq_diversity (shade (2 * k - 1) ℱ)
  have hx₀_le : (#(avoidElem (shade (2 * k - 1) ℱ) x₀) : ℝ) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k) := by
    rw [avoidElem_def, hx₀]
    exact hdiv2
  have hav := card_avoidElem_symmDiffSet_le hk hn hℱ hInt hdiv1 hx₀_le
  have hlk := card_linkElem_symmDiffSet_lt hk hn hℱ hInt hdiv1 hx₀_le
  have hpart : (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) + (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) =
      (#(symmDiffSet ℱ) : ℝ) := by
    exact_mod_cast card_linkElem_add_card_avoidElem (symmDiffSet ℱ) x₀
  have hsh_nn : (0 : ℝ) ≤ (#(shadowLevel (2 * k - 2)
      ((avoidElem ℱ x₀).image (fun T ↦ Finset.univ.erase x₀ \ T))) : ℝ) := Nat.cast_nonneg _
  have hltR : (#(symmDiffSet ℱ) : ℝ) < ∑ l ∈ range k, ((n - 1).choose (2 * l) : ℝ) := by
    linarith
  have hltR' : (#(symmDiffSet ℱ) : ℝ) < ((∑ l ∈ range k, (n - 1).choose (2 * l) : ℕ) : ℝ) := by
    simpa [Nat.cast_sum] using hltR
  exact_mod_cast hltR'

/-- Strict upper bound `|𝒮𝒟(ℱ)| < ∑_{l=0}^{k-1} C(n - 1, 2l)` for non-star intersecting
families in the large range `n ≥ 60 k √k`, `k ≥ 50`. -/
theorem card_symmDiffSet_lt_of_diversity_pos_large {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting) (hdiv : 1 ≤ ℱ.diversity) :
    #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have hsqrt_le_k : Real.sqrt k ≤ (k : ℝ) := sqrt_le_self_lem2 hk
  by_contra hge
  push Not at hge
  have hlem1 := lemma_lem1 hk hn hℱ hInt hge
  have hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity := by
    have h1 := diversity_shade_ge_of_diversity_pos (q := 2 * k - 1) (by omega) hℱ hdiv
    rw [Fintype.card_fin] at h1
    have hpos : 0 < (n - k - 1).choose (2 * k - 1 - k) := Nat.choose_pos (by omega)
    omega
  have hmono : Ring.choose ((n : ℝ) - Real.sqrt k - 1) (n - 2 * k) ≤
      Ring.choose ((n : ℝ) - Real.sqrt k) (n - 2 * k) := by
    have hmem1 : (n : ℝ) - Real.sqrt k - 1 ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := by
      rw [Set.mem_Ici]
      have hNat : n - 2 * k - 1 + k + 1 ≤ n := by omega
      have hR : ((n - 2 * k - 1 : ℕ) : ℝ) + (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hNat
      linarith
    have hmem2 : (n : ℝ) - Real.sqrt k ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) :=
      Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hmem1) (by linarith))
    exact (Ring.strictMonoOn_choose_real (show 1 ≤ n - 2 * k by omega)).monotoneOn
      hmem1 hmem2 (by linarith)
  have hlt := lemma_lem2 hk hn hℱ hInt hdiv1 (hlem1.trans hmono)
  omega

/-- Symmetric-difference upper bound and equality characterization in the large range
`n ≥ 60 k √k`, `k ≥ 50`: every intersecting `k`-uniform family `ℱ ⊆ ([n] choose k)` satisfies
`|𝒮𝒟(ℱ)| ≤ ∑_{l=0}^{k-1} C(n - 1, 2l)`, with equality if and only if `ℱ` is contained in a full
star `𝒮_x` with the same symmetric-difference cardinality. -/
theorem theorem_M1_large {n k : ℕ} (hk : 50 ≤ k)
    (hn : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting) :
    #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l) ∧
      (#(symmDiffSet ℱ) = ∑ l ∈ range k, (n - 1).choose (2 * l) ↔
        ∃ x : Fin n, ℱ ⊆ fullStar k x ∧
          #(symmDiffSet ℱ) = #(symmDiffSet (fullStar k x))) := by
  have hn420 : 420 * k ≤ n := nat_ge_420_mul_lem2 hk hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hle : #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l) := by
    by_cases hdiv : ℱ.diversity = 0
    · have hstar := Finset.isStarFamily_of_diversity_eq_zero hdiv
      simpa [Fintype.card_fin] using
        card_symmDiffSet_le_of_isStarFamily (by omega) (by rw [Fintype.card_fin]; omega) hℱ hstar
    · exact (card_symmDiffSet_lt_of_diversity_pos_large hk hn hℱ hInt (Nat.pos_of_ne_zero hdiv)).le
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hdiv : ℱ.diversity = 0 := by
      by_contra hne
      have hlt := card_symmDiffSet_lt_of_diversity_pos_large hk hn hℱ hInt (Nat.pos_of_ne_zero hne)
      omega
    obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp (Finset.isStarFamily_of_diversity_eq_zero hdiv)
    refine ⟨x, fun F hF ↦ mem_fullStar.mpr ⟨hℱ hF, hx hF⟩, ?_⟩
    rw [heq]
    simpa [Fintype.card_fin] using
      (card_symmDiffSet_fullStar (α := Fin n) (by omega) (by rw [Fintype.card_fin]; omega) x).symm
  · rintro ⟨x, _, heq⟩
    rw [heq]
    simpa [Fintype.card_fin] using
      card_symmDiffSet_fullStar (α := Fin n) (by omega) (by rw [Fintype.card_fin]; omega) x

end

end Papers.arxiv_2606_20043
