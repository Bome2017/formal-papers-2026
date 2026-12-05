module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zicheng Han, Xiande Zhang, and Yuhao Zhao,
   "Supersaturation for Eventown via Generator Switching", arXiv:2608.16321 (v1),
   https://arxiv.org/abs/2608.16321v1. Original paper copyright (c) 2026 Zicheng Han, Xiande Zhang,
   and Yuhao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2608_16321.Generators

import PaperLib.Combinatorics.SetFamily.EventownFourier
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Switching–Fourier Estimate and Remainder Bounds

This module establishes the switching–Fourier cross-edge estimate and its large-remainder and
small-remainder consequences for eventown supersaturation:

1. **Switching–Fourier estimate**: for a finite family `ℛ` in `evenVecSubspace n` and a maximum
   eventown subfamily `ℰ` of `ℛ` with remainder `𝒴 = ℛ \ ℰ`, embedding `ℰ` into a generator `W`,
   partitioning `𝒴` by nonzero coset functionals on `W`, applying one-dimensional hyperplane
   generator switching on affine halves (`m_Γ ≤ 2 b_Γ`), and combining unnormalized Walsh–Fourier
   Parseval on `W` with Cauchy–Schwarz yields the quadratic cross-edge bound
   `((#ℰ) * (#𝒴) - 2 * e(ℰ, 𝒴)) ^ 2 ≤ 2 ^ (n / 2 + 1) * (#ℰ) * e(ℰ, 𝒴)` and, when `ℛ` is nonempty,
   the explicit remainder bound `#𝒴 ≤ 2 e(ℰ, 𝒴) / #ℰ + √(2 ^ (n / 2 + 1) e(ℰ, 𝒴) / #ℰ)`.
2. **Large-remainder corollaries**: quantitative cross-edge lower bounds forcing
   `e(ℰ, 𝒴) > 2 ^ (⌊n / 2⌋ - 4) #ℰ` whenever `#𝒴 > 2 ^ (⌊n / 2⌋ - 1)` and
   `e(ℰ, 𝒴) > (3 / 32) 2 ^ ⌊n / 2⌋ #ℰ` whenever `#𝒴 > (5 / 8) 2 ^ ⌊n / 2⌋`.
3. **Small-remainder bound**: when `#ℱ = 2 ^ ⌊n / 2⌋ + s` and `#(ℱ \ ℰ) ≤ 2 ^ (⌊n / 2⌋ - 1)`,
   half-neighbor regularity outside a generator containing `ℰ` forces `e(ℱ) ≥ s 2 ^ (⌊n / 2⌋ - 1)`.

## Main declarations

* `Papers.arxiv_2608_16321.switching_fourier_sq_le`,
  `Papers.arxiv_2608_16321.switching_fourier_sq_le_real`,
  `Papers.arxiv_2608_16321.remainder_card_le`: the switching–Fourier quadratic inequality and
  remainder upper bound.
* `Papers.arxiv_2608_16321.oddVecCrossEdges_gt_of_half_lt`,
  `Papers.arxiv_2608_16321.oddVecCrossEdges_gt_of_five_eighths_lt`: large-remainder cross-edge
  lower bounds at thresholds `2 ^ (⌊n / 2⌋ - 1)` and `(5 / 8) 2 ^ ⌊n / 2⌋`.
* `Papers.arxiv_2608_16321.small_remainder_oddVecEdges_ge_real`,
  `Papers.arxiv_2608_16321.small_remainder_oddVecEdges_ge`: small-remainder supersaturation
  bound `s 2 ^ (⌊n / 2⌋ - 1) ≤ e(ℱ)`.

## Source correspondence

Corresponds to `eventown.tex` (`arXiv:2608.16321v1`), Section
`\label{sec:switching}` ("The switching–Fourier estimate"):
* `\label{lem:switching-fourier}`:
  `switching_fourier_sq_le`, `switching_fourier_sq_le_real`, `remainder_card_le`.
* `\label{cor:large-remainder}`: `oddVecCrossEdges_gt_of_half_lt`,
  `oddVecCrossEdges_gt_of_five_eighths_lt`.
* `\label{lem:small-remainder}`: `small_remainder_oddVecEdges_ge_real`,
  `small_remainder_oddVecEdges_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16321

open Finset
open scoped PaperLib.Module.Dual

/-! ### Part 1: Switching–Fourier estimate -/

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod_two_eq_one_iff_ne_zero {a : ZMod 2} : a = 1 ↔ a ≠ 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private def cosetFunctional {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) : Module.Dual (ZMod 2) W :=
  (stdBilin n x).comp W.subtype

@[simp]
private lemma cosetFunctional_apply {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) (w : W) :
    cosetFunctional W x w = x ⬝ᵥ (w : Fin n → ZMod 2) :=
  rfl

private lemma cosetFunctional_sub {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x y : Fin n → ZMod 2) :
    cosetFunctional W (x - y) = cosetFunctional W x - cosetFunctional W y := by
  ext w
  simp [sub_dotProduct]

private lemma cosetFunctional_eq_zero_iff_mem {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsGenerator n W)
    {x : Fin n → ZMod 2} (hxV : x ∈ evenVecSubspace n) :
    cosetFunctional W x = 0 ↔ x ∈ W := by
  have horth : (∀ w : W, x ⬝ᵥ (w : Fin n → ZMod 2) = 0) ↔ x ∈ (stdBilin n).orthogonal W := by
    rw [mem_orthogonal_stdBilin_iff]
    exact ⟨fun h w hw ↦ by rw [dotProduct_comm]; exact h ⟨w, hw⟩,
      fun h w ↦ by rw [dotProduct_comm]; exact h w.1 w.2⟩
  rw [LinearMap.ext_iff]
  simp only [cosetFunctional_apply, LinearMap.zero_apply, horth]
  refine ⟨fun hx_orth ↦ ?_, fun hxW ↦ ?_⟩
  · have hmem : x ∈ (stdBilin n).orthogonal W ⊓ evenVecSubspace n :=
      Submodule.mem_inf.mpr ⟨hx_orth, hxV⟩
    rwa [hW.orthogonal_inf_evenVecSubspace] at hmem
  · rw [← hW.orthogonal_inf_evenVecSubspace] at hxW
    exact (Submodule.mem_inf.mp hxW).1

private lemma finrank_ker_dual_ne_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] {φ : Module.Dual (ZMod 2) W} (hφ : φ ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker φ) + 1 = Module.finrank (ZMod 2) W := by
  have hne : ∃ w₀ : W, φ w₀ ≠ 0 := by
    by_contra! hall
    exact hφ (LinearMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀1 : φ w₀ = 1 := zmod_two_eq_one_iff_ne_zero.mpr hw₀
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨c • w₀, ?_⟩
    rw [map_smul, hw₀1, smul_eq_mul, mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, add_comm] at hrn
  exact hrn

/-- **Switching–Fourier Estimate (quadratic integer form)**: for any finite family `ℛ` contained in
`evenVecSubspace n` and any maximum eventown subfamily `ℰ` of `ℛ` with remainder `𝒴 = ℛ \ ℰ`, one
has `((#ℰ) * (#𝒴) - 2 * e(ℰ, 𝒴)) ^ 2 ≤ 2 ^ (n / 2 + 1) * (#ℰ) * e(ℰ, 𝒴)` in `ℤ`. -/
theorem switching_fourier_sq_le {n : ℕ} {ℛ ℰ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) :
    ((#ℰ : ℤ) * (#(ℛ \ ℰ) : ℤ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℤ)) ^ 2 ≤
      2 ^ (n / 2 + 1) * (#ℰ : ℤ) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℤ) := by
  classical
  obtain ⟨W, hW, hℰW⟩ := hℰ.isVecEventown.exists_isGenerator_subset
  let 𝒴 : Finset (Fin n → ZMod 2) := ℛ \ ℰ
  have hRW : ℛ ∩ subspaceFinset W = ℰ := hℰ.inter_subspaceFinset_eq hW hℰW
  have hYW : ℛ \ subspaceFinset W = 𝒴 := hℰ.sdiff_subspaceFinset_eq hW hℰW
  have hmaxW : ∀ W', IsGenerator n W' → #(ℛ ∩ subspaceFinset W') ≤ #ℰ := fun W' hW' ↦ by
    simpa [hRW] using hℰ.card_inter_subspaceFinset_le hW hℰW hW'
  have hYV : ∀ y ∈ 𝒴, y ∈ evenVecSubspace n := fun y hy ↦ hℛ y (mem_sdiff.mp hy).1
  have hY_notW : ∀ y ∈ 𝒴, y ∉ W := fun y hy hw ↦ by
    rw [← hYW, mem_sdiff, mem_subspaceFinset] at hy
    exact hy.2 hw
  -- Lift `ℰ` into `W` via subtype coercion.
  let EW : Finset W := univ.filter fun w : W ↦ (w : Fin n → ZMod 2) ∈ ℰ
  have hEW_map : EW.map ⟨Subtype.val, Subtype.val_injective⟩ = ℰ := by
    ext x
    simp only [EW, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
      Subtype.exists]
    exact ⟨fun ⟨_, _, haE, heq⟩ ↦ heq ▸ haE, fun hx ↦ ⟨x, hℰW hx, hx, rfl⟩⟩
  have hcard_EW : #EW = #ℰ := by rw [← hEW_map, card_map]
  -- Index cosets outside `W` by nonzero functionals `φ ∈ Dual W \ {0}`.
  let Φ : Finset (Module.Dual (ZMod 2) W) := univ.erase 0
  let Yf : Module.Dual (ZMod 2) W → Finset (Fin n → ZMod 2) :=
    fun φ ↦ {y ∈ 𝒴 | cosetFunctional W y = φ}
  let m : Module.Dual (ZMod 2) W → ℕ := fun φ ↦ #(Yf φ)
  let b : Module.Dual (ZMod 2) W → ℕ := fun φ ↦ #{w ∈ EW | φ w = 1}
  have hmaps_Φ : ∀ y ∈ 𝒴, cosetFunctional W y ∈ Φ := by
    intro y hy
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rw [Ne, cosetFunctional_eq_zero_iff_mem hW (hYV y hy)]
    exact hY_notW y hy
  have hsum_m : ∑ φ ∈ Φ, m φ = #𝒴 :=
    (card_eq_sum_card_fiberwise hmaps_Φ).symm
  -- Coset degree decomposition: `e(ℰ, 𝒴) = ∑ φ ∈ Φ, m φ * b φ`.
  have hdeg_y : ∀ y ∈ 𝒴, #{x ∈ ℰ | x ⬝ᵥ y = 1} = b (cosetFunctional W y) := by
    intro y _
    dsimp only [b]
    rw [← hEW_map, filter_map, card_map]
    congr 1
    ext w
    simp only [mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk]
    rw [cosetFunctional_apply, dotProduct_comm]
  have hsum_mb : oddVecCrossEdges ℰ 𝒴 = ∑ φ ∈ Φ, m φ * b φ := by
    rw [oddVecCrossEdges_eq_sum_right disjoint_sdiff_self_right, sum_congr rfl hdeg_y,
      ← sum_fiberwise_of_maps_to hmaps_Φ]
    refine sum_congr rfl fun φ _ ↦ ?_
    have hconst : ∀ y ∈ Yf φ, b (cosetFunctional W y) = b φ :=
      fun y hy ↦ congrArg b (mem_filter.mp hy).2
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  -- Switching bound on affine halves: `m φ ≤ 2 * b φ` for every `φ ∈ Φ`.
  have hswitch : ∀ φ ∈ Φ, m φ ≤ 2 * b φ := by
    intro φ hφ
    have hφ_ne : φ ≠ 0 := (mem_erase.mp hφ).1
    rcases (Yf φ).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [m, hemp]
    · let K : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker φ).map W.subtype
      have hKW : K ≤ W := Submodule.map_subtype_le W (LinearMap.ker φ)
      have hmem_K_coe : ∀ w : W, (w : Fin n → ZMod 2) ∈ K ↔ φ w = 0 := by
        intro w
        simp only [K, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
        refine ⟨fun ⟨u, huW, hu0, hueq⟩ ↦ ?_, fun hw0 ↦ ⟨w.1, w.2, hw0, rfl⟩⟩
        have hweq : (⟨u, huW⟩ : W) = w := Subtype.ext hueq
        rwa [← hweq]
      have hK_finrank : Module.finrank (ZMod 2) K + 1 = n / 2 := by
        rw [Submodule.finrank_map_subtype_eq, finrank_ker_dual_ne_zero hφ_ne, hW.finrank_eq]
      -- Core generator-switching bound on any `K`-coherent subset `H ⊆ Yf φ`.
      have hhalf_le : ∀ H : Finset (Fin n → ZMod 2), H ⊆ Yf φ →
          (∀ z ∈ H, ∀ z' ∈ H, z' - z ∈ K) → #H ≤ b φ := by
        intro H hHsub hHdiff
        rcases H.eq_empty_or_nonempty with rfl | ⟨z, hzH⟩
        · exact Nat.zero_le _
        · have hzYf : z ∈ Yf φ := hHsub hzH
          have hzY : z ∈ 𝒴 := (mem_filter.mp hzYf).1
          have hzφ : cosetFunctional W z = φ := (mem_filter.mp hzYf).2
          have hzV : z ∈ evenVecSubspace n := hYV z hzY
          have hz_notW : z ∉ W := hY_notW z hzY
          have hz_notK : z ∉ K := fun hzK ↦ hz_notW (hKW hzK)
          have hz_ne0 : z ≠ 0 := fun h0 ↦ hz_notK (h0 ▸ K.zero_mem)
          let L : Submodule (ZMod 2) (Fin n → ZMod 2) := K ⊔ Submodule.span (ZMod 2) {z}
          have hK_iso : IsTotallyIsotropicInEven n K := hW.isTotallyIsotropicInEven.mono hKW
          have hz_orthK : ∀ u ∈ K, z ⬝ᵥ u = 0 := by
            intro u hu
            rcases Submodule.mem_map.mp hu with ⟨w, hw_ker, rfl⟩
            change cosetFunctional W z w = 0
            rw [hzφ]
            exact LinearMap.mem_ker.mp hw_ker
          have hL_iso : IsTotallyIsotropicInEven n L := hK_iso.sup_span_singleton hzV hz_orthK
          have hdisj_Kz : Disjoint K (Submodule.span (ZMod 2) {z}) := by
            rw [Submodule.disjoint_def]
            intro u huK huz
            rcases Submodule.mem_span_singleton.mp huz with ⟨c, rfl⟩
            rcases zmod_two_eq_zero_or_one c with rfl | rfl
            · simp
            · exact False.elim (hz_notK (by simpa using huK))
          have hL_finrank : Module.finrank (ZMod 2) L = n / 2 := by
            have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod 2) {z})
            rw [disjoint_iff.mp hdisj_Kz, finrank_bot, add_zero, finrank_span_singleton hz_ne0,
              hK_finrank] at hgrass
            exact hgrass
          have hL_gen : IsGenerator n L := (isGenerator_iff_finrank_eq L).mpr ⟨hL_iso, hL_finrank⟩
          have hEK_sub : ℰ ∩ subspaceFinset K ⊆ ℛ ∩ subspaceFinset L := by
            intro x hx
            rcases mem_inter.mp hx with ⟨hxE, hxK⟩
            exact mem_inter.mpr ⟨hℰ.subset hxE,
              (mem_subspaceFinset L).mpr (Submodule.mem_sup_left ((mem_subspaceFinset K).mp hxK))⟩
          have hH_sub_RL : H ⊆ ℛ ∩ subspaceFinset L := by
            intro z' hz'H
            have hz'Y : z' ∈ 𝒴 := (mem_filter.mp (hHsub hz'H)).1
            have hdiffK : z' - z ∈ K := hHdiff z hzH z' hz'H
            have hz'L : z' ∈ L := by
              have hsumL : (z' - z) + z ∈ L := Submodule.add_mem_sup hdiffK
                (Submodule.mem_span_singleton_self z)
              rwa [sub_add_cancel] at hsumL
            exact mem_inter.mpr ⟨(mem_sdiff.mp hz'Y).1, (mem_subspaceFinset L).mpr hz'L⟩
          have hdisj_EK_H : Disjoint (ℰ ∩ subspaceFinset K) H :=
            Disjoint.mono inter_subset_left (fun y hy ↦ (mem_filter.mp (hHsub hy)).1)
              (disjoint_sdiff_self_right : Disjoint ℰ 𝒴)
          have hcard_union_le : #(ℰ ∩ subspaceFinset K) + #H ≤ #ℰ := by
            calc #(ℰ ∩ subspaceFinset K) + #H
              _ = #((ℰ ∩ subspaceFinset K) ∪ H) := (card_union_of_disjoint hdisj_EK_H).symm
              _ ≤ #(ℛ ∩ subspaceFinset L) := card_le_card (union_subset hEK_sub hH_sub_RL)
              _ ≤ #ℰ := hmaxW L hL_gen
          have hcard_EK : b φ + #(ℰ ∩ subspaceFinset K) = #ℰ := by
            have hEK_eq : #(ℰ ∩ subspaceFinset K) = #{w ∈ EW | ¬ φ w = 1} := by
              have hinter : ℰ ∩ subspaceFinset K = {x ∈ ℰ | x ∈ subspaceFinset K} := by
                ext x
                simp
              rw [hinter, ← hEW_map, filter_map, card_map]
              congr 1
              ext w
              simp only [mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk,
                mem_subspaceFinset, hmem_K_coe, zmod_two_eq_one_iff_ne_zero, not_not]
            rw [hEK_eq, ← hcard_EW]
            exact card_filter_add_card_filter_not (fun w : W ↦ φ w = 1)
          omega
      -- Split `Yf φ` into the two affine `K`-halves relative to `x₀`.
      let H₀ : Finset (Fin n → ZMod 2) := {z ∈ Yf φ | z - x₀ ∈ K}
      let H₁ : Finset (Fin n → ZMod 2) := {z ∈ Yf φ | ¬ z - x₀ ∈ K}
      have hx₀Y : x₀ ∈ 𝒴 := (mem_filter.mp hx₀).1
      have hx₀φ : cosetFunctional W x₀ = φ := (mem_filter.mp hx₀).2
      have hH₀_le : #H₀ ≤ b φ := by
        refine hhalf_le H₀ (filter_subset _ _) fun z hz z' hz' ↦ ?_
        have hzK : z - x₀ ∈ K := (mem_filter.mp hz).2
        have hz'K : z' - x₀ ∈ K := (mem_filter.mp hz').2
        have hsub : (z' - x₀) - (z - x₀) ∈ K := K.sub_mem hz'K hzK
        rwa [sub_sub_sub_cancel_right] at hsub
      have hH₁_le : #H₁ ≤ b φ := by
        refine hhalf_le H₁ (filter_subset _ _) fun z hz z' hz' ↦ ?_
        rcases mem_filter.mp hz with ⟨hzYf, hz_notK⟩
        rcases mem_filter.mp hz' with ⟨hz'Yf, hz'_notK⟩
        have hzW : z - x₀ ∈ W := by
          rw [← cosetFunctional_eq_zero_iff_mem hW ((evenVecSubspace n).sub_mem
            (hYV z (mem_filter.mp hzYf).1) (hYV x₀ hx₀Y)), cosetFunctional_sub,
            (mem_filter.mp hzYf).2, hx₀φ, sub_self]
        have hz'W : z' - x₀ ∈ W := by
          rw [← cosetFunctional_eq_zero_iff_mem hW ((evenVecSubspace n).sub_mem
            (hYV z' (mem_filter.mp hz'Yf).1) (hYV x₀ hx₀Y)), cosetFunctional_sub,
            (mem_filter.mp hz'Yf).2, hx₀φ, sub_self]
        let vz : W := ⟨z - x₀, hzW⟩
        let vz' : W := ⟨z' - x₀, hz'W⟩
        have hvz1 : φ vz = 1 := by
          rw [zmod_two_eq_one_iff_ne_zero]
          exact fun h0 ↦ hz_notK ((hmem_K_coe vz).mpr h0)
        have hvz'1 : φ vz' = 1 := by
          rw [zmod_two_eq_one_iff_ne_zero]
          exact fun h0 ↦ hz'_notK ((hmem_K_coe vz').mpr h0)
        have hdiff_zero : φ (vz' - vz) = 0 := by rw [map_sub, hvz'1, hvz1, sub_self]
        have hmem_sub : ((vz' - vz : W) : Fin n → ZMod 2) ∈ K := (hmem_K_coe _).mpr hdiff_zero
        simpa [vz, vz', sub_sub_sub_cancel_right] using hmem_sub
      have hsplit : #H₀ + #H₁ = m φ :=
        card_filter_add_card_filter_not (fun z ↦ z - x₀ ∈ K)
      omega
  -- Weight energy bound: `∑ φ ∈ Φ, (m φ) ^ 2 ≤ 2 * e(ℰ, 𝒴)`.
  have hweight_nat : ∑ φ ∈ Φ, m φ ^ 2 ≤ 2 * oddVecCrossEdges ℰ 𝒴 := by
    calc ∑ φ ∈ Φ, m φ ^ 2
      _ = ∑ φ ∈ Φ, m φ * m φ := by simp_rw [sq]
      _ ≤ ∑ φ ∈ Φ, m φ * (2 * b φ) :=
          sum_le_sum fun φ hφ ↦ Nat.mul_le_mul_left (m φ) (hswitch φ hφ)
      _ = 2 * ∑ φ ∈ Φ, m φ * b φ := by
          rw [mul_sum]
          refine sum_congr rfl fun φ _ ↦ by ring
      _ = 2 * oddVecCrossEdges ℰ 𝒴 := by rw [hsum_mb]
  have hweight_int : ∑ φ ∈ Φ, (m φ : ℤ) ^ 2 ≤ 2 * (oddVecCrossEdges ℰ 𝒴 : ℤ) := by
    exact_mod_cast hweight_nat
  -- Fourier energy bound via unnormalized Parseval on `W`:
  -- `∑ φ ∈ Φ, (#ℰ - 2 * b φ) ^ 2 ≤ 2 ^ (n / 2) * #ℰ`.
  have hwalsh : ∀ φ : Module.Dual (ZMod 2) W,
      PaperLib.Module.Dual.walshIndicatorCoeff EW φ = (#ℰ : ℤ) - 2 * (b φ : ℤ) := by
    intro φ
    rw [PaperLib.Module.Dual.walshIndicatorCoeff_eq_card_sub_two_mul, hcard_EW]
  have hcardW : Fintype.card W = 2 ^ (n / 2) := by
    rw [← Nat.card_eq_fintype_card, hW.card_eq]
  have hparseval : ∑ φ ∈ Φ, ((#ℰ : ℤ) - 2 * (b φ : ℤ)) ^ 2 ≤ 2 ^ (n / 2) * (#ℰ : ℤ) := by
    calc ∑ φ ∈ Φ, ((#ℰ : ℤ) - 2 * (b φ : ℤ)) ^ 2
      _ = ∑ φ ∈ Φ, PaperLib.Module.Dual.walshIndicatorCoeff EW φ ^ 2 :=
          sum_congr rfl fun φ _ ↦ by rw [hwalsh]
      _ ≤ ∑ φ : Module.Dual (ZMod 2) W, PaperLib.Module.Dual.walshIndicatorCoeff EW φ ^ 2 :=
          sum_le_univ_sum_of_nonneg fun φ ↦ sq_nonneg _
      _ = (Fintype.card W : ℤ) * (#EW : ℤ) := PaperLib.Module.Dual.sum_sq_walshIndicatorCoeff EW
      _ = 2 ^ (n / 2) * (#ℰ : ℤ) := by rw [hcardW, hcard_EW]; push_cast; rfl
  -- Combine via Cauchy–Schwarz on `Φ`.
  have hlin : (#ℰ : ℤ) * (#𝒴 : ℤ) - 2 * (oddVecCrossEdges ℰ 𝒴 : ℤ) =
      ∑ φ ∈ Φ, (m φ : ℤ) * ((#ℰ : ℤ) - 2 * (b φ : ℤ)) := by
    have hm_int : (∑ φ ∈ Φ, (m φ : ℤ)) = (#𝒴 : ℤ) := by exact_mod_cast hsum_m
    have hmb_int : (∑ φ ∈ Φ, (m φ : ℤ) * (b φ : ℤ)) = (oddVecCrossEdges ℰ 𝒴 : ℤ) := by
      exact_mod_cast hsum_mb.symm
    calc (#ℰ : ℤ) * (#𝒴 : ℤ) - 2 * (oddVecCrossEdges ℰ 𝒴 : ℤ)
      _ = (#ℰ : ℤ) * (∑ φ ∈ Φ, (m φ : ℤ)) - 2 * ∑ φ ∈ Φ, (m φ : ℤ) * (b φ : ℤ) := by
          rw [hm_int, hmb_int]
      _ = ∑ φ ∈ Φ, ((#ℰ : ℤ) * (m φ : ℤ) - 2 * ((m φ : ℤ) * (b φ : ℤ))) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
      _ = ∑ φ ∈ Φ, (m φ : ℤ) * ((#ℰ : ℤ) - 2 * (b φ : ℤ)) :=
          sum_congr rfl fun φ _ ↦ by ring
  have hcs := sum_mul_sq_le_sq_mul_sq Φ (fun φ ↦ (m φ : ℤ))
    (fun φ ↦ (#ℰ : ℤ) - 2 * (b φ : ℤ))
  have hprod_le :
      (∑ φ ∈ Φ, (m φ : ℤ) ^ 2) * (∑ φ ∈ Φ, ((#ℰ : ℤ) - 2 * (b φ : ℤ)) ^ 2) ≤
        (2 * (oddVecCrossEdges ℰ 𝒴 : ℤ)) * (2 ^ (n / 2) * (#ℰ : ℤ)) :=
    mul_le_mul hweight_int hparseval (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  rw [hlin]
  calc (∑ φ ∈ Φ, (m φ : ℤ) * ((#ℰ : ℤ) - 2 * (b φ : ℤ))) ^ 2
    _ ≤ (∑ φ ∈ Φ, (m φ : ℤ) ^ 2) * (∑ φ ∈ Φ, ((#ℰ : ℤ) - 2 * (b φ : ℤ)) ^ 2) := hcs
    _ ≤ (2 * (oddVecCrossEdges ℰ 𝒴 : ℤ)) * (2 ^ (n / 2) * (#ℰ : ℤ)) := hprod_le
    _ = 2 ^ (n / 2 + 1) * (#ℰ : ℤ) * (oddVecCrossEdges ℰ 𝒴 : ℤ) := by rw [pow_succ]; ring

/-- **Switching–Fourier Estimate (quadratic real form)**: real-valued cast of
`switching_fourier_sq_le`. -/
theorem switching_fourier_sq_le_real {n : ℕ} {ℛ ℰ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) :
    ((#ℰ : ℝ) * (#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ (n / 2 + 1) * (#ℰ : ℝ) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) := by
  have hint :
      ((((#ℰ : ℤ) * (#(ℛ \ ℰ) : ℤ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℤ)) ^ 2 : ℤ) : ℝ) ≤
        ((2 ^ (n / 2 + 1) * (#ℰ : ℤ) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast switching_fourier_sq_le hℛ hℰ
  push_cast at hint
  exact hint

/-- **Switching–Fourier Remainder Bound**: for any nonempty family `ℛ` contained in
`evenVecSubspace n` and any maximum eventown subfamily `ℰ` of `ℛ`, the remainder `𝒴 = ℛ \ ℰ`
satisfies `#𝒴 ≤ 2 e(ℰ, 𝒴) / #ℰ + √(2 ^ (n / 2 + 1) e(ℰ, 𝒴) / #ℰ)`. -/
theorem remainder_card_le {n : ℕ} {ℛ ℰ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hne : ℛ.Nonempty)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) :
    (#(ℛ \ ℰ) : ℝ) ≤
      2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) +
        Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) := by
  have hE_pos : (0 : ℝ) < (#ℰ : ℝ) := by exact_mod_cast hℰ.one_le_card hℛ hne
  have hE_ne : (#ℰ : ℝ) ≠ 0 := hE_pos.ne'
  have hsq := switching_fourier_sq_le_real hℛ hℰ
  have hdiv : ((#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) := by
    have h1 : ((#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) ^ 2 =
        ((#ℰ : ℝ) * (#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ)) ^ 2 / (#ℰ : ℝ) ^ 2 := by
      field_simp
    have h2 : ((2 : ℝ) ^ (n / 2 + 1) * (#ℰ : ℝ) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ)) /
        (#ℰ : ℝ) ^ 2 =
        (2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) := by
      field_simp
    rw [h1, ← h2]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  have hsqrt : (#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) := by
    calc (#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)
      _ ≤ |(#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)| := le_abs_self _
      _ = Real.sqrt (((#(ℛ \ ℰ) : ℝ) - 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) :=
          Real.sqrt_le_sqrt hdiv
  linarith

/-! ### Part 2: Large-remainder cross-edge lower bounds -/

/-- **Large-Remainder Corollary (half-generator threshold)**: if `ℛ` is a nonempty subset of
`evenVecSubspace n`, `ℰ` is a maximum eventown subfamily of `ℛ`, and `2 ^ (⌊n / 2⌋ - 1) < #(ℛ \ ℰ)`,
then `2 ^ (⌊n / 2⌋ - 4) * #ℰ < e(ℰ, ℛ \ ℰ)`. -/
theorem oddVecCrossEdges_gt_of_half_lt {n : ℕ} {ℛ ℰ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hne : ℛ.Nonempty)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ)
    (h𝒴 : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) < (#(ℛ \ ℰ) : ℝ)) :
    (2 : ℝ) ^ ((n / 2 : ℤ) - 4) * (#ℰ : ℝ) < (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) := by
  by_contra! hle
  have hrem := remainder_card_le hℛ hne hℰ
  have hE_pos : (0 : ℝ) < (#ℰ : ℝ) := by exact_mod_cast hℰ.one_le_card hℛ hne
  let P : ℝ := (2 : ℝ) ^ (n / 2)
  have hP_pos : 0 < P := by positivity
  have hdiv : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
  have hzpow1 : (2 : ℝ) ^ ((n / 2 : ℤ) - 1) = P / 2 := by
    rw [zpow_sub₀ (by norm_num), hdiv, zpow_natCast, zpow_one]
  have hzpow4 : (2 : ℝ) ^ ((n / 2 : ℤ) - 4) = P / 16 := by
    rw [zpow_sub₀ (by norm_num), hdiv, zpow_natCast]
    dsimp [P]
    norm_num
  rw [hzpow1] at h𝒴
  rw [hzpow4] at hle
  have hqE : (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤ P / 16 :=
    (div_le_iff₀ hE_pos).mpr hle
  have hrad_le : (2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤
      P ^ 2 / 8 := by
    have hpow : (2 : ℝ) ^ (n / 2 + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
    rw [hpow, mul_div_assoc]
    nlinarith
  have hsqrt_lt :
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) <
        3 * P / 8 := by
    have h3P_nonneg : 0 ≤ 3 * P / 8 := by positivity
    calc Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ))
      _ ≤ Real.sqrt (P ^ 2 / 8) := Real.sqrt_le_sqrt hrad_le
      _ < Real.sqrt ((3 * P / 8) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hP_pos])
      _ = 3 * P / 8 := Real.sqrt_sq h3P_nonneg
  have hlin1 : 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤ P / 8 := by
    rw [mul_div_assoc]
    linarith
  linarith

/-- **Large-Remainder Corollary (`5 / 8`-generator threshold)**: if `ℛ` is a nonempty subset of
`evenVecSubspace n`, `ℰ` is a maximum eventown subfamily of `ℛ`, and
`(5 / 8) * 2 ^ ⌊n / 2⌋ < #(ℛ \ ℰ)`, then `(3 / 32) * 2 ^ ⌊n / 2⌋ * #ℰ < e(ℰ, ℛ \ ℰ)`. -/
theorem oddVecCrossEdges_gt_of_five_eighths_lt {n : ℕ} {ℛ ℰ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hne : ℛ.Nonempty)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ)
    (h𝒴 : (5 / 8 : ℝ) * (2 : ℝ) ^ (n / 2) < (#(ℛ \ ℰ) : ℝ)) :
    (3 / 32 : ℝ) * (2 : ℝ) ^ (n / 2) * (#ℰ : ℝ) < (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) := by
  by_contra! hle
  have hrem := remainder_card_le hℛ hne hℰ
  have hE_pos : (0 : ℝ) < (#ℰ : ℝ) := by exact_mod_cast hℰ.one_le_card hℛ hne
  let P : ℝ := (2 : ℝ) ^ (n / 2)
  have hP_pos : 0 < P := by positivity
  have hqE : (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤ (3 / 32 : ℝ) * P :=
    (div_le_iff₀ hE_pos).mpr hle
  have hrad_le : (2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤
      (3 / 16 : ℝ) * P ^ 2 := by
    have hpow : (2 : ℝ) ^ (n / 2 + 1) = 2 * P := by dsimp [P]; rw [pow_succ]; ring
    rw [hpow, mul_div_assoc]
    nlinarith
  have hsqrt_lt :
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ)) <
        (7 / 16 : ℝ) * P := by
    have h7P_nonneg : 0 ≤ (7 / 16 : ℝ) * P := by positivity
    calc Real.sqrt ((2 : ℝ) ^ (n / 2 + 1) * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ))
      _ ≤ Real.sqrt ((3 / 16 : ℝ) * P ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ < Real.sqrt (((7 / 16 : ℝ) * P) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hP_pos])
      _ = (7 / 16 : ℝ) * P := Real.sqrt_sq h7P_nonneg
  have hlin1 : 2 * (oddVecCrossEdges ℰ (ℛ \ ℰ) : ℝ) / (#ℰ : ℝ) ≤ (3 / 16 : ℝ) * P := by
    rw [mul_div_assoc]
    linarith
  linarith

/-! ### Part 3: Small-remainder supersaturation bound -/

/-- **Small-Remainder Lemma (real `zpow` form)**: let `ℱ` be a subset of `evenVecSubspace n` of
cardinality `#ℱ = 2 ^ ⌊n / 2⌋ + s` (`s : ℤ`), and let `ℰ` be a maximum eventown subfamily of `ℱ`.
If `#(ℱ \ ℰ) ≤ 2 ^ (⌊n / 2⌋ - 1)`, then `s * 2 ^ (⌊n / 2⌋ - 1) ≤ e(ℱ)` in `ℝ`. -/
theorem small_remainder_oddVecEdges_ge_real {n : ℕ} {ℱ ℰ : Finset (Fin n → ZMod 2)} {s : ℤ}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : (#ℱ : ℤ) = 2 ^ (n / 2) + s)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℱ)
    (hrem : (#(ℱ \ ℰ) : ℝ) ≤ (2 : ℝ) ^ ((n / 2 : ℤ) - 1)) :
    (s : ℝ) * (2 : ℝ) ^ ((n / 2 : ℤ) - 1) ≤ (oddVecEdges ℱ : ℝ) := by
  obtain ⟨W, hW, hℰW⟩ := hℰ.isVecEventown.exists_isGenerator_subset
  let 𝒳 : Finset (Fin n → ZMod 2) := ℱ \ subspaceFinset W
  let 𝒯 : Finset (Fin n → ZMod 2) := subspaceFinset W \ ℱ
  have hFW : ℱ ∩ subspaceFinset W = ℰ := hℰ.inter_subspaceFinset_eq hW hℰW
  have hX_eq : 𝒳 = ℱ \ ℰ := hℰ.sdiff_subspaceFinset_eq hW hℰW
  have hWT_eq : subspaceFinset W \ 𝒯 = ℰ := by
    have hs : subspaceFinset W \ 𝒯 = subspaceFinset W ∩ ℱ := by
      ext x
      simp only [𝒯, mem_sdiff, mem_inter]
      tauto
    rw [hs, inter_comm, hFW]
  -- Cardinality balance `#𝒳 - #𝒯 = s`.
  have hcard_F : #𝒳 + #ℰ = #ℱ := by
    rw [← hFW]
    exact card_sdiff_add_card_inter ℱ (subspaceFinset W)
  have hcard_W : #𝒯 + #ℰ = 2 ^ (n / 2) := by
    have h1 : #𝒯 + #(subspaceFinset W ∩ ℱ) = #(subspaceFinset W) :=
      card_sdiff_add_card_inter (subspaceFinset W) ℱ
    rw [inter_comm, hFW, hW.card_subspaceFinset] at h1
    exact h1
  have hdiff_real : (#𝒳 : ℝ) - (#𝒯 : ℝ) = (s : ℝ) := by
    have hcard_F_int : (#𝒳 : ℤ) + (#ℰ : ℤ) = (#ℱ : ℤ) := by exact_mod_cast hcard_F
    have hcard_W_int : (#𝒯 : ℤ) + (#ℰ : ℤ) = 2 ^ (n / 2) := by exact_mod_cast hcard_W
    have hdiff_int : (#𝒳 : ℤ) - (#𝒯 : ℤ) = s := by linarith
    exact_mod_cast hdiff_int
  -- Regularity of `𝒳` against `W` gives `e(𝒳, W) = #𝒳 * 2 ^ (n / 2 - 1)` in `ℝ`.
  have hXW_real :
      (oddVecCrossEdges 𝒳 (subspaceFinset W) : ℝ) = (#𝒳 : ℝ) * (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
    rw [oddVecCrossEdges_eq_sum_left disjoint_sdiff_self_left, Nat.cast_sum]
    have hreg : ∀ x ∈ 𝒳,
        (#{w ∈ subspaceFinset W | x ⬝ᵥ w = 1} : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
      intro x hx
      rcases mem_sdiff.mp hx with ⟨hxF, hxnotW⟩
      exact hW.card_filter_dotProduct_eq_one_real (hℱ x hxF)
        (fun hw ↦ hxnotW ((mem_subspaceFinset W).mpr hw))
    rw [sum_congr rfl hreg, sum_const, nsmul_eq_mul]
  -- Decompose `e(𝒳, W) = e(𝒳, ℰ) + e(𝒳, 𝒯)`.
  have hsplit_edges :
      (oddVecCrossEdges 𝒳 ℰ : ℝ) + (oddVecCrossEdges 𝒳 𝒯 : ℝ) =
        (oddVecCrossEdges 𝒳 (subspaceFinset W) : ℝ) := by
    have hnat := oddVecCrossEdges_sdiff_right (𝒜 := 𝒳) (ℬ := subspaceFinset W) (𝒯 := 𝒯)
      disjoint_sdiff_self_left sdiff_subset
    rw [hWT_eq] at hnat
    exact_mod_cast hnat
  -- Bound `e(𝒳, 𝒯) ≤ #𝒳 * #𝒯 ≤ 2 ^ (n / 2 - 1) * #𝒯` and `e(𝒳, ℰ) ≤ e(ℱ)`.
  have hXT_le : (oddVecCrossEdges 𝒳 𝒯 : ℝ) ≤ (2 : ℝ) ^ ((n / 2 : ℤ) - 1) * (#𝒯 : ℝ) := by
    have htriv : (oddVecCrossEdges 𝒳 𝒯 : ℝ) ≤ (#𝒳 : ℝ) * (#𝒯 : ℝ) := by
      exact_mod_cast oddVecCrossEdges_le_card_mul_card 𝒳 𝒯
    have hXrem : (#𝒳 : ℝ) ≤ (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by rwa [hX_eq]
    exact htriv.trans (mul_le_mul_of_nonneg_right hXrem (Nat.cast_nonneg #𝒯))
  have hXE_le : (oddVecCrossEdges 𝒳 ℰ : ℝ) ≤ (oddVecEdges ℱ : ℝ) := by
    have hnat : oddVecCrossEdges 𝒳 ℰ ≤ oddVecEdges ℱ := by
      rw [hX_eq]
      exact oddVecCrossEdges_le_oddVecEdges sdiff_subset hℰ.subset disjoint_sdiff_self_left
    exact_mod_cast hnat
  have hlin_s : (s : ℝ) * (2 : ℝ) ^ ((n / 2 : ℤ) - 1) =
      (#𝒳 : ℝ) * (2 : ℝ) ^ ((n / 2 : ℤ) - 1) - (2 : ℝ) ^ ((n / 2 : ℤ) - 1) * (#𝒯 : ℝ) := by
    rw [← hdiff_real]
    ring
  linarith

/-- **Small-Remainder Lemma (natural-number form)**: let `ℱ` be a subset of `evenVecSubspace n` of
cardinality `#ℱ = 2 ^ (n / 2) + s` (`s : ℕ`), and let `ℰ` be a maximum eventown subfamily of `ℱ`.
If `#(ℱ \ ℰ) ≤ 2 ^ (n / 2 - 1)`, then `s * 2 ^ (n / 2 - 1) ≤ e(ℱ)`. -/
theorem small_remainder_oddVecEdges_ge {n : ℕ} {ℱ ℰ : Finset (Fin n → ZMod 2)} {s : ℕ}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hcard : #ℱ = 2 ^ (n / 2) + s)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℱ) (hrem : #(ℱ \ ℰ) ≤ 2 ^ (n / 2 - 1)) :
    s * 2 ^ (n / 2 - 1) ≤ oddVecEdges ℱ := by
  by_cases hs : s = 0
  · rw [hs, zero_mul]
    exact Nat.zero_le _
  · have hgt : 2 ^ (n / 2) < #ℱ := by omega
    have hn : 1 ≤ n / 2 := one_le_div_two_of_gt_two_pow hℱ hgt
    have hpow_eq : ((2 ^ (n / 2 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
      congr 1
      omega
    have hcard_int : (#ℱ : ℤ) = 2 ^ (n / 2) + (s : ℤ) := by exact_mod_cast hcard
    have hrem_real : (#(ℱ \ ℰ) : ℝ) ≤ (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
      rw [← hpow_eq]
      exact_mod_cast hrem
    have hreal := small_remainder_oddVecEdges_ge_real hℱ hcard_int hℰ hrem_real
    rw [← hpow_eq, Int.cast_natCast, ← Nat.cast_mul] at hreal
    exact_mod_cast hreal

end Papers.arxiv_2608_16321
