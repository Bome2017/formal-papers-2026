module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.CoboundaryExpansion
public import Papers.arxiv_2608_07683.CycleGirth
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap Stability for Higher-Degree Projective Cycles

This module formalizes the gap-stability theorem of
*The Structure of Cycles in Projective Geometry over $\mathbb{F}_q$* (arXiv:2608.07683): for
$d \ge 4$, ambient dimension $n \ge d + 1$, and a field $K$ satisfying $(q + 1) 1_K = 0$, every
nonzero $d$-cycle $\alpha \in Z_d(V; K)$ with $|\alpha| < (2 - 10 / q) \gamma_d(V; K)$ is a
nonzero scalar multiple $c \, \partial_{d+1}[E]$ of the boundary of a single $(d + 1)$-subspace
$E \le V$.

## Main declarations

- **Top slice decomposition**: `sliceSubspace`, `sliceSubspace_apply`,
  `mem_support_sliceSubspace_iff`, `mem_support_sub_sliceSubspace_iff`,
  `boundaryMap_sliceSubspace_support_card_le`.
- **Star sparsity and large top**: `star_card_lt_four_div_sq`, `exists_adjacent_pair_in_support`,
  `exists_large_top_of_near_minimal`.
- **Gap stability**: `gap_stability`, `gap_stability_fin`.
- **Intended-domain witness**: `gapWitnessSubspace`, `gapWitnessCycle`, `gap_stability_witness`.

## Source correspondence

- `intro.tex` and `stability.tex`:
  `star_card_lt_four_div_sq`, `exists_large_top_of_near_minimal`,
  `boundaryMap_sliceSubspace_support_card_le`, `gap_stability`, `gap_stability_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Arithmetic Estimates for Gap Stability -/

section ArithmeticHelpers

private lemma two_le_natCard_field (Fq : Type*) [Field Fq] [Finite Fq] :
    2 ≤ Nat.card Fq := by
  cases nonempty_fintype Fq
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma qInt_four_eq_mul (q : ℕ) : qInt q 4 = (q + 1) * (q ^ 2 + 1) := by
  rw [qInt_succ, qInt_succ, qInt_two]
  ring

private lemma eta_lt_three_div {q d : ℕ} (hq : 1 ≤ q) (hd : 4 ≤ d) :
    2 * ((q + 1 : ℕ) : ℝ) ^ 2 / (qInt q d : ℝ) < 3 / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1R : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
  have hq2R : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hmono : qInt q 4 ≤ qInt q d := qInt_mono q hd
  have hq4R : ((q + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 + 1) ≤ (qInt q d : ℝ) := by
    have h4 : (qInt q 4 : ℝ) = ((q + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 + 1) := by
      exact_mod_cast qInt_four_eq_mul q
    rw [← h4]
    exact_mod_cast hmono
  have hqd_pos : (0 : ℝ) < (qInt q d : ℝ) := Nat.cast_pos.mpr (qInt_pos q (by omega))
  have h1 : 2 * ((q + 1 : ℕ) : ℝ) ^ 2 / (qInt q d : ℝ) ≤
      2 * ((q + 1 : ℕ) : ℝ) / ((q : ℝ) ^ 2 + 1) := by
    rw [div_le_div_iff₀ hqd_pos hq2R]
    have hmul : 2 * ((q + 1 : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) =
        2 * ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 + 1)) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hq4R (by positivity)
  have h2 : 2 * ((q + 1 : ℕ) : ℝ) / ((q : ℝ) ^ 2 + 1) < 3 / (q : ℝ) := by
    rw [div_lt_div_iff₀ hq2R hqR]
    have hcast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  exact h1.trans_lt h2

private lemma one_add_mul_one_sub_ten_div_lt {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < 3 / (q : ℝ)) :
    (1 + η) * (1 - 10 / (q : ℝ)) < 1 - η := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hstep : 0 < 2 * (3 / (q : ℝ) - η) + 4 / (q : ℝ) + 10 * η / (q : ℝ) := by
    have h1 : 0 < 2 * (3 / (q : ℝ) - η) := by linarith
    have h2 : 0 < 4 / (q : ℝ) := by positivity
    have h3 : 0 ≤ 10 * η / (q : ℝ) := by positivity
    linarith
  have hid : (1 - η) - (1 + η) * (1 - 10 / (q : ℝ)) =
      2 * (3 / (q : ℝ) - η) + 4 / (q : ℝ) + 10 * η / (q : ℝ) := by
    field_simp
    ring
  linarith

private lemma star_arith_bound {a S T q d : ℕ} (hq : 1 ≤ q) (hd : 4 ≤ d) (hS : S < 2 * T)
    (hle : a * (q * qInt q (d - 1) + q + 1) ≤ S * (q + 1)) :
    (a : ℝ) < 4 * (T : ℝ) / (q : ℝ) ^ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqsq : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hqR 2
  rw [lt_div_iff₀ hqsq]
  have h3le : q ^ 2 + q + 1 ≤ qInt q (d - 1) := by
    have h := qInt_mono q (by omega : 3 ≤ d - 1)
    rw [qInt_succ, qInt_two] at h
    omega
  have hden : q * (q ^ 2 + q + 1) ≤ q * qInt q (d - 1) + q + 1 := by
    have hmul := Nat.mul_le_mul_left q h3le
    omega
  have h1 : a * (q * (q ^ 2 + q + 1)) ≤ S * (q + 1) :=
    (Nat.mul_le_mul_left a hden).trans hle
  have h2 : S * (q + 1) < 2 * T * (q + 1) := Nat.mul_lt_mul_of_pos_right hS (Nat.succ_pos q)
  have h3 : a * (q * (q ^ 2 + q + 1)) < 2 * T * (q + 1) := h1.trans_lt h2
  have h4 : a * q ^ 2 * (q * (q ^ 2 + q + 1)) < 4 * T * (q * (q ^ 2 + q + 1)) := by
    have hpoly : 2 * (q + 1) * q ^ 2 < 4 * (q * (q ^ 2 + q + 1)) := by
      zify
      nlinarith
    calc a * q ^ 2 * (q * (q ^ 2 + q + 1))
        = a * (q * (q ^ 2 + q + 1)) * q ^ 2 := by ring
      _ < 2 * T * (q + 1) * q ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hq 2)
      _ = T * (2 * (q + 1) * q ^ 2) := by ring
      _ ≤ T * (4 * (q * (q ^ 2 + q + 1))) := by
          by_cases hT : T = 0
          · subst hT; simp at hS
          · exact Nat.mul_le_mul_left T hpoly.le
      _ = 4 * T * (q * (q ^ 2 + q + 1)) := by ring
  have hpos : 0 < q * (q ^ 2 + q + 1) := Nat.mul_pos hq (by positivity)
  have hnat : a * q ^ 2 < 4 * T := Nat.lt_of_mul_lt_mul_right h4
  exact_mod_cast hnat

private lemma large_top_arith_bound {t S T δ a q : ℕ} (hq : 11 ≤ q) (hT : 0 < T)
    (hS : S = T + δ) (hδ : (δ : ℝ) < (1 - 10 / (q : ℝ)) * (T : ℝ))
    (ha : (a : ℝ) < 4 * (T : ℝ) / (q : ℝ) ^ 2)
    (hcover : (S : ℝ) ≤ (t : ℝ) + (a : ℝ) + 2 * (1 + 2 / (q : ℝ)) * (δ : ℝ)) :
    6 * (T : ℝ) / (q : ℝ) < (t : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hqR 2
  have hq11R : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hδq : (q : ℝ) * (δ : ℝ) < ((q : ℝ) - 10) * (T : ℝ) := by
    have := mul_lt_mul_of_pos_left hδ hqR
    have hmul : (q : ℝ) * ((1 - 10 / (q : ℝ)) * (T : ℝ)) = ((q : ℝ) - 10) * (T : ℝ) := by
      field_simp
    linarith
  have haq : (q : ℝ) ^ 2 * (a : ℝ) < 4 * (T : ℝ) := by
    rwa [lt_div_iff₀ hq2, mul_comm] at ha
  have hcov_mul : (q : ℝ) ^ 2 * (T : ℝ) + (q : ℝ) ^ 2 * (δ : ℝ) ≤
      (q : ℝ) ^ 2 * (t : ℝ) + (q : ℝ) ^ 2 * (a : ℝ) +
        2 * ((q : ℝ) ^ 2 + 2 * (q : ℝ)) * (δ : ℝ) := by
    have hSR : (S : ℝ) = (T : ℝ) + (δ : ℝ) := by exact_mod_cast hS
    have h := mul_le_mul_of_nonneg_left hcover hq2.le
    have hlhs : (q : ℝ) ^ 2 * (S : ℝ) = (q : ℝ) ^ 2 * (T : ℝ) + (q : ℝ) ^ 2 * (δ : ℝ) := by
      rw [hSR]; ring
    have hrhs : (q : ℝ) ^ 2 * ((t : ℝ) + (a : ℝ) + 2 * (1 + 2 / (q : ℝ)) * (δ : ℝ)) =
        (q : ℝ) ^ 2 * (t : ℝ) + (q : ℝ) ^ 2 * (a : ℝ) +
          2 * ((q : ℝ) ^ 2 + 2 * (q : ℝ)) * (δ : ℝ) := by
      field_simp
    linarith
  have hdiff : (q : ℝ) ^ 2 * (T : ℝ) < (q : ℝ) ^ 2 * (t : ℝ) +
      4 * (T : ℝ) + ((q : ℝ) + 4) * ((q : ℝ) * (δ : ℝ)) := by
    have hring : 2 * ((q : ℝ) ^ 2 + 2 * (q : ℝ)) * (δ : ℝ) - (q : ℝ) ^ 2 * (δ : ℝ) =
        ((q : ℝ) + 4) * ((q : ℝ) * (δ : ℝ)) := by ring
    linarith
  have hmul_δ : ((q : ℝ) + 4) * ((q : ℝ) * (δ : ℝ)) <
      ((q : ℝ) + 4) * (((q : ℝ) - 10) * (T : ℝ)) :=
    mul_lt_mul_of_pos_left hδq (by linarith)
  have hfinal : (6 * (q : ℝ) + 36) * (T : ℝ) < (q : ℝ) ^ 2 * (t : ℝ) := by
    have hring : (q : ℝ) ^ 2 * (T : ℝ) -
          (4 * (T : ℝ) + ((q : ℝ) + 4) * (((q : ℝ) - 10) * (T : ℝ))) =
        (6 * (q : ℝ) + 36) * (T : ℝ) := by ring
    linarith
  have hstrict : 6 * (q : ℝ) * (T : ℝ) < (q : ℝ) ^ 2 * (t : ℝ) := by linarith
  rw [div_lt_iff₀ hqR]
  have hcancel : (q : ℝ) * (6 * (T : ℝ)) < (q : ℝ) * ((t : ℝ) * (q : ℝ)) := by linarith
  exact lt_of_mul_lt_mul_left hcancel hqR.le

end ArithmeticHelpers

/-! ### 2. Subspace Intersection and Top Slice Decomposition -/

section SubspaceAndSlice

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private lemma exists_distinct_mem_cycles_hyperplane [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    {α : Chain Fq K V d} (hα : α ∈ cycles Fq K V d) {U : Grassmannian Fq d V}
    (hU : U ∈ α.support) {H : Grassmannian Fq (d - 1) V} (hHU : H.submodule ≤ U.submodule) :
    ∃ W ∈ α.support, W ≠ U ∧ H.submodule ≤ W.submodule := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hbd : boundaryMap (k + 1) α H = 0 := by
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  rw [boundaryMap_apply_coeff] at hbd
  have hUmem : U ∈ supFinset H.submodule (k + 1) := mem_supFinset.mpr hHU
  rw [← Finset.add_sum_erase _ _ hUmem] at hbd
  have hsum_ne : ∑ W ∈ (supFinset H.submodule (k + 1)).erase U, α W ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hbd
    exact Finsupp.mem_support_iff.mp hU hbd
  obtain ⟨W, hWmem, hW0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨W, Finsupp.mem_support_iff.mpr hW0, Finset.ne_of_mem_erase hWmem,
    mem_supFinset.mp (Finset.mem_of_mem_erase hWmem)⟩

omit [Finite Fq] in
private lemma sup_eq_of_distinct_hyperplanes {d : ℕ} (hd : 1 ≤ d) {U : Grassmannian Fq d V}
    {H P : Grassmannian Fq (d - 1) V} (hHU : H.submodule ≤ U.submodule)
    (hPU : P.submodule ≤ U.submodule) (hne : H ≠ P) :
    H.submodule ⊔ P.submodule = U.submodule ∧
      Module.finrank Fq ↥(H.submodule ⊓ P.submodule) = d - 2 := by
  have hnot : ¬ P.submodule ≤ H.submodule := fun hle ↦
    hne (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [P.finrank_submodule, H.finrank_submodule])).symm)
  have hlt : H.submodule < H.submodule ⊔ P.submodule :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hnot (heq ▸ le_sup_right)
  have hlt_dim : d - 1 < Module.finrank Fq ↥(H.submodule ⊔ P.submodule) := by
    linarith [Submodule.finrank_strictMono hlt, H.finrank_submodule]
  have hle_dim : Module.finrank Fq ↥(H.submodule ⊔ P.submodule) ≤ d := by
    linarith [Submodule.finrank_mono (sup_le hHU hPU), U.finrank_submodule]
  have hsup_dim : Module.finrank Fq ↥(H.submodule ⊔ P.submodule) = d := by omega
  have hsup_eq : H.submodule ⊔ P.submodule = U.submodule :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hHU hPU)
      (by rw [hsup_dim, U.finrank_submodule])
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H.submodule P.submodule
  rw [hsup_dim, H.finrank_submodule, P.finrank_submodule] at hgrass
  exact ⟨hsup_eq, by omega⟩

private lemma exists_adjacent_pair_in_support [CommRing K] {d : ℕ} (hd : 2 ≤ d)
    {α : Chain Fq K V d} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K V d) :
    ∃ U₀ ∈ α.support, ∃ U₁ ∈ α.support,
      U₀ ≠ U₁ ∧ Module.finrank Fq ↥(U₀.submodule ⊓ U₁.submodule) = d - 1 := by
  obtain ⟨U₀, hU₀⟩ := Finsupp.support_nonempty_iff.mpr hα0
  obtain ⟨Hsub, hHU₀, hHdim⟩ := Submodule.exists_le_and_finrank_eq U₀.submodule (h := d - 1)
    (by rw [U₀.finrank_submodule]; omega)
  let H : Grassmannian Fq (d - 1) V := ⟨Hsub, inferInstance, hHdim⟩
  obtain ⟨U₁, hU₁, hne, hHU₁⟩ :=
    exists_distinct_mem_cycles_hyperplane (by omega) hα hU₀ (H := H) hHU₀
  have hlt : U₀.submodule ⊓ U₁.submodule < U₀.submodule := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
    have hle : U₀.submodule ≤ U₁.submodule := inf_eq_left.mp heq
    exact (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
      (U₀.finrank_submodule.trans U₁.finrank_submodule.symm))).symm
  have hlt_dim : Module.finrank Fq ↥(U₀.submodule ⊓ U₁.submodule) < d :=
    (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U₀.finrank_submodule
  have hge_dim : d - 1 ≤ Module.finrank Fq ↥(U₀.submodule ⊓ U₁.submodule) := by
    rw [← H.finrank_submodule]
    exact Submodule.finrank_mono (le_inf hHU₀ hHU₁)
  exact ⟨U₀, hU₀, U₁, hU₁, hne.symm, by omega⟩

omit [Finite Fq] in
private lemma adjacent_both_mem_top_or_star {d : ℕ} (hd : 2 ≤ d) {U₀ U₁ : Grassmannian Fq d V}
    (hadj : Module.finrank Fq ↥(U₀.submodule ⊓ U₁.submodule) = d - 1)
    {W : Grassmannian Fq d V}
    (hW₀ : Module.finrank Fq ↥(U₀.submodule ⊓ W.submodule) = d - 1)
    (hW₁ : Module.finrank Fq ↥(U₁.submodule ⊓ W.submodule) = d - 1) :
    W.submodule ≤ U₀.submodule ⊔ U₁.submodule ∨
      U₀.submodule ⊓ U₁.submodule ≤ W.submodule := by
  by_cases hPW : U₀.submodule ⊓ U₁.submodule ≤ W.submodule
  · exact Or.inr hPW
  · left
    let P : Grassmannian Fq (d - 1) V := ⟨U₀.submodule ⊓ U₁.submodule, inferInstance, hadj⟩
    let A : Grassmannian Fq (d - 1) V := ⟨U₀.submodule ⊓ W.submodule, inferInstance, hW₀⟩
    let B : Grassmannian Fq (d - 1) V := ⟨U₁.submodule ⊓ W.submodule, inferInstance, hW₁⟩
    have hAB : A ≠ B := by
      intro heq
      have hAP : A.submodule ≤ P.submodule :=
        le_inf inf_le_left (heq ▸ (inf_le_left : B.submodule ≤ U₁.submodule))
      have hAeqP : A.submodule = P.submodule := Submodule.eq_of_le_of_finrank_eq hAP
        (by rw [A.finrank_submodule, P.finrank_submodule])
      exact hPW (le_trans (le_of_eq hAeqP.symm) inf_le_right)
    have hWeq := (sup_eq_of_distinct_hyperplanes (by omega)
      (inf_le_right : A.submodule ≤ W.submodule)
      (inf_le_right : B.submodule ≤ W.submodule) hAB).1
    rw [← hWeq]
    exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)

omit [Finite Fq] [FiniteDimensional Fq V] in
private lemma finrank_sup_of_adjacent {d : ℕ} {U₀ U₁ : Grassmannian Fq d V}
    (hadj : Module.finrank Fq ↥(U₀.submodule ⊓ U₁.submodule) = d - 1) (hd : 1 ≤ d) :
    Module.finrank Fq ↥(U₀.submodule ⊔ U₁.submodule) = d + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U₀.submodule U₁.submodule
  rw [U₀.finrank_submodule, U₁.finrank_submodule, hadj] at h
  omega

/-- Restriction of a $d$-chain $\alpha \in C_d(V; K)$ to the coordinate subspace supported on
$d$-subspaces contained in a fixed submodule $E \le V$. -/
noncomputable def sliceSubspace [CommRing K] (E : Submodule Fq V) {d : ℕ}
    (α : Chain Fq K V d) : Chain Fq K V d :=
  ∑ W ∈ subFinset E d, α W • basisChain W

/-- Evaluation formula for `sliceSubspace`: `(sliceSubspace E α) W = α W` when $W \le E$, and $0$
otherwise. -/
theorem sliceSubspace_apply [CommRing K] (E : Submodule Fq V) {d : ℕ} (α : Chain Fq K V d)
    (W : Grassmannian Fq d V) [Decidable (W.submodule ≤ E)] :
    (sliceSubspace E α : Chain Fq K V d) W = if W.submodule ≤ E then α W else 0 := by
  classical
  rw [sliceSubspace, Finset.sum_apply']
  simp only [Finsupp.smul_apply, basisChain_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_subFinset]

/-- Support characterization for `sliceSubspace E α`: $W \in \mathrm{supp}(\alpha|_E)$ iff
$W \in \mathrm{supp}(\alpha)$ and $W \le E$. -/
theorem mem_support_sliceSubspace_iff [CommRing K] (E : Submodule Fq V) {d : ℕ}
    (α : Chain Fq K V d) (W : Grassmannian Fq d V) :
    W ∈ (sliceSubspace E α).support ↔ W ∈ α.support ∧ W.submodule ≤ E := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, sliceSubspace_apply]
  by_cases hWE : W.submodule ≤ E <;> simp [hWE]

/-- Support characterization for the complementary chain $\alpha - \alpha|_E$:
$W \in \mathrm{supp}(\alpha - \alpha|_E)$ iff $W \in \mathrm{supp}(\alpha)$ and $W \not\le E$. -/
theorem mem_support_sub_sliceSubspace_iff [CommRing K] (E : Submodule Fq V) {d : ℕ}
    (α : Chain Fq K V d) (W : Grassmannian Fq d V) :
    W ∈ (α - sliceSubspace E α).support ↔ W ∈ α.support ∧ ¬ W.submodule ≤ E := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.sub_apply, sliceSubspace_apply]
  by_cases hWE : W.submodule ≤ E <;> simp [hWE]

/-- Boundary support estimate for a top slice: if $\alpha \in Z_d(V; K)$ ($d \ge 1$) and
$\beta = \alpha|_E$, $\gamma = \alpha - \beta$, then
$|\mathrm{supp}(\partial_d \beta)| \le |\mathrm{supp}(\gamma)|$. -/
theorem boundaryMap_sliceSubspace_support_card_le [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    (E : Grassmannian Fq (d + 1) V) {α : Chain Fq K V d} (hα : α ∈ cycles Fq K V d) :
    (boundaryMap d (sliceSubspace E.submodule α)).support.card ≤
      (α - sliceSubspace E.submodule α).support.card := by
  classical
  let β := sliceSubspace E.submodule α
  let γ := α - β
  have hβ_sub : ∀ W ∈ β.support, W.submodule ≤ E.submodule := fun W hW ↦
    (mem_support_sliceSubspace_iff E.submodule α W).mp hW |>.2
  obtain ⟨βE, hβE⟩ := mem_range_subspaceChainIncl_iff.mpr hβ_sub
  have hbd_sub : ∀ H ∈ (boundaryMap d β).support, H.submodule ≤ E.submodule := by
    intro H hH
    have hbdE : boundaryMap d β = subspaceChainIncl E.submodule (d - 1) (boundaryMap d βE) := by
      rw [← hβE, boundaryMap_subspaceChainIncl]
    rw [hbdE] at hH
    exact (mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ _)) H hH
  have hbd_eq : boundaryMap d β = - boundaryMap d γ := by
    have h0 : boundaryMap d α = 0 := mem_cycles_iff.mp hα
    have hsum : boundaryMap d β + boundaryMap d γ = 0 := by
      rw [← map_add, show β + γ = α by simp [γ], h0]
    exact eq_neg_of_add_eq_zero_left hsum
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hex : ∀ H ∈ (boundaryMap (k + 1) β).support,
      ∃ W ∈ γ.support, H.submodule ≤ W.submodule := by
    intro H hH
    have hne : boundaryMap (k + 1) γ H ≠ 0 := by
      intro h0
      apply Finsupp.mem_support_iff.mp hH
      rw [hbd_eq, Finsupp.neg_apply, h0, neg_zero]
    rw [boundaryMap_apply_coeff] at hne
    obtain ⟨W, hWH, hW0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨W, Finsupp.mem_support_iff.mpr hW0, mem_supFinset.mp hWH⟩
  by_cases hbot : (boundaryMap (k + 1) β).support = ∅
  · rw [hbot, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨H₀, hH₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbot
    obtain ⟨W₀, _⟩ := hex H₀ hH₀
    let pickW : Grassmannian Fq k V → Grassmannian Fq (k + 1) V := fun H ↦
      if hH : H ∈ (boundaryMap (k + 1) β).support then (hex H hH).choose else W₀
    have hpickW : ∀ (H : Grassmannian Fq k V) (hH : H ∈ (boundaryMap (k + 1) β).support),
        pickW H ∈ γ.support ∧ H.submodule ≤ (pickW H).submodule := by
      intro H hH
      have heq : pickW H = (hex H hH).choose := by dsimp only [pickW]; split_ifs; rfl
      rw [heq]
      exact (hex H hH).choose_spec
    refine Finset.card_le_card_of_injOn pickW ?_ ?_
    · intro H hH
      rw [Finset.mem_coe]
      exact (hpickW H hH).1
    · intro H₁ hH₁ H₂ hH₂ heq
      by_contra hne
      have h1 := hpickW H₁ hH₁
      have h2 := hpickW H₂ hH₂
      have hH₂W : H₂.submodule ≤ (pickW H₁).submodule := heq ▸ h2.2
      have hsup : H₁.submodule ⊔ H₂.submodule = (pickW H₁).submodule :=
        (sup_eq_of_distinct_hyperplanes (by omega) h1.2 hH₂W hne).1
      have hWE : (pickW H₁).submodule ≤ E.submodule := by
        rw [← hsup]
        exact sup_le (hbd_sub H₁ hH₁) (hbd_sub H₂ hH₂)
      exact ((mem_support_sub_sliceSubspace_iff E.submodule α (pickW H₁)).mp h1.1).2 hWE

end SubspaceAndSlice

/-! ### 3. Star Sparsity and Large-Top Extraction -/

section StarSparsityAndLargeTop

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private lemma star_card_mul_le {d : ℕ} (hd : 4 ≤ d)
    {α : Chain Fq K V d} (hα : α ∈ cycles Fq K V d) (P : Grassmannian Fq (d - 1) V)
    [DecidablePred fun U : Grassmannian Fq d V ↦ P.submodule ≤ U.submodule] :
    let SP := α.support.filter (fun U ↦ P.submodule ≤ U.submodule)
    SP.card * (Nat.card Fq * qInt (Nat.card Fq) (d - 1)) ≤
      (α.support.card - SP.card) * (Nat.card Fq + 1) := by
  classical
  intro SP
  let q := Nat.card Fq
  let pairs := SP.sigma (fun U ↦ (subFinset U.submodule (d - 1)).erase P)
  have hpairs_card : pairs.card = SP.card * (q * qInt q (d - 1)) := by
    rw [Finset.card_sigma]
    have hterm : ∀ U ∈ SP, ((subFinset U.submodule (d - 1)).erase P).card =
        q * qInt q (d - 1) := fun U hU ↦ by
      have hPU : P ∈ subFinset U.submodule (d - 1) :=
        mem_subFinset.mpr (Finset.mem_filter.mp hU).2
      rw [Finset.card_erase_of_mem hPU, card_subFinset, U.finrank_submodule,
        ← qBinom_symm q (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega,
        ← qInt_eq_qBinom, qInt_sub_one_eq_mul q (by omega : 1 ≤ d)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hex_out : ∀ p ∈ pairs, ∃ W ∈ α.support \ SP,
      p.2.submodule ≤ W.submodule ∧ p.1 ≠ W := by
    intro ⟨U, H⟩ hp
    rw [Finset.mem_sigma, Finset.mem_erase] at hp
    have hUα : U ∈ α.support := (Finset.mem_filter.mp hp.1).1
    have hPU : P.submodule ≤ U.submodule := (Finset.mem_filter.mp hp.1).2
    have hHU : H.submodule ≤ U.submodule := mem_subFinset.mp hp.2.2
    obtain ⟨W, hWα, hWU, hHW⟩ :=
      exists_distinct_mem_cycles_hyperplane (by omega) hα hUα hHU
    have hnotPW : ¬ P.submodule ≤ W.submodule := by
      intro hPW
      have hUeq : H.submodule ⊔ P.submodule = U.submodule :=
        (sup_eq_of_distinct_hyperplanes (by omega) hHU hPU hp.2.1).1
      have hUW : U.submodule ≤ W.submodule := hUeq ▸ sup_le hHW hPW
      exact hWU (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hUW
        (by rw [U.finrank_submodule, W.finrank_submodule]))).symm
    exact ⟨W, Finset.mem_sdiff.mpr ⟨hWα, fun hmem ↦ hnotPW (Finset.mem_filter.mp hmem).2⟩,
      hHW, hWU.symm⟩
  by_cases hpairs : pairs = ∅
  · rw [hpairs, Finset.card_empty] at hpairs_card
    rw [← hpairs_card]
    exact Nat.zero_le _
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hpairs
    let W₀ := (hex_out p₀ hp₀).choose
    let assign : Sigma (fun _ : Grassmannian Fq d V ↦ Grassmannian Fq (d - 1) V) →
        Grassmannian Fq d V := fun p ↦
      if hp : p ∈ pairs then (hex_out p hp).choose else W₀
    have hassign : ∀ p (hp : p ∈ pairs), assign p ∈ α.support \ SP ∧
        p.2.submodule ≤ (assign p).submodule := fun p hp ↦ by
      have heq : assign p = (hex_out p hp).choose := by dsimp only [assign]; split_ifs; rfl
      rw [heq]
      exact ⟨(hex_out p hp).choose_spec.1, (hex_out p hp).choose_spec.2.1⟩
    have hcard_eq := Finset.card_eq_sum_card_fiberwise (f := assign) (s := pairs)
      (t := α.support \ SP) (fun p hp ↦ (hassign p hp).1)
    have hfiber : ∀ W ∈ α.support \ SP,
        (pairs.filter (fun p ↦ assign p = W)).card ≤ q + 1 := by
      intro W hW
      have hPW_not : ¬ P.submodule ≤ W.submodule := fun hPW ↦
        (Finset.mem_sdiff.mp hW).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hW).1, hPW⟩)
      by_cases hf_empty : (pairs.filter (fun p ↦ assign p = W)) = ∅
      · rw [hf_empty, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨p₁, hp₁⟩ := Finset.nonempty_iff_ne_empty.mpr hf_empty
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₁_mem := Finset.mem_sigma.mp hp₁'.1
        have hp₁_er := Finset.mem_erase.mp hp₁_mem.2
        have hU₁P : P.submodule ≤ p₁.1.submodule := (Finset.mem_filter.mp hp₁_mem.1).2
        have hH₁U₁ : p₁.2.submodule ≤ p₁.1.submodule := mem_subFinset.mp hp₁_er.2
        have hH₁W : p₁.2.submodule ≤ W.submodule := hp₁'.2 ▸ (hassign p₁ hp₁'.1).2
        have hdim_H₁P :=
          (sup_eq_of_distinct_hyperplanes (by omega) hH₁U₁ hU₁P hp₁_er.1).2
        have hWP_lt : W.submodule ⊓ P.submodule < P.submodule :=
          lt_of_le_of_ne inf_le_right fun heq ↦ hPW_not (heq ▸ inf_le_left)
        have hWP_le_dim : Module.finrank Fq ↥(W.submodule ⊓ P.submodule) ≤ d - 2 := by
          have h := (Submodule.finrank_lt_finrank_of_lt hWP_lt).trans_eq P.finrank_submodule
          omega
        have hH₁P_le_WP : p₁.2.submodule ⊓ P.submodule ≤ W.submodule ⊓ P.submodule :=
          le_inf (inf_le_left.trans hH₁W) inf_le_right
        have hWP_ge_dim : d - 2 ≤ Module.finrank Fq ↥(W.submodule ⊓ P.submodule) :=
          hdim_H₁P ▸ Submodule.finrank_mono hH₁P_le_WP
        have hWP_dim : Module.finrank Fq ↥(W.submodule ⊓ P.submodule) = d - 2 := by omega
        let box := intervalFinset (d - 1) (W.submodule ⊓ P.submodule) W.submodule
        have hbox_card : box.card = q + 1 := by
          rw [card_intervalFinset inf_le_left (by rw [hWP_dim]; omega),
            W.finrank_submodule, hWP_dim, show d - (d - 2) = 2 by omega,
            show d - 1 - (d - 2) = 1 by omega, ← qInt_eq_qBinom, qInt_two]
        rw [← hbox_card]
        refine Finset.card_le_card_of_injOn (fun p ↦ p.2) ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp_mem := Finset.mem_sigma.mp hp'.1
          have hp_er := Finset.mem_erase.mp hp_mem.2
          have hUP : P.submodule ≤ p.1.submodule := (Finset.mem_filter.mp hp_mem.1).2
          have hHU : p.2.submodule ≤ p.1.submodule := mem_subFinset.mp hp_er.2
          have hHW : p.2.submodule ≤ W.submodule := hp'.2 ▸ (hassign p hp'.1).2
          have hHP_dim := (sup_eq_of_distinct_hyperplanes (by omega) hHU hUP hp_er.1).2
          have hHP_eq : p.2.submodule ⊓ P.submodule = W.submodule ⊓ P.submodule :=
            Submodule.eq_of_le_of_finrank_eq (le_inf (inf_le_left.trans hHW) inf_le_right)
              (by rw [hHP_dim, hWP_dim])
          exact Finset.mem_coe.mpr
            (mem_intervalFinset.mpr ⟨(le_of_eq hHP_eq.symm).trans inf_le_left, hHW⟩)
        · intro p₁' hp₁' p₂' hp₂' hHeq
          dsimp only at hHeq
          have hp₁'_mem := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁').1
          have hp₂'_mem := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂').1
          have hp₁'_er := Finset.mem_erase.mp hp₁'_mem.2
          have hp₂'_er := Finset.mem_erase.mp hp₂'_mem.2
          have hU₁eq := (sup_eq_of_distinct_hyperplanes (by omega)
            (mem_subFinset.mp hp₁'_er.2) (Finset.mem_filter.mp hp₁'_mem.1).2 hp₁'_er.1).1
          have hU₂eq := (sup_eq_of_distinct_hyperplanes (by omega)
            (mem_subFinset.mp hp₂'_er.2) (Finset.mem_filter.mp hp₂'_mem.1).2 hp₂'_er.1).1
          have hUeq : p₁'.1 = p₂'.1 := Grassmannian.ext (hU₁eq.symm.trans (hHeq ▸ hU₂eq))
          cases p₁'; cases p₂'
          dsimp only at hUeq hHeq
          subst hUeq; subst hHeq; rfl
    have hsum_le : pairs.card ≤ (α.support \ SP).card * (q + 1) := by
      calc pairs.card
          = ∑ W ∈ α.support \ SP, (pairs.filter (fun p ↦ assign p = W)).card := hcard_eq
        _ ≤ ∑ _W ∈ α.support \ SP, (q + 1) := Finset.sum_le_sum hfiber
        _ = (α.support \ SP).card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hsdiff : (α.support \ SP).card = α.support.card - SP.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    rw [hpairs_card, hsdiff] at hsum_le
    exact hsum_le

/-- Star sparsity bound: if $d \ge 4$ and a $d$-cycle $\alpha \in Z_d(V; K)$ over any commutative
ring $K$ satisfies $|\alpha| < 2 [d + 1]_q$, then for every $(d - 1)$-subspace $P \le V$,
$|\mathrm{supp}(\alpha) \cap \mathcal{S}_P| < \frac{4 [d + 1]_q}{q^2}$. -/
theorem star_card_lt_four_div_sq {d : ℕ} (hd : 4 ≤ d)
    {α : Chain Fq K V d} (hα : α ∈ cycles Fq K V d)
    (hS : α.support.card < 2 * qInt (Nat.card Fq) (d + 1)) (P : Grassmannian Fq (d - 1) V)
    [DecidablePred fun U : Grassmannian Fq d V ↦ P.submodule ≤ U.submodule] :
    ((α.support.filter (fun U ↦ P.submodule ≤ U.submodule)).card : ℝ) <
      4 * (qInt (Nat.card Fq) (d + 1) : ℝ) / (Nat.card Fq : ℝ) ^ 2 := by
  let q := Nat.card Fq
  have hqpos : 1 ≤ q := Nat.le_of_lt (two_le_natCard_field Fq)
  let SP := α.support.filter (fun U ↦ P.submodule ≤ U.submodule)
  have hmul := star_card_mul_le hd hα P
  have hSP_le : SP.card ≤ α.support.card := Finset.card_filter_le _ _
  have hadd : SP.card * (q * qInt q (d - 1) + q + 1) ≤ α.support.card * (q + 1) := by
    calc SP.card * (q * qInt q (d - 1) + q + 1)
        = SP.card * (q * qInt q (d - 1)) + SP.card * (q + 1) := by ring
      _ ≤ (α.support.card - SP.card) * (q + 1) + SP.card * (q + 1) :=
          Nat.add_le_add_right hmul _
      _ = ((α.support.card - SP.card) + SP.card) * (q + 1) := (Nat.add_mul _ _ _).symm
      _ = α.support.card * (q + 1) := by rw [Nat.sub_add_cancel hSP_le]
  exact star_arith_bound hqpos hd hS hadd

/-- Existence of a large top for near-minimal $d$-cycles ($d \ge 4$, $q \ge 11$): if
$0 \ne \alpha \in Z_d(V; K)$ satisfies $|\alpha| < (2 - 10 / q) [d + 1]_q$, then there exists
$E \in \mathrm{Gr}_{d+1}(V)$ such that $|\mathrm{supp}(\alpha|_E)| >
\frac{6 [d + 1]_q}{q}$ (where $\mathrm{supp}(\alpha|_E) = \mathrm{supp}(\alpha) \cap
\mathcal{T}_E$). -/
theorem exists_large_top_of_near_minimal {d : ℕ} (hd : 4 ≤ d) (hq : (Nat.card Fq : K) + 1 = 0)
    (hq11 : 11 ≤ Nat.card Fq) {α : Chain Fq K V d} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K V d)
    (hcard : (α.support.card : ℝ) <
      (2 - 10 / (Nat.card Fq : ℝ)) * (qInt (Nat.card Fq) (d + 1) : ℝ)) :
    ∃ E : Grassmannian Fq (d + 1) V,
      6 * (qInt (Nat.card Fq) (d + 1) : ℝ) / (Nat.card Fq : ℝ) <
        ((sliceSubspace E.submodule α).support.card : ℝ) := by
  classical
  let q := Nat.card Fq
  let T := qInt q (d + 1)
  have hTpos : 0 < T := qInt_pos q (Nat.succ_pos d)
  have hTge : T ≤ α.support.card := cycle_support_ge_of_three_le (by omega) hq hα0 hα
  let δ := α.support.card - T
  have hS_eq : α.support.card = T + δ := (Nat.add_sub_cancel' hTge).symm
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hδ_lt : (δ : ℝ) < (1 - 10 / (q : ℝ)) * (T : ℝ) := by
    have hSR : (α.support.card : ℝ) = (T : ℝ) + (δ : ℝ) := by exact_mod_cast hS_eq
    linarith
  have hS_lt_2T : α.support.card < 2 * T := by
    have hlt_real : (α.support.card : ℝ) < ((2 * T : ℕ) : ℝ) := by
      have hsub : (2 - 10 / (q : ℝ)) * (T : ℝ) < 2 * (T : ℝ) := by
        have h10 : 0 < 10 / (q : ℝ) * (T : ℝ) := by positivity
        linarith
      exact_mod_cast hcard.trans hsub
    exact_mod_cast hlt_real
  obtain ⟨U₀, hU₀, U₁, hU₁, _, hadj⟩ := exists_adjacent_pair_in_support (by omega) hα0 hα
  let P : Grassmannian Fq (d - 1) V := ⟨U₀.submodule ⊓ U₁.submodule, inferInstance, hadj⟩
  let E : Grassmannian Fq (d + 1) V :=
    ⟨U₀.submodule ⊔ U₁.submodule, inferInstance, finrank_sup_of_adjacent hadj (by omega)⟩
  let TE := α.support.filter (fun U ↦ U.submodule ≤ E.submodule)
  let SP := α.support.filter (fun U ↦ P.submodule ≤ U.submodule)
  let M₀ := (α.support.erase U₀).filter
    (fun U ↦ Module.finrank Fq ↥(U₀.submodule ⊓ U.submodule) ≤ d - 2)
  let M₁ := (α.support.erase U₁).filter
    (fun U ↦ Module.finrank Fq ↥(U₁.submodule ⊓ U.submodule) ≤ d - 2)
  have hcover_set : α.support ⊆ TE ∪ SP ∪ M₀ ∪ M₁ := by
    intro W hW
    by_cases hW0 : W = U₀
    · subst hW0
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hW, le_sup_left⟩)))
    · by_cases hW1 : W = U₁
      · subst hW1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hW, le_sup_right⟩)))
      · have hdim_lt : ∀ U : Grassmannian Fq d V, W ≠ U →
            Module.finrank Fq ↥(U.submodule ⊓ W.submodule) ≤ d - 1 := fun U hne ↦ by
          have hlt : U.submodule ⊓ W.submodule < U.submodule := by
            refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
            exact (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq)
              (U.finrank_submodule.trans W.finrank_submodule.symm))).symm
          have hlt_dim := (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq U.finrank_submodule
          omega
        by_cases h0eq : Module.finrank Fq ↥(U₀.submodule ⊓ W.submodule) = d - 1
        · by_cases h1eq : Module.finrank Fq ↥(U₁.submodule ⊓ W.submodule) = d - 1
          · rcases adjacent_both_mem_top_or_star (by omega) hadj h0eq h1eq with hE | hP
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hW, hE⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hW, hP⟩)))
          · have hle : Module.finrank Fq ↥(U₁.submodule ⊓ W.submodule) ≤ d - 2 := by
              have := hdim_lt U₁ hW1; omega
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hW1, hW⟩, hle⟩)
        · have hle : Module.finrank Fq ↥(U₀.submodule ⊓ W.submodule) ≤ d - 2 := by
            have := hdim_lt U₀ hW0; omega
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hW0, hW⟩, hle⟩))
  have hcover_nat : α.support.card ≤ TE.card + SP.card + M₀.card + M₁.card :=
    (Finset.card_le_card hcover_set).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hM₀ := quotient_link_defect_card_le hd hq hα0 hα hU₀
  have hM₁ := quotient_link_defect_card_le hd hq hα0 hα hU₁
  have ha := star_card_lt_four_div_sq hd hα hS_lt_2T P
  have hcover_real : (α.support.card : ℝ) ≤
      (TE.card : ℝ) + (SP.card : ℝ) + 2 * (1 + 2 / (q : ℝ)) * (δ : ℝ) := by
    have hnatR : (α.support.card : ℝ) ≤
        (TE.card : ℝ) + (SP.card : ℝ) + (M₀.card : ℝ) + (M₁.card : ℝ) := by
      exact_mod_cast hcover_nat
    dsimp only [δ, T, q] at hM₀ hM₁ ⊢
    linarith
  have htop := large_top_arith_bound hq11 hTpos hS_eq hδ_lt ha hcover_real
  have hTE_eq : (sliceSubspace E.submodule α).support = TE := by
    ext W
    rw [mem_support_sliceSubspace_iff, Finset.mem_filter]
  exact ⟨E, hTE_eq.symm ▸ htop⟩

end StarSparsityAndLargeTop

/-! ### 4. Gap Stability Theorem (`thm:gap-stability`) -/

section GapStabilityTheorem

private lemma subspaceChainIncl_boundary_ofFinrankEq {Fq K V : Type*} [Field Fq] [Finite Fq]
    [CommRing K] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {d : ℕ}
    (E : Grassmannian Fq (d + 1) V) :
    subspaceChainIncl E.submodule d
        (boundaryMap (d + 1) (basisChain (Grassmannian.ofFinrankEq E.finrank_submodule))) =
      (boundaryMap (d + 1) (basisChain E) : Chain Fq K V d) := by
  have hbd : subspaceChainIncl E.submodule d
      (boundaryMap (d + 1) (basisChain (Grassmannian.ofFinrankEq E.finrank_submodule) :
        Chain Fq K E.submodule (d + 1))) =
      boundaryMap (d + 1) (subspaceChainIncl E.submodule (d + 1)
        (basisChain (Grassmannian.ofFinrankEq E.finrank_submodule))) :=
    (boundaryMap_subspaceChainIncl E.submodule (d + 1) _).symm
  rw [hbd, subspaceChainIncl_basisChain]
  congr 2
  apply Grassmannian.ext
  rw [Grassmannian.map_submodule, Grassmannian.ofFinrankEq_submodule, Submodule.map_top,
    Submodule.range_subtype]

/-- **Gap stability**: let $K$ be a field with $(q + 1) 1_K = 0$, let $d \ge 4$, and let
$\dim_{\mathbb{F}_q} V \ge d + 1$. If $0 \ne \alpha \in Z_d(V; K)$ satisfies
$|\alpha| < \left(2 - \frac{10}{q}\right) \gamma_d(V; K)$, then $\alpha = c \, \partial_{d+1}[E]$
for some $(d + 1)$-subspace $E \le V$ and $c \in K^\times$. -/
theorem gap_stability {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K]
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] {d : ℕ} (hd : 4 ≤ d)
    (hV : d + 1 ≤ Module.finrank Fq V) (hq : (Nat.card Fq : K) + 1 = 0)
    {α : Chain Fq K V d} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K V d)
    (hcard : (α.support.card : ℝ) <
      (2 - 10 / (Nat.card Fq : ℝ)) * (cycleGirth Fq K V d : ℝ)) :
    ∃ (E : Grassmannian Fq (d + 1) V) (c : K),
      c ≠ 0 ∧ α = c • boundaryMap (d + 1) (basisChain E) := by
  classical
  let q := Nat.card Fq
  let T := qInt q (d + 1)
  have hTpos : 0 < T := qInt_pos q (Nat.succ_pos d)
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hgirth : cycleGirth Fq K V d = T := cycleGirth_ge_three (by omega) hV hq
  rw [hgirth] at hcard
  have hTge : T ≤ α.support.card := cycle_support_ge_of_three_le (by omega) hq hα0 hα
  have hq2 : 2 ≤ q := two_le_natCard_field Fq
  have hq11 : 11 ≤ q := by
    by_contra hlt
    have hq10 : q ≤ 10 := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hq10R : (q : ℝ) ≤ 10 := by exact_mod_cast hq10
    have hle1 : 2 - 10 / (q : ℝ) ≤ 1 := by
      have : 1 ≤ 10 / (q : ℝ) := (one_le_div hqR).mpr hq10R
      linarith
    have h1 : (α.support.card : ℝ) < (T : ℝ) := hcard.trans_le (mul_le_of_le_one_left hTR.le hle1)
    have h2 : (T : ℝ) ≤ (α.support.card : ℝ) := by exact_mod_cast hTge
    linarith
  obtain ⟨E, hEt⟩ := exists_large_top_of_near_minimal hd hq hq11 hα0 hα hcard
  let β := sliceSubspace E.submodule α
  let γ := α - β
  let t := β.support.card
  let s := γ.support.card
  change 6 * (T : ℝ) / (q : ℝ) < (t : ℝ) at hEt
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hβ_sub : β.support ⊆ subFinset E.submodule d := fun W hW ↦
    mem_subFinset.mpr ((mem_support_sliceSubspace_iff E.submodule α W).mp hW).2
  have hdisj : Disjoint β.support γ.support := Finset.disjoint_left.mpr fun W hWβ hWγ ↦
    ((mem_support_sub_sliceSubspace_iff E.submodule α W).mp hWγ).2
      ((mem_support_sliceSubspace_iff E.submodule α W).mp hWβ).2
  have hunion : β.support ∪ γ.support = α.support := by
    ext W
    rw [Finset.mem_union, mem_support_sliceSubspace_iff, mem_support_sub_sliceSubspace_iff]
    tauto
  have hts_eq : t + s = α.support.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have ht_le_T : t ≤ T := by
    have hc : (subFinset E.submodule d).card = T := by
      rw [card_subFinset, E.finrank_submodule, ← qBinom_symm q (Nat.le_succ d),
        show d + 1 - d = 1 by omega, ← qInt_eq_qBinom]
    exact hc ▸ Finset.card_le_card hβ_sub
  have hS_lt_2T : (α.support.card : ℝ) < 2 * (T : ℝ) := by
    have h10 : 0 < 10 / (q : ℝ) * (T : ℝ) := by positivity
    linarith
  have hs_lt_2T : (s : ℝ) < 2 * (T : ℝ) := by
    have htsR : (t : ℝ) + (s : ℝ) = (α.support.card : ℝ) := by exact_mod_cast hts_eq
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hβ_in_range : ∀ W ∈ β.support, W.submodule ≤ E.submodule := fun W hW ↦
    mem_subFinset.mp (hβ_sub hW)
  obtain ⟨βE, hβE⟩ := mem_range_subspaceChainIncl_iff.mpr hβ_in_range
  obtain ⟨c, hc⟩ := correcting_codimension_one_chain (by omega : 2 ≤ d)
    E.finrank_submodule hq βE
  let η : ℝ := 2 * ((q + 1 : ℕ) : ℝ) ^ 2 / (qInt q d : ℝ)
  have hη0 : 0 ≤ η := by positivity
  have hη_lt : η < 3 / (q : ℝ) := eta_lt_three_div (by omega) hd
  have hη_lt1 : η < 1 := by
    have h3 : 3 / (q : ℝ) ≤ 3 / 11 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hq11)
    linarith
  have hbd_card : (boundaryMap d βE).support.card = (boundaryMap d β).support.card := by
    rw [← hβE, boundaryMap_subspaceChainIncl, subspaceChainIncl_support_card]
  have hcorr_card : (βE - c • boundaryMap (d + 1)
      (basisChain (Grassmannian.ofFinrankEq E.finrank_submodule))).support.card =
      (β - c • boundaryMap (d + 1) (basisChain E)).support.card := by
    have hmap : subspaceChainIncl E.submodule d (βE - c • boundaryMap (d + 1)
        (basisChain (Grassmannian.ofFinrankEq E.finrank_submodule))) =
        β - c • boundaryMap (d + 1) (basisChain E) := by
      rw [map_sub, map_smul, hβE, subspaceChainIncl_boundary_ofFinrankEq E]
    rw [← hmap, subspaceChainIncl_support_card]
  have hcorr_le :
      ((β - c • boundaryMap (d + 1) (basisChain E)).support.card : ℝ) ≤ η * (s : ℝ) := by
    rw [← hcorr_card]
    have hbd_s : ((boundaryMap d βE).support.card : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hbd_card ▸ boundaryMap_sliceSubspace_support_card_le (by omega) E hα
    exact hc.trans (mul_le_mul_of_nonneg_left hbd_s hη0)
  have hc0 : c ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, sub_zero] at hcorr_le
    have hηs : η * (s : ℝ) < 6 * (T : ℝ) / (q : ℝ) := by
      have h1 : η * (s : ℝ) ≤ (3 / (q : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hη_lt.le (Nat.cast_nonneg _)
      have h2 : (3 / (q : ℝ)) * (s : ℝ) < (3 / (q : ℝ)) * (2 * (T : ℝ)) :=
        mul_lt_mul_of_pos_left hs_lt_2T (by positivity)
      have h3 : (3 / (q : ℝ)) * (2 * (T : ℝ)) = 6 * (T : ℝ) / (q : ℝ) := by ring
      linarith
    linarith
  have hT_sub : subFinset E.submodule d \ β.support ⊆
      (β - c • boundaryMap (d + 1) (basisChain E)).support := by
    intro W hW
    obtain ⟨hWE, hWnot⟩ := Finset.mem_sdiff.mp hW
    have hβ0 : β W = 0 := Finsupp.notMem_support_iff.mp hWnot
    have hbd_in : W ∈ (boundaryMap (d + 1) (basisChain E) : Chain Fq K V d).support := by
      rw [boundaryMap_basisChain_support]; exact hWE
    have hbd_ne : (boundaryMap (d + 1) (basisChain E) : Chain Fq K V d) W ≠ 0 :=
      Finsupp.mem_support_iff.mp hbd_in
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, hβ0, zero_sub, Finsupp.smul_apply,
      smul_eq_mul, neg_ne_zero]
    exact mul_ne_zero hc0 hbd_ne
  have hT_sub_card : (T - t : ℝ) ≤ η * (s : ℝ) := by
    have hdiff : (subFinset E.submodule d \ β.support).card = T - t := by
      rw [Finset.card_sdiff_of_subset hβ_sub]
      have hc : (subFinset E.submodule d).card = T := by
        rw [card_subFinset, E.finrank_submodule, ← qBinom_symm q (Nat.le_succ d),
          show d + 1 - d = 1 by omega, ← qInt_eq_qBinom]
      rw [hc]
    have hle_nat : T - t ≤ (β - c • boundaryMap (d + 1) (basisChain E)).support.card := by
      rw [← hdiff]; exact Finset.card_le_card hT_sub
    have hle_real : ((T - t : ℕ) : ℝ) ≤
        ((β - c • boundaryMap (d + 1) (basisChain E)).support.card : ℝ) := by
      exact_mod_cast hle_nat
    rw [Nat.cast_sub ht_le_T] at hle_real
    exact hle_real.trans hcorr_le
  let δ := α.support.card - T
  have hδ_eq : (δ : ℝ) = (α.support.card : ℝ) - (T : ℝ) := by
    rw [Nat.cast_sub hTge]
  have hs_le_δ : (1 - η) * (s : ℝ) ≤ (δ : ℝ) := by
    have htsR : (t : ℝ) + (s : ℝ) = (α.support.card : ℝ) := by exact_mod_cast hts_eq
    linarith
  let ζ : Chain Fq K V d := α - c • boundaryMap (d + 1) (basisChain E)
  have hζ_eq : ζ = (β - c • boundaryMap (d + 1) (basisChain E)) + γ := by
    simp only [ζ, γ]; abel
  have hζ_card : (ζ.support.card : ℝ) ≤ (1 + η) * (s : ℝ) := by
    have hnat : ζ.support.card ≤
        (β - c • boundaryMap (d + 1) (basisChain E)).support.card + γ.support.card := by
      rw [hζ_eq]
      exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
    have hreal : (ζ.support.card : ℝ) ≤
        ((β - c • boundaryMap (d + 1) (basisChain E)).support.card : ℝ) + (s : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hδ_lt : (δ : ℝ) < (1 - 10 / (q : ℝ)) * (T : ℝ) := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hζ_lt_T : (ζ.support.card : ℝ) < (T : ℝ) := by
    have hmul1 : (1 - η) * (ζ.support.card : ℝ) ≤ (1 + η) * (δ : ℝ) := by
      calc (1 - η) * (ζ.support.card : ℝ)
          ≤ (1 - η) * ((1 + η) * (s : ℝ)) := mul_le_mul_of_nonneg_left hζ_card h1mη_pos.le
        _ = (1 + η) * ((1 - η) * (s : ℝ)) := by ring
        _ ≤ (1 + η) * (δ : ℝ) := mul_le_mul_of_nonneg_left hs_le_δ (by linarith)
    have hmul2 : (1 + η) * (δ : ℝ) < (1 + η) * ((1 - 10 / (q : ℝ)) * (T : ℝ)) :=
      mul_lt_mul_of_pos_left hδ_lt (by linarith)
    have hmul3 : (1 + η) * ((1 - 10 / (q : ℝ)) * (T : ℝ)) < (1 - η) * (T : ℝ) := by
      have h1 := one_add_mul_one_sub_ten_div_lt (by omega : 1 ≤ q) hη0 hη_lt
      calc (1 + η) * ((1 - 10 / (q : ℝ)) * (T : ℝ))
          = ((1 + η) * (1 - 10 / (q : ℝ))) * (T : ℝ) := by ring
        _ < (1 - η) * (T : ℝ) := mul_lt_mul_of_pos_right h1 hTR
    exact lt_of_mul_lt_mul_left (hmul1.trans_lt (hmul2.trans hmul3)) h1mη_pos.le
  have hζ_nat_lt : ζ.support.card < T := by exact_mod_cast hζ_lt_T
  have hζ_cyc : ζ ∈ cycles Fq K V d :=
    (cycles Fq K V d).sub_mem hα
      ((cycles Fq K V d).smul_mem c (boundaryMap_basisChain_mem_cycles hq E))
  have hζ0 : ζ = 0 := by
    by_contra hne
    have hge := cycle_support_ge_of_three_le (by omega : 3 ≤ d) hq hne hζ_cyc
    exact absurd hge (not_le_of_gt hζ_nat_lt)
  exact ⟨E, c, hc0, sub_eq_zero.mp hζ0⟩

/-- Specialization of `gap_stability` to the coordinate space $\mathbb{F}_q^n$. -/
theorem gap_stability_fin {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] {n d : ℕ}
    (hd : 4 ≤ d) (hn : d + 1 ≤ n) (hq : (Nat.card Fq : K) + 1 = 0)
    {α : Chain Fq K (Fin n → Fq) d} (hα0 : α ≠ 0) (hα : α ∈ cycles Fq K (Fin n → Fq) d)
    (hcard : (α.support.card : ℝ) <
      (2 - 10 / (Nat.card Fq : ℝ)) * (cycleGirth Fq K (Fin n → Fq) d : ℝ)) :
    ∃ (E : Grassmannian Fq (d + 1) (Fin n → Fq)) (c : K),
      c ≠ 0 ∧ α = c • boundaryMap (d + 1) (basisChain E) :=
  gap_stability hd (by rw [Module.finrank_fin_fun]; exact hn) hq hα0 hα hcard

end GapStabilityTheorem

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Coordinate $5$-space $\mathrm{span}\{e_0, \dots, e_4\} \le \mathbb{F}_{11}^6$. -/
noncomputable def gapWitnessSubspace : Grassmannian (ZMod 11) 5 (Fin 6 → ZMod 11) :=
  ⟨Submodule.span (ZMod 11) (Set.range fun i : Fin 5 ↦ Pi.single i.castSucc 1), by
    refine ⟨inferInstance, ?_⟩
    have hli : LinearIndependent (ZMod 11) (fun i : Fin 5 ↦ (Pi.single i.castSucc 1 :
        Fin 6 → ZMod 11)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congr_fun hc i.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.castSucc_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply] at hi
      exact hi
    rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- Concrete $4$-cycle $2 \, \partial_5[E]$ in $\mathbb{F}_{11}^6$ over $K = \mathbb{F}_3$. -/
noncomputable def gapWitnessCycle : Chain (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 :=
  (2 : ZMod 3) • boundaryMap 5 (basisChain gapWitnessSubspace)

/-- Intended-domain witness verifying that all hypotheses of `gap_stability_fin` are jointly
inhabited at $q = 11$, $K = \mathbb{F}_3$, $d = 4$, $n = 6$ (with $E < \mathbb{F}_{11}^6$),
yielding $E$ and $c \in \mathbb{F}_3^\times$. -/
theorem gap_stability_witness :
    (Nat.card (ZMod 11) : ZMod 3) + 1 = 0 ∧
      gapWitnessCycle ≠ 0 ∧
      gapWitnessCycle ∈ cycles (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 ∧
      (gapWitnessCycle.support.card : ℝ) <
        (2 - 10 / (Nat.card (ZMod 11) : ℝ)) *
          (cycleGirth (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 : ℝ) ∧
      ∃ (E : Grassmannian (ZMod 11) 5 (Fin 6 → ZMod 11)) (c : ZMod 3),
        c ≠ 0 ∧ gapWitnessCycle = c • boundaryMap 5 (basisChain E) := by
  have hq : (Nat.card (ZMod 11) : ZMod 3) + 1 = 0 := by
    rw [Nat.card_zmod]; decide
  have hc2 : (2 : ZMod 3) ≠ 0 := by decide
  have hbd_cyc : boundaryMap 5 (basisChain gapWitnessSubspace :
      Chain (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 5) ∈
      cycles (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 :=
    boundaryMap_basisChain_mem_cycles hq gapWitnessSubspace
  have hcyc : gapWitnessCycle ∈ cycles (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 :=
    (cycles (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4).smul_mem 2 hbd_cyc
  have hsupp_eq : gapWitnessCycle.support =
      (boundaryMap 5 (basisChain gapWitnessSubspace :
        Chain (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 5)).support :=
    Finsupp.support_smul_eq hc2
  have hcard_eq : gapWitnessCycle.support.card = qInt (Nat.card (ZMod 11)) 5 := by
    rw [hsupp_eq, boundaryMap_basisChain_support_card]
  have hne0 : gapWitnessCycle ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, ← Finset.card_pos, hcard_eq]
    exact qInt_pos _ (by decide)
  have hgirth : cycleGirth (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 =
      qInt (Nat.card (ZMod 11)) 5 := by
    have hc := (cycleGirth_fin_classification (Fq := ZMod 11) (K := ZMod 3)
      hq (by decide : 1 ≤ 4) (by decide : 4 < 6)).1
    simpa using hc
  have hlt : (gapWitnessCycle.support.card : ℝ) <
      (2 - 10 / (Nat.card (ZMod 11) : ℝ)) *
        (cycleGirth (ZMod 11) (ZMod 3) (Fin 6 → ZMod 11) 4 : ℝ) := by
    rw [hcard_eq, hgirth, Nat.card_zmod]
    have hpos : (0 : ℝ) < (qInt 11 5 : ℝ) := Nat.cast_pos.mpr (qInt_pos 11 (by decide))
    nlinarith [show (1 : ℝ) < 2 - 10 / (11 : ℝ) by norm_num]
  exact ⟨hq, hne0, hcyc, hlt, gap_stability_fin (by decide) (by decide) hq hne0 hcyc hlt⟩

end NonVacuityWitness

end Papers.arxiv_2608_07683

end
