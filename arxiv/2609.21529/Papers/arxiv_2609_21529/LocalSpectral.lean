module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Local Spectral Exclusion for `arXiv:2609.21529`

Formalization of the local spectral exclusion lemma in Section 2.2 ("Spectral Properties") of
*Spectral Extremal Graphs without a $K_k$-Factor* (`arXiv:2609.21529`):

- **Local spectral exclusion**: if $k \ge 3$, $m \ge 2k - 1$, $|V| = km$, $\delta(G) \ge k - 1$,
  and some vertex $v$ lies in no $k$-clique of $G$, then
  `G.adjSpectralRadius < ((k * m : ℕ) : ℝ) - 2`.

## Main declarations

- `Papers.arxiv_2609_21529.adjSpectralRadius_lt_sub_two_of_forall_not_mem_isNClique`
- `Papers.arxiv_2609_21529.adjSpectralRadius_lt_sub_two_of_minDegree`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`):
- Section 2.2 (`main-15.tex:328-539`): `Lemma \ref{lem:local-spectral-exclusion}`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2609_21529

/-! ### Local Spectral Exclusion -/

section LocalSpectralExclusion

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hexp :
      2 * ((#s : ℝ) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, g i) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        (#s : ℝ) * g i ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i _ ↦ by
      have hc : ∑ j ∈ s, (g i - g j) ^ 2 = ∑ j ∈ s, ((g i ^ 2 - 2 * g i * g j) + g j ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : (∑ x ∈ s, 2 * g x * ∑ j ∈ s, g j) = 2 * (∑ i ∈ s, g i) * ∑ j ∈ s, g j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    ring
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, g i ≤ Real.sqrt (#s : ℝ) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hcs := sq_sum_le_card_mul_sum_sq_real s g
  rw [← Real.sqrt_mul (Nat.cast_nonneg #s)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma cliqueFree_induce_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {v : V}
    (hv : ∀ s : Finset V, G.IsNClique k s → v ∉ s) :
    (G.induce (G.neighborFinset v : Set V)).CliqueFree (k - 2 + 1) := by
  classical
  intro T hT
  let s : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_notMem : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x _ hxv
    have hx : (x : V) ∈ G.neighborFinset v := x.2
    rw [hxv] at hx
    exact G.notMem_neighborFinset_self v hx
  have hs_card : s.card = k := by
    simp only [s, Finset.card_insert_of_notMem hv_notMem, Finset.card_map, hT.card_eq]
    omega
  have hs_cliq : G.IsClique (s : Set V) := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hx hy
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · rcases hy with rfl | ⟨b, hb, rfl⟩
      · exact absurd rfl hxy
      · exact (mem_neighborFinset G x b.1).mp b.2
    · rcases hy with rfl | ⟨b, hb, rfl⟩
      · exact ((mem_neighborFinset G y a.1).mp a.2).symm
      · exact hT.isClique ha hb fun hab ↦ hxy (congrArg Subtype.val hab)
  exact hv s ⟨hs_cliq, hs_card⟩ (Finset.mem_insert_self v _)

private lemma split_sum_insert_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (D S : Finset V) (hvD : v ∉ D) (hS : S = Finset.univ \ insert v D) (f : V → ℝ) :
    ∑ u : V, f u = f v + (∑ u ∈ D, f u) + ∑ u ∈ S, f u := by
  have hdisj : Disjoint (insert v D) S := by
    rw [hS]
    exact disjoint_sdiff_self_right
  have huniv : (Finset.univ : Finset V) = insert v D ∪ S := by
    rw [hS]
    ext u
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
      true_and, true_iff]
    tauto
  calc ∑ u : V, f u
      = ∑ u ∈ insert v D ∪ S, f u := by rw [← huniv]
    _ = (∑ u ∈ insert v D, f u) + ∑ u ∈ S, f u := Finset.sum_union hdisj
    _ = f v + (∑ u ∈ D, f u) + ∑ u ∈ S, f u := by rw [Finset.sum_insert hvD]

private lemma adjSpectralRadius_le_partition_quad {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {v : V}
    (hv : ∀ s : Finset V, G.IsNClique k s → v ∉ s)
    {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_unit : x ⬝ᵥ x = 1) :
    let D := G.neighborFinset v
    let S := by classical exact Finset.univ \ insert v D
    let a := x v
    let b := Real.sqrt (∑ u ∈ D, x u ^ 2)
    let c := Real.sqrt (∑ u ∈ S, x u ^ 2)
    let d : ℝ := D.card
    let s : ℝ := S.card
    let r : ℝ := (k - 2 : ℕ)
    a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      G.adjSpectralRadius ≤
        (1 - 1 / r) * d * b ^ 2 + 2 * a * Real.sqrt d * b +
          2 * Real.sqrt (d * s) * b * c + (s - 1) * c ^ 2 := by
  classical
  intro D S a b c d s r
  have hvD : v ∉ D := G.notMem_neighborFinset_self v
  have hS_def : S = Finset.univ \ insert v D := rfl
  have hb_sq : b ^ 2 = ∑ u ∈ D, x u ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ sq_nonneg (x u))
  have hc_sq : c ^ 2 = ∑ u ∈ S, x u ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ sq_nonneg (x u))
  have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    rw [hb_sq, hc_sq]
    have hsplit := split_sum_insert_sdiff v D S hvD hS_def (fun u ↦ x u ^ 2)
    have hx_dot : ∑ u : V, x u ^ 2 = x ⬝ᵥ x := by
      simp only [dotProduct, sq]
    linarith [hx_dot, hx_unit]
  refine ⟨hsum_sq, ?_⟩
  have hρ_eq : G.adjSpectralRadius = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
  have hquad_expand :
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        ∑ u : V, ∑ w : V, G.adjMatrix ℝ u w * x u * x w := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  let rowSum : V → ℝ := fun u ↦ ∑ w : V, G.adjMatrix ℝ u w * x u * x w
  have hrow_v :
      rowSum v = a * ∑ w ∈ D, x w := by
    dsimp only [rowSum]
    rw [split_sum_insert_sdiff v D S hvD hS_def (fun w ↦ G.adjMatrix ℝ v w * x v * x w)]
    have hvv : G.adjMatrix ℝ v v * x v * x v = 0 := by simp
    have hvD_sum : ∑ w ∈ D, G.adjMatrix ℝ v w * x v * x w = a * ∑ w ∈ D, x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
      simp [adjMatrix_apply, hadj, a, mul_comm]
    have hvS_sum : ∑ w ∈ S, G.adjMatrix ℝ v w * x v * x w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hnot : ¬ G.Adj v w := by
        intro hadj
        have hwD : w ∈ D := (mem_neighborFinset G v w).mpr hadj
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hwD)
      simp [adjMatrix_apply, hnot]
    rw [hvv, hvD_sum, hvS_sum, zero_add, add_zero]
  have hrow_D :
      ∑ u ∈ D, rowSum u =
        (∑ u ∈ D, x u * a) +
          (∑ u ∈ D, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w) +
          (∑ u ∈ D, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w) := by
    have hterm : ∀ u ∈ D,
        rowSum u =
          x u * a + (∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w) +
            ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w := fun u hu ↦ by
      dsimp only [rowSum]
      rw [split_sum_insert_sdiff v D S hvD hS_def (fun w ↦ G.adjMatrix ℝ u w * x u * x w)]
      have hadj : G.Adj u v := ((mem_neighborFinset G v u).mp hu).symm
      simp [adjMatrix_apply, hadj, a]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hrow_S :
      ∑ u ∈ S, rowSum u =
        (∑ u ∈ S, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w) +
          ∑ u ∈ S, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w := by
    have hterm : ∀ u ∈ S,
        rowSum u =
          (∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w) +
            ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w := fun u hu ↦ by
      dsimp only [rowSum]
      rw [split_sum_insert_sdiff v D S hvD hS_def (fun w ↦ G.adjMatrix ℝ u w * x u * x w)]
      have hnot : ¬ G.Adj u v := by
        intro hadj
        have huD : u ∈ D := (mem_neighborFinset G v u).mpr hadj.symm
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem huD)
      simp [adjMatrix_apply, hnot]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hWD_le : ∑ u ∈ D, x u ≤ Real.sqrt d * b := by
    simpa only [d, b] using sum_le_sqrt_card_mul_sqrt_sum_sq D x
  have hWS_le : ∑ u ∈ S, x u ≤ Real.sqrt s * c := by
    simpa only [s, c] using sum_le_sqrt_card_mul_sqrt_sum_sq S x
  have hDD_le :
      ∑ u ∈ D, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w ≤ (1 - 1 / r) * d * b ^ 2 := by
    let GD : SimpleGraph D := G.induce (D : Set V)
    let xD : D → ℝ := fun u ↦ x u.1
    have hxD_nn : ∀ u : D, 0 ≤ xD u := fun u ↦ hx_nn u.1
    have hcf : GD.CliqueFree ((k - 2) + 1) := cliqueFree_induce_neighborFinset hk hv
    have hr1 : 1 ≤ k - 2 := by omega
    have hms := hcf.dotProduct_adjMatrix_mulVec_le hr1 hxD_nn
    have hdot_eq :
        xD ⬝ᵥ (GD.adjMatrix ℝ *ᵥ xD) = ∑ u ∈ D, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_coe_sort D fun u ↦ ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_coe_sort D fun w ↦ G.adjMatrix ℝ u.1 w * x u.1 * x w]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [GD, adjMatrix_apply, induce_adj, xD]
      ring
    have hsum_xD : (∑ u : D, xD u) = ∑ u ∈ D, x u :=
      Finset.sum_coe_sort D (fun u ↦ x u)
    have hsq_le : (∑ u ∈ D, x u) ^ 2 ≤ d * b ^ 2 := by
      rw [hb_sq]
      exact sq_sum_le_card_mul_sum_sq_real D x
    have hcoeff_nn : 0 ≤ 1 - 1 / r := by
      have hr_pos : (1 : ℝ) ≤ r := by
        dsimp only [r]
        exact_mod_cast hr1
      have hdiv : 1 / r ≤ 1 := div_le_one_of_le₀ hr_pos (by positivity)
      linarith
    rw [hdot_eq, hsum_xD] at hms
    calc ∑ u ∈ D, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w
        ≤ (1 - 1 / r) * (∑ u ∈ D, x u) ^ 2 := hms
      _ ≤ (1 - 1 / r) * (d * b ^ 2) := mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
      _ = (1 - 1 / r) * d * b ^ 2 := by ring
  have hDS_le :
      ∑ u ∈ D, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w ≤ Real.sqrt (d * s) * b * c := by
    have h1 :
        ∑ u ∈ D, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w ≤
          (∑ u ∈ D, x u) * ∑ w ∈ S, x w := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
      have hA_le : G.adjMatrix ℝ u w ≤ 1 := by
        simp only [adjMatrix_apply]
        split_ifs <;> norm_num
      have hxu_nn : 0 ≤ x u * x w := mul_nonneg (hx_nn u) (hx_nn w)
      calc G.adjMatrix ℝ u w * x u * x w
          = G.adjMatrix ℝ u w * (x u * x w) := by ring
        _ ≤ 1 * (x u * x w) := mul_le_mul_of_nonneg_right hA_le hxu_nn
        _ = x u * x w := one_mul _
    have h2 :
        (∑ u ∈ D, x u) * (∑ w ∈ S, x w) ≤ (Real.sqrt d * b) * (Real.sqrt s * c) :=
      mul_le_mul hWD_le hWS_le (Finset.sum_nonneg fun w _ ↦ hx_nn w)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith [h1.trans h2]
  have hSD_le :
      ∑ u ∈ S, ∑ w ∈ D, G.adjMatrix ℝ u w * x u * x w ≤ Real.sqrt (d * s) * b * c := by
    rw [Finset.sum_comm]
    have heq :
        ∑ w ∈ D, ∑ u ∈ S, G.adjMatrix ℝ u w * x u * x w =
          ∑ w ∈ D, ∑ u ∈ S, G.adjMatrix ℝ w u * x w * x u :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [(G.isSymm_adjMatrix (α := ℝ)).apply u w]
        ring
    rw [heq]
    exact hDS_le
  have hSS_le :
      ∑ u ∈ S, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w ≤ (s - 1) * c ^ 2 := by
    have h1 :
        ∑ u ∈ S, ∑ w ∈ S, G.adjMatrix ℝ u w * x u * x w ≤
          ∑ u ∈ S, ∑ w ∈ S, (x u * x w - if u = w then x u ^ 2 else 0) := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
      by_cases huw : u = w
      · subst huw
        simp [sq]
      · have hA_le : G.adjMatrix ℝ u w ≤ 1 := by
          simp only [adjMatrix_apply]
          split_ifs <;> norm_num
        have hxu_nn : 0 ≤ x u * x w := mul_nonneg (hx_nn u) (hx_nn w)
        simp only [huw, ↓reduceIte, sub_zero]
        calc G.adjMatrix ℝ u w * x u * x w
            = G.adjMatrix ℝ u w * (x u * x w) := by ring
          _ ≤ 1 * (x u * x w) := mul_le_mul_of_nonneg_right hA_le hxu_nn
          _ = x u * x w := one_mul _
    have h2 :
        ∑ u ∈ S, ∑ w ∈ S, (x u * x w - if u = w then x u ^ 2 else 0) =
          (∑ u ∈ S, x u) ^ 2 - ∑ u ∈ S, x u ^ 2 := by
      simp only [Finset.sum_sub_distrib]
      rw [← Finset.sum_mul_sum, sq]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    have h3 : (∑ u ∈ S, x u) ^ 2 - ∑ u ∈ S, x u ^ 2 ≤ (s - 1) * c ^ 2 := by
      rw [← hc_sq]
      have hcs := sq_sum_le_card_mul_sum_sq_real S x
      rw [← hc_sq] at hcs
      change (∑ u ∈ S, x u) ^ 2 ≤ s * c ^ 2 at hcs
      linarith
    exact (h1.trans_eq h2).trans h3
  have haD_le : a * ∑ w ∈ D, x w ≤ a * (Real.sqrt d * b) :=
    mul_le_mul_of_nonneg_left hWD_le (hx_nn v)
  have hDa_eq : ∑ u ∈ D, x u * a = a * ∑ u ∈ D, x u := by
    rw [← Finset.sum_mul, mul_comm]
  rw [hρ_eq, hquad_expand]
  change ∑ u : V, rowSum u ≤ _
  rw [split_sum_insert_sdiff v D S hvD hS_def rowSum, hrow_v, hrow_D, hrow_S, hDa_eq]
  linarith

private lemma local_spectral_exclusion_case_zero {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    {d_nat : ℕ} (hd_eq : d_nat = k * m - 1) (ρ a b : ℝ) (hρ_nn : 0 ≤ ρ)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hquad : ρ ≤ (1 - 1 / ((k - 2 : ℕ) : ℝ)) * (d_nat : ℝ) * b ^ 2 +
      2 * a * Real.sqrt (d_nat : ℝ) * b) :
    ρ < ((k * m : ℕ) : ℝ) - 2 := by
  let r_nat := k - 2
  have hr1 : 1 ≤ r_nat := by omega
  have hr_pos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr1
  have hm1 : 1 ≤ m := by omega
  have hkm1 : 1 ≤ k * m := by nlinarith
  have hd_ge : 2 * r_nat + 1 ≤ d_nat := by
    have hkm : k * (2 * k - 1) ≤ k * m := Nat.mul_le_mul_left k hm
    have hk2 : 2 * k - 3 ≤ k * (2 * k - 1) - 1 := by
      have hmul3 : 3 * (2 * k - 1) ≤ k * (2 * k - 1) := Nat.mul_le_mul_right _ hk
      omega
    omega
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by
    have : 1 ≤ d_nat := by omega
    exact Nat.cast_pos.mpr this
  let d : ℝ := d_nat
  let r : ℝ := r_nat
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let μ : ℝ := 1 - 1 / r
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, Real.sqrt d], ![Real.sqrt d, μ * d]]
  have hB₀ : B₀.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
  let v₀ : Fin 2 → ℝ := ![a, b]
  have hv₀_unit : v₀ ⬝ᵥ v₀ = 1 := by
    simp only [v₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hab]
  have hv₀_quad :
      v₀ ⬝ᵥ (B₀ *ᵥ v₀) = μ * d * b ^ 2 + 2 * a * Real.sqrt d * b := by
    simp only [v₀, B₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hρ_le_max : ρ ≤ hB₀.maxEigenvalue := by
    have hray := hB₀.dotProduct_mulVec_le_maxEigenvalue_mul v₀
    rw [hv₀_unit, mul_one, hv₀_quad] at hray
    exact hquad.trans hray
  set lam : ℝ := hB₀.maxEigenvalue
  have hlam_nn : 0 ≤ lam := hρ_nn.trans hρ_le_max
  obtain ⟨w, hw_unit, hBw⟩ := hB₀.exists_unit_eigenvector_maxEigenvalue
  have hw0 : Real.sqrt d * w 1 = lam * w 0 := by
    have h0 := congrFun hBw 0
    simpa [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hw1 : Real.sqrt d * w 0 + μ * d * w 1 = lam * w 1 := by
    have h1 := congrFun hBw 1
    simpa [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hw1_ne : w 1 ≠ 0 := by
    intro hw1_0
    rw [hw1_0, mul_zero] at hw0
    have hw0_0 : w 0 = 0 := by
      rcases mul_eq_zero.mp hw0.symm with hlam0 | hw0'
      · rw [hlam0, zero_mul, hw1_0, mul_zero, add_zero] at hw1
        exact (mul_eq_zero.mp hw1).resolve_left (Real.sqrt_pos.mpr hd_pos).ne'
      · exact hw0'
    simp only [dotProduct, Fin.sum_univ_two, hw0_0, hw1_0, mul_zero, add_zero, zero_ne_one]
      at hw_unit
  have hroot : lam ^ 2 - μ * d * lam - d = 0 := by
    have hmul : (lam ^ 2 - μ * d * lam - d) * w 1 = 0 := by
      have hdsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      calc (lam ^ 2 - μ * d * lam - d) * w 1
          = lam * (lam * w 1) - μ * d * (lam * w 1) - d * w 1 := by ring
        _ = lam * (Real.sqrt d * w 0 + μ * d * w 1) - μ * d * (lam * w 1) - d * w 1 := by
            rw [← hw1]
        _ = Real.sqrt d * (lam * w 0) - d * w 1 := by ring
        _ = Real.sqrt d * (Real.sqrt d * w 1) - d * w 1 := by rw [hw0]
        _ = (Real.sqrt d * Real.sqrt d - d) * w 1 := by ring
        _ = 0 := by rw [hdsq, sub_self, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_right hw1_ne
  have hphi_pos : 0 < (d - 1) ^ 2 - μ * d * (d - 1) - d := by
    have hnum_pos : (0 : ℝ) < d ^ 2 - (2 * r + 1) * d + r := by
      have hle : 2 * r + 1 ≤ d := by
        dsimp only [d, r]
        exact_mod_cast hd_ge
      nlinarith
    have hid :
        (d - 1) ^ 2 - μ * d * (d - 1) - d = (d ^ 2 - (2 * r + 1) * d + r) / r := by
      dsimp only [μ]
      field_simp [hr_ne]
      ring
    rw [hid]
    exact div_pos hnum_pos hr_pos
  have hlam_lt : lam < d - 1 := by
    by_contra hge
    push Not at hge
    have hdiff_factor :
        (lam ^ 2 - μ * d * lam - d) - ((d - 1) ^ 2 - μ * d * (d - 1) - d) =
          (lam - (d - 1)) * (lam + (d - 1) - μ * d) := by
      ring
    have hμ_le : μ ≤ 1 := by
      dsimp only [μ]
      have : 0 ≤ 1 / r := by positivity
      linarith
    have hd_ge3 : (3 : ℝ) ≤ d := by
      have : 3 ≤ d_nat := by omega
      dsimp only [d]
      exact_mod_cast this
    have hsecond : 0 < lam + (d - 1) - μ * d := by
      nlinarith
    have hprod_nn : 0 ≤ (lam - (d - 1)) * (lam + (d - 1) - μ * d) :=
      mul_nonneg (sub_nonneg.mpr hge) hsecond.le
    linarith
  have hd_sub_eq : d - 1 = ((k * m : ℕ) : ℝ) - 2 := by
    have hc : (d_nat : ℝ) = ((k * m : ℕ) : ℝ) - 1 := by
      rw [hd_eq, Nat.cast_sub hkm1, Nat.cast_one]
    dsimp only [d]
    linarith
  linarith

private lemma local_spectral_exclusion_case_pos {k m d_nat s_nat : ℕ} (hk : 3 ≤ k)
    (hm : 2 * k - 1 ≤ m) (hd_ge : k - 1 ≤ d_nat) (hs_ge : 1 ≤ s_nat)
    (hsum_nat : 1 + d_nat + s_nat = k * m) (ρ a b c : ℝ) (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hquad : ρ ≤ (1 - 1 / ((k - 2 : ℕ) : ℝ)) * (d_nat : ℝ) * b ^ 2 +
      2 * a * Real.sqrt (d_nat : ℝ) * b +
      2 * Real.sqrt ((d_nat : ℝ) * (s_nat : ℝ)) * b * c + ((s_nat : ℝ) - 1) * c ^ 2) :
    ρ < ((k * m : ℕ) : ℝ) - 2 := by
  let r_nat := k - 2
  have hr1 : 1 ≤ r_nat := by omega
  have hr_pos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr1
  have hd_ge_r1 : r_nat + 1 ≤ d_nat := by omega
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by
    have : 1 ≤ d_nat := by omega
    exact Nat.cast_pos.mpr this
  have hs_pos : (0 : ℝ) < (s_nat : ℝ) := Nat.cast_pos.mpr hs_ge
  let d : ℝ := d_nat
  let s : ℝ := s_nat
  let r : ℝ := r_nat
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hd_nn : 0 ≤ d := hd_pos.le
  have hs_nn : 0 ≤ s := hs_pos.le
  let θ : ℝ := d + s - 1
  let μ : ℝ := 1 - 1 / r
  have hθ_eq : θ = ((k * m : ℕ) : ℝ) - 2 := by
    have hcast : 1 + d + s = ((k * m : ℕ) : ℝ) := by
      dsimp only [d, s]
      exact_mod_cast hsum_nat
    dsimp only [θ]
    linarith
  have hθ_gt : r * (r + 1) < θ := by
    have hkm : (r_nat + 2) * (2 * r_nat + 3) ≤ k * m := by
      have hk_eq : k = r_nat + 2 := by omega
      have hm' : 2 * r_nat + 3 ≤ m := by omega
      rw [hk_eq]
      exact Nat.mul_le_mul_left _ hm'
    have hkm_real : (r + 2) * (2 * r + 3) ≤ ((k * m : ℕ) : ℝ) := by
      dsimp only [r]
      exact_mod_cast hkm
    rw [hθ_eq]
    nlinarith
  have hθ_pos : 0 < θ := lt_trans (by nlinarith) hθ_gt
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  let Δ₀ : ℝ := d / r - 1 - d / θ
  have hΔ₀_pos : 0 < Δ₀ := by
    have hr1_real : r + 1 ≤ d := by
      dsimp only [r, d]
      exact_mod_cast hd_ge_r1
    have hdr_pos : 0 < d - r := by linarith
    have hnum : 0 < (d - r) * θ - d * r := by
      have h1 : (d - r) * (r * (r + 1)) < (d - r) * θ :=
        mul_lt_mul_of_pos_left hθ_gt hdr_pos
      have h3 : 0 ≤ r ^ 2 * (d - (r + 1)) := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1_real)
      nlinarith
    have hid : Δ₀ = ((d - r) * θ - d * r) / (r * θ) := by
      dsimp only [Δ₀]
      field_simp [hr_ne, hθ_ne]
    rw [hid]
    exact div_pos hnum (mul_pos hr_pos hθ_pos)
  let denom : ℝ := s + d / θ
  have hdenom_pos : 0 < denom := add_pos hs_pos (div_pos hd_pos hθ_pos)
  have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
  let η : ℝ := Δ₀ / (2 * denom)
  have hη_pos : 0 < η := div_pos hΔ₀_pos (mul_pos two_pos hdenom_pos)
  have hη_bound : η * denom < Δ₀ := by
    have hcalc : η * denom = Δ₀ / 2 := by
      dsimp only [η]
      field_simp [hdenom_ne]
    rw [hcalc]
    exact half_lt_self hΔ₀_pos
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![0, Real.sqrt d, 0],
      ![Real.sqrt d, μ * d, Real.sqrt (d * s)],
      ![0, Real.sqrt (d * s), s - 1]]
  have hB_symm : B.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  have hB_nn : ∀ i j : Fin 3, 0 ≤ B i j := by
    have hμ_nn : 0 ≤ μ := by
      have hr1_real : (1 : ℝ) ≤ r := by
        dsimp only [r]
        exact_mod_cast hr1
      dsimp only [μ]
      have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1_real hr_pos.le
      linarith
    have hs1_nn : 0 ≤ s - 1 := by
      have hs1_real : (1 : ℝ) ≤ s := by
        dsimp only [s]
        exact_mod_cast hs_ge
      linarith
    intro i j
    match i, j with
    | 0, 0 | 0, 2 | 2, 0 => exact le_rfl
    | 0, 1 | 1, 0 => exact Real.sqrt_nonneg d
    | 1, 1 => exact mul_nonneg hμ_nn hd_nn
    | 1, 2 | 2, 1 => exact Real.sqrt_nonneg (d * s)
    | 2, 2 => exact hs1_nn
  let v₃ : Fin 3 → ℝ := ![a, b, c]
  have hv₃_unit : v₃ ⬝ᵥ v₃ = 1 := by
    simp only [v₃, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [habc]
  have hv₃_quad :
      v₃ ⬝ᵥ (B *ᵥ v₃) =
        μ * d * b ^ 2 + 2 * a * Real.sqrt d * b +
          2 * Real.sqrt (d * s) * b * c + (s - 1) * c ^ 2 := by
    simp only [v₃, B, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hρ_le_max : ρ ≤ hB_symm.maxEigenvalue := by
    have hray := hB_symm.dotProduct_mulVec_le_maxEigenvalue_mul v₃
    rw [hv₃_unit, mul_one, hv₃_quad] at hray
    exact hquad.trans hray
  let z : Fin 3 → ℝ := ![(1 + η) * Real.sqrt d / θ, 1, (1 + η) * Real.sqrt (s / d)]
  have hz_pos : ∀ i : Fin 3, 0 < z i := fun i ↦ by
    match i with
    | 0 => exact div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr hd_pos)) hθ_pos
    | 1 => exact one_pos
    | 2 => exact mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos hs_pos hd_pos))
  have hBz0 : (B *ᵥ z) 0 = Real.sqrt d := by
    simp [B, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hBz1 :
      (B *ᵥ z) 1 =
        Real.sqrt d * ((1 + η) * Real.sqrt d / θ) + μ * d +
          Real.sqrt (d * s) * ((1 + η) * Real.sqrt (s / d)) := by
    simp [B, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hBz2 :
      (B *ᵥ z) 2 = Real.sqrt (d * s) + (s - 1) * ((1 + η) * Real.sqrt (s / d)) := by
    simp [B, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz0_eq : z 0 = (1 + η) * Real.sqrt d / θ := rfl
  have hz1_eq : z 1 = 1 := rfl
  have hz2_eq : z 2 = (1 + η) * Real.sqrt (s / d) := rfl
  have hBz_lt0 : (B *ᵥ z) 0 < θ * z 0 := by
    rw [hBz0, hz0_eq]
    have hθz0 : θ * ((1 + η) * Real.sqrt d / θ) = (1 + η) * Real.sqrt d := by
      field_simp [hθ_ne]
    rw [hθz0]
    have : 0 < η * Real.sqrt d := mul_pos hη_pos (Real.sqrt_pos.mpr hd_pos)
    linarith
  have hBz_lt1 : (B *ᵥ z) 1 < θ * z 1 := by
    rw [hBz1, hz1_eq, mul_one]
    have hterm0 : Real.sqrt d * ((1 + η) * Real.sqrt d / θ) = (1 + η) * d / θ := by
      rw [mul_div_assoc', mul_left_comm, Real.mul_self_sqrt hd_pos.le]
    have hterm2 : Real.sqrt (d * s) * ((1 + η) * Real.sqrt (s / d)) = (1 + η) * s := by
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_div hs_pos.le]
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      calc Real.sqrt d * Real.sqrt s * ((1 + η) * (Real.sqrt s / Real.sqrt d))
          = (1 + η) * (Real.sqrt s * Real.sqrt s) * (Real.sqrt d / Real.sqrt d) := by ring
        _ = (1 + η) * s * 1 := by rw [Real.mul_self_sqrt hs_pos.le, div_self hsd]
        _ = (1 + η) * s := mul_one _
    rw [hterm0, hterm2]
    have hid :
        θ - ((1 + η) * d / θ + μ * d + (1 + η) * s) = Δ₀ - η * denom := by
      dsimp only [θ, μ, Δ₀, denom]
      ring
    linarith
  have hBz_lt2 : (B *ᵥ z) 2 < θ * z 2 := by
    rw [hBz2, hz2_eq]
    have hprod : d * Real.sqrt (s / d) = Real.sqrt (d * s) := by
      rw [Real.sqrt_div hs_pos.le, Real.sqrt_mul hd_pos.le]
      have hsqd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      calc d * (Real.sqrt s / Real.sqrt d)
          = (Real.sqrt d * Real.sqrt d) * (Real.sqrt s / Real.sqrt d) := by rw [hsqd]
        _ = Real.sqrt d * Real.sqrt s := by field_simp [hsd]
    have hdiff :
        θ * ((1 + η) * Real.sqrt (s / d)) -
            (Real.sqrt (d * s) + (s - 1) * ((1 + η) * Real.sqrt (s / d))) =
          η * Real.sqrt (d * s) := by
      calc θ * ((1 + η) * Real.sqrt (s / d)) -
              (Real.sqrt (d * s) + (s - 1) * ((1 + η) * Real.sqrt (s / d)))
          = (1 + η) * (d * Real.sqrt (s / d)) - Real.sqrt (d * s) := by
              dsimp only [θ]; ring
        _ = (1 + η) * Real.sqrt (d * s) - Real.sqrt (d * s) := by rw [hprod]
        _ = η * Real.sqrt (d * s) := by ring
    have hpos : 0 < η * Real.sqrt (d * s) :=
      mul_pos hη_pos (Real.sqrt_pos.mpr (mul_pos hd_pos hs_pos))
    linarith
  have hBz_lt : ∀ i : Fin 3, (B *ᵥ z) i < θ * z i := fun i ↦ by
    match i with
    | 0 => exact hBz_lt0
    | 1 => exact hBz_lt1
    | 2 => exact hBz_lt2
  let θ' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ (B *ᵥ z) i / z i)
  have hθ'_lt : θ' < θ :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (div_lt_iff₀ (hz_pos i)).mpr (hBz_lt i)
  have hBz_le : B *ᵥ z ≤ θ' • z := fun i ↦ by
    have hle : (B *ᵥ z) i / z i ≤ θ' :=
      Finset.le_sup' (fun j : Fin 3 ↦ (B *ᵥ z) j / z j) (Finset.mem_univ i)
    exact (div_le_iff₀ (hz_pos i)).mp hle
  obtain ⟨w, hw_unit, hBw⟩ := hB_symm.exists_unit_eigenvector_maxEigenvalue
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_unit
  let wC : Fin 3 → ℂ := fun i ↦ (w i : ℂ)
  have hwC_ne : wC ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    exact Function.ne_iff.mpr ⟨i₀, by simpa [wC] using hi₀⟩
  have hBwC : (B.map (↑) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ wC =
      (hB_symm.maxEigenvalue : ℂ) • wC := by
    ext i
    simpa [wC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBw i)
  have hnorm_le : ‖(hB_symm.maxEigenvalue : ℂ)‖ ≤ θ' :=
    Matrix.norm_le_of_mulVec_le_smul hB_nn hz_pos hBz_le hwC_ne hBwC
  have hmax_le : hB_symm.maxEigenvalue ≤ θ' :=
    (le_abs_self hB_symm.maxEigenvalue).trans
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_le)
  linarith [hρ_le_max, hmax_le, hθ'_lt, hθ_eq]

/-- Local spectral exclusion: for integers `k ≥ 3` and `m ≥ 2 * k - 1`, if `G` is a graph of
order `n = k * m` with `∀ u : V, k - 1 ≤ G.degree u` and there exists a vertex `v` contained in
no `k`-clique of `G`, then `G.adjSpectralRadius < ((k * m : ℕ) : ℝ) - 2`. -/
theorem adjSpectralRadius_lt_sub_two_of_forall_not_mem_isNClique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hdeg : ∀ u : V, k - 1 ≤ G.degree u)
    {v : V} (hv : ∀ s : Finset V, G.IsNClique k s → v ∉ s) :
    G.adjSpectralRadius < ((k * m : ℕ) : ℝ) - 2 := by
  classical
  have : Nonempty V := ⟨v⟩
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  let D : Finset V := G.neighborFinset v
  let S : Finset V := Finset.univ \ insert v D
  have hvD : v ∉ D := G.notMem_neighborFinset_self v
  have hd_eq : D.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hD_le : D.card + 1 ≤ k * m := by
    rw [← Finset.card_insert_of_notMem hvD, ← hcard]
    exact Finset.card_le_univ (insert v D)
  have hsum_nat : 1 + D.card + S.card = k * m := by
    have hcard_ins : (insert v D).card = D.card + 1 := Finset.card_insert_of_notMem hvD
    have hsub : insert v D ⊆ Finset.univ := Finset.subset_univ _
    have hs_card : S.card = k * m - (D.card + 1) := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard, hcard_ins]
    omega
  have hpack := adjSpectralRadius_le_partition_quad hk hv hx_nn hx_eig hx_unit
  have hunit :
      x v ^ 2 + Real.sqrt (∑ u ∈ D, x u ^ 2) ^ 2 +
          Real.sqrt (∑ u ∈ S, x u ^ 2) ^ 2 = 1 :=
    hpack.1
  have hquad :
      G.adjSpectralRadius ≤
        (1 - 1 / ((k - 2 : ℕ) : ℝ)) * (D.card : ℝ) *
            Real.sqrt (∑ u ∈ D, x u ^ 2) ^ 2 +
          2 * x v * Real.sqrt (D.card : ℝ) * Real.sqrt (∑ u ∈ D, x u ^ 2) +
          2 * Real.sqrt ((D.card : ℝ) * (S.card : ℝ)) *
            Real.sqrt (∑ u ∈ D, x u ^ 2) * Real.sqrt (∑ u ∈ S, x u ^ 2) +
          ((S.card : ℝ) - 1) * Real.sqrt (∑ u ∈ S, x u ^ 2) ^ 2 :=
    hpack.2
  have hρ_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  rcases Nat.eq_zero_or_pos S.card with hs0 | hs_pos
  · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hs0
    have hc0 : Real.sqrt (∑ u ∈ S, x u ^ 2) = 0 := by rw [hS_empty]; simp
    have hab : x v ^ 2 + Real.sqrt (∑ u ∈ D, x u ^ 2) ^ 2 = 1 := by
      rw [hc0] at hunit
      linarith
    have hquad0 :
        G.adjSpectralRadius ≤
          (1 - 1 / ((k - 2 : ℕ) : ℝ)) * (D.card : ℝ) *
              Real.sqrt (∑ u ∈ D, x u ^ 2) ^ 2 +
            2 * x v * Real.sqrt (D.card : ℝ) * Real.sqrt (∑ u ∈ D, x u ^ 2) := by
      rw [hc0, hs0] at hquad
      linarith
    have hd_km : D.card = k * m - 1 := by omega
    exact local_spectral_exclusion_case_zero hk hm hd_km G.adjSpectralRadius (x v)
      (Real.sqrt (∑ u ∈ D, x u ^ 2)) hρ_nn hab hquad0
  · have hd_deg : k - 1 ≤ D.card := by
      rw [hd_eq]
      exact hdeg v
    exact local_spectral_exclusion_case_pos hk hm hd_deg hs_pos hsum_nat
      G.adjSpectralRadius (x v) (Real.sqrt (∑ u ∈ D, x u ^ 2))
      (Real.sqrt (∑ u ∈ S, x u ^ 2)) hunit hquad

/-- Minimum-degree form of local spectral exclusion: for integers `k ≥ 3` and `m ≥ 2 * k - 1`,
if `G` is a graph of order `n = k * m` satisfying `k - 1 ≤ G.minDegree` and `v` is a vertex
contained in no `k`-clique of `G`, then `G.adjSpectralRadius < ((k * m : ℕ) : ℝ) - 2`. -/
theorem adjSpectralRadius_lt_sub_two_of_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hdeg : k - 1 ≤ G.minDegree)
    {v : V} (hv : ∀ s : Finset V, G.IsNClique k s → v ∉ s) :
    G.adjSpectralRadius < ((k * m : ℕ) : ℝ) - 2 :=
  adjSpectralRadius_lt_sub_two_of_forall_not_mem_isNClique hk hm hcard
    (fun u ↦ hdeg.trans (G.minDegree_le_degree u)) hv

end LocalSpectralExclusion

end Papers.arxiv_2609_21529
