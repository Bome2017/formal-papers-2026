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

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Papers.arxiv_2606_24693.StripedTiles

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Existence of Stripe Densities and the Bilinear Quadrilateral Equation

This module formalizes the general stripe-density existence theorem for finite Wang tile sets with
horizontal and vertical stripes that determine a planar quadrilateral $ABDC$.

Given a valid tiling $w : \mathbb{Z}^2 \to \mathcal{T}$ of a striped Wang tile set `S` determining
$ABDC$, the sum of signed edge-encoding vectors over the symmetric square window
$S_K = [-K, K]^2$ telescopes to the boundary of $S_K$, while its normalized value equals
`quadEval A B C D α_K β_K` at the empirical vertical and horizontal stripe densities
$(\alpha_K, \beta_K) \in [0, 1]^2$. When `S.tiles` is finite, this yields an $\mathcal{O}(K^{-1})$
bound on `‖quadEval A B C D α_K β_K‖`, while column and row constancy of stripes yield the sharp
consecutive-radius step bound $|\alpha_{K+1} - \alpha_K|, |\beta_{K+1} - \beta_K| \le 2 / (2K + 3)$.
Combining compactness of $[0, 1]^2$ with finiteness of the solution set of
`quadEval A B C D α β = (0, 0)` forces $(\alpha_K, \beta_K)$ to converge to an actual solution
$(\alpha, \beta) \in [0, 1]^2$. Under the determinant conditions $\det_2(A, D) = 0$ and
$\det_2(B, D) = -\det_2(C, D) \ne 0$, the solution set is automatically finite and every valid
tiling has equal vertical and horizontal stripe densities $\alpha = \beta$ satisfying both
coordinatewise quadratic equations.

## Main declarations

* `sum_symmBox_edge_diff_eq`, `sum_symmBox_tileMatrix_mulVec_edgeSignVec`:
  exact symmetric-box telescoping identities for edge-encoding differences and $(d + 1) \times 4$
  tile matrices on admissible Wang configurations.
* `norm_quadEval_tileBoxDensity_le_of_determinesQuadWith`,
  `exists_bound_norm_quadEval_tileBoxDensity`,
  `exists_bound_abs_quadEval_coord_tileBoxDensity`,
  `tendsto_quadEval_tileBoxDensity`:
  $\mathcal{O}(K^{-1})$ boundary bounds and convergence `quadEval A B C D α_K β_K → (0, 0)` for
  finite striped Wang tile sets determining $ABDC$.
* `StripedWangSet.tileBoxDensity_vertStriped_eq`,
  `StripedWangSet.tileBoxDensity_horizStriped_eq`,
  `abs_tileBoxDensity_vertStriped_succ_sub_le`,
  `abs_tileBoxDensity_horizStriped_succ_sub_le`,
  `tendsto_dist_tileBoxDensity_succ`:
  one-dimensional reduction of empirical stripe densities on `symmBox K`, sharp step bounds
  $\le 2 / (2K + 3)$, and asymptotic vanishing of consecutive steps.
* `quadDiscrepancy`, `exists_tendsto_quadEval_eq_zero_of_finite`,
  `exists_stripe_densities_of_finite_unit_solutions`,
  `exists_stripe_densities_of_finite_solutions`:
  $\ell^1$ quadrilateral discrepancy
  $P(\alpha, \beta) = |E_1(\alpha, \beta)| + |E_2(\alpha, \beta)|$, compact zero-set convergence
  on $[0, 1]^2$, and existence of vertical and horizontal stripe densities solving
  `quadEval A B C D α β = (0, 0)`.
* `finite_quadEval_eq_zero_of_det_conditions`,
  `exists_eq_stripe_density_of_det_conditions`,
  `hasStripeDensities_of_det_conditions_unique`:
  automatic finiteness of real solutions and equal-density quadratic equations under
  $\det_2(A, D) = 0$ and $\det_2(B, D) = -\det_2(C, D) \ne 0$.

## Source correspondence

* `main.tex`:
  - ,
    :
    `quadDiscrepancy`, `exists_tendsto_quadEval_eq_zero_of_finite`,
    `exists_stripe_densities_of_finite_unit_solutions`,
    `exists_stripe_densities_of_finite_solutions`,
    `StripedWangSet.tileBoxDensity_vertStriped_eq`,
    `StripedWangSet.tileBoxDensity_horizStriped_eq`,
    `abs_tileBoxDensity_vertStriped_succ_sub_le`,
    `abs_tileBoxDensity_horizStriped_succ_sub_le`,
    `tendsto_dist_tileBoxDensity_succ`.
  - ,
    :
    `sum_symmBox_edge_diff_eq`, `sum_symmBox_tileMatrix_mulVec_edgeSignVec`,
    `norm_quadEval_tileBoxDensity_le_of_determinesQuadWith`,
    `exists_bound_norm_quadEval_tileBoxDensity`,
    `exists_bound_abs_quadEval_coord_tileBoxDensity`,
    `tendsto_quadEval_tileBoxDensity`.
  -  (general equal-density quadratic reduction preceding
    the table):
    `finite_quadEval_eq_zero_of_det_conditions`,
    `exists_eq_stripe_density_of_det_conditions`,
    `hasStripeDensities_of_det_conditions_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Symmetric-box telescoping identity and boundary discrepancy bound -/

private lemma sum_Icc_sub_pred {M : Type*} [AddCommGroup M] (f : ℤ → M) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (f i - f (i - 1)) = f b - f (a - 1) := by
  obtain ⟨m, rfl⟩ := Int.le.dest hab
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hnotmem : a + ↑(m + 1) ∉ Finset.Icc a (a + ↑m) := by
      simp only [Finset.mem_Icc]
      omega
    have hins : Finset.Icc a (a + ↑(m + 1)) = insert (a + ↑(m + 1)) (Finset.Icc a (a + ↑m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hpred : a + ↑(m + 1) - 1 = a + ↑m := by omega
    rw [hins, Finset.sum_insert hnotmem, ih (by omega), hpred]
    abel

private lemma card_Icc_symm_real (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
  have hc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  exact_mod_cast hc

private lemma nonempty_Icc_symm (K : ℕ) : (Finset.Icc (-(K : ℤ)) (K : ℤ)).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma tendsto_const_div_two_mul_add_one' (c : ℝ) :
    Tendsto (fun K : ℕ ↦ c / (2 * (K : ℝ) + 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨N, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ) + 1),
    div_lt_iff₀ (by positivity)]
  have hKN : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
  have hlt : |c| / ε < 2 * (K : ℝ) + 1 := hN.trans_le (by linarith)
  linarith [(div_lt_iff₀ hε).mp hlt]

/-- On any admissible Wang configuration `w`, the sum of signed edge-encoding differences
`vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south` over `symmBox K = [-K, K]^2`
telescopes to the East boundary differences at columns `K` and `-K - 1` plus the North boundary
differences at rows `K` and `-K - 1`. -/
theorem sum_symmBox_edge_diff_eq {I J M : Type*} [AddCommGroup M] (vv : I → M) (hh : J → M)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (K : ℕ) :
    ∑ n ∈ symmBox K, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) =
      (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (vv (w ((K : ℤ), j)).east - vv (w (-(K : ℤ) - 1, j)).east)) +
      (∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (hh (w (i, (K : ℤ))).north - hh (w (i, -(K : ℤ) - 1)).north)) := by
  have hew (i j : ℤ) : (w (i, j)).west = (w (i - 1, j)).east := by
    have h := (isWangConfig_iff_int.mp hw (i - 1) j).1
    rw [sub_add_cancel] at h
    exact h.symm
  have hns (i j : ℤ) : (w (i, j)).south = (w (i, j - 1)).north := by
    have h := (isWangConfig_iff_int.mp hw i (j - 1)).2
    rw [sub_add_cancel] at h
    exact h.symm
  have hterm (n : ℤ × ℤ) :
      vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south =
        (vv (w (n.1, n.2)).east - vv (w (n.1 - 1, n.2)).east) +
          (hh (w (n.1, n.2)).north - hh (w (n.1, n.2 - 1)).north) := by
    rcases n with ⟨i, j⟩
    rw [hew i j, hns i j]
    abel
  have hle : -(K : ℤ) ≤ (K : ℤ) := by omega
  rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_add_distrib, symmBox_def,
    Finset.sum_product_right, Finset.sum_product]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ sum_Icc_sub_pred (fun i ↦ vv (w (i, j)).east) hle
  · exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_pred (fun j ↦ hh (w (i, j)).north) hle

/-- Matrix-encoding form of symmetric-box telescoping: for any admissible Wang configuration `w`,
the sum of `(S.tileMatrix vv hh (w n)).mulVec edgeSignVec` over `symmBox K` telescopes to the
boundary columns and rows of `S_K`. -/
theorem sum_symmBox_tileMatrix_mulVec_edgeSignVec {I J : Type*} (S : StripedWangSet I J) {d : ℕ}
    (vv : I → Fin d → ℝ) (hh : J → Fin d → ℝ) {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w)
    (K : ℕ) :
    ∑ n ∈ symmBox K, (S.tileMatrix vv hh (w n)).mulVec edgeSignVec =
      (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((S.tileMatrix vv hh (w ((K : ℤ), j))).mulVec ![1, 0, 0, 0] -
          (S.tileMatrix vv hh (w (-(K : ℤ) - 1, j))).mulVec ![1, 0, 0, 0])) +
      (∑ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((S.tileMatrix vv hh (w (i, (K : ℤ)))).mulVec ![0, 1, 0, 0] -
          (S.tileMatrix vv hh (w (i, -(K : ℤ) - 1))).mulVec ![0, 1, 0, 0])) := by
  have he2 (i j : ℤ) :
      (S.tileMatrix vv hh (w (i, j))).mulVec ![0, 0, 1, 0] =
        (S.tileMatrix vv hh (w (i - 1, j))).mulVec ![1, 0, 0, 0] := by
    have h := S.tileMatrix_mulVec_e0_eq_shift_e2 vv hh hw (i - 1, j)
    have hadd : (i - 1, j) + ((1 : ℤ), (0 : ℤ)) = (i, j) :=
      Prod.ext (sub_add_cancel i 1) (add_zero j)
    rw [hadd] at h
    exact h.symm
  have he3 (i j : ℤ) :
      (S.tileMatrix vv hh (w (i, j))).mulVec ![0, 0, 0, 1] =
        (S.tileMatrix vv hh (w (i, j - 1))).mulVec ![0, 1, 0, 0] := by
    have h := S.tileMatrix_mulVec_e1_eq_shift_e3 vv hh hw (i, j - 1)
    have hadd : (i, j - 1) + ((0 : ℤ), (1 : ℤ)) = (i, j) :=
      Prod.ext (add_zero i) (sub_add_cancel j 1)
    rw [hadd] at h
    exact h.symm
  have hsplit (t : WangTile I J) :
      (S.tileMatrix vv hh t).mulVec edgeSignVec =
        ((S.tileMatrix vv hh t).mulVec ![1, 0, 0, 0] -
          (S.tileMatrix vv hh t).mulVec ![0, 0, 1, 0]) +
        ((S.tileMatrix vv hh t).mulVec ![0, 1, 0, 0] -
          (S.tileMatrix vv hh t).mulVec ![0, 0, 0, 1]) := by
    ext r
    simp only [edgeSignVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.sub_apply]
    ring
  have hterm (n : ℤ × ℤ) :
      (S.tileMatrix vv hh (w n)).mulVec edgeSignVec =
        ((S.tileMatrix vv hh (w (n.1, n.2))).mulVec ![1, 0, 0, 0] -
          (S.tileMatrix vv hh (w (n.1 - 1, n.2))).mulVec ![1, 0, 0, 0]) +
        ((S.tileMatrix vv hh (w (n.1, n.2))).mulVec ![0, 1, 0, 0] -
          (S.tileMatrix vv hh (w (n.1, n.2 - 1))).mulVec ![0, 1, 0, 0]) := by
    rcases n with ⟨i, j⟩
    rw [hsplit, he2 i j, he3 i j]
  have hle : -(K : ℤ) ≤ (K : ℤ) := by omega
  rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), Finset.sum_add_distrib, symmBox_def,
    Finset.sum_product_right, Finset.sum_product]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦
      sum_Icc_sub_pred (fun i ↦ (S.tileMatrix vv hh (w (i, j))).mulVec ![1, 0, 0, 0]) hle
  · exact Finset.sum_congr rfl fun i _ ↦
      sum_Icc_sub_pred (fun j ↦ (S.tileMatrix vv hh (w (i, j))).mulVec ![0, 1, 0, 0]) hle

/-- Quantitative symmetric-box bound: if `S.DeterminesQuadWith vv hh A B C D` and every tile
`t ∈ S.tiles` satisfies `‖vv t.east‖ ≤ M` and `‖hh t.north‖ ≤ M`, then for every valid
`S.tiles`-tiling `w` and radius `K : ℕ`, `‖quadEval A B C D α_K β_K‖ ≤ (4 * M) / (2 * K + 1)`. -/
theorem norm_quadEval_tileBoxDensity_le_of_determinesQuadWith {I J : Type*}
    (S : StripedWangSet I J) {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}
    (hd : S.DeterminesQuadWith vv hh A B C D) {M : ℝ}
    (hbnd : ∀ t ∈ S.tiles, ‖vv t.east‖ ≤ M ∧ ‖hh t.north‖ ≤ M)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (K : ℕ) :
    ‖quadEval A B C D (tileBoxDensity w S.vertStriped K) (tileBoxDensity w S.horizStriped K)‖ ≤
      (4 * M) / (2 * (K : ℝ) + 1) := by
  classical
  let IK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hIK_ne : IK.Nonempty := nonempty_Icc_symm K
  have h2K1_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hcard_box : ((symmBox K).card : ℝ) = (2 * (K : ℝ) + 1) ^ 2 := by
    rw [card_symmBox]
    push_cast
    rfl
  have hquad_eq :
      quadEval A B C D (tileBoxDensity w S.vertStriped K) (tileBoxDensity w S.horizStriped K) =
        (((2 * (K : ℝ) + 1) ^ 2)⁻¹) •
          ∑ n ∈ symmBox K, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) := by
    have hprod := S.inv_card_smul_sum_prod_eq_quadEval hd hw hIK_ne hIK_ne
    rw [← symmBox_def K, hcard_box, ← tileBoxDensity_def w S.vertStriped K,
      ← tileBoxDensity_def w S.horizStriped K] at hprod
    exact hprod.symm
  have hsum_norm :
      ‖∑ n ∈ symmBox K, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south)‖ ≤
        (2 * (K : ℝ) + 1) * (4 * M) := by
    rw [sum_symmBox_edge_diff_eq vv hh hw.isWangConfig K]
    have h1 :
        ‖∑ j ∈ IK, (vv (w ((K : ℤ), j)).east - vv (w (-(K : ℤ) - 1, j)).east)‖ ≤
          (2 * (K : ℝ) + 1) * (2 * M) := by
      calc
        ‖∑ j ∈ IK, (vv (w ((K : ℤ), j)).east - vv (w (-(K : ℤ) - 1, j)).east)‖
            ≤ ∑ j ∈ IK, ‖vv (w ((K : ℤ), j)).east - vv (w (-(K : ℤ) - 1, j)).east‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j ∈ IK, (2 * M) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have he1 := (hbnd _ (hw.mem ((K : ℤ), j))).1
          have he2 := (hbnd _ (hw.mem (-(K : ℤ) - 1, j))).1
          linarith [norm_sub_le (vv (w ((K : ℤ), j)).east) (vv (w (-(K : ℤ) - 1, j)).east)]
        _ = (2 * (K : ℝ) + 1) * (2 * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [IK]
          rw [card_Icc_symm_real K]
    have h2 :
        ‖∑ i ∈ IK, (hh (w (i, (K : ℤ))).north - hh (w (i, -(K : ℤ) - 1)).north)‖ ≤
          (2 * (K : ℝ) + 1) * (2 * M) := by
      calc
        ‖∑ i ∈ IK, (hh (w (i, (K : ℤ))).north - hh (w (i, -(K : ℤ) - 1)).north)‖
            ≤ ∑ i ∈ IK, ‖hh (w (i, (K : ℤ))).north - hh (w (i, -(K : ℤ) - 1)).north‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i ∈ IK, (2 * M) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hn1 := (hbnd _ (hw.mem (i, (K : ℤ)))).2
          have hn2 := (hbnd _ (hw.mem (i, -(K : ℤ) - 1))).2
          linarith [norm_sub_le (hh (w (i, (K : ℤ))).north) (hh (w (i, -(K : ℤ) - 1)).north)]
        _ = (2 * (K : ℝ) + 1) * (2 * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [IK]
          rw [card_Icc_symm_real K]
    have htri := norm_add_le
      (∑ j ∈ IK, (vv (w ((K : ℤ), j)).east - vv (w (-(K : ℤ) - 1, j)).east))
      (∑ i ∈ IK, (hh (w (i, (K : ℤ))).north - hh (w (i, -(K : ℤ) - 1)).north))
    dsimp only [IK] at htri h1 h2
    linarith
  rw [hquad_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    ((2 * (K : ℝ) + 1) ^ 2)⁻¹ *
        ‖∑ n ∈ symmBox K, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south)‖
      ≤ ((2 * (K : ℝ) + 1) ^ 2)⁻¹ * ((2 * (K : ℝ) + 1) * (4 * M)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (4 * M) / (2 * (K : ℝ) + 1) := by
        field_simp

/-- When `S.tiles` is finite and `S` determines the quadrilateral $ABDC$, the norm of
`quadEval A B C D` evaluated at the empirical vertical and horizontal stripe densities of any valid
`S.tiles`-tiling `w` on `symmBox K` is bounded by `M / (2 * K + 1)` for some constant `M ≥ 0`. -/
theorem exists_bound_norm_quadEval_tileBoxDensity {I J : Type*} (S : StripedWangSet I J)
    (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ,
      ‖quadEval A B C D (tileBoxDensity w S.vertStriped K)
          (tileBoxDensity w S.horizStriped K)‖ ≤
        M / (2 * (K : ℝ) + 1) := by
  obtain ⟨vv, hh, hd⟩ := S.determinesQuad_iff.mp hQ
  let B : ℝ := ∑ t ∈ hfin.toFinset, (‖vv t.east‖ + ‖hh t.north‖)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbnd : ∀ t ∈ S.tiles, ‖vv t.east‖ ≤ B ∧ ‖hh t.north‖ ≤ B := by
    intro t ht
    have hle : ‖vv t.east‖ + ‖hh t.north‖ ≤ B :=
      Finset.single_le_sum (f := fun s : WangTile I J ↦ ‖vv s.east‖ + ‖hh s.north‖)
        (fun _ _ ↦ by positivity) (hfin.mem_toFinset.mpr ht)
    exact ⟨by linarith [norm_nonneg (hh t.north)], by linarith [norm_nonneg (vv t.east)]⟩
  exact ⟨4 * B, by positivity,
    norm_quadEval_tileBoxDensity_le_of_determinesQuadWith S hd hbnd hw⟩

/-- Coordinatewise $\mathcal{O}(K^{-1})$ bounds on both components of
`quadEval A B C D (tileBoxDensity w S.vertStriped K) (tileBoxDensity w S.horizStriped K)` for any
valid tiling `w` of a finite striped Wang tile set determining $ABDC$. -/
theorem exists_bound_abs_quadEval_coord_tileBoxDensity {I J : Type*} (S : StripedWangSet I J)
    (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ,
      |(quadEval A B C D (tileBoxDensity w S.vertStriped K)
          (tileBoxDensity w S.horizStriped K)).1| ≤ M / (2 * (K : ℝ) + 1) ∧
      |(quadEval A B C D (tileBoxDensity w S.vertStriped K)
          (tileBoxDensity w S.horizStriped K)).2| ≤ M / (2 * (K : ℝ) + 1) := by
  obtain ⟨M, hM, hbnd⟩ := exists_bound_norm_quadEval_tileBoxDensity S hfin hQ hw
  refine ⟨M, hM, fun K ↦ ?_⟩
  have hK := hbnd K
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hK
  exact hK

/-- When `S.tiles` is finite and `S` determines the quadrilateral $ABDC$, evaluating `quadEval` at
the empirical vertical and horizontal stripe densities on `symmBox K` converges to `(0, 0)` as
`K → ∞`. -/
theorem tendsto_quadEval_tileBoxDensity {I J : Type*} (S : StripedWangSet I J)
    (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ} (hQ : S.DeterminesQuad A B C D)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    Tendsto
      (fun K : ℕ ↦ quadEval A B C D (tileBoxDensity w S.vertStriped K)
        (tileBoxDensity w S.horizStriped K))
      atTop (nhds (0, 0)) := by
  obtain ⟨M, _, hbnd⟩ := exists_bound_norm_quadEval_tileBoxDensity S hfin hQ hw
  have hnorm :
      Tendsto (fun K : ℕ ↦
        ‖quadEval A B C D (tileBoxDensity w S.vertStriped K)
          (tileBoxDensity w S.horizStriped K)‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_two_mul_add_one' M) (fun _ ↦ norm_nonneg _) hbnd
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-! ### Consecutive-radius step bounds for empirical stripe densities -/

namespace StripedWangSet

/-- For any valid `S.tiles`-tiling `w`, the empirical vertical stripe density on `symmBox K` reduces
by column constancy to the fraction of vertically striped columns in `[-K, K]`. -/
theorem tileBoxDensity_vertStriped_eq {I J : Type*} (S : StripedWangSet I J)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    [DecidablePred (· ∈ S.vertStriped)] (K : ℕ) :
    tileBoxDensity w S.vertStriped K =
      (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun i ↦ w (i, 0) ∈ S.vertStriped)).card : ℝ) /
        (2 * (K : ℝ) + 1) := by
  rw [tileBoxDensity_def, symmBox_def, S.card_filter_prod_vertStriped hw, Nat.cast_mul,
    card_Icc_symm_real K, sq, mul_div_mul_right _ _ (by positivity)]

/-- For any valid `S.tiles`-tiling `w`, the empirical horizontal stripe density on `symmBox K`
reduces by row constancy to the fraction of horizontally striped rows in `[-K, K]`. -/
theorem tileBoxDensity_horizStriped_eq {I J : Type*} (S : StripedWangSet I J)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    [DecidablePred (· ∈ S.horizStriped)] (K : ℕ) :
    tileBoxDensity w S.horizStriped K =
      (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j ↦ w (0, j) ∈ S.horizStriped)).card : ℝ) /
        (2 * (K : ℝ) + 1) := by
  rw [tileBoxDensity_def, symmBox_def, S.card_filter_prod_horizStriped hw, Nat.cast_mul,
    card_Icc_symm_real K, sq, mul_div_mul_left _ _ (by positivity)]

end StripedWangSet

private lemma abs_card_filter_Icc_succ_div_sub_le (P : ℤ → Prop) [DecidablePred P] (K : ℕ) :
    |(((Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)).filter P).card : ℝ) /
        (2 * ((K + 1 : ℕ) : ℝ) + 1) -
      (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter P).card : ℝ) / (2 * (K : ℝ) + 1)| ≤
      2 / (2 * (K : ℝ) + 3) := by
  let FK : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter P
  let FK1 : Finset ℤ := (Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)).filter P
  have hsub1 : FK ⊆ FK1 := by
    intro x hx
    simp only [FK, FK1, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  have hsub2 : FK1 ⊆ insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) FK) := by
    intro x hx
    simp only [FK, FK1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hx ⊢
    rcases hx with ⟨⟨hlo, hhi⟩, hpx⟩
    by_cases h1 : x = -((K + 1 : ℕ) : ℤ)
    · exact Or.inl h1
    · by_cases h2 : x = ((K + 1 : ℕ) : ℤ)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hpx⟩)
  have hle_succ : FK.card ≤ FK1.card := Finset.card_le_card hsub1
  have hle_add2 : FK1.card ≤ FK.card + 2 := by
    calc
      FK1.card ≤ (insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) FK)).card :=
        Finset.card_le_card hsub2
      _ ≤ (insert ((K + 1 : ℕ) : ℤ) FK).card + 1 := Finset.card_insert_le _ _
      _ ≤ (FK.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = FK.card + 2 := by omega
  have hFK_le : (FK.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
    have hle : FK.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_filter_le _ _
    have hcast : (FK.card : ℝ) ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) :=
      Nat.cast_le.mpr hle
    rwa [card_Icc_symm_real K] at hcast
  let nK : ℝ := (FK.card : ℝ)
  let nK1 : ℝ := (FK1.card : ℝ)
  have hnK_nn : 0 ≤ nK := Nat.cast_nonneg _
  have hn_low : nK ≤ nK1 := Nat.cast_le.mpr hle_succ
  have hn_high : nK1 ≤ nK + 2 := by
    dsimp only [nK, nK1]
    exact_mod_cast hle_add2
  have hden1 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hden2 : (0 : ℝ) < 2 * (K : ℝ) + 3 := by positivity
  have hcast_succ : 2 * ((K + 1 : ℕ) : ℝ) + 1 = 2 * (K : ℝ) + 3 := by
    push_cast
    ring
  have hnum_le : |nK1 * (2 * (K : ℝ) + 1) - (2 * (K : ℝ) + 3) * nK| ≤ 2 * (2 * (K : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> nlinarith
  change |nK1 / (2 * ((K + 1 : ℕ) : ℝ) + 1) - nK / (2 * (K : ℝ) + 1)| ≤ 2 / (2 * (K : ℝ) + 3)
  rw [hcast_succ, div_sub_div _ _ hden2.ne' hden1.ne', abs_div, abs_of_pos (mul_pos hden2 hden1)]
  calc
    |nK1 * (2 * (K : ℝ) + 1) - (2 * (K : ℝ) + 3) * nK| / ((2 * (K : ℝ) + 3) * (2 * (K : ℝ) + 1))
      ≤ (2 * (2 * (K : ℝ) + 1)) / ((2 * (K : ℝ) + 3) * (2 * (K : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hden2 hden1).le
    _ = 2 / (2 * (K : ℝ) + 3) := mul_div_mul_right 2 (2 * (K : ℝ) + 3) hden1.ne'

/-- Consecutive-radius step bound for empirical vertical stripe densities of a valid tiling `w`:
`|tileBoxDensity w S.vertStriped (K + 1) - tileBoxDensity w S.vertStriped K| ≤ 2 / (2 * K + 3)`. -/
theorem abs_tileBoxDensity_vertStriped_succ_sub_le {I J : Type*} (S : StripedWangSet I J)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (K : ℕ) :
    |tileBoxDensity w S.vertStriped (K + 1) - tileBoxDensity w S.vertStriped K| ≤
      2 / (2 * (K : ℝ) + 3) := by
  classical
  rw [S.tileBoxDensity_vertStriped_eq hw (K + 1), S.tileBoxDensity_vertStriped_eq hw K]
  exact abs_card_filter_Icc_succ_div_sub_le (fun i ↦ w (i, 0) ∈ S.vertStriped) K

/-- Consecutive-radius step bound for empirical horizontal stripe densities of a valid tiling `w`:
`|tileBoxDensity w S.horizStriped (K + 1) - tileBoxDensity w S.horizStriped K| ≤
  2 / (2 * K + 3)`. -/
theorem abs_tileBoxDensity_horizStriped_succ_sub_le {I J : Type*} (S : StripedWangSet I J)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) (K : ℕ) :
    |tileBoxDensity w S.horizStriped (K + 1) - tileBoxDensity w S.horizStriped K| ≤
      2 / (2 * (K : ℝ) + 3) := by
  classical
  rw [S.tileBoxDensity_horizStriped_eq hw (K + 1), S.tileBoxDensity_horizStriped_eq hw K]
  exact abs_card_filter_Icc_succ_div_sub_le (fun j ↦ w (0, j) ∈ S.horizStriped) K

/-- For any valid `S.tiles`-tiling `w`, the distance between consecutive empirical stripe-density
pairs `(α_{K+1}, β_{K+1})` and `(α_K, β_K)` converges to `0` as `K → ∞`. -/
theorem tendsto_dist_tileBoxDensity_succ {I J : Type*} (S : StripedWangSet I J)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    Tendsto
      (fun K : ℕ ↦
        dist (tileBoxDensity w S.vertStriped (K + 1), tileBoxDensity w S.horizStriped (K + 1))
          (tileBoxDensity w S.vertStriped K, tileBoxDensity w S.horizStriped K))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_two_mul_add_one' 2) (fun _ ↦ dist_nonneg) (fun K ↦ ?_)
  have h31 : 2 / (2 * (K : ℝ) + 3) ≤ 2 / (2 * (K : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le (abs_tileBoxDensity_vertStriped_succ_sub_le S hw K)
    (abs_tileBoxDensity_horizStriped_succ_sub_le S hw K)).trans h31

/-! ### Compact zero-set convergence and existence of stripe densities -/

/-- The nonnegative $\ell^1$ quadrilateral discrepancy
$P(\alpha, \beta) = |E_1(\alpha, \beta)| + |E_2(\alpha, \beta)|$ associated with `quadEval A B C D`.
Its zero set is the set of solutions to `quadEval A B C D α β = (0, 0)`. -/
def quadDiscrepancy (A B C D : ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  |(quadEval A B C D p.1 p.2).1| + |(quadEval A B C D p.1 p.2).2|

theorem quadDiscrepancy_def (A B C D : ℝ × ℝ) (p : ℝ × ℝ) :
    quadDiscrepancy A B C D p =
      |(quadEval A B C D p.1 p.2).1| + |(quadEval A B C D p.1 p.2).2| := rfl

@[simp, grind =] theorem quadDiscrepancy_apply (A B C D : ℝ × ℝ) (α β : ℝ) :
    quadDiscrepancy A B C D (α, β) =
      |(quadEval A B C D α β).1| + |(quadEval A B C D α β).2| := rfl

/-- `quadDiscrepancy` is everywhere nonnegative. -/
theorem quadDiscrepancy_nonneg (A B C D : ℝ × ℝ) (p : ℝ × ℝ) :
    0 ≤ quadDiscrepancy A B C D p := by
  rw [quadDiscrepancy_def]
  positivity

@[simp, grind =] theorem quadDiscrepancy_eq_zero_iff {A B C D : ℝ × ℝ} {p : ℝ × ℝ} :
    quadDiscrepancy A B C D p = 0 ↔ quadEval A B C D p.1 p.2 = (0, 0) := by
  rw [quadDiscrepancy_def, add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, Prod.ext_iff]

/-- `quadDiscrepancy A B C D` is continuous on `ℝ × ℝ`. -/
theorem continuous_quadDiscrepancy (A B C D : ℝ × ℝ) :
    Continuous (quadDiscrepancy A B C D) := by
  have hc1 : Continuous fun p : ℝ × ℝ ↦ (quadEval A B C D p.1 p.2).1 := by
    simp only [quadEval_fst]
    fun_prop
  have hc2 : Continuous fun p : ℝ × ℝ ↦ (quadEval A B C D p.1 p.2).2 := by
    simp only [quadEval_snd]
    fun_prop
  have heq : quadDiscrepancy A B C D =
      fun p : ℝ × ℝ ↦ |(quadEval A B C D p.1 p.2).1| + |(quadEval A B C D p.1 p.2).2| := rfl
  rw [heq]
  exact Continuous.add hc1.abs hc2.abs

private lemma exists_mem_zeroSet_tendsto_of_compact_finite {X : Type*} [MetricSpace X]
    {K₀ : Set X} (hK₀ : IsCompact K₀) {P : X → ℝ} (hPc : ContinuousOn P K₀)
    (hPnn : ∀ y ∈ K₀, 0 ≤ P y) (hZ : {y ∈ K₀ | P y = 0}.Finite)
    {x : ℕ → X} (hx : ∀ K, x K ∈ K₀)
    (hPx : Tendsto (fun K ↦ P (x K)) atTop (nhds 0))
    (hstep : Tendsto (fun K ↦ dist (x (K + 1)) (x K)) atTop (nhds 0)) :
    ∃ z₀ ∈ K₀, P z₀ = 0 ∧ Tendsto x atTop (nhds z₀) := by
  let Z : Set X := {y ∈ K₀ | P y = 0}
  have hcover : ∀ ε > 0, ∃ N : ℕ, ∀ K ≥ N, ∃ z ∈ Z, dist (x K) z < ε := by
    intro ε hε
    let U : Set X := ⋃ z ∈ Z, Metric.ball z ε
    have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    let Y : Set X := K₀ \ U
    have hYc : IsCompact Y := hK₀.diff hUo
    by_cases hYne : Y.Nonempty
    · obtain ⟨y₀, hy₀Y, hy₀min⟩ := hYc.exists_isMinOn hYne (hPc.mono sdiff_subset)
      have hy₀_ne : P y₀ ≠ 0 := by
        intro h0
        have hy₀Z : y₀ ∈ Z := ⟨hy₀Y.1, h0⟩
        exact hy₀Y.2 (mem_biUnion hy₀Z (Metric.mem_ball_self hε))
      have hδ : 0 < P y₀ := lt_of_le_of_ne (hPnn y₀ hy₀Y.1) (Ne.symm hy₀_ne)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPx (P y₀) hδ
      refine ⟨N, fun K hK ↦ ?_⟩
      have hPK_lt : P (x K) < P y₀ := by
        have hd := hN K hK
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hPnn (x K) (hx K))] at hd
        exact hd
      have hxU : x K ∈ U := by
        by_contra hxnotU
        have hmin : P y₀ ≤ P (x K) := isMinOn_iff.mp hy₀min (x K) ⟨hx K, hxnotU⟩
        linarith
      simpa only [U, mem_iUnion₂, Metric.mem_ball, exists_prop] using hxU
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hYne
      refine ⟨0, fun K _ ↦ ?_⟩
      simpa only [U, mem_iUnion₂, Metric.mem_ball, exists_prop] using hYne (hx K)
  let D : Set (X × X) := {q ∈ Z ×ˢ Z | q.1 ≠ q.2}
  have hDfin : D.Finite := (hZ.prod hZ).subset fun _ h ↦ h.1
  obtain ⟨r, hr_pos, hr_sep⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ dist z₁ z₂ := by
    by_cases hDne : D.Nonempty
    · obtain ⟨q₀, hq₀D, hq₀min⟩ :=
        hDfin.isCompact.exists_isMinOn hDne (continuous_fst.dist continuous_snd).continuousOn
      exact ⟨dist q₀.1 q₀.2, dist_pos.mpr hq₀D.2,
        fun z₁ hz₁ z₂ hz₂ hne ↦ isMinOn_iff.mp hq₀min (z₁, z₂) ⟨⟨hz₁, hz₂⟩, hne⟩⟩
    · exact ⟨1, zero_lt_one,
        fun z₁ hz₁ z₂ hz₂ hne ↦ False.elim (hDne ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, hne⟩)⟩
  obtain ⟨N₁, hN₁⟩ := hcover (r / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (r / 3) (by positivity)
  let N₀ : ℕ := max N₁ N₂
  obtain ⟨z₀, hz₀Z, hxN₀⟩ := hN₁ N₀ (le_max_left N₁ N₂)
  have hstay : ∀ m : ℕ, dist (x (N₀ + m)) z₀ < r / 3 := by
    intro m
    induction m with
    | zero => simpa using hxN₀
    | succ m ih =>
      have hstep_m : dist (x (N₀ + m + 1)) (x (N₀ + m)) < r / 3 := by
        have hd := hN₂ (N₀ + m) ((le_max_right N₁ N₂).trans (Nat.le_add_right N₀ m))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hd
      obtain ⟨z', hz'Z, hxz'⟩ := hN₁ (N₀ + m + 1) (by omega)
      by_cases hzeq : z' = z₀
      · rwa [← hzeq]
      · exfalso
        have hsep := hr_sep z₀ hz₀Z z' hz'Z (Ne.symm hzeq)
        have htri1 := dist_triangle z₀ (x (N₀ + m)) z'
        have htri2 := dist_triangle (x (N₀ + m)) (x (N₀ + m + 1)) z'
        rw [dist_comm z₀ (x (N₀ + m))] at htri1
        rw [dist_comm (x (N₀ + m)) (x (N₀ + m + 1))] at htri2
        linarith
  have hstay_ge : ∀ K ≥ N₀, dist (x K) z₀ < r / 3 := fun K hK ↦ by
    simpa [Nat.add_sub_of_le hK] using hstay (K - N₀)
  refine ⟨z₀, hz₀Z.1, hz₀Z.2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (r / 3)
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨N₃, hN₃⟩ := hcover ε' hε'_pos
  refine ⟨max N₀ N₃, fun K hK ↦ ?_⟩
  have hK0 : dist (x K) z₀ < r / 3 := hstay_ge K ((le_max_left N₀ N₃).trans hK)
  obtain ⟨z', hz'Z, hxz'⟩ := hN₃ K ((le_max_right N₀ N₃).trans hK)
  by_cases hzeq : z' = z₀
  · rw [← hzeq]
    exact hxz'.trans_le (min_le_left ε (r / 3))
  · exfalso
    have hsep := hr_sep z₀ hz₀Z z' hz'Z (Ne.symm hzeq)
    have htri := dist_triangle z₀ (x K) z'
    rw [dist_comm z₀ (x K)] at htri
    have hε'_le : ε' ≤ r / 3 := min_le_right ε (r / 3)
    linarith

/-- If `quadEval A B C D α β = (0, 0)` has finitely many solutions in $[0, 1] \times [0, 1]$, then
any sequence `x : ℕ → ℝ × ℝ` in $[0, 1] \times [0, 1]$ satisfying
`quadEval A B C D (x K).1 (x K).2 → (0, 0)` and `dist (x (K + 1)) (x K) → 0` converges to a
solution `z₀ ∈ [0, 1] × [0, 1]`. -/
theorem exists_tendsto_quadEval_eq_zero_of_finite {A B C D : ℝ × ℝ}
    (hsols : {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ quadEval A B C D p.1 p.2 = (0, 0)}.Finite)
    {x : ℕ → ℝ × ℝ} (hx : ∀ K, (x K).1 ∈ Set.Icc 0 1 ∧ (x K).2 ∈ Set.Icc 0 1)
    (hquad : Tendsto (fun K ↦ quadEval A B C D (x K).1 (x K).2) atTop (nhds (0, 0)))
    (hstep : Tendsto (fun K ↦ dist (x (K + 1)) (x K)) atTop (nhds 0)) :
    ∃ z₀ : ℝ × ℝ, z₀.1 ∈ Set.Icc 0 1 ∧ z₀.2 ∈ Set.Icc 0 1 ∧
      quadEval A B C D z₀.1 z₀.2 = (0, 0) ∧ Tendsto x atTop (nhds z₀) := by
  let K₀ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hZ : {p ∈ K₀ | quadDiscrepancy A B C D p = 0}.Finite := by
    refine hsols.subset fun p hp ↦ ?_
    exact ⟨hp.1.1, hp.1.2, quadDiscrepancy_eq_zero_iff.mp hp.2⟩
  have hPx : Tendsto (fun K ↦ quadDiscrepancy A B C D (x K)) atTop (nhds 0) := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ |q.1| + |q.2|) :=
      continuous_fst.abs.add continuous_snd.abs
    have h0 : (|(0 : ℝ)| + |(0 : ℝ)|) = 0 := by norm_num
    have hcomp := (hcont.tendsto (0, 0)).comp hquad
    simpa only [Function.comp_def, quadDiscrepancy_def, h0] using hcomp
  obtain ⟨z₀, hz₀K, hz₀0, hlim⟩ := exists_mem_zeroSet_tendsto_of_compact_finite hK₀
    (continuous_quadDiscrepancy A B C D).continuousOn
    (fun y _ ↦ quadDiscrepancy_nonneg A B C D y) hZ hx hPx hstep
  exact ⟨z₀, hz₀K.1, hz₀K.2, quadDiscrepancy_eq_zero_iff.mp hz₀0, hlim⟩

/-- If `S.tiles` is finite, `S` determines the quadrilateral $ABDC$, and the bilinear equation
`quadEval A B C D α β = (0, 0)` has finitely many solutions in $[0, 1]^2$, then for every valid
`S.tiles`-tiling `w`, both the vertical stripe density `α` and the horizontal stripe density `β`
exist in `[0, 1]` and satisfy `quadEval A B C D α β = (0, 0)`. -/
theorem exists_stripe_densities_of_finite_unit_solutions {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ}
    (hQ : S.DeterminesQuad A B C D)
    (hsols : {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ quadEval A B C D p.1 p.2 = (0, 0)}.Finite)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    ∃ α β : ℝ, α ∈ Set.Icc 0 1 ∧ β ∈ Set.Icc 0 1 ∧
      S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β ∧
      quadEval A B C D α β = (0, 0) := by
  let x : ℕ → ℝ × ℝ := fun K ↦ (tileBoxDensity w S.vertStriped K, tileBoxDensity w S.horizStriped K)
  have hx : ∀ K, (x K).1 ∈ Set.Icc 0 1 ∧ (x K).2 ∈ Set.Icc 0 1 := fun K ↦
    ⟨⟨tileBoxDensity_nonneg w S.vertStriped K, tileBoxDensity_le_one w S.vertStriped K⟩,
      ⟨tileBoxDensity_nonneg w S.horizStriped K, tileBoxDensity_le_one w S.horizStriped K⟩⟩
  obtain ⟨⟨α, β⟩, hα, hβ, hsol, hlim⟩ := exists_tendsto_quadEval_eq_zero_of_finite hsols hx
    (tendsto_quadEval_tileBoxDensity S hfin hQ hw) (tendsto_dist_tileBoxDensity_succ S hw)
  rw [Prod.tendsto_iff] at hlim
  exact ⟨α, β, hα, hβ, S.hasVertStripeDensity_iff.mpr (hasTileDensity_iff.mpr hlim.1),
    S.hasHorizStripeDensity_iff.mpr (hasTileDensity_iff.mpr hlim.2), hsol⟩

/-- If `S.tiles` is finite, `S` determines the quadrilateral $ABDC$, and the bilinear quadrilateral
equation `quadEval A B C D α β = (0, 0)` has finitely many real solutions, then for every
configuration `w ∈ wangSubshift S.tiles`, both the vertical stripe density `α` and the horizontal
stripe density `β` exist and solve `quadEval A B C D α β = (0, 0)`. -/
theorem exists_stripe_densities_of_finite_solutions {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ}
    (hQ : S.DeterminesQuad A B C D)
    (hsols : {p : ℝ × ℝ | quadEval A B C D p.1 p.2 = (0, 0)}.Finite)
    {w : ℤ × ℤ → WangTile I J} (hw : w ∈ wangSubshift S.tiles) :
    ∃ α β : ℝ,
      S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β ∧
      quadEval A B C D α β = (0, 0) := by
  have hunit : {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ quadEval A B C D p.1 p.2 = (0, 0)}.Finite :=
    hsols.subset fun _ hp ↦ hp.2.2
  obtain ⟨α, β, _, _, hvert, hhoriz, hsol⟩ :=
    exists_stripe_densities_of_finite_unit_solutions S hfin hQ hunit (mem_wangSubshift_iff.mp hw)
  exact ⟨α, β, hvert, hhoriz, hsol⟩

/-! ### Equal-density quadratic consequences under the determinant conditions -/

private lemma finite_setOf_quad_eq_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {x : ℝ | a * x ^ 2 + b * x + c = 0}.Finite := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by tauto
      refine Set.finite_empty.subset fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq, ha, hb, zero_mul, add_zero, zero_add] at hx
      exact hc hx
    · refine (Set.finite_singleton (-c / b)).subset fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq, ha, zero_mul, zero_add] at hx
      rw [mem_singleton_iff, eq_div_iff hb]
      linarith
  · let r : ℝ := √(b ^ 2 - 4 * a * c)
    refine (Set.Finite.insert ((r - b) / (2 * a))
        (Set.finite_singleton ((-r - b) / (2 * a)))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    have hcomp : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * a * hx
    have hdisc_nn : 0 ≤ b ^ 2 - 4 * a * c := hcomp ▸ sq_nonneg (2 * a * x + b)
    have hsq : (2 * a * x + b) ^ 2 = r ^ 2 := by
      rw [hcomp, Real.sq_sqrt hdisc_nn]
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · refine Or.inl ?_
      rw [eq_div_iff h2a]
      linarith
    · refine Or.inr ?_
      rw [mem_singleton_iff, eq_div_iff h2a]
      linarith

/-- Under the determinant conditions `det2 A D = 0` and `det2 B D = -det2 C D ≠ 0`, the real
solution set `{p : ℝ × ℝ | quadEval A B C D p.1 p.2 = (0, 0)}` is finite (of cardinality at most
`2`). -/
theorem finite_quadEval_eq_zero_of_det_conditions {A B C D : ℝ × ℝ}
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0) :
    {p : ℝ × ℝ | quadEval A B C D p.1 p.2 = (0, 0)}.Finite := by
  have hnot_all_zero :
      ((A.1 - B.1 - C.1 + D.1 ≠ 0) ∨ (B.1 + C.1 - 2 * A.1 ≠ 0) ∨ (A.1 ≠ 0)) ∨
      ((A.2 - B.2 - C.2 + D.2 ≠ 0) ∨ (B.2 + C.2 - 2 * A.2 ≠ 0) ∨ (A.2 ≠ 0)) := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩
    have hD1 : D.1 = 0 := by linarith
    have hD2 : D.2 = 0 := by linarith
    apply hBD
    rw [det2_def, hD1, hD2]
    ring
  rcases hnot_all_zero with h1 | h2
  · refine ((finite_setOf_quad_eq_zero h1).image (fun α : ℝ ↦ (α, α))).subset ?_
    rintro ⟨α, β⟩ hsol
    simp only [Set.mem_ofPred_eq, quadEval_eq_quadEvalRing] at hsol
    obtain ⟨rfl, hq1, _⟩ := eq_and_quad_of_det_conditions hsol hAD hBC hBD
    exact ⟨α, hq1, rfl⟩
  · refine ((finite_setOf_quad_eq_zero h2).image (fun α : ℝ ↦ (α, α))).subset ?_
    rintro ⟨α, β⟩ hsol
    simp only [Set.mem_ofPred_eq, quadEval_eq_quadEvalRing] at hsol
    obtain ⟨rfl, _, hq2⟩ := eq_and_quad_of_det_conditions hsol hAD hBC hBD
    exact ⟨α, hq2, rfl⟩

/-- If `S.tiles` is finite, `S` determines the quadrilateral $ABDC$, and `A, B, C, D` satisfy the
determinant conditions `det2 A D = 0` and `det2 B D = -det2 C D ≠ 0`, then every valid
`S.tiles`-tiling `w` has equal vertical and horizontal stripe density `α ∈ [0, 1]` satisfying
`quadEval A B C D α α = (0, 0)` and both coordinatewise quadratic equations
`(A_i - B_i - C_i + D_i) α^2 + (B_i + C_i - 2 A_i) α + A_i = 0`. -/
theorem exists_eq_stripe_density_of_det_conditions {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ}
    (hQ : S.DeterminesQuad A B C D)
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    ∃ α : ℝ, α ∈ Set.Icc 0 1 ∧
      S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w α ∧
      quadEval A B C D α α = (0, 0) ∧
      (A.1 - B.1 - C.1 + D.1) * α ^ 2 + (B.1 + C.1 - 2 * A.1) * α + A.1 = 0 ∧
      (A.2 - B.2 - C.2 + D.2) * α ^ 2 + (B.2 + C.2 - 2 * A.2) * α + A.2 = 0 := by
  have hfin_sols := finite_quadEval_eq_zero_of_det_conditions hAD hBC hBD
  have hunit : {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ quadEval A B C D p.1 p.2 = (0, 0)}.Finite :=
    hfin_sols.subset fun _ hp ↦ hp.2.2
  obtain ⟨α, β, hα, _, hvert, hhoriz, hsol⟩ :=
    exists_stripe_densities_of_finite_unit_solutions S hfin hQ hunit hw
  have hsol_ring : quadEvalRing A B C D α β = (0, 0) :=
    (quadEval_eq_quadEvalRing A B C D α β).symm.trans hsol
  obtain ⟨rfl, hq1, hq2⟩ := eq_and_quad_of_det_conditions hsol_ring hAD hBC hBD
  exact ⟨α, hα, hvert, hhoriz, hsol, hq1, hq2⟩

/-- Under the hypotheses of `exists_eq_stripe_density_of_det_conditions`, if `α₀` is the unique root
in `[0, 1]` of the coordinatewise quadratic system, then every valid `S.tiles`-tiling `w` has both
vertical and horizontal stripe density equal to `α₀`. -/
theorem hasStripeDensities_of_det_conditions_unique {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℝ × ℝ}
    (hQ : S.DeterminesQuad A B C D)
    (hAD : det2 A D = 0) (hBC : det2 B D = -det2 C D) (hBD : det2 B D ≠ 0)
    {α₀ : ℝ}
    (huniq : ∀ α ∈ Set.Icc 0 1,
      (A.1 - B.1 - C.1 + D.1) * α ^ 2 + (B.1 + C.1 - 2 * A.1) * α + A.1 = 0 →
      (A.2 - B.2 - C.2 + D.2) * α ^ 2 + (B.2 + C.2 - 2 * A.2) * α + A.2 = 0 →
      α = α₀)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w) :
    S.HasVertStripeDensity w α₀ ∧ S.HasHorizStripeDensity w α₀ := by
  obtain ⟨α, hα, hvert, hhoriz, _, hq1, hq2⟩ :=
    exists_eq_stripe_density_of_det_conditions S hfin hQ hAD hBC hBD hw
  obtain rfl := huniq α hα hq1 hq2
  exact ⟨hvert, hhoriz⟩

end Papers.arxiv_2606_24693
