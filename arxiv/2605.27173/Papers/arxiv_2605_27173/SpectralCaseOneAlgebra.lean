module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.JoinCliqueSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Perron Vector Transport and Case 1 Algebraic Inequality

This module formalizes the Perron eigenvector transport helpers and the algebraic
Rayleigh-quotient inequality used in Case 1 (`s ≥ δ + 1`) of Section 4 of
Zhong and Lu (`arXiv:2605.27173`):

- `perronVec_adjMatrix_eq_comp_iso`: transporting the canonical unit positive Perron eigenvector
  along a graph isomorphism of connected finite simple graphs.
- `adjSpectralRadius_lt_sub_one_of_not_adj`: strict upper bound `ρ(G) < |V| - 1` for any
  non-complete finite simple graph.
- `case1_spectral_alg`: polynomial and rational inequality proving
  `2 * xᵀ (A(G') - A(G)) y > (ρ(G') - ρ(G)) * (x ⬝ᵥ y)` in Case 1.

## Main declarations

- `perronVec_adjMatrix_eq_comp_iso`
- `adjSpectralRadius_lt_sub_one_of_not_adj`
- `case1_spectral_alg`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 4 (`\label{th:1.4.}`, Case 1): Perron transport and algebraic inequality.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Perron Vector Transport and Case 1 Algebraic Inequality -/

section PerronTransport

/-- Transporting the canonical unit positive Perron eigenvector along a graph isomorphism
`e : G ≃g H` of connected finite simple graphs. -/
theorem perronVec_adjMatrix_eq_comp_iso {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (e : G ≃g H) (u : V) :
    Matrix.perronVec (H.adjMatrix ℝ) (e u) = Matrix.perronVec (G.adjMatrix ℝ) u := by
  have : Nontrivial W := e.toEquiv.injective.nontrivial
  have hH : H.Connected := e.connected_iff.mp hG
  have hirr_G : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  have hirr_H : (H.adjMatrix ℝ).IsIrreducible := hH.isIrreducible_adjMatrix
  let v : V → ℝ := Matrix.perronVec (G.adjMatrix ℝ)
  let w : W → ℝ := v ∘ e.symm
  have hw_nn : 0 ≤ w := fun z ↦ (Matrix.perronVec_pos hirr_G (e.symm z)).le
  have hw_norm : w ⬝ᵥ w = 1 := by
    simpa [dotProduct, w] using (Fintype.sum_equiv e.symm.toEquiv
      (fun z ↦ v (e.symm z) * v (e.symm z)) (fun x ↦ v x * v x) fun _ ↦ rfl).trans
      (Matrix.perronVec_dotProduct_self hirr_G)
  have hadj_mul : H.adjMatrix ℝ *ᵥ w = (G.adjMatrix ℝ *ᵥ v) ∘ e.symm := by
    ext z
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, adjMatrix_apply, w]
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun z' ↦ ?_
    by_cases hadj : H.Adj z z'
    · have hadj' : G.Adj (e.symm z) (e.symm z') := e.symm.map_rel_iff.mpr hadj
      simp [hadj, hadj']
    · have hadj' : ¬ G.Adj (e.symm z) (e.symm z') := fun h ↦ hadj (e.symm.map_rel_iff.mp h)
      simp [hadj, hadj']
  have hroot_eq : Matrix.perronRoot (G.adjMatrix ℝ) = Matrix.perronRoot (H.adjMatrix ℝ) := by
    rw [perronRoot_adjMatrix_eq, perronRoot_adjMatrix_eq, e.adjSpectralRadius_eq]
  have hw_eig : H.adjMatrix ℝ *ᵥ w = Matrix.perronRoot (H.adjMatrix ℝ) • w := by
    rw [hadj_mul, Matrix.mulVec_perronVec hirr_G, hroot_eq]
    rfl
  have heq : w = Matrix.perronVec (H.adjMatrix ℝ) :=
    Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr_H hw_nn hw_norm hw_eig
  have hzu : w (e u) = Matrix.perronVec (H.adjMatrix ℝ) (e u) := congrFun heq (e u)
  simpa [w] using hzu.symm

/-- A connected finite simple graph with at least one non-adjacent pair of distinct vertices has
adjacency spectral radius strictly less than `|V| - 1`. -/
theorem adjSpectralRadius_lt_sub_one_of_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.adjSpectralRadius < (Fintype.card V : ℝ) - 1 := by
  classical
  have : Nonempty V := ⟨u⟩
  have hne : G ≠ ⊤ := fun htop ↦ hnadj (by rw [htop]; exact huv)
  have hlt := hG.adjSpectralRadius_lt_of_lt_left (lt_of_le_of_ne (le_top : G ≤ ⊤) hne)
  rwa [adjSpectralRadius_top] at hlt

end PerronTransport

/-! ### Case 1 (`s ≥ δ + 1`): Spectral Radius Bound -/

section SpectralCase1

private lemma nat_cast_sub_real {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) :=
  Nat.cast_sub h

/-- Algebraic Rayleigh-quotient inequality for Case 1 (`s ≥ δ + 1`) of Theorem 1.4. -/
theorem case1_spectral_alg {n δ k s ρ ρ' : ℝ}
    (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (hn_δ : 8 * δ + 20 ≤ n + 5 * k)
    (hρ_lt : ρ < n - 1) (hρ'_gt : n - δ + k - 4 < ρ') (hρ'_le : ρ' ≤ ρ) :
    0 < (s - δ) * ((n - 2 * s + k - 3) * (s / ρ + s / (ρ - (n - 2 * s + k - 4))) *
        (δ / (ρ' - (n - 2 * δ + k - 4))) +
      (s - δ - 1) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
      (δ - k) * (δ / ρ' + (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4)))) -
      3 * (δ / (ρ' - 2) + (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4))))) := by
  have hρ_pos : 0 < ρ := by linarith
  have hρ'_pos : 0 < ρ' := by linarith
  have hρ2_pos : 0 < ρ - 2 := by linarith
  have hρ'2_pos : 0 < ρ' - 2 := by linarith
  have hda_pos : 0 < ρ - (n - 2 * s + k - 4) := by linarith
  have hda'_pos : 0 < ρ' - (n - 2 * δ + k - 4) := by linarith
  have hsδ_pos : 0 < s - δ := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hs_pos : 0 < s := by linarith
  have hne_ρ : ρ ≠ 0 := ne_of_gt hρ_pos
  have hne_ρ' : ρ' ≠ 0 := ne_of_gt hρ'_pos
  have hne_ρ2 : ρ - 2 ≠ 0 := ne_of_gt hρ2_pos
  have hne_ρ'2 : ρ' - 2 ≠ 0 := ne_of_gt hρ'2_pos
  have hne_da : ρ - (n - 2 * s + k - 4) ≠ 0 := ne_of_gt hda_pos
  have hne_da' : ρ' - (n - 2 * δ + k - 4) ≠ 0 := ne_of_gt hda'_pos
  have hx2_lt_x3 : s / ρ < s / (ρ - (n - 2 * s + k - 4)) := by
    rw [div_lt_div_iff₀ hρ_pos hda_pos]
    nlinarith
  have hstep1 :
      (2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
      (δ - k) * (δ / ρ') - 3 * (δ / (ρ' - 2)) -
      3 * (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4))) <
      (n - 2 * s + k - 3) * (s / ρ + s / (ρ - (n - 2 * s + k - 4))) *
        (δ / (ρ' - (n - 2 * δ + k - 4))) +
      (s - δ - 1) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
      (δ - k) * (δ / ρ' + (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4)))) -
      3 * (δ / (ρ' - 2) + (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4)))) := by
    have ha_pos : 0 < n - 2 * s + k - 3 := by linarith
    have hy3_pos : 0 < δ / (ρ' - (n - 2 * δ + k - 4)) := div_pos hδ_pos hda'_pos
    have hid :
        ((n - 2 * s + k - 3) * (s / ρ + s / (ρ - (n - 2 * s + k - 4))) *
          (δ / (ρ' - (n - 2 * δ + k - 4))) +
        (s - δ - 1) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
        (δ - k) * (δ / ρ' + (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4)))) -
        3 * (δ / (ρ' - 2) + (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4))))) -
        ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
        (δ - k) * (δ / ρ') - 3 * (δ / (ρ' - 2)) -
        3 * (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4)))) =
        (n - 2 * s + k - 3) * (s / (ρ - (n - 2 * s + k - 4)) - s / ρ) *
          (δ / (ρ' - (n - 2 * δ + k - 4))) := by ring
    have hprod : 0 < (n - 2 * s + k - 3) * (s / (ρ - (n - 2 * s + k - 4)) - s / ρ) *
        (δ / (ρ' - (n - 2 * δ + k - 4))) :=
      mul_pos (mul_pos ha_pos (sub_pos.mpr hx2_lt_x3)) hy3_pos
    linarith
  have hstep2 :
      0 < (2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) * (δ / (ρ' - (n - 2 * δ + k - 4))) -
        (δ - k) * (δ / ρ') - 3 * (δ / (ρ' - 2)) -
        3 * (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4))) := by
    have hnum_pos :
        0 < (2 * n - 2 * δ - 3 * s + 3 * k - 7) * s * (ρ' - 2) -
          ρ * (δ - k + 3) * (ρ' - (n - 2 * δ + k - 4)) - 3 * ρ * s := by
      have hb1 : ρ * (δ - k + 3) * (ρ' - (n - 2 * δ + k - 4)) ≤
          ρ * (s + 1) * (ρ' - (n - 2 * δ + k - 4)) := by
        have h1 : ρ * (δ - k + 3) ≤ ρ * (s + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ_pos.le
        exact mul_le_mul_of_nonneg_right h1 hda'_pos.le
      have hsplit_s1 : ρ * (s + 1) * (ρ' - (n - 2 * δ + k - 4)) =
          ρ * s * (ρ' - (n - 2 * δ + k - 4)) + ρ * (ρ' - (n - 2 * δ + k - 4)) := by ring
      have hb2 : ρ * (ρ' - (n - 2 * δ + k - 4)) < (2 * δ - k + 3) * ρ := by
        have h1 : ρ' - (n - 2 * δ + k - 4) < 2 * δ - k + 3 := by linarith
        calc
          ρ * (ρ' - (n - 2 * δ + k - 4)) < ρ * (2 * δ - k + 3) :=
            mul_lt_mul_of_pos_left h1 hρ_pos
          _ = (2 * δ - k + 3) * ρ := by ring
      have hb3 : (2 * δ - k + 3) * ρ ≤ (2 * s) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ_pos.le
      have hid2 :
          (2 * n - 2 * δ - 3 * s + 3 * k - 7) * s * (ρ' - 2) -
            ρ * s * (ρ' - (n - 2 * δ + k - 4)) - 3 * ρ * s - (2 * s) * ρ =
          s * ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * ρ' - ρ * ρ' +
            ρ * (n - 2 * δ + k - 9) - 2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7)) := by ring
      have hb4 : ρ' * (3 * n - 4 * δ - 3 * s + 4 * k - 16 - ρ) -
          2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) ≤
          (2 * n - 2 * δ - 3 * s + 3 * k - 7) * ρ' - ρ * ρ' +
            ρ * (n - 2 * δ + k - 9) - 2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) := by
        have hdiff_nn : 0 ≤ (ρ - ρ') * (n - 2 * δ + k - 9) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hb5 : (n / 2 - 4 * δ + 5 / 2 * k - 6) * ρ' -
          2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) <
          ρ' * (3 * n - 4 * δ - 3 * s + 4 * k - 16 - ρ) -
            2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) := by
        have hlt : n / 2 - 4 * δ + 5 / 2 * k - 6 < 3 * n - 4 * δ - 3 * s + 4 * k - 16 - ρ := by
          linarith
        have hmul := mul_lt_mul_of_pos_right hlt hρ'_pos
        linarith
      have h4_le : (4 : ℝ) ≤ n / 2 - 4 * δ + 5 / 2 * k - 6 := by linarith
      have hb6 : 4 * (n - δ + k - 4) - 2 * (2 * n - 2 * δ - 3 * (δ + 1) + 3 * k - 7) <
          (n / 2 - 4 * δ + 5 / 2 * k - 6) * ρ' -
            2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) := by
        have hmul : 4 * (n - δ + k - 4) < (n / 2 - 4 * δ + 5 / 2 * k - 6) * ρ' := by
          calc 4 * (n - δ + k - 4) < 4 * ρ' := mul_lt_mul_of_pos_left hρ'_gt (by norm_num)
            _ ≤ (n / 2 - 4 * δ + 5 / 2 * k - 6) * ρ' :=
                mul_le_mul_of_nonneg_right h4_le hρ'_pos.le
        linarith
      have hid3 :
          4 * (n - δ + k - 4) - 2 * (2 * n - 2 * δ - 3 * (δ + 1) + 3 * k - 7) =
            6 * δ - 2 * k + 4 := by ring
      have h6_pos : 0 < 6 * δ - 2 * k + 4 := by linarith
      have hbig : 0 < (2 * n - 2 * δ - 3 * s + 3 * k - 7) * ρ' - ρ * ρ' +
          ρ * (n - 2 * δ + k - 9) - 2 * (2 * n - 2 * δ - 3 * s + 3 * k - 7) := by
        linarith
      have hmul_s := mul_pos hs_pos hbig
      linarith
    have h1 : (2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) *
        (δ / (ρ' - (n - 2 * δ + k - 4))) -
        (δ - k) * (δ / ρ') - 3 * (δ / (ρ' - 2)) -
        3 * (s / (ρ - 2)) * (δ / (ρ' - (n - 2 * δ + k - 4))) =
        δ / (ρ' - (n - 2 * δ + k - 4)) *
          ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) -
            (δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ') -
            3 * ((ρ' - (n - 2 * δ + k - 4)) / (ρ' - 2)) - 3 * (s / (ρ - 2))) := by
      field_simp [hne_ρ, hne_ρ', hne_ρ2, hne_ρ'2, hne_da']
    have h2 : ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * s * (ρ' - 2) -
          ρ * (δ - k + 3) * (ρ' - (n - 2 * δ + k - 4)) - 3 * ρ * s) / (ρ * (ρ' - 2)) <
        (2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) -
          (δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ') -
          3 * ((ρ' - (n - 2 * δ + k - 4)) / (ρ' - 2)) - 3 * (s / (ρ - 2)) := by
      rw [div_lt_iff₀ (mul_pos hρ_pos hρ'2_pos)]
      have hterm1 : ((δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ')) * (ρ * (ρ' - 2)) <
          ρ * (δ - k) * (ρ' - (n - 2 * δ + k - 4)) := by
        have hrew : ((δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ')) * (ρ * (ρ' - 2)) =
            (δ - k) * (ρ' - (n - 2 * δ + k - 4)) * ρ * ((ρ' - 2) / ρ') := by ring
        rw [hrew]
        have hdiv_lt : (ρ' - 2) / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by linarith)
        have hpos : 0 < (δ - k) * (ρ' - (n - 2 * δ + k - 4)) * ρ :=
          mul_pos (mul_pos (by linarith) hda'_pos) hρ_pos
        have hmul := mul_lt_mul_of_pos_left hdiv_lt hpos
        linarith
      have hterm2 : (3 * ((ρ' - (n - 2 * δ + k - 4)) / (ρ' - 2))) * (ρ * (ρ' - 2)) =
          3 * ρ * (ρ' - (n - 2 * δ + k - 4)) := by
        field_simp [hne_ρ'2]
      have hterm3 : (3 * (s / (ρ - 2))) * (ρ * (ρ' - 2)) ≤ 3 * ρ * s := by
        have hrew : (3 * (s / (ρ - 2))) * (ρ * (ρ' - 2)) =
            3 * ρ * s * ((ρ' - 2) / (ρ - 2)) := by ring
        rw [hrew]
        have hdiv_le : (ρ' - 2) / (ρ - 2) ≤ 1 := (div_le_one hρ2_pos).mpr (by linarith)
        have hnn : 0 ≤ 3 * ρ * s := by positivity
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hnn
        linarith
      have hterm0 : ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ)) * (ρ * (ρ' - 2)) =
          (2 * n - 2 * δ - 3 * s + 3 * k - 7) * s * (ρ' - 2) := by
        field_simp [hne_ρ]
      have hdist :
          ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ) -
            (δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ') -
            3 * ((ρ' - (n - 2 * δ + k - 4)) / (ρ' - 2)) - 3 * (s / (ρ - 2))) *
            (ρ * (ρ' - 2)) =
          ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * (s / ρ)) * (ρ * (ρ' - 2)) -
            ((δ - k) * ((ρ' - (n - 2 * δ + k - 4)) / ρ')) * (ρ * (ρ' - 2)) -
            (3 * ((ρ' - (n - 2 * δ + k - 4)) / (ρ' - 2))) * (ρ * (ρ' - 2)) -
            (3 * (s / (ρ - 2))) * (ρ * (ρ' - 2)) := by ring
      have hcomb : ρ * (δ - k + 3) * (ρ' - (n - 2 * δ + k - 4)) =
          ρ * (δ - k) * (ρ' - (n - 2 * δ + k - 4)) +
            3 * ρ * (ρ' - (n - 2 * δ + k - 4)) := by ring
      linarith
    have hdiv_pos : 0 < ((2 * n - 2 * δ - 3 * s + 3 * k - 7) * s * (ρ' - 2) -
        ρ * (δ - k + 3) * (ρ' - (n - 2 * δ + k - 4)) - 3 * ρ * s) / (ρ * (ρ' - 2)) :=
      div_pos hnum_pos (mul_pos hρ_pos hρ'2_pos)
    have hy3_pos : 0 < δ / (ρ' - (n - 2 * δ + k - 4)) := div_pos hδ_pos hda'_pos
    have hmul := mul_pos hy3_pos (lt_trans hdiv_pos h2)
    linarith
  exact mul_pos hsδ_pos (lt_trans hstep2 hstep1)

end SpectralCase1

end Papers.arxiv_2605_27173
