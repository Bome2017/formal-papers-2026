module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.Defs
import Papers.arxiv_2601_17325.B4Bound

/-!
# Linear Turán Lower Bound and Conjectural Sharpness for `P_4^r` (`arXiv:2601.17325v4`)

This module formalizes the constructive linear Turán lower bound for the four-edge linear path
$P_4^r$ (`pathHypergraph 4 r hr`), exact sharpness at $n = r^2$, concrete $S(2, 3, 9)$ witnesses,
and the concluding four-path conjecture (`LinearPathFourConjecture` / `LinearPathFourConjectureAt`)
from Rajat Adak and Pragya Verma, *Bounds on Linear Turán Number for Trees*
(`arXiv:2601.17325v4`), proved under standard Lean axioms:

1. **Disjoint-Steiner lower bound for $P_4^r$ and sharpness at $n = r^2$**:
   - `not_embeds_pathHypergraph_four_of_isBIBD_sq`: every `r`-uniform hypergraph (`2 ≤ r`) whose
     hyperedges form a Steiner `2`-design `S(2, r, r ^ 2)` is `P_4^r`-free.
   - `le_linearExtremalNumber_pathHypergraph_four` and
     `le_linearExtremalNumber_pathHypergraph_four_real`: assuming `r ^ 2 ∣ n` and existence of
     `S(2, r, r ^ 2)`, `ex_r^{\mathrm{lin}}(n, P_4^r) ≥ (r + 1) * n / r`.
   - `linearExtremalNumber_pathHypergraph_four_sq_le` and
     `linearExtremalNumber_pathHypergraph_four_sq_eq`: unconditional upper bound `r * (r + 1)`
     at `n = r ^ 2` and exact equality `linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) =
     r * (r + 1)` whenever `S(2, r, r ^ 2)` exists.
   - `le_linearExtremalNumber_pathHypergraph_four_three_nine_mul` and
     `linearExtremalNumber_pathHypergraph_four_three_nine`: concrete affine-plane `S(2, 3, 9)`
     instances.
2. **Concluding four-path conjecture and unconditionally proved cases**:
   - `isLinear_not_embeds_pathFour_and_mul_card_edges_eq_of_isIso_sigmaUnion`: unconditional proof
     of the sufficiency direction of the conjecture for all `2 ≤ r` and finite vertex types.
   - Conditional consequences under `(hConj : LinearPathFourConjecture)` (`3 ≤ r`):
     `linearExtremalNumber_pathHypergraph_four_le_of_conjecture`,
     `linearExtremalNumber_pathHypergraph_four_real_le_of_conjecture`,
     `isLinear_not_embeds_pathFour_and_mul_card_edges_eq_iff_of_conjecture`,
     `linearExtremalNumber_pathHypergraph_four_eq_of_conjecture`,
     `linearExtremalNumber_pathHypergraph_four_real_eq_of_conjecture`, and
     `linearExtremalNumber_pathHypergraph_four_eq_iff_of_conjecture`.
   - Unconditional special cases under standard Lean axioms:
     `linearPathFourConjectureAt_zero` and `linearPathFourConjectureAt_sq`.

## Main declarations

- `Papers.arxiv_2601_17325.not_embeds_pathHypergraph_four_of_isBIBD_sq`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_pathHypergraph_four`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_pathHypergraph_four_real`
- `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_sq_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_sq_eq`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_pathHypergraph_four_three_nine_mul`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_three_nine`
- `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_le_of_conjecture`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_real_le_of_conjecture`,
  `Papers.arxiv_2601_17325.isLinear_not_embeds_pathFour_and_mul_card_edges_eq_iff_of_conjecture`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_eq_of_conjecture`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_four_eq_iff_of_conjecture`
- `Papers.arxiv_2601_17325.linearPathFourConjectureAt_zero`,
  `Papers.arxiv_2601_17325.linearPathFourConjectureAt_sq`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 2, Theorem 5 (`lines 238–240`) and Section 6 (`lines 618–634`):
    `not_embeds_pathHypergraph_four_of_isBIBD_sq`,
    `le_linearExtremalNumber_pathHypergraph_four`,
    `le_linearExtremalNumber_pathHypergraph_four_real`,
    `linearExtremalNumber_pathHypergraph_four_sq_le`,
    `linearExtremalNumber_pathHypergraph_four_sq_eq`,
    `le_linearExtremalNumber_pathHypergraph_four_three_nine_mul`,
    `linearExtremalNumber_pathHypergraph_four_three_nine`.
  - Conclusion and Future Directions, Conjecture (`lines 643–645`):
    `isLinear_not_embeds_pathFour_and_mul_card_edges_eq_of_isIso_sigmaUnion`,
    `linearExtremalNumber_pathHypergraph_four_le_of_conjecture`,
    `linearExtremalNumber_pathHypergraph_four_real_le_of_conjecture`,
    `isLinear_not_embeds_pathFour_and_mul_card_edges_eq_iff_of_conjecture`,
    `linearExtremalNumber_pathHypergraph_four_eq_of_conjecture`,
    `linearExtremalNumber_pathHypergraph_four_real_eq_of_conjecture`,
    `linearExtremalNumber_pathHypergraph_four_eq_iff_of_conjecture`,
    `linearPathFourConjectureAt_zero`, `linearPathFourConjectureAt_sq`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Constructive Lower Bound for `P_4^r` and Tightness at `n = r ^ 2` -/

section PathFourLowerBound

/-- Every `r`-uniform hypergraph (`2 ≤ r`) whose hyperedge family forms a Steiner `2`-design
`S(2, r, r ^ 2)` (`H.edges.IsBIBD (r ^ 2) r 1`) is `P_4^r`-free. -/
theorem not_embeds_pathHypergraph_four_of_isBIBD_sq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V}
    (hB : H.edges.IsBIBD (r ^ 2) r 1) :
    ¬ (pathHypergraph 4 r hr).Embeds H := by
  intro hemb
  obtain ⟨e₁, he₁, e₃, he₃, e₄, he₄, v, h34, hve₃, hve₄, hv_not_e₁, hd13, hd14⟩ :=
    exists_edges_of_embeds_pathHypergraph_four hr hemb
  obtain ⟨f, -, huniq⟩ := steiner_sq_existsUnique_disjoint_edge hr hB he₁ hv_not_e₁
  have hf₃ : e₃ = f := huniq e₃ ⟨he₃, hve₃, hd13.symm⟩
  have hf₄ : e₄ = f := huniq e₄ ⟨he₄, hve₄, hd14.symm⟩
  exact h34 (hf₃.trans hf₄.symm)

/-- For `2 ≤ r`, if `r ^ 2 ∣ n` and a Steiner `2`-design `S(2, r, r ^ 2)` exists, then
`(r + 1) * n / r ≤ linearExtremalNumber (pathHypergraph 4 r hr) n` and
`(r + 1) * n ≤ r * linearExtremalNumber (pathHypergraph 4 r hr) n`. -/
theorem le_linearExtremalNumber_pathHypergraph_four {r n : ℕ} (hr : 2 ≤ r)
    (hdvd : r ^ 2 ∣ n) (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    (r + 1) * n / r ≤ linearExtremalNumber (pathHypergraph 4 r hr) n ∧
      (r + 1) * n ≤ r * linearExtremalNumber (pathHypergraph 4 r hr) n := by
  rcases hS with ⟨B, hB⟩
  set q := n / r ^ 2
  have hqn : q * r ^ 2 = n := Nat.div_mul_cancel hdvd
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · have hn0 : n = 0 := by rw [← hqn, hq0, zero_mul]
    subst hn0
    simp
  · let U := disjointCopies q (ofBIBD hB)
    have hcard : Fintype.card (Fin q × Fin (r ^ 2)) = n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hqn]
    let φ : Fin q × Fin (r ^ 2) ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let H : UniformHypergraph r (Fin n) := U.mapEquiv φ
    have hUlin : U.IsLinear := (isLinear_ofBIBD hB).disjointCopies q
    have hHlin : H.IsLinear := (isLinear_mapEquiv φ U).mpr hUlin
    have hB_edges : (ofBIBD hB).edges.IsBIBD (r ^ 2) r 1 := by simpa [edges_ofBIBD] using hB
    have hUfree : ¬ (pathHypergraph 4 r hr).Embeds U := by
      rw [(isLooseHypertree_pathHypergraph 4 r hr).embeds_disjointCopies_iff (by omega : 1 ≤ r) hq]
      exact not_embeds_pathHypergraph_four_of_isBIBD_sq hr hB_edges
    have hHfree : ¬ (pathHypergraph 4 r hr).Embeds H := fun h ↦ by
      rcases embeds_iff.mp h with ⟨f, hf⟩
      exact hUfree (((U.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).comp hf).embeds
    have hHedges : #H.edges = q * (r * (r + 1)) := by
      rw [card_edges_mapEquiv, card_edges_disjointCopies (by omega : 1 ≤ r),
        card_edges_isBIBD_sq hr hB_edges]
    have hHmul : r * #H.edges = (r + 1) * n := by
      calc r * #H.edges = r * (q * (r * (r + 1))) := by rw [hHedges]
        _ = (r + 1) * (q * r ^ 2) := by ring
        _ = (r + 1) * n := by rw [hqn]
    have hHdiv : #H.edges = (r + 1) * n / r := by
      rw [← hHmul, Nat.mul_div_right _ (by omega : 0 < r)]
    have hle := le_linearExtremalNumber_of_exists ⟨H, hHlin, hHfree, le_rfl⟩
    exact ⟨hHdiv ▸ hle, hHmul ▸ Nat.mul_le_mul_left r hle⟩

/-- Real-valued linear Turán lower bound for `pathHypergraph 4 r hr` (`2 ≤ r`): assuming `r ^ 2 ∣ n`
and existence of `S(2, r, r ^ 2)`,
`((r : ℝ) + 1) * n / r ≤ (linearExtremalNumber (pathHypergraph 4 r hr) n : ℝ)`. -/
theorem le_linearExtremalNumber_pathHypergraph_four_real {r n : ℕ} (hr : 2 ≤ r)
    (hdvd : r ^ 2 ∣ n) (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    ((r : ℝ) + 1) * n / r ≤ (linearExtremalNumber (pathHypergraph 4 r hr) n : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_iff₀ hrpos, mul_comm (linearExtremalNumber (pathHypergraph 4 r hr) n : ℝ) (r : ℝ)]
  exact_mod_cast (le_linearExtremalNumber_pathHypergraph_four hr hdvd hS).2

/-- Unconditional pair-counting upper bound at `n = r ^ 2` (`2 ≤ r`):
`linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) ≤ r * (r + 1)`. -/
theorem linearExtremalNumber_pathHypergraph_four_sq_le {r : ℕ} (hr : 2 ≤ r) :
    linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) ≤ r * (r + 1) := by
  have hmul := linearExtremalNumber_mul_choose_two_le (pathHypergraph 4 r hr) (r ^ 2)
  have h2 : 2 * (linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) * r.choose 2) ≤
      2 * (r ^ 2).choose 2 := Nat.mul_le_mul_left 2 hmul
  have hct : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  rw [← mul_assoc, mul_comm 2 (linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2)),
    mul_assoc, hct r, hct (r ^ 2)] at h2
  have hsq : r ^ 2 * (r ^ 2 - 1) = (r * (r + 1)) * (r * (r - 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h1 : (2 + d) ^ 2 - 1 = (2 + d - 1) * (2 + d + 1) := by
      zify [show 1 ≤ (2 + d) ^ 2 by nlinarith, show 1 ≤ (2 + d) by omega]
      ring
    rw [h1]
    ring
  rw [hsq] at h2
  exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (by omega) (by omega))

/-- Exact sharpness at `q = 1` (`n = r ^ 2`, `2 ≤ r`): if a Steiner `2`-design `S(2, r, r ^ 2)`
exists, then `linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) = r * (r + 1)`. -/
theorem linearExtremalNumber_pathHypergraph_four_sq_eq {r : ℕ} (hr : 2 ≤ r)
    (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    linearExtremalNumber (pathHypergraph 4 r hr) (r ^ 2) = r * (r + 1) := by
  apply le_antisymm (linearExtremalNumber_pathHypergraph_four_sq_le hr)
  have hlow := (le_linearExtremalNumber_pathHypergraph_four hr (dvd_refl (r ^ 2)) hS).1
  have hdiv : (r + 1) * r ^ 2 / r = r * (r + 1) := by
    rw [show (r + 1) * r ^ 2 = (r * (r + 1)) * r by ring,
      Nat.mul_div_cancel _ (by omega : 0 < r)]
  rwa [hdiv] at hlow

/-- Concrete lower bound for `P_4^3` at `n = 9 * q` using the affine plane `S(2, 3, 9)`
(`hesseBlocks_isBIBD`):
`12 * q ≤ linearExtremalNumber (pathHypergraph 4 3 _) (9 * q)`. -/
theorem le_linearExtremalNumber_pathHypergraph_four_three_nine_mul (q : ℕ) :
    12 * q ≤ linearExtremalNumber (pathHypergraph 4 3 (by decide)) (9 * q) := by
  have h := (le_linearExtremalNumber_pathHypergraph_four (r := 3) (n := 9 * q)
    (by decide) ⟨q, rfl⟩ ⟨hesseBlocks, hesseBlocks_isBIBD⟩).1
  omega

/-- Concrete exact value for `P_4^3` on `9` vertices using `hesseBlocks_isBIBD`:
`linearExtremalNumber (pathHypergraph 4 3 _) 9 = 12`. -/
theorem linearExtremalNumber_pathHypergraph_four_three_nine :
    linearExtremalNumber (pathHypergraph 4 3 (by decide)) 9 = 12 :=
  linearExtremalNumber_pathHypergraph_four_sq_eq (r := 3) (by decide)
    ⟨hesseBlocks, hesseBlocks_isBIBD⟩

end PathFourLowerBound

/-! ### 2. Concluding Four-Path Conjecture and Unconditional Special Cases -/

section PathFourConjecture

private lemma pathHypergraph_four_eq_expansion {r : ℕ} (hr₁ hr₂ : 2 ≤ r) :
    pathHypergraph 4 r hr₁ = expansionHypergraph (SimpleGraph.pathGraph 5) r hr₂ :=
  pathHypergraph_def 4 r hr₁

/-- Unconditional sufficiency direction of the four-path extremal characterization (`2 ≤ r`): any
`r`-uniform hypergraph `H` on a finite vertex type `V` isomorphic to a vertex-disjoint union of
Steiner `2`-designs `S(2, r, r ^ 2)` is linear, `P_4^r`-free, and satisfies
`r * #H.edges = (r + 1) * Fintype.card V`. -/
theorem isLinear_not_embeds_pathFour_and_mul_card_edges_eq_of_isIso_sigmaUnion
    {V : Type*} [Fintype V] [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r)
    {B : Fin m → Finset (Finset (Fin (r ^ 2)))} (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1)
    {H : UniformHypergraph r V} (hiso : H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i))) :
    H.IsLinear ∧ ¬ (pathHypergraph 4 r hr).Embeds H ∧
      r * #H.edges = (r + 1) * Fintype.card V := by
  let U := sigmaUnion fun i ↦ ofBIBD (hB i)
  have hUlin : U.IsLinear := IsLinear.sigmaUnion fun i ↦ isLinear_ofBIBD (hB i)
  have hUfree : ¬ (pathHypergraph 4 r hr).Embeds U := by
    rw [(isLooseHypertree_pathHypergraph 4 r hr).embeds_sigmaUnion_iff (by omega : 1 ≤ r)]
    rintro ⟨i, hemb⟩
    have hBi : (ofBIBD (hB i)).edges.IsBIBD (r ^ 2) r 1 := by simpa [edges_ofBIBD] using hB i
    exact not_embeds_pathHypergraph_four_of_isBIBD_sq hr hBi hemb
  have hUedges : #U.edges = m * (r * (r + 1)) := by
    rw [card_edges_sigmaUnion (by omega : 1 ≤ r)]
    calc ∑ i : Fin m, #(ofBIBD (hB i)).edges
        = ∑ _i : Fin m, (r * (r + 1)) := sum_congr rfl fun i _ ↦
            card_edges_isBIBD_sq hr (by simpa [edges_ofBIBD] using hB i)
      _ = m * (r * (r + 1)) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hUcard : Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) = m * r ^ 2 := by
    rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_fin]
  rcases isIso_iff.mp hiso with ⟨φ⟩
  refine ⟨(Iso.isLinear_iff φ).mpr hUlin, fun h ↦ ?_, ?_⟩
  · rcases embeds_iff.mp h with ⟨f, hf⟩
    exact hUfree ((φ.isInducedEmbed.isEmbed).comp hf).embeds
  · rw [φ.card_edges_eq, Fintype.card_congr φ.toEquiv, hUedges, hUcard]
    ring

/-- Conditional upper bound on `linearExtremalNumber (pathHypergraph 4 r _) n` (`3 ≤ r`) under
`LinearPathFourConjecture`. -/
theorem linearExtremalNumber_pathHypergraph_four_le_of_conjecture
    (hConj : LinearPathFourConjecture) {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    r * linearExtremalNumber (pathHypergraph 4 r (by omega)) n ≤ (r + 1) * n ∧
      linearExtremalNumber (pathHypergraph 4 r (by omega)) n ≤ (r + 1) * n / r := by
  have hAt := (linearPathFourConjectureAt_iff.mp
    ((linearPathFourConjecture_iff.mp hConj) r n hr)) hr
  have hmul : r * linearExtremalNumber (pathHypergraph 4 r (by omega)) n ≤ (r + 1) * n := by
    rw [pathHypergraph_four_eq_expansion (by omega) (by omega)]
    exact hAt.1
  exact ⟨hmul, (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa [mul_comm] using hmul)⟩

/-- Real-valued conditional upper bound for `pathHypergraph 4 r _` (`3 ≤ r`) under
`LinearPathFourConjecture`. -/
theorem linearExtremalNumber_pathHypergraph_four_real_le_of_conjecture
    (hConj : LinearPathFourConjecture) {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    (linearExtremalNumber (pathHypergraph 4 r (by omega)) n : ℝ) ≤
      ((r : ℝ) + 1) * n / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ hrpos]
  have hmul : (r : ℝ) * linearExtremalNumber (pathHypergraph 4 r (by omega)) n ≤
      ((r : ℝ) + 1) * (n : ℝ) := by
    exact_mod_cast (linearExtremalNumber_pathHypergraph_four_le_of_conjecture hConj hr n).1
  linarith

/-- Conditional extremal characterization on `Fin n` for `pathHypergraph 4 r _` (`3 ≤ r`) under
`LinearPathFourConjecture`. -/
theorem isLinear_not_embeds_pathFour_and_mul_card_edges_eq_iff_of_conjecture
    (hConj : LinearPathFourConjecture) {r n : ℕ} (hr : 3 ≤ r)
    (H : UniformHypergraph r (Fin n)) :
    (H.IsLinear ∧ ¬ (pathHypergraph 4 r (by omega)).Embeds H ∧
        r * #H.edges = (r + 1) * n) ↔
      ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
        (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1),
        H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by
  have hAt := (linearPathFourConjectureAt_iff.mp
    ((linearPathFourConjecture_iff.mp hConj) r n hr)) hr
  rw [pathHypergraph_four_eq_expansion (by omega) (by omega)]
  exact hAt.2 H

/-- Conditional exact linear Turán number for `pathHypergraph 4 r _` (`3 ≤ r`) under
`LinearPathFourConjecture` when `r ^ 2 ∣ n` and `S(2, r, r ^ 2)` exists. -/
theorem linearExtremalNumber_pathHypergraph_four_eq_of_conjecture
    (hConj : LinearPathFourConjecture) {r n : ℕ} (hr : 3 ≤ r) (hdvd : r ^ 2 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    linearExtremalNumber (pathHypergraph 4 r (by omega)) n = (r + 1) * n / r ∧
      r * linearExtremalNumber (pathHypergraph 4 r (by omega)) n = (r + 1) * n := by
  have hup := (linearExtremalNumber_pathHypergraph_four_le_of_conjecture hConj hr n).1
  have hlow := (le_linearExtremalNumber_pathHypergraph_four (by omega : 2 ≤ r) hdvd hS).2
  have hmul_eq : r * linearExtremalNumber (pathHypergraph 4 r (by omega)) n = (r + 1) * n :=
    le_antisymm hup hlow
  exact ⟨by rw [← hmul_eq, Nat.mul_div_right _ (by omega : 0 < r)], hmul_eq⟩

/-- Real-valued conditional exact linear Turán number for `pathHypergraph 4 r _` (`3 ≤ r`) under
`LinearPathFourConjecture` when `r ^ 2 ∣ n` and `S(2, r, r ^ 2)` exists. -/
theorem linearExtremalNumber_pathHypergraph_four_real_eq_of_conjecture
    (hConj : LinearPathFourConjecture) {r n : ℕ} (hr : 3 ≤ r) (hdvd : r ^ 2 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) :
    (linearExtremalNumber (pathHypergraph 4 r (by omega)) n : ℝ) =
      ((r : ℝ) + 1) * n / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [eq_div_iff hrpos.ne',
    mul_comm (linearExtremalNumber (pathHypergraph 4 r (by omega)) n : ℝ) (r : ℝ)]
  exact_mod_cast
    (linearExtremalNumber_pathHypergraph_four_eq_of_conjecture hConj hr hdvd hS).2

/-- Conditional necessary and sufficient equality criterion for `pathHypergraph 4 r _` (`3 ≤ r`)
across all `n : ℕ` under `LinearPathFourConjecture`. -/
theorem linearExtremalNumber_pathHypergraph_four_eq_iff_of_conjecture
    (hConj : LinearPathFourConjecture) {r n : ℕ} (hr : 3 ≤ r) :
    r * linearExtremalNumber (pathHypergraph 4 r (by omega)) n = (r + 1) * n ↔
      n = 0 ∨ (r ^ 2 ∣ n ∧ ∃ B : Finset (Finset (Fin (r ^ 2))), B.IsBIBD (r ^ 2) r 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := linearExtremalNumber_le_choose (pathHypergraph 4 r (by omega)) 0
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)] at hle
    have h0 : linearExtremalNumber (pathHypergraph 4 r (by omega)) 0 = 0 :=
      Nat.eq_zero_of_le_zero hle
    simp [h0]
  · refine ⟨fun hEq ↦ Or.inr ?_, fun h ↦ ?_⟩
    · have hnot_empty : ¬ (pathHypergraph 4 r (by omega)).Embeds (empty r (Fin n)) := by
        intro hemb
        obtain ⟨_, he₁, -⟩ := exists_edges_of_embeds_pathHypergraph_four (by omega) hemb
        simp at he₁
      rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
        ⟨H, hlin, hfree, hcard⟩
      have hHmul : r * #H.edges = (r + 1) * n := by simpa [hcard] using hEq
      rcases (isLinear_not_embeds_pathFour_and_mul_card_edges_eq_iff_of_conjecture
          hConj hr H).mp ⟨hlin, hfree, hHmul⟩ with ⟨m, B, hB, hiso⟩
      rcases isIso_iff.mp hiso with ⟨φ⟩
      have hcard_n : n = m * r ^ 2 := by
        calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
          _ = Fintype.card (Σ _i : Fin m, Fin (r ^ 2)) := Fintype.card_congr φ.toEquiv
          _ = m * r ^ 2 := by
              rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
                Fintype.card_fin]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hcard_n; omega
      exact ⟨⟨m, by rw [hcard_n, mul_comm]⟩, ⟨B ⟨0, hm_pos⟩, hB ⟨0, hm_pos⟩⟩⟩
    · rcases h with h0 | ⟨hdvd, hS⟩
      · omega
      · exact (linearExtremalNumber_pathHypergraph_four_eq_of_conjecture hConj hr hdvd hS).2

/-- Unconditionally proved base case `n = 0` of `LinearPathFourConjectureAt`: for every `r : ℕ`,
`LinearPathFourConjectureAt r 0` holds under standard Lean axioms. -/
theorem linearPathFourConjectureAt_zero (r : ℕ) : LinearPathFourConjectureAt r 0 := by
  rw [linearPathFourConjectureAt_iff]
  intro hr
  let hr2 : 2 ≤ r := by omega
  rw [← pathHypergraph_four_eq_expansion hr2 (by omega)]
  refine ⟨?_, fun H ↦ ?_⟩
  · have hle := linearExtremalNumber_le_choose (pathHypergraph 4 r hr2) 0
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)] at hle
    have h0 : linearExtremalNumber (pathHypergraph 4 r hr2) 0 = 0 :=
      Nat.eq_zero_of_le_zero hle
    simp [h0]
  · have hH_empty : H.edges = ∅ := by
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      obtain ⟨x, _⟩ := card_pos.mp (by rw [H.edge_card e he]; omega : 0 < #e)
      exact Fin.elim0 x
    constructor
    · intro _
      let B0 : Fin 0 → Finset (Finset (Fin (r ^ 2))) := Fin.elim0
      have hB0 : ∀ i : Fin 0, (B0 i).IsBIBD (r ^ 2) r 1 := fun i ↦ Fin.elim0 i
      let φ : Fin 0 ≃ Σ _i : Fin 0, Fin (r ^ 2) :=
        { toFun := Fin.elim0
          invFun := fun p ↦ Fin.elim0 p.1
          left_inv := fun x ↦ Fin.elim0 x
          right_inv := fun p ↦ Fin.elim0 p.1 }
      refine ⟨0, B0, hB0, isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩⟩
      rw [hH_empty]
      simp only [notMem_empty, mem_edges_sigmaUnion_iff, false_iff]
      rintro ⟨i, -⟩
      exact Fin.elim0 i
    · rintro ⟨m, B, hB, hiso⟩
      have h := isLinear_not_embeds_pathFour_and_mul_card_edges_eq_of_isIso_sigmaUnion hr2 hB hiso
      simpa [Fintype.card_fin] using h

/-- Unconditionally proved single-block case `n = r ^ 2` of `LinearPathFourConjectureAt`: for every
`r : ℕ`, `LinearPathFourConjectureAt r (r ^ 2)` holds under standard Lean axioms. -/
theorem linearPathFourConjectureAt_sq (r : ℕ) : LinearPathFourConjectureAt r (r ^ 2) := by
  rw [linearPathFourConjectureAt_iff]
  intro hr
  let hr2 : 2 ≤ r := by omega
  rw [← pathHypergraph_four_eq_expansion hr2 (by omega)]
  refine ⟨?_, fun H ↦ ?_⟩
  · have hle := linearExtremalNumber_pathHypergraph_four_sq_le hr2
    calc r * linearExtremalNumber (pathHypergraph 4 r hr2) (r ^ 2)
        ≤ r * (r * (r + 1)) := Nat.mul_le_mul_left r hle
      _ = (r + 1) * r ^ 2 := by ring
  · constructor
    · rintro ⟨hlin, -, hEq⟩
      have hH_edges : #H.edges = r * (r + 1) := by
        have hmul : r * #H.edges = r * (r * (r + 1)) := by
          calc r * #H.edges = (r + 1) * r ^ 2 := hEq
            _ = r * (r * (r + 1)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hmul
      have hchoose_eq : #H.edges * r.choose 2 = (Fintype.card (Fin (r ^ 2))).choose 2 := by
        have h2 : 2 * (#H.edges * r.choose 2) = 2 * (Fintype.card (Fin (r ^ 2))).choose 2 := by
          have hct : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
          rw [← mul_assoc, mul_comm 2 #H.edges, mul_assoc, hct r, hct (Fintype.card (Fin (r ^ 2))),
            hH_edges, Fintype.card_fin]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr2
          have h1 : (2 + d) ^ 2 - 1 = (2 + d - 1) * (2 + d + 1) := by
            zify [show 1 ≤ (2 + d) ^ 2 by nlinarith, show 1 ≤ 2 + d by omega]
            ring
          rw [h1]
          ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
      have hV2 : 2 ≤ Fintype.card (Fin (r ^ 2)) := by rw [Fintype.card_fin]; nlinarith
      have hbibd : H.edges.IsBIBD (r ^ 2) r 1 := by
        simpa [Fintype.card_fin] using (hlin.card_edges_mul_choose_eq_iff_isBIBD hr2 hV2).mp
          hchoose_eq
      let φ : Fin (r ^ 2) ≃ Σ _i : Fin 1, Fin (r ^ 2) :=
        { toFun := fun x ↦ ⟨0, x⟩
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl }
      refine ⟨1, fun _ ↦ H.edges, fun _ ↦ hbibd, isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩⟩
      rw [mem_edges_sigmaUnion_iff]
      constructor
      · intro he
        exact ⟨0, e, by simpa [edges_ofBIBD] using he, rfl⟩
      · rintro ⟨i, e₀, he₀, hmap⟩
        fin_cases i
        have heq : e₀ = e := Finset.map_injective φ.toEmbedding hmap
        subst heq
        simpa [edges_ofBIBD] using he₀
    · rintro ⟨m, B, hB, hiso⟩
      have h := isLinear_not_embeds_pathFour_and_mul_card_edges_eq_of_isIso_sigmaUnion hr2 hB hiso
      simpa [Fintype.card_fin] using h

end PathFourConjecture

end Papers.arxiv_2601_17325
