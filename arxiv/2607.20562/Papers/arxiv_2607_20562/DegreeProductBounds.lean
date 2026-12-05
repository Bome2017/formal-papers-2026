module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Taheri-Dehkordi, Amir Hossein
   Nokhodkar, Gholam Hossein Fath-Tabar, "Sharp Bounds on Diminished Sombor Index",
   arXiv:2607.20562 (v1), https://arxiv.org/abs/2607.20562. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20562.Indices

import Mathlib.Algebra.Order.Chebyshev

/-!
# Bounds on the Diminished Sombor Index via Degree-Product and Related Topological Indices

This module formalizes the first half of Section 3 of Taheri-Dehkordi, Nokhodkar, and Fath-Tabar,
*Sharp Bounds on Diminished Sombor Index* (`arXiv:2607.20562v1`), establishing sharp upper and
lower bounds for $DSO(G)$ in terms of $M_2(G)$, $R(G)$, $M_1(G)$, $GA(G)$, $H(G)$, and
$ISI(G)$, together with complete equality characterizations:

1. **Second Zagreb bound**:
   $DSO(G) \le \sqrt{m^2 - \frac{m}{2\Delta^2} M_2(G)}$, with equality iff $G$ is regular.
2. **Randić bounds**:
   $\frac{\delta}{\sqrt{2}} R(G) \le DSO(G) \le \frac{\Delta}{\sqrt{2}} R(G)$, with equality in
   either bound iff $G$ is regular.
3. **First Zagreb bounds**:
   $\frac{\delta \sqrt{2}\,m^2}{M_1(G)} \le DSO(G) \le m\sqrt{\frac{M_1(G) - m}{M_1(G)}}$, with
   equality in the lower bound iff $G$ is regular and in the upper bound iff $G \cong K_2$.
4. **Edge cubic-linear bound and minimum-degree first Zagreb bound**:
   $a^2 + b^2 \le \frac{(a + b)^3}{4c}$ for $a, b \ge c > 0$ (equality iff $a = b = c$) and
   $DSO(G) \le \sqrt{\frac{m\,M_1(G)}{4\delta}}$, with equality iff $G$ is regular.
5. **Geometric-arithmetic bounds**:
   $\frac{1}{\sqrt{2}} GA(G) \le DSO(G) \le \frac{1}{2}\sqrt{\frac{\Delta}{\delta} +
   \frac{\delta}{\Delta}}\,GA(G)$, with equality in the lower bound iff $G$ is regular and in the
   upper bound iff $G$ is regular or bipartite semiregular with part degrees $\Delta$ and $\delta$,
   plus evaluations comparing with the Albertson–$GA$ bounds on regular and biregular graphs.
6. **Harmonic and inverse-sum-indeg bound**:
   $DSO(G) \le \sqrt{\frac{H(G)}{2}(M_1(G) - 2\,ISI(G))}$, with equality iff $G$ is regular or
   bipartite semiregular with part degrees $\Delta$ and $\delta$, together with the sharpening
   comparison against $\frac{\sqrt{2}}{2}\sqrt{H(G)(M_1(G) - H(G))}$.

## Main declarations

- **Theorem `\ref{DSO-M2-Delta}`**: `diminishedSomborIndex_le_sqrt_sub_secondZagreb`,
  `diminishedSomborIndex_eq_sqrt_sub_secondZagreb_iff`.
- **Theorem `\ref{DSO-R}`**: `minDegree_div_sqrt_two_mul_randicIndex_le_diminishedSomborIndex`,
  `minDegree_div_sqrt_two_mul_randicIndex_eq_diminishedSomborIndex_iff`,
  `diminishedSomborIndex_le_maxDegree_div_sqrt_two_mul_randicIndex`,
  `diminishedSomborIndex_eq_maxDegree_div_sqrt_two_mul_randicIndex_iff`.
- **Theorem `\ref{DSO-M1}`**: `minDegree_mul_sqrt_two_mul_sq_div_firstZagrebIndex_le`,
  `minDegree_mul_sqrt_two_mul_sq_div_firstZagrebIndex_eq_iff`,
  `diminishedSomborIndex_le_card_mul_sqrt_firstZagrebIndex`,
  `diminishedSomborIndex_eq_card_mul_sqrt_firstZagrebIndex_iff`.
- **Lemma `\ref{edge}` and Theorem `\ref{M1new}`**: `sq_add_sq_le_cube_div_four`,
  `sq_add_sq_eq_cube_div_four_iff`, `diminishedSomborIndex_le_sqrt_card_mul_firstZagrebIndex`,
  `diminishedSomborIndex_eq_sqrt_card_mul_firstZagrebIndex_iff`.
- **Theorem `\ref{t3.6}` and Remark**: `one_div_sqrt_two_mul_geometricArithmeticIndex_le`,
  `one_div_sqrt_two_mul_geometricArithmeticIndex_eq_iff`,
  `diminishedSomborIndex_le_ratio_mul_geometricArithmeticIndex`,
  `diminishedSomborIndex_eq_ratio_mul_geometricArithmeticIndex_iff`, and evaluations on regular
  and biregular graphs.
- **Theorem `\ref{DSO-H-ISI-M1}` and Remark**:
  `diminishedSomborIndex_le_sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi`,
  `diminishedSomborIndex_eq_sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi_iff`,
  `harmonicIndex_le_two_mul_isiIndex`, `harmonicIndex_eq_two_mul_isiIndex_iff`,
  `sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi_le`.

## Source correspondence

Corresponds to `22_1_.tex` (`arXiv:2607.20562v1`, lines 205–750) in
`namespace Papers.arxiv_2607_20562`, matching the six result groups listed above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20562

open Finset SimpleGraph

/-! ### 0. Private Helpers -/

section Helpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma degree_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    0 < (G.degree u : ℝ) ∧ 0 < (G.degree v : ℝ) :=
  ⟨Nat.cast_pos.mpr (one_le_degree_of_adj h), Nat.cast_pos.mpr (one_le_degree_of_adj h.symm)⟩

private lemma card_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) : 0 < (#G.edgeFinset : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr hne)

private lemma minDegree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    0 < (G.minDegree : ℝ) := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
    have : Nonempty V := ⟨u₀⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    obtain ⟨w⟩ := hconn v u₀
    cases w with
    | nil => exact Nat.cast_pos.mpr (one_le_degree_of_adj hadj₀)
    | @cons _ b _ hvb _ => exact Nat.cast_pos.mpr (one_le_degree_of_adj hvb)

private lemma maxDegree_pos_of_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) : 0 < (G.maxDegree : ℝ) := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    exact Nat.cast_pos.mpr
      ((one_le_degree_of_adj (G.mem_edgeFinset.mp he)).trans (G.degree_le_maxDegree u₀))

private lemma firstZagrebIndex_pos_of_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) : 0 < G.firstZagrebIndex := by
  rw [firstZagrebIndex_def]
  exact G.edgeDegreeSum_pos _ hne fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := degree_pos_of_adj h; linarith

private lemma isRegularOfDegree_maxDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (hreg : G.IsRegular) :
    G.IsRegularOfDegree G.maxDegree := by
  obtain ⟨d, hd⟩ := hreg
  rwa [hd.maxDegree_eq]

private lemma diminishedSomborWeight_sq {x y : ℝ} :
    diminishedSomborWeight x y ^ 2 = (x ^ 2 + y ^ 2) / (x + y) ^ 2 := by
  rw [diminishedSomborWeight_def, div_pow, Real.sq_sqrt (by positivity)]

private noncomputable def diminishedSomborSqSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
    (fun _ _ ↦ by rw [diminishedSomborWeight_comm])

private lemma diminishedSomborIndex_sq_le_card_mul_sqSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    diminishedSomborIndex G ^ 2 ≤ (#G.edgeFinset : ℝ) * diminishedSomborSqSum G := by
  rw [diminishedSomborIndex_def, diminishedSomborSqSum, edgeDegreeSum_def, edgeWeightSum_def,
    edgeDegreeSum_def, edgeWeightSum_def]
  refine (sq_sum_le_card_mul_sum_sq (s := G.edgeFinset)
    (f := Sym2.lift ⟨fun u v ↦ diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
      fun _ _ ↦ diminishedSomborWeight_comm _ _⟩)).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

private lemma edgeDegreeSum_sub {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeDegreeSum (fun x y ↦ w₁ x y - w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeDegreeSum w₁ hw₁ - G.edgeDegreeSum w₂ hw₂ := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def,
    edgeDegreeSum_def, edgeWeightSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

private lemma edgeDegreeSum_eq_iff_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hle : ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ ↔
      ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v) := by
  rw [eq_comm, edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only [Sym2.lift_mk]
        exact sub_nonneg.mpr (hle u v (G.mem_edgeFinset.mp he))]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · have h0 := h s(u, v) (G.mem_edgeFinset.mpr huv)
    dsimp only [Sym2.lift_mk] at h0
    exact (sub_eq_zero.mp h0).symm
  · induction e using Sym2.ind with
    | _ u v =>
      dsimp only [Sym2.lift_mk]
      exact sub_eq_zero.mpr (h u v (G.mem_edgeFinset.mp he)).symm

private lemma diminishedSomborSqSum_eq_iff_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x)
    (hle : ∀ u v, G.Adj u v →
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ^ 2 ≤ w (G.degree u) (G.degree v))
    (hsq : diminishedSomborIndex G ^ 2 = (#G.edgeFinset : ℝ) * G.edgeDegreeSum w hw) :
    ∀ u v, G.Adj u v →
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ^ 2 =
        w (G.degree u) (G.degree v) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have h1 := diminishedSomborIndex_sq_le_card_mul_sqSum G
  have h2 : diminishedSomborSqSum G ≤ G.edgeDegreeSum w hw :=
    G.edgeDegreeSum_le_edgeDegreeSum _ _ hle
  have heq : diminishedSomborSqSum G = G.edgeDegreeSum w hw := by nlinarith
  exact (edgeDegreeSum_eq_iff_of_le G _ hw hle).mp heq

private lemma two_mul_card_sq_le_firstZagreb_mul_harmonic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) ^ 2 ≤ G.firstZagrebIndex * harmonicIndex G := by
  let a : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  let b : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ 1 / Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset a b
  have h1 : ∑ e ∈ G.edgeFinset, a e * b e = (#G.edgeFinset : ℝ) := by
    have hterm : ∀ e ∈ G.edgeFinset, a e * b e = 1 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := degree_pos_of_adj (G.mem_edgeFinset.mp he)
        simp only [a, b, Sym2.lift_mk, one_div]
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ e ∈ G.edgeFinset, a e ^ 2 = G.firstZagrebIndex := by
    rw [firstZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    exact Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact Real.sq_sqrt (by positivity)
  have h3 : ∑ e ∈ G.edgeFinset, b e ^ 2 = harmonicIndex G / 2 := by
    rw [harmonicIndex_def, edgeDegreeSum_def, edgeWeightSum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [b, Sym2.lift_mk, div_pow, one_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ))]
      ring
  rw [h1, h2, h3] at hcs
  linarith

private lemma isBiregularOfDegrees_max_min_of_exists {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (hnreg : ¬ G.IsRegular)
    (hex : ∃ r s : ℕ, G.IsBiregularOfDegrees r s) :
    G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree := by
  obtain ⟨r, s, hb⟩ := hex
  have hrs : r ≠ s := fun h ↦
    hnreg ((G.isBiregularOfDegrees_self_iff r).mp (h ▸ hb)).isRegular
  obtain ⟨e, he⟩ := hne
  have ⟨hur, hus⟩ : (∃ u, G.degree u = r) ∧ (∃ u, G.degree u = s) := by
    induction e using Sym2.ind with
    | _ u v =>
      rcases hb.2 (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  obtain ⟨ur, rfl⟩ := hur
  obtain ⟨us, rfl⟩ := hus
  have : Nonempty V := ⟨ur⟩
  have hmax : G.maxDegree = max (G.degree ur) (G.degree us) := by
    refine le_antisymm ?_ (max_le (G.degree_le_maxDegree ur) (G.degree_le_maxDegree us))
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    rw [hw]
    exact (hb.1 w).elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ h ▸ le_max_right _ _)
  have hmin : G.minDegree = min (G.degree ur) (G.degree us) := by
    refine le_antisymm (le_min (G.minDegree_le_degree ur) (G.minDegree_le_degree us)) ?_
    obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    rw [hw]
    exact (hb.1 w).elim (fun h ↦ h ▸ min_le_left _ _) (fun h ↦ h ▸ min_le_right _ _)
  have hb' : G.IsBiregularOfDegrees G.maxDegree G.minDegree := by
    rcases lt_trichotomy (G.degree ur) (G.degree us) with hlt | heq | hgt
    · rw [hmax, hmin, max_eq_right hlt.le, min_eq_left hlt.le]
      exact (G.isBiregularOfDegrees_comm _ _).mp hb
    · exact absurd heq hrs
    · rw [hmax, hmin, max_eq_left hgt.le, min_eq_right hgt.le]
      exact hb
  exact ⟨hb'.isBipartite (fun h ↦ hnreg ((G.isRegular_iff_minDegree_eq_maxDegree).mpr h.symm)), hb'⟩

end Helpers

/-! ### 1. Second Zagreb Upper Bound -/

section SecondZagrebBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma diminishedSomborWeight_sq_le_sub_secondZagreb {x y dmax : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hx : x ≤ dmax) (hy : y ≤ dmax) :
    diminishedSomborWeight x y ^ 2 ≤ 1 - (x * y) / (2 * dmax ^ 2) := by
  have hd : 0 < dmax := hx0.trans_le hx
  rw [diminishedSomborWeight_sq]
  have h1 : (x ^ 2 + y ^ 2) / (x + y) ^ 2 = 1 - (2 * x * y) / (x + y) ^ 2 := by
    field_simp [show x + y ≠ 0 by linarith]; ring
  have hsq : (x + y) ^ 2 ≤ 4 * dmax ^ 2 := by nlinarith
  have hdiv : (x * y) / (2 * dmax ^ 2) ≤ (2 * x * y) / (x + y) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hx0 hy0]
  linarith

private lemma edgeDegreeSum_one_sub_secondZagreb :
    G.edgeDegreeSum (fun x y ↦ 1 - ((x : ℝ) * (y : ℝ)) / (2 * (G.maxDegree : ℝ) ^ 2))
      (fun _ _ ↦ by rw [mul_comm]) =
    (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) := by
  rw [edgeDegreeSum_sub G (fun _ _ ↦ rfl) (fun _ _ ↦ by rw [mul_comm]), edgeDegreeSum_const,
    mul_one, secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def,
    edgeWeightSum_def, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

private lemma diminishedSomborIndex_sq_le_sub_secondZagreb :
    diminishedSomborIndex G ^ 2 ≤
      (#G.edgeFinset : ℝ) ^ 2 -
        (#G.edgeFinset : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2) * G.secondZagrebIndex := by
  have hsum :
      diminishedSomborSqSum G ≤
        (#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2) := by
    rw [← edgeDegreeSum_one_sub_secondZagreb]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
    obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
    exact diminishedSomborWeight_sq_le_sub_secondZagreb hu hv
      (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))
  calc diminishedSomborIndex G ^ 2
      ≤ (#G.edgeFinset : ℝ) * diminishedSomborSqSum G :=
        diminishedSomborIndex_sq_le_card_mul_sqSum G
    _ ≤ (#G.edgeFinset : ℝ) *
          ((#G.edgeFinset : ℝ) - G.secondZagrebIndex / (2 * (G.maxDegree : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (#G.edgeFinset : ℝ) ^ 2 -
          (#G.edgeFinset : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2) * G.secondZagrebIndex := by ring

/-- Upper bound for `diminishedSomborIndex` in terms of `secondZagrebIndex` and `maxDegree`:
$DSO(G) \le \sqrt{m^2 - \frac{m}{2\Delta^2} M_2(G)}$. -/
theorem diminishedSomborIndex_le_sqrt_sub_secondZagreb :
    diminishedSomborIndex G ≤
      Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 -
        (#G.edgeFinset : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2) * G.secondZagrebIndex) :=
  Real.le_sqrt_of_sq_le diminishedSomborIndex_sq_le_sub_secondZagreb

/-- Equality in `diminishedSomborIndex_le_sqrt_sub_secondZagreb` holds on a connected graph with at
least one edge if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_sqrt_sub_secondZagreb_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 -
        (#G.edgeFinset : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2) * G.secondZagrebIndex) ↔
    G.IsRegular := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_of_nonempty hne
  constructor
  · intro heq
    have hsq :
        diminishedSomborIndex G ^ 2 =
          (#G.edgeFinset : ℝ) *
            G.edgeDegreeSum (fun x y ↦ 1 - ((x : ℝ) * (y : ℝ)) / (2 * (G.maxDegree : ℝ) ^ 2))
              (fun _ _ ↦ by rw [mul_comm]) := by
      rw [edgeDegreeSum_one_sub_secondZagreb, heq,
        Real.sq_sqrt ((sq_nonneg _).trans diminishedSomborIndex_sq_le_sub_secondZagreb)]
      ring
    have hpt := diminishedSomborSqSum_eq_iff_of_le G hne _
      (fun u v huv ↦ by
        obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
        exact diminishedSomborWeight_sq_le_sub_secondZagreb hu hv
          (Nat.cast_le.mpr (G.degree_le_maxDegree u))
          (Nat.cast_le.mpr (G.degree_le_maxDegree v))) hsq
    refine ⟨G.maxDegree, (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne G.maxDegree).mp ?_⟩
    intro u v huv
    obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
    have h := hpt u v huv
    rw [diminishedSomborWeight_sq] at h
    have h1 :
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
            ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 =
          1 - (2 * (G.degree u : ℝ) * (G.degree v : ℝ)) /
            ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 := by
      field_simp [show (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 by linarith]; ring
    rw [h1] at h
    have h2 :
        (2 * (G.degree u : ℝ) * (G.degree v : ℝ)) /
            ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 =
          ((G.degree u : ℝ) * (G.degree v : ℝ)) / (2 * (G.maxDegree : ℝ) ^ 2) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have hsum_deg : (G.degree u : ℝ) + (G.degree v : ℝ) = 2 * (G.maxDegree : ℝ) :=
      (sq_eq_sq₀ (by linarith) (by linarith)).mp
        (mul_left_cancel₀ (mul_pos hu hv).ne' (by linear_combination -h2))
    have hdu : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree u)
    have hdv : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
    have hu_eq : (G.degree u : ℝ) = (G.maxDegree : ℝ) := by linarith
    have hv_eq : (G.degree v : ℝ) = (G.maxDegree : ℝ) := by linarith
    exact ⟨Nat.cast_injective hu_eq, Nat.cast_injective hv_eq⟩
  · intro hreg
    have : Nonempty V := hconn.nonempty
    have hregΔ := isRegularOfDegree_maxDegree hreg
    rw [diminishedSomborIndex_of_isRegularOfDegree G (Nat.cast_pos.mp hΔ) hregΔ,
      hregΔ.secondZagrebIndex_eq]
    have harg :
        (#G.edgeFinset : ℝ) ^ 2 -
          (#G.edgeFinset : ℝ) / (2 * (G.maxDegree : ℝ) ^ 2) *
            ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) =
        ((#G.edgeFinset : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hΔ.ne']; ring
    rw [harg, Real.sqrt_sq (by positivity)]

end SecondZagrebBound

/-! ### 2. Randić Bounds -/

section RandicBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma minDegree_div_sqrt_two_mul_randicWeight_le {x y dmin : ℝ}
    (hd : 0 < dmin) (hx : dmin ≤ x) (hy : dmin ≤ y) :
    (dmin / Real.sqrt 2) * randicWeight x y ≤ diminishedSomborWeight x y := by
  have hx0 : 0 < x := hd.trans_le hx
  have hy0 : 0 < y := hd.trans_le hy
  rw [randicWeight_def, diminishedSomborWeight_def, div_mul_div_comm, mul_one,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by linarith)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (2 * (x * y))) ^ 2 =
      (x ^ 2 + y ^ 2) * (2 * (x * y)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [h1]
  have hxy : dmin ^ 2 ≤ x * y := by nlinarith
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

private lemma minDegree_div_sqrt_two_mul_randicWeight_eq_iff {x y dmin : ℝ}
    (hd : 0 < dmin) (hx : dmin ≤ x) (hy : dmin ≤ y) :
    (dmin / Real.sqrt 2) * randicWeight x y = diminishedSomborWeight x y ↔
      x = dmin ∧ y = dmin := by
  have hx0 : 0 < x := hd.trans_le hx
  have hy0 : 0 < y := hd.trans_le hy
  constructor
  · intro heq
    rw [randicWeight_def, diminishedSomborWeight_def, div_mul_div_comm, mul_one,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' (by linarith)] at heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (2 * (x * y))) ^ 2 =
        (x ^ 2 + y ^ 2) * (2 * (x * y)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [h1] at hsq
    have hxy : dmin ^ 2 ≤ x * y := by nlinarith
    have hzero : 2 * (x * y - dmin ^ 2) * (x ^ 2 + y ^ 2) + dmin ^ 2 * (x - y) ^ 2 = 0 := by
      linarith [show (x ^ 2 + y ^ 2) * (2 * (x * y)) - (dmin * (x + y)) ^ 2 =
        2 * (x * y - dmin ^ 2) * (x ^ 2 + y ^ 2) + dmin ^ 2 * (x - y) ^ 2 by ring]
    have hdiff : x = y := by
      have : dmin ^ 2 * (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (pow_ne_zero 2 hd.ne')
      · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    rw [← hdiff] at hsq
    have hxd : x = dmin := (sq_eq_sq₀ hx0.le hd.le).mp (by nlinarith)
    exact ⟨hxd, hdiff.symm.trans hxd⟩
  · rintro ⟨rfl, rfl⟩
    rw [randicWeight_self hd.le, diminishedSomborWeight_self hd]
    field_simp [hd.ne']

private lemma diminishedSomborWeight_le_maxDegree_div_sqrt_two_mul_randicWeight {x y dmax : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hx : x ≤ dmax) (hy : y ≤ dmax) :
    diminishedSomborWeight x y ≤ (dmax / Real.sqrt 2) * randicWeight x y := by
  have hd : 0 < dmax := hx0.trans_le hx
  rw [randicWeight_def, diminishedSomborWeight_def, div_mul_div_comm, mul_one,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by positivity))]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (2 * (x * y))) ^ 2 =
      (x ^ 2 + y ^ 2) * (2 * (x * y)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [h1]
  have hxy : 2 * x * y ≤ dmax * (x + y) := by
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hy), mul_nonneg hy0.le (sub_nonneg.mpr hx)]
  have hsq : x ^ 2 + y ^ 2 ≤ dmax * (x + y) := by
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx), mul_nonneg hy0.le (sub_nonneg.mpr hy)]
  nlinarith [mul_pos hx0 hy0]

private lemma diminishedSomborWeight_eq_maxDegree_div_sqrt_two_mul_randicWeight_iff {x y dmax : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hx : x ≤ dmax) (hy : y ≤ dmax) :
    diminishedSomborWeight x y = (dmax / Real.sqrt 2) * randicWeight x y ↔
      x = dmax ∧ y = dmax := by
  have hd : 0 < dmax := hx0.trans_le hx
  constructor
  · intro heq
    rw [randicWeight_def, diminishedSomborWeight_def, div_mul_div_comm, mul_one,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_div_iff (by linarith) (Real.sqrt_pos.mpr (by positivity)).ne'] at heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (2 * (x * y))) ^ 2 =
        (x ^ 2 + y ^ 2) * (2 * (x * y)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [h1] at hsq
    have hxy : 2 * x * y ≤ dmax * (x + y) := by
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hy), mul_nonneg hy0.le (sub_nonneg.mpr hx)]
    have hsq' : x ^ 2 + y ^ 2 ≤ dmax * (x + y) := by
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx), mul_nonneg hy0.le (sub_nonneg.mpr hy)]
    have hsq_eq : x ^ 2 + y ^ 2 = dmax * (x + y) := by nlinarith [mul_pos hx0 hy0]
    have hx_eq : x * (dmax - x) = 0 := by
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx), mul_nonneg hy0.le (sub_nonneg.mpr hy)]
    have hy_eq : y * (dmax - y) = 0 := by
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx), mul_nonneg hy0.le (sub_nonneg.mpr hy)]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hx_eq).resolve_left hx0.ne')).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp hy_eq).resolve_left hy0.ne')).symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [randicWeight_self hd.le, diminishedSomborWeight_self hd]
    field_simp [hd.ne']

/-- Lower bound for `diminishedSomborIndex` in terms of `minDegree` and `randicIndex`:
$\frac{\delta}{\sqrt{2}} R(G) \le DSO(G)$ for a connected finite simple graph with at least one
edge. -/
theorem minDegree_div_sqrt_two_mul_randicIndex_le_diminishedSomborIndex
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    ((G.minDegree : ℝ) / Real.sqrt 2) * G.randicIndex ≤ diminishedSomborIndex G := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  rw [G.randicIndex_eq_edgeDegreeSum_randicWeight, ← G.edgeDegreeSum_mul_left,
    diminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦
    minDegree_div_sqrt_two_mul_randicWeight_le hδ
      (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.minDegree_le_degree v))

/-- Equality in `minDegree_div_sqrt_two_mul_randicIndex_le_diminishedSomborIndex` holds if and
only if `G` is regular. -/
theorem minDegree_div_sqrt_two_mul_randicIndex_eq_diminishedSomborIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    ((G.minDegree : ℝ) / Real.sqrt 2) * G.randicIndex = diminishedSomborIndex G ↔
      G.IsRegular := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  constructor
  · intro heq
    rw [G.randicIndex_eq_edgeDegreeSum_randicWeight, ← G.edgeDegreeSum_mul_left,
      diminishedSomborIndex_def] at heq
    have hpt := (edgeDegreeSum_eq_iff_of_le G _ _ fun u v _ ↦
      minDegree_div_sqrt_two_mul_randicWeight_le hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v))).mp heq
    refine ⟨G.minDegree, (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne G.minDegree).mp ?_⟩
    intro u v huv
    obtain ⟨hu, hv⟩ := (minDegree_div_sqrt_two_mul_randicWeight_eq_iff hδ
      (Nat.cast_le.mpr (G.minDegree_le_degree u))
      (Nat.cast_le.mpr (G.minDegree_le_degree v))).mp (hpt u v huv)
    exact ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩
  · intro hreg
    have hregδ := hreg.isRegularOfDegree_minDegree
    rw [diminishedSomborIndex_of_isRegularOfDegree G (Nat.cast_pos.mp hδ) hregδ,
      hregδ.randicIndex_eq]
    field_simp [hδ.ne']

/-- Upper bound for `diminishedSomborIndex` in terms of `maxDegree` and `randicIndex`:
$DSO(G) \le \frac{\Delta}{\sqrt{2}} R(G)$. -/
theorem diminishedSomborIndex_le_maxDegree_div_sqrt_two_mul_randicIndex :
    diminishedSomborIndex G ≤ ((G.maxDegree : ℝ) / Real.sqrt 2) * G.randicIndex := by
  rw [G.randicIndex_eq_edgeDegreeSum_randicWeight, ← G.edgeDegreeSum_mul_left,
    diminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ by
    obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
    exact diminishedSomborWeight_le_maxDegree_div_sqrt_two_mul_randicWeight hu hv
      (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))

/-- Equality in `diminishedSomborIndex_le_maxDegree_div_sqrt_two_mul_randicIndex` holds on a
connected graph with at least one edge if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_maxDegree_div_sqrt_two_mul_randicIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G = ((G.maxDegree : ℝ) / Real.sqrt 2) * G.randicIndex ↔
      G.IsRegular := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_of_nonempty hne
  constructor
  · intro heq
    rw [G.randicIndex_eq_edgeDegreeSum_randicWeight, ← G.edgeDegreeSum_mul_left,
      diminishedSomborIndex_def] at heq
    have hpt := (edgeDegreeSum_eq_iff_of_le G _ _ fun u v huv ↦ by
      obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
      exact diminishedSomborWeight_le_maxDegree_div_sqrt_two_mul_randicWeight hu hv
        (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))).mp heq
    refine ⟨G.maxDegree, (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne G.maxDegree).mp ?_⟩
    intro u v huv
    obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
    obtain ⟨hu', hv'⟩ :=
      (diminishedSomborWeight_eq_maxDegree_div_sqrt_two_mul_randicWeight_iff hu hv
        (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))).mp (hpt u v huv)
    exact ⟨Nat.cast_injective hu', Nat.cast_injective hv'⟩
  · intro hreg
    have : Nonempty V := hconn.nonempty
    have hregΔ := isRegularOfDegree_maxDegree hreg
    rw [diminishedSomborIndex_of_isRegularOfDegree G (Nat.cast_pos.mp hΔ) hregΔ,
      hregΔ.randicIndex_eq]
    field_simp [hΔ.ne']

end RandicBounds

/-! ### 3. First Zagreb Bounds -/

section FirstZagrebBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma harmonicIndex_le_randicIndex : harmonicIndex G ≤ G.randicIndex := by
  rw [harmonicIndex_def, G.randicIndex_eq_edgeDegreeSum_randicWeight]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
  obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
  rw [randicWeight_def, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (mul_pos hu hv)), one_mul]
  refine (sq_le_sq₀ (by positivity) (by linarith)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]

private lemma two_mul_sq_div_firstZagrebIndex_le_harmonicIndex (hne : G.edgeFinset.Nonempty) :
    2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex ≤ harmonicIndex G := by
  rw [div_le_iff₀ (firstZagrebIndex_pos_of_nonempty hne)]
  exact (two_mul_card_sq_le_firstZagreb_mul_harmonic G).trans_eq (mul_comm _ _)

private lemma minDegree_mul_sqrt_two_rewrite :
    (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex =
      ((G.minDegree : ℝ) / Real.sqrt 2) * (2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex
      = ((G.minDegree : ℝ) / Real.sqrt 2) *
          ((Real.sqrt 2 * Real.sqrt 2) * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) := by
        field_simp [h2]
    _ = ((G.minDegree : ℝ) / Real.sqrt 2) *
          (2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) := by rw [hsq2]

/-- Lower bound for `diminishedSomborIndex` in terms of `minDegree`, edge count, and
`firstZagrebIndex`: $\frac{\delta \sqrt{2}\,m^2}{M_1(G)} \le DSO(G)$ for a connected finite
simple graph with at least one edge. -/
theorem minDegree_mul_sqrt_two_mul_sq_div_firstZagrebIndex_le
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex ≤
      diminishedSomborIndex G := by
  rw [minDegree_mul_sqrt_two_rewrite]
  exact (mul_le_mul_of_nonneg_left
    ((two_mul_sq_div_firstZagrebIndex_le_harmonicIndex hne).trans harmonicIndex_le_randicIndex)
    (by positivity)).trans
    (minDegree_div_sqrt_two_mul_randicIndex_le_diminishedSomborIndex hconn hne)

/-- Equality in `minDegree_mul_sqrt_two_mul_sq_div_firstZagrebIndex_le` holds if and only if `G`
is regular. -/
theorem minDegree_mul_sqrt_two_mul_sq_div_firstZagrebIndex_eq_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex =
      diminishedSomborIndex G ↔
    G.IsRegular := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · intro heq
    rw [minDegree_mul_sqrt_two_rewrite] at heq
    have hmid :
        ((G.minDegree : ℝ) / Real.sqrt 2) * (2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) ≤
          ((G.minDegree : ℝ) / Real.sqrt 2) * G.randicIndex :=
      mul_le_mul_of_nonneg_left
        ((two_mul_sq_div_firstZagrebIndex_le_harmonicIndex hne).trans harmonicIndex_le_randicIndex)
        (by positivity)
    exact (minDegree_div_sqrt_two_mul_randicIndex_eq_diminishedSomborIndex_iff hconn hne).mp
      (le_antisymm (minDegree_div_sqrt_two_mul_randicIndex_le_diminishedSomborIndex hconn hne)
        (heq ▸ hmid))
  · intro hreg
    have hregδ := hreg.isRegularOfDegree_minDegree
    rw [diminishedSomborIndex_of_isRegularOfDegree G (Nat.cast_pos.mp hδ) hregδ,
      hregδ.firstZagrebIndex_eq]
    have hm : (#G.edgeFinset : ℝ) ≠ 0 := (card_edgeFinset_pos hne).ne'
    calc (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 /
            ((#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)))
        = (G.minDegree : ℝ) * Real.sqrt 2 * (#G.edgeFinset : ℝ) ^ 2 /
            ((#G.edgeFinset : ℝ) * ((Real.sqrt 2 * Real.sqrt 2) * (G.minDegree : ℝ))) := by
          rw [hsq2]
      _ = (#G.edgeFinset : ℝ) / Real.sqrt 2 := by field_simp [h2, hδ.ne', hm]

private lemma diminishedSomborWeight_sq_le_one_sub_inv {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    diminishedSomborWeight x y ^ 2 ≤ 1 - 1 / (x + y) := by
  rw [diminishedSomborWeight_sq,
    show 1 - 1 / (x + y) = (x + y - 1) / (x + y) by field_simp [show x + y ≠ 0 by linarith],
    div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

private lemma diminishedSomborWeight_sq_eq_one_sub_inv_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    diminishedSomborWeight x y ^ 2 = 1 - 1 / (x + y) ↔ x = 1 ∧ y = 1 := by
  rw [diminishedSomborWeight_sq,
    show 1 - 1 / (x + y) = (x + y - 1) / (x + y) by field_simp [show x + y ≠ 0 by linarith],
    div_eq_div_iff (by positivity) (by linarith)]
  constructor
  · intro heq
    have hxy1 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx hy
    have hprod : (x - 1) * (y - 1) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    rcases mul_eq_zero.mp hprod with hx1 | hy1
    · have hx' : x = 1 := sub_eq_zero.mp hx1; exact ⟨hx', by nlinarith⟩
    · have hy' : y = 1 := sub_eq_zero.mp hy1; exact ⟨by nlinarith, hy'⟩
  · rintro ⟨rfl, rfl⟩; ring

private lemma edgeDegreeSum_one_sub_inv :
    G.edgeDegreeSum (fun x y ↦ 1 - 1 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) =
      (#G.edgeFinset : ℝ) - harmonicIndex G / 2 := by
  rw [edgeDegreeSum_sub G (fun _ _ ↦ rfl) (fun _ _ ↦ by rw [add_comm]), edgeDegreeSum_const,
    mul_one, harmonicIndex_def, edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def,
    edgeWeightSum_def, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

private lemma card_le_firstZagrebIndex : (#G.edgeFinset : ℝ) ≤ G.firstZagrebIndex := by
  have h1 : (#G.edgeFinset : ℝ) * 2 ≤ G.firstZagrebIndex := by
    rw [firstZagrebIndex_def]
    exact G.card_mul_le_edgeDegreeSum _ fun u v huv ↦ by
      have hu : (1 : ℝ) ≤ G.degree u := Nat.one_le_cast.mpr (one_le_degree_of_adj huv)
      have hv : (1 : ℝ) ≤ G.degree v := Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm)
      linarith
  linarith [show (0 : ℝ) ≤ (#G.edgeFinset : ℝ) from Nat.cast_nonneg _]

private lemma diminishedSomborIndex_sq_le_card_sq_mul_ratio (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ^ 2 ≤
      (#G.edgeFinset : ℝ) ^ 2 *
        ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) := by
  have hM1 : 0 < G.firstZagrebIndex := firstZagrebIndex_pos_of_nonempty hne
  have hm : 0 ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
  have hsum : diminishedSomborSqSum G ≤ (#G.edgeFinset : ℝ) - harmonicIndex G / 2 := by
    rw [← edgeDegreeSum_one_sub_inv]
    exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦
      diminishedSomborWeight_sq_le_one_sub_inv
        (Nat.one_le_cast.mpr (one_le_degree_of_adj huv))
        (Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm))
  have hH : (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex ≤ harmonicIndex G / 2 := by
    have := two_mul_sq_div_firstZagrebIndex_le_harmonicIndex hne
    linarith [show 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex =
      2 * ((#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) by ring]
  calc diminishedSomborIndex G ^ 2
      ≤ (#G.edgeFinset : ℝ) * diminishedSomborSqSum G :=
        diminishedSomborIndex_sq_le_card_mul_sqSum G
    _ ≤ (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - harmonicIndex G / 2) :=
        mul_le_mul_of_nonneg_left hsum hm
    _ ≤ (#G.edgeFinset : ℝ) *
          ((#G.edgeFinset : ℝ) - (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hH _) hm
    _ = (#G.edgeFinset : ℝ) ^ 2 *
          ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) := by
        field_simp [hM1.ne']

/-- Upper bound for `diminishedSomborIndex` in terms of edge count and `firstZagrebIndex`:
$DSO(G) \le m\sqrt{\frac{M_1(G) - m}{M_1(G)}}$ for a finite simple graph with at least one
edge. -/
theorem diminishedSomborIndex_le_card_mul_sqrt_firstZagrebIndex
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      (#G.edgeFinset : ℝ) *
        Real.sqrt ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) := by
  have hM1 : 0 < G.firstZagrebIndex := firstZagrebIndex_pos_of_nonempty hne
  have hratio : 0 ≤ (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex :=
    div_nonneg (sub_nonneg.mpr card_le_firstZagrebIndex) hM1.le
  refine (sq_le_sq₀ (diminishedSomborIndex_nonneg G) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hratio]
  exact diminishedSomborIndex_sq_le_card_sq_mul_ratio hne

/-- Equality in `diminishedSomborIndex_le_card_mul_sqrt_firstZagrebIndex` holds on a connected
graph with at least one edge if and only if `G` is isomorphic to $K_2$. -/
theorem diminishedSomborIndex_eq_card_mul_sqrt_firstZagrebIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      (#G.edgeFinset : ℝ) *
        Real.sqrt ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) ↔
    Nonempty (G ≃g completeGraph (Fin 2)) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos hne
  have hM1 : 0 < G.firstZagrebIndex := firstZagrebIndex_pos_of_nonempty hne
  have hratio : 0 ≤ (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex :=
    div_nonneg (sub_nonneg.mpr card_le_firstZagrebIndex) hM1.le
  constructor
  · intro heq
    have hsq :
        diminishedSomborIndex G ^ 2 =
          (#G.edgeFinset : ℝ) ^ 2 *
            ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) heq
      rw [mul_pow, Real.sq_sqrt hratio] at this
      exact this
    have hH : (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex ≤ harmonicIndex G / 2 := by
      have := two_mul_sq_div_firstZagrebIndex_le_harmonicIndex hne
      linarith [show 2 * (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex =
        2 * ((#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) by ring]
    have h1 := diminishedSomborIndex_sq_le_card_mul_sqSum G
    have h2 : diminishedSomborSqSum G ≤ (#G.edgeFinset : ℝ) - harmonicIndex G / 2 := by
      rw [← edgeDegreeSum_one_sub_inv]
      exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦
        diminishedSomborWeight_sq_le_one_sub_inv
          (Nat.one_le_cast.mpr (one_le_degree_of_adj huv))
          (Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm))
    have h3 :
        (#G.edgeFinset : ℝ) *
          ((#G.edgeFinset : ℝ) - (#G.edgeFinset : ℝ) ^ 2 / G.firstZagrebIndex) =
        (#G.edgeFinset : ℝ) ^ 2 *
          ((G.firstZagrebIndex - (#G.edgeFinset : ℝ)) / G.firstZagrebIndex) := by
      field_simp [hM1.ne']
    have hsq' :
        diminishedSomborIndex G ^ 2 =
          (#G.edgeFinset : ℝ) *
            G.edgeDegreeSum (fun x y ↦ 1 - 1 / ((x : ℝ) + (y : ℝ)))
              (fun _ _ ↦ by rw [add_comm]) := by
      rw [edgeDegreeSum_one_sub_inv]; nlinarith
    have hpt := diminishedSomborSqSum_eq_iff_of_le G hne _
      (fun u v huv ↦ diminishedSomborWeight_sq_le_one_sub_inv
        (Nat.one_le_cast.mpr (one_le_degree_of_adj huv))
        (Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm))) hsq'
    refine (forall_adj_degree_eq_one_iff_iso_K2 hconn hne).mp fun u v huv ↦ ?_
    obtain ⟨hu, hv⟩ := (diminishedSomborWeight_sq_eq_one_sub_inv_iff
      (Nat.one_le_cast.mpr (one_le_degree_of_adj huv))
      (Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm))).mp (hpt u v huv)
    exact ⟨Nat.cast_injective (hu.trans Nat.cast_one.symm),
      Nat.cast_injective (hv.trans Nat.cast_one.symm)⟩
  · rintro ⟨φ⟩
    have hm1 : (#G.edgeFinset : ℝ) = 1 := by
      have : #G.edgeFinset = #(completeGraph (Fin 2)).edgeFinset :=
        Finset.card_bij (fun e _ ↦ Sym2.map φ e)
          (fun e he ↦ (completeGraph (Fin 2)).mem_edgeFinset.mpr <| by
            induction e using Sym2.ind with
            | _ u v => exact φ.map_adj_iff.mpr (G.mem_edgeFinset.mp he))
          (fun _ _ _ _ h ↦ Sym2.map.injective φ.injective h)
          (fun e he ↦ ⟨Sym2.map φ.symm e, G.mem_edgeFinset.mpr <| by
            induction e using Sym2.ind with
            | _ u v =>
              exact φ.symm.map_adj_iff.mpr ((completeGraph (Fin 2)).mem_edgeFinset.mp he),
            by induction e using Sym2.ind with | _ u v => simp⟩)
      rw [this, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
    have hM1_2 : G.firstZagrebIndex = 2 := by
      rw [φ.firstZagrebIndex_eq, firstZagrebIndex_top, Fintype.card_fin]; norm_num
    have hreg : G.IsRegularOfDegree 1 := fun u ↦
      (φ.degree_eq u).symm.trans (IsRegularOfDegree.top (φ u))
    rw [diminishedSomborIndex_of_isRegularOfDegree G Nat.one_pos hreg, hm1, hM1_2]
    norm_num [one_div, Real.sqrt_inv]

end FirstZagrebBounds

/-! ### 4. Cubic-Linear Lemma and Minimum-Degree Zagreb Bound -/

section CubicLinearAndM1New

/-- For real numbers $a, b \ge c > 0$, $a^2 + b^2 \le \frac{(a + b)^3}{4c}$. -/
theorem sq_add_sq_le_cube_div_four {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    a ^ 2 + b ^ 2 ≤ (a + b) ^ 3 / (4 * c) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ a + b - 2 * c := by linarith
  have h2 : 0 ≤ (a + b - c) ^ 2 + 3 * c ^ 2 := by nlinarith [sq_nonneg (a + b - c), sq_nonneg c]
  have h3 : 0 ≤ 8 * c * (a - c) * (b - c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
  linarith [mul_nonneg h1 h2, show (a + b) ^ 3 - 4 * c * (a ^ 2 + b ^ 2) =
    (a + b - 2 * c) * ((a + b - c) ^ 2 + 3 * c ^ 2) + 8 * c * (a - c) * (b - c) by ring]

/-- Equality in `sq_add_sq_le_cube_div_four` holds if and only if $a = c$ and $b = c$. -/
theorem sq_add_sq_eq_cube_div_four_iff {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    a ^ 2 + b ^ 2 = (a + b) ^ 3 / (4 * c) ↔ a = c ∧ b = c := by
  rw [eq_div_iff (by positivity)]
  constructor
  · intro heq
    have h1 : 0 ≤ a + b - 2 * c := by linarith
    have h2 : 0 < (a + b - c) ^ 2 + 3 * c ^ 2 := by nlinarith [sq_nonneg (a + b - c), sq_nonneg c]
    have h3 : 0 ≤ 8 * c * (a - c) * (b - c) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le) (sub_nonneg.mpr ha))
        (sub_nonneg.mpr hb)
    have hprod : (a + b - 2 * c) * ((a + b - c) ^ 2 + 3 * c ^ 2) = 0 := by
      linarith [mul_nonneg h1 h2.le, show (a + b) ^ 3 - 4 * c * (a ^ 2 + b ^ 2) =
        (a + b - 2 * c) * ((a + b - c) ^ 2 + 3 * c ^ 2) + 8 * c * (a - c) * (b - c) by ring]
    rcases mul_eq_zero.mp hprod with hlin | hpos
    · exact ⟨by linarith, by linarith⟩
    · exact absurd hpos h2.ne'
  · rintro ⟨rfl, rfl⟩; ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma diminishedSomborWeight_sq_le_add_div_four {x y dmin : ℝ}
    (hd : 0 < dmin) (hx : dmin ≤ x) (hy : dmin ≤ y) :
    diminishedSomborWeight x y ^ 2 ≤ (x + y) / (4 * dmin) := by
  have hxy : 0 < x + y := by linarith
  rw [diminishedSomborWeight_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (x ^ 2 + y ^ 2) * (4 * dmin) ≤ (x + y) ^ 3 :=
    (le_div_iff₀ (by positivity)).mp (sq_add_sq_le_cube_div_four hd hx hy)
  nlinarith [sq_nonneg (x + y)]

private lemma diminishedSomborWeight_sq_eq_add_div_four_iff {x y dmin : ℝ}
    (hd : 0 < dmin) (hx : dmin ≤ x) (hy : dmin ≤ y) :
    diminishedSomborWeight x y ^ 2 = (x + y) / (4 * dmin) ↔ x = dmin ∧ y = dmin := by
  have hxy : 0 < x + y := by linarith
  rw [diminishedSomborWeight_sq, div_eq_div_iff (by positivity) (by positivity),
    show (x + y) * (x + y) ^ 2 = (x + y) ^ 3 by ring, ← eq_div_iff (by positivity)]
  exact sq_add_sq_eq_cube_div_four_iff hd hx hy

private lemma edgeDegreeSum_add_div_four :
    G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) / (4 * (G.minDegree : ℝ)))
      (fun _ _ ↦ by rw [add_comm]) = G.firstZagrebIndex / (4 * (G.minDegree : ℝ)) := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, firstZagrebIndex_def, edgeDegreeSum_def,
    edgeWeightSum_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

/-- Upper bound for `diminishedSomborIndex` in terms of edge count, `firstZagrebIndex`, and
`minDegree`: $DSO(G) \le \sqrt{\frac{m\,M_1(G)}{4\delta}}$ for a connected finite simple graph
with at least one edge. -/
theorem diminishedSomborIndex_le_sqrt_card_mul_firstZagrebIndex
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      Real.sqrt ((#G.edgeFinset : ℝ) * G.firstZagrebIndex / (4 * (G.minDegree : ℝ))) := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  have hsum : diminishedSomborSqSum G ≤ G.firstZagrebIndex / (4 * (G.minDegree : ℝ)) := by
    rw [← edgeDegreeSum_add_div_four]
    exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦
      diminishedSomborWeight_sq_le_add_div_four hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.minDegree_le_degree v))
  refine Real.le_sqrt_of_sq_le ?_
  calc diminishedSomborIndex G ^ 2
      ≤ (#G.edgeFinset : ℝ) * diminishedSomborSqSum G :=
        diminishedSomborIndex_sq_le_card_mul_sqSum G
    _ ≤ (#G.edgeFinset : ℝ) * (G.firstZagrebIndex / (4 * (G.minDegree : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (#G.edgeFinset : ℝ) * G.firstZagrebIndex / (4 * (G.minDegree : ℝ)) := by ring

/-- Equality in `diminishedSomborIndex_le_sqrt_card_mul_firstZagrebIndex` holds if and only if `G`
is regular. -/
theorem diminishedSomborIndex_eq_sqrt_card_mul_firstZagrebIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      Real.sqrt ((#G.edgeFinset : ℝ) * G.firstZagrebIndex / (4 * (G.minDegree : ℝ))) ↔
    G.IsRegular := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  constructor
  · intro heq
    have hsq :
        diminishedSomborIndex G ^ 2 =
          (#G.edgeFinset : ℝ) *
            G.edgeDegreeSum (fun x y ↦ ((x : ℝ) + (y : ℝ)) / (4 * (G.minDegree : ℝ)))
              (fun _ _ ↦ by rw [add_comm]) := by
      have hrhs : 0 ≤ (#G.edgeFinset : ℝ) * G.firstZagrebIndex / (4 * (G.minDegree : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) G.firstZagrebIndex_nonneg) (by positivity)
      rw [edgeDegreeSum_add_div_four, heq, Real.sq_sqrt hrhs]
      ring
    have hpt := diminishedSomborSqSum_eq_iff_of_le G hne _
      (fun u v _ ↦ diminishedSomborWeight_sq_le_add_div_four hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v))) hsq
    refine ⟨G.minDegree, (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne G.minDegree).mp ?_⟩
    intro u v huv
    obtain ⟨hu, hv⟩ := (diminishedSomborWeight_sq_eq_add_div_four_iff hδ
      (Nat.cast_le.mpr (G.minDegree_le_degree u))
      (Nat.cast_le.mpr (G.minDegree_le_degree v))).mp (hpt u v huv)
    exact ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩
  · intro hreg
    have hregδ := hreg.isRegularOfDegree_minDegree
    rw [diminishedSomborIndex_of_isRegularOfDegree G (Nat.cast_pos.mp hδ) hregδ,
      hregδ.firstZagrebIndex_eq]
    have harg :
        (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ))) /
            (4 * (G.minDegree : ℝ)) =
          ((#G.edgeFinset : ℝ) / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hδ.ne']; ring
    rw [harg, Real.sqrt_sq (by positivity)]

end CubicLinearAndM1New

/-! ### 5. Geometric-Arithmetic Bounds and Remark -/

section GeometricArithmeticBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma one_div_sqrt_two_mul_gaWeight_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1 / Real.sqrt 2) * gaWeight x y ≤ diminishedSomborWeight x y := by
  rw [gaWeight_def, diminishedSomborWeight_def, div_mul_div_comm, one_mul,
    div_le_div_iff₀ (by positivity) (by linarith)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have h1 : (2 * Real.sqrt (x * y) * (x + y)) ^ 2 = 4 * (x * y) * (x + y) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2 : (Real.sqrt (x ^ 2 + y ^ 2) * (Real.sqrt 2 * (x + y))) ^ 2 =
      (x ^ 2 + y ^ 2) * (2 * (x + y) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  rw [h1, h2]
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

private lemma one_div_sqrt_two_mul_gaWeight_eq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1 / Real.sqrt 2) * gaWeight x y = diminishedSomborWeight x y ↔ x = y := by
  rw [gaWeight_def, diminishedSomborWeight_def, div_mul_div_comm, one_mul,
    div_eq_div_iff (by positivity) (by linarith)]
  constructor
  · intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    have h1 : (2 * Real.sqrt (x * y) * (x + y)) ^ 2 = 4 * (x * y) * (x + y) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : (Real.sqrt (x ^ 2 + y ^ 2) * (Real.sqrt 2 * (x + y))) ^ 2 =
        (x ^ 2 + y ^ 2) * (2 * (x + y) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
    rw [h1, h2] at hsq
    have hdiff : (x - y) ^ 2 = 0 :=
      mul_right_cancel₀ (pow_ne_zero 2 (show x + y ≠ 0 by linarith)) (by linarith)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
  · rintro rfl
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hxx : Real.sqrt (x ^ 2 + x ^ 2) = Real.sqrt 2 * x := by
      rw [show x ^ 2 + x ^ 2 = 2 * x ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hx.le]
    rw [Real.sqrt_mul_self hx.le, hxx]
    calc 2 * x * (x + x) = (Real.sqrt 2 * Real.sqrt 2) * x * (x + x) := by rw [hsq2]
      _ = Real.sqrt 2 * x * (Real.sqrt 2 * (x + x)) := by ring

private lemma diminishedSomborWeight_le_ratio_mul_gaWeight {x y dmin dmax : ℝ}
    (hdmin : 0 < dmin) (hx_lo : dmin ≤ x) (hx_hi : x ≤ dmax)
    (hy_lo : dmin ≤ y) (hy_hi : y ≤ dmax) :
    diminishedSomborWeight x y ≤
      (1 / 2) * Real.sqrt (dmax / dmin + dmin / dmax) * gaWeight x y := by
  have hdmax : 0 < dmax := hdmin.trans_le (hx_lo.trans hx_hi)
  have hx0 : 0 < x := hdmin.trans_le hx_lo
  have hy0 : 0 < y := hdmin.trans_le hy_lo
  rw [diminishedSomborWeight_def, gaWeight_def,
    show (1 / 2) * Real.sqrt (dmax / dmin + dmin / dmax) * (2 * Real.sqrt (x * y) / (x + y)) =
      (Real.sqrt (dmax / dmin + dmin / dmax) * Real.sqrt (x * y)) / (x + y) by ring,
    div_le_div_iff₀ (by linarith) (by linarith)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * (x + y)) ^ 2 = (x ^ 2 + y ^ 2) * (x + y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : (Real.sqrt (dmax / dmin + dmin / dmax) * Real.sqrt (x * y) * (x + y)) ^ 2 =
      ((dmax / dmin + dmin / dmax) * (x * y)) * (x + y) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_add_div _ _ hdmin.ne' hdmax.ne', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hprod : 0 ≤ (dmax * x - dmin * y) * (dmax * y - dmin * x) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  linarith [show (dmax * x - dmin * y) * (dmax * y - dmin * x) =
    (dmax * dmax + dmin * dmin) * (x * y) - (x ^ 2 + y ^ 2) * (dmin * dmax) by ring]

private lemma diminishedSomborWeight_eq_ratio_mul_gaWeight_iff {x y dmin dmax : ℝ}
    (hdmin : 0 < dmin) (hx_lo : dmin ≤ x) (hx_hi : x ≤ dmax)
    (hy_lo : dmin ≤ y) (hy_hi : y ≤ dmax) :
    diminishedSomborWeight x y =
      (1 / 2) * Real.sqrt (dmax / dmin + dmin / dmax) * gaWeight x y ↔
    (x = dmax ∧ y = dmin) ∨ (x = dmin ∧ y = dmax) := by
  have hdmax : 0 < dmax := hdmin.trans_le (hx_lo.trans hx_hi)
  have hx0 : 0 < x := hdmin.trans_le hx_lo
  have hy0 : 0 < y := hdmin.trans_le hy_lo
  rw [diminishedSomborWeight_def, gaWeight_def,
    show (1 / 2) * Real.sqrt (dmax / dmin + dmin / dmax) * (2 * Real.sqrt (x * y) / (x + y)) =
      (Real.sqrt (dmax / dmin + dmin / dmax) * Real.sqrt (x * y)) / (x + y) by ring,
    div_eq_div_iff (by linarith) (by linarith)]
  constructor
  · intro heq
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
    have h1 : (Real.sqrt (x ^ 2 + y ^ 2) * (x + y)) ^ 2 = (x ^ 2 + y ^ 2) * (x + y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : (Real.sqrt (dmax / dmin + dmin / dmax) * Real.sqrt (x * y) * (x + y)) ^ 2 =
        ((dmax / dmin + dmin / dmax) * (x * y)) * (x + y) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [h1, h2] at hsq
    have h2' : x ^ 2 + y ^ 2 = (dmax / dmin + dmin / dmax) * (x * y) :=
      mul_right_cancel₀ (pow_ne_zero 2 (show x + y ≠ 0 by linarith)) hsq
    rw [div_add_div _ _ hdmin.ne' hdmax.ne', div_mul_eq_mul_div,
      eq_div_iff (by positivity)] at h2'
    have hzero : (dmax * x - dmin * y) * (dmax * y - dmin * x) = 0 := by
      linarith [show (dmax * x - dmin * y) * (dmax * y - dmin * x) =
        (dmax * dmax + dmin * dmin) * (x * y) - (x ^ 2 + y ^ 2) * (dmin * dmax) by ring]
    rcases eq_or_ne dmin dmax with rfl | hne_d
    · left; exact ⟨by linarith, by linarith⟩
    · have hlt : dmin < dmax := lt_of_le_of_ne (hx_lo.trans hx_hi) hne_d
      rcases mul_eq_zero.mp hzero with hA | hB
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
  · intro hcase
    congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · field_simp [hdmin.ne', hdmax.ne']
    · field_simp [hdmin.ne', hdmax.ne']; ring

/-- Lower bound for `diminishedSomborIndex` in terms of the geometric-arithmetic index
`G.degreeTopologicalIndex gaWeight`: $\frac{1}{\sqrt{2}} GA(G) \le DSO(G)$. -/
theorem one_div_sqrt_two_mul_geometricArithmeticIndex_le :
    (1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight ≤ diminishedSomborIndex G := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ by
    obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
    exact one_div_sqrt_two_mul_gaWeight_le hu hv

/-- Equality in `one_div_sqrt_two_mul_geometricArithmeticIndex_le` holds on a connected graph with
at least one edge if and only if `G` is regular. -/
theorem one_div_sqrt_two_mul_geometricArithmeticIndex_eq_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight = diminishedSomborIndex G ↔
      G.IsRegular := by
  constructor
  · intro heq
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
      ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def] at heq
    have hpt := (edgeDegreeSum_eq_iff_of_le G _ _ fun u v huv ↦ by
      obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
      exact one_div_sqrt_two_mul_gaWeight_le hu hv).mp heq
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hdeg : ∀ a b, G.Adj a b → G.degree a = G.degree b := fun a b hab ↦ by
        obtain ⟨ha, hb⟩ := degree_pos_of_adj hab
        exact Nat.cast_injective ((one_div_sqrt_two_mul_gaWeight_eq_iff ha hb).mp (hpt a b hab))
      refine ⟨G.degree u₀,
        (forall_adj_degree_eq_iff_isRegularOfDegree hconn ⟨s(u₀, v₀), he⟩ (G.degree u₀)).mp ?_⟩
      clear he
      intro u v huv
      have hu : G.degree u = G.degree u₀ := by
        clear huv
        obtain ⟨w⟩ := hconn u u₀
        induction w with
        | nil => rfl
        | @cons a b _ hadj _ ih => exact (hdeg a b hadj).trans ih
      exact ⟨hu, (hdeg u v huv).symm.trans hu⟩
  · intro hreg
    obtain ⟨d, hd⟩ := hreg
    have hpos : 0 < d := by
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ u v => exact hd u ▸ one_le_degree_of_adj (G.mem_edgeFinset.mp he)
    rw [diminishedSomborIndex_of_isRegularOfDegree G hpos hd,
      G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
      hd.edgeDegreeSum_eq, gaWeight_self (Nat.cast_pos.mpr hpos)]
    ring

/-- Upper bound for `diminishedSomborIndex` in terms of `maxDegree`, `minDegree`, and the
geometric-arithmetic index `G.degreeTopologicalIndex gaWeight`:
$DSO(G) \le \frac{1}{2}\sqrt{\frac{\Delta}{\delta} + \frac{\delta}{\Delta}}\,GA(G)$ for a connected
finite simple graph with at least one edge. -/
theorem diminishedSomborIndex_le_ratio_mul_geometricArithmeticIndex
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      (1 / 2) *
        Real.sqrt ((G.maxDegree : ℝ) / (G.minDegree : ℝ) +
          (G.minDegree : ℝ) / (G.maxDegree : ℝ)) *
        G.degreeTopologicalIndex gaWeight := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦
    diminishedSomborWeight_le_ratio_mul_gaWeight hδ
      (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
      (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr (G.degree_le_maxDegree v))

/-- Equality in `diminishedSomborIndex_le_ratio_mul_geometricArithmeticIndex` holds if and only if
`G` is regular or bipartite semiregular with part degrees `G.maxDegree` and `G.minDegree`. -/
theorem diminishedSomborIndex_eq_ratio_mul_geometricArithmeticIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      (1 / 2) *
        Real.sqrt ((G.maxDegree : ℝ) / (G.minDegree : ℝ) +
          (G.minDegree : ℝ) / (G.maxDegree : ℝ)) *
        G.degreeTopologicalIndex gaWeight ↔
    G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_of_nonempty hne
  constructor
  · intro heq
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
      ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def] at heq
    have hpt := (edgeDegreeSum_eq_iff_of_le G _ _ fun u v _ ↦
      diminishedSomborWeight_le_ratio_mul_gaWeight hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))).mp heq
    rcases (edge_deg_pair_max_min_iff hconn hne).mp fun u v huv ↦ by
      rcases (diminishedSomborWeight_eq_ratio_mul_gaWeight_iff hδ
        (Nat.cast_le.mpr (G.minDegree_le_degree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (Nat.cast_le.mpr (G.minDegree_le_degree v))
        (Nat.cast_le.mpr (G.degree_le_maxDegree v))).mp (hpt u v huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩
      · exact Or.inr ⟨Nat.cast_injective hu, Nat.cast_injective hv⟩ with hreg | hb
    · exact Or.inl hreg
    · by_cases hreg' : G.IsRegular
      · exact Or.inl hreg'
      · exact Or.inr (isBiregularOfDegrees_max_min_of_exists hne hreg' ⟨_, _, hb⟩)
  · rintro (hreg | ⟨_, hb⟩)
    · obtain ⟨d, hd⟩ := hreg
      have : Nonempty V := hconn.nonempty
      have hpos : 0 < d := by
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with
        | _ u v => exact hd u ▸ one_le_degree_of_adj (G.mem_edgeFinset.mp he)
      rw [diminishedSomborIndex_of_isRegularOfDegree G hpos hd,
        G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
        hd.edgeDegreeSum_eq, gaWeight_self (Nat.cast_pos.mpr hpos), hd.maxDegree_eq,
        hd.minDegree_eq]
      have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      rw [div_self hd', one_add_one_eq_two]
      field_simp [h2]
      exact (Real.sq_sqrt (by norm_num)).symm
    · rw [diminishedSomborIndex_of_isBiregularOfDegrees G hb,
        geometricArithmeticIndex_of_isBiregularOfDegrees G hb]
      set Δ : ℝ := (G.maxDegree : ℝ)
      set δ : ℝ := (G.minDegree : ℝ)
      have hrew : Δ / δ + δ / Δ = (Δ ^ 2 + δ ^ 2) / (Δ * δ) := by field_simp [hδ.ne', hΔ.ne']
      rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul hΔ.le]
      field_simp [(Real.sqrt_pos.mpr hΔ).ne', (Real.sqrt_pos.mpr hδ).ne']

/-- Evaluation of `(1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight` on an `r`-regular graph
(`0 < r`). -/
theorem one_div_sqrt_two_mul_geometricArithmeticIndex_of_isRegularOfDegree {r : ℕ} (hr : 0 < r)
    (hreg : G.IsRegularOfDegree r) :
    (1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight = (#G.edgeFinset : ℝ) / Real.sqrt 2 := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    hreg.edgeDegreeSum_eq, gaWeight_self (Nat.cast_pos.mpr hr)]
  ring

/-- Evaluation of the Albertson–`GA` lower bound on an `r`-regular graph (`0 < r`),
showing it reduces to `|E(G)| / 2`. -/
theorem albertson_geometricArithmetic_lower_of_isRegularOfDegree {r : ℕ} (hr : 0 < r)
    (hreg : G.IsRegularOfDegree r) :
    (Real.sqrt 2 / (4 * (G.maxDegree : ℝ))) * G.albertsonIrregularity +
      (1 / 2) * G.degreeTopologicalIndex gaWeight = (#G.edgeFinset : ℝ) / 2 := by
  rw [hreg.albertsonIrregularity_eq_zero, mul_zero, zero_add,
    G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    hreg.edgeDegreeSum_eq, gaWeight_self (Nat.cast_pos.mpr hr)]
  ring

/-- Evaluation of the Albertson–`GA` upper bound on an `r`-regular graph (`0 < r`),
showing it coincides with `diminishedSomborIndex G`. -/
theorem albertson_geometricArithmetic_upper_of_isRegularOfDegree {r : ℕ} (hr : 0 < r)
    (hreg : G.IsRegularOfDegree r) :
    (1 / (2 * (G.minDegree : ℝ))) * G.albertsonIrregularity +
      (Real.sqrt 2 / 2) * G.degreeTopologicalIndex gaWeight = diminishedSomborIndex G := by
  rw [hreg.albertsonIrregularity_eq_zero, mul_zero, zero_add,
    G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    hreg.edgeDegreeSum_eq, gaWeight_self (Nat.cast_pos.mpr hr),
    diminishedSomborIndex_of_isRegularOfDegree G hr hreg]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 / 2) * ((#G.edgeFinset : ℝ) * 1)
      = (Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2)) * (#G.edgeFinset : ℝ) := by rw [hsq2]; ring
    _ = (#G.edgeFinset : ℝ) / Real.sqrt 2 := by field_simp [h2]

/-- Evaluation of `(1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight` on a `(Δ, δ)`-biregular
graph (`0 < Δ`, `0 < δ`). -/
theorem one_div_sqrt_two_mul_geometricArithmeticIndex_of_isBiregularOfDegrees {Δ δ : ℕ}
    (hΔ : 0 < Δ) (hδ : 0 < δ) (hb : G.IsBiregularOfDegrees Δ δ) :
    (1 / Real.sqrt 2) * G.degreeTopologicalIndex gaWeight =
      (#G.edgeFinset : ℝ) *
        (Real.sqrt (2 * (Δ : ℝ) * (δ : ℝ)) / ((Δ : ℝ) + (δ : ℝ))) := by
  rw [geometricArithmeticIndex_of_isBiregularOfDegrees G hb]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hprod :
      Real.sqrt (2 * (Δ : ℝ) * (δ : ℝ)) = Real.sqrt 2 * Real.sqrt ((Δ : ℝ) * (δ : ℝ)) := by
    rw [show 2 * (Δ : ℝ) * (δ : ℝ) = 2 * ((Δ : ℝ) * (δ : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hprod]
  calc 1 / Real.sqrt 2 *
        ((#G.edgeFinset : ℝ) * (2 * Real.sqrt ((Δ : ℝ) * (δ : ℝ)) / ((Δ : ℝ) + (δ : ℝ))))
      = 1 / Real.sqrt 2 *
          ((#G.edgeFinset : ℝ) *
            ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ((Δ : ℝ) * (δ : ℝ)) /
              ((Δ : ℝ) + (δ : ℝ)))) := by rw [hsq2]
    _ = (#G.edgeFinset : ℝ) *
          (Real.sqrt 2 * Real.sqrt ((Δ : ℝ) * (δ : ℝ)) / ((Δ : ℝ) + (δ : ℝ))) := by
        field_simp [h2]

/-- Equality of the upper bound in `diminishedSomborIndex_le_ratio_mul_geometricArithmeticIndex`
on any `(Δ, δ)`-biregular graph (`0 < Δ`, `0 < δ`). -/
theorem ratio_mul_geometricArithmeticIndex_of_isBiregularOfDegrees {Δ δ : ℕ}
    (hΔ : 0 < Δ) (hδ : 0 < δ) (hb : G.IsBiregularOfDegrees Δ δ) :
    (1 / 2) * Real.sqrt ((Δ : ℝ) / (δ : ℝ) + (δ : ℝ) / (Δ : ℝ)) *
      G.degreeTopologicalIndex gaWeight = diminishedSomborIndex G := by
  rw [diminishedSomborIndex_of_isBiregularOfDegrees G hb,
    geometricArithmeticIndex_of_isBiregularOfDegrees G hb]
  have hΔ' : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hδ' : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hrew : (Δ : ℝ) / (δ : ℝ) + (δ : ℝ) / (Δ : ℝ) =
      ((Δ : ℝ) ^ 2 + (δ : ℝ) ^ 2) / ((Δ : ℝ) * (δ : ℝ)) := by
    field_simp [hδ'.ne', hΔ'.ne']
  rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul hΔ'.le]
  field_simp [(Real.sqrt_pos.mpr hΔ').ne', (Real.sqrt_pos.mpr hδ').ne']

end GeometricArithmeticBounds

/-! ### 6. Harmonic and Inverse-Sum-Indeg Bound and Remark -/

section HarmonicIsiBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_sq_add_sq_div_add_eq :
    G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / ((x : ℝ) + (y : ℝ)))
      (fun a b ↦ by
        simp only [add_comm ((a : ℝ) ^ 2) ((b : ℝ) ^ 2), add_comm (a : ℝ) (b : ℝ)]) =
    G.firstZagrebIndex - 2 * G.isiIndex := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, firstZagrebIndex_def, edgeDegreeSum_def,
    edgeWeightSum_def, G.isiIndex_eq_edgeDegreeSum, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv⟩ := degree_pos_of_adj (G.mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk, isiWeight_def]
    field_simp [show (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 by linarith]
    ring

private noncomputable def harmonicIsiA : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
      Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
    fun u v ↦ by
      dsimp only
      rw [add_comm ((G.degree u : ℝ) ^ 2), add_comm (G.degree u : ℝ)]⟩

private noncomputable def harmonicIsiB : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ 1 / Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
    fun u v ↦ by dsimp only; rw [add_comm (G.degree u : ℝ)]⟩

private lemma harmonic_isi_cs_sums :
    (∑ e ∈ G.edgeFinset, harmonicIsiA (G := G) e * harmonicIsiB (G := G) e =
      diminishedSomborIndex G) ∧
      (∑ e ∈ G.edgeFinset, harmonicIsiA (G := G) e ^ 2 = G.firstZagrebIndex - 2 * G.isiIndex) ∧
      (∑ e ∈ G.edgeFinset, harmonicIsiB (G := G) e ^ 2 = harmonicIndex G / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := degree_pos_of_adj (G.mem_edgeFinset.mp he)
      simp only [harmonicIsiA, harmonicIsiB, Sym2.lift_mk, diminishedSomborWeight_def,
        div_mul_div_comm, mul_one,
        ← Real.sqrt_mul (by positivity : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ)),
        Real.sqrt_mul_self (by positivity : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ))]
  · rw [← sum_sq_add_sq_div_add_eq, edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [harmonicIsiA, Sym2.lift_mk, div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ))]
  · rw [harmonicIndex_def, edgeDegreeSum_def, edgeWeightSum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [harmonicIsiB, Sym2.lift_mk, div_pow, one_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (G.degree u : ℝ) + (G.degree v : ℝ))]
      ring

private lemma diminishedSomborIndex_sq_le_harmonic_mul_zagreb_sub_isi :
    diminishedSomborIndex G ^ 2 ≤
      harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex) := by
  obtain ⟨hprod, ha, hb⟩ := harmonic_isi_cs_sums (G := G)
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset (harmonicIsiA (G := G)) (harmonicIsiB (G := G))
  rw [hprod, ha, hb] at hcs
  linarith [mul_comm (G.firstZagrebIndex - 2 * G.isiIndex) (harmonicIndex G / 2)]

/-- Upper bound for `diminishedSomborIndex` in terms of `harmonicIndex`, `firstZagrebIndex`, and
`isiIndex`: $DSO(G) \le \sqrt{\frac{H(G)}{2}(M_1(G) - 2\,ISI(G))}$. -/
theorem diminishedSomborIndex_le_sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi :
    diminishedSomborIndex G ≤
      Real.sqrt (harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex)) :=
  Real.le_sqrt_of_sq_le diminishedSomborIndex_sq_le_harmonic_mul_zagreb_sub_isi

/-- Equality in `diminishedSomborIndex_le_sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi` holds on a
connected graph with at least one edge if and only if `G` is regular or bipartite semiregular
with part degrees `G.maxDegree` and `G.minDegree`. -/
theorem diminishedSomborIndex_eq_sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      Real.sqrt (harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex)) ↔
    G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  have hH : 0 < harmonicIndex G := harmonicIndex_pos G hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_of_connected hconn hne
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_of_nonempty hne
  constructor
  · intro heq
    have hsq :
        diminishedSomborIndex G ^ 2 =
          harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex) := by
      rw [heq, Real.sq_sqrt
        ((sq_nonneg _).trans diminishedSomborIndex_sq_le_harmonic_mul_zagreb_sub_isi)]
    obtain ⟨hsum_ab, hsum_a2, hsum_b2⟩ := harmonic_isi_cs_sums (G := G)
    let a := harmonicIsiA (G := G)
    let b := harmonicIsiB (G := G)
    let k : ℝ := (∑ e ∈ G.edgeFinset, a e * b e) / (∑ e ∈ G.edgeFinset, b e ^ 2)
    have hb2_ne : (∑ e ∈ G.edgeFinset, b e ^ 2) ≠ 0 := by linarith
    have hquad : ∑ e ∈ G.edgeFinset, (a e - k * b e) ^ 2 = 0 := by
      have hexp : ∑ e ∈ G.edgeFinset, (a e - k * b e) ^ 2 =
          (∑ e ∈ G.edgeFinset, a e ^ 2) - 2 * k * (∑ e ∈ G.edgeFinset, a e * b e) +
            k ^ 2 * (∑ e ∈ G.edgeFinset, b e ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          show ∀ e, 2 * a e * (k * b e) = 2 * k * (a e * b e) by intro e; ring,
          show ∀ e, (k * b e) ^ 2 = k ^ 2 * b e ^ 2 by intro e; ring, ← Finset.mul_sum]
      rw [hexp]; dsimp only [k]; rw [hsum_ab, hsum_a2, hsum_b2] at *; field_simp [hb2_ne]; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
    have hconst : ∀ u v, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = k ^ 2 := by
      intro u v huv
      obtain ⟨hu, hv⟩ := degree_pos_of_adj huv
      have hab_eq : a s(u, v) = k * b s(u, v) :=
        sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hall s(u, v) (G.mem_edgeFinset.mpr huv)))
      simp only [a, b, harmonicIsiA, harmonicIsiB, Sym2.lift_mk, mul_one_div] at hab_eq
      have hden : Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith)).ne'
      have hrt : Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) = k :=
        mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp hab_eq)
      rw [← hrt, Real.sq_sqrt (by positivity)]
    rcases isRegular_or_isBiregularOfDegrees_of_edge_sq_add_sq_const hconn ⟨k ^ 2, hconst⟩ with
      hreg | hex
    · exact Or.inl hreg
    · by_cases hreg' : G.IsRegular
      · exact Or.inl hreg'
      · exact Or.inr (isBiregularOfDegrees_max_min_of_exists hne hreg' hex)
  · rintro (hreg | ⟨_, hb⟩)
    · obtain ⟨d, hd⟩ := hreg
      have : Nonempty V := hconn.nonempty
      have hpos : 0 < d := by
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with
        | _ u v => exact hd u ▸ one_le_degree_of_adj (G.mem_edgeFinset.mp he)
      have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [diminishedSomborIndex_of_isRegularOfDegree G hpos hd,
        harmonicIndex_of_isRegularOfDegree G hpos hd, hd.firstZagrebIndex_eq,
        isiIndex_of_isRegularOfDegree G hd]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have harg :
          (#G.edgeFinset : ℝ) / (d : ℝ) / 2 *
            ((#G.edgeFinset : ℝ) * (2 * (d : ℝ)) - 2 * ((#G.edgeFinset : ℝ) * (d : ℝ) / 2)) =
          ((#G.edgeFinset : ℝ) / Real.sqrt 2) ^ 2 := by
        rw [div_pow, hsq2]; field_simp [hd']; ring
      rw [harg, Real.sqrt_sq (by positivity)]
    · rw [diminishedSomborIndex_of_isBiregularOfDegrees G hb,
        harmonicIndex_of_isBiregularOfDegrees G hb, firstZagrebIndex_of_isBiregularOfDegrees G hb,
        isiIndex_of_isBiregularOfDegrees G hb]
      set Δ : ℝ := (G.maxDegree : ℝ)
      set δ : ℝ := (G.minDegree : ℝ)
      have harg :
          (#G.edgeFinset : ℝ) * (2 / (Δ + δ)) / 2 *
            ((#G.edgeFinset : ℝ) * (Δ + δ) - 2 * ((#G.edgeFinset : ℝ) * (Δ * δ / (Δ + δ)))) =
          ((#G.edgeFinset : ℝ) * (Real.sqrt (Δ ^ 2 + δ ^ 2) / (Δ + δ))) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [show Δ + δ ≠ 0 by linarith]; ring
      rw [harg, Real.sqrt_sq (by positivity)]

/-- Comparison inequality $H(G) \le 2\,ISI(G)$ for any finite simple graph `G`. -/
theorem harmonicIndex_le_two_mul_isiIndex :
    harmonicIndex G ≤ 2 * G.isiIndex := by
  rw [harmonicIndex_def, G.isiIndex_eq_edgeDegreeSum, ← G.edgeDegreeSum_mul_left 2]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
  have hu : (1 : ℝ) ≤ (G.degree u : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv)
  have hv : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm)
  rw [isiWeight_def, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- Equality $H(G) = 2\,ISI(G)$ holds on a connected graph with at least one edge if and only if
`G` is isomorphic to $K_2$. -/
theorem harmonicIndex_eq_two_mul_isiIndex_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    harmonicIndex G = 2 * G.isiIndex ↔ Nonempty (G ≃g completeGraph (Fin 2)) := by
  rw [harmonicIndex_def, G.isiIndex_eq_edgeDegreeSum, ← G.edgeDegreeSum_mul_left 2,
    edgeDegreeSum_eq_iff_of_le G _ _ fun u v huv ↦ by
      have hu : (1 : ℝ) ≤ (G.degree u : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv)
      have hv : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm)
      rw [isiWeight_def, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith),
    ← forall_adj_degree_eq_one_iff_iso_K2 hconn hne]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hu : (1 : ℝ) ≤ (G.degree u : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv)
    have hv : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (one_le_degree_of_adj huv.symm)
    have heq := h u v huv
    rw [isiWeight_def, mul_div_assoc', div_eq_div_iff (by linarith) (by linarith)] at heq
    have hprod : (G.degree u : ℝ) * (G.degree v : ℝ) = 1 := by nlinarith
    exact ⟨Nat.cast_injective ((show (G.degree u : ℝ) = 1 by nlinarith).trans Nat.cast_one.symm),
      Nat.cast_injective ((show (G.degree v : ℝ) = 1 by nlinarith).trans Nat.cast_one.symm)⟩
  · obtain ⟨hu, hv⟩ := h u v huv
    simp only [hu, hv, isiWeight_def]
    norm_num

/-- Sharpening comparison showing $\sqrt{\frac{H(G)}{2}(M_1(G) - 2\,ISI(G))} \le
\frac{\sqrt{2}}{2}\sqrt{H(G)(M_1(G) - H(G))}$ for any finite simple graph `G`. -/
theorem sqrt_harmonicIndex_mul_firstZagreb_sub_two_isi_le :
    Real.sqrt (harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex)) ≤
      Real.sqrt 2 / 2 * Real.sqrt (harmonicIndex G * (G.firstZagrebIndex - harmonicIndex G)) := by
  have hH : 0 ≤ harmonicIndex G := harmonicIndex_nonneg G
  have hle : G.firstZagrebIndex - 2 * G.isiIndex ≤ G.firstZagrebIndex - harmonicIndex G :=
    sub_le_sub_left harmonicIndex_le_two_mul_isiIndex _
  have h1 :
      harmonicIndex G / 2 * (G.firstZagrebIndex - 2 * G.isiIndex) =
        (1 / 2) * (harmonicIndex G * (G.firstZagrebIndex - 2 * G.isiIndex)) := by ring
  have h2 : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 1 / Real.sqrt 2 = (Real.sqrt 2 / Real.sqrt 2) / Real.sqrt 2 := by
          rw [div_self (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
      _ = Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := div_div _ _ _
      _ = Real.sqrt 2 / 2 := by rw [hsq2]
  rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), h2]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hH)) (by positivity)

end HarmonicIsiBounds

end Papers.arxiv_2607_20562
