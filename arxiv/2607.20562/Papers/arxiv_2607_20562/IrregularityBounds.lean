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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irregularity Bounds for the Diminished Sombor Index

This module establishes sharp lower and upper bounds (with complete equality characterizations
and remark comparisons) for the Diminished Sombor index
$DSO(G) = \sum_{uv \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{d_u + d_v}$ in terms of irregularity
measures ($Alb(G)$, $\sigma(G)$, $irr_t(G)$) and Zagreb indices, following Taheri-Dehkordi,
Nokhodkar, and Fath-Tabar, *Sharp Bounds on Diminished Sombor Index* (`arXiv:2607.20562v1`,
Section 3).

## Main declarations

- **Elementary radical inequality (Lemma `\ref{newl}`)**:
  `one_add_div_four_le_sqrt_one_add`, `one_add_div_four_eq_sqrt_one_add_iff`.
- **Albertson irregularity bounds (Theorem `\ref{new:Alb-upper}` & Remark)**:
  `card_div_sqrt_two_add_albertson_sq_le`, `card_div_sqrt_two_add_albertson_sq_eq_iff`,
  `diminishedSomborIndex_le_card_div_sqrt_two_add_albertson`,
  `diminishedSomborIndex_eq_card_div_sqrt_two_add_albertson_iff`,
  `albertson_upper_le_movahedi`, `albertson_upper_eq_movahedi_iff`.
- **Alternative forgotten-Zagreb upper bound (Theorem `\ref{alt}` & Remark)**:
  `diminishedSomborIndex_le_sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb`,
  `diminishedSomborIndex_eq_sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb_iff`,
  `sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb_of_isRegularOfDegree`.
- **Sigma irregularity bounds (Theorem `\ref{thm:DSO-sigma}` & Remark)**:
  `card_div_sqrt_two_add_sigma_le`, `card_div_sqrt_two_add_sigma_eq_iff`,
  `diminishedSomborIndex_le_card_div_sqrt_two_add_sigma`,
  `diminishedSomborIndex_eq_card_div_sqrt_two_add_sigma_iff`,
  `alt_upper_lt_sigma_upper_of_minDegree_eq_one`.
- **Total irregularity bound (Theorem `\ref{new:irr-upper-implicit}` & Remarks)**:
  `diminishedSomborIndex_le_totalIrregularity_bound`,
  `totalIrregularity_correction_nonneg`, `totalIrregularity_sharp_bound_le`.

## Source correspondence

All declarations above are inside `namespace Papers.arxiv_2607_20562` and correspond 1:1 to
`22_1_.tex` (`arXiv:2607.20562v1`, Section 3: Lemma `\ref{newl}`,
Theorems `\ref{new:Alb-upper}`, `\ref{alt}`, `\ref{thm:DSO-sigma}`,
`\ref{new:irr-upper-implicit}`, and Remark `\ref{rem:comparison-upper}` along with the
comparison remarks following `\ref{new:Alb-upper}`, `\ref{thm:DSO-sigma}`, and
`\ref{new:irr-upper-implicit}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20562

open Finset SimpleGraph

/-! ### 0. Private Algebraic and Graph-Theoretic Helpers -/

section Helpers

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  sqrt_two_pos.ne'

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_one_add_le_one_add_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 + t) ≤ 1 + t / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg t]

private lemma sqrt_one_add_eq_one_add_div_two_iff {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 + t) = 1 + t / 2 ↔ t = 0 := by
  constructor
  · intro h
    have hsq : (1 + t / 2) ^ 2 = 1 + t := by rw [← h, Real.sq_sqrt (by linarith)]
    exact sq_eq_zero_iff.mp (by linarith [show (1 + t / 2) ^ 2 = 1 + t + t ^ 2 / 4 by ring])
  · rintro rfl; norm_num

private lemma chord_sq_identity (t : ℝ) :
    (1 + t) - (1 + (Real.sqrt 2 - 1) * t) ^ 2 = (Real.sqrt 2 - 1) ^ 2 * (t * (1 - t)) := by
  have h1 : (1 + (Real.sqrt 2 - 1) * t) ^ 2 =
      1 + 2 * (Real.sqrt 2 - 1) * t + (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) * t ^ 2 := by ring
  have h2 : (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by ring
  rw [h1, h2, sqrt_two_sq]
  ring

private lemma one_add_sqrt_two_sub_one_mul_le_sqrt_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + (Real.sqrt 2 - 1) * t ≤ Real.sqrt (1 + t) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnn : 0 ≤ (Real.sqrt 2 - 1) ^ 2 * (t * (1 - t)) := by
    have : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    positivity
  linarith [chord_sq_identity t]

private lemma one_add_sqrt_two_sub_one_mul_eq_sqrt_one_add_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 + (Real.sqrt 2 - 1) * t = Real.sqrt (1 + t) ↔ t = 0 := by
  constructor
  · intro h
    have hsq : (1 + (Real.sqrt 2 - 1) * t) ^ 2 = 1 + t := by rw [h, Real.sq_sqrt (by linarith)]
    have hid : (Real.sqrt 2 - 1) ^ 2 * (t * (1 - t)) = 0 := by linarith [chord_sq_identity t]
    have hne1 : Real.sqrt 2 - 1 ≠ 0 := by
      have : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rcases mul_eq_zero.mp hid with h0 | h0
    · exact absurd (sq_eq_zero_iff.mp h0) hne1
    · rcases mul_eq_zero.mp h0 with ht | h1t
      · exact ht
      · linarith
  · rintro rfl; simp

private lemma sqrt_two_sub_one_pos : (0 : ℝ) < Real.sqrt 2 - 1 := by
  have : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt {x y : ℝ} (hxy : 0 < x + y) :
    diminishedSomborWeight x y = 1 / Real.sqrt 2 * Real.sqrt (1 + ((x - y) / (x + y)) ^ 2) := by
  rw [diminishedSomborWeight_def]
  have hid : 1 + ((x - y) / (x + y)) ^ 2 = 2 * (x ^ 2 + y ^ 2) / (x + y) ^ 2 := by
    field_simp [hxy.ne']; ring
  rw [hid, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hxy.le]
  field_simp [sqrt_two_ne_zero, hxy.ne']

private lemma diminishedSomborWeight_sq_eq {x y : ℝ} (hxy : x + y ≠ 0) :
    diminishedSomborWeight x y ^ 2 = 1 / 2 + 1 / 2 * ((x - y) / (x + y)) ^ 2 := by
  rw [diminishedSomborWeight_def, div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hxy]; ring

private lemma lagrange_sum_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) -
          2 * (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j)) +
          (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s,
            (f i ^ 2 * g j ^ 2 - 2 * ((f i * g i) * (f j * g j)) + f j ^ 2 * g i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) -
            (∑ i ∈ s, ∑ j ∈ s, 2 * ((f i * g i) * (f j * g j))) +
            (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) -
            2 * (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j)) +
            (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) := by simp_rw [← Finset.mul_sum]
  have hs1 : ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2 =
      (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hs2 : ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) =
      (∑ i ∈ s, f i * g i) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hs3 : ∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2 =
      (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hs1, hs2, hs3]; ring

private lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [lagrange_sum_sq] at hnn; linarith

private lemma sum_mul_sq_eq_sq_mul_sq_iff {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i * g j = f j * g i := by
  have hiff : (∑ i ∈ s, f i * g i) ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ↔
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 := by
    rw [lagrange_sum_sq]; constructor <;> intro h <;> linarith
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_⟩
  · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (h i hi) j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  · rw [h i hi j hj, sub_self, sq, zero_mul]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * (∑ i ∈ s, f i ^ 2) := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ ↦ 1) f

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (#s : ℝ) * (∑ i ∈ s, f i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have h := sum_mul_sq_eq_sq_mul_sq_iff s (fun _ ↦ 1) f
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact h.trans
    ⟨fun hall i hi j hj ↦ (hall i hi j hj).symm,
     fun hall i hi j hj ↦ (hall i hi j hj).symm⟩

private lemma rel_diff_div_sum_sq_symm (x y : ℕ) :
    (((x : ℝ) - (y : ℝ)) / ((x : ℝ) + (y : ℝ))) ^ 2 =
      (((y : ℝ) - (x : ℝ)) / ((y : ℝ) + (x : ℝ))) ^ 2 := by
  rw [add_comm (x : ℝ), ← neg_sub (y : ℝ) (x : ℝ), neg_div, neg_sq]

section GraphHelpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma nonempty_of_edgeFinset_nonempty (hne : G.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e, _⟩ := hne
  induction e using Sym2.ind with
  | _ u _ => exact ⟨u⟩

private lemma one_le_degree_of_adj {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma isRegularOfDegree_pos_of_nonempty (hne : G.edgeFinset.Nonempty) {d : ℕ}
    (hd : G.IsRegularOfDegree d) : 0 < d := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u _ => exact hd u ▸ one_le_degree_of_adj (G.mem_edgeFinset.mp he)

private lemma one_le_degree_of_connected_nonempty (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) (u : V) : 1 ≤ G.degree u := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
    obtain ⟨w⟩ := hconn u u₀
    cases w with
    | nil => exact one_le_degree_of_adj hadj₀
    | @cons _ b _ hxb _ => exact one_le_degree_of_adj hxb

private lemma one_le_minDegree_of_connected_nonempty (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) : 1 ≤ G.minDegree := by
  have := nonempty_of_edgeFinset_nonempty hne
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  rw [hu]
  exact one_le_degree_of_connected_nonempty hconn hne u

private lemma minDegree_pos_real (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    0 < (G.minDegree : ℝ) :=
  Nat.cast_pos.mpr (one_le_minDegree_of_connected_nonempty hconn hne)

private lemma maxDegree_pos_real (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    0 < (G.maxDegree : ℝ) :=
  lt_of_lt_of_le (minDegree_pos_real hconn hne) (Nat.cast_le.mpr G.minDegree_le_maxDegree)

private lemma card_edgeFinset_pos_real (hne : G.edgeFinset.Nonempty) :
    0 < (#G.edgeFinset : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr hne)

private lemma minDegree_le_degree_real (u : V) : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) :=
  Nat.cast_le.mpr (G.minDegree_le_degree u)

private lemma degree_le_maxDegree_real (u : V) : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
  Nat.cast_le.mpr (G.degree_le_maxDegree u)

private lemma adj_degree_sum_bounds {u v : V} (h : G.Adj u v) :
    1 ≤ (G.degree u : ℝ) ∧ 1 ≤ (G.degree v : ℝ) ∧
      2 * (G.minDegree : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) ∧
      (G.degree u : ℝ) + (G.degree v : ℝ) ≤ 2 * (G.maxDegree : ℝ) := by
  have hu1 : (1 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast one_le_degree_of_adj h
  have hv1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast one_le_degree_of_adj h.symm
  exact ⟨hu1, hv1,
    by linarith [minDegree_le_degree_real (G := G) u, minDegree_le_degree_real (G := G) v],
    by linarith [degree_le_maxDegree_real (G := G) u, degree_le_maxDegree_real (G := G) v]⟩

private lemma isRegular_iff_forall_adj_degree_eq (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.IsRegular ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  refine ⟨fun ⟨d, hd⟩ u v _ ↦ (hd u).trans (hd v).symm, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    clear he
    refine ⟨G.degree u₀, fun u ↦ ?_⟩
    obtain ⟨w⟩ := hconn u u₀
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (h _ _ hadj).trans ih

private lemma edgeDegreeSum_eq_edgeDegreeSum_iff {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hle : ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ ↔
      ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v) := by
  rw [edgeDegreeSum_def, edgeDegreeSum_def, edgeWeightSum_def, edgeWeightSum_def,
    Finset.sum_eq_sum_iff_of_le]
  · constructor
    · intro h u v huv; simpa using h s(u, v) (G.mem_edgeFinset.mpr huv)
    · intro h e he
      induction e using Sym2.ind with
      | _ u v => exact h u v (G.mem_edgeFinset.mp he)
  · intro e he
    induction e using Sym2.ind with
    | _ u v => exact hle u v (G.mem_edgeFinset.mp he)

private lemma edgeDegreeSum_sq_le (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw ^ 2 ≤
      (#G.edgeFinset : ℝ) *
        G.edgeDegreeSum (fun x y ↦ w x y ^ 2) (fun x y ↦ by rw [hw]) := by
  rw [edgeDegreeSum_def, edgeDegreeSum_def, edgeWeightSum_def, edgeWeightSum_def]
  have hsq :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v) ^ 2,
        fun _ _ ↦ by dsimp only; rw [hw]⟩ e) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v),
        fun _ _ ↦ hw _ _⟩ e ^ 2 :=
    Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e
  rw [hsq]
  exact sq_sum_le_card_mul_sum_sq G.edgeFinset _

private lemma edgeDegreeSum_sq_eq_iff (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw ^ 2 =
      (#G.edgeFinset : ℝ) *
        G.edgeDegreeSum (fun x y ↦ w x y ^ 2) (fun x y ↦ by rw [hw]) ↔
      ∀ u₁ v₁, G.Adj u₁ v₁ → ∀ u₂ v₂, G.Adj u₂ v₂ →
        w (G.degree u₁) (G.degree v₁) = w (G.degree u₂) (G.degree v₂) := by
  rw [edgeDegreeSum_def, edgeDegreeSum_def, edgeWeightSum_def, edgeWeightSum_def]
  have hsq :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v) ^ 2,
        fun _ _ ↦ by dsimp only; rw [hw]⟩ e) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v),
        fun _ _ ↦ hw _ _⟩ e ^ 2 :=
    Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e
  rw [hsq, sq_sum_eq_card_mul_sum_sq_iff]
  constructor
  · intro h u₁ v₁ h₁ u₂ v₂ h₂
    simpa using h s(u₁, v₁) (G.mem_edgeFinset.mpr h₁) s(u₂, v₂) (G.mem_edgeFinset.mpr h₂)
  · intro h e₁ he₁ e₂ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ => exact h u₁ v₁ (G.mem_edgeFinset.mp he₁) u₂ v₂ (G.mem_edgeFinset.mp he₂)

private lemma not_isRegular_implies_edgeFinset_nonempty (hnreg : ¬G.IsRegular) :
    G.edgeFinset.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, SimpleGraph.edgeFinset_eq_empty] at hemp
  exact hnreg ⟨0, fun v ↦ by simp [hemp]⟩

private lemma not_isRegular_implies_minDegree_lt_maxDegree (hnreg : ¬G.IsRegular) :
    G.minDegree < G.maxDegree :=
  lt_of_le_of_ne G.minDegree_le_maxDegree
    (fun h ↦ hnreg ((G.isRegular_iff_minDegree_eq_maxDegree).mpr h))

end GraphHelpers

end Helpers

/-! ### 1. Elementary Radical Inequality (Lemma `\ref{newl}`) -/

section ElementaryInequalities

/-- **Lemma `\ref{newl}`**: For every $t \in [0, 1]$, $1 + \frac{t}{4} \le \sqrt{1 + t}$. -/
theorem one_add_div_four_le_sqrt_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t / 4 ≤ Real.sqrt (1 + t) := by
  refine Real.le_sqrt_of_sq_le ?_
  have : (1 + t) - (1 + t / 4) ^ 2 = t * (8 - t) / 16 := by ring
  nlinarith

/-- Equality holds in `one_add_div_four_le_sqrt_one_add` on $[0, 1]$ if and only if $t = 0$. -/
theorem one_add_div_four_eq_sqrt_one_add_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t / 4 = Real.sqrt (1 + t) ↔ t = 0 := by
  constructor
  · intro h
    have hsq : (1 + t / 4) ^ 2 = 1 + t := by rw [h, Real.sq_sqrt (by linarith)]
    have hprod : t * (8 - t) = 0 := by
      linarith [show (1 + t) - (1 + t / 4) ^ 2 = t * (8 - t) / 16 by ring]
    rcases mul_eq_zero.mp hprod with ht | h8
    · exact ht
    · linarith
  · rintro rfl; norm_num

end ElementaryInequalities

/-! ### 2. Albertson Irregularity Bounds (Theorem `\ref{new:Alb-upper}` and Remark) -/

section AlbertsonBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def relDiffSqWeight (x y : ℕ) : ℝ :=
  (((x : ℝ) - (y : ℝ)) / ((x : ℝ) + (y : ℝ))) ^ 2

private lemma relDiffSqWeight_comm (x y : ℕ) : relDiffSqWeight x y = relDiffSqWeight y x :=
  rel_diff_div_sum_sq_symm x y

private lemma relDiffSqWeight_le_one {u v : V} (huv : G.Adj u v) :
    relDiffSqWeight (G.degree u) (G.degree v) ≤ 1 := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  have hxy : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
  unfold relDiffSqWeight; rw [div_pow, div_le_one (sq_pos_of_pos hxy)]; nlinarith

private lemma relDiffSqWeight_lt_one {u v : V} (huv : G.Adj u v) :
    relDiffSqWeight (G.degree u) (G.degree v) < 1 := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  have hxy : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
  unfold relDiffSqWeight; rw [div_pow, div_lt_one (sq_pos_of_pos hxy)]; nlinarith

private lemma relDiffSqWeight_eq_zero_iff {u v : V} (huv : G.Adj u v) :
    relDiffSqWeight (G.degree u) (G.degree v) = 0 ↔ G.degree u = G.degree v := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  have hxy : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by linarith
  unfold relDiffSqWeight
  rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hxy, sub_eq_zero, Nat.cast_inj]

private lemma diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff {x y : ℕ}
    (hxy : 0 < (x : ℝ) + (y : ℝ)) :
    diminishedSomborWeight (x : ℝ) (y : ℝ) =
      1 / Real.sqrt 2 * Real.sqrt (1 + relDiffSqWeight x y) :=
  diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt hxy

private lemma diminishedSomborWeight_diag {x : ℝ} (hx : 0 < x) :
    diminishedSomborWeight x x = 1 / Real.sqrt 2 := by
  rw [diminishedSomborWeight_def, show x ^ 2 + x ^ 2 = 2 * x ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hx.le]
  field_simp [hx.ne', sqrt_two_ne_zero]; linarith [sqrt_two_sq]

private lemma diminishedSomborWeight_le_of_relDiffSqWeight_le {u v : V} (huv : G.Adj u v)
    {B : ℝ} (hB : relDiffSqWeight (G.degree u) (G.degree v) ≤ B) :
    diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * B := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)]
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hsq2 : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one sqrt_two_pos
  have h1 := mul_le_mul_of_nonneg_left (sqrt_one_add_le_one_add_div_two ht0) hsq2.le
  have h2 : 1 / Real.sqrt 2 * (1 + t / 2) ≤ 1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * B := by
    have : 1 / Real.sqrt 2 * (1 + t / 2) = 1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * t := by ring
    linarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2))]
  exact h1.trans h2

private lemma diminishedSomborWeight_eq_of_relDiffSqWeight_le {u v : V} (huv : G.Adj u v)
    {B : ℝ} (hB : relDiffSqWeight (G.degree u) (G.degree v) ≤ B)
    (hp : diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) =
      1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * B) :
    G.degree u = G.degree v := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)] at hp
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hsq2 : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one sqrt_two_pos
  have h1 := mul_le_mul_of_nonneg_left (sqrt_one_add_le_one_add_div_two ht0) hsq2.le
  have h2 : 1 / Real.sqrt 2 * (1 + t / 2) ≤ 1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * B := by
    have : 1 / Real.sqrt 2 * (1 + t / 2) = 1 / Real.sqrt 2 + 1 / (2 * Real.sqrt 2) * t := by ring
    linarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2))]
  have heq_sqrt := mul_left_cancel₀ hsq2.ne' (le_antisymm h1 (by linarith))
  exact (relDiffSqWeight_eq_zero_iff G huv).mp
    ((sqrt_one_add_eq_one_add_div_two_iff ht0).mp heq_sqrt)

private lemma albertson_lower_step1_pointwise {u v : V} (huv : G.Adj u v) :
    1 / Real.sqrt 2 + 1 / (4 * Real.sqrt 2) * relDiffSqWeight (G.degree u) (G.degree v) ≤
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)]
  have ht1 := relDiffSqWeight_le_one G huv
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (one_add_div_four_le_sqrt_one_add ht0 ht1)
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
  linarith
    [show 1 / Real.sqrt 2 * (1 + t / 4) = 1 / Real.sqrt 2 + 1 / (4 * Real.sqrt 2) * t by ring]

private lemma albertson_lower_step1_pointwise_eq_iff {u v : V} (huv : G.Adj u v) :
    1 / Real.sqrt 2 + 1 / (4 * Real.sqrt 2) * relDiffSqWeight (G.degree u) (G.degree v) =
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔ G.degree u = G.degree v := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  refine ⟨fun hp ↦ ?_, fun h ↦ by
    rw [h, diminishedSomborWeight_diag (by linarith)]; simp [relDiffSqWeight]⟩
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)] at hp
  have ht1 := relDiffSqWeight_le_one G huv
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hroot : 1 + t / 4 = Real.sqrt (1 + t) :=
    mul_left_cancel₀ (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) (by
      linarith [show 1 / Real.sqrt 2 * (1 + t / 4) =
        1 / Real.sqrt 2 + 1 / (4 * Real.sqrt 2) * t by ring])
  exact (relDiffSqWeight_eq_zero_iff G huv).mp
    ((one_add_div_four_eq_sqrt_one_add_iff ht0 ht1).mp hroot)

private lemma albertson_lower_step1 :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2) * G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm ≤
      diminishedSomborIndex G := by
  rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
    ← G.edgeDegreeSum_mul_left (1 / (4 * Real.sqrt 2)), ← G.edgeDegreeSum_add]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ albertson_lower_step1_pointwise G h

private lemma sigma_div_four_maxDegree_sq_le_relDiffSq (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.sigmaIrregularity / (4 * (G.maxDegree : ℝ) ^ 2) ≤
      G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm := by
  have _ := maxDegree_pos_real hconn hne
  rw [sigmaIrregularity_def, div_eq_inv_mul, ← G.edgeDegreeSum_mul_left]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
  obtain ⟨hu, hv, _, hmax⟩ := adj_degree_sum_bounds (G := G) huv
  unfold relDiffSqWeight; rw [div_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

private lemma albertson_sq_div_le_sigma_div (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.albertsonIrregularity ^ 2 /
        (16 * Real.sqrt 2 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) ≤
      1 / (4 * Real.sqrt 2) * (G.sigmaIrregularity / (4 * (G.maxDegree : ℝ) ^ 2)) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  have hcs : G.albertsonIrregularity ^ 2 ≤ (#G.edgeFinset : ℝ) * G.sigmaIrregularity := by
    rw [albertsonIrregularity_def]
    have h := edgeDegreeSum_sq_le (G := G) (fun x y ↦ |(x : ℝ) - (y : ℝ)|)
      (fun _ _ ↦ abs_sub_comm _ _)
    have hsig : G.edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)| ^ 2)
        (fun x y ↦ by rw [abs_sub_comm]) = G.sigmaIrregularity := by
      rw [sigmaIrregularity_def]; exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ sq_abs _
    rwa [hsig] at h
  have hdiv : G.albertsonIrregularity ^ 2 / (#G.edgeFinset : ℝ) ≤ G.sigmaIrregularity :=
    (div_le_iff₀ hm).mpr (by linarith)
  calc G.albertsonIrregularity ^ 2 /
        (16 * Real.sqrt 2 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2)
      = (G.albertsonIrregularity ^ 2 / (#G.edgeFinset : ℝ)) /
          (16 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := by
        field_simp [hm.ne', hΔ.ne', sqrt_two_ne_zero]
    _ ≤ G.sigmaIrregularity / (16 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hdiv (by positivity)
    _ = 1 / (4 * Real.sqrt 2) * (G.sigmaIrregularity / (4 * (G.maxDegree : ℝ) ^ 2)) := by
        field_simp [hΔ.ne', sqrt_two_ne_zero]; ring

/-- **Theorem `\ref{new:Alb-upper}` (lower bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`,
$\frac{m}{\sqrt{2}} + \frac{Alb(G)^2}{16\sqrt{2}\,m\,\Delta^2} \le DSO(G)$. -/
theorem card_div_sqrt_two_add_albertson_sq_le (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity ^ 2 /
          (16 * Real.sqrt 2 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) ≤
      diminishedSomborIndex G := by
  have h1 := albertson_lower_step1 G
  have h2 := sigma_div_four_maxDegree_sq_le_relDiffSq G hconn hne
  have h3 := albertson_sq_div_le_sigma_div G hconn hne
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 2))]

/-- **Theorem `\ref{new:Alb-upper}` (lower-bound equality)**: Equality holds in
`card_div_sqrt_two_add_albertson_sq_le` if and only if `G` is regular. -/
theorem card_div_sqrt_two_add_albertson_sq_eq_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity ^ 2 /
          (16 * Real.sqrt 2 * (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2) =
      diminishedSomborIndex G ↔ G.IsRegular := by
  constructor
  · intro heq
    have h1 := albertson_lower_step1 G
    have h2 := sigma_div_four_maxDegree_sq_le_relDiffSq G hconn hne
    have h3 := albertson_sq_div_le_sigma_div G hconn hne
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 2))
    have heq1 : (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2) * G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm =
        diminishedSomborIndex G := by linarith
    rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
      ← G.edgeDegreeSum_mul_left (1 / (4 * Real.sqrt 2)), ← G.edgeDegreeSum_add] at heq1
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ albertson_lower_step1_pointwise G h).mp heq1
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ (albertson_lower_step1_pointwise_eq_iff G huv).mp (hpoint u v huv)
  · rintro ⟨d, hd⟩
    rw [diminishedSomborIndex_of_isRegularOfDegree G (isRegularOfDegree_pos_of_nonempty hne hd) hd,
      hd.albertsonIrregularity_eq_zero]; simp

private lemma relDiffSqWeight_le_albertson_bound (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v) :
    relDiffSqWeight (G.degree u) (G.degree v) ≤
      |(G.degree u : ℝ) - (G.degree v : ℝ)| / (2 * (G.minDegree : ℝ)) := by
  have _ := minDegree_pos_real hconn hne
  obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
  have habs_le : |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤
      (G.degree u : ℝ) + (G.degree v : ℝ) := by rw [abs_le]; constructor <;> linarith
  unfold relDiffSqWeight; rw [div_pow, ← sq_abs]
  calc |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ 2 / ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2
      ≤ (|(G.degree u : ℝ) - (G.degree v : ℝ)| * ((G.degree u : ℝ) + (G.degree v : ℝ))) /
          ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [abs_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]
    _ = |(G.degree u : ℝ) - (G.degree v : ℝ)| / ((G.degree u : ℝ) + (G.degree v : ℝ)) := by
        field_simp [(by linarith : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0)]
    _ ≤ |(G.degree u : ℝ) - (G.degree v : ℝ)| / (2 * (G.minDegree : ℝ)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmin

private lemma albertson_upper_pointwise (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    {u v : V} (huv : G.Adj u v) :
    diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      1 / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
  have h := diminishedSomborWeight_le_of_relDiffSqWeight_le G huv
    (relDiffSqWeight_le_albertson_bound G hconn hne huv)
  linarith [show 1 / (2 * Real.sqrt 2) *
      (|(G.degree u : ℝ) - (G.degree v : ℝ)| / (2 * (G.minDegree : ℝ))) =
    1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * |(G.degree u : ℝ) - (G.degree v : ℝ)| by ring]

private lemma albertson_upper_pointwise_eq_iff (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    {u v : V} (huv : G.Adj u v) :
    diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) =
      1 / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * |(G.degree u : ℝ) - (G.degree v : ℝ)| ↔
      G.degree u = G.degree v := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  refine ⟨fun hp ↦ diminishedSomborWeight_eq_of_relDiffSqWeight_le G huv
    (relDiffSqWeight_le_albertson_bound G hconn hne huv) (by
      linarith [show 1 / (2 * Real.sqrt 2) *
          (|(G.degree u : ℝ) - (G.degree v : ℝ)| / (2 * (G.minDegree : ℝ))) =
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) *
          |(G.degree u : ℝ) - (G.degree v : ℝ)| by ring]),
    fun h ↦ by rw [h, diminishedSomborWeight_diag (by linarith)]; simp⟩

/-- **Theorem `\ref{new:Alb-upper}` (upper bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`,
$DSO(G) \le \frac{m}{\sqrt{2}} + \frac{Alb(G)}{4\sqrt{2}\,\delta}$. -/
theorem diminishedSomborIndex_le_card_div_sqrt_two_add_albertson (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) := by
  rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
    div_eq_mul_one_div G.albertsonIrregularity, mul_comm G.albertsonIrregularity,
    albertsonIrregularity_def, ← G.edgeDegreeSum_mul_left, ← G.edgeDegreeSum_add]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ albertson_upper_pointwise G hconn hne h

/-- **Theorem `\ref{new:Alb-upper}` (upper-bound equality)**: Equality holds in
`diminishedSomborIndex_le_card_div_sqrt_two_add_albertson` if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_card_div_sqrt_two_add_albertson_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) ↔ G.IsRegular := by
  constructor
  · intro heq
    rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
      div_eq_mul_one_div G.albertsonIrregularity, mul_comm G.albertsonIrregularity,
      albertsonIrregularity_def, ← G.edgeDegreeSum_mul_left, ← G.edgeDegreeSum_add] at heq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ albertson_upper_pointwise G hconn hne h).mp heq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ (albertson_upper_pointwise_eq_iff G hconn hne huv).mp (hpoint u v huv)
  · rintro ⟨d, hd⟩
    rw [diminishedSomborIndex_of_isRegularOfDegree G (isRegularOfDegree_pos_of_nonempty hne hd) hd,
      hd.albertsonIrregularity_eq_zero]; simp

/-- **Remark comparison with Movahedi (2025)**: For any connected finite simple graph with
`G.edgeFinset.Nonempty`,
$\frac{m}{\sqrt{2}} + \frac{Alb(G)}{4\sqrt{2}\,\delta} \le \frac{\sqrt{2}}{2}(Alb(G) + m)$. -/
theorem albertson_upper_le_movahedi (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) ≤
      Real.sqrt 2 / 2 * (G.albertsonIrregularity + (#G.edgeFinset : ℝ)) := by
  have hδ1 : (1 : ℝ) ≤ (G.minDegree : ℝ) := by
    exact_mod_cast one_le_minDegree_of_connected_nonempty hconn hne
  have halb : 0 ≤ G.albertsonIrregularity := G.albertsonIrregularity_nonneg
  have hm_eq : (#G.edgeFinset : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 * (#G.edgeFinset : ℝ) := by
    field_simp [sqrt_two_ne_zero]; linarith [sqrt_two_sq]
  have hcoeff : G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) ≤
      Real.sqrt 2 / 2 * G.albertsonIrregularity := by
    calc G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ))
        ≤ G.albertsonIrregularity / (4 * Real.sqrt 2 * 1) :=
          div_le_div_of_nonneg_left halb (by positivity)
            (mul_le_mul_of_nonneg_left hδ1 (by positivity))
      _ = 1 / (4 * Real.sqrt 2) * G.albertsonIrregularity := by ring
      _ ≤ Real.sqrt 2 / 2 * G.albertsonIrregularity := by
          refine mul_le_mul_of_nonneg_right ?_ halb
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sqrt_two_sq]
  linarith

/-- Equality holds in `albertson_upper_le_movahedi` if and only if `G` is regular (so the
upper bound of Theorem `\ref{new:Alb-upper}` is strictly sharper whenever `¬G.IsRegular`). -/
theorem albertson_upper_eq_movahedi_iff (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) =
      Real.sqrt 2 / 2 * (G.albertsonIrregularity + (#G.edgeFinset : ℝ)) ↔ G.IsRegular := by
  have hδ1 : (1 : ℝ) ≤ (G.minDegree : ℝ) := by
    exact_mod_cast one_le_minDegree_of_connected_nonempty hconn hne
  have hm_eq : (#G.edgeFinset : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 * (#G.edgeFinset : ℝ) := by
    field_simp [sqrt_two_ne_zero]; linarith [sqrt_two_sq]
  have hdiff : Real.sqrt 2 / 2 - 1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) > 0 := by
    have : 1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) ≤ 1 / (4 * Real.sqrt 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sqrt_two_pos])
    have hlt : 1 / (4 * Real.sqrt 2) < Real.sqrt 2 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sqrt_two_sq]
    linarith
  constructor
  · intro heq
    have hmul : (Real.sqrt 2 / 2 - 1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ))) *
        G.albertsonIrregularity = 0 := by
      linarith [show G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) =
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * G.albertsonIrregularity by ring]
    have halb0 : G.albertsonIrregularity = 0 := (mul_eq_zero.mp hmul).resolve_left hdiff.ne'
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ Nat.cast_injective ((G.albertsonIrregularity_eq_zero_iff.mp halb0) u v huv)
  · rintro ⟨d, hd⟩
    simp only [hd.albertsonIrregularity_eq_zero, zero_div, add_zero, zero_add]
    exact hm_eq

end AlbertsonBounds

/-! ### 3. Alternative Forgotten-Zagreb Upper Bound (Theorem `\ref{alt}` and Remark) -/

section AlternativeUpperBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_diminishedSomborWeight_sq_eq :
    G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
        (fun _ _ ↦ by rw [diminishedSomborWeight_comm]) =
      (#G.edgeFinset : ℝ) / 2 +
        1 / 2 * G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm := by
  rw [← mul_one_div, ← G.edgeDegreeSum_const (1 / 2), ← G.edgeDegreeSum_mul_left (1 / 2),
    ← G.edgeDegreeSum_add]
  refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  exact diminishedSomborWeight_sq_eq (by linarith)

private lemma sum_diminishedSomborWeight_sq_le_card_div_two_add_sigma_div_eight :
    G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
        (fun _ _ ↦ by rw [diminishedSomborWeight_comm]) ≤
      (#G.edgeFinset : ℝ) / 2 + G.sigmaIrregularity / 8 := by
  have h2 : G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm ≤ G.sigmaIrregularity / 4 := by
    rw [sigmaIrregularity_def, div_eq_inv_mul, ← G.edgeDegreeSum_mul_left]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
    unfold relDiffSqWeight; rw [div_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
  linarith [sum_diminishedSomborWeight_sq_eq G]

/-- **Theorem `\ref{alt}`**: On a connected finite simple graph with `G.edgeFinset.Nonempty`,
$DSO(G) \le \sqrt{\frac{m^2}{2} + \frac{m}{8}(F(G) - 2 M_2(G))}$. -/
theorem diminishedSomborIndex_le_sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 / 2 +
        (#G.edgeFinset : ℝ) / 8 * (G.forgottenIndex - 2 * G.secondZagrebIndex)) := by
  have _ := hconn
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  rw [← sigmaIrregularity_eq_forgotten_sub_two_secondZagreb]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := edgeDegreeSum_sq_le (G := G) (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ diminishedSomborWeight_comm _ _)
  rw [← diminishedSomborIndex_def] at hcs
  have hmul := mul_le_mul_of_nonneg_left
    (sum_diminishedSomborWeight_sq_le_card_div_two_add_sigma_div_eight G) hm.le
  linarith

/-- **Theorem `\ref{alt}` (equality characterization)**: Equality holds in
`diminishedSomborIndex_le_sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb` if and only if
`G` is regular. -/
theorem diminishedSomborIndex_eq_sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 / 2 +
        (#G.edgeFinset : ℝ) / 8 * (G.forgottenIndex - 2 * G.secondZagrebIndex)) ↔
      G.IsRegular := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  rw [← sigmaIrregularity_eq_forgotten_sub_two_secondZagreb]
  constructor
  · intro heq
    have hrhs_nn : 0 ≤ (#G.edgeFinset : ℝ) ^ 2 / 2 +
        (#G.edgeFinset : ℝ) / 8 * G.sigmaIrregularity := by
      have := G.sigmaIrregularity_nonneg; positivity
    have hsq : diminishedSomborIndex G ^ 2 =
        (#G.edgeFinset : ℝ) ^ 2 / 2 + (#G.edgeFinset : ℝ) / 8 * G.sigmaIrregularity := by
      rw [heq, Real.sq_sqrt hrhs_nn]
    have hcs := edgeDegreeSum_sq_le (G := G) (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ diminishedSomborWeight_comm _ _)
    rw [← diminishedSomborIndex_def] at hcs
    have hsum := sum_diminishedSomborWeight_sq_le_card_div_two_add_sigma_div_eight G
    have hsum_eq : G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
        (fun _ _ ↦ by rw [diminishedSomborWeight_comm]) =
        (#G.edgeFinset : ℝ) / 2 + G.sigmaIrregularity / 8 :=
      mul_left_cancel₀ hm.ne' (le_antisymm (mul_le_mul_of_nonneg_left hsum hm.le) (by linarith))
    have h2_eq : G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm =
        G.sigmaIrregularity / 4 := by linarith [sum_diminishedSomborWeight_sq_eq G]
    rw [sigmaIrregularity_def, div_eq_inv_mul, ← G.edgeDegreeSum_mul_left] at h2_eq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v huv ↦ by
      obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
      unfold relDiffSqWeight; rw [div_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)).mp h2_eq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    intro u v huv
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
    have hp := hpoint u v huv
    unfold relDiffSqWeight at hp; rw [div_pow, ← div_eq_inv_mul] at hp
    by_cases hnum : ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0
    · exact Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hnum))
    · have hxy : ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 ≠ 0 := by positivity
      field_simp [hxy] at hp
      have h4 : (4 : ℝ) = ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 :=
        mul_left_cancel₀ hnum (by linarith)
      have hsum2 : (G.degree u : ℝ) + (G.degree v : ℝ) = 2 := by nlinarith
      exact Nat.cast_injective (by linarith : (G.degree u : ℝ) = (G.degree v : ℝ))
  · rintro ⟨d, hd⟩
    rw [diminishedSomborIndex_of_isRegularOfDegree G (isRegularOfDegree_pos_of_nonempty hne hd) hd,
      hd.sigmaIrregularity_eq_zero]
    simp only [mul_zero, add_zero]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm.le]

/-- **Remark `\ref{rem:comparison-upper}` (regular evaluation)**: On an `r`-regular graph with
`0 < r`, the upper bound of Theorem `\ref{alt}` evaluates to $m / \sqrt{2}$. -/
theorem sqrt_sq_div_two_add_forgotten_sub_two_secondZagreb_of_isRegularOfDegree {r : ℕ}
    (hr : 0 < r) (hreg : G.IsRegularOfDegree r) :
    Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 / 2 +
      (#G.edgeFinset : ℝ) / 8 * (G.forgottenIndex - 2 * G.secondZagrebIndex)) =
      (#G.edgeFinset : ℝ) / Real.sqrt 2 := by
  have _ := hr
  rw [← sigmaIrregularity_eq_forgotten_sub_two_secondZagreb, hreg.sigmaIrregularity_eq_zero]
  simp only [mul_zero, add_zero]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

end AlternativeUpperBound

/-! ### 5. Sigma Irregularity Bounds (Theorem `\ref{thm:DSO-sigma}` and Remark) -/

section SigmaBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sigma_lower_step1_pointwise {u v : V} (huv : G.Adj u v) :
    1 / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / Real.sqrt 2 * relDiffSqWeight (G.degree u) (G.degree v) ≤
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)]
  have ht1 := relDiffSqWeight_le_one G huv
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (one_add_sqrt_two_sub_one_mul_le_sqrt_one_add ht0 ht1)
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
  linarith [show 1 / Real.sqrt 2 * (1 + (Real.sqrt 2 - 1) * t) =
    1 / Real.sqrt 2 + (Real.sqrt 2 - 1) / Real.sqrt 2 * t by ring]

private lemma sigma_lower_step1_pointwise_eq_implies {u v : V} (huv : G.Adj u v)
    (hp : 1 / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / Real.sqrt 2 * relDiffSqWeight (G.degree u) (G.degree v) =
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ)) :
    G.degree u = G.degree v := by
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_eq_inv_sqrt_two_mul_sqrt_relDiff (by linarith)] at hp
  have ht1 := relDiffSqWeight_lt_one G huv
  set t := relDiffSqWeight (G.degree u) (G.degree v)
  have ht0 : 0 ≤ t := sq_nonneg _
  have hroot : 1 + (Real.sqrt 2 - 1) * t = Real.sqrt (1 + t) :=
    mul_left_cancel₀ (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) (by
      linarith [show 1 / Real.sqrt 2 * (1 + (Real.sqrt 2 - 1) * t) =
        1 / Real.sqrt 2 + (Real.sqrt 2 - 1) / Real.sqrt 2 * t by ring])
  exact (relDiffSqWeight_eq_zero_iff G huv).mp
    ((one_add_sqrt_two_sub_one_mul_eq_sqrt_one_add_iff ht0 ht1).mp hroot)

private lemma sigma_lower_step1 :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / Real.sqrt 2 *
          G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm ≤
      diminishedSomborIndex G := by
  rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
    ← G.edgeDegreeSum_mul_left ((Real.sqrt 2 - 1) / Real.sqrt 2), ← G.edgeDegreeSum_add]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ sigma_lower_step1_pointwise G h

/-- **Theorem `\ref{thm:DSO-sigma}` (lower bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`,
$\frac{m}{\sqrt{2}} + \frac{\sqrt{2} - 1}{4\sqrt{2}} \cdot \frac{\sigma(G)}{\Delta^2}
\le DSO(G)$. -/
theorem card_div_sqrt_two_add_sigma_le (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / (4 * Real.sqrt 2) *
          (G.sigmaIrregularity / (G.maxDegree : ℝ) ^ 2) ≤
      diminishedSomborIndex G := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  have h1s := sigma_lower_step1 G
  have h2s := sigma_div_four_maxDegree_sq_le_relDiffSq G hconn hne
  have hmul := mul_le_mul_of_nonneg_left h2s (div_nonneg sqrt_two_sub_one_pos.le sqrt_two_pos.le)
  have hrew : (Real.sqrt 2 - 1) / (4 * Real.sqrt 2) *
      (G.sigmaIrregularity / (G.maxDegree : ℝ) ^ 2) =
      (Real.sqrt 2 - 1) / Real.sqrt 2 *
        (G.sigmaIrregularity / (4 * (G.maxDegree : ℝ) ^ 2)) := by
    field_simp [sqrt_two_ne_zero, hΔ.ne']
  linarith

/-- **Theorem `\ref{thm:DSO-sigma}` (lower-bound equality)**: Equality holds in
`card_div_sqrt_two_add_sigma_le` if and only if `G` is regular. -/
theorem card_div_sqrt_two_add_sigma_eq_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / (4 * Real.sqrt 2) *
          (G.sigmaIrregularity / (G.maxDegree : ℝ) ^ 2) =
      diminishedSomborIndex G ↔ G.IsRegular := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  constructor
  · intro heq
    have h1s := sigma_lower_step1 G
    have h2s := sigma_div_four_maxDegree_sq_le_relDiffSq G hconn hne
    have hmul := mul_le_mul_of_nonneg_left h2s (div_nonneg sqrt_two_sub_one_pos.le sqrt_two_pos.le)
    have hrew : (Real.sqrt 2 - 1) / (4 * Real.sqrt 2) *
        (G.sigmaIrregularity / (G.maxDegree : ℝ) ^ 2) =
        (Real.sqrt 2 - 1) / Real.sqrt 2 *
          (G.sigmaIrregularity / (4 * (G.maxDegree : ℝ) ^ 2)) := by
      field_simp [sqrt_two_ne_zero, hΔ.ne']
    have heq1 : (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        (Real.sqrt 2 - 1) / Real.sqrt 2 *
          G.edgeDegreeSum relDiffSqWeight relDiffSqWeight_comm =
        diminishedSomborIndex G := by linarith
    rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
      ← G.edgeDegreeSum_mul_left ((Real.sqrt 2 - 1) / Real.sqrt 2), ← G.edgeDegreeSum_add] at heq1
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ sigma_lower_step1_pointwise G h).mp heq1
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ sigma_lower_step1_pointwise_eq_implies G huv (hpoint u v huv)
  · rintro ⟨d, hd⟩
    rw [diminishedSomborIndex_of_isRegularOfDegree G (isRegularOfDegree_pos_of_nonempty hne hd) hd,
      hd.sigmaIrregularity_eq_zero]; simp

private lemma relDiffSqWeight_le_sigma_bound (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v) :
    relDiffSqWeight (G.degree u) (G.degree v) ≤
      ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 / (4 * (G.minDegree : ℝ) ^ 2) := by
  have _ := minDegree_pos_real hconn hne
  obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
  unfold relDiffSqWeight; rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

private lemma sigma_upper_pointwise (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    {u v : V} (huv : G.Adj u v) :
    diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      1 / Real.sqrt 2 +
        1 / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) *
          ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
  have h := diminishedSomborWeight_le_of_relDiffSqWeight_le G huv
    (relDiffSqWeight_le_sigma_bound G hconn hne huv)
  linarith [show 1 / (2 * Real.sqrt 2) *
      (((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 / (4 * (G.minDegree : ℝ) ^ 2)) =
    1 / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) *
      ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 by ring]

private lemma sigma_upper_pointwise_eq_implies (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    {u v : V} (huv : G.Adj u v)
    (hp : diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) =
      1 / Real.sqrt 2 +
        1 / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) *
          ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2) :
    G.degree u = G.degree v :=
  diminishedSomborWeight_eq_of_relDiffSqWeight_le G huv
    (relDiffSqWeight_le_sigma_bound G hconn hne huv) (by
      linarith [show 1 / (2 * Real.sqrt 2) *
          (((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 / (4 * (G.minDegree : ℝ) ^ 2)) =
        1 / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) *
          ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 by ring])

/-- **Theorem `\ref{thm:DSO-sigma}` (upper bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`,
$DSO(G) \le \frac{m}{\sqrt{2}} + \frac{\sigma(G)}{8\sqrt{2}\,\delta^2}$. -/
theorem diminishedSomborIndex_le_card_div_sqrt_two_add_sigma (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.sigmaIrregularity / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) := by
  rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
    div_eq_mul_one_div G.sigmaIrregularity, mul_comm G.sigmaIrregularity,
    sigmaIrregularity_def, ← G.edgeDegreeSum_mul_left, ← G.edgeDegreeSum_add]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ sigma_upper_pointwise G hconn hne h

/-- **Theorem `\ref{thm:DSO-sigma}` (upper-bound equality)**: Equality holds in
`diminishedSomborIndex_le_card_div_sqrt_two_add_sigma` if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_card_div_sqrt_two_add_sigma_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.sigmaIrregularity / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) ↔ G.IsRegular := by
  constructor
  · intro heq
    rw [diminishedSomborIndex_def, ← mul_one_div, ← G.edgeDegreeSum_const (1 / Real.sqrt 2),
      div_eq_mul_one_div G.sigmaIrregularity, mul_comm G.sigmaIrregularity,
      sigmaIrregularity_def, ← G.edgeDegreeSum_mul_left, ← G.edgeDegreeSum_add] at heq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ sigma_upper_pointwise G hconn hne h).mp heq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ sigma_upper_pointwise_eq_implies G hconn hne huv (hpoint u v huv)
  · rintro ⟨d, hd⟩
    rw [diminishedSomborIndex_of_isRegularOfDegree G (isRegularOfDegree_pos_of_nonempty hne hd) hd,
      hd.sigmaIrregularity_eq_zero]; simp

/-- **Remark comparison at $\delta = 1$**: For a connected non-regular graph with minimum
degree $1$, the upper bound of Theorem `\ref{alt}` is strictly sharper than that of
Theorem `\ref{thm:DSO-sigma}`. -/
theorem alt_upper_lt_sigma_upper_of_minDegree_eq_one (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) (hδ : G.minDegree = 1) (hnreg : ¬G.IsRegular) :
    Real.sqrt ((#G.edgeFinset : ℝ) ^ 2 / 2 +
        (#G.edgeFinset : ℝ) / 8 * (G.forgottenIndex - 2 * G.secondZagrebIndex)) <
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        G.sigmaIrregularity / (8 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  rw [← sigmaIrregularity_eq_forgotten_sub_two_secondZagreb, hδ, Nat.cast_one, one_pow, mul_one]
  have hsig_pos : 0 < G.sigmaIrregularity := by
    refine lt_of_le_of_ne G.sigmaIrregularity_nonneg fun h0 ↦ hnreg ?_
    have halb0 : G.albertsonIrregularity = 0 :=
      le_antisymm (h0 ▸ G.albertsonIrregularity_le_sigmaIrregularity) G.albertsonIrregularity_nonneg
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ Nat.cast_injective ((G.albertsonIrregularity_eq_zero_iff.mp halb0) u v huv)
  have hrhs_pos : 0 < (#G.edgeFinset : ℝ) / Real.sqrt 2 + G.sigmaIrregularity / (8 * Real.sqrt 2) :=
    by positivity
  rw [Real.sqrt_lt' hrhs_pos]
  have hsq_rhs :
      ((#G.edgeFinset : ℝ) / Real.sqrt 2 + G.sigmaIrregularity / (8 * Real.sqrt 2)) ^ 2 =
      (#G.edgeFinset : ℝ) ^ 2 / 2 + (#G.edgeFinset : ℝ) / 8 * G.sigmaIrregularity +
        G.sigmaIrregularity ^ 2 / 128 := by
    calc ((#G.edgeFinset : ℝ) / Real.sqrt 2 + G.sigmaIrregularity / (8 * Real.sqrt 2)) ^ 2
        = (#G.edgeFinset : ℝ) ^ 2 / Real.sqrt 2 ^ 2 +
            2 * (#G.edgeFinset : ℝ) * G.sigmaIrregularity / (8 * Real.sqrt 2 ^ 2) +
            G.sigmaIrregularity ^ 2 / (64 * Real.sqrt 2 ^ 2) := by ring
      _ = (#G.edgeFinset : ℝ) ^ 2 / 2 + (#G.edgeFinset : ℝ) / 8 * G.sigmaIrregularity +
            G.sigmaIrregularity ^ 2 / 128 := by rw [sqrt_two_sq]; ring
  have hpos_term : 0 < G.sigmaIrregularity ^ 2 / 128 := by positivity
  linarith

end SigmaBounds

/-! ### 6. Total Irregularity Bound (Theorem `\ref{new:irr-upper-implicit}` and Remark) -/

section TotalIrregularityBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sigmaIrregularity_add_compl_eq_sigmaTotalIrregularity [DecidableEq V] :
    G.sigmaIrregularity +
      Gᶜ.edgeWeightSum (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2)
        (fun _ _ ↦ by ring) =
      G.sigmaTotalIrregularity := by
  classical
  rw [G.sigmaTotalIrregularity_eq_sum_top_edgeFinset, sigmaIrregularity_def, edgeDegreeSum_def]
  have hmem : ∀ e : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeFinset ↔
      e ∈ G.edgeFinset ∨ e ∈ Gᶜ.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset]
      by_cases hadj : G.Adj u v
      · exact ⟨fun _ ↦ Or.inl hadj, fun _ ↦ G.ne_of_adj hadj⟩
      · exact ⟨fun hne ↦ Or.inr ⟨hne, hadj⟩,
          fun h ↦ h.elim (fun h1 ↦ absurd h1 hadj) (fun h2 ↦ h2.1)⟩
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; rw [Finset.mem_union, hmem]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heGc
    rw [mem_edgeFinset] at heG heGc
    induction e using Sym2.ind with
    | _ u v => exact heGc.2 heG
  have hsum :
      G.edgeWeightSum (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2)
          (fun _ _ ↦ by ring) +
        Gᶜ.edgeWeightSum (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2)
          (fun _ _ ↦ by ring) =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩ e := by
    rw [edgeWeightSum_def, edgeWeightSum_def, ← Finset.sum_union hdisj, hunion]
  exact hsum

/-- **Remark (nonnegativity of subtracted correction term)**: For any non-regular finite
simple graph, $\frac{(n M_1(G) - 4m^2) - \sigma(G)}{\Delta - \delta} \ge 0$. -/
theorem totalIrregularity_correction_nonneg (hnreg : ¬G.IsRegular) :
    0 ≤ (((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) -
        G.sigmaIrregularity) / ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) := by
  rw [← sigmaTotalIrregularity_eq_card_mul_firstZagreb_sub_four_sq]
  have hlt : (G.minDegree : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_lt.mpr (not_isRegular_implies_minDegree_lt_maxDegree hnreg)
  have hsig := G.sigmaIrregularity_le_sigmaTotalIrregularity
  exact div_nonneg (by linarith) (by linarith)

/-- **Theorem `\ref{new:irr-upper-implicit}`**: On a connected non-regular finite simple graph,
$DSO(G) \le \frac{m}{\sqrt{2}} +
\frac{1}{4\sqrt{2}\,\delta}\left(irr_t(G) -
\frac{(n M_1(G) - 4m^2) - \sigma(G)}{\Delta - \delta}\right)$.
-/
theorem diminishedSomborIndex_le_totalIrregularity_bound (hconn : G.Connected)
    (hnreg : ¬G.IsRegular) :
    diminishedSomborIndex G ≤
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) *
          (totalIrregularityIndex G -
            (((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) -
              G.sigmaIrregularity) / ((G.maxDegree : ℝ) - (G.minDegree : ℝ))) := by
  classical
  have hne : G.edgeFinset.Nonempty := not_isRegular_implies_edgeFinset_nonempty hnreg
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hdiff : 0 < (G.maxDegree : ℝ) - (G.minDegree : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (not_isRegular_implies_minDegree_lt_maxDegree hnreg))
  have halb_decomp := albertsonIrregularity_add_compl_eq_totalIrregularityIndex G
  have hsig_decomp := sigmaIrregularity_add_compl_eq_sigmaTotalIrregularity G
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagreb_sub_four_sq] at hsig_decomp
  have hcompl :
      Gᶜ.edgeWeightSum (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2)
        (fun _ _ ↦ by ring) ≤
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) *
        Gᶜ.edgeWeightSum (fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|)
          (fun _ _ ↦ abs_sub_comm _ _) := by
    rw [← Gᶜ.edgeWeightSum_mul_left]
    refine Gᶜ.edgeWeightSum_le_edgeWeightSum _ _ fun u v _ ↦ ?_
    have habs_le : |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤
        (G.maxDegree : ℝ) - (G.minDegree : ℝ) := by
      rw [abs_le]
      have := minDegree_le_degree_real (G := G) u; have := degree_le_maxDegree_real (G := G) u
      have := minDegree_le_degree_real (G := G) v; have := degree_le_maxDegree_real (G := G) v
      constructor <;> linarith
    rw [← sq_abs]; nlinarith [abs_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]
  have hdiv_le :
      (((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) -
        G.sigmaIrregularity) / ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ≤
      Gᶜ.edgeWeightSum (fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|)
        (fun _ _ ↦ abs_sub_comm _ _) := by rw [div_le_iff₀ hdiff]; linarith
  have halb_le : G.albertsonIrregularity ≤
      totalIrregularityIndex G -
        (((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) -
          G.sigmaIrregularity) / ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) := by linarith
  have hub := diminishedSomborIndex_le_card_div_sqrt_two_add_albertson G hconn hne
  have hmul := mul_le_mul_of_nonneg_left halb_le
    (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)))
  have hrew : G.albertsonIrregularity / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) =
      1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * G.albertsonIrregularity := by ring
  linarith

/-- **Remark (sharpening over the direct $irr_t$ bound)**: On a connected non-regular finite
simple graph, the upper bound of Theorem `\ref{new:irr-upper-implicit}` is at least as sharp
as $\frac{m}{\sqrt{2}} + \frac{irr_t(G)}{4\sqrt{2}\,\delta}$. -/
theorem totalIrregularity_sharp_bound_le (hconn : G.Connected) (hnreg : ¬G.IsRegular) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) *
          (totalIrregularityIndex G -
            (((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) -
              G.sigmaIrregularity) / ((G.maxDegree : ℝ) - (G.minDegree : ℝ))) ≤
      (#G.edgeFinset : ℝ) / Real.sqrt 2 +
        totalIrregularityIndex G / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) := by
  have hne : G.edgeFinset.Nonempty := not_isRegular_implies_edgeFinset_nonempty hnreg
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hcorr := totalIrregularity_correction_nonneg G hnreg
  have hcoeff : 0 ≤ 1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) := by positivity
  have hrew : totalIrregularityIndex G / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) =
      1 / (4 * Real.sqrt 2 * (G.minDegree : ℝ)) * totalIrregularityIndex G := by ring
  nlinarith

end TotalIrregularityBounds

end Papers.arxiv_2607_20562
