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
# Forgotten and Sombor-Family Bounds for the Diminished Sombor Index

This module establishes sharp lower and upper bounds (with complete equality characterizations
and remark chains) relating the Diminished Sombor index
$DSO(G) = \sum_{uv \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{d_u + d_v}$ to the forgotten index
$F(G)$, the Sombor index $SO(G)$, and the hyper-Zagreb index $HM(G)$, following Taheri-Dehkordi,
Nokhodkar, and Fath-Tabar, *Sharp Bounds on Diminished Sombor Index* (`arXiv:2607.20562v1`,
Section 3).

## Main declarations

- **Forgotten index bounds (Theorem `\ref{DSO-F}` & Remark `\ref{rem:compare-B-C}`)**:
  `forgottenIndex_div_le_diminishedSomborIndex`,
  `forgottenIndex_div_eq_diminishedSomborIndex_iff`,
  `diminishedSomborIndex_le_sqrt_card_mul_forgottenIndex`,
  `diminishedSomborIndex_eq_sqrt_card_mul_forgottenIndex_iff`,
  `card_div_sqrt_two_le_sqrt_card_mul_forgottenIndex`,
  `card_div_sqrt_two_eq_sqrt_card_mul_forgottenIndex_iff`.
- **Sombor-Forgotten-Hyper-Zagreb bounds (Theorem `\ref{strong}`, Corollary `\ref{weak}`,
  Proposition `\ref{DSO-SO-upper}`, Remarks `\ref{remn}`, `\ref{rem:SO-F-HM-chain}`)**:
  `sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_le`,
  `sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_eq_iff`,
  `sombor_sq_div_sqrt_two_mul_forgotten_le`, `sombor_sq_div_sqrt_two_mul_forgotten_eq_iff`,
  `sombor_div_two_maxDegree_le_sombor_sq_div_sqrt_two_mul_forgotten`,
  `sombor_div_two_maxDegree_eq_sombor_sq_div_sqrt_two_mul_forgotten_iff`,
  `diminishedSomborIndex_le_sombor_div_two_minDegree`,
  `diminishedSomborIndex_eq_sombor_div_two_minDegree_iff`,
  `sombor_div_two_minDegree_le_sqrt_card_mul_forgotten_div`,
  `sombor_div_two_minDegree_eq_sqrt_card_mul_forgotten_div_iff`,
  `sqrt_card_mul_forgotten_div_le_sqrt_forgotten_mul_hyperZagreb_div`,
  `sqrt_card_mul_forgotten_div_eq_sqrt_forgotten_mul_hyperZagreb_div_iff`.

## Source correspondence

All declarations above are inside `namespace Papers.arxiv_2607_20562` and correspond 1:1 to
`22_1_.tex` (`arXiv:2607.20562v1`, Section 3: Theorems
`\ref{DSO-F}` and `\ref{strong}`, Corollary `\ref{weak}`, Proposition `\ref{DSO-SO-upper}`,
and Remarks `\ref{rem:compare-B-C}`, `\ref{remn}`, and `\ref{rem:SO-F-HM-chain}`).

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

private lemma isRegular_or_bipartite_biregular_of_edge_sq_add_sq_const (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {c₂ : ℝ}
    (hc : ∀ u v, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c₂) :
    G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  rcases isRegular_or_isBiregularOfDegrees_of_edge_sq_add_sq_const hconn ⟨c₂, hc⟩ with
    hreg | ⟨r, s, hb⟩
  · exact Or.inl hreg
  · by_cases hrs : r = s
    · subst hrs; exact Or.inl ((G.isBiregularOfDegrees_self_iff r).mp hb).isRegular
    · right
      refine ⟨hb.isBipartite hrs, ?_⟩
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ u₀ v₀ =>
        have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
        have : Nonempty V := ⟨u₀⟩
        obtain ⟨xr, hxr⟩ : ∃ x : V, G.degree x = r := by
          rcases hb.2 hadj₀ with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact ⟨u₀, hu⟩
          · exact ⟨v₀, hv⟩
        obtain ⟨xs, hxs⟩ : ∃ x : V, G.degree x = s := by
          rcases hb.2 hadj₀ with ⟨_, hv⟩ | ⟨hu, _⟩
          · exact ⟨v₀, hv⟩
          · exact ⟨u₀, hu⟩
        have hmax : G.maxDegree = max r s := by
          refine le_antisymm ?_
            (max_le (hxr ▸ G.degree_le_maxDegree xr) (hxs ▸ G.degree_le_maxDegree xs))
          obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
          rw [hu]
          rcases hb.1 u with h | h <;> rw [h]
          · exact le_max_left r s
          · exact le_max_right r s
        have hmin : G.minDegree = min r s := by
          refine le_antisymm
            (le_min (hxr ▸ G.minDegree_le_degree xr) (hxs ▸ G.minDegree_le_degree xs)) ?_
          obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
          rw [hu]
          rcases hb.1 u with h | h <;> rw [h]
          · exact min_le_left r s
          · exact min_le_right r s
        rw [hmax, hmin]
        rcases le_total r s with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; exact (G.isBiregularOfDegrees_comm r s).mp hb
        · rw [max_eq_left hle, min_eq_right hle]; exact hb

private lemma isRegular_or_bipartite_biregular_iff_edge_deg_const (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (∃ c₁ c₂ : ℝ, ∀ u v, G.Adj u v →
        (G.degree u : ℝ) + (G.degree v : ℝ) = c₁ ∧
          (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c₂) ↔
      G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  constructor
  · rintro ⟨_, c₂, hc⟩
    exact isRegular_or_bipartite_biregular_of_edge_sq_add_sq_const hconn hne
      fun u v h ↦ (hc u v h).2
  · rintro (⟨d, hd⟩ | ⟨_, hb⟩)
    · refine ⟨2 * (d : ℝ), 2 * (d : ℝ) ^ 2, fun u v _ ↦ ?_⟩
      simp only [hd u, hd v]; exact ⟨by ring, by ring⟩
    · refine ⟨(G.maxDegree : ℝ) + (G.minDegree : ℝ),
        (G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2, fun u v huv ↦ ?_⟩
      rcases hb.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp only [hu, hv, add_comm, and_self]

private lemma adj_degree_sq_add_sq_le_two_maxDegree_sq (u v : V) :
    (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 ≤ 2 * (G.maxDegree : ℝ) ^ 2 := by
  have := degree_le_maxDegree_real (G := G) u
  have := degree_le_maxDegree_real (G := G) v
  nlinarith

private lemma adj_degree_sqrt_sq_add_sq_le (u v : V) :
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ≤
      Real.sqrt 2 * (G.maxDegree : ℝ) := by
  calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
      ≤ Real.sqrt (2 * (G.maxDegree : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (adj_degree_sq_add_sq_le_two_maxDegree_sq (G := G) u v)
    _ = Real.sqrt 2 * (G.maxDegree : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]

end GraphHelpers

end Helpers

/-! ### 4. Forgotten Index Bounds (Theorem `\ref{DSO-F}` and Remark `\ref{rem:compare-B-C}`) -/

section ForgottenBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma forgotten_lower_pointwise (hconn : G.Connected) (hne : G.edgeFinset.Nonempty)
    {u v : V} (huv : G.Adj u v) :
    1 / (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) *
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ≤
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  obtain ⟨hu, hv, _, hmax⟩ := adj_degree_sum_bounds (G := G) huv
  have hxy : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
  have hsqrt_le := adj_degree_sqrt_sq_add_sq_le (G := G) u v
  rw [diminishedSomborWeight_def]
  calc 1 / (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) *
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
      = (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)) /
          ((Real.sqrt 2 * (G.maxDegree : ℝ)) * (2 * (G.maxDegree : ℝ))) := by
        rw [Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (Real.sqrt 2 * (G.maxDegree : ℝ))) /
          ((Real.sqrt 2 * (G.maxDegree : ℝ)) * ((G.degree u : ℝ) + (G.degree v : ℝ))) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
          (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity))
    _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
          ((G.degree u : ℝ) + (G.degree v : ℝ)) := by
        field_simp [sqrt_two_ne_zero, hΔ.ne', hxy.ne']

private lemma forgotten_lower_pointwise_eq_implies (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v)
    (hp : 1 / (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) *
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) =
      diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ)) :
    G.degree u = G.degree v := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  obtain ⟨hu, hv, _, hmax⟩ := adj_degree_sum_bounds (G := G) huv
  have hxy : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
  rw [diminishedSomborWeight_def, one_div, inv_mul_eq_div] at hp
  have hsqrt_le := adj_degree_sqrt_sq_add_sq_le (G := G) u v
  have hr_pos : 0 < Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by positivity
  rw [div_eq_div_iff (by positivity) hxy.ne'] at hp
  have hp' :
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((G.degree u : ℝ) + (G.degree v : ℝ))) =
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := by
    calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((G.degree u : ℝ) + (G.degree v : ℝ)))
        = (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)) *
            ((G.degree u : ℝ) + (G.degree v : ℝ)) := by ring
      _ = ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((G.degree u : ℝ) + (G.degree v : ℝ)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := hp
  have hprod_eq :
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          ((G.degree u : ℝ) + (G.degree v : ℝ)) =
        (Real.sqrt 2 * (G.maxDegree : ℝ)) * (2 * (G.maxDegree : ℝ)) := by
    apply mul_left_cancel₀ hr_pos.ne'
    calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((G.degree u : ℝ) + (G.degree v : ℝ)))
        = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := hp'
      _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((Real.sqrt 2 * (G.maxDegree : ℝ)) * (2 * (G.maxDegree : ℝ))) := by ring
  have hge_s : Real.sqrt 2 * (G.maxDegree : ℝ) ≤
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (G.maxDegree : ℝ))
    calc (Real.sqrt 2 * (G.maxDegree : ℝ)) * (2 * (G.maxDegree : ℝ))
        = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            ((G.degree u : ℝ) + (G.degree v : ℝ)) := hprod_eq.symm
      _ ≤ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) * (2 * (G.maxDegree : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax hr_pos.le
  have heq_s : Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) =
      Real.sqrt 2 * (G.maxDegree : ℝ) :=
    le_antisymm hsqrt_le hge_s
  have hsq_eq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = 2 * (G.maxDegree : ℝ) ^ 2 := by
    calc (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2
        = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ = 2 * (G.maxDegree : ℝ) ^ 2 := by rw [heq_s, mul_pow, sqrt_two_sq]
  have := degree_le_maxDegree_real (G := G) u; have := degree_le_maxDegree_real (G := G) v
  exact Nat.cast_injective (by nlinarith : (G.degree u : ℝ) = (G.degree v : ℝ))

/-- **Theorem `\ref{DSO-F}` (lower bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $\frac{F(G)}{2\sqrt{2}\,\Delta^2} \le DSO(G)$. -/
theorem forgottenIndex_div_le_diminishedSomborIndex (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.forgottenIndex / (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) ≤ diminishedSomborIndex G := by
  rw [div_eq_mul_inv, mul_comm G.forgottenIndex, ← one_div, forgottenIndex_def,
    ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦ forgotten_lower_pointwise G hconn hne h

/-- **Theorem `\ref{DSO-F}` (lower-bound equality)**: Equality holds in
`forgottenIndex_div_le_diminishedSomborIndex` if and only if `G` is regular. -/
theorem forgottenIndex_div_eq_diminishedSomborIndex_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.forgottenIndex / (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) =
      diminishedSomborIndex G ↔ G.IsRegular := by
  constructor
  · intro heq
    rw [div_eq_mul_inv, mul_comm G.forgottenIndex, ← one_div, forgottenIndex_def,
      ← G.edgeDegreeSum_mul_left, diminishedSomborIndex_def] at heq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ forgotten_lower_pointwise G hconn hne h).mp heq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ forgotten_lower_pointwise_eq_implies G hconn hne huv (hpoint u v huv)
  · rintro ⟨d, hd⟩
    have hd_pos := isRegularOfDegree_pos_of_nonempty hne hd
    have := nonempty_of_edgeFinset_nonempty hne
    rw [diminishedSomborIndex_of_isRegularOfDegree G hd_pos hd, hd.maxDegree_eq,
      forgottenIndex_def, hd.edgeDegreeSum_eq]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp [hd_ne, sqrt_two_ne_zero]; linarith [sqrt_two_sq]

private lemma sum_diminishedSomborWeight_sq_le_forgotten_div (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
        (fun _ _ ↦ by rw [diminishedSomborWeight_comm]) ≤
      G.forgottenIndex / (4 * (G.minDegree : ℝ) ^ 2) := by
  have _ := minDegree_pos_real hconn hne
  rw [forgottenIndex_def, div_eq_inv_mul, ← G.edgeDegreeSum_mul_left]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
  obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_def, div_pow, Real.sq_sqrt (by positivity), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma forgotten_upper_pointwise_eq_implies (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v)
    (hp : diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ^ 2 =
      (4 * (G.minDegree : ℝ) ^ 2)⁻¹ * ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)) :
    G.degree u = G.degree v := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_def, div_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div] at hp
  have hpos_num : 0 < (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)] at hp
  have hden : ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 = 4 * (G.minDegree : ℝ) ^ 2 :=
    mul_left_cancel₀ hpos_num.ne' (by linarith)
  have hsum_d : (G.degree u : ℝ) + (G.degree v : ℝ) = 2 * (G.minDegree : ℝ) := by nlinarith
  have := minDegree_le_degree_real (G := G) u; have := minDegree_le_degree_real (G := G) v
  exact Nat.cast_injective (by linarith : (G.degree u : ℝ) = (G.degree v : ℝ))

/-- **Theorem `\ref{DSO-F}` (upper bound)**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $DSO(G) \le \frac{1}{2\delta}\sqrt{m\,F(G)}$. -/
theorem diminishedSomborIndex_le_sqrt_card_mul_forgottenIndex (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤
      1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hcs := edgeDegreeSum_sq_le (G := G) (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ diminishedSomborWeight_comm _ _)
  rw [← diminishedSomborIndex_def] at hcs
  have hsum := sum_diminishedSomborWeight_sq_le_forgotten_div G hconn hne
  have hsq : diminishedSomborIndex G ^ 2 ≤
      (1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le G.forgottenIndex_nonneg)]
    calc diminishedSomborIndex G ^ 2
        ≤ (#G.edgeFinset : ℝ) * (G.forgottenIndex / (4 * (G.minDegree : ℝ) ^ 2)) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hsum hm.le)
      _ = (1 / (2 * (G.minDegree : ℝ))) ^ 2 * ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
          field_simp [hδ.ne']; ring
  nlinarith [diminishedSomborIndex_nonneg G,
    show 0 ≤ 1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) by
      positivity]

/-- **Theorem `\ref{DSO-F}` (upper-bound equality)**: Equality holds in
`diminishedSomborIndex_le_sqrt_card_mul_forgottenIndex` if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_sqrt_card_mul_forgottenIndex_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G =
      1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) ↔
      G.IsRegular := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  constructor
  · intro heq
    have hcs := edgeDegreeSum_sq_le (G := G) (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ diminishedSomborWeight_comm _ _)
    rw [← diminishedSomborIndex_def] at hcs
    have hsum := sum_diminishedSomborWeight_sq_le_forgotten_div G hconn hne
    have hsq_eq : diminishedSomborIndex G ^ 2 =
        (#G.edgeFinset : ℝ) * (G.forgottenIndex / (4 * (G.minDegree : ℝ) ^ 2)) := by
      rw [heq, mul_pow, Real.sq_sqrt (mul_nonneg hm.le G.forgottenIndex_nonneg)]
      field_simp [hδ.ne']; ring
    have hsum_eq : G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ) ^ 2)
        (fun _ _ ↦ by rw [diminishedSomborWeight_comm]) =
        G.forgottenIndex / (4 * (G.minDegree : ℝ) ^ 2) :=
      mul_left_cancel₀ hm.ne' (le_antisymm (mul_le_mul_of_nonneg_left hsum hm.le) (by linarith))
    rw [forgottenIndex_def, div_eq_inv_mul, ← G.edgeDegreeSum_mul_left] at hsum_eq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v huv ↦ by
      obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
      rw [diminishedSomborWeight_def, div_pow, Real.sq_sqrt (by positivity), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).mp hsum_eq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    exact fun u v huv ↦ forgotten_upper_pointwise_eq_implies G hconn hne huv (hpoint u v huv)
  · rintro ⟨d, hd⟩
    have hd_pos := isRegularOfDegree_pos_of_nonempty hne hd
    have := nonempty_of_edgeFinset_nonempty hne
    rw [diminishedSomborIndex_of_isRegularOfDegree G hd_pos hd, hd.minDegree_eq,
      forgottenIndex_def, hd.edgeDegreeSum_eq]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hid : (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) * ((d : ℝ) ^ 2 + (d : ℝ) ^ 2)) =
        (Real.sqrt 2 * (#G.edgeFinset : ℝ) * (d : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, sqrt_two_sq]; ring
    rw [hid, Real.sqrt_sq (by positivity)]
    field_simp [hd_ne, sqrt_two_ne_zero]; linarith [sqrt_two_sq]

/-- **Remark `\ref{rem:compare-B-C}`**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $\frac{m}{\sqrt{2}} \le \frac{1}{2\delta}\sqrt{m\,F(G)}$. -/
theorem card_div_sqrt_two_le_sqrt_card_mul_forgottenIndex (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 ≤
      1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hF : (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) ≤ G.forgottenIndex := by
    rw [forgottenIndex_def, ← G.edgeDegreeSum_const]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
    have := minDegree_le_degree_real (G := G) u; have := minDegree_le_degree_real (G := G) v
    nlinarith
  have hsq : ((#G.edgeFinset : ℝ) / Real.sqrt 2) ^ 2 ≤
      (1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)) ^ 2 := by
    rw [div_pow, sqrt_two_sq, mul_pow, Real.sq_sqrt (mul_nonneg hm.le G.forgottenIndex_nonneg)]
    have hmul := mul_le_mul_of_nonneg_left hF hm.le
    calc (#G.edgeFinset : ℝ) ^ 2 / 2
        = 1 / (4 * (G.minDegree : ℝ) ^ 2) *
            ((#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2))) := by
          field_simp [hδ.ne']; ring
      _ ≤ 1 / (4 * (G.minDegree : ℝ) ^ 2) * ((#G.edgeFinset : ℝ) * G.forgottenIndex) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (1 / (2 * (G.minDegree : ℝ))) ^ 2 * ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
          field_simp [hδ.ne']; ring
  nlinarith [div_nonneg hm.le sqrt_two_pos.le,
    show 0 ≤ 1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) by
      positivity]

/-- **Remark `\ref{rem:compare-B-C}` (equality characterization)**: Equality holds in
`card_div_sqrt_two_le_sqrt_card_mul_forgottenIndex` if and only if `G` is regular. -/
theorem card_div_sqrt_two_eq_sqrt_card_mul_forgottenIndex_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) / Real.sqrt 2 =
      1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) ↔
      G.IsRegular := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  constructor
  · intro heq
    have hsq : ((#G.edgeFinset : ℝ) / Real.sqrt 2) ^ 2 =
        (1 / (2 * (G.minDegree : ℝ)) * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)) ^ 2 := by
      rw [heq]
    rw [div_pow, sqrt_two_sq, mul_pow, Real.sq_sqrt (mul_nonneg hm.le G.forgottenIndex_nonneg)]
      at hsq
    have hF_eq : (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) = G.forgottenIndex := by
      have hmul : (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2)) =
          (#G.edgeFinset : ℝ) * G.forgottenIndex := by
        rw [one_div, inv_pow, mul_comm ((2 * (G.minDegree : ℝ)) ^ 2)⁻¹, ← div_eq_mul_inv,
          div_eq_div_iff two_ne_zero (by positivity)] at hsq
        linarith
      exact mul_left_cancel₀ hm.ne' hmul
    rw [forgottenIndex_def, ← G.edgeDegreeSum_const] at hF_eq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v _ ↦ by
      have := minDegree_le_degree_real (G := G) u; have := minDegree_le_degree_real (G := G) v
      nlinarith).mp hF_eq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    intro u v huv
    have hp := hpoint u v huv
    have := minDegree_le_degree_real (G := G) u; have := minDegree_le_degree_real (G := G) v
    exact Nat.cast_injective (by nlinarith : (G.degree u : ℝ) = (G.degree v : ℝ))
  · rintro ⟨d, hd⟩
    rw [← diminishedSomborIndex_of_isRegularOfDegree G
      (isRegularOfDegree_pos_of_nonempty hne hd) hd]
    exact (diminishedSomborIndex_eq_sqrt_card_mul_forgottenIndex_iff G hconn hne).mpr ⟨d, hd⟩

end ForgottenBounds

/-! ### 7. Sombor, Forgotten, and Hyper-Zagreb Bounds
(`\ref{strong}`, `\ref{weak}`, `\ref{DSO-SO-upper}`) -/

section SomborRelations

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def somborEdgeWeight (x y : ℕ) : ℝ :=
  Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)

private lemma somborEdgeWeight_comm (x y : ℕ) :
    somborEdgeWeight x y = somborEdgeWeight y x := by
  unfold somborEdgeWeight; rw [add_comm ((x : ℝ) ^ 2)]

private noncomputable def mixedSomborWeight (x y : ℕ) : ℝ :=
  ((x : ℝ) + (y : ℝ)) * somborEdgeWeight x y

private lemma mixedSomborWeight_comm (x y : ℕ) :
    mixedSomborWeight x y = mixedSomborWeight y x := by
  unfold mixedSomborWeight; rw [add_comm (x : ℝ), somborEdgeWeight_comm]

private lemma edgeDegreeSum_pos_of_nonempty (hne : G.edgeFinset.Nonempty) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hpos : ∀ u v, G.Adj u v → 0 < w (G.degree u) (G.degree v)) :
    0 < G.edgeDegreeSum w hw := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_pos (fun e he ↦ ?_) hne
  induction e using Sym2.ind with
  | _ u v => exact hpos u v (G.mem_edgeFinset.mp he)

private lemma forgottenIndex_pos_of_nonempty (hne : G.edgeFinset.Nonempty) :
    0 < G.forgottenIndex := by
  rw [forgottenIndex_def]
  exact edgeDegreeSum_pos_of_nonempty G hne _ fun u v huv ↦ by
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv; positivity

private lemma firstHyperZagrebIndex_pos_of_nonempty (hne : G.edgeFinset.Nonempty) :
    0 < G.firstHyperZagrebIndex := by
  rw [firstHyperZagrebIndex_def]
  exact edgeDegreeSum_pos_of_nonempty G hne _ fun u v huv ↦ by
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv; positivity

private lemma somborIndex_pos_of_nonempty (hne : G.edgeFinset.Nonempty) :
    0 < G.somborIndex := by
  rw [somborIndex_def]
  exact edgeDegreeSum_pos_of_nonempty G hne _ fun u v huv ↦ by
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv; positivity

private lemma somborIndex_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.somborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (d : ℝ)) := by
  rw [somborIndex_def, hd.edgeDegreeSum_eq]
  have hrad : Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * (d : ℝ) := by
    rw [show (d : ℝ) ^ 2 + (d : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hrad]

private lemma forgottenIndex_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.forgottenIndex = (#G.edgeFinset : ℝ) * (2 * (d : ℝ) ^ 2) := by
  rw [forgottenIndex_def, hd.edgeDegreeSum_eq]; ring

private lemma somborIndex_eq_somborEdgeWeight :
    G.somborIndex = G.edgeDegreeSum somborEdgeWeight somborEdgeWeight_comm := by
  rw [somborIndex_def]; exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ rfl

private lemma engel_sombor_factorization :
    G.somborIndex =
      ∑ e ∈ G.edgeFinset,
        Real.sqrt (Sym2.lift ⟨fun u v ↦ mixedSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ mixedSomborWeight_comm _ _⟩ e) *
        Real.sqrt (Sym2.lift ⟨fun u v ↦
          diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ diminishedSomborWeight_comm _ _⟩ e) := by
  rw [somborIndex_eq_somborEdgeWeight, edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) (G.mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk, mixedSomborWeight, somborEdgeWeight, diminishedSomborWeight_def]
    rw [← Real.sqrt_mul (by positivity)]; congr 1
    field_simp [(by linarith : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0)]
    exact (Real.sq_sqrt (by positivity : 0 ≤ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)).symm

private lemma engel_lhs_sq_sum :
    (∑ e ∈ G.edgeFinset,
        Real.sqrt (Sym2.lift ⟨fun u v ↦ mixedSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ mixedSomborWeight_comm _ _⟩ e) ^ 2) =
      G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) (G.mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk, mixedSomborWeight, somborEdgeWeight]
    exact Real.sq_sqrt (by positivity)

private lemma engel_rhs_sq_sum :
    (∑ e ∈ G.edgeFinset,
        Real.sqrt (Sym2.lift ⟨fun u v ↦
          diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ diminishedSomborWeight_comm _ _⟩ e) ^ 2) =
      diminishedSomborIndex G := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) (G.mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk]; exact Real.sq_sqrt (diminishedSomborWeight_nonneg (by linarith))

private lemma sombor_sq_le_mixed_mul_dso :
    G.somborIndex ^ 2 ≤
      G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm * diminishedSomborIndex G := by
  rw [engel_sombor_factorization, ← engel_lhs_sq_sum, ← engel_rhs_sq_sum]
  exact sum_mul_sq_le_sq_mul_sq G.edgeFinset _ _

private lemma mixed_sum_eq_dot :
    G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ),
          fun _ _ ↦ add_comm _ _⟩ e *
        Sym2.lift ⟨fun u v ↦ somborEdgeWeight (G.degree u) (G.degree v),
          fun _ _ ↦ somborEdgeWeight_comm _ _⟩ e := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  exact Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e

private lemma firstHyperZagreb_eq_sum_sq :
    G.firstHyperZagrebIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ),
          fun _ _ ↦ add_comm _ _⟩ e ^ 2 := by
  rw [firstHyperZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  exact Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun _ _ ↦ rfl) e

private lemma forgotten_eq_sum_somborEdgeWeight_sq :
    G.forgottenIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ somborEdgeWeight (G.degree u) (G.degree v),
          fun _ _ ↦ somborEdgeWeight_comm _ _⟩ e ^ 2 := by
  rw [forgottenIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp only [Sym2.lift_mk, somborEdgeWeight]; exact (Real.sq_sqrt (by positivity)).symm

private lemma mixed_sum_sq_le_hyperZagreb_mul_forgotten :
    G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm ^ 2 ≤
      G.firstHyperZagrebIndex * G.forgottenIndex := by
  rw [mixed_sum_eq_dot, firstHyperZagreb_eq_sum_sq, forgotten_eq_sum_somborEdgeWeight_sq]
  exact sum_mul_sq_le_sq_mul_sq G.edgeFinset _ _

/-- **Theorem `\ref{strong}`**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $DSO(G) \ge \frac{SO(G)^2}{\sqrt{F(G)\,HM(G)}}$. -/
theorem sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_le (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex ^ 2 / Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) ≤
      diminishedSomborIndex G := by
  have _ := hconn
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM : 0 < G.firstHyperZagrebIndex := firstHyperZagrebIndex_pos_of_nonempty G hne
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hF hHM))]
  have h1 := sombor_sq_le_mixed_mul_dso G
  have h2 := mixed_sum_sq_le_hyperZagreb_mul_forgotten G
  have hmixed_le : G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm ≤
      Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
    Real.le_sqrt_of_sq_le (by linarith [mul_comm G.firstHyperZagrebIndex G.forgottenIndex])
  calc G.somborIndex ^ 2
      ≤ G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm * diminishedSomborIndex G := h1
    _ ≤ Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) * diminishedSomborIndex G :=
        mul_le_mul_of_nonneg_right hmixed_le (diminishedSomborIndex_nonneg G)
    _ = diminishedSomborIndex G * Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
        mul_comm _ _

/-- **Theorem `\ref{strong}` (equality characterization)**: Equality holds in
`sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_le` if and only if `G` is regular or
bipartite `(G.maxDegree, G.minDegree)`-biregular. -/
theorem sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_eq_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex ^ 2 / Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) =
      diminishedSomborIndex G ↔
      G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  obtain ⟨e, he⟩ := hne
  have hne_pos : (0 : ℝ) < #G.edgeFinset := card_edgeFinset_pos_real ⟨e, he⟩
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G ⟨e, he⟩
  have hHM : 0 < G.firstHyperZagrebIndex := firstHyperZagrebIndex_pos_of_nonempty G ⟨e, he⟩
  have hdso : 0 < diminishedSomborIndex G := diminishedSomborIndex_pos G ⟨e, he⟩
  have hden : 0 < Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
    Real.sqrt_pos.mpr (mul_pos hF hHM)
  rw [div_eq_iff hden.ne', mul_comm (diminishedSomborIndex G),
    ← isRegular_or_bipartite_biregular_iff_edge_deg_const (G := G) hconn ⟨e, he⟩]
  constructor
  · intro heq
    have h1 := sombor_sq_le_mixed_mul_dso G
    have h2 := mixed_sum_sq_le_hyperZagreb_mul_forgotten G
    have hmixed_le : G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm ≤
        Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
      Real.le_sqrt_of_sq_le (by linarith [mul_comm G.firstHyperZagrebIndex G.forgottenIndex])
    have hmixed_eq : G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm =
        Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
      mul_right_cancel₀ hdso.ne'
        (le_antisymm (mul_le_mul_of_nonneg_right hmixed_le hdso.le) (by linarith))
    have h1_eq : G.somborIndex ^ 2 =
        G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm * diminishedSomborIndex G := by
      rw [hmixed_eq]; linarith
    have h2_eq : G.edgeDegreeSum mixedSomborWeight mixedSomborWeight_comm ^ 2 =
        G.firstHyperZagrebIndex * G.forgottenIndex := by
      rw [hmixed_eq, Real.sq_sqrt (mul_nonneg hF.le hHM.le), mul_comm]
    have hcs1_eq : ∀ u₁ v₁, G.Adj u₁ v₁ → ∀ u₂ v₂, G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) + (G.degree v₁ : ℝ) = (G.degree u₂ : ℝ) + (G.degree v₂ : ℝ) := by
      rw [engel_sombor_factorization, ← engel_lhs_sq_sum, ← engel_rhs_sq_sum,
        sum_mul_sq_eq_sq_mul_sq_iff] at h1_eq
      intro u₁ v₁ hadj₁ u₂ v₂ hadj₂
      obtain ⟨hu₁, hv₁, _, _⟩ := adj_degree_sum_bounds (G := G) hadj₁
      obtain ⟨hu₂, hv₂, _, _⟩ := adj_degree_sum_bounds (G := G) hadj₂
      have hp := h1_eq s(u₁, v₁) (G.mem_edgeFinset.mpr hadj₁)
        s(u₂, v₂) (G.mem_edgeFinset.mpr hadj₂)
      simp only [Sym2.lift_mk, mixedSomborWeight, somborEdgeWeight,
        diminishedSomborWeight_def] at hp
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hp
      simp only [mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ)) *
          Real.sqrt ((G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2)),
        Real.sq_sqrt (by positivity : 0 ≤ ((G.degree u₂ : ℝ) + (G.degree v₂ : ℝ)) *
          Real.sqrt ((G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2)),
        Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt ((G.degree u₁ : ℝ) ^ 2 +
          (G.degree v₁ : ℝ) ^ 2) / ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ))),
        Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt ((G.degree u₂ : ℝ) ^ 2 +
          (G.degree v₂ : ℝ) ^ 2) / ((G.degree u₂ : ℝ) + (G.degree v₂ : ℝ)))] at hsq
      field_simp [(by linarith : (G.degree u₁ : ℝ) + (G.degree v₁ : ℝ) ≠ 0),
        (by linarith : (G.degree u₂ : ℝ) + (G.degree v₂ : ℝ) ≠ 0)] at hsq
      nlinarith
    have hcs2_eq : ∀ u₁ v₁, G.Adj u₁ v₁ → ∀ u₂ v₂, G.Adj u₂ v₂ →
        (G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2 =
          (G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2 := by
      rw [mixed_sum_eq_dot, firstHyperZagreb_eq_sum_sq, forgotten_eq_sum_somborEdgeWeight_sq,
        sum_mul_sq_eq_sq_mul_sq_iff] at h2_eq
      intro u₁ v₁ hadj₁ u₂ v₂ hadj₂
      obtain ⟨hu₁, hv₁, _, _⟩ := adj_degree_sum_bounds (G := G) hadj₁
      obtain ⟨hu₂, hv₂, _, _⟩ := adj_degree_sum_bounds (G := G) hadj₂
      have hp := h2_eq s(u₁, v₁) (G.mem_edgeFinset.mpr hadj₁)
        s(u₂, v₂) (G.mem_edgeFinset.mpr hadj₂)
      simp only [Sym2.lift_mk, somborEdgeWeight] at hp
      have hmul_eq : ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ)) *
          Real.sqrt ((G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2) =
          ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ)) *
          Real.sqrt ((G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2) := by
        calc ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ)) *
              Real.sqrt ((G.degree u₂ : ℝ) ^ 2 + (G.degree v₂ : ℝ) ^ 2)
            = ((G.degree u₂ : ℝ) + (G.degree v₂ : ℝ)) *
                Real.sqrt ((G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2) := hp
          _ = ((G.degree u₁ : ℝ) + (G.degree v₁ : ℝ)) *
                Real.sqrt ((G.degree u₁ : ℝ) ^ 2 + (G.degree v₁ : ℝ) ^ 2) := by
              rw [hcs1_eq u₁ v₁ hadj₁ u₂ v₂ hadj₂]
      have hr_eq := mul_left_cancel₀
        (by linarith : (G.degree u₁ : ℝ) + (G.degree v₁ : ℝ) ≠ 0) hmul_eq
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hr_eq
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eq_comm] at hsq
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
      exact ⟨(G.degree u₀ : ℝ) + (G.degree v₀ : ℝ),
        (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2, fun u v hadj ↦
          ⟨hcs1_eq u v hadj u₀ v₀ hadj₀, hcs2_eq u v hadj u₀ v₀ hadj₀⟩⟩
  · rintro ⟨c₁, c₂, hc⟩
    have ⟨hc₁, hc₂⟩ : 0 < c₁ ∧ 0 < c₂ := by
      induction e using Sym2.ind with
      | _ u₀ v₀ =>
        obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) (G.mem_edgeFinset.mp he)
        exact ⟨by linarith [(hc u₀ v₀ (G.mem_edgeFinset.mp he)).1],
          by nlinarith [(hc u₀ v₀ (G.mem_edgeFinset.mp he)).2]⟩
    have hSO : G.somborIndex = (#G.edgeFinset : ℝ) * Real.sqrt c₂ := by
      rw [somborIndex_def, ← G.edgeDegreeSum_const]
      exact G.edgeDegreeSum_congr _ _ fun u v huv ↦ by rw [(hc u v huv).2]
    have hF_eq : G.forgottenIndex = (#G.edgeFinset : ℝ) * c₂ := by
      rw [forgottenIndex_def, ← G.edgeDegreeSum_const]
      exact G.edgeDegreeSum_congr _ _ fun u v huv ↦ (hc u v huv).2
    have hHM_eq : G.firstHyperZagrebIndex = (#G.edgeFinset : ℝ) * c₁ ^ 2 := by
      rw [firstHyperZagrebIndex_def, ← G.edgeDegreeSum_const]
      exact G.edgeDegreeSum_congr _ _ fun u v huv ↦ by rw [(hc u v huv).1]
    have hDSO_eq : diminishedSomborIndex G = (#G.edgeFinset : ℝ) * (Real.sqrt c₂ / c₁) := by
      rw [diminishedSomborIndex_def, ← G.edgeDegreeSum_const]
      refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
      rw [diminishedSomborWeight_def, (hc u v huv).1, (hc u v huv).2]
    rw [hSO, hF_eq, hHM_eq, hDSO_eq]
    have hid : (#G.edgeFinset : ℝ) * c₂ * ((#G.edgeFinset : ℝ) * c₁ ^ 2) =
        ((#G.edgeFinset : ℝ) * c₁ * Real.sqrt c₂) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc₂.le]; ring
    rw [hid, Real.sqrt_sq (by positivity), mul_pow, Real.sq_sqrt hc₂.le]
    field_simp [hne_pos.ne', hc₁.ne']
    rw [Real.sq_sqrt hc₂.le]

private lemma sqrt_forgotten_mul_hyperZagreb_le_sqrt_two_mul_forgotten
    (hne : G.edgeFinset.Nonempty) :
    Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) ≤ Real.sqrt 2 * G.forgottenIndex := by
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM_le : G.firstHyperZagrebIndex ≤ 2 * G.forgottenIndex := by
    rw [firstHyperZagrebIndex_def, forgottenIndex_def, ← G.edgeDegreeSum_mul_left]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ by
      nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]
  calc Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex)
      ≤ Real.sqrt (2 * G.forgottenIndex ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt 2 * G.forgottenIndex := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hF.le]

/-- **Corollary `\ref{weak}`**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $DSO(G) \ge \frac{SO(G)^2}{\sqrt{2}\,F(G)}$. -/
theorem sombor_sq_div_sqrt_two_mul_forgotten_le (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex) ≤ diminishedSomborIndex G := by
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM : 0 < G.firstHyperZagrebIndex := firstHyperZagrebIndex_pos_of_nonempty G hne
  calc G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex)
      ≤ G.somborIndex ^ 2 / Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (mul_pos hF hHM))
          (sqrt_forgotten_mul_hyperZagreb_le_sqrt_two_mul_forgotten G hne)
    _ ≤ diminishedSomborIndex G := sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_le G hconn hne

/-- **Corollary `\ref{weak}` (equality characterization)**: Equality holds in
`sombor_sq_div_sqrt_two_mul_forgotten_le` if and only if `G` is regular. -/
theorem sombor_sq_div_sqrt_two_mul_forgotten_eq_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex) = diminishedSomborIndex G ↔
      G.IsRegular := by
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM : 0 < G.firstHyperZagrebIndex := firstHyperZagrebIndex_pos_of_nonempty G hne
  have hSO : 0 < G.somborIndex := somborIndex_pos_of_nonempty G hne
  constructor
  · intro heq
    have hstep1 := div_le_div_of_nonneg_left (sq_nonneg G.somborIndex)
      (Real.sqrt_pos.mpr (mul_pos hF hHM))
      (sqrt_forgotten_mul_hyperZagreb_le_sqrt_two_mul_forgotten G hne)
    have hstep2 := sombor_sq_div_sqrt_forgotten_mul_hyperZagreb_le G hconn hne
    have hdiv_eq : G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex) =
        G.somborIndex ^ 2 / Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
      le_antisymm hstep1 (by linarith)
    have hden_eq : Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) =
        Real.sqrt 2 * G.forgottenIndex := by
      rw [div_eq_div_iff (by positivity) (by positivity)] at hdiv_eq
      exact mul_left_cancel₀ (sq_pos_of_pos hSO).ne' hdiv_eq
    have hHM_eq : G.firstHyperZagrebIndex = 2 * G.forgottenIndex := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hden_eq
      rw [Real.sq_sqrt (mul_nonneg hF.le hHM.le), mul_pow, sqrt_two_sq] at hsq
      exact mul_left_cancel₀ hF.ne' (by linarith)
    rw [firstHyperZagrebIndex_def, forgottenIndex_def, ← G.edgeDegreeSum_mul_left] at hHM_eq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v _ ↦ by
      nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]).mp hHM_eq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    intro u v huv
    have hp := hpoint u v huv
    have hsq0 : ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 := by linarith
    exact Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro ⟨d, hd⟩
    have hd_pos := isRegularOfDegree_pos_of_nonempty hne hd
    rw [diminishedSomborIndex_of_isRegularOfDegree G hd_pos hd,
      somborIndex_of_isRegularOfDegree G hd, forgottenIndex_of_isRegularOfDegree G hd]
    field_simp [(card_edgeFinset_pos_real hne).ne',
      (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0), sqrt_two_ne_zero]
    linarith [sqrt_two_sq]

private lemma forgotten_div_sqrt_two_maxDegree_pointwise (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
  have hsqrt_le := adj_degree_sqrt_sq_add_sq_le (G := G) u v
  rw [div_le_iff₀ (by positivity)]
  calc (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2
      = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
          (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)

/-- **Remark `\ref{remn}`**: On a connected finite simple graph with `G.edgeFinset.Nonempty`,
$\frac{SO(G)}{2\Delta} \le \frac{SO(G)^2}{\sqrt{2}\,F(G)}$. -/
theorem sombor_div_two_maxDegree_le_sombor_sq_div_sqrt_two_mul_forgotten (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex / (2 * (G.maxDegree : ℝ)) ≤
      G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex) := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hSO : 0 < G.somborIndex := somborIndex_pos_of_nonempty G hne
  have hSO_ge : G.forgottenIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) ≤ G.somborIndex := by
    rw [div_eq_inv_mul, forgottenIndex_def, ← G.edgeDegreeSum_mul_left, somborIndex_def]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
    rw [← div_eq_inv_mul]; exact forgotten_div_sqrt_two_maxDegree_pointwise G hconn hne huv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : G.forgottenIndex ≤ G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
    (div_le_iff₀ (by positivity)).mp hSO_ge
  calc G.somborIndex * (Real.sqrt 2 * G.forgottenIndex)
      ≤ G.somborIndex * (Real.sqrt 2 * (G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul sqrt_two_pos.le) hSO.le
    _ = G.somborIndex ^ 2 * (Real.sqrt 2 ^ 2 * (G.maxDegree : ℝ)) := by ring
    _ = G.somborIndex ^ 2 * (2 * (G.maxDegree : ℝ)) := by rw [sqrt_two_sq]

/-- **Remark `\ref{remn}` (equality characterization)**: Equality holds in
`sombor_div_two_maxDegree_le_sombor_sq_div_sqrt_two_mul_forgotten` if and only if `G` is regular. -/
theorem sombor_div_two_maxDegree_eq_sombor_sq_div_sqrt_two_mul_forgotten_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    G.somborIndex / (2 * (G.maxDegree : ℝ)) =
      G.somborIndex ^ 2 / (Real.sqrt 2 * G.forgottenIndex) ↔ G.IsRegular := by
  have hΔ : 0 < (G.maxDegree : ℝ) := maxDegree_pos_real hconn hne
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hSO : 0 < G.somborIndex := somborIndex_pos_of_nonempty G hne
  constructor
  · intro heq
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    have hF_eq : G.forgottenIndex = G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)) := by
      have h1 : G.somborIndex * (Real.sqrt 2 * G.forgottenIndex) =
          G.somborIndex * (Real.sqrt 2 * (G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)))) := by
        calc G.somborIndex * (Real.sqrt 2 * G.forgottenIndex)
            = G.somborIndex ^ 2 * (2 * (G.maxDegree : ℝ)) := heq
          _ = G.somborIndex ^ 2 * (Real.sqrt 2 ^ 2 * (G.maxDegree : ℝ)) := by rw [sqrt_two_sq]
          _ = G.somborIndex * (Real.sqrt 2 * (G.somborIndex * (Real.sqrt 2 * (G.maxDegree : ℝ)))) :=
              by ring
      exact mul_left_cancel₀ sqrt_two_ne_zero (mul_left_cancel₀ hSO.ne' h1)
    have hdiv_eq : G.forgottenIndex / (Real.sqrt 2 * (G.maxDegree : ℝ)) = G.somborIndex :=
      (div_eq_iff (by positivity)).mpr hF_eq
    rw [div_eq_inv_mul, forgottenIndex_def, ← G.edgeDegreeSum_mul_left, somborIndex_def] at hdiv_eq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v huv ↦ by
      rw [← div_eq_inv_mul]
      exact forgotten_div_sqrt_two_maxDegree_pointwise G hconn hne huv).mp hdiv_eq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    intro u v huv
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
    have hp := hpoint u v huv
    rw [← div_eq_inv_mul, div_eq_iff (by positivity)] at hp
    have hr_pos : 0 < Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by positivity
    have hr_eq : Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) =
        Real.sqrt 2 * (G.maxDegree : ℝ) := by
      apply mul_left_cancel₀ hr_pos.ne'
      calc Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
            Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2)
          = (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := Real.mul_self_sqrt (by positivity)
        _ = Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) *
              (Real.sqrt 2 * (G.maxDegree : ℝ)) := hp
    have hsq_eq : (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = 2 * (G.maxDegree : ℝ) ^ 2 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hr_eq
      rwa [Real.sq_sqrt (by positivity), mul_pow, sqrt_two_sq] at hsq
    have := degree_le_maxDegree_real (G := G) u; have := degree_le_maxDegree_real (G := G) v
    exact Nat.cast_injective (by nlinarith : (G.degree u : ℝ) = (G.degree v : ℝ))
  · rintro ⟨d, hd⟩
    have hd_pos := isRegularOfDegree_pos_of_nonempty hne hd
    have := nonempty_of_edgeFinset_nonempty hne
    rw [hd.maxDegree_eq, somborIndex_of_isRegularOfDegree G hd,
      forgottenIndex_of_isRegularOfDegree G hd]
    field_simp [(card_edgeFinset_pos_real hne).ne',
      (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0), sqrt_two_ne_zero]

private lemma dso_weight_le_sombor_div_two_minDegree_pointwise (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) {u v : V} (huv : G.Adj u v) :
    diminishedSomborWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      (2 * (G.minDegree : ℝ))⁻¹ * somborEdgeWeight (G.degree u) (G.degree v) := by
  have _ := minDegree_pos_real hconn hne
  obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
  rw [diminishedSomborWeight_def, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hmin

/-- **Proposition `\ref{DSO-SO-upper}`**: On a connected finite simple graph with
`G.edgeFinset.Nonempty`, $DSO(G) \le \frac{SO(G)}{2\delta}$. -/
theorem diminishedSomborIndex_le_sombor_div_two_minDegree (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G ≤ G.somborIndex / (2 * (G.minDegree : ℝ)) := by
  rw [diminishedSomborIndex_def, div_eq_inv_mul, somborIndex_def, ← G.edgeDegreeSum_mul_left]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _
    fun _ _ h ↦ dso_weight_le_sombor_div_two_minDegree_pointwise G hconn hne h

/-- **Proposition `\ref{DSO-SO-upper}` (equality characterization)**: Equality holds in
`diminishedSomborIndex_le_sombor_div_two_minDegree` if and only if `G` is regular. -/
theorem diminishedSomborIndex_eq_sombor_div_two_minDegree_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    diminishedSomborIndex G = G.somborIndex / (2 * (G.minDegree : ℝ)) ↔ G.IsRegular := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  constructor
  · intro heq
    rw [diminishedSomborIndex_def, div_eq_inv_mul, somborIndex_def,
      ← G.edgeDegreeSum_mul_left] at heq
    have hpoint := (edgeDegreeSum_eq_edgeDegreeSum_iff _ _
      fun _ _ h ↦ dso_weight_le_sombor_div_two_minDegree_pointwise G hconn hne h).mp heq
    rw [isRegular_iff_forall_adj_degree_eq hconn hne]
    intro u v huv
    obtain ⟨hu, hv, hmin, _⟩ := adj_degree_sum_bounds (G := G) huv
    have hp := hpoint u v huv
    rw [diminishedSomborWeight_def, ← div_eq_inv_mul] at hp
    have hr_pos : 0 < Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) := by positivity
    rw [div_eq_div_iff (by positivity) (by positivity)] at hp
    have hsum : (G.degree u : ℝ) + (G.degree v : ℝ) = 2 * (G.minDegree : ℝ) :=
      mul_left_cancel₀ hr_pos.ne' (by linarith)
    have := minDegree_le_degree_real (G := G) u; have := minDegree_le_degree_real (G := G) v
    exact Nat.cast_injective (by linarith : (G.degree u : ℝ) = (G.degree v : ℝ))
  · rintro ⟨d, hd⟩
    have hd_pos := isRegularOfDegree_pos_of_nonempty hne hd
    have := nonempty_of_edgeFinset_nonempty hne
    rw [diminishedSomborIndex_of_isRegularOfDegree G hd_pos hd, hd.minDegree_eq,
      somborIndex_of_isRegularOfDegree G hd]
    field_simp [(Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0), sqrt_two_ne_zero]
    linarith [sqrt_two_sq]

/-- **Remark `\ref{rem:SO-F-HM-chain}` (first link)**: On a connected finite simple graph
with `G.edgeFinset.Nonempty`, $\frac{SO(G)}{2\delta} \le \frac{\sqrt{m\,F(G)}}{2\delta}$. -/
theorem sombor_div_two_minDegree_le_sqrt_card_mul_forgotten_div (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex / (2 * (G.minDegree : ℝ)) ≤
      Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) / (2 * (G.minDegree : ℝ)) := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  refine div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (by positivity)
  have hcs := edgeDegreeSum_sq_le (G := G) somborEdgeWeight somborEdgeWeight_comm
  have hF_eq : G.edgeDegreeSum (fun x y ↦ somborEdgeWeight x y ^ 2)
      (fun x y ↦ by rw [somborEdgeWeight_comm]) = G.forgottenIndex := by
    rw [forgottenIndex_def]
    exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ Real.sq_sqrt (by positivity)
  rwa [← somborIndex_eq_somborEdgeWeight, hF_eq] at hcs

/-- **Remark `\ref{rem:SO-F-HM-chain}` (first-link equality)**: Equality holds in
`sombor_div_two_minDegree_le_sqrt_card_mul_forgotten_div` if and only if `G` is regular or
bipartite `(G.maxDegree, G.minDegree)`-biregular. -/
theorem sombor_div_two_minDegree_eq_sqrt_card_mul_forgotten_div_iff (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    G.somborIndex / (2 * (G.minDegree : ℝ)) =
      Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) / (2 * (G.minDegree : ℝ)) ↔
      G.IsRegular ∨ (G.IsBipartite ∧ G.IsBiregularOfDegrees G.maxDegree G.minDegree) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hden_ne : 2 * (G.minDegree : ℝ) ≠ 0 := by positivity
  have hiff : G.somborIndex * (2 * (G.minDegree : ℝ)) =
      Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) * (2 * (G.minDegree : ℝ)) ↔
      G.somborIndex ^ 2 = (#G.edgeFinset : ℝ) * G.forgottenIndex := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [← Real.sqrt_sq G.somborIndex_nonneg, h]⟩
    rw [mul_right_cancel₀ hden_ne h, Real.sq_sqrt (mul_nonneg hm.le hF.le)]
  have hF_eq : G.edgeDegreeSum (fun x y ↦ somborEdgeWeight x y ^ 2)
      (fun x y ↦ by rw [somborEdgeWeight_comm]) = G.forgottenIndex := by
    rw [forgottenIndex_def]
    exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ Real.sq_sqrt (by positivity)
  rw [hiff, somborIndex_eq_somborEdgeWeight, ← hF_eq, edgeDegreeSum_sq_eq_iff]
  constructor
  · intro hall
    obtain ⟨e, he⟩ := hne
    have hne' : G.edgeFinset.Nonempty := ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
      refine isRegular_or_bipartite_biregular_of_edge_sq_add_sq_const hconn hne'
        (c₂ := (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2) fun u v hadj ↦ ?_
      have hr := hall u v hadj u₀ v₀ hadj₀
      unfold somborEdgeWeight at hr
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hr
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  · intro h
    obtain ⟨c₁, c₂, hc⟩ :=
      (isRegular_or_bipartite_biregular_iff_edge_deg_const (G := G) hconn hne).mpr h
    intro u₁ v₁ hadj₁ u₂ v₂ hadj₂
    unfold somborEdgeWeight; rw [(hc u₁ v₁ hadj₁).2, (hc u₂ v₂ hadj₂).2]

/-- **Remark `\ref{rem:SO-F-HM-chain}` (second link)**: On a connected finite simple graph
with `G.edgeFinset.Nonempty`,
$\frac{\sqrt{m\,F(G)}}{2\delta} \le \frac{\sqrt{F(G)\,HM(G)}}{4\delta}$. -/
theorem sqrt_card_mul_forgotten_div_le_sqrt_forgotten_mul_hyperZagreb_div (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) / (2 * (G.minDegree : ℝ)) ≤
      Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) / (4 * (G.minDegree : ℝ)) := by
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM_ge : 4 * (#G.edgeFinset : ℝ) ≤ G.firstHyperZagrebIndex := by
    rw [firstHyperZagrebIndex_def, mul_comm, ← G.edgeDegreeSum_const]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv; nlinarith
  have hnum : 2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) ≤
      Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) := by
    calc 2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)
        = Real.sqrt 4 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * ((#G.edgeFinset : ℝ) * G.forgottenIndex)) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
          Real.sqrt_le_sqrt (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- **Remark `\ref{rem:SO-F-HM-chain}` (second-link equality)**: Equality holds in
`sqrt_card_mul_forgotten_div_le_sqrt_forgotten_mul_hyperZagreb_div` if and only if
`G` is isomorphic to $K_2$ (`completeGraph (Fin 2)`). -/
theorem sqrt_card_mul_forgotten_div_eq_sqrt_forgotten_mul_hyperZagreb_div_iff
    (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) / (2 * (G.minDegree : ℝ)) =
      Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) / (4 * (G.minDegree : ℝ)) ↔
      Nonempty (G ≃g completeGraph (Fin 2)) := by
  have hm : 0 < (#G.edgeFinset : ℝ) := card_edgeFinset_pos_real hne
  have hδ : 0 < (G.minDegree : ℝ) := minDegree_pos_real hconn hne
  have hF : 0 < G.forgottenIndex := forgottenIndex_pos_of_nonempty G hne
  have hHM : 0 < G.firstHyperZagrebIndex := firstHyperZagrebIndex_pos_of_nonempty G hne
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hiff : Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) * (4 * (G.minDegree : ℝ)) =
      Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) * (2 * (G.minDegree : ℝ)) ↔
      G.firstHyperZagrebIndex = 4 * (#G.edgeFinset : ℝ) := by
    constructor
    · intro h
      have h2 : 2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) =
          Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) :=
        mul_right_cancel₀ (by positivity : 2 * (G.minDegree : ℝ) ≠ 0) (by linarith)
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le hF.le),
        Real.sq_sqrt (mul_nonneg hF.le hHM.le)] at hsq
      exact mul_left_cancel₀ hF.ne' (by linarith)
    · intro h
      have h2 : 2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) =
          Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) := by
        calc 2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)
            = Real.sqrt 4 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (4 * ((#G.edgeFinset : ℝ) * G.forgottenIndex)) :=
              (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) := by rw [h]; ring_nf
      linarith [show (2 * Real.sqrt ((#G.edgeFinset : ℝ) * G.forgottenIndex)) *
          (2 * (G.minDegree : ℝ)) =
        Real.sqrt (G.forgottenIndex * G.firstHyperZagrebIndex) * (2 * (G.minDegree : ℝ)) by
        rw [h2]]
  rw [hiff, ← forall_adj_degree_eq_one_iff_iso_K2 hconn hne, firstHyperZagrebIndex_def,
    mul_comm (4 : ℝ), ← G.edgeDegreeSum_const, eq_comm]
  rw [edgeDegreeSum_eq_edgeDegreeSum_iff _ _ fun u v huv ↦ by
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
    have h2 : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
    nlinarith]
  constructor
  · intro hall u v huv
    obtain ⟨hu, hv, _, _⟩ := adj_degree_sum_bounds (G := G) huv
    have hp := hall u v huv
    have hsum : (G.degree u : ℝ) + (G.degree v : ℝ) = 2 := by nlinarith
    have hu1 : (G.degree u : ℝ) = ((1 : ℕ) : ℝ) := by simp only [Nat.cast_one]; linarith
    have hv1 : (G.degree v : ℝ) = ((1 : ℕ) : ℝ) := by simp only [Nat.cast_one]; linarith
    exact ⟨Nat.cast_injective hu1, Nat.cast_injective hv1⟩
  · intro hall u v huv
    obtain ⟨hu, hv⟩ := hall u v huv; simp [hu, hv]; norm_num

end SomborRelations

end Papers.arxiv_2607_20562
