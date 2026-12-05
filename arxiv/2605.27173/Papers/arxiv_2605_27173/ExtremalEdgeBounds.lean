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

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.GraphFactor.FactorCriticality
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Clique-Join Graphs, Edge Comparisons, and Non-$k$-Factor-Criticality

This module formalizes the extremal clique-join families and combinatorial edge-count lemmas of
Zhong and Lu (`arXiv:2605.27173`, Section 2):

- `joinCliqueWithTriangle`: the join $K_s \vee (K_a \cup K_3 \cup b K_p)$ realized via
  `SimpleGraph.joinCliqueUnion`.
- `extremalCriticalGraph`: the exceptional graph
  $K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)$ of Theorems 1.3 and
  1.4 (Figure 1).
- `extremalConnectedCriticalGraph` and `extremalFanLinGraph`: the benchmark extremal graphs
  $K_k \vee (K_{n - k - 3} \cup K_3)$ and
  $K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1)$.
- Lemma 2.6 (`card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff`): sharp extremal edge bound and
  equality characterization for $K_s \vee (K_{n_1} \cup \cdots \cup K_{n_t})$ with $n_2 \ge 3$ and
  $n_i \ge p$.
- Lemma 2.7 (`card_edgeFinset_kPlusOne_lt_extremalCriticalGraph`): edge-count comparison between
  $K_{k+1} \vee (K_{n-\delta-4} \cup K_3 \cup K_{\delta-k})$ and `extremalCriticalGraph n δ k`.
- Lemma 2.8 (`not_isKFactorCritical_extremalCriticalGraph`), together with $(k+1)$-connectivity,
  minimum degree $\delta$, and fractional $k$-factor-criticality of `extremalCriticalGraph n δ k`.

## Main declarations

- `joinCliqueWithTriangle`, `extremalCriticalGraph`, `extremalConnectedCriticalGraph`,
  `extremalFanLinGraph`.
- `card_joinCliqueWithTriangle_verts`, `card_edgeFinset_joinCliqueWithTriangle`,
  `card_edgeFinset_extremalCriticalGraph`, `minDegree_extremalCriticalGraph`,
  `isVertexConnected_extremalCriticalGraph`.
- `card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff` (Lemma 2.6).
- `card_edgeFinset_kPlusOne_lt_extremalCriticalGraph` (Lemma 2.7).
- `not_isKFactorCritical_extremalCriticalGraph` (Lemma 2.8) and
  `isFractionalKFactorCritical_extremalCriticalGraph`.

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Figure 1: `extremalCriticalGraph`.
- `\label{le:2.6.}`: `card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle`,
  `card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff`.
- `\label{le:2.7.}`: `card_edgeFinset_kPlusOne_lt_extremalCriticalGraph`.
- `\label{le:2.8.}`: `not_isKFactorCritical_extremalCriticalGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Extremal Clique-Join Graphs -/

section ExtremalDefinitions

/-- Component-size profile `(a, 3, p, ..., p)` on `Fin (b + 2)` representing
$K_a \cup K_3 \cup b K_p$. -/
def triangleProfile (a b p : ℕ) : Fin (b + 2) → ℕ :=
  Fin.cases a (Fin.cases 3 (fun _ : Fin b ↦ p))

@[simp]
theorem triangleProfile_zero (a b p : ℕ) : triangleProfile a b p 0 = a := rfl

@[simp]
theorem triangleProfile_one (a b p : ℕ) : triangleProfile a b p 1 = 3 := rfl

@[simp]
theorem triangleProfile_succ_succ (a b p : ℕ) (j : Fin b) :
    triangleProfile a b p j.succ.succ = p := rfl

/-- The clique-join graph $K_s \vee (K_a \cup K_3 \cup b K_p)$ realized via
`SimpleGraph.joinCliqueUnion`. -/
abbrev joinCliqueWithTriangle (s a b p : ℕ) :
    SimpleGraph (Fin s ⊕ Σ i : Fin (b + 2), Fin (triangleProfile a b p i)) :=
  joinCliqueUnion s (triangleProfile a b p)

/-- Definitional unfolding of `joinCliqueWithTriangle`. -/
theorem joinCliqueWithTriangle_def (s a b p : ℕ) :
    joinCliqueWithTriangle s a b p = joinCliqueUnion s (triangleProfile a b p) := rfl

/-- The exceptional graph $K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k)K_1)$
from Theorems 1.3 and 1.4 (Figure 1). -/
abbrev extremalCriticalGraph (n δ k : ℕ) :=
  joinCliqueWithTriangle δ (n + k - 2 * δ - 3) (δ - k) 1

/-- Definitional unfolding of `extremalCriticalGraph`. -/
theorem extremalCriticalGraph_def (n δ k : ℕ) :
    extremalCriticalGraph n δ k =
      joinCliqueWithTriangle δ (n + k - 2 * δ - 3) (δ - k) 1 := rfl

/-- The exceptional graph $K_k \vee (K_{n - k - 3} \cup K_3)$ from Theorem 1.2. -/
abbrev extremalConnectedCriticalGraph (n k : ℕ) :=
  joinCliqueWithTriangle k (n - k - 3) 0 1

/-- Definitional unfolding of `extremalConnectedCriticalGraph`. -/
theorem extremalConnectedCriticalGraph_def (n k : ℕ) :
    extremalConnectedCriticalGraph n k =
      joinCliqueWithTriangle k (n - k - 3) 0 1 := rfl

/-- The exceptional graph $K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1)K_1)$
from Theorem 1.5. -/
abbrev extremalFanLinGraph (n δ k : ℕ) :=
  extremalJoinClique δ (n + k - 2 * δ - 1) (δ - k + 1) 1

/-- Definitional unfolding of `extremalFanLinGraph`. -/
theorem extremalFanLinGraph_def (n δ k : ℕ) :
    extremalFanLinGraph n δ k =
      extremalJoinClique δ (n + k - 2 * δ - 1) (δ - k + 1) 1 := rfl

/-- Sum of component sizes in `triangleProfile a b p`. -/
theorem sum_triangleProfile (a b p : ℕ) :
    ∑ i : Fin (b + 2), triangleProfile a b p i = a + 3 + b * p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [triangleProfile_zero, Fin.succ_zero_eq_one, triangleProfile_one,
    triangleProfile_succ_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Vertex count of `joinCliqueWithTriangle s a b p`. -/
theorem card_joinCliqueWithTriangle_verts (s a b p : ℕ) :
    Fintype.card (Fin s ⊕ Σ i : Fin (b + 2), Fin (triangleProfile a b p i)) =
      s + a + 3 + b * p := by
  rw [Fintype.card_sum, Fintype.card_fin, card_cliqueUnion_verts, sum_triangleProfile]
  omega

/-- Vertex count of `extremalCriticalGraph n δ k` when `δ ≥ k` and `n ≥ 2 * δ - k + 3`. -/
theorem card_extremalCriticalGraph_verts {n δ k : ℕ} (hδ : k ≤ δ) (hn : 2 * δ + 3 ≤ n + k) :
    Fintype.card (Fin δ ⊕ Σ i : Fin (δ - k + 2),
      Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)) = n := by
  rw [card_joinCliqueWithTriangle_verts, mul_one]
  omega

/-- Edge count of `joinCliqueWithTriangle s a b p`. -/
theorem card_edgeFinset_joinCliqueWithTriangle (s a b p : ℕ) :
    (joinCliqueWithTriangle s a b p).edgeFinset.card =
      s.choose 2 + s * (a + 3 + b * p) + a.choose 2 + 3 + b * p.choose 2 := by
  rw [card_edgeFinset_joinCliqueUnion, sum_triangleProfile,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [triangleProfile_zero, Fin.succ_zero_eq_one, triangleProfile_one,
    triangleProfile_succ_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [h3]
  ring

private lemma choose_two_add_nat (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  have h : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
    intro x
    cases x with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right]
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
      simp only [Nat.add_sub_cancel] at hr ⊢
      omega
  rcases a with _ | a
  · simp
  · rcases b with _ | b
    · simp
    · have ha : 2 * (a + 1).choose 2 = (a + 1) * a := by
        simpa [Nat.add_sub_cancel] using h (a + 1)
      have hb : 2 * (b + 1).choose 2 = (b + 1) * b := by
        simpa [Nat.add_sub_cancel] using h (b + 1)
      have hab' : 2 * (a + 1 + (b + 1)).choose 2 = (a + b + 2) * (a + b + 1) := by
        rw [show a + 1 + (b + 1) = a + b + 2 by omega]
        simpa [Nat.add_sub_cancel] using h (a + b + 2)
      zify at ha hb hab' ⊢
      linarith

/-- Edge count of `extremalCriticalGraph n δ k` matching equation `(4)` of Section 3. -/
theorem card_edgeFinset_extremalCriticalGraph {n δ k : ℕ} (hδ : k ≤ δ) (hn : 2 * δ + 3 ≤ n + k) :
    (extremalCriticalGraph n δ k).edgeFinset.card =
      (n + k - δ - 3).choose 2 + δ * (δ - k) + 3 * δ + 3 := by
  dsimp only [extremalCriticalGraph]
  rw [card_edgeFinset_joinCliqueWithTriangle]
  have h1 : (1 : ℕ).choose 2 = 0 := by decide
  rw [h1, mul_one, mul_zero, add_zero]
  have hsplit : n + k - δ - 3 = δ + (n + k - 2 * δ - 3) := by omega
  rw [hsplit, choose_two_add_nat]
  have hrem : n + k - 2 * δ - 3 + 3 + (δ - k) = (n + k - 2 * δ - 3) + (3 + (δ - k)) := by omega
  rw [hrem, Nat.mul_add]
  ring

/-- Connectedness of `joinCliqueWithTriangle s a b p` when `s ≥ 1`. -/
theorem connected_joinCliqueWithTriangle {s : ℕ} (hs : 1 ≤ s) (a b p : ℕ) :
    (joinCliqueWithTriangle s a b p).Connected :=
  connected_joinCliqueUnion hs _

/-- Minimum degree of `extremalCriticalGraph n δ k`. -/
theorem minDegree_extremalCriticalGraph {n δ k : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ)
    (hn : 2 * δ + 4 ≤ n + k) :
    (extremalCriticalGraph n δ k).minDegree = δ := by
  have : Nonempty (Fin δ ⊕ Σ i : Fin (δ - k + 2),
      Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)) :=
    ⟨.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let w : Fin δ ⊕ Σ i : Fin (δ - k + 2),
        Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i) :=
      .inr ⟨⟨2, by omega⟩, ⟨0, by simp [triangleProfile]⟩⟩
    calc
      (extremalCriticalGraph n δ k).minDegree ≤ (extremalCriticalGraph n δ k).degree w :=
        minDegree_le_degree _ w
      _ = δ := by
        dsimp only [extremalCriticalGraph]
        rw [degree_joinCliqueUnion_inr]
        simp [triangleProfile]
  · refine le_minDegree_of_forall_le_degree _ δ ?_
    rintro (u | ⟨⟨_ | _ | j, hj⟩, x⟩)
    · dsimp only [extremalCriticalGraph]
      rw [degree_joinCliqueUnion_inl, sum_triangleProfile]
      omega
    · dsimp only [extremalCriticalGraph]
      rw [degree_joinCliqueUnion_inr]
      dsimp only
      rw [show (⟨0, hj⟩ : Fin (δ - k + 2)) = 0 from rfl, triangleProfile_zero]
      omega
    · dsimp only [extremalCriticalGraph]
      rw [degree_joinCliqueUnion_inr]
      dsimp only
      rw [show (⟨1, hj⟩ : Fin (δ - k + 2)) = 1 from rfl, triangleProfile_one]
      omega
    · dsimp only [extremalCriticalGraph]
      rw [degree_joinCliqueUnion_inr]
      dsimp only
      rw [show (⟨j + 2, hj⟩ : Fin (δ - k + 2)) = (⟨j, by omega⟩ : Fin (δ - k)).succ.succ
        from rfl, triangleProfile_succ_succ]
      omega

/-- `extremalCriticalGraph n δ k` is `(k + 1)`-vertex-connected whenever `k + 1 ≤ δ`
and `n ≥ 2 * δ - k + 4`. -/
theorem isVertexConnected_extremalCriticalGraph {n δ k : ℕ} (hδ : k + 1 ≤ δ)
    (hn : 2 * δ + 4 ≤ n + k) :
    (extremalCriticalGraph n δ k).IsVertexConnected (k + 1) := by
  classical
  rw [isVertexConnected_iff]
  let V := Fin δ ⊕ Σ i : Fin (δ - k + 2), Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, card_extremalCriticalGraph_verts (by omega) (by omega)]
    norm_cast
    omega
  · intro S hS
    have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top (k + 1)))
    let SFin : Finset V := hS_fin.toFinset
    have hS_coe : (SFin : Set V) = S := hS_fin.coe_toFinset
    have hS_card : SFin.card < k + 1 := by
      have hcast : (SFin.card : ℕ∞) < (k + 1 : ℕ) := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, hS_coe]
      exact_mod_cast hcast
    have hex_left : ∃ u : Fin δ, (Sum.inl u : V) ∉ SFin := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ.image (Sum.inl : Fin δ → V)) ⊆ SFin := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact hall u
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin] at hle
      omega
    obtain ⟨u₀, hu₀⟩ := hex_left
    have hu₀S : (Sum.inl u₀ : V) ∉ S := by rwa [← hS_coe, Finset.mem_coe]
    let H := (extremalCriticalGraph n δ k).induce Sᶜ
    have hreach : ∀ x : (Sᶜ : Set V), H.Reachable ⟨.inl u₀, hu₀S⟩ x := by
      rintro ⟨v | ⟨i, y⟩, hv⟩
      · by_cases huv : u₀ = v
        · subst huv; exact Reachable.rfl
        · exact Adj.reachable (by simp [H, joinCliqueWithTriangle_def, huv])
      · exact Adj.reachable (by simp [H, joinCliqueWithTriangle_def])
    intro x y
    exact (hreach x).symm.trans (hreach y)

end ExtremalDefinitions

/-! ### Lemma 2.6: Extremal Edge Bound for Clique-Union Joins with a Triangle -/

section Lemma26

private def dropSecond {t : ℕ} (ns : Fin (t + 2) → ℕ) : Fin (t + 1) → ℕ :=
  Fin.cases (ns 0) (fun j : Fin t ↦ ns j.succ.succ)

private lemma sum_dropSecond_add_one {t : ℕ} (ns : Fin (t + 2) → ℕ) :
    (∑ j : Fin (t + 1), dropSecond ns j) + ns 1 = ∑ i : Fin (t + 2), ns i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [dropSecond, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one]
  ring

private lemma sum_choose_dropSecond_add_one {t : ℕ} (ns : Fin (t + 2) → ℕ) :
    (∑ j : Fin (t + 1), (dropSecond ns j).choose 2) + (ns 1).choose 2 =
      ∑ i : Fin (t + 2), (ns i).choose 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [dropSecond, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one]
  ring

private lemma antitone_dropSecond {t : ℕ} {ns : Fin (t + 2) → ℕ} (hanti : Antitone ns) :
    Antitone (dropSecond ns) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact le_rfl
    | succ j =>
      simp only [dropSecond, Fin.cases_zero, Fin.cases_succ]
      exact hanti (Fin.zero_le _)
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      exact absurd hab (Nat.not_le_of_gt (Fin.succ_pos i))
    | succ j =>
      simp only [dropSecond, Fin.cases_succ]
      exact hanti
        (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mp hab)))

private lemma choose_two_triangle_shift {A x : ℕ} (hx : 3 ≤ x) (hAx : x ≤ A) :
    x.choose 2 + A.choose 2 ≤ 3 + (A + x - 3).choose 2 := by
  set d := x - 3
  have hx_eq : x = 3 + d := (Nat.add_sub_of_le hx).symm
  rw [hx_eq, choose_two_add_nat 3 d]
  have hshift : A + (3 + d) - 3 = A + d := by omega
  rw [hshift, choose_two_add_nat A d]
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [h3]
  have hmul : 3 * d ≤ A * d := Nat.mul_le_mul_right d (hx.trans hAx)
  omega

private lemma choose_two_triangle_shift_lt {A x : ℕ} (hx : 3 < x) (hAx : x ≤ A) :
    x.choose 2 + A.choose 2 < 3 + (A + x - 3).choose 2 := by
  set d := x - 3
  have hd : 1 ≤ d := by omega
  have hx_eq : x = 3 + d := (Nat.add_sub_of_le (by omega)).symm
  rw [hx_eq, choose_two_add_nat 3 d]
  have hshift : A + (3 + d) - 3 = A + d := by omega
  rw [hshift, choose_two_add_nat A d]
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  rw [h3]
  have hmul : 3 * d < A * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

private lemma le_dropSecond {t p : ℕ} {ns : Fin (t + 2) → ℕ}
    (hp : ∀ i : Fin (t + 2), p ≤ ns i) (j : Fin (t + 1)) :
    p ≤ dropSecond ns j := by
  induction j using Fin.cases with
  | zero => exact hp 0
  | succ i => exact hp i.succ.succ

private lemma mul_le_sum_erase_zero_dropSecond {t p : ℕ} {ns : Fin (t + 2) → ℕ}
    (hp : ∀ i : Fin (t + 2), p ≤ ns i) :
    t * p ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j := by
  calc t * p = ∑ _ ∈ Finset.univ.erase (0 : Fin (t + 1)), p := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (t + 1)))]
    _ ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j :=
        Finset.sum_le_sum fun j _ ↦ le_dropSecond hp j

/-- **Lemma 2.6 (non-strict bound)**: for `ns : Fin (t + 2) → ℕ` with `ns 0 ≥ ns 1 ≥ 3`,
`ns i ≥ p` for all `i`, and `∑ i, ns i + s = n`,
`|E(K_s ∨ (K_{n_1} ∪ ... ∪ K_{n_{t+2}}))| ≤ |E(K_s ∨ (K_{n - s - tp - 3} ∪ K_3 ∪ t K_p))|`. -/
theorem card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle {t s n p : ℕ}
    {ns : Fin (t + 2) → ℕ} (hsum : ∑ i : Fin (t + 2), ns i + s = n)
    (h01 : ns 1 ≤ ns 0) (h1 : 3 ≤ ns 1) (hp : ∀ i : Fin (t + 2), p ≤ ns i) :
    (joinCliqueUnion s ns).edgeFinset.card ≤
      (joinCliqueWithTriangle s (n - s - t * p - 3) t p).edgeFinset.card := by
  have hsum_drop : ∑ j : Fin (t + 1), dropSecond ns j = n - s - ns 1 := by
    have h := sum_dropSecond_add_one ns
    omega
  have hconv := sum_choose_two_le_choose_sub_add (le_dropSecond hp) hsum_drop
  simp only [Nat.add_sub_cancel] at hconv
  rw [Nat.mul_comm p t] at hconv
  have hrest := mul_le_sum_erase_zero_dropSecond hp
  have htp_le : t * p ≤ n - s - ns 1 := by
    have h0 : p ≤ dropSecond ns 0 := le_dropSecond hp 0
    have hsum0 : dropSecond ns 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j =
        n - s - ns 1 := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hsum_drop]
    omega
  have hA_ge : ns 1 ≤ n - s - ns 1 - t * p := by
    have h0 : ns 0 ≤ n - s - ns 1 - t * p := by
      have hsum0 : ns 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j =
          n - s - ns 1 := by
        rw [← hsum_drop, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
        rfl
      omega
    omega
  have hshift := choose_two_triangle_shift h1 hA_ge
  have hsub_eq : n - s - ns 1 - t * p + ns 1 - 3 = n - s - t * p - 3 := by omega
  rw [hsub_eq] at hshift
  have hns_sum : ∑ i : Fin (t + 2), ns i = n - s := by omega
  rw [card_edgeFinset_joinCliqueUnion, hns_sum, card_edgeFinset_joinCliqueWithTriangle s]
  have ha_eq : n - s - t * p - 3 + 3 + t * p = n - s := by omega
  rw [ha_eq, ← sum_choose_dropSecond_add_one ns]
  linarith

/-- **Lemma 2.6 (strict inequality)**: if in addition `ns` is antitone and
`ns 0 < n - s - t * p - 3`, the edge-count inequality is strict. -/
theorem card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle {t s n p : ℕ}
    {ns : Fin (t + 2) → ℕ} (hsum : ∑ i : Fin (t + 2), ns i + s = n)
    (hanti : Antitone ns) (h1 : 3 ≤ ns 1) (hp : ∀ i : Fin (t + 2), p ≤ ns i)
    (hlt : ns 0 < n - s - t * p - 3) :
    (joinCliqueUnion s ns).edgeFinset.card <
      (joinCliqueWithTriangle s (n - s - t * p - 3) t p).edgeFinset.card := by
  have h01 : ns 1 ≤ ns 0 := hanti (Fin.zero_le 1)
  have hsum_drop : ∑ j : Fin (t + 1), dropSecond ns j = n - s - ns 1 := by
    have h := sum_dropSecond_add_one ns
    omega
  have hrest := mul_le_sum_erase_zero_dropSecond hp
  have hA_ge : ns 1 ≤ n - s - ns 1 - t * p := by
    have h0 : ns 0 ≤ n - s - ns 1 - t * p := by
      have hsum0 : ns 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j =
          n - s - ns 1 := by
        rw [← hsum_drop, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
        rfl
      omega
    omega
  have hns_sum : ∑ i : Fin (t + 2), ns i = n - s := by omega
  rw [card_edgeFinset_joinCliqueUnion, hns_sum, card_edgeFinset_joinCliqueWithTriangle s]
  have ha_eq : n - s - t * p - 3 + 3 + t * p = n - s := by omega
  rw [ha_eq, ← sum_choose_dropSecond_add_one ns]
  by_cases h1_eq : ns 1 = 3
  · have hlt_drop : dropSecond ns 0 < n - s - ns 1 - p * (t + 1 - 1) := by
      simp only [dropSecond, Fin.cases_zero, Nat.add_sub_cancel, h1_eq]
      rw [Nat.mul_comm p t]
      omega
    have hconv_lt := sum_choose_two_lt_choose_sub_add_of_antitone
      (antitone_dropSecond hanti) (le_dropSecond hp) hsum_drop hlt_drop
    simp only [Nat.add_sub_cancel, h1_eq] at hconv_lt
    rw [Nat.mul_comm p t] at hconv_lt
    have hsub_eq : n - s - 3 - t * p = n - s - t * p - 3 := by omega
    rw [hsub_eq] at hconv_lt
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h1_eq, h3]
    linarith
  · have h1_gt : 3 < ns 1 := lt_of_le_of_ne h1 (Ne.symm h1_eq)
    have hconv := sum_choose_two_le_choose_sub_add (le_dropSecond hp) hsum_drop
    simp only [Nat.add_sub_cancel] at hconv
    rw [Nat.mul_comm p t] at hconv
    have hshift_lt := choose_two_triangle_shift_lt h1_gt hA_ge
    have hsub_eq : n - s - ns 1 - t * p + ns 1 - 3 = n - s - t * p - 3 := by omega
    rw [hsub_eq] at hshift_lt
    linarith

/-- **Lemma 2.6 (equality characterization)**: equality holds in Lemma 2.6 if and only if
`ns = triangleProfile (n - s - t * p - 3) t p`. -/
theorem card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff {t s n p : ℕ}
    {ns : Fin (t + 2) → ℕ} (hsum : ∑ i : Fin (t + 2), ns i + s = n)
    (hanti : Antitone ns) (h1 : 3 ≤ ns 1) (hp : ∀ i : Fin (t + 2), p ≤ ns i) :
    (joinCliqueUnion s ns).edgeFinset.card =
        (joinCliqueWithTriangle s (n - s - t * p - 3) t p).edgeFinset.card ↔
      ns = triangleProfile (n - s - t * p - 3) t p := by
  constructor
  · intro heq
    have h01 : ns 1 ≤ ns 0 := hanti (Fin.zero_le 1)
    have hnot_lt : ¬ ns 0 < n - s - t * p - 3 := fun hlt ↦
      (ne_of_lt (card_edgeFinset_joinCliqueUnion_lt_joinCliqueWithTriangle
        hsum hanti h1 hp hlt)) heq
    have hsum_drop : ∑ j : Fin (t + 1), dropSecond ns j = n - s - ns 1 := by
      have h := sum_dropSecond_add_one ns
      omega
    have hrest := mul_le_sum_erase_zero_dropSecond hp
    have h0_le : ns 0 ≤ n - s - ns 1 - t * p := by
      have hsum0 : ns 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (t + 1)), dropSecond ns j =
          n - s - ns 1 := by
        rw [← hsum_drop, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
        rfl
      omega
    have h1_eq : ns 1 = 3 := by omega
    have h0_eq : ns 0 = n - s - t * p - 3 := by omega
    have hns_sum : ∑ i : Fin (t + 2), ns i = n - s := by omega
    rw [card_edgeFinset_joinCliqueUnion, hns_sum, card_edgeFinset_joinCliqueWithTriangle s] at heq
    have ha_eq : n - s - t * p - 3 + 3 + t * p = n - s := by omega
    rw [ha_eq, ← sum_choose_dropSecond_add_one ns, h1_eq] at heq
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h3] at heq
    have hconv_eq : ∑ j : Fin (t + 1), (dropSecond ns j).choose 2 =
        (n - s - 3 - p * (t + 1 - 1)).choose 2 + (t + 1 - 1) * p.choose 2 := by
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm p t]
      have hsub_eq : n - s - 3 - t * p = n - s - t * p - 3 := by omega
      rw [hsub_eq]
      omega
    rw [← h1_eq] at hconv_eq
    have hiff := (sum_choose_two_eq_choose_sub_add_iff_of_antitone
      (antitone_dropSecond hanti) (le_dropSecond hp) hsum_drop).mp hconv_eq
    ext i
    induction i using Fin.cases with
    | zero => exact h0_eq
    | succ i' =>
      induction i' using Fin.cases with
      | zero => exact h1_eq
      | succ j =>
        have hne : (j.succ : Fin (t + 1)) ≠ 0 := Fin.succ_ne_zero j
        simpa [dropSecond, triangleProfile] using hiff.2 j.succ hne
  · rintro rfl
    rfl

end Lemma26

/-! ### Lemmas 2.7 and 2.8 and Fractional $k$-Factor-Criticality of the Extremal Graph -/

section Lemmas27And28

/-- **Lemma 2.7**: for `n ≥ 6 * δ - 5 * k + 8` with `k ≥ 1` and `δ ≥ k + 2`,
`|E(K_{k+1} ∨ (K_{n - δ - 4} ∪ K_3 ∪ K_{δ - k}))| < |E(extremalCriticalGraph n δ k)|`. -/
theorem card_edgeFinset_kPlusOne_lt_extremalCriticalGraph {n δ k : ℕ} (hk : 1 ≤ k)
    (hδ : k + 2 ≤ δ) (hn : 6 * δ + 8 ≤ n + 5 * k) :
    (joinCliqueWithTriangle (k + 1) (n - δ - 4) 1 (δ - k)).edgeFinset.card <
      (extremalCriticalGraph n δ k).edgeFinset.card := by
  rw [card_edgeFinset_joinCliqueWithTriangle,
    card_edgeFinset_extremalCriticalGraph (by omega) (by omega)]
  have h1 : (1 : ℕ).choose 2 = 0 := by decide
  have hsum : (k + 1) + (n - δ - 4) = n + k - δ - 3 := by omega
  have hchoose := choose_two_add_nat (k + 1) (n - δ - 4)
  rw [hsum] at hchoose
  have htwo_choose : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
    intro x
    cases x with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right]
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
      simp only [Nat.add_sub_cancel] at hr ⊢
      omega
  have hc1 := htwo_choose (n + k - δ - 3)
  have hc2 := htwo_choose (k + 1)
  have hc3 := htwo_choose (n - δ - 4)
  have hc4 := htwo_choose (δ - k)
  zify [show k ≤ δ by omega, show 1 ≤ δ - k by omega, show δ + 4 ≤ n by omega,
    show 2 * δ + 3 ≤ n + k by omega, show δ + 3 ≤ n + k by omega] at hchoose hc1 hc2 hc3 hc4 ⊢
  nlinarith

/-- **Lemma 2.8**: for `δ ≥ k + 1` and `n - k` a positive even integer
(`2 * δ + 4 ≤ n + k`), `extremalCriticalGraph n δ k` is not `k`-factor-critical. -/
theorem not_isKFactorCritical_extremalCriticalGraph {n δ k : ℕ} (hδ : k + 1 ≤ δ)
    (hn : 2 * δ + 4 ≤ n + k) (heven : Even (n - k)) :
    ¬ (extremalCriticalGraph n δ k).IsKFactorCritical k := by
  intro hfc
  let G := extremalCriticalGraph n δ k
  let V := Fin δ ⊕ Σ i : Fin (δ - k + 2), Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)
  have hcard : Fintype.card V = n :=
    card_extremalCriticalGraph_verts (by omega) (by omega)
  have hkn_V : k < Fintype.card V := by omega
  have hfav := (isKFactorCritical_iff_forall_oddComponents_le G hkn_V).mp hfc
  let S : Finset V := Finset.univ.image Sum.inl
  have hS_card : S.card = δ := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hodd_le := hfav.2 S (by omega)
  let K := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  let H := K.coe
  change H.oddComponents.ncard ≤ S.card - k at hodd_le
  have htri_pos : ∀ i : Fin (δ - k + 2),
      0 < triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i := by
    rintro ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin (δ - k + 2)) = 0 from rfl, triangleProfile_zero]
      omega
    · rw [show (⟨1, hj⟩ : Fin (δ - k + 2)) = 1 from rfl, triangleProfile_one]
      omega
    · rw [show (⟨j + 2, hj⟩ : Fin (δ - k + 2)) = (⟨j, by omega⟩ : Fin (δ - k)).succ.succ
        from rfl, triangleProfile_succ_succ]
      omega
  let compOf : Fin (δ - k + 2) → H.ConnectedComponent := fun i ↦
    H.connectedComponentMk ⟨.inr ⟨i, ⟨0, htri_pos i⟩⟩, by simp [K, S]⟩
  have hcomp_inj : Function.Injective compOf := by
    intro i₁ i₂ heq
    have hreach : H.Reachable _ _ := ConnectedComponent.eq.mp heq
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a b : K.verts}, H.Walk a b → ∀ {i₁ i₂ x₁ x₂},
        a.1 = (Sum.inr ⟨i₁, x₁⟩ : V) → b.1 = (Sum.inr ⟨i₂, x₂⟩ : V) → i₁ = i₂ := by
      intro a b p
      induction p with
      | nil =>
        intro i₁ i₂ x₁ x₂ ha hb
        rw [ha] at hb
        exact congrArg Sigma.fst (Sum.inr.inj hb)
      | @cons a b c hab _ ih =>
        intro i₁ i₂ x₁ x₂ ha hc
        rcases b with ⟨vb | ⟨ib, xb⟩, hvb⟩
        · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, true_and, Finset.mem_coe, S] at hvb
          exact absurd (Finset.mem_image.mpr ⟨vb, Finset.mem_univ vb, rfl⟩) hvb
        · have hadj : G.Adj a.1 (.inr ⟨ib, xb⟩) := hab.2.2
          rw [ha] at hadj
          have h1b : i₁ = ib := hadj.2
          exact h1b.trans (ih rfl hc)
    exact hwalk w rfl rfl
  have hcomp_odd : ∀ i : Fin (δ - k + 2), compOf i ∈ H.oddComponents := by
    intro i
    simp only [oddComponents, Set.mem_ofPred_eq]
    have hsupp : (compOf i).supp =
        {x : K.verts | ∃ y : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i),
          x.1 = (Sum.inr ⟨i, y⟩ : V)} := by
      ext ⟨v, hv⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq, compOf]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hsame : ∀ {a b : K.verts}, H.Walk a b → ∀ {i₀ x₀},
            a.1 = (Sum.inr ⟨i₀, x₀⟩ : V) → ∃ y, b.1 = (Sum.inr ⟨i₀, y⟩ : V) := by
          intro a b q
          induction q with
          | nil => intro i₀ x₀ ha; exact ⟨x₀, ha⟩
          | @cons a b c hab _ ih =>
            intro i₀ x₀ ha
            rcases b with ⟨vb | ⟨ib, xb⟩, hvb⟩
            · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
                Set.mem_univ, true_and, Finset.mem_coe, S] at hvb
              exact absurd (Finset.mem_image.mpr ⟨vb, Finset.mem_univ vb, rfl⟩) hvb
            · have hadj : G.Adj a.1 (.inr ⟨ib, xb⟩) := hab.2.2
              rw [ha] at hadj
              obtain ⟨rfl⟩ := hadj.2
              exact ih rfl
        exact hsame p.reverse rfl
      · rintro ⟨y, rfl⟩
        rcases eq_or_ne (⟨0, htri_pos i⟩ :
            Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)) y with h0y | hne
        · have hsub_eq : (⟨.inr ⟨i, ⟨0, htri_pos i⟩⟩, by simp [K, S]⟩ : K.verts) =
              ⟨.inr ⟨i, y⟩, hv⟩ := by
            ext
            exact congrArg (fun z ↦ (Sum.inr ⟨i, z⟩ : V)) h0y
          rw [hsub_eq]
        · refine Adj.reachable ?_
          change K.Adj (.inr ⟨i, y⟩) (.inr ⟨i, ⟨0, htri_pos i⟩⟩)
          simp only [K, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
            Set.mem_univ, true_and, Finset.mem_coe, S]
          refine ⟨by simp, by simp, ?_⟩
          simp [G, joinCliqueWithTriangle_def, hne.symm]
    have hcard_supp : (compOf i).supp.ncard = triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i := by
      rw [hsupp]
      let emb : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i) ↪ K.verts :=
        ⟨fun y ↦ ⟨.inr ⟨i, y⟩, by simp [K, S]⟩, fun y₁ y₂ h ↦ by
          have h' := Sum.inr.inj (Subtype.mk.inj h)
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
      have hrange : Set.range emb =
          {x : K.verts | ∃ y : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i),
            x.1 = (Sum.inr ⟨i, y⟩ : V)} := by
        ext ⟨v, hv⟩
        simp only [Set.mem_range, emb, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, (congrArg Subtype.val hy).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨y, rfl⟩
      rw [← hrange, Set.ncard_range_of_injective emb.injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    rw [hcard_supp]
    rcases i with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin (δ - k + 2)) = 0 from rfl, triangleProfile_zero]
      obtain ⟨m, hm⟩ := heven
      have hm' : n - k = 2 * m := by omega
      refine ⟨m + k - δ - 2, ?_⟩
      omega
    · rw [show (⟨1, hj⟩ : Fin (δ - k + 2)) = 1 from rfl, triangleProfile_one]
      exact ⟨1, rfl⟩
    · rw [show (⟨j + 2, hj⟩ : Fin (δ - k + 2)) = (⟨j, by omega⟩ : Fin (δ - k)).succ.succ
        from rfl, triangleProfile_succ_succ]
      exact ⟨0, rfl⟩
  have hge : δ - k + 2 ≤ H.oddComponents.ncard := by
    have himg : Set.range compOf ⊆ H.oddComponents := by
      rintro _ ⟨i, rfl⟩
      exact hcomp_odd i
    have hle := Set.ncard_le_ncard himg (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hcomp_inj, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
  omega

/-- `extremalCriticalGraph n δ k` is fractional `k`-factor-critical for `k + 1 ≤ δ`
and `n ≥ 2 * δ - k + 6`, witnessing that the hypotheses of Theorems 1.3 and 1.4 are jointly
consistent on non-`k`-factor-critical graphs. -/
theorem isFractionalKFactorCritical_extremalCriticalGraph {n δ k : ℕ} (hδ : k + 1 ≤ δ)
    (hn : 2 * δ + 6 ≤ n + k) :
    (extremalCriticalGraph n δ k).IsFractionalKFactorCritical k := by
  let G := extremalCriticalGraph n δ k
  let V := Fin δ ⊕ Σ i : Fin (δ - k + 2), Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)
  have hcard : Fintype.card V = n :=
    card_extremalCriticalGraph_verts (by omega) (by omega)
  have hkn2 : k + 2 ≤ Fintype.card V := by omega
  rw [isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le G hkn2]
  intro S hS
  classical
  have hleft_sub : (Finset.univ.image (Sum.inl : Fin δ → V)) ⊆ S ∨
      ∃ u : Fin δ, (Sum.inl u) ∉ S := by
    by_cases hsub : (Finset.univ.image (Sum.inl : Fin δ → V)) ⊆ S
    · exact Or.inl hsub
    · obtain ⟨x, hx_img, hxS⟩ := Finset.not_subset.mp hsub
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact Or.inr ⟨u, hxS⟩
  rcases hleft_sub with hsub | ⟨u₀, hu₀⟩
  · have hS_ge_δ : δ ≤ S.card := by
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin] at hle
    let I : Finset V := Finset.univ.filter fun v : V ↦
      v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w
    have hI_card : (G.induce (Sᶜ : Set V)).isolatedVertsCard = I.card := by
      have hset : Subtype.val '' (G.induce (Sᶜ : Set V)).isolatedVerts = (I : Set V) := by
        ext v
        simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
          Subtype.forall, Set.mem_compl_iff, Subtype.exists, exists_and_right, exists_eq_right,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I]
        exact ⟨fun ⟨hvS, hw⟩ ↦ ⟨hvS, fun w hwS ↦ hw w hwS⟩,
          fun ⟨hvS, hw⟩ ↦ ⟨hvS, fun w hwS ↦ hw w hwS⟩⟩
      rw [isolatedVertsCard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective, hset,
        Set.ncard_coe_finset]
    by_cases hS_big : δ + 2 ≤ S.card
    · have hI_inj : Set.InjOn (fun v : V ↦ match v with
          | .inl _ => (0 : Fin (δ - k + 2))
          | .inr ⟨i, _⟩ => i) (I : Set V) := by
        rintro (u₁ | ⟨i₁, y₁⟩) hv₁ (u₂ | ⟨i₂, y₂⟩) hv₂ heq
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, rfl⟩)) hv₁.1
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, rfl⟩)) hv₁.1
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₂
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₂, Finset.mem_univ u₂, rfl⟩)) hv₂.1
        · dsimp only at heq
          subst heq
          by_cases hy : y₁ = y₂
          · subst hy; rfl
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁ hv₂
            exact absurd (by simp [G, joinCliqueWithTriangle_def, hy]) (hv₁.2 _ hv₂.1)
      have hI_le : I.card ≤ δ - k + 2 := by
        have hle := Finset.card_le_card_of_injOn
          (fun v : V ↦ match v with | .inl _ => (0 : Fin (δ - k + 2)) | .inr ⟨i, _⟩ => i)
          (fun _ _ ↦ Finset.mem_univ _) hI_inj
        simpa using hle
      omega
    · have hnoniso : ∀ (v : V) (hvS : v ∉ S),
          (∃ i : Fin 2, ∃ y : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 ⟨i.val, by omega⟩),
            v = .inr ⟨⟨i.val, by omega⟩, y⟩) →
          ⟨v, hvS⟩ ∉ (G.induce (Sᶜ : Set V)).isolatedVerts := by
        rintro v hvS ⟨i, y, rfl⟩ hiso
        rw [mem_isolatedVerts_iff] at hiso
        let i' : Fin (δ - k + 2) := ⟨i.val, by omega⟩
        have hcard_i' : 3 ≤ triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i' := by
          fin_cases i
          · have hi0 : i' = 0 := rfl
            rw [hi0, triangleProfile_zero]
            omega
          · have hi1 : i' = 1 := rfl
            rw [hi1, triangleProfile_one]
        let c0 : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i') := ⟨0, by omega⟩
        let c1 : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i') := ⟨1, by omega⟩
        let c2 : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i') := ⟨2, by omega⟩
        have hex_other : ∃ z : Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i'),
            z ≠ y ∧ (Sum.inr ⟨i', z⟩ : V) ∉ S := by
          by_contra hall
          push Not at hall
          have hsub3 : ({Sum.inr ⟨i', c0⟩, Sum.inr ⟨i', c1⟩, Sum.inr ⟨i', c2⟩} : Finset V) ⊆
              (S \ Finset.univ.image (Sum.inl : Fin δ → V)) ∪ {Sum.inr ⟨i', y⟩} := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · by_cases hy0 : c0 = y
              · simp [hy0]
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hall c0 hy0, by simp⟩)
            · by_cases hy1 : c1 = y
              · simp [hy1]
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hall c1 hy1, by simp⟩)
            · by_cases hy2 : c2 = y
              · simp [hy2]
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hall c2 hy2, by simp⟩)
          have hcard3 :
              ({Sum.inr ⟨i', c0⟩, Sum.inr ⟨i', c1⟩, Sum.inr ⟨i', c2⟩} : Finset V).card = 3 := by
            have h12 : (Sum.inr ⟨i', c1⟩ : V) ≠ Sum.inr ⟨i', c2⟩ := by
              intro h
              have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [c1, c2] at hv
            have h01 : (Sum.inr ⟨i', c0⟩ : V) ≠ Sum.inr ⟨i', c1⟩ := by
              intro h
              have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [c0, c1] at hv
            have h02 : (Sum.inr ⟨i', c0⟩ : V) ≠ Sum.inr ⟨i', c2⟩ := by
              intro h
              have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [c0, c2] at hv
            simp [h12, h01, h02]
          have hcard_rhs :
              ((S \ Finset.univ.image (Sum.inl : Fin δ → V)) ∪ {Sum.inr ⟨i', y⟩}).card ≤
                S.card - δ + 1 := by
            have hu := Finset.card_union_le
              (S \ Finset.univ.image (Sum.inl : Fin δ → V)) {Sum.inr ⟨i', y⟩}
            rw [Finset.card_sdiff_of_subset hsub,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hu
            exact hu
          have hle3 : 3 ≤ S.card - δ + 1 :=
            (hcard3.symm.trans_le (Finset.card_le_card hsub3)).trans hcard_rhs
          omega
        obtain ⟨z, hzy, hzS⟩ := hex_other
        have hadj : (G.induce (Sᶜ : Set V)).Adj ⟨.inr ⟨i', y⟩, hvS⟩ ⟨.inr ⟨i', z⟩, hzS⟩ := by
          simp [G, joinCliqueWithTriangle_def, hzy.symm]
        exact hiso ⟨.inr ⟨i', z⟩, hzS⟩ hadj
      have hI_sub : I ⊆ Finset.univ.image (fun j : Fin (δ - k) ↦
          (Sum.inr ⟨⟨j.val + 2, by omega⟩, ⟨0, by simp [triangleProfile]⟩⟩ : V)) := by
        intro v hvI
        have hvS : v ∉ S := (Finset.mem_filter.mp hvI).2.1
        have hv_iso : ⟨v, hvS⟩ ∈ (G.induce (Sᶜ : Set V)).isolatedVerts := by
          simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
            Subtype.forall, Set.mem_compl_iff]
          exact (Finset.mem_filter.mp hvI).2.2
        rcases v with u | ⟨⟨_ | _ | j, hj⟩, y⟩
        · exact absurd (hsub (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)) hvS
        · exact absurd hv_iso (hnoniso _ hvS ⟨0, y, rfl⟩)
        · exact absurd hv_iso (hnoniso _ hvS ⟨1, y, rfl⟩)
        · refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
          have hy0 : y = ⟨0, by simp [triangleProfile]⟩ := by
            ext
            have hy := y.isLt
            simp [triangleProfile] at hy
            omega
          subst hy0
          rfl
      have hI_le : I.card ≤ δ - k :=
        (Finset.card_le_card hI_sub).trans (Finset.card_image_le.trans (by simp))
      omega
  · by_cases hex_right : ∃ w : Σ i : Fin (δ - k + 2),
        Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i), (Sum.inr w : V) ∉ S
    · obtain ⟨w₀, hw₀⟩ := hex_right
      have hiso0 : (G.induce (Sᶜ : Set V)).isolatedVertsCard = 0 := by
        rw [isolatedVertsCard_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext ⟨v, hv⟩
        simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype, Subtype.forall,
          Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        rcases v with u | w
        · exact ⟨.inr w₀, hw₀, by simp [G, joinCliqueWithTriangle_def]⟩
        · exact ⟨.inl u₀, hu₀, by simp [G, joinCliqueWithTriangle_def]⟩
      omega
    · push Not at hex_right
      have hright_sub : (Finset.univ.image (Sum.inr :
          (Σ i : Fin (δ - k + 2), Fin (triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 i)) → V)) ⊆
            S := by
        intro x hx
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
        exact hex_right w
      have hS_ge_right : Fintype.card V - δ ≤ S.card := by
        have hle := Finset.card_le_card hright_sub
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          card_cliqueUnion_verts, sum_triangleProfile] at hle
        omega
      by_cases hcompl1 : (Finset.univ \ S).card ≤ 1
      · have hiso_le1 : (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ 1 := by
          calc
            (G.induce (Sᶜ : Set V)).isolatedVertsCard
              = (Subtype.val '' (G.induce (Sᶜ : Set V)).isolatedVerts).ncard := by
                rw [isolatedVertsCard_def, Set.ncard_image_of_injective _ Subtype.val_injective]
            _ ≤ ((Finset.univ \ S : Finset V) : Set V).ncard := by
                refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
                rcases hv with ⟨⟨v, hvS⟩, _, rfl⟩
                exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
            _ = (Finset.univ \ S).card := Set.ncard_coe_finset _
            _ ≤ 1 := hcompl1
        have hS_le_n : S.card ≤ n := by
          have h := Finset.card_le_univ S
          change S.card ≤ Fintype.card V at h
          omega
        have hcompl_eq : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard]
        omega
      · obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
        rw [Finset.mem_sdiff] at hv₁ hv₂
        have hadj12 : G.Adj v₁ v₂ := by
          rcases v₁ with u₁ | w₁
          · rcases v₂ with u₂ | w₂
            · suffices u₁ ≠ u₂ by simpa [G]
              exact fun h ↦ hvne (congrArg Sum.inl h)
            · exact absurd (hex_right w₂) hv₂.2
          · exact absurd (hex_right w₁) hv₁.2
        have hiso0 : (G.induce (Sᶜ : Set V)).isolatedVertsCard = 0 := by
          rw [isolatedVertsCard_def, Set.ncard_eq_zero (Set.toFinite _)]
          ext ⟨v, hvS⟩
          simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
            Subtype.forall, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
            not_not]
          by_cases hv1 : v = v₁
          · exact ⟨v₂, hv₂.2, hv1 ▸ hadj12⟩
          · refine ⟨v₁, hv₁.2, ?_⟩
            rcases v with u | w
            · rcases v₁ with u₁ | w₁
              · suffices u ≠ u₁ by simpa [G]
                exact fun h ↦ hv1 (congrArg Sum.inl h)
              · exact absurd (hex_right w₁) hv₁.2
            · exact absurd (hex_right w) hvS
        omega

end Lemmas27And28

end Papers.arxiv_2605_27173
