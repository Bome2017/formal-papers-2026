module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_22488.SparseCover

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanners in $\ell_\infty^d$ (Section 2.4 & Appendix A, Theorem 2.6)

Deterministic multi-scale star-spanner construction in $\ell_\infty^d$ from sparse neighborhood
covers (Theorem 2.6, `thm:spanner`, `main.tex:1002-1007`, Appendix A `main.tex:1288-1299`).

## Main definitions

- `walkWeight`: total metric edge weight of a graph walk.
- `IsMetricSpanner`: weighted-graph metric spanner with stretch $t \ge 1$.
- `spannerAlg`: deterministic multi-scale star-spanner algorithm (`main.tex:1291-1299`).

## Main results

- `dist_le_walkWeight`: triangle inequality for metric walk weights.
- `thm_spanner`: Theorem 2.6 (`thm:spanner`, `main.tex:1002-1007`), deterministic spanner in
  $\ell_\infty^d$ with stretch $O(\rho^{-1} \log\log d)$, sparsity
  $O(n^{1+\rho} \rho^{-1} \log n \log D_X)$, and time $O(n^{1+\rho} \rho^{-1} d^2 \log n \log D_X)$.
-/

public section

namespace Papers.arxiv_2608_22488

/-! ### Application: Spanners in $\ell_\infty^d$ (Section 2.4 & Appendix A, Theorem 2.6) -/

/-- Total metric edge weight of a graph walk where each edge $\{u, v\}$ has weight `dist u v`. -/
def walkWeight {V : Type*} [PseudoMetricSpace V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => dist u v + walkWeight p

/-- Triangle inequality: every walk in a metric graph has weight at least `dist u v`. -/
theorem dist_le_walkWeight {V : Type*} [PseudoMetricSpace V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : dist u v ≤ walkWeight p := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u' v' w' _ q ih =>
    simp only [walkWeight]
    linarith [dist_triangle u' v' w']

/-- A graph `G` on a metric space `V` is a metric spanner with stretch $t \ge 1$ if every pair of
points has a walk in `G` of metric weight at most $t \cdot d_V(u, v)$ (while every walk has weight
at least $d_V(u, v)$ by `dist_le_walkWeight`, `main.tex:991`). -/
def IsMetricSpanner {V : Type*} [PseudoMetricSpace V] (G : SimpleGraph V) (t : ℝ) : Prop :=
  1 ≤ t ∧ ∀ u v : V, ∃ p : G.Walk u v, walkWeight p ≤ t * dist u v

/-- Single-rectangle star-edge step on `X`. -/
private noncomputable def starStep {d : ℕ} (X : Finset (LInfty d))
    (acc : Finset (Sym2 ↥(X : Set (LInfty d)))) (R : AxisRect d) :
    Finset (Sym2 ↥(X : Set (LInfty d))) := by
  classical
  exact if hC : (Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) => x.1 ∈ R.toSet)).Nonempty
    then
      acc ∪ ((Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) => x.1 ∈ R.toSet)).filter
        (fun x => x ≠ Classical.choose hC)).image (fun x => s(x, Classical.choose hC))
    else acc

/-- Star edges built from a list of axis-aligned rectangles on a finite dataset `X`
(`main.tex:1294`). -/
private noncomputable def starEdgesOfRects {d : ℕ} (X : Finset (LInfty d))
    (rects : List (AxisRect d)) : Finset (Sym2 ↥(X : Set (LInfty d))) :=
  rects.foldl (starStep X) ∅

private theorem starEdgesOfRects_card_le {d : ℕ} (X : Finset (LInfty d))
    (rects : List (AxisRect d)) {s : ℕ}
    (hsp : ∀ x : LInfty d, Nat.card {i : Fin rects.length // x ∈ rects[i].toSet} ≤ s) :
    (starEdgesOfRects X rects).card ≤ X.card * s := by
  classical
  have hfold : ∀ (L : List (AxisRect d)) (acc : Finset (Sym2 ↥(X : Set (LInfty d)))),
      (L.foldl (starStep X) acc).card ≤
      acc.card + ∑ i : Fin L.length, (Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) =>
        x.1 ∈ L[i].toSet)).card := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons R rest ih =>
      intro acc
      simp only [List.foldl_cons]
      set C : Finset ↥(X : Set (LInfty d)) := Finset.univ.filter (fun x => x.1 ∈ R.toSet)
      have hstep_card : (starStep X acc R).card ≤ acc.card + C.card := by
        unfold starStep
        split_ifs with hC
        · calc (acc ∪ (C.filter (fun x => x ≠ Classical.choose hC)).image
                (fun x => s(x, Classical.choose hC))).card
              ≤ acc.card + ((C.filter (fun x => x ≠ Classical.choose hC)).image
                (fun x => s(x, Classical.choose hC))).card := Finset.card_union_le _ _
            _ ≤ acc.card + (C.filter (fun x => x ≠ Classical.choose hC)).card :=
                Nat.add_le_add_left Finset.card_image_le _
            _ ≤ acc.card + C.card := Nat.add_le_add_left (Finset.card_filter_le _ _) _
        · omega
      have hih := ih (starStep X acc R)
      have hsum_cons : ∑ i : Fin (R :: rest).length,
            (Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) =>
              x.1 ∈ (R :: rest)[i].toSet)).card =
          C.card + ∑ i : Fin rest.length,
            (Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) =>
              x.1 ∈ rest[i].toSet)).card := by
        let e : Fin (rest.length + 1) ≃ Fin (R :: rest).length := finCongr List.length_cons.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        rfl
      rw [hsum_cons]
      omega
  have h1 := hfold rects ∅
  simp only [Finset.card_empty, zero_add] at h1
  refine h1.trans ?_
  have hswap : ∑ i : Fin rects.length,
        (Finset.univ.filter (fun x : ↥(X : Set (LInfty d)) => x.1 ∈ rects[i].toSet)).card =
      ∑ x : ↥(X : Set (LInfty d)),
        (Finset.univ.filter (fun i : Fin rects.length => x.1 ∈ rects[i].toSet)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ x : ↥(X : Set (LInfty d)),
        (Finset.univ.filter (fun i : Fin rects.length => x.1 ∈ rects[i].toSet)).card
      ≤ ∑ _x : ↥(X : Set (LInfty d)), s := Finset.sum_le_sum (fun x _ => by
        have h := hsp x.1
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
        exact h)
    _ = Fintype.card ↥(X : Set (LInfty d)) * s := by simp
    _ = X.card * s := by simp

private theorem starEdgesOfRects_not_diag {d : ℕ} (X : Finset (LInfty d))
    (rects : List (AxisRect d)) :
    ∀ e ∈ starEdgesOfRects X rects, ¬ e.IsDiag := by
  classical
  have hfold : ∀ (L : List (AxisRect d)) (acc : Finset (Sym2 ↥(X : Set (LInfty d)))),
      (∀ e ∈ acc, ¬ e.IsDiag) →
      ∀ e ∈ L.foldl (starStep X) acc, ¬ e.IsDiag := by
    intro L
    induction L with
    | nil => intro acc hacc; simpa using hacc
    | cons R rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ (fun e he => ?_)
      unfold starStep at he
      split_ifs at he with hC
      · rcases Finset.mem_union.1 he with he1 | he2
        · exact hacc e he1
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he2
          exact Sym2.mk_isDiag_iff.not.2 (Finset.mem_filter.1 hx).2
      · exact hacc e he
  exact hfold rects ∅ (fun _ h => by simp at h)

private theorem starEdgesOfRects_has_star {d : ℕ} (X : Finset (LInfty d))
    (rects : List (AxisRect d)) {R : AxisRect d} (hR : R ∈ rects)
    {u v : ↥(X : Set (LInfty d))} (hu : u.1 ∈ R.toSet) (hv : v.1 ∈ R.toSet) :
    ∃ c : ↥(X : Set (LInfty d)), c.1 ∈ R.toSet ∧
      (u = c ∨ s(u, c) ∈ starEdgesOfRects X rects) ∧
      (v = c ∨ s(v, c) ∈ starEdgesOfRects X rects) := by
  classical
  have hmono : ∀ (L : List (AxisRect d)) (acc : Finset (Sym2 ↥(X : Set (LInfty d)))),
      acc ⊆ L.foldl (starStep X) acc := by
    intro L
    induction L with
    | nil => intro acc; exact Finset.Subset.refl _
    | cons R0 rest ih =>
      intro acc
      simp only [List.foldl_cons]
      refine Finset.Subset.trans ?_ (ih _)
      unfold starStep
      split_ifs
      · exact Finset.subset_union_left
      · exact Finset.Subset.refl _
  have hmain : ∀ (L : List (AxisRect d)) (acc : Finset (Sym2 ↥(X : Set (LInfty d)))),
      R ∈ L → ∃ c : ↥(X : Set (LInfty d)), c.1 ∈ R.toSet ∧
        (u = c ∨ s(u, c) ∈ L.foldl (starStep X) acc) ∧
        (v = c ∨ s(v, c) ∈ L.foldl (starStep X) acc) := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons R0 rest ih =>
      intro acc hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hmem with rfl | hrest
      · set C : Finset ↥(X : Set (LInfty d)) := Finset.univ.filter (fun x => x.1 ∈ R.toSet)
        have hC : C.Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩⟩
        let c := Classical.choose hC
        have hc : c.1 ∈ R.toSet := (Finset.mem_filter.1 (Classical.choose_spec hC)).2
        refine ⟨c, hc, ?_, ?_⟩
        · by_cases huc : u = c
          · exact Or.inl huc
          · refine Or.inr (hmono rest _ ?_)
            unfold starStep
            split_ifs with hC'
            · exact Finset.mem_union_right _ (Finset.mem_image.2
                ⟨u, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, huc⟩, rfl⟩)
            · exact absurd hC hC'
        · by_cases hvc : v = c
          · exact Or.inl hvc
          · refine Or.inr (hmono rest _ ?_)
            unfold starStep
            split_ifs with hC'
            · exact Finset.mem_union_right _ (Finset.mem_image.2
                ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩, hvc⟩, rfl⟩)
            · exact absurd hC hC'
      · exact ih _ hrest
  exact hmain rects ∅ hR

/-- Deterministic multi-scale spanner algorithm in $\ell_\infty^d$ (Theorem 2.6, `thm:spanner`,
`main.tex:1002-1007`, Appendix A `main.tex:1288-1299`). -/
noncomputable def spannerAlg {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    (dMin aspect ρ : ℝ) (hdMin : 0 < dMin) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Timed (SimpleGraph ↥(X : Set (LInfty d))) := by
  classical
  let β := coverBeta d ρ
  let L := Nat.floor (Real.logb 2 aspect) + 1
  let levelRes : Fin L → Timed (List (AxisRect d)) := fun i =>
    let Δi := (2 : ℝ) ^ (i.1 + 1) * dMin * β
    have hΔi : 0 < Δi := mul_pos (mul_pos (by positivity) hdMin) (coverBeta_pos d ρ)
    sparseCoverAlg hd X Δi ρ hΔi hρ0 hρ1
  let allEdges : Finset (Sym2 ↥(X : Set (LInfty d))) :=
    Finset.univ.biUnion (fun i : Fin L => starEdgesOfRects X (levelRes i).val)
  let G : SimpleGraph ↥(X : Set (LInfty d)) := SimpleGraph.fromEdgeSet (allEdges : Set _)
  let s := Nat.ceil ((X.card : ℝ) ^ ρ / ρ) * (Nat.log 2 X.card + 1)
  let totalSteps : ℕ := (∑ i : Fin L, (levelRes i).steps) + L * X.card * s
  exact ⟨G, totalSteps⟩

/-- Theorem 2.6 (`thm:spanner`, `main.tex:1002-1007`, Appendix A `main.tex:1288-1299`):
given a dataset $X \subseteq \ell_\infty^d$ ($d \ge 1$) with minimum distinct pairwise distance
$d_{\min} > 0$, maximum pairwise distance at most $D_X \cdot d_{\min}$ ($D_X \ge 1$), and
$0 < \rho < 1$, `spannerAlg` deterministically constructs a spanner for $(X, d_\infty)$ with:
- stretch $4 \beta = O(\rho^{-1} \log\log d)$,
- sparsity (edge count) at most $(\lfloor \log_2 D_X \rfloor + 1) n s =
  O(n^{1+\rho} \rho^{-1} \log n \log D_X)$, and
- real-RAM running time $O(n^{1+\rho} \rho^{-1} d^2 \log n \log D_X)$. -/
theorem thm_spanner {d : ℕ} (hd : 0 < d) (X : Finset (LInfty d))
    {dMin aspect ρ : ℝ} (hdMin : 0 < dMin)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmin : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dMin ≤ dist x y)
    (hmax : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ aspect * dMin) :
    let res := spannerAlg hd X dMin aspect ρ hdMin hρ0 hρ1
    let G := res.val
    let β := coverBeta d ρ
    let L := Nat.floor (Real.logb 2 aspect) + 1
    let rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
    let s := rounds * (Nat.log 2 X.card + 1)
    IsMetricSpanner G (4 * β) ∧
    (by classical exact G.edgeFinset.card) ≤ L * X.card * s ∧
    (X.Nonempty → (res.steps : ℝ) ≤
      (L : ℝ) * ((rounds : ℝ) *
        (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
          30 * (d : ℝ) * (X.card : ℝ)) + 2 * (d : ℝ) * (X.card : ℝ) +
        (X.card : ℝ) * (s : ℝ))) := by
  classical
  set β := coverBeta d ρ
  have hβ : 0 < β := coverBeta_pos d ρ
  have hβ_ge1 : (1 : ℝ) ≤ β := by
    linarith [two_le_coverBeta d ρ]
  set L := Nat.floor (Real.logb 2 aspect) + 1
  set rounds := Nat.ceil ((X.card : ℝ) ^ ρ / ρ)
  set s := rounds * (Nat.log 2 X.card + 1)
  let levelRes : Fin L → Timed (List (AxisRect d)) := fun i =>
    let Δi := (2 : ℝ) ^ (i.1 + 1) * dMin * β
    have hΔi : 0 < Δi := mul_pos (mul_pos (by positivity) hdMin) hβ
    sparseCoverAlg hd X Δi ρ hΔi hρ0 hρ1
  let allEdges : Finset (Sym2 ↥(X : Set (LInfty d))) :=
    Finset.univ.biUnion (fun i : Fin L => starEdgesOfRects X (levelRes i).val)
  set G : SimpleGraph ↥(X : Set (LInfty d)) := SimpleGraph.fromEdgeSet (allEdges : Set _)
  have hnot_diag : ∀ e ∈ allEdges, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
    exact starEdgesOfRects_not_diag X (levelRes i).val e hi
  have hedge_eq : G.edgeSet = (allEdges : Set _) := by
    ext e
    simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hnot_diag e h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Stretch `4 * β`
    refine ⟨by linarith, fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil, by simp [walkWeight]⟩
    · have hdist_ge : dMin ≤ dist u.1 v.1 := hmin u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
      have hdist_le : dist u.1 v.1 ≤ aspect * dMin := hmax u.1 u.2 v.1 v.2
      have hratio_ge : (1 : ℝ) ≤ dist u.1 v.1 / dMin := (one_le_div hdMin).2 hdist_ge
      have hratio_le : dist u.1 v.1 / dMin ≤ aspect := (div_le_iff₀ hdMin).2 hdist_le
      set j : ℕ := Nat.floor (Real.logb 2 (dist u.1 v.1 / dMin))
      have hlog_nn : 0 ≤ Real.logb 2 (dist u.1 v.1 / dMin) :=
        Real.logb_nonneg (by norm_num) hratio_ge
      have hlog_le : Real.logb 2 (dist u.1 v.1 / dMin) ≤ Real.logb 2 aspect :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hratio_le
      have hj_lt : j < L := by
        have hfl : j ≤ Nat.floor (Real.logb 2 aspect) := Nat.floor_mono hlog_le
        omega
      have hpow_le : (2 : ℝ) ^ j ≤ dist u.1 v.1 / dMin := by
        have h1 : (j : ℝ) ≤ Real.logb 2 (dist u.1 v.1 / dMin) := Nat.floor_le hlog_nn
        have h2 : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (dist u.1 v.1 / dMin) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
        exact h2
      have hpow_gt : dist u.1 v.1 / dMin < (2 : ℝ) ^ (j + 1) := by
        have h1 : Real.logb 2 (dist u.1 v.1 / dMin) < ((j + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h2 : (2 : ℝ) ^ Real.logb 2 (dist u.1 v.1 / dMin) < (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
        exact h2
      set idx : Fin L := ⟨j, hj_lt⟩
      set Δj : ℝ := (2 : ℝ) ^ (j + 1) * dMin * β
      have hΔj : 0 < Δj := mul_pos (mul_pos (by positivity) hdMin) hβ
      have hsc_j := thm_sparse_cover_ell_infty hd X hΔj hρ0 hρ1
      rcases hsc_j with ⟨hdiam_j, hcov_j, _, _, _⟩
      obtain ⟨R, hR, hball⟩ := hcov_j u.1 u.2
      have huR : u.1 ∈ R.toSet := hball (Metric.mem_closedBall_self (div_nonneg hΔj.le hβ.le))
      have hvR : v.1 ∈ R.toSet := by
        refine hball ?_
        rw [Metric.mem_closedBall, dist_comm]
        have hΔj_div : Δj / β = (2 : ℝ) ^ (j + 1) * dMin := by
          simp only [Δj]; field_simp [hβ.ne']
        rw [hΔj_div]
        exact ((div_lt_iff₀ hdMin).1 hpow_gt).le
      obtain ⟨c, hcR, huc, hvc⟩ := starEdgesOfRects_has_star X (levelRes idx).val hR huR hvR
      have hadj_of_mem : ∀ {a b : ↥(X : Set (LInfty d))}, a ≠ b →
          s(a, b) ∈ starEdgesOfRects X (levelRes idx).val → G.Adj a b := by
        intro a b hab hmem
        have hmem_all : s(a, b) ∈ allEdges :=
          Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ idx, hmem⟩
        rw [← SimpleGraph.mem_edgeSet, hedge_eq]
        exact hmem_all
      have hw_uc : dist u c ≤ Δj := (AxisRect.dist_le_width huR hcR).trans (hdiam_j R hR)
      have hw_cv : dist c v ≤ Δj := (AxisRect.dist_le_width hcR hvR).trans (hdiam_j R hR)
      have h2Δj : 2 * Δj ≤ 4 * β * dist u v := by
        have h1 : (2 : ℝ) ^ j * dMin ≤ dist u.1 v.1 := (le_div_iff₀ hdMin).1 hpow_le
        have h2 : Δj = 2 * ((2 : ℝ) ^ j * dMin) * β := by
          simp only [Δj, pow_succ]; ring
        have hdist_eq : dist u v = dist u.1 v.1 := rfl
        rw [hdist_eq, h2]
        nlinarith
      rcases huc with rfl | huc_e
      · rcases hvc with rfl | hvc_e
        · exact absurd rfl huv
        · have hadj : G.Adj u v := (hadj_of_mem (Ne.symm huv) hvc_e).symm
          refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
          simp only [walkWeight, add_zero]
          linarith [dist_nonneg (x := u) (y := v)]
      · rcases hvc with rfl | hvc_e
        · have hadj : G.Adj u v := hadj_of_mem huv huc_e
          refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
          simp only [walkWeight, add_zero]
          linarith [dist_nonneg (x := u) (y := v)]
        · have hne_uc : u ≠ c := fun h => hnot_diag s(u, c)
            (Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ idx, huc_e⟩) (Sym2.mk_isDiag_iff.2 h)
          have hne_vc : v ≠ c := fun h => hnot_diag s(v, c)
            (Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ idx, hvc_e⟩) (Sym2.mk_isDiag_iff.2 h)
          have h1 : G.Adj u c := hadj_of_mem hne_uc huc_e
          have h2 : G.Adj c v := (hadj_of_mem hne_vc hvc_e).symm
          refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), ?_⟩
          simp only [walkWeight, add_zero]
          linarith
  · -- 2. Edge count `≤ L * n * s`
    have hset_eq : (by classical exact (spannerAlg hd X dMin aspect ρ hdMin hρ0 hρ1).val.edgeFinset)
        = allEdges := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
      exact show e ∈ G.edgeSet ↔ e ∈ allEdges by rw [hedge_eq]; rfl
    rw [hset_eq]
    calc allEdges.card
        ≤ ∑ i : Fin L, (starEdgesOfRects X (levelRes i).val).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin L, X.card * s := Finset.sum_le_sum (fun i _ => by
          have hΔi : 0 < (2 : ℝ) ^ (i.1 + 1) * dMin * β :=
            mul_pos (mul_pos (by positivity) hdMin) hβ
          exact starEdgesOfRects_card_le X (levelRes i).val
            (thm_sparse_cover_ell_infty hd X hΔi hρ0 hρ1).2.2.1)
      _ = L * X.card * s := by simp [mul_assoc]
  · -- 3. Running time
    intro hXne
    have hsum : (∑ i : Fin L, ((levelRes i).steps : ℝ)) ≤
        (L : ℝ) * ((rounds : ℝ) *
          (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
            30 * (d : ℝ) * (X.card : ℝ)) + 2 * (d : ℝ) * (X.card : ℝ)) := by
      calc ∑ i : Fin L, ((levelRes i).steps : ℝ)
          ≤ ∑ _i : Fin L, ((rounds : ℝ) *
              (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
                30 * (d : ℝ) * (X.card : ℝ)) + 2 * (d : ℝ) * (X.card : ℝ)) :=
            Finset.sum_le_sum (fun i _ => by
              have hΔi : 0 < (2 : ℝ) ^ (i.1 + 1) * dMin * β :=
                mul_pos (mul_pos (by positivity) hdMin) hβ
              exact (thm_sparse_cover_ell_infty hd X hΔi hρ0 hρ1).2.2.2.2 hXne)
        _ = (L : ℝ) * ((rounds : ℝ) *
              (112 * (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log (X.card : ℝ) +
                30 * (d : ℝ) * (X.card : ℝ)) + 2 * (d : ℝ) * (X.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs_cast : (s : ℝ) = (rounds : ℝ) * ((Nat.log 2 X.card : ℝ) + 1) := by
      simp only [s]; push_cast; ring
    change (((∑ i : Fin L, (levelRes i).steps) + L * X.card * s : ℕ) : ℝ) ≤ _
    push_cast
    rw [hs_cast]
    linarith


end Papers.arxiv_2608_22488
