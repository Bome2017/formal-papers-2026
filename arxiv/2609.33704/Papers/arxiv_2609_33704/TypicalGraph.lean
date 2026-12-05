module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_33704.Hierarchy

import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Moments.Basic

/-!
# Probabilistic Tail Bounds for Typical Sparse Erdős--Rényi Graphs (`arXiv:2609.33704v1`)

This module formalizes, under standard Lean axioms, the probabilistic concentration bounds showing
that a sparse Erdős--Rényi random graph `G(Fin (2 ^ m), q)` belongs to the `typicalEps k`-typical
graph set `IsTypicalGraph` with probability tending to `1` whenever the expected edge count
`k = q * C(2 ^ m, 2)` satisfies `k → ∞` and `k = o((2 ^ m) ^ 2)`:

1. **Typical tolerance schedule**: `typicalEps k = k ^ (-1 / 3)` for `k ≥ 1` (and `1` otherwise),
   positivity, `[0, 1]` bounds, and convergence `typicalEps (kbar m) → 0` as `kbar m → ∞`.
2. **Component tail estimates**:
   - `prob_edgeCount_not_mem_Icc_le`: two-sided multiplicative Chernoff bound on total edges.
   - `prob_baseInternalEdges_gt_le`: Penrose upper-tail bound on base-level internal edges.
   - `prob_maxCrossingDegree_gt_le`: union bound and Penrose tail estimate for maximum block
     crossing degrees across all hierarchy levels.
   - `prob_weightedInternalEdges_gt_le`: deterministic cutoff level `h`, Markov inequality for
     level-`h` internal edges, and Bernstein inequality for the weighted internal-edge sum over
     levels `< h`.
3. **Typical-graph probability limit**: `prob_not_isTypicalGraph_le`,
   `tendsto_prob_not_isTypicalGraph_zero`, and `tendsto_prob_isTypicalGraph_one`.

## Main declarations

- `Papers.arxiv_2609_33704.typicalEps`, `Papers.arxiv_2609_33704.typicalEps_def`,
  `Papers.arxiv_2609_33704.typicalEps_pos`, `Papers.arxiv_2609_33704.typicalEps_le_one`,
  `Papers.arxiv_2609_33704.typicalEps_eq_of_one_le`,
  `Papers.arxiv_2609_33704.tendsto_typicalEps_zero`
- `Papers.arxiv_2609_33704.prob_edgeCount_not_mem_Icc_le`,
  `Papers.arxiv_2609_33704.prob_baseInternalEdges_gt_le`,
  `Papers.arxiv_2609_33704.prob_maxCrossingDegree_gt_le`,
  `Papers.arxiv_2609_33704.prob_weightedInternalEdges_gt_le`
- `Papers.arxiv_2609_33704.prob_not_isTypicalGraph_le`,
  `Papers.arxiv_2609_33704.tendsto_prob_not_isTypicalGraph_zero`,
  `Papers.arxiv_2609_33704.tendsto_prob_isTypicalGraph_one`
- `Papers.arxiv_2609_33704.example_typical_regime_witness`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`sec:structure`) and
Appendix A (`app:typical`):
- `def:typical`, `eq:struct-edges`: `typicalEps`, `prob_edgeCount_not_mem_Icc_le`.
- `eq:struct-internal`: `prob_baseInternalEdges_gt_le`.
- `eq:struct-cross`: `prob_maxCrossingDegree_gt_le`.
- `eq:struct-weighted`, `eq:cutoff-scale`--`eq:cutoff-bernstein`:
  `prob_weightedInternalEdges_gt_le`.
- `lem:structure`: `prob_not_isTypicalGraph_le`, `tendsto_prob_not_isTypicalGraph_zero`,
  `tendsto_prob_isTypicalGraph_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology unitInterval

namespace Papers.arxiv_2609_33704

/-! ### Typical Tolerance Schedule -/

section TypicalEps

/-- Edge-count deviation tolerance `ε(k) = k ^ (-1 / 3)` for `k ≥ 1`, clamped to `1` for
`k < 1`. -/
noncomputable def typicalEps (k : ℝ) : ℝ :=
  if 1 ≤ k then k ^ (-(1 / 3 : ℝ)) else 1

/-- Definitional unfolding of `typicalEps`. -/
theorem typicalEps_def (k : ℝ) :
    typicalEps k = if 1 ≤ k then k ^ (-(1 / 3 : ℝ)) else 1 :=
  rfl

/-- `typicalEps k` is strictly positive for all `k : ℝ`. -/
theorem typicalEps_pos (k : ℝ) : 0 < typicalEps k := by
  unfold typicalEps
  split_ifs with hk
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact zero_lt_one

/-- `typicalEps k` is at most `1` for all `k : ℝ`. -/
theorem typicalEps_le_one (k : ℝ) : typicalEps k ≤ 1 := by
  unfold typicalEps
  split_ifs with hk
  · exact Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  · exact le_rfl

/-- For `1 ≤ k`, `typicalEps k` evaluates to `k ^ (-(1 / 3 : ℝ))`. -/
theorem typicalEps_eq_of_one_le {k : ℝ} (hk : 1 ≤ k) :
    typicalEps k = k ^ (-(1 / 3 : ℝ)) := by
  unfold typicalEps
  split_ifs
  rfl

/-- If `kbar m → ∞` as `m → ∞`, then `typicalEps (kbar m) → 0`. -/
theorem tendsto_typicalEps_zero {kbar : ℕ → ℝ}
    (hk : Filter.Tendsto kbar Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ typicalEps (kbar m)) Filter.atTop (nhds 0) := by
  have hrpow : Filter.Tendsto (fun m ↦ (kbar m) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hk
  refine hrpow.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 1] with m hm
  exact (typicalEps_eq_of_one_le hm).symm

end TypicalEps

/-! ### Block Edge-Set Combinatorics and Expectation Estimates -/

section BlockCombinatorics

private noncomputable def sameBlockSym2 (m : ℕ) (kbar : ℝ) (j : ℕ) :
    Finset (Sym2 (Fin (2 ^ m))) := by
  classical
  exact (Finset.univ : Finset (Sym2 (Fin (2 ^ m)))).filter fun e ↦
    ¬ e.IsDiag ∧ ∃ u : Fin (numBlocks kbar j), ∀ x ∈ e, x ∈ blockFinset m kbar j u

private lemma mem_sameBlockSym2_iff {m : ℕ} {kbar : ℝ} {j : ℕ}
    {e : Sym2 (Fin (2 ^ m))} :
    e ∈ sameBlockSym2 m kbar j ↔
      ¬ e.IsDiag ∧ ∃ u : Fin (numBlocks kbar j), ∀ x ∈ e, x ∈ blockFinset m kbar j u := by
  classical
  unfold sameBlockSym2
  simp

private lemma not_isDiag_of_mem_sameBlockSym2 {m : ℕ} {kbar : ℝ} {j : ℕ}
    {e : Sym2 (Fin (2 ^ m))} (he : e ∈ sameBlockSym2 m kbar j) :
    ¬ e.IsDiag :=
  (mem_sameBlockSym2_iff.mp he).1

private lemma internalEdgeCount_eq_card_filter_sameBlockSym2 (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj] :
    internalEdgeCount m kbar j G = #(G.edgeFinset.filter (· ∈ sameBlockSym2 m kbar j)) := by
  rw [internalEdgeCount_eq_card_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, mem_sameBlockSym2_iff]
  exact ⟨fun ⟨he, hu⟩ ↦ ⟨he, G.not_isDiag_of_mem_edgeSet he, hu⟩,
    fun ⟨he, _, hu⟩ ↦ ⟨he, hu⟩⟩

private lemma card_sameBlockSym2 {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    #(sameBlockSym2 m kbar j) = numBlocks kbar j * (blockSize m kbar j).choose 2 := by
  classical
  let f : ∀ u : Fin (numBlocks kbar j),
      {e : Sym2 (blockFinset m kbar j u) // ¬ e.IsDiag} → Sym2 (Fin (2 ^ m)) :=
    fun u e ↦ e.1.map (Function.Embedding.subtype _)
  let T : Fin (numBlocks kbar j) → Finset (Sym2 (Fin (2 ^ m))) :=
    fun u ↦ Finset.univ.image (f u)
  have hf_inj : ∀ u, Function.Injective (f u) := by
    intro u e₁ e₂ h
    exact Subtype.ext ((Function.Embedding.subtype _).sym2Map.injective h)
  have hcard_T : ∀ u, #(T u) = (blockSize m kbar j).choose 2 := by
    intro u
    rw [Finset.card_image_of_injective _ (hf_inj u), Finset.card_univ,
      Sym2.card_subtype_not_diag, Fintype.card_coe, card_blockFinset hj hm u]
  have hdisj : ∀ u v : Fin (numBlocks kbar j), u ≠ v → Disjoint (T u) (T v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro e heu hev
    obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp heu
    obtain ⟨⟨e₂, he₂⟩, _, heq⟩ := Finset.mem_image.mp hev
    induction e₁ using Sym2.ind with
    | _ x y =>
      induction e₂ using Sym2.ind with
      | _ a b =>
        have hxmem : x.1 ∈ f u ⟨s(x, y), he₁⟩ := by simp [f]
        rw [← heq] at hxmem
        have hxv : x.1 ∈ blockFinset m kbar j v := by
          simp only [f, Sym2.map_mk, Sym2.mem_iff] at hxmem
          rcases hxmem with h | h <;> rw [h]
          · exact a.2
          · exact b.2
        exact Finset.disjoint_left.mp (disjoint_blockFinset huv) x.2 hxv
  have huniv : sameBlockSym2 m kbar j = Finset.univ.biUnion T := by
    ext e
    rw [mem_sameBlockSym2_iff, Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_univ, true_and, T, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hnd, u, hu⟩
        have hx : x ∈ blockFinset m kbar j u := hu x (by simp)
        have hy : y ∈ blockFinset m kbar j u := hu y (by simp)
        have hnd' : ¬ (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 (blockFinset m kbar j u)).IsDiag := by
          simp only [Sym2.mk_isDiag_iff] at hnd ⊢
          intro h
          exact hnd (congrArg Subtype.val h)
        exact ⟨u, s(⟨x, hx⟩, ⟨y, hy⟩), hnd', rfl⟩
      · rintro ⟨u, e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mk_isDiag_iff] at he'
          simp only [f, Sym2.map_mk] at heq
          rw [← heq]
          refine ⟨?_, u, fun z hz ↦ ?_⟩
          · simp only [Sym2.mk_isDiag_iff]
            intro h
            exact he' (Subtype.ext h)
          · simp only [Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact a.2
            · exact b.2
  rw [huniv, Finset.card_biUnion (fun u _ v _ huv ↦ hdisj u v huv)]
  simp [hcard_T]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma numBlocks_mul_card_sameBlockSym2_le {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) :
    numBlocks kbar j * #(sameBlockSym2 m kbar j) ≤ (2 ^ m : ℕ).choose 2 := by
  rw [card_sameBlockSym2 hm hj]
  set g := numBlocks kbar j
  set s := blockSize m kbar j
  have hg_pos : 0 < g := numBlocks_pos kbar j
  have hgs : g * s = 2 ^ m := numBlocks_mul_blockSize hm hj
  refine Nat.le_of_mul_le_mul_left ?_ two_pos
  calc
    2 * (g * (g * s.choose 2))
        = g * (g * (2 * s.choose 2)) := by ring
    _ = g * (g * (s * (s - 1))) := by rw [two_mul_choose_two]
    _ = (g * s) * (g * (s - 1)) := by ring
    _ ≤ 2 ^ m * (2 ^ m - 1) := by
        rw [hgs]
        refine Nat.mul_le_mul_left _ ?_
        rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
        · rw [hs0]; simp
        · have hsub : g * (s - 1) = g * s - g := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub, hgs]
          exact Nat.sub_le_sub_left hg_pos (2 ^ m)
    _ = 2 * (2 ^ m : ℕ).choose 2 := (two_mul_choose_two (2 ^ m)).symm

private lemma numBlocks_mul_prob_sameBlockSym2_le {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    {j : ℕ} (hm : baseBlockExp (q * ((2 ^ m : ℕ).choose 2 : ℝ)) ≤ m)
    (hj : j ≤ numLevels m (q * ((2 ^ m : ℕ).choose 2 : ℝ))) :
    (numBlocks (q * ((2 ^ m : ℕ).choose 2 : ℝ)) j : ℝ) *
      (q * (#(sameBlockSym2 m (q * ((2 ^ m : ℕ).choose 2 : ℝ)) j) : ℝ)) ≤
      q * ((2 ^ m : ℕ).choose 2 : ℝ) := by
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  have hnat : ((numBlocks k j * #(sameBlockSym2 m k j) : ℕ) : ℝ) ≤
      (((2 ^ m : ℕ).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast numBlocks_mul_card_sameBlockSym2_le hm hj
  push_cast at hnat
  calc
    (numBlocks k j : ℝ) * (q * (#(sameBlockSym2 m k j) : ℝ))
        = q * ((numBlocks k j : ℝ) * (#(sameBlockSym2 m k j) : ℝ)) := by ring
    _ ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ) := mul_le_mul_of_nonneg_left hnat hq0

private lemma prob_sameBlockSym2_le_div {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    {j : ℕ} (hm : baseBlockExp (q * ((2 ^ m : ℕ).choose 2 : ℝ)) ≤ m)
    (hj : j ≤ numLevels m (q * ((2 ^ m : ℕ).choose 2 : ℝ))) :
    q * (#(sameBlockSym2 m (q * ((2 ^ m : ℕ).choose 2 : ℝ)) j) : ℝ) ≤
      (q * ((2 ^ m : ℕ).choose 2 : ℝ)) /
        (numBlocks (q * ((2 ^ m : ℕ).choose 2 : ℝ)) j : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (numBlocks_pos _ j)), mul_comm]
  exact numBlocks_mul_prob_sameBlockSym2_le hq0 hm hj

private noncomputable def crossingSym2 (m : ℕ) (kbar : ℝ) (j : ℕ)
    (u : Fin (numBlocks kbar j)) : Finset (Sym2 (Fin (2 ^ m))) :=
  ((blockFinset m kbar j u) ×ˢ (blockFinset m kbar j u)ᶜ).image
    (fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ s(p.1, p.2))

private lemma not_isDiag_of_mem_crossingSym2 {m : ℕ} {kbar : ℝ} {j : ℕ}
    {u : Fin (numBlocks kbar j)} {e : Sym2 (Fin (2 ^ m))}
    (he : e ∈ crossingSym2 m kbar j u) :
    ¬ e.IsDiag := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  simp only [Sym2.mk_isDiag_iff]
  exact fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)

private lemma card_crossingSym2_le {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar)
    (u : Fin (numBlocks kbar j)) :
    #(crossingSym2 m kbar j u) ≤ blockSize m kbar j * 2 ^ m := by
  calc
    #(crossingSym2 m kbar j u)
        ≤ #((blockFinset m kbar j u) ×ˢ (blockFinset m kbar j u)ᶜ) :=
          Finset.card_image_le
    _ = #(blockFinset m kbar j u) * #(blockFinset m kbar j u)ᶜ :=
          Finset.card_product _ _
    _ ≤ blockSize m kbar j * 2 ^ m := by
          rw [card_blockFinset hj hm u]
          refine Nat.mul_le_mul_left _ ?_
          simpa using Finset.card_le_univ (blockFinset m kbar j u)ᶜ

private lemma mem_crossingSym2_iff {m : ℕ} {kbar : ℝ} {j : ℕ}
    {u : Fin (numBlocks kbar j)} {x y : Fin (2 ^ m)} :
    s(x, y) ∈ crossingSym2 m kbar j u ↔
      Xor (x ∈ blockFinset m kbar j u) (y ∈ blockFinset m kbar j u) := by
  unfold crossingSym2
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rw [Finset.mem_product, Finset.mem_compl] at hab
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hab.1, hab.2⟩
    · exact Or.inr ⟨hab.1, hab.2⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr hx⟩, Sym2.eq_swap⟩

private lemma crossingEdgeCount_eq_card_filter (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u : Fin (numBlocks kbar j)) :
    crossingEdgeCount m kbar j G u =
      by classical exact #(G.edgeFinset.filter (· ∈ crossingSym2 m kbar j u)) := by
  classical
  change #(G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun x y ↦ Xor (x ∈ blockFinset m kbar j u) (y ∈ blockFinset m kbar j u),
      fun _ _ ↦ propext (by dsimp only; rw [xor_comm])⟩ e) =
    #(G.edgeFinset.filter (· ∈ crossingSym2 m kbar j u))
  congr 1
  ext e
  rw [Finset.mem_filter, Finset.mem_filter]
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.lift_mk, mem_crossingSym2_iff]

private lemma numBlocks_eq_zero_mul (kbar : ℝ) (j : ℕ) :
    numBlocks kbar j = numBlocks kbar 0 * 2 ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [numBlocks_succ, ih, pow_succ]
    ring

private lemma numBlocks_strictMono (kbar : ℝ) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    numBlocks kbar j₁ < numBlocks kbar j₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction d with
  | zero =>
    rw [add_zero, numBlocks_succ]
    have hpos := numBlocks_pos kbar j₁
    omega
  | succ d ih =>
    rw [← add_assoc, numBlocks_succ]
    have hpos := numBlocks_pos kbar (j₁ + d + 1)
    omega

private lemma internalEdgeCount_antitone_le {m : ℕ} {kbar : ℝ} {j₁ j₂ : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) (h12 : j₁ ≤ j₂) (h2L : j₂ ≤ numLevels m kbar)
    (hm : baseBlockExp kbar ≤ m) :
    internalEdgeCount m kbar j₂ G ≤ internalEdgeCount m kbar j₁ G := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    have hdL : j₁ + d < numLevels m kbar := by omega
    exact (internalEdgeCount_antitone G hdL hm).trans (ih hdL.le)

private lemma integrable_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

end BlockCombinatorics

/-! ### Component Tail Bounds for Typical Graphs -/

section ComponentBounds

/-- **Total edge-count deviation bound**: for `k = q * C(2 ^ m, 2) ≥ 1`, the probability under
`G(Fin (2 ^ m), q)` that `#G.edgeFinset` falls outside `[(1 - typicalEps k) * k,
(1 + typicalEps k) * k]` is at most `2 * exp (-k ^ (1 / 3 : ℝ) / 3)`. -/
theorem prob_edgeCount_not_mem_Icc_le (m : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    [∀ G : SimpleGraph (Fin (2 ^ m)), Fintype G.edgeSet]
    (hk : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ)) :
    let qI : unitInterval := ⟨q, hq⟩
    let k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
    (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        ¬ ((1 - typicalEps k) * k ≤ (#G.edgeFinset : ℝ) ∧
          (#G.edgeFinset : ℝ) ≤ (1 + typicalEps k) * k)} ≤
      2 * Real.exp (-k ^ (1 / 3 : ℝ) / 3) := by
  dsimp only
  set qI : unitInterval := ⟨q, hq⟩
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  set δ : ℝ := typicalEps k
  have hk_pos : 0 < k := by linarith
  have hδ0 : 0 ≤ δ := (typicalEps_pos k).le
  have hδ1 : δ ≤ 1 := typicalEps_le_one k
  have hchern := SimpleGraph.binomialRandom_real_card_edgeFinset_sub_ge_le
    (V := Fin (2 ^ m)) qI hδ0 hδ1
  rw [Fintype.card_fin] at hchern
  have hset :
      {G : SimpleGraph (Fin (2 ^ m)) |
        ¬ ((1 - δ) * k ≤ (#G.edgeFinset : ℝ) ∧ (#G.edgeFinset : ℝ) ≤ (1 + δ) * k)} =
      {G : SimpleGraph (Fin (2 ^ m)) | δ * k < |(#G.edgeFinset : ℝ) - k|} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    have hiff : |(#G.edgeFinset : ℝ) - k| ≤ δ * k ↔
        (1 - δ) * k ≤ (#G.edgeFinset : ℝ) ∧ (#G.edgeFinset : ℝ) ≤ (1 + δ) * k := by
      rw [abs_sub_le_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← not_le, hiff]
  have hexp_eq : -k * δ ^ 2 / 3 = -k ^ (1 / 3 : ℝ) / 3 := by
    have hδ_eq : δ = k ^ (-(1 / 3 : ℝ)) := typicalEps_eq_of_one_le hk
    have hmul : k * δ ^ 2 = k ^ (1 / 3 : ℝ) := by
      calc
        k * δ ^ 2 = k ^ (1 : ℝ) * (k ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ) := by
          rw [Real.rpow_one, hδ_eq]
        _ = k ^ (1 : ℝ) * k ^ (-(1 / 3 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        _ = k ^ ((1 : ℝ) + -(1 / 3 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_add hk_pos]
        _ = k ^ (1 / 3 : ℝ) := by norm_num
    rw [show -k * δ ^ 2 = -(k * δ ^ 2) by ring, hmul]
  rw [hset, ← hexp_eq]
  exact hchern

/-- **Base-level internal edges bound**: for `k ≥ 1` and `2 * √k < 2 ^ m`, the probability under
`G(Fin (2 ^ m), q)` that the base-level internal edge count exceeds `3 * √k` is at most
`(exp 1 / 3) ^ (3 * √k)`. -/
theorem prob_baseInternalEdges_gt_le (m : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hk : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ))
    (hkm : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ)) :
    let qI : unitInterval := ⟨q, hq⟩
    let k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
    (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        3 * √k < (internalEdgeCount m k 0 G : ℝ)} ≤
      (Real.exp 1 / 3) ^ (3 * √k) := by
  classical
  dsimp only
  set qI : unitInterval := ⟨q, hq⟩
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  have hm_le : baseBlockExp k ≤ m := (baseBlockExp_lt_of_two_mul_sqrt_lt hk hkm).le
  set S₀ : Finset (Sym2 (Fin (2 ^ m))) := sameBlockSym2 m k 0
  have hS₀ : ∀ e ∈ S₀, ¬ e.IsDiag := fun _ he ↦ not_isDiag_of_mem_sameBlockSym2 he
  have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr (by linarith)
  have hlam : (qI : ℝ) * (S₀.card : ℝ) ≤ √k := by
    have hdiv := prob_sameBlockSym2_le_div hq.1 hm_le (Nat.zero_le _)
    have hnum0 : √k ≤ (numBlocks k 0 : ℝ) := sqrt_le_numBlocks_zero k
    have hle : k / (numBlocks k 0 : ℝ) ≤ k / √k :=
      div_le_div_of_nonneg_left (by linarith) hsqrt_pos hnum0
    have hk_eq : k / √k = √k := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (by linarith)]
    exact hdiv.trans (hle.trans_eq hk_eq)
  have ht : √k ≤ 3 * √k := by linarith
  have ht_pos : 0 < 3 * √k := by linarith
  have hpen := SimpleGraph.binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp
    qI S₀ hS₀ hlam ht ht_pos
  have hsub : {G : SimpleGraph (Fin (2 ^ m)) | 3 * √k < (internalEdgeCount m k 0 G : ℝ)} ⊆
      {G : SimpleGraph (Fin (2 ^ m)) |
        3 * √k ≤ (#(G.edgeFinset.filter (· ∈ S₀)) : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [← internalEdgeCount_eq_card_filter_sameBlockSym2]
    exact hG.le
  have hbase : Real.exp 1 * √k / (3 * √k) = Real.exp 1 / 3 := by
    have h1 : Real.exp 1 * √k / (3 * √k) = (Real.exp 1 / 3) * (√k / √k) := by ring
    rw [h1, div_self hsqrt_pos.ne', mul_one]
  rw [hbase] at hpen
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hpen

/-- **Uniform crossing-degree bound**: for `k ≥ 1`, `m ≥ 2`, and `2 * √k < 2 ^ m`, the probability
under `G(Fin (2 ^ m), q)` that any block at any level `0 ≤ j ≤ numLevels m k` has crossing degree
exceeding `24 * √k` is at most `4 * √k * (exp 1 / 8) ^ (24 * √k)`. -/
theorem prob_maxCrossingDegree_gt_le (m : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hk : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hm : 2 ≤ m)
    (hkm : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ)) :
    let qI : unitInterval := ⟨q, hq⟩
    let k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
    (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        ∃ j ∈ Finset.Iic (numLevels m k),
          24 * √k < (maxCrossingDegree m k j G : ℝ)} ≤
      4 * √k * (Real.exp 1 / 8) ^ (24 * √k) := by
  classical
  dsimp only
  set qI : unitInterval := ⟨q, hq⟩
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  set L : ℕ := numLevels m k
  set d : ℝ := 24 * √k
  have hm_le : baseBlockExp k ≤ m := (baseBlockExp_lt_of_two_mul_sqrt_lt hk hkm).le
  have hsqrt_ge : 1 ≤ √k := Real.one_le_sqrt.mpr hk
  have hsqrt_pos : 0 < √k := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hd_ge : 24 ≤ d := by dsimp [d]; linarith
  have hd_pos : 0 < d := by linarith
  have hn_sq_le : ((2 ^ m : ℕ) : ℝ) ^ 2 ≤ 3 * ((2 ^ m : ℕ).choose 2 : ℝ) := by
    have h4 : 4 ≤ 2 ^ m := calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
    have hnat : (2 ^ m) ^ 2 ≤ 3 * (2 ^ m : ℕ).choose 2 := by
      refine Nat.le_of_mul_le_mul_left ?_ two_pos
      have hch : 2 * (3 * (2 ^ m : ℕ).choose 2) = 3 * (2 ^ m * (2 ^ m - 1)) := by
        rw [← two_mul_choose_two (2 ^ m)]
        ring
      rw [hch]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h4
      rw [hr, show r + 4 - 1 = r + 3 by omega]
      nlinarith
    exact_mod_cast hnat
  have hblock_tail : ∀ j ∈ Finset.Iic L, ∀ u : Fin (numBlocks k j),
      (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        d ≤ (crossingEdgeCount m k j G u : ℝ)} ≤
      ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d := by
    intro j hj u
    rw [Finset.mem_Iic] at hj
    set S : Finset (Sym2 (Fin (2 ^ m))) := crossingSym2 m k j u
    have hS : ∀ e ∈ S, ¬ e.IsDiag := fun _ he ↦ not_isDiag_of_mem_crossingSym2 he
    have hnum_eq : (numBlocks k j : ℝ) = (numBlocks k 0 : ℝ) * (2 ^ j : ℝ) := by
      exact_mod_cast numBlocks_eq_zero_mul k j
    have hnum_pos : (0 : ℝ) < (numBlocks k j : ℝ) := Nat.cast_pos.mpr (numBlocks_pos k j)
    have hlam : (qI : ℝ) * (S.card : ℝ) ≤ 3 * √k / (2 ^ j : ℝ) := by
      have hcardS : (S.card : ℝ) ≤ (blockSize m k j : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast card_crossingSym2_le hm_le hj u
      have hmul_gs : (numBlocks k j : ℝ) * (blockSize m k j : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast numBlocks_mul_blockSize hm_le hj
      have hstep1 : (qI : ℝ) * (S.card : ℝ) ≤ 3 * k / (numBlocks k j : ℝ) := by
        rw [le_div_iff₀ hnum_pos]
        calc
          (qI : ℝ) * (S.card : ℝ) * (numBlocks k j : ℝ)
              ≤ q * ((blockSize m k j : ℝ) * ((2 ^ m : ℕ) : ℝ)) * (numBlocks k j : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hnum_pos.le
                exact mul_le_mul_of_nonneg_left hcardS hq.1
          _ = q * (((numBlocks k j : ℝ) * (blockSize m k j : ℝ)) *
                ((2 ^ m : ℕ) : ℝ)) := by ring
          _ = q * ((2 ^ m : ℕ) : ℝ) ^ 2 := by rw [hmul_gs, sq]
          _ ≤ q * (3 * ((2 ^ m : ℕ).choose 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hn_sq_le hq.1
          _ = 3 * k := by ring
      have hstep2 : 3 * k / (numBlocks k j : ℝ) ≤ 3 * √k / (2 ^ j : ℝ) := by
        rw [hnum_eq]
        have hnum0 : √k ≤ (numBlocks k 0 : ℝ) := sqrt_le_numBlocks_zero k
        have hden : √k * (2 ^ j : ℝ) ≤ (numBlocks k 0 : ℝ) * (2 ^ j : ℝ) :=
          mul_le_mul_of_nonneg_right hnum0 (by positivity)
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * k)
          (by positivity : 0 < √k * (2 ^ j : ℝ)) hden
        have heq : 3 * k / (√k * (2 ^ j : ℝ)) = 3 * √k / (2 ^ j : ℝ) := by
          have hk_sq : 3 * k = 3 * √k * √k := by
            rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
          rw [div_eq_div_iff (by positivity) (by positivity), hk_sq]
          ring
        exact hdiv.trans_eq heq
      exact hstep1.trans hstep2
    have ht : 3 * √k / (2 ^ j : ℝ) ≤ d := by
      have h2j : (1 : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hdiv : 3 * √k / (2 ^ j : ℝ) ≤ 3 * √k := div_le_self (by positivity) h2j
      dsimp [d]
      linarith
    have hpen := SimpleGraph.binomialRandom_real_card_edgeFinset_filter_ge_le_rpow_mul_exp
      qI S hS hlam ht hd_pos
    have hbase : Real.exp 1 * (3 * √k / (2 ^ j : ℝ)) / d =
        (Real.exp 1 / 8) / (2 ^ j : ℝ) := by
      dsimp [d]
      rw [show (24 : ℝ) * √k = (8 * 3) * √k by norm_num]
      have h1 : Real.exp 1 * (3 * √k / (2 ^ j : ℝ)) / ((8 * 3) * √k) =
          (Real.exp 1 / 8 / (2 ^ j : ℝ)) * ((3 * √k) / (3 * √k)) := by ring
      rw [h1, div_self (by positivity), mul_one]
    rw [hbase] at hpen
    have hsub : {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (crossingEdgeCount m k j G u : ℝ)} ⊆
        {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (#(G.edgeFinset.filter (· ∈ S)) : ℝ)} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      rw [← crossingEdgeCount_eq_card_filter]
      exact hG
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans hpen
  have hunion_sub :
      {G : SimpleGraph (Fin (2 ^ m)) |
        ∃ j ∈ Finset.Iic L, d < (maxCrossingDegree m k j G : ℝ)} ⊆
      ⋃ j ∈ Finset.Iic L, ⋃ u : Fin (numBlocks k j),
        {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (crossingEdgeCount m k j G u : ℝ)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hG ⊢
    rcases hG with ⟨j, hj, hmax⟩
    have hnot : ¬ (maxCrossingDegree m k j G ≤ ⌊d⌋₊) := by
      rw [Nat.le_floor_iff hd_pos.le]
      exact not_le.mpr hmax
    change ¬ (Finset.univ.sup (crossingEdgeCount m k j G) ≤ ⌊d⌋₊) at hnot
    rw [Finset.sup_le_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨u, _, hu⟩
    have hu' : d < (crossingEdgeCount m k j G u : ℝ) := Nat.lt_of_floor_lt (by omega)
    exact ⟨j, hj, u, hu'.le⟩
  have hprob_union :
      (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) |
          ∃ j ∈ Finset.Iic L, d < (maxCrossingDegree m k j G : ℝ)} ≤
      ∑ j ∈ Finset.Iic L,
        (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d := by
    calc
      (G(Fin (2 ^ m), qI)).real
          {G : SimpleGraph (Fin (2 ^ m)) |
            ∃ j ∈ Finset.Iic L, d < (maxCrossingDegree m k j G : ℝ)}
          ≤ (G(Fin (2 ^ m), qI)).real
              (⋃ j ∈ Finset.Iic L, ⋃ u : Fin (numBlocks k j),
                {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (crossingEdgeCount m k j G u : ℝ)}) :=
            measureReal_mono hunion_sub (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.Iic L,
            (G(Fin (2 ^ m), qI)).real
              (⋃ u : Fin (numBlocks k j),
                {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (crossingEdgeCount m k j G u : ℝ)}) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Iic L,
            ∑ u : Fin (numBlocks k j),
              (G(Fin (2 ^ m), qI)).real
                {G : SimpleGraph (Fin (2 ^ m)) | d ≤ (crossingEdgeCount m k j G u : ℝ)} :=
            Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ j ∈ Finset.Iic L,
            ∑ _u : Fin (numBlocks k j), ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d :=
            Finset.sum_le_sum fun j hj ↦
              Finset.sum_le_sum fun u _ ↦ hblock_tail j hj u
      _ = ∑ j ∈ Finset.Iic L,
            (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  set r : ℝ := (2 : ℝ) ^ (-(d - 1))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at hpow
    dsimp [r]
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by norm_num) hpow
  have hterm_le : ∀ j : ℕ,
      (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d ≤
        2 * √k * (Real.exp 1 / 8) ^ d * (1 / 2 : ℝ) ^ j := by
    intro j
    have hnum_eq : (numBlocks k j : ℝ) = (numBlocks k 0 : ℝ) * (2 : ℝ) ^ j := by
      exact_mod_cast numBlocks_eq_zero_mul k j
    have hnum0 : (numBlocks k 0 : ℝ) ≤ 2 * √k := (numBlocks_zero_lt_two_mul_sqrt hk).le
    have hpow_ratio : (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ d = r ^ j := by
      calc
        (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ d
            = (2 : ℝ) ^ (j : ℝ) / (2 : ℝ) ^ ((j : ℝ) * d) := by
              rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((j : ℝ) - (j : ℝ) * d) := by
              rw [← Real.rpow_sub (by norm_num)]
        _ = (2 : ℝ) ^ (-(d - 1) * (j : ℝ)) := by ring_nf
        _ = r ^ j := by
              dsimp [r]
              rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d
          = (numBlocks k 0 : ℝ) * (Real.exp 1 / 8) ^ d *
              ((2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ d) := by
            rw [hnum_eq, Real.div_rpow (by positivity) (by positivity)]
            ring
      _ = (numBlocks k 0 : ℝ) * (Real.exp 1 / 8) ^ d * r ^ j := by rw [hpow_ratio]
      _ ≤ 2 * √k * (Real.exp 1 / 8) ^ d * (1 / 2 : ℝ) ^ j := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ hr_nonneg hr_le j)
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hnum0 (by positivity)
  calc
    (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) |
          ∃ j ∈ Finset.Iic L, d < (maxCrossingDegree m k j G : ℝ)}
        ≤ ∑ j ∈ Finset.Iic L,
            (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d := hprob_union
    _ = ∑ j ∈ Finset.range (L + 1),
          (numBlocks k j : ℝ) * ((Real.exp 1 / 8) / (2 ^ j : ℝ)) ^ d := by
          rw [← Nat.range_succ_eq_Iic L]
    _ ≤ ∑ j ∈ Finset.range (L + 1),
          2 * √k * (Real.exp 1 / 8) ^ d * (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = 2 * √k * (Real.exp 1 / 8) ^ d * ∑ j ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
    _ ≤ 2 * √k * (Real.exp 1 / 8) ^ d * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num) (L + 1)]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1) := by positivity
          rw [show ((1 / 2 : ℝ) ^ (L + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (L + 1) by ring]
          linarith
    _ = 4 * √k * (Real.exp 1 / 8) ^ d := by ring

/-- **Weighted internal-edge sum bound**: for `k ≥ 1`, `m ≥ 4`, and `2 * √k < 2 ^ m`, the
probability under `G(Fin (2 ^ m), q)` that `∑_{j < L} g_j H_{g_j}` exceeds `3 * k * m` is at most
`1 / √m + exp (-(3 / 5) * √m)`. -/
theorem prob_weightedInternalEdges_gt_le (m : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hk : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hm : 4 ≤ m)
    (hkm : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ)) :
    let qI : unitInterval := ⟨q, hq⟩
    let k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
    (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        3 * k * (m : ℝ) < ∑ j ∈ Finset.range (numLevels m k),
          (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)} ≤
      1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)) := by
  classical
  dsimp only
  set qI : unitInterval := ⟨q, hq⟩
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  set L : ℕ := numLevels m k
  have hm_lt : baseBlockExp k < m := baseBlockExp_lt_of_two_mul_sqrt_lt hk hkm
  have hm_le : baseBlockExp k ≤ m := hm_lt.le
  have hnum_L : numBlocks k L = 2 ^ m := numBlocks_numLevels hm_le
  have hm_sqrt_ge : 2 ≤ √(m : ℝ) := by
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      (2 : ℝ) = √(2 ^ 2 : ℝ) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hm_sqrt_pos : 0 < √(m : ℝ) := by linarith
  have hk_pos : 0 < k := by linarith
  let P_cut : ℕ → Prop := fun j ↦
    min (k * √(m : ℝ)) ((2 ^ m : ℕ) : ℝ) ≤ (numBlocks k j : ℝ)
  have hP_L : P_cut L := by
    dsimp [P_cut]
    rw [hnum_L]
    exact min_le_right _ _
  set h : ℕ := Nat.find ⟨L, hP_L⟩
  have hh_le_L : h ≤ L := Nat.find_min' ⟨L, hP_L⟩ hP_L
  have hh_spec : min (k * √(m : ℝ)) ((2 ^ m : ℕ) : ℝ) ≤ (numBlocks k h : ℝ) :=
    Nat.find_spec ⟨L, hP_L⟩
  have hh_min : ∀ j < h, (numBlocks k j : ℝ) < min (k * √(m : ℝ)) ((2 ^ m : ℕ) : ℝ) :=
    fun j hj ↦ lt_of_not_ge (Nat.find_min ⟨L, hP_L⟩ hj)
  have hh_pos : 1 ≤ h := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hspec0 : min (k * √(m : ℝ)) ((2 ^ m : ℕ) : ℝ) ≤ (numBlocks k 0 : ℝ) := by
      simpa [h0] using hh_spec
    have hlt_pow : (numBlocks k 0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      exact (numBlocks_zero_lt_two_mul_sqrt hk).trans hkm
    have hlt_km : (numBlocks k 0 : ℝ) < k * √(m : ℝ) := by
      rcases hk.eq_or_lt with h1k | hk1
      · rw [← h1k]
        have h1le : 1 ≤ numBlocks 1 0 := by
          have hsq := sqrt_le_numBlocks_zero 1
          rw [Real.sqrt_one] at hsq
          exact_mod_cast hsq
        have hlt2 : numBlocks 1 0 < 2 := by
          have hlt := numBlocks_zero_lt_two_mul_sqrt (le_rfl : (1 : ℝ) ≤ 1)
          rw [Real.sqrt_one, mul_one] at hlt
          exact_mod_cast hlt
        have hnum0 : (numBlocks 1 0 : ℝ) = 1 := by
          exact_mod_cast (by omega : numBlocks 1 0 = 1)
        rw [hnum0, one_mul]
        linarith
      · have hsqrt_k : 1 < √k := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one hk1
        have hsqrt_k_pos : 0 < √k := by linarith
        have h2 : 2 < √k * √(m : ℝ) := by nlinarith
        have hmul : 2 * √k < k * √(m : ℝ) := by
          calc
            2 * √k = √k * 2 := mul_comm 2 √k
            _ < √k * (√k * √(m : ℝ)) := mul_lt_mul_of_pos_left h2 hsqrt_k_pos
            _ = (√k * √k) * √(m : ℝ) := by ring
            _ = k * √(m : ℝ) := by rw [Real.mul_self_sqrt hk_pos.le]
        exact (numBlocks_zero_lt_two_mul_sqrt hk).trans hmul
    exact (lt_min hlt_km hlt_pow).not_ge hspec0
  have hnum_h_lt : (numBlocks k h : ℝ) < 2 * k * √(m : ℝ) := by
    have hh_eq : h = (h - 1) + 1 := (Nat.sub_add_cancel hh_pos).symm
    rw [hh_eq, numBlocks_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hprev : (numBlocks k (h - 1) : ℝ) < k * √(m : ℝ) :=
      (hh_min (h - 1) (by omega)).trans_le (min_le_left _ _)
    linarith
  have hprob_h :
      (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) | 0 < internalEdgeCount m k h G} ≤
      1 / √(m : ℝ) := by
    rcases hh_le_L.eq_or_lt with hh_eq_L | hh_lt_L
    · have hempty :
          {G : SimpleGraph (Fin (2 ^ m)) | 0 < internalEdgeCount m k h G} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.le_zero]
        rw [hh_eq_L]
        exact internalEdgeCount_numLevels G hm_le
      rw [hempty, measureReal_empty]
      positivity
    · have hnum_h_ge : k * √(m : ℝ) ≤ (numBlocks k h : ℝ) := by
        have hlt_pow : (numBlocks k h : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
          have hlt_nat : numBlocks k h < 2 ^ m := by
            calc
              numBlocks k h < numBlocks k L := numBlocks_strictMono k hh_lt_L
              _ = 2 ^ m := hnum_L
          exact_mod_cast hlt_nat
        rcases min_cases (k * √(m : ℝ)) ((2 ^ m : ℕ) : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rwa [hmin] at hh_spec
        · rw [hmin] at hh_spec
          linarith
      set S_h : Finset (Sym2 (Fin (2 ^ m))) := sameBlockSym2 m k h
      set S_h' : Finset {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag} :=
        S_h.subtype (fun e ↦ ¬ e.IsDiag)
      have hcard_Sh : S_h'.card = S_h.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem
          (fun _ he ↦ not_isDiag_of_mem_sameBlockSym2 he)]
      let f : SimpleGraph (Fin (2 ^ m)) → ℝ :=
        fun G ↦ ∑ e ∈ S_h', SimpleGraph.graphEdgeIndicator e.1 G
      have hf_eq : ∀ G, f G = (internalEdgeCount m k h G : ℝ) := by
        intro G
        rw [internalEdgeCount_eq_card_filter_sameBlockSym2]
        have hfilt : G.edgeFinset.filter (· ∈ S_h) = S_h.filter (· ∈ G.edgeFinset) := by
          ext e; simp only [Finset.mem_filter]; exact and_comm
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        have hsub : (∑ e ∈ S_h, ((if e ∈ G.edgeFinset then 1 else 0 : ℕ) : ℝ)) =
            ∑ e ∈ S_h', ((if e.1 ∈ G.edgeFinset then 1 else 0 : ℕ) : ℝ) :=
          (Finset.sum_subtype_of_mem
            (fun e ↦ ((if e ∈ G.edgeFinset then 1 else 0 : ℕ) : ℝ))
            (fun _ he ↦ not_isDiag_of_mem_sameBlockSym2 he)).symm
        rw [hsub]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [SimpleGraph.graphEdgeIndicator_apply]
        simp [SimpleGraph.mem_edgeFinset]
      have hset_h : {G : SimpleGraph (Fin (2 ^ m)) | 0 < internalEdgeCount m k h G} =
          {G : SimpleGraph (Fin (2 ^ m)) | (1 : ℝ) ≤ f G} := by
        ext G
        simp only [Set.mem_ofPred_eq, hf_eq G]
        exact ⟨fun hG ↦ by exact_mod_cast hG, fun hG ↦ by exact_mod_cast hG⟩
      have hf_nonneg : 0 ≤ᵐ[G(Fin (2 ^ m), qI)] f :=
        Filter.Eventually.of_forall fun G ↦
          Finset.sum_nonneg fun e _ ↦ SimpleGraph.graphEdgeIndicator_nonneg e.1 G
      have hint_each : ∀ e ∈ S_h',
          Integrable (SimpleGraph.graphEdgeIndicator e.1) (G(Fin (2 ^ m), qI)) := fun e _ ↦
        Integrable.of_bound (SimpleGraph.measurable_graphEdgeIndicator e.1).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun G ↦ by
            rw [Real.norm_of_nonneg (SimpleGraph.graphEdgeIndicator_nonneg e.1 G)]
            exact SimpleGraph.graphEdgeIndicator_le_one e.1 G)
      have hf_int : Integrable f (G(Fin (2 ^ m), qI)) :=
        integrable_sum_of_mem S_h' hint_each
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (1 : ℝ)
      rw [one_mul, ← hset_h] at hmarkov
      have hf_mean : ∫ G, f G ∂G(Fin (2 ^ m), qI) = (qI : ℝ) * (S_h.card : ℝ) := by
        dsimp [f]
        rw [integral_sum_of_mem S_h' hint_each]
        simp_rw [SimpleGraph.integral_graphEdgeIndicator_binomialRandom]
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Sh, mul_comm]
      have hprob_le_div : (qI : ℝ) * (S_h.card : ℝ) ≤ k / (numBlocks k h : ℝ) :=
        prob_sameBlockSym2_le_div hq.1 hm_le hh_le_L
      have hdiv_le : k / (numBlocks k h : ℝ) ≤ 1 / √(m : ℝ) := by
        have h1 := div_le_div_of_nonneg_left hk_pos.le (by positivity : 0 < k * √(m : ℝ)) hnum_h_ge
        have h2 : k / (k * √(m : ℝ)) = 1 / √(m : ℝ) := by
          rw [div_eq_div_iff (by positivity) hm_sqrt_pos.ne']
          ring
        exact h1.trans_eq h2
      exact hmarkov.trans (hf_mean.le.trans (hprob_le_div.trans hdiv_le))
  set S_all : Finset {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag} := Finset.univ
  let w : {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag} → ℝ := fun e ↦
    ∑ j ∈ Finset.range h,
      if ∃ u : Fin (numBlocks k j), ∀ x ∈ e.1, x ∈ blockFinset m k j u then
        (numBlocks k j : ℝ)
      else 0
  have hw_nonneg : ∀ e ∈ S_all, 0 ≤ w e := fun e _ ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  set b : ℝ := 2 * k * √(m : ℝ)
  have hb_pos : 0 < b := by positivity
  have hw_le : ∀ e ∈ S_all, w e ≤ b := by
    intro e _
    have hsum_nat : ∑ j ∈ Finset.range h, numBlocks k j ≤ numBlocks k h := by
      have hsum : ∑ j ∈ Finset.range h, numBlocks k j =
          numBlocks k 0 * ∑ j ∈ Finset.range h, 2 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ numBlocks_eq_zero_mul k j
      have hgeom : ∑ j ∈ Finset.range h, 2 ^ j < 2 ^ h := by
        induction h with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have hnumh : numBlocks k h = numBlocks k 0 * 2 ^ h := numBlocks_eq_zero_mul k h
      rw [hsum, hnumh]
      exact Nat.mul_le_mul_left _ hgeom.le
    calc
      w e ≤ ∑ j ∈ Finset.range h, (numBlocks k j : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
      _ = ((∑ j ∈ Finset.range h, numBlocks k j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (numBlocks k h : ℝ) := by exact_mod_cast hsum_nat
      _ ≤ b := hnum_h_lt.le
  have hsum_ind : ∀ (F : Finset (Sym2 (Fin (2 ^ m)))) (_hF : ∀ e ∈ F, ¬ e.IsDiag),
      (∑ e ∈ S_all, if e.1 ∈ F then (1 : ℝ) else 0) = (F.card : ℝ) := by
    intro F hF
    let F' : Finset {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag} := F.subtype (fun e ↦ ¬ e.IsDiag)
    have hcard : F'.card = F.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem hF]
    have hfilt : S_all.filter (fun e : {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag} ↦ e.1 ∈ F) = F' := by
      ext e
      simp [S_all, F']
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hsum_G : ∀ G : SimpleGraph (Fin (2 ^ m)),
      ∑ e ∈ S_all, w e * SimpleGraph.graphEdgeIndicator e.1 G =
        ∑ j ∈ Finset.range h, (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ) := by
    intro G
    simp_rw [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [internalEdgeCount_eq_card_filter_sameBlockSym2]
    set F := G.edgeFinset.filter (· ∈ sameBlockSym2 m k j)
    have hF : ∀ e ∈ F, ¬ e.IsDiag :=
      fun _ he ↦ not_isDiag_of_mem_sameBlockSym2 (Finset.mem_filter.mp he).2
    have hterm : ∀ e : {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag},
        (if ∃ u : Fin (numBlocks k j), ∀ x ∈ e.1, x ∈ blockFinset m k j u then
          (numBlocks k j : ℝ) else 0) * SimpleGraph.graphEdgeIndicator e.1 G =
          (numBlocks k j : ℝ) * (if e.1 ∈ F then (1 : ℝ) else 0) := by
      intro e
      rw [SimpleGraph.graphEdgeIndicator_apply]
      simp only [F, Finset.mem_filter, SimpleGraph.mem_edgeFinset, mem_sameBlockSym2_iff]
      by_cases hu : ∃ u : Fin (numBlocks k j), ∀ x ∈ e.1, x ∈ blockFinset m k j u <;>
        by_cases he : e.1 ∈ G.edgeSet <;>
        simp [he, e.2]
    simp_rw [hterm, ← Finset.mul_sum, hsum_ind F hF]
  have hsum_w : ∑ e ∈ S_all, w e =
      ∑ j ∈ Finset.range h, (numBlocks k j : ℝ) * (#(sameBlockSym2 m k j) : ℝ) := by
    simp_rw [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ e : {e : Sym2 (Fin (2 ^ m)) // ¬ e.IsDiag},
        (if ∃ u : Fin (numBlocks k j), ∀ x ∈ e.1, x ∈ blockFinset m k j u then
          (numBlocks k j : ℝ) else 0) =
          (numBlocks k j : ℝ) * (if e.1 ∈ sameBlockSym2 m k j then (1 : ℝ) else 0) := by
      intro e
      simp only [mem_sameBlockSym2_iff]
      by_cases hu : ∃ u : Fin (numBlocks k j), ∀ x ∈ e.1, x ∈ blockFinset m k j u <;>
        simp [e.2]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum_ind (sameBlockSym2 m k j) (fun _ he ↦ not_isDiag_of_mem_sameBlockSym2 he)]
  have hmean_le : (qI : ℝ) * ∑ e ∈ S_all, w e ≤ k * (m : ℝ) := by
    rw [hsum_w, Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range h, (qI : ℝ) * ((numBlocks k j : ℝ) * (#(sameBlockSym2 m k j) : ℝ))
          = ∑ j ∈ Finset.range h, (numBlocks k j : ℝ) * (q * (#(sameBlockSym2 m k j) : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (q : ℝ) * _ = _
            ring
      _ ≤ ∑ _j ∈ Finset.range h, k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact numBlocks_mul_prob_sameBlockSym2_le hq.1 hm_le (hj.le.trans hh_le_L)
      _ = (h : ℝ) * k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (m : ℝ) * k := by
            have hm_L : L ≤ m := Nat.sub_le m (baseBlockExp k)
            have hh_m : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh_le_L.trans hm_L
            exact mul_le_mul_of_nonneg_right hh_m hk_pos.le
      _ = k * (m : ℝ) := mul_comm _ _
  set V_bound : ℝ := b * (k * (m : ℝ))
  have hV_pos : 0 < V_bound := by positivity
  have hV : (qI : ℝ) * ∑ e ∈ S_all, w e ^ 2 ≤ V_bound := by
    have hsq : ∑ e ∈ S_all, w e ^ 2 ≤ b * ∑ e ∈ S_all, w e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw_le e he) (hw_nonneg e he)
    calc
      (qI : ℝ) * ∑ e ∈ S_all, w e ^ 2
          ≤ (qI : ℝ) * (b * ∑ e ∈ S_all, w e) :=
            mul_le_mul_of_nonneg_left hsq (unitInterval.nonneg qI)
      _ = b * ((qI : ℝ) * ∑ e ∈ S_all, w e) := by ring
      _ ≤ b * (k * (m : ℝ)) := mul_le_mul_of_nonneg_left hmean_le hb_pos.le
  set t : ℝ := 2 * k * (m : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hbern := SimpleGraph.binomialRandom_real_sum_weight_ge_le_exp_bernstein
    qI S_all w hw_nonneg hw_le hb_pos hV ht_nonneg
  have hexp_eq : -t ^ 2 / (2 * V_bound + 2 / 3 * b * t) = -(3 / 5 : ℝ) * √(m : ℝ) := by
    have hm_sq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
    have hden_pos : 0 < 2 * V_bound + 2 / 3 * b * t := by positivity
    rw [div_eq_iff hden_pos.ne']
    dsimp [t, V_bound, b]
    calc
      -(2 * k * (m : ℝ)) ^ 2
          = -(4 : ℝ) * k ^ 2 * ((m : ℝ) * (m : ℝ)) := by ring
      _ = -(4 : ℝ) * k ^ 2 * ((√(m : ℝ) * √(m : ℝ)) * (m : ℝ)) := by rw [hm_sq]
      _ = -(3 / 5 : ℝ) * √(m : ℝ) *
            (2 * (2 * k * √(m : ℝ) * (k * (m : ℝ))) +
              2 / 3 * (2 * k * √(m : ℝ)) * (2 * k * (m : ℝ))) := by ring
  rw [hexp_eq] at hbern
  have hunion_sub :
      {G : SimpleGraph (Fin (2 ^ m)) |
        3 * k * (m : ℝ) < ∑ j ∈ Finset.range L,
          (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)} ⊆
      {G : SimpleGraph (Fin (2 ^ m)) | 0 < internalEdgeCount m k h G} ∪
      {G : SimpleGraph (Fin (2 ^ m)) |
        (qI : ℝ) * (∑ e ∈ S_all, w e) + t ≤
          ∑ e ∈ S_all, w e * SimpleGraph.graphEdgeIndicator e.1 G} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hG ⊢
    by_cases hhG : 0 < internalEdgeCount m k h G
    · exact Or.inl hhG
    · right
      have hh0 : internalEdgeCount m k h G = 0 := Nat.eq_zero_of_not_pos hhG
      have htail0 : ∑ j ∈ Finset.Ico h L,
          (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hj_le : internalEdgeCount m k j G ≤ internalEdgeCount m k h G :=
          internalEdgeCount_antitone_le G hj.1 hj.2.le hm_le
        have hj0 : internalEdgeCount m k j G = 0 := by omega
        simp [hj0]
      have hsplit : ∑ j ∈ Finset.range L,
          (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ) =
          ∑ e ∈ S_all, w e * SimpleGraph.graphEdgeIndicator e.1 G := by
        rw [← Finset.sum_range_add_sum_Ico _ hh_le_L, htail0, add_zero, hsum_G]
      rw [hsplit] at hG
      linarith
  have hprob_union :
      (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) |
          3 * k * (m : ℝ) < ∑ j ∈ Finset.range L,
            (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)} ≤
      (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) | 0 < internalEdgeCount m k h G} +
      (G(Fin (2 ^ m), qI)).real
        {G : SimpleGraph (Fin (2 ^ m)) |
          (qI : ℝ) * (∑ e ∈ S_all, w e) + t ≤
            ∑ e ∈ S_all, w e * SimpleGraph.graphEdgeIndicator e.1 G} :=
    (measureReal_mono hunion_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact hprob_union.trans (add_le_add hprob_h hbern)

end ComponentBounds

/-! ### Typical-Graph Probability Bound and Asymptotic Convergence -/

section TypicalLimit

/-- **Combined explicit upper bound on non-typicality**: for `k = q * C(2 ^ m, 2) ≥ 1`, `m ≥ 4`,
and `2 * √k < 2 ^ m`, the probability that `G(Fin (2 ^ m), q)` is not `typicalEps k`-typical is
bounded by the sum of the four component tail estimates. -/
theorem prob_not_isTypicalGraph_le (m : ℕ) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hk : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hm : 4 ≤ m)
    (hkm : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ)) :
    let qI : unitInterval := ⟨q, hq⟩
    let k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
    (G(Fin (2 ^ m), qI)).real {G : SimpleGraph (Fin (2 ^ m)) |
        ¬ IsTypicalGraph m q (typicalEps k) G} ≤
      2 * Real.exp (-k ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √k) +
        4 * √k * (Real.exp 1 / 8) ^ (24 * √k) +
        (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ))) := by
  classical
  dsimp only
  set qI : unitInterval := ⟨q, hq⟩
  set k : ℝ := q * ((2 ^ m : ℕ).choose 2 : ℝ)
  let E₁ : Set (SimpleGraph (Fin (2 ^ m))) :=
    {G | ¬ ((1 - typicalEps k) * k ≤ (#G.edgeFinset : ℝ) ∧
      (#G.edgeFinset : ℝ) ≤ (1 + typicalEps k) * k)}
  let E₂ : Set (SimpleGraph (Fin (2 ^ m))) :=
    {G | 3 * √k < (internalEdgeCount m k 0 G : ℝ)}
  let E₃ : Set (SimpleGraph (Fin (2 ^ m))) :=
    {G | ∃ j ∈ Finset.Iic (numLevels m k), 24 * √k < (maxCrossingDegree m k j G : ℝ)}
  let E₄ : Set (SimpleGraph (Fin (2 ^ m))) :=
    {G | 3 * k * (m : ℝ) < ∑ j ∈ Finset.range (numLevels m k),
      (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)}
  have hsub : {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m q (typicalEps k) G} ⊆
      E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hG ⊢
    rw [isTypicalGraph_iff] at hG
    change (((1 - typicalEps k) * k ≤ (#G.edgeFinset : ℝ) ∧
        (#G.edgeFinset : ℝ) ≤ (1 + typicalEps k) * k) ∧
      (internalEdgeCount m k 0 G : ℝ) ≤ 3 * √k ∧
      (∀ j ≤ numLevels m k, (maxCrossingDegree m k j G : ℝ) ≤ 24 * √k) ∧
      (∑ j ∈ Finset.range (numLevels m k),
        (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)) ≤ 3 * k * (m : ℝ)) →
      False at hG
    by_cases h1 : (1 - typicalEps k) * k ≤ (#G.edgeFinset : ℝ) ∧
        (#G.edgeFinset : ℝ) ≤ (1 + typicalEps k) * k
    · by_cases h2 : (internalEdgeCount m k 0 G : ℝ) ≤ 3 * √k
      · by_cases h3 : ∀ j ≤ numLevels m k, (maxCrossingDegree m k j G : ℝ) ≤ 24 * √k
        · by_cases h4 : (∑ j ∈ Finset.range (numLevels m k),
              (numBlocks k j : ℝ) * (internalEdgeCount m k j G : ℝ)) ≤ 3 * k * (m : ℝ)
          · exact (hG ⟨h1, h2, h3, h4⟩).elim
          · right
            exact lt_of_not_ge h4
        · left; right
          simp only [not_forall, not_le] at h3
          rcases h3 with ⟨j, hj, hmax⟩
          exact ⟨j, Finset.mem_Iic.mpr hj, hmax⟩
      · left; left; right
        exact lt_of_not_ge h2
    · left; left; left
      exact h1
  have hb1 := prob_edgeCount_not_mem_Icc_le m q hq hk
  have hb2 := prob_baseInternalEdges_gt_le m q hq hk hkm
  have hb3 := prob_maxCrossingDegree_gt_le m q hq hk (by omega) hkm
  have hb4 := prob_weightedInternalEdges_gt_le m q hq hk hm hkm
  have hunion :
      (G(Fin (2 ^ m), qI)).real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤
        (G(Fin (2 ^ m), qI)).real E₁ + (G(Fin (2 ^ m), qI)).real E₂ +
          (G(Fin (2 ^ m), qI)).real E₃ + (G(Fin (2 ^ m), qI)).real E₄ := by
    have u12 : (G(Fin (2 ^ m), qI)).real (E₁ ∪ E₂) ≤
        (G(Fin (2 ^ m), qI)).real E₁ + (G(Fin (2 ^ m), qI)).real E₂ :=
      measureReal_union_le E₁ E₂
    have u123 : (G(Fin (2 ^ m), qI)).real (E₁ ∪ E₂ ∪ E₃) ≤
        (G(Fin (2 ^ m), qI)).real E₁ + (G(Fin (2 ^ m), qI)).real E₂ +
          (G(Fin (2 ^ m), qI)).real E₃ :=
      (measureReal_union_le (E₁ ∪ E₂) E₃).trans (add_le_add u12 le_rfl)
    exact (measureReal_union_le (E₁ ∪ E₂ ∪ E₃) E₄).trans (add_le_add u123 le_rfl)
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hunion).trans
    (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)

/-- **Vanishing non-typicality probability**: if `kbar m = q m * C(2 ^ m, 2)` satisfies
`kbar m → ∞` and `kbar m = o((2 ^ m) ^ 2)`, then the probability that `G(Fin (2 ^ m), q m)` fails
to be `typicalEps (kbar m)`-typical tends to `0`. -/
theorem tendsto_prob_not_isTypicalGraph_zero (q : ℕ → ℝ)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ))
      Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)) (fun m ↦ ((2 ^ m : ℕ) : ℝ) ^ 2)) :
    let kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
    Filter.Tendsto (fun m ↦ (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
      {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m (q m) (typicalEps (kbar m)) G})
      Filter.atTop (nhds 0) := by
  dsimp only
  set kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
  have hsqrt_k : Filter.Tendsto (fun m ↦ √(kbar m)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_top).congr
      fun m ↦ (Real.sqrt_eq_rpow (kbar m)).symm
  have ht1 : Filter.Tendsto (fun m ↦ 2 * Real.exp (-(kbar m) ^ (1 / 3 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m ↦ (kbar m) ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hk_top
    have harg : Filter.Tendsto (fun m ↦ -(kbar m) ^ (1 / 3 : ℝ) / 3)
        Filter.atTop Filter.atBot := by
      have heq : (fun m ↦ -(kbar m) ^ (1 / 3 : ℝ) / 3) =
          fun m ↦ (-(1 / 3 : ℝ)) * (kbar m) ^ (1 / 3 : ℝ) := by
        ext m; ring
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hpow
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp harg)
  have ht2 : Filter.Tendsto (fun m ↦ (Real.exp 1 / 3) ^ (3 * √(kbar m)))
      Filter.atTop (nhds 0) := by
    have hr0 : (-1 : ℝ) < Real.exp 1 / 3 := by
      have := Real.exp_pos 1
      linarith
    have hr1 : Real.exp 1 / 3 < 1 := by
      have := Real.exp_one_lt_three
      linarith
    have h3 : Filter.Tendsto (fun m ↦ 3 * √(kbar m)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt_k
    exact (tendsto_rpow_atTop_of_base_lt_one (Real.exp 1 / 3) hr0 hr1).comp h3
  have ht3 : Filter.Tendsto (fun m ↦ 4 * √(kbar m) * (Real.exp 1 / 8) ^ (24 * √(kbar m)))
      Filter.atTop (nhds 0) := by
    set r : ℝ := Real.exp 1 / 8
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := by
      dsimp [r]
      linarith [Real.exp_one_lt_three]
    set c : ℝ := -24 * Real.log r
    have hc_pos : 0 < c := by
      have hlog : Real.log r < 0 := Real.log_neg hr_pos hr_lt
      linarith
    have hlim : Filter.Tendsto (fun x : ℝ ↦ 4 * (x ^ (1 : ℝ) * Real.exp (-c * x)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc_pos)
    have hlim' : Filter.Tendsto (fun x : ℝ ↦ 4 * x * r ^ (24 * x)) Filter.atTop (nhds 0) := by
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_one]
      have hexp : Real.exp (-c * x) = r ^ (24 * x) := by
        rw [Real.rpow_def_of_pos hr_pos]
        congr 1
        dsimp [c]
        ring
      rw [hexp]
      ring
    exact hlim'.comp hsqrt_k
  have hsqrt_m : Filter.Tendsto (fun m : ℕ ↦ √(m : ℝ)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun m ↦ (Real.sqrt_eq_rpow (m : ℝ)).symm
  have ht4 : Filter.Tendsto (fun m : ℕ ↦ 1 / √(m : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      hsqrt_m.inv_tendsto_atTop
    simpa only [one_div] using hinv
  have ht5 : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hsqrt_m)
  have ht_sum : Filter.Tendsto
      (fun m ↦ 2 * Real.exp (-(kbar m) ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √(kbar m)) +
        4 * √(kbar m) * (Real.exp 1 / 8) ^ (24 * √(kbar m)) +
        (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using ((ht1.add ht2).add ht3).add (ht4.add ht5)
  have hev_littleO : ∀ᶠ m in Filter.atTop,
      ‖kbar m‖ ≤ (1 / 8 : ℝ) * ‖((2 ^ m : ℕ) : ℝ) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hk_littleO (by norm_num)
  have hev_bound : ∀ᶠ m in Filter.atTop,
      (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
        {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m (q m) (typicalEps (kbar m)) G} ≤
      2 * Real.exp (-(kbar m) ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √(kbar m)) +
        4 * √(kbar m) * (Real.exp 1 / 8) ^ (24 * √(kbar m)) +
        (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ))) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, Filter.eventually_ge_atTop 4, hev_littleO]
      with m hm_k hm_4 hm_o
    have hk_nn : 0 ≤ kbar m := by linarith
    rw [Real.norm_of_nonneg hk_nn, Real.norm_of_nonneg (sq_nonneg _)] at hm_o
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h4k_lt : 4 * kbar m < (2 ^ m : ℝ) ^ 2 := by
      have hm_o' : kbar m ≤ (1 / 8 : ℝ) * (2 ^ m : ℝ) ^ 2 := by
        simpa using hm_o
      have hsq_pos : (0 : ℝ) < (2 ^ m : ℝ) ^ 2 := sq_pos_of_pos hpow_pos
      linarith
    have hkm : 2 * √(kbar m) < (2 ^ m : ℝ) := by
      have hsqrt_lt : √(4 * kbar m) < √((2 ^ m : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) h4k_lt
      have hlhs : √(4 * kbar m) = 2 * √(kbar m) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      have hrhs : √((2 ^ m : ℝ) ^ 2) = (2 ^ m : ℝ) := Real.sqrt_sq hpow_pos.le
      rwa [hlhs, hrhs] at hsqrt_lt
    exact prob_not_isTypicalGraph_le m (q m) (hq m) hm_k hm_4 hkm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_sum
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_bound

/-- **High-probability typicality**: if `kbar m = q m * C(2 ^ m, 2)` satisfies
`kbar m → ∞` and `kbar m = o((2 ^ m) ^ 2)`, then `G(Fin (2 ^ m), q m)` is
`typicalEps (kbar m)`-typical with probability tending to `1`. -/
theorem tendsto_prob_isTypicalGraph_one (q : ℕ → ℝ)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ))
      Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)) (fun m ↦ ((2 ^ m : ℕ) : ℝ) ^ 2)) :
    let kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
    Filter.Tendsto (fun m ↦ (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
      {G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G})
      Filter.atTop (nhds 1) := by
  dsimp only
  set kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
  have hnot := tendsto_prob_not_isTypicalGraph_zero q hq hk_top hk_littleO
  dsimp only at hnot
  have hcomp :
      (fun m ↦ (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
        {G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G}) =
      fun m ↦ 1 - (G(Fin (2 ^ m), ⟨q m, hq m⟩)).real
        {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m (q m) (typicalEps (kbar m)) G} := by
    ext m
    have hcompl :
        {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m (q m) (typicalEps (kbar m)) G} =
        ({G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G})ᶜ :=
      rfl
    have hmeas : MeasurableSet
        {G : SimpleGraph (Fin (2 ^ m)) | IsTypicalGraph m (q m) (typicalEps (kbar m)) G} :=
      (Set.toFinite _).measurableSet
    rw [hcompl, measureReal_compl hmeas, probReal_univ]
    ring
  rw [hcomp]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

/-- Joint non-vacuity witness on `m = 4` (`16` vertices) with edge probability `q = 1 / 15`
(`k = 8`): verifies `q ∈ [0, 1]`, `1 ≤ k`, `2 * √k < 2 ^ 4`, `typicalEps 8 = 1 / 2`, and the
explicit non-typicality upper bound of `prob_not_isTypicalGraph_le`. -/
theorem example_typical_regime_witness :
    let q : ℝ := 1 / 15
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let k : ℝ := q * ((2 ^ 4 : ℕ).choose 2 : ℝ)
    k = 8 ∧
    typicalEps k = 1 / 2 ∧
    1 ≤ k ∧
    2 * √k < (2 ^ 4 : ℝ) ∧
    (G(Fin (2 ^ 4), ⟨q, hq⟩)).real {G : SimpleGraph (Fin (2 ^ 4)) |
        ¬ IsTypicalGraph 4 q (typicalEps k) G} ≤
      2 * Real.exp (-k ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √k) +
        4 * √k * (Real.exp 1 / 8) ^ (24 * √k) +
        (1 / √(4 : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(4 : ℝ))) := by
  intro q hq k
  have hk_eq : k = 8 := by
    have hchoose : Nat.choose 16 2 = 120 := by decide
    dsimp [k, q]
    rw [hchoose]
    norm_num
  have heps : typicalEps k = 1 / 2 := by
    rw [hk_eq, typicalEps_eq_of_one_le (by norm_num)]
    calc
      (8 : ℝ) ^ (-(1 / 3 : ℝ)) = ((2 : ℝ) ^ (3 : ℕ)) ^ (-(1 / 3 : ℝ)) := by norm_num
      _ = (2 : ℝ) ^ ((3 : ℕ) * -(1 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have hk1 : 1 ≤ k := by rw [hk_eq]; norm_num
  have hkm : 2 * √k < (2 ^ 4 : ℝ) := by
    rw [hk_eq]
    have hsq : √(8 : ℝ) < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  exact ⟨hk_eq, heps, hk1, hkm, prob_not_isTypicalGraph_le 4 q hq hk1 le_rfl hkm⟩

end TypicalLimit

end Papers.arxiv_2609_33704

end
