module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandUpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised Upper Bounds: Constant Approximation, Vertex Cover, and Long Rounds

Formalizes Sections 4.4–4.5 (`k-round-ub.tex`) of "Bipartite Matching with Few Rounds of Demand
Queries" (`arXiv:2610.18777`):

- `indep_nbr_greedy_constant_approx` (`ub:thm:constant-approximation`): `(2 + ε)`-approximate
  matching with failure probability `≤ exp(-Ω_ε(k²)) = n^{-ω(1)}` in `⌈2 log n / log log n⌉` rounds
  using `n` demand queries per round.
- `rand_vertex_cover_approx` (`ub:cor:vertex-cover`): `(2 + ε)`-approximate minimum vertex cover
  with high probability in `⌈2 log n / log log n⌉ + 1` rounds using `≤ n` demand queries per round.
- `single_edge_obstruction` (`prop:single-edge-obstruction`): single-edge distribution upper bound
  for any randomised demand-query algorithm.
- `long_rounds_small_budget` (`ub:thm:long-rounds`): tight expected-size tradeoff
  `Θ(max {1, n / (k q)})` for `1 ≤ q ≤ n` and `k ≥ 2 log(n + 1)`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

section ConstantApproximation

/-- **Theorem `ub:thm:constant-approximation`** (`k-round-ub.tex:477`):
for every fixed `ε > 0` and every `c > 0`, for all sufficiently large `n`, setting
`k := ⌈2 log n / log log n⌉`, the one-sample independent-neighbour greedy algorithm (`q = n`)
returns a `(2 + ε)`-approximate maximum matching with failure probability at most
`exp(-c_ε * k²)` (where `c_ε = ε / (8 (2 + ε))`), which is at most `n ^ (-c)`. -/
theorem indep_nbr_greedy_constant_approx {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      ∀ (hn1 : 1 ≤ n) (G : BipartiteGraph n),
        1 - (indepNbrGreedyHigh (k := k) hn1 le_rfl).probMatchingGe G
            ((maxMatchingSize G : ℝ) / (2 + ε)) ≤
          Real.exp (-(ε / (8 * (2 + ε))) * (k : ℝ) ^ 2) ∧
        Real.exp (-(ε / (8 * (2 + ε))) * (k : ℝ) ^ 2) ≤ (n : ℝ) ^ (-c) := by
  classical
  set cε : ℝ := ε / (8 * (2 + ε))
  have hcε : 0 < cε := by positivity
  set M : ℝ := max (max (4 / ε) (c / cε)) (max ε 1)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right ε 1) (le_max_right _ _))
  obtain ⟨N₀, hN₀⟩ := log_div_loglog_asymptotics hMpos.le
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hk1, hk_div, hk2_ge, hpow2, _⟩ := hN₀ n hnN
  dsimp only
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  intro hn1 G
  -- First prove the `exp(-c_ε * k²) ≤ n^(-c)` tail comparison.
  have htail_nc : Real.exp (-cε * (k : ℝ) ^ 2) ≤ (n : ℝ) ^ (-c) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    have hcM : c / cε ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : c * Real.log n ≤ cε * (k : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hk2_ge hcε.le
      have hcc : c ≤ cε * M := (div_le_iff₀ hcε).mp hcM |>.trans (le_of_eq (mul_comm _ _))
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      nlinarith
    linarith
  refine ⟨?_, htail_nc⟩
  set μ : ℝ := (maxMatchingSize G : ℝ)
  have ht1 : n / n = 1 := Nat.div_self hn1
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin (n / n) ↦ uniformOfFintype (Equiv.Perm (Fin n))
  set X : HighTape n k (n / n) → ℝ :=
    runStepSum (highStepUpd hn1 G) (highStepVal hn1 G) (GreedyState.init n)
  set A : HighTape n k (n / n) → ℝ :=
    runStepComp p (highStepUpd hn1 G) (highStepVal hn1 G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((highStateAt hn1 G ω (k * n) le_rfl).M.card : ℝ) :=
    highStepSum_eq_card hn1 G
  have hprob_eq : 1 - (indepNbrGreedyHigh (k := k) hn1 le_rfl).probMatchingGe G (μ / (2 + ε)) =
      pmfProb (pi p) {ω | X ω < μ / (2 + ε)} := by
    rw [RandDemandAlg.probMatchingGe_eq, indepNbrGreedyHigh_dist]
    have hcomp := pmfProb_compl (pi p) {ω | X ω < μ / (2 + ε)}
    have hset : ({ω | X ω < μ / (2 + ε)} : Set (HighTape n k (n / n)))ᶜ =
        {ω | μ / (2 + ε) ≤ (validMatchingSize G
          (((indepNbrGreedyHigh (k := k) hn1 le_rfl).alg ω).eval G) : ℝ)} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, indepNbrGreedyHigh_alg]
      rw [DetDemandAlg.eval_weakenBudget]
      have h0 : highStateAt hn1 G ω (0 * n) (by omega) = GreedyState.init n := by
        simpa using highStateAt_zero hn1 G ω (by omega)
      rw [← h0, highDetAlgCore_eval_eq_highStateAt hn1 G ω k 0 (Nat.zero_add k),
        validMatchingSize_eq_card (highStateAt_inv hn1 G ω (k * n) le_rfl).1, ← hX_eq ω]
    rw [hset] at hcomp
    linarith
  rw [hprob_eq]
  -- Apply `pmfProb_le_exp_neg_of_mgf` on the failure event `{ω | X ω < μ / (2 + ε)}`.
  have hmgf := pmfExpect_exp_neg_runStepSum_le_one p (highStepUpd hn1 G) (highStepVal hn1 G)
    (fun j st πs ↦ highStepVal_zero_or_one hn1 G j st πs) (GreedyState.init n) 1
  have hmgf' : pmfExpect (pi p) (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) ≤ 1 := by
    simpa [X, A, neg_one_mul] using hmgf
  have hgoal := pmfProb_le_exp_neg_of_mgf (pi p) X A hmgf' {ω | X ω < μ / (2 + ε)}
    (c := cε * (k : ℝ) ^ 2) fun ω hω ↦ ?_
  · simpa [neg_mul] using hgoal
  -- Show on `{X < μ / (2 + ε)}`: `A ≥ 4 X` and `A ≥ (ε / (2 (2 + ε))) k²`, hence
  -- `-X + (1 - e⁻¹) A ≥ (1/4) A ≥ cε k²`.
  have hXlt : X ω < μ / (2 + ε) := hω
  have hXnn : 0 ≤ X ω := by rw [hX_eq ω]; exact Nat.cast_nonneg _
  have hμpos : 0 < μ := by
    have : 0 < μ / (2 + ε) := lt_of_le_of_lt hXnn hXlt
    exact (div_pos_iff_of_pos_right (by linarith)).mp this
  -- Every round adds an edge on `{X < μ / (2 + ε)}`, so `X ≥ k` and `μ > (2 + ε) k`.
  have h2Xlt : 2 * (highStateAt hn1 G ω (k * n) le_rfl).M.card < maxMatchingSize G := by
    have h1 : 2 * X ω < μ := by
      have : X ω * (2 + ε) < μ := (lt_div_iff₀ (by linarith)).mp hXlt
      nlinarith
    rw [hX_eq ω] at h1
    dsimp only [μ] at h1
    exact_mod_cast h1
  have hXge_k : (k : ℝ) ≤ X ω := by
    have hcard_aux : ∀ (t' : ℕ) (_ : t' = 1) (ω' : HighTape n k t'),
        2 * (highStateAt hn1 G ω' (k * n) le_rfl).M.card < maxMatchingSize G →
        k ≤ (highStateAt hn1 G ω' (k * n) le_rfl).M.card := by
      rintro _ rfl
      exact highStateAt_card_ge_rounds_of_lt_half_opt hn1 G
    have hcard : k ≤ (highStateAt hn1 G ω (k * n) le_rfl).M.card :=
      hcard_aux (n / n) ht1 ω h2Xlt
    rw [hX_eq ω]; exact_mod_cast hcard
  have hμ_gt : (2 + ε) * (k : ℝ) < μ := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 + ε)).mp (lt_of_le_of_lt hXge_k hXlt)
    linarith
  have hprog := (indep_nbr_progress_high hn1 hk1 (by omega : 1 ≤ n / n) G ω).2.1 ht1
  rw [← hX_eq ω] at hprog
  have hXleμ : X ω ≤ μ := by
    rw [hX_eq ω]
    dsimp only [μ]
    exact_mod_cast card_le_maxMatchingSize_of_isMatching
      (highStateAt_inv hn1 G ω (k * n) le_rfl).1
  have hμ_sub : (ε / (2 + ε)) * μ ≤ max (μ - 2 * X ω) 0 := by
    refine le_max_of_le_left ?_
    have h1 : 2 * X ω ≤ 2 * (μ / (2 + ε)) := by linarith
    have heq_sub : μ - 2 * (μ / (2 + ε)) = (ε / (2 + ε)) * μ := by field_simp; ring
    linarith
  have hA_lb : (ε / (2 + ε)) * (k : ℝ) * (μ / (μ + 1) ^ ((1 : ℝ) / k)) ≤ A ω := by
    have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ (μ + 1) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    calc
      (ε / (2 + ε)) * (k : ℝ) * (μ / (μ + 1) ^ ((1 : ℝ) / k))
          = (k : ℝ) * ((ε / (2 + ε)) * μ) / (μ + 1) ^ ((1 : ℝ) / k) := by ring
      _ ≤ (k : ℝ) * max (μ - 2 * X ω) 0 / (μ + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_sub (Nat.cast_nonneg k))
          (by positivity)
      _ ≤ (k : ℝ) * max (μ - 2 * X ω) 0 / (X ω + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by linarith) _) hpow_le
      _ ≤ A ω := hprog
  -- Lower bound `A ≥ 4 X`:
  have hμle_n : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
  have hA_ge_4X : 4 * X ω ≤ A ω := by
    have h4ε : 4 / ε ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hk_n1 : 4 / ε ≤ (k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k) := h4ε.trans hk_div
    have hpow_n : (μ + 1) ^ ((1 : ℝ) / k) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h1 : 4 * (μ / (2 + ε)) ≤ (ε / (2 + ε)) * (k : ℝ) * (μ / (μ + 1) ^ ((1 : ℝ) / k)) := by
      have h2 : 4 ≤ ε * ((k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k)) := by
        have := mul_le_mul_of_nonneg_left hk_n1 hε.le
        have hL : ε * (4 / ε) = 4 := by field_simp
        linarith
      have h3 : (k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ (k : ℝ) / (μ + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Real.rpow_pos_of_pos (by linarith) _) hpow_n
      have h4 : 4 ≤ ε * ((k : ℝ) / (μ + 1) ^ ((1 : ℝ) / k)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hε.le)
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ μ / (2 + ε) by positivity)
      have hR : ε * ((k : ℝ) / (μ + 1) ^ ((1 : ℝ) / k)) * (μ / (2 + ε)) =
          (ε / (2 + ε)) * (k : ℝ) * (μ / (μ + 1) ^ ((1 : ℝ) / k)) := by ring
      linarith
    linarith
  -- Lower bound `A ≥ (ε / (2 (2 + ε))) k²`:
  have hA_ge_k2 : (ε / (2 * (2 + ε))) * (k : ℝ) ^ 2 ≤ A ω := by
    have hmono := div_add_one_rpow_mono hk1 (show 0 < (2 + ε) * (k : ℝ) by positivity) hμ_gt.le
    have hεM : ε ≤ M := le_trans (le_max_left ε 1) (le_max_right _ _)
    have hpow_le2 : ((2 + ε) * (k : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)).trans hpow2
    have hdiv_ge : (k : ℝ) / 2 ≤ ((2 + ε) * (k : ℝ)) / ((2 + ε) * (k : ℝ) + 1) ^ ((1 : ℝ) / k) := by
      calc
        (k : ℝ) / 2 ≤ ((2 + ε) * (k : ℝ)) / 2 :=
          div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
        _ ≤ ((2 + ε) * (k : ℝ)) / ((2 + ε) * (k : ℝ) + 1) ^ ((1 : ℝ) / k) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
            hpow_le2
    have hfrac_ge : (k : ℝ) / 2 ≤ μ / (μ + 1) ^ ((1 : ℝ) / k) := hdiv_ge.trans hmono
    have hmul := mul_le_mul_of_nonneg_left hfrac_ge (show 0 ≤ (ε / (2 + ε)) * (k : ℝ) by positivity)
    have hL : (ε / (2 + ε)) * (k : ℝ) * ((k : ℝ) / 2) = (ε / (2 * (2 + ε))) * (k : ℝ) ^ 2 := by
      field_simp
    linarith
  have he1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    rw [Real.exp_neg 1]; exact one_sub_inv_exp_ge_half
  have hA_nn : 0 ≤ A ω := by linarith
  have h1 : (1 / 4 : ℝ) * A ω ≤ -X ω + (1 - Real.exp (-1)) * A ω := by nlinarith
  have h2 : cε * (k : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * A ω := by
    dsimp only [cε]
    have heq : (1 / 4 : ℝ) * ((ε / (2 * (2 + ε))) * (k : ℝ) ^ 2) =
        ε / (8 * (2 + ε)) * (k : ℝ) ^ 2 := by field_simp; ring
    linarith
  linarith

/-- One-round post-processing `DetDemandAlg` that takes the final state `stFin` after `k` rounds of
one-sample greedy, queries every `u : Fin n` preferring `stFin.R` first, collects all `u ∈ stFin.L`
whose response lies in `stFin.R`, and outputs `V(M) ∪ U`. -/
private noncomputable def vertexCoverPostAlg {n k : ℕ} (hn : 1 ≤ n) (ω : HighTape n k 1) :
    (rem r : ℕ) → (hsum : r + rem = k) → GreedyState n →
      DetDemandAlg n (VertexCover (Fin n) (Fin n)) (rem + 1) n
  | 0, _, _, st =>
      let queries : List (DemandQuery n) :=
        (List.finRange n).map fun u ↦ ⟨u, prefPerm st.R (Equiv.refl _)⟩
      .step queries (by simp [queries]) fun ans ↦
        let U : Finset (Fin n) :=
          st.L.filter fun u ↦
            (match ans ⟨u.1, by simp [queries]⟩ with
            | some v => decide (v ∈ st.R)
            | none => false) = true
        .done ⟨st.M.image Prod.fst ∪ U, st.M.image Prod.snd⟩
  | rem + 1, r, hsum, st =>
      let queries : List (DemandQuery n) :=
        (List.finRange n).map fun u ↦
          ⟨u, prefPerm st.R (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ ⟨0, Nat.zero_lt_one⟩)⟩
      .step queries (by simp [queries]) fun ans ↦
        let sampsOf (u : Fin n) : Fin 1 → Option (Fin n) := fun _ ↦
          match ans ⟨u.1, by simp [queries]⟩ with
          | some v => if v ∈ st.R then some v else none
          | none => none
        let stEnd : GreedyState n :=
          (List.finRange n).foldl (fun acc u ↦
            if u ∈ acc.L then
              match firstAvail acc.R (sampsOf u) with
              | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
        vertexCoverPostAlg hn ω rem (r + 1) (by omega) ⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩

/-- Exact evaluation of `vertexCoverPostAlg`: produces the vertex cover `V(M_final) ∪ U` where
`U = {u ∈ L_final | N_{R_final}(u) ≠ ∅}`. -/
private lemma vertexCoverPostAlg_eval {n k : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k 1) :
    ∀ (rem r : ℕ) (hsum : r + rem = k),
      (vertexCoverPostAlg hn ω rem r hsum (highStateAt hn G ω (r * n) (by nlinarith))).eval G =
        let stFin := highStateAt hn G ω (k * n) le_rfl
        let U : Finset (Fin n) :=
          stFin.L.filter fun u ↦ (leftNeighborsIn G stFin.R u).Nonempty
        ⟨stFin.M.image Prod.fst ∪ U, stFin.M.image Prod.snd⟩ := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro r hsum
    have hrk : r = k := by omega
    subst r
    unfold vertexCoverPostAlg
    rw [DetDemandAlg.eval_step]
    dsimp only
    rw [DetDemandAlg.eval_done]
    set stFin := highStateAt hn G ω (k * n) le_rfl
    congr 1; congr 1
    ext u
    simp only [Finset.mem_filter, Fin.getElem_fin, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk, Fin.eta]
    refine and_congr_right fun _ ↦ ?_
    cases hdem : dem G ⟨u, prefPerm stFin.R (Equiv.refl _)⟩ with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro ⟨v, hv⟩
      have hgv := (mem_leftNeighborsIn.mp hv).2
      rw [dem_eq_none_iff] at hdem
      rw [hdem v] at hgv
      exact Bool.noConfusion hgv
    | some v =>
      have hsn : sampleNbr G stFin.R u (Equiv.refl _) = if v ∈ stFin.R then some v else none := by
        rw [sampleNbr_eq, hdem]
      by_cases hvR : v ∈ stFin.R
      · simp only [decide_eq_true_eq, hvR, true_iff]
        simp only [hvR, ↓reduceIte] at hsn
        exact ⟨v, ((sampleNbr_eq_some_iff G stFin.R u v _).mp hsn).1⟩
      · simp only [decide_eq_true_eq, hvR, false_iff]
        simp only [hvR, ↓reduceIte] at hsn
        rw [sampleNbr_eq_none_iff] at hsn
        rw [hsn]; simp
  | succ rem ih =>
    intro r hsum
    unfold vertexCoverPostAlg
    rw [DetDemandAlg.eval_step]
    dsimp only
    set st := highStateAt hn G ω (r * n) (by nlinarith)
    have hRstart : st.Rstart = st.R :=
      (highStateAt_inv hn G ω (r * n) (by nlinarith)).2.2.2.2 (Nat.mul_mod_left r n)
    -- Show the foldl matches `highStateAt` at `(r + 1) * n` (same induction as `highDetAlgCore`).
    have hfold : ∀ (m : ℕ) (hm : m ≤ n),
        let acc := (List.finRange m).foldl (fun (acc : GreedyState n) (u : Fin m) ↦
          let u' : Fin n := ⟨u.1, by omega⟩
          let samps : Fin 1 → Option (Fin n) := fun i ↦
            sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
          if u' ∈ acc.L then
            match firstAvail acc.R samps with
            | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
            | none => acc
          else acc) ⟨st.M, st.L, st.R, st.R⟩
        (m < n → acc = highStateAt hn G ω (r * n + m) (by nlinarith)) ∧
        (m = n → ⟨acc.M, acc.L, acc.R, acc.R⟩ =
          highStateAt hn G ω ((r + 1) * n) (by nlinarith)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨fun _ ↦ ?_, fun h0 ↦ by omega⟩
        simp only [List.finRange_zero, List.foldl_nil, Nat.add_zero]
        cases hst : highStateAt hn G ω (r * n) (by nlinarith) with
        | mk M L R Rstart =>
          dsimp only [st] at hRstart ⊢
          rw [hst] at hRstart ⊢
          dsimp only at hRstart
          rw [hRstart]
      | succ m ihm =>
        intro hm
        have hprev := (ihm (by omega)).1 (by omega)
        simp only [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map, Fin.val_castSucc, Fin.val_last]
        have hcast_eq : (List.finRange m).foldl (fun (acc : GreedyState n) (u : Fin m) ↦
            let u' : Fin n := ⟨u.1, by omega⟩
            let samps : Fin 1 → Option (Fin n) := fun i ↦
              sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
            if u' ∈ acc.L then
              match firstAvail acc.R samps with
              | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩ =
            highStateAt hn G ω (r * n + m) (by nlinarith) := hprev
        rw [hcast_eq]
        have hmod : (r * n + m) % n = m := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hRstart_m : (highStateAt hn G ω (r * n + m) (by nlinarith)).Rstart = st.R := by
          rw [← hprev]
          clear hprev hcast_eq ihm
          suffices ∀ (l : List (Fin m)) (init : GreedyState n),
              init.Rstart = st.R →
              (l.foldl (fun (acc : GreedyState n) (u : Fin m) ↦
                let u' : Fin n := ⟨u.1, by omega⟩
                let samps : Fin 1 → Option (Fin n) := fun i ↦
                  sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
                if u' ∈ acc.L then
                  match firstAvail acc.R samps with
                  | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
                  | none => acc
                else acc) init).Rstart = st.R by
            exact this (List.finRange m) ⟨st.M, st.L, st.R, st.R⟩ rfl
          intro l
          induction l with
          | nil => intro init hi; exact hi
          | cons a as ihl =>
            intro init hi; apply ihl; dsimp only; split_ifs
            · cases firstAvail init.R _ <;> simp [hi]
            · exact hi
        have hcast_st : ∀ (j₁ j₂ : ℕ) (h1 : j₁ ≤ k * n) (h2 : j₂ ≤ k * n),
            j₁ = j₂ → highStateAt hn G ω j₁ h1 = highStateAt hn G ω j₂ h2 := by
          rintro j₁ _ h1 h2 rfl; rfl
        have hu_eq : (⟨(r * n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext hmod
        set stM := highStateAt hn G ω (r * n + m) (by nlinarith)
        constructor
        · intro hlt
          have hadd : r * n + (m + 1) = (r * n + m) + 1 := by omega
          rw [hcast_st (r * n + (m + 1)) ((r * n + m) + 1) (by nlinarith) (by nlinarith) hadd]
          rw [highStateAt_succ, highStepUpd_eq]
          dsimp only
          have hne : (r * n + m) % n + 1 ≠ n := by omega
          have hstM_eq : highStateAt hn G ω (r * n + m) (by nlinarith) = stM := rfl
          simp only [hne, ↓reduceIte, hu_eq, hstM_eq, hRstart_m]
          by_cases huL : (⟨m, by omega⟩ : Fin n) ∈ stM.L
          · simp only [huL, ↓reduceIte]
            cases firstAvail stM.R
                (fun i ↦ sampleNbr G st.R ⟨m, by omega⟩ (ω ⟨r * n + m, by nlinarith⟩ i)) <;> rfl
          · simp only [huL, ↓reduceIte]
        · intro heqn
          have heq_idx : (r + 1) * n = r * n + m + 1 := by nlinarith
          rw [hcast_st ((r + 1) * n) (r * n + m + 1) (by nlinarith) (by nlinarith) heq_idx]
          rw [highStateAt_succ, highStepUpd_eq]
          dsimp only
          have hlast : (r * n + m) % n + 1 = n := by omega
          have hstM_eq : highStateAt hn G ω (r * n + m) (by nlinarith) = stM := rfl
          simp only [hlast, ↓reduceIte, hu_eq, hstM_eq, hRstart_m]
          by_cases huL : (⟨m, by omega⟩ : Fin n) ∈ stM.L
          · simp only [huL, ↓reduceIte]
            cases firstAvail stM.R
                (fun i ↦ sampleNbr G st.R ⟨m, by omega⟩ (ω ⟨r * n + m, by nlinarith⟩ i)) <;> rfl
          · simp only [huL, ↓reduceIte]
    have hfold_n := (hfold n le_rfl).2 rfl
    have hsamps_eq : ∀ (u : Fin n) (i : Fin 1),
        (match dem G ((List.map (fun u' : Fin n ↦
            (⟨u', prefPerm st.R (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ ⟨0, Nat.zero_lt_one⟩)⟩ :
              DemandQuery n)) (List.finRange n))[u.1]'(by simp)) with
        | some v => if v ∈ st.R then some v else none
        | none => none) =
        sampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) := by
      intro u i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi
      rw [sampleNbr_eq]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rfl
    have hstep_eq :
        (let sampsOf (u : Fin n) : Fin 1 → Option (Fin n) := fun _ ↦
            match dem G ((List.map (fun u' : Fin n ↦
                (⟨u', prefPerm st.R (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩
                  ⟨0, Nat.zero_lt_one⟩)⟩ : DemandQuery n)) (List.finRange n))[u.1]'(by simp)) with
            | some v => if v ∈ st.R then some v else none
            | none => none
          let stEnd : GreedyState n := (List.finRange n).foldl (fun (acc : GreedyState n) u ↦
            if u ∈ acc.L then
              match firstAvail acc.R (sampsOf u) with
              | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
          (⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩ : GreedyState n)) =
        highStateAt hn G ω ((r + 1) * n) (by nlinarith) := by
      have hfn : ∀ u : Fin n,
          (fun _ : Fin 1 ↦
            match dem G ((List.map (fun u' : Fin n ↦
                (⟨u', prefPerm st.R (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩
                  ⟨0, Nat.zero_lt_one⟩)⟩ : DemandQuery n)) (List.finRange n))[u.1]'(by simp)) with
            | some v => if v ∈ st.R then some v else none
            | none => none) =
          (fun i : Fin 1 ↦ sampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i)) :=
        fun u ↦ funext (hsamps_eq u)
      simp_rw [hfn]
      exact hfold_n
    simp only [Fin.getElem_fin]
    rw [hstep_eq]
    exact ih (r + 1) (by omega)

/-- The canonical vertex cover `V(M) ∪ U` extracted from a greedy state `st`, where `U` is the set
of unmatched left vertices retaining at least one unmatched neighbour in `st.R`. -/
def stateVertexCover {n : ℕ} (G : BipartiteGraph n) (st : GreedyState n) :
    VertexCover (Fin n) (Fin n) :=
  ⟨st.M.image Prod.fst ∪ st.L.filter fun u ↦ (leftNeighborsIn G st.R u).Nonempty,
    st.M.image Prod.snd⟩

/-- Unfolding equation for `stateVertexCover`. -/
theorem stateVertexCover_eq {n : ℕ} (G : BipartiteGraph n) (st : GreedyState n) :
    stateVertexCover G st =
      ⟨st.M.image Prod.fst ∪ st.L.filter fun u ↦ (leftNeighborsIn G st.R u).Nonempty,
        st.M.image Prod.snd⟩ := by rfl

/-- Whenever `st.L` and `st.R` are the unmatched vertices outside `st.M`, `stateVertexCover G st`
is a valid vertex cover of `G`. -/
theorem stateVertexCover_isVertexCover {n : ℕ} (G : BipartiteGraph n) (st : GreedyState n)
    (hL : st.L = Finset.univ \ st.M.image Prod.fst)
    (hR : st.R = Finset.univ \ st.M.image Prod.snd) :
    IsVertexCover G (stateVertexCover G st) := by
  intro u v huv
  by_cases huM : u ∈ st.M.image Prod.fst
  · exact Or.inl (Finset.mem_union_left _ huM)
  · by_cases hvM : v ∈ st.M.image Prod.snd
    · exact Or.inr hvM
    · left
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨?_, ⟨v, mem_leftNeighborsIn.mpr ⟨?_, huv⟩⟩⟩
      · rw [hL]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huM⟩
      · rw [hR]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩

/-- If an unmatched edge `(u₀, v₀)` survives all `k` rounds of one-sample greedy, then every round
must have matched at least one edge, so `|M_final| ≥ k`. -/
private lemma highStateAt_card_ge_rounds_of_unmatched_edge {n k : ℕ} (hn1 : 1 ≤ n)
    (G : BipartiteGraph n) (ω : HighTape n k 1) {u₀ v₀ : Fin n}
    (hu₀L : u₀ ∈ (highStateAt hn1 G ω (k * n) le_rfl).L)
    (hv₀R : v₀ ∈ (highStateAt hn1 G ω (k * n) le_rfl).R)
    (huv₀ : G (u₀, v₀) = true) :
    k ≤ (highStateAt hn1 G ω (k * n) le_rfl).M.card := by
  have hM_mono : ∀ (j₁ j₂ : ℕ) (h1 : j₁ ≤ k * n) (h2 : j₂ ≤ k * n), j₁ ≤ j₂ →
      (highStateAt hn1 G ω j₁ h1).M.card ≤ (highStateAt hn1 G ω j₂ h2).M.card := by
    intro j₁ j₂ h1 h2 hle
    have hi1 := highStateAt_inv hn1 G ω j₁ h1
    have hi2 := highStateAt_inv hn1 G ω j₂ h2
    have himg : ∀ M, IsMatching G M → (M.image Prod.fst).card = M.card := fun M hM ↦
      Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
        Prod.ext heq (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
    have hc1 : (highStateAt hn1 G ω j₁ h1).L.card + (highStateAt hn1 G ω j₁ h1).M.card = n := by
      rw [hi1.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, himg _ hi1.1]
      have : (highStateAt hn1 G ω j₁ h1).M.card ≤ n := by
        rw [← himg _ hi1.1]; exact (Finset.card_le_univ _).trans (by simp)
      omega
    have hc2 : (highStateAt hn1 G ω j₂ h2).L.card + (highStateAt hn1 G ω j₂ h2).M.card = n := by
      rw [hi2.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, himg _ hi2.1]
      have : (highStateAt hn1 G ω j₂ h2).M.card ≤ n := by
        rw [← himg _ hi2.1]; exact (Finset.card_le_univ _).trans (by simp)
      omega
    have := Finset.card_le_card (highStateAt_L_anti hn1 G ω h1 h2 hle)
    omega
  have hind : ∀ (r : ℕ) (hr : r ≤ k), r ≤ (highStateAt hn1 G ω (r * n) (by nlinarith)).M.card := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      by_contra hnot
      push Not at hnot
      have hcard_eq : (highStateAt hn1 G ω ((r + 1) * n) (by nlinarith)).M.card =
          (highStateAt hn1 G ω (r * n) (by nlinarith)).M.card := by
        have := hM_mono (r * n) ((r + 1) * n) (by nlinarith) (by nlinarith) (by nlinarith)
        omega
      have hR_eq : (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).R =
          (highStateAt hn1 G ω (r * n) (by nlinarith)).R := by
        refine Finset.eq_of_subset_of_card_le
          (highStateAt_R_anti hn1 G ω (by nlinarith) (by nlinarith [u₀.isLt]) (by omega)) ?_
        have hi1 := highStateAt_inv hn1 G ω (r * n) (by nlinarith)
        have hi2 := highStateAt_inv hn1 G ω ((r + 1) * n) (by nlinarith)
        have himg : ∀ M, IsMatching G M → (M.image Prod.snd).card = M.card := fun M hM ↦
          Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
            Prod.ext (hM.2.2 e₁.1 e₂.1 e₁.2 h₁ (heq ▸ h₂)) heq
        have hc1 : (highStateAt hn1 G ω (r * n) (by nlinarith)).R.card +
            (highStateAt hn1 G ω (r * n) (by nlinarith)).M.card = n := by
          rw [hi1.2.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, himg _ hi1.1]
          have : (highStateAt hn1 G ω (r * n) (by nlinarith)).M.card ≤ n := by
            rw [← himg _ hi1.1]; exact (Finset.card_le_univ _).trans (by simp)
          omega
        have hc2 : (highStateAt hn1 G ω ((r + 1) * n) (by nlinarith)).R.card +
            (highStateAt hn1 G ω ((r + 1) * n) (by nlinarith)).M.card = n := by
          rw [hi2.2.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, himg _ hi2.1]
          have : (highStateAt hn1 G ω ((r + 1) * n) (by nlinarith)).M.card ≤ n := by
            rw [← himg _ hi2.1]; exact (Finset.card_le_univ _).trans (by simp)
          omega
        have hcard_R_eq : (highStateAt hn1 G ω (r * n) (by nlinarith)).R.card =
            (highStateAt hn1 G ω ((r + 1) * n) (by nlinarith)).R.card := by omega
        rw [hcard_R_eq]
        exact Finset.card_le_card (highStateAt_R_anti hn1 G ω (by nlinarith [u₀.isLt])
          (by nlinarith) (by nlinarith [u₀.isLt]))
      have hRs_eq : (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).Rstart =
          (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).R := by
        rw [highStateAt_Rstart_eq hn1 G ω ⟨r, by omega⟩ u₀, hR_eq]
      have hv_ru : v₀ ∈ (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).R :=
        highStateAt_R_anti hn1 G ω (by nlinarith [u₀.isLt]) le_rfl (by nlinarith [u₀.isLt]) hv₀R
      have hu_ru : u₀ ∈ (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).L :=
        highStateAt_L_anti hn1 G ω (by nlinarith [u₀.isLt]) le_rfl (by nlinarith [u₀.isLt]) hu₀L
      have hinc : (highStateAt hn1 G ω (r * n + u₀.1) (by nlinarith [u₀.isLt])).M.card + 1 =
          (highStateAt hn1 G ω (r * n + u₀.1 + 1) (by nlinarith [u₀.isLt])).M.card := by
        set j := r * n + u₀.1
        have hjlt : j < k * n := by dsimp only [j]; nlinarith [u₀.isLt]
        set st := highStateAt hn1 G ω j hjlt.le
        have hmod : (⟨j % n, Nat.mod_lt j hn1⟩ : Fin n) = u₀ := by
          ext; simp [j, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₀.isLt]
        have hne : (leftNeighborsIn G st.Rstart u₀).Nonempty :=
          ⟨v₀, mem_leftNeighborsIn.mpr ⟨by rw [hRs_eq]; exact hv_ru, huv₀⟩⟩
        have hfa : (firstAvail st.R (fun i ↦ sampleNbr G st.Rstart ⟨j % n, Nat.mod_lt j hn1⟩
            (ω ⟨j, hjlt⟩ i))).isSome := by
          rw [hmod, firstAvail_isSome_iff]
          cases hsn : sampleNbr G st.Rstart u₀ (ω ⟨j, hjlt⟩ ⟨0, Nat.zero_lt_one⟩) with
          | none => rw [sampleNbr_eq_none_iff] at hsn; exact absurd hsn hne.ne_empty
          | some w =>
            have hwRs := ((sampleNbr_eq_some_iff G st.Rstart u₀ w _).mp hsn).1
            exact ⟨⟨0, Nat.zero_lt_one⟩, w,
              by rw [← hRs_eq]; exact (mem_leftNeighborsIn.mp hwRs).1, hsn⟩
        cases hfa_eq : firstAvail st.R (fun i ↦ sampleNbr G st.Rstart
            ⟨j % n, Nat.mod_lt j hn1⟩ (ω ⟨j, hjlt⟩ i)) with
        | none => simp [hfa_eq] at hfa
        | some w =>
          have hnotmem : (u₀, w) ∉ st.M := by
            intro hm
            have hinv_j := highStateAt_inv hn1 G ω j hjlt.le
            have huM : u₀ ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u₀, w), hm, rfl⟩
            rw [hinv_j.2.1, Finset.mem_sdiff] at hu_ru
            exact hu_ru.2 huM
          have hstep : highStateAt hn1 G ω (j + 1) hjlt =
              highStepUpd hn1 G ⟨j, hjlt⟩ st (ω ⟨j, hjlt⟩) :=
            highStateAt_succ hn1 G ω j hjlt
          rw [hstep, highStepUpd_eq]
          dsimp only
          have huL' : (⟨j % n, Nat.mod_lt j hn1⟩ : Fin n) ∈ st.L := by rw [hmod]; exact hu_ru
          have hnotmem' : (⟨j % n, Nat.mod_lt j hn1⟩, w) ∉ st.M := by rw [hmod]; exact hnotmem
          simp only [huL', ↓reduceIte, hfa_eq]
          split_ifs <;> simp [Finset.card_insert_of_notMem hnotmem']
      have h1 := hM_mono (r * n) (r * n + u₀.1) (by nlinarith) (by nlinarith [u₀.isLt]) (by omega)
      have h2 := hM_mono (r * n + u₀.1 + 1) ((r + 1) * n) (by nlinarith [u₀.isLt])
        (by nlinarith) (by nlinarith [u₀.isLt])
      omega
  exact hind k le_rfl

/-- **Corollary `ub:cor:vertex-cover`** (`k-round-ub.tex:573`), state-level form (used by both
`rand_vertex_cover_approx` and the Demand-OR coupling `cor:demand-or-vertex-cover`):
for every fixed `ε > 0` and `c > 0`, for all sufficiently large `n` and
`k := ⌈2 log n / log log n⌉`, `stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl)` has size
at most `(2 + ε) * minVertexCoverSize G` with probability at least `1 - n ^ (-c)`. -/
theorem highStateAt_vertex_cover_prob {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      ∀ (hn1 : 1 ≤ n) (G : BipartiteGraph n),
        1 - (n : ℝ) ^ (-c) ≤
          pmfProb
            (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            {ω | ((stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl)).size : ℝ) ≤
              (2 + ε) * (minVertexCoverSize G : ℝ)} := by
  classical
  set M : ℝ := max (8 / ε) (max (8 * (c + 2) / ε) 4)
  have hMnn : 0 ≤ M := le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨N₀, hN₀⟩ := log_div_loglog_asymptotics hMnn
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hk1, hk_div, hk2_ge, _, hk2_n1_ge⟩ := hN₀ n hnN
  dsimp only
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  intro hn1 G
  set p := fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  set X : HighTape n k 1 → ℝ :=
    runStepSum (highStepUpd hn1 G) (highStepVal hn1 G) (GreedyState.init n)
  set A : HighTape n k 1 → ℝ :=
    runStepComp p (highStepUpd hn1 G) (highStepVal hn1 G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((highStateAt hn1 G ω (k * n) le_rfl).M.card : ℝ) :=
    highStepSum_eq_card hn1 G
  have hmgf := pmfExpect_exp_neg_runStepSum_le_one p (highStepUpd hn1 G) (highStepVal hn1 G)
    (fun j st πs ↦ highStepVal_zero_or_one hn1 G j st πs) (GreedyState.init n) 1
  have hmgf' : pmfExpect (pi p) (fun ω ↦ Real.exp (-X ω + (1 - Real.exp (-1)) * A ω)) ≤ 1 := by
    simpa [X, A, neg_one_mul] using hmgf
  have htail : pmfProb (pi p) {ω | 4 * X ω + 4 * (c + 2) * Real.log n < A ω} ≤ (n : ℝ) ^ (-c) := by
    have h1 := pmfProb_le_exp_neg_of_mgf (pi p) X A hmgf'
      {ω | 4 * X ω + 4 * (c + 2) * Real.log n < A ω} (c := (c + 2) * Real.log n) fun ω hω ↦ by
        have hgt : 4 * X ω + 4 * (c + 2) * Real.log n < A ω := hω
        have hXnn : 0 ≤ X ω := by rw [hX_eq ω]; exact Nat.cast_nonneg _
        have he1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
          rw [Real.exp_neg 1]; exact one_sub_inv_exp_ge_half
        have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
        have hA_nn : 0 ≤ A ω := by nlinarith
        nlinarith
    have h2 : Real.exp (-((c + 2) * Real.log n)) ≤ (n : ℝ) ^ (-c) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      nlinarith
    exact h1.trans h2
  have hgood : ∀ ω, A ω ≤ 4 * X ω + 4 * (c + 2) * Real.log n →
      ((stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl)).size : ℝ) ≤
        (2 + ε) * (minVertexCoverSize G : ℝ) := by
    intro ω hAle
    unfold stateVertexCover
    set stFin := highStateAt hn1 G ω (k * n) le_rfl
    set U : Finset (Fin n) := stFin.L.filter fun u ↦ (leftNeighborsIn G stFin.R u).Nonempty
    have hinv := highStateAt_inv hn1 G ω (k * n) le_rfl
    have hdisj : Disjoint (stFin.M.image Prod.fst) U := by
      rw [Finset.disjoint_left]
      intro u huM huU
      have huL : u ∈ stFin.L := (Finset.mem_filter.mp huU).1
      rw [hinv.2.1, Finset.mem_sdiff] at huL
      exact huL.2 huM
    have hcard_C :
        (⟨stFin.M.image Prod.fst ∪ U, stFin.M.image Prod.snd⟩ : VertexCover (Fin n) (Fin n)).size =
        2 * stFin.M.card + U.card := by
      have himg1 : (stFin.M.image Prod.fst).card = stFin.M.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
          Prod.ext heq (hinv.1.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
      have himg2 : (stFin.M.image Prod.snd).card = stFin.M.card :=
        Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
          Prod.ext (hinv.1.2.2 e₁.1 e₂.1 e₁.2 h₁ (heq ▸ h₂)) heq
      simp only [VertexCover.size, Finset.card_union_of_disjoint hdisj, himg1, himg2]
      omega
    exact by
      rw [hcard_C, ← maxMatchingSize_eq_minVertexCoverSize]
      push_cast
      rw [← hX_eq ω]
      set μ : ℝ := (maxMatchingSize G : ℝ)
      have hXleμ : X ω ≤ μ := by
        rw [hX_eq ω]; dsimp only [μ]
        exact_mod_cast card_le_maxMatchingSize_of_isMatching hinv.1
      by_cases hU0 : U.card = 0
      · simp only [hU0, Nat.cast_zero, add_zero]
        have hμ0 : 0 ≤ μ := Nat.cast_nonneg _
        nlinarith
      have hUne : U.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
      have hXge_k : (k : ℝ) ≤ X ω := by
        obtain ⟨u₀, hu₀⟩ := hUne
        have hu₀L : u₀ ∈ stFin.L := (Finset.mem_filter.mp hu₀).1
        obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hu₀).2
        have hv₀R : v₀ ∈ stFin.R := (mem_leftNeighborsIn.mp hv₀).1
        have huv₀ : G (u₀, v₀) = true := (mem_leftNeighborsIn.mp hv₀).2
        rw [hX_eq ω]
        exact_mod_cast highStateAt_card_ge_rounds_of_unmatched_edge hn1 G ω hu₀L hv₀R huv₀
      have hU_prog := (indep_nbr_progress_high hn1 hk1 le_rfl G ω).2.2 rfl U
        fun u hu ↦ Finset.mem_filter.mp hu
      rw [← hX_eq ω] at hU_prog
      have hμ_ge_k : (k : ℝ) ≤ μ := hXge_k.trans hXleμ
      have hμ_le_n : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
      have hXnn : 0 ≤ X ω := by rw [hX_eq ω]; exact Nat.cast_nonneg _
      have hpow_le : (X ω + 1) ^ ((1 : ℝ) / k) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      have hU_bound : (U.card : ℝ) ≤
          (((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) * (4 * μ + 4 * (c + 2) * Real.log n) := by
        have h1 : (k : ℝ) * (U.card : ℝ) ≤ A ω * (X ω + 1) ^ ((1 : ℝ) / k) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < X ω + 1) _)).mp hU_prog
        have h2 : A ω * (X ω + 1) ^ ((1 : ℝ) / k) ≤
            (4 * μ + 4 * (c + 2) * Real.log n) * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) := by
          have hA_nn : 0 ≤ A ω := by
            have hdiv_nn : 0 ≤ (k : ℝ) * (U.card : ℝ) / (X ω + 1) ^ ((1 : ℝ) / k) :=
              div_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
            exact hdiv_nn.trans hU_prog
          exact mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg (by linarith) _) (by
            have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
            positivity)
        have h3 := le_trans h1 h2
        have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mpr (by linarith :
          (U.card : ℝ) * (k : ℝ) ≤ (4 * μ + 4 * (c + 2) * Real.log n) *
            ((n : ℝ) + 1) ^ ((1 : ℝ) / k))
        calc
          (U.card : ℝ) ≤ (4 * μ + 4 * (c + 2) * Real.log n) *
                ((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ) := h4
          _ = (((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) *
                (4 * μ + 4 * (c + 2) * Real.log n) := by ring
      -- Bound both terms of `|U|` by `(ε / 2) * μ`:
      -- (1) `4 * (n+1)^{1/k} / k ≤ (ε / 2)` since `k / (n+1)^{1/k} ≥ M ≥ 8 / ε`.
      -- (2) `4 (c + 2) log n * (n+1)^{1/k} / k ≤ (ε / 2) k ≤ (ε / 2) μ` since
      --     `M * log n ≤ k²` with `M ≥ 8 (c + 2) / ε` and `(n+1)^{1/k} / k ≤ 1 / M ≤ 1 / 4 ≤ 1`!
      have hterm1 : (((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) * (4 * μ) ≤ (ε / 2) * μ := by
        have h8ε : 8 / ε ≤ M := le_max_left _ _
        have hinv : ((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ) ≤ ε / 8 := by
          have h1 : 8 / ε ≤ (k : ℝ) / ((n : ℝ) + 1) ^ ((1 : ℝ) / k) := h8ε.trans hk_div
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          rw [div_le_div_iff₀ hε (Real.rpow_pos_of_pos (by positivity) _)] at h1
          linarith
        have hmul := mul_le_mul_of_nonneg_right hinv (show 0 ≤ 4 * μ by positivity)
        linarith
      have hterm2 : (((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) * (4 * (c + 2) * Real.log n) ≤
          (ε / 2) * μ := by
        have hMlog : 8 * (c + 2) / ε ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
        have hpow_nn : 0 ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / k) := Real.rpow_nonneg (by positivity) _
        have h1 : (8 * (c + 2) / ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n ≤
            (k : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMlog hpow_nn) hlog_nn
          exact hmul.trans hk2_n1_ge
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 2 by positivity)
        have hL : (ε / 2) * ((8 * (c + 2) / ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * Real.log n) =
            ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * (4 * (c + 2) * Real.log n) := by
          field_simp; ring
        have h3 : ((n : ℝ) + 1) ^ ((1 : ℝ) / k) * (4 * (c + 2) * Real.log n) ≤
            (ε / 2) * (k : ℝ) ^ 2 := by linarith
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have h4 : (((n : ℝ) + 1) ^ ((1 : ℝ) / k) / (k : ℝ)) * (4 * (c + 2) * Real.log n) ≤
            (ε / 2) * (k : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
          linarith
        have h5 : (ε / 2) * (k : ℝ) ≤ (ε / 2) * μ :=
          mul_le_mul_of_nonneg_left hμ_ge_k (by positivity)
        exact h4.trans h5
      linarith
  have hcomp := pmfProb_compl (pi p) {ω | 4 * X ω + 4 * (c + 2) * Real.log n < A ω}
  have hsub : pmfProb (pi p) ({ω | 4 * X ω + 4 * (c + 2) * Real.log n < A ω} :
        Set (HighTape n k 1))ᶜ ≤
      pmfProb (pi p)
        {ω | ((stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl)).size : ℝ) ≤
          (2 + ε) * (minVertexCoverSize G : ℝ)} := by
    refine pmfProb_mono (pi p) fun ω h ↦ ?_
    exact hgood ω (not_lt.mp h)
  linarith

/-- **Corollary `ub:cor:vertex-cover`** (`k-round-ub.tex:603`):
for every fixed `ε > 0` and `c > 0`, for all sufficiently large `n` there exists a randomised
`(k + 1)`-round demand-query algorithm with `k := ⌈2 log n / log log n⌉` using at most `n` queries
per round that always outputs a valid vertex cover `C` of `G` and satisfies
`Pr[|C| ≤ (2 + ε) * minVertexCoverSize G] ≥ 1 - n ^ (-c)` on every `n × n` bipartite graph `G`. -/
theorem rand_vertex_cover_approx {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
      ∃ (Ω : Type) (_ : Fintype Ω)
        (alg : RandDemandAlg n (k + 1) n Ω (VertexCover (Fin n) (Fin n))),
        (∀ G : BipartiteGraph n, ∀ ω : Ω, IsVertexCover G ((alg.alg ω).eval G)) ∧
        ∀ G : BipartiteGraph n,
          1 - (n : ℝ) ^ (-c) ≤
            pmfProb alg.dist
              {ω | (((alg.alg ω).eval G).size : ℝ) ≤
                (2 + ε) * (minVertexCoverSize G : ℝ)} := by
  classical
  obtain ⟨N₀, hN₀⟩ := highStateAt_vertex_cover_prob hε hc
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  dsimp only
  set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
  let alg : RandDemandAlg n (k + 1) n (HighTape n k 1) (VertexCover (Fin n) (Fin n)) :=
    { dist := pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
      alg := fun ω ↦ vertexCoverPostAlg hn1 ω k 0 (Nat.zero_add k) (GreedyState.init n) }
  refine ⟨HighTape n k 1, inferInstance, alg, ?_, ?_⟩
  · intro G ω
    have heval : (alg.alg ω).eval G =
        stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl) := by
      dsimp only [alg]
      have h0 : highStateAt hn1 G ω (0 * n) (by omega) = GreedyState.init n := by
        simpa using highStateAt_zero hn1 G ω (by omega)
      rw [← h0, vertexCoverPostAlg_eval hn1 G ω k 0 (Nat.zero_add k)]
      rfl
    rw [heval]
    exact stateVertexCover_isVertexCover G _
      (highStateAt_inv hn1 G ω (k * n) le_rfl).2.1
      (highStateAt_inv hn1 G ω (k * n) le_rfl).2.2.1
  · intro G
    have hprob := hN₀ n hnN hn1 G
    have heval : ∀ ω, (alg.alg ω).eval G =
        stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl) := fun ω ↦ by
      dsimp only [alg]
      have h0 : highStateAt hn1 G ω (0 * n) (by omega) = GreedyState.init n := by
        simpa using highStateAt_zero hn1 G ω (by omega)
      rw [← h0, vertexCoverPostAlg_eval hn1 G ω k 0 (Nat.zero_add k)]
      rfl
    have hset :
        {ω : HighTape n k 1 | (((alg.alg ω).eval G).size : ℝ) ≤
            (2 + ε) * (minVertexCoverSize G : ℝ)} =
        {ω : HighTape n k 1 |
            ((stateVertexCover G (highStateAt hn1 G ω (k * n) le_rfl)).size : ℝ) ≤
              (2 + ε) * (minVertexCoverSize G : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, heval ω]
    rw [hset]
    exact hprob

end ConstantApproximation

/-! ### Proposition `prop:single-edge-obstruction` and Theorem `ub:thm:long-rounds` -/

section SingleEdgeAndLongRounds

/-- Set of left vertices queried by a deterministic algorithm along the all-`none` execution
(i.e. on `emptyGraph n`). -/
private def queriedLeftOnEmpty {n : ℕ} {α : Type*} :
    ∀ {k q : ℕ}, DetDemandAlg n α k q → Finset (Fin n)
  | 0, _, .done _ => ∅
  | _ + 1, _, .step queries _ next =>
      (queries.map DemandQuery.u).toFinset ∪
        queriedLeftOnEmpty (next fun _ ↦ none)

private lemma card_queriedLeftOnEmpty_le {n : ℕ} {α : Type*} :
    ∀ {k q : ℕ} (alg : DetDemandAlg n α k q),
      (queriedLeftOnEmpty alg).card ≤ k * q
  | 0, _, .done _ => by simp [queriedLeftOnEmpty]
  | k + 1, q, .step queries hqlen next => by
      have hdef : queriedLeftOnEmpty (.step queries hqlen next) =
          (queries.map DemandQuery.u).toFinset ∪
            queriedLeftOnEmpty (next fun _ ↦ none) := rfl
      rw [hdef]
      calc
        ((queries.map DemandQuery.u).toFinset ∪
            queriedLeftOnEmpty (next fun _ ↦ none)).card
            ≤ (queries.map DemandQuery.u).toFinset.card +
                (queriedLeftOnEmpty (next fun _ ↦ none)).card :=
          Finset.card_union_le _ _
        _ ≤ (queries.map DemandQuery.u).length + k * q :=
          Nat.add_le_add (List.toFinset_card_le _) (card_queriedLeftOnEmpty_le _)
        _ ≤ q + k * q := by rw [List.length_map]; exact Nat.add_le_add_right hqlen _
        _ = (k + 1) * q := by ring

private lemma eval_singleEdgeGraph_eq_empty_of_not_mem {n : ℕ} {α : Type*} :
    ∀ {k q : ℕ} (alg : DetDemandAlg n α k q) {u v : Fin n},
      u ∉ queriedLeftOnEmpty alg →
      alg.eval (singleEdgeGraph n u v) = alg.eval (emptyGraph n)
  | 0, _, .done _, _, _, _ => by simp
  | k + 1, q, .step queries hqlen next, u, v, hnot => by
      have hdef : queriedLeftOnEmpty (.step queries hqlen next) =
          (queries.map DemandQuery.u).toFinset ∪
            queriedLeftOnEmpty (next fun _ ↦ none) := rfl
      rw [hdef, Finset.mem_union, not_or] at hnot
      simp only [DetDemandAlg.eval_step]
      have hans_eq : (fun i : Fin queries.length ↦ dem (singleEdgeGraph n u v) queries[i]) =
          (fun _ : Fin queries.length ↦ none) := by
        funext i
        rw [dem_eq_none_iff]
        intro w
        have hne : queries[i].u ≠ u := by
          intro heq
          apply hnot.1
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨queries[i], List.getElem_mem i.isLt, heq⟩
        rw [Fin.getElem_fin] at hne
        rw [singleEdgeGraph_apply]
        simp [hne]
      have hans_emp : (fun i : Fin queries.length ↦ dem (emptyGraph n) queries[i]) =
          (fun _ : Fin queries.length ↦ none) := by
        funext i
        rw [dem_eq_none_iff]
        intro w
        rw [emptyGraph_apply]
      rw [hans_eq, hans_emp]
      exact eval_singleEdgeGraph_eq_empty_of_not_mem (next fun _ ↦ none) hnot.2

/-- **Proposition `prop:single-edge-obstruction`** (`k-round-ub.tex:638`):
on the uniform distribution over all `n²` single-edge graphs `singleEdgeGraph n u v`,
1. any randomised `k`-round `q`-query algorithm (total query budget `Q = k * q`) returns a valid
   nonempty matching with probability at most `min 1 (Q / n + 1 / n²)`;
2. if the algorithm is always-valid on every graph, its expected matching size on this distribution
   is at most `min 1 (Q / n)`. -/
theorem single_edge_obstruction {n k q : ℕ} (hn : 1 ≤ n) {Ω : Type*} [Fintype Ω]
    (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) :
    let Q : ℕ := k * q
    let U : PMF (Fin n × Fin n) :=
      @uniformOfFintype (Fin n × Fin n) _ ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    pmfExpect U (fun e ↦
        pmfProb alg.dist
          {ω | IsMatching (singleEdgeGraph n e.1 e.2)
                ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
            ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty}) ≤
      min 1 ((Q : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) ∧
    (alg.AlwaysValid →
      pmfExpect U (fun e ↦ alg.expectedMatchingSize (singleEdgeGraph n e.1 e.2)) ≤
        min 1 ((Q : ℝ) / (n : ℝ))) := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set Q : ℕ := k * q
  let U : PMF (Fin n × Fin n) := uniformOfFintype (Fin n × Fin n)
  have hdet1 : ∀ ω : Ω,
      pmfExpect U (fun e ↦
        if IsMatching (singleEdgeGraph n e.1 e.2)
              ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
            ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty then (1 : ℝ) else 0) ≤
        min 1 ((Q : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    intro ω
    refine le_min ?_ ?_
    · calc
        pmfExpect U _ ≤ pmfExpect U (fun _ ↦ (1 : ℝ)) :=
          pmfExpect_mono U fun e ↦ by split_ifs <;> norm_num
        _ = 1 := pmfExpect_const U 1
    · rw [pmfExpect_uniform]
      set S := queriedLeftOnEmpty (alg.alg ω)
      set good := Finset.univ.filter fun e : Fin n × Fin n ↦
        IsMatching (singleEdgeGraph n e.1 e.2)
            ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
          ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty
      have hsum_eq : (∑ e : Fin n × Fin n,
          if IsMatching (singleEdgeGraph n e.1 e.2)
                ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
              ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty then (1 : ℝ) else 0) =
          (good.card : ℝ) := by
        simp [good]
      rw [hsum_eq]
      have hcard_good : good.card ≤ S.card * n + 1 := by
        set gHit := good.filter fun e ↦ e.1 ∈ S
        set gMiss := good.filter fun e ↦ e.1 ∉ S
        have hpart : good.card = gHit.card + gMiss.card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hhit_le : gHit.card ≤ S.card * n := by
          have hsub : gHit ⊆ S ×ˢ (Finset.univ : Finset (Fin n)) := fun e he ↦
            Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ e.2⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        have hmiss_le : gMiss.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_
          have h1g := (Finset.mem_filter.mp h₁).1
          have h1n := (Finset.mem_filter.mp h₁).2
          have h2g := (Finset.mem_filter.mp h₂).1
          have h2n := (Finset.mem_filter.mp h₂).2
          have h1ok := (Finset.mem_filter.mp h1g).2
          have h2ok := (Finset.mem_filter.mp h2g).2
          rw [eval_singleEdgeGraph_eq_empty_of_not_mem (alg.alg ω) h1n] at h1ok
          rw [eval_singleEdgeGraph_eq_empty_of_not_mem (alg.alg ω) h2n] at h2ok
          obtain ⟨p, hp⟩ := h1ok.2
          have hp1 : p = e₁ := by
            have := h1ok.1.1 p hp
            rw [singleEdgeGraph_apply] at this
            simpa using this
          have hp2 : p = e₂ := by
            have := h2ok.1.1 p hp
            rw [singleEdgeGraph_apply] at this
            simpa using this
          exact hp1.symm.trans hp2
        omega
      have hS_le : S.card ≤ Q := card_queriedLeftOnEmpty_le (alg.alg ω)
      have hcard_Q : good.card ≤ Q * n + 1 := hcard_good.trans (by nlinarith)
      have hcard_univ : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [sq]
      rw [hcard_univ]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1 : (good.card : ℝ) / ((n ^ 2 : ℕ) : ℝ) ≤
          ((Q * n + 1 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_Q) (by positivity)
      have h2 : ((Q * n + 1 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) =
          (Q : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
        push_cast; field_simp
      linarith
  constructor
  · have hswap : pmfExpect U (fun e ↦
        pmfProb alg.dist
          {ω | IsMatching (singleEdgeGraph n e.1 e.2)
                ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
            ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty}) =
        pmfExpect alg.dist (fun ω ↦ pmfExpect U (fun e ↦
          if IsMatching (singleEdgeGraph n e.1 e.2)
                ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)) ∧
              ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).Nonempty then (1 : ℝ) else 0)) := by
      simp_rw [pmfProb_eq_expect, pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun e _ ↦ by
        simp only [Set.mem_ofPred_eq]; ring
    rw [hswap]
    exact (pmfExpect_mono alg.dist hdet1).trans_eq (pmfExpect_const alg.dist _)
  · intro hvalid
    rw [RandDemandAlg.alwaysValid_iff] at hvalid
    have hdet2 : ∀ ω : Ω,
        pmfExpect U (fun e ↦ (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ)) ≤
          min 1 ((Q : ℝ) / (n : ℝ)) := by
      intro ω
      have hle1 : ∀ e : Fin n × Fin n,
          (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ) ≤ 1 := by
        intro e
        have hM := hvalid ω (singleEdgeGraph n e.1 e.2)
        have hsub : (alg.alg ω).eval (singleEdgeGraph n e.1 e.2) ⊆ {e} := by
          intro p hp
          have := hM.1 p hp
          rw [singleEdgeGraph_apply] at this
          simpa using this
        have hc : ((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast hc
      refine le_min ((pmfExpect_mono U hle1).trans_eq (pmfExpect_const U 1)) ?_
      rw [pmfExpect_uniform]
      set S := queriedLeftOnEmpty (alg.alg ω)
      have hemp : (alg.alg ω).eval (emptyGraph n) = ∅ := by
        have hM := hvalid ω (emptyGraph n)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := hM.1 p hp
        rw [emptyGraph_apply] at this
        exact Bool.false_ne_true this
      have hsum_le : (∑ e : Fin n × Fin n,
            (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ)) ≤
          ((S.card * n : ℕ) : ℝ) := by
        have hpw : ∀ e : Fin n × Fin n,
            (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ) ≤
              if e.1 ∈ S then 1 else 0 := by
          intro e
          by_cases he : e.1 ∈ S
          · simp only [he, ↓reduceIte]; exact hle1 e
          · simp only [he, ↓reduceIte]
            rw [eval_singleEdgeGraph_eq_empty_of_not_mem (alg.alg ω) he, hemp]
            simp
        calc
          ∑ e : Fin n × Fin n, (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ)
              ≤ ∑ e : Fin n × Fin n, (if e.1 ∈ S then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun e _ ↦ hpw e
          _ = ((Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 ∈ S).card : ℝ) := by simp
          _ = ((S.card * n : ℕ) : ℝ) := by
            have heq : (Finset.univ.filter fun e : Fin n × Fin n ↦ e.1 ∈ S) =
                S ×ˢ (Finset.univ : Finset (Fin n)) := by ext e; simp
            rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hS_le : S.card ≤ Q := card_queriedLeftOnEmpty_le (alg.alg ω)
      have hcard_univ : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [sq]
      rw [hcard_univ]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc
        (∑ e : Fin n × Fin n, (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ)) /
            ((n ^ 2 : ℕ) : ℝ)
            ≤ ((S.card * n : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
        _ ≤ ((Q * n : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_right n hS_le) (by positivity)
        _ = (Q : ℝ) / (n : ℝ) := by push_cast; field_simp
    have hswap : pmfExpect U (fun e ↦ alg.expectedMatchingSize (singleEdgeGraph n e.1 e.2)) =
        pmfExpect alg.dist (fun ω ↦ pmfExpect U (fun e ↦
          (((alg.alg ω).eval (singleEdgeGraph n e.1 e.2)).card : ℝ))) := by
      simp_rw [RandDemandAlg.expectedMatchingSize_eq, pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun e _ ↦ by
        rw [validMatchingSize_eq_card (hvalid ω (singleEdgeGraph n e.1 e.2))]
        ring
    rw [hswap]
    exact (pmfExpect_mono alg.dist hdet2).trans_eq (pmfExpect_const alg.dist _)

/-- **Theorem `ub:thm:long-rounds`** (`k-round-ub.tex:664`):
suppose `1 ≤ q ≤ n` and `k ≥ 2 log(n + 1)` (with `k ≥ 1`).
1. (Upper bound) There exists an always-valid `k`-round randomised algorithm using at most `q`
   demand queries per round such that on every `n × n` bipartite graph `G`,
   `μ(G) ≤ 6 * max 1 (n / (k * q)) * E[|M|]` (more explicitly,
   `E[|M|] ≥ μ / (2 + 2 √e * n / (k q))`).
2. (Lower bound) For every always-valid `k`-round randomised algorithm using at most `q` demand
   queries per round, there exists a graph `G` with `μ(G) = 1` and
   `E[|M|] ≤ min 1 (k * q / n)`, so `max 1 (n / (k * q)) * E[|M|] ≤ μ(G)`. -/
theorem long_rounds_small_budget {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : q ≤ n)
    (hklog : 2 * Real.log ((n : ℝ) + 1) ≤ (k : ℝ)) :
    (∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          (maxMatchingSize G : ℝ) ≤
            6 * max 1 ((n : ℝ) / ((k : ℝ) * (q : ℝ))) * alg.expectedMatchingSize G) ∧
    (∀ {Ω : Type*} [Fintype Ω] (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
        alg.AlwaysValid →
        ∃ G : BipartiteGraph n, maxMatchingSize G = 1 ∧
          alg.expectedMatchingSize G ≤ min 1 ((k : ℝ) * (q : ℝ) / (n : ℝ))) := by
  have hn1_pow : ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ 2 := by
    have hlog : Real.log (((n : ℝ) + 1) ^ ((1 : ℝ) / k)) ≤ 1 / 2 := by
      rw [Real.log_rpow (by positivity)]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < k)]
      linarith
    have hexp : ((n : ℝ) + 1) ^ ((1 : ℝ) / k) ≤ Real.exp (1 / 2) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.exp_le_exp.mpr hlog
    have he2 : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact hexp.trans he2
  constructor
  · by_cases hqn_eq : q = n
    · cases hqn_eq
      refine ⟨HighTape n k (n / n), inferInstance, indepNbrGreedyHigh hn le_rfl,
        indepNbrGreedyHigh_alwaysValid hn le_rfl, fun G ↦ ?_⟩
      have h1 := indep_nbr_greedy_explicit_one_sample hn hk G
      set μ : ℝ := (maxMatchingSize G : ℝ)
      have hμn : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
      have hpow : (μ + 1) ^ ((1 : ℝ) / k) ≤ 2 :=
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans hn1_pow
      have hden : 2 + (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ) ≤
          6 * max 1 ((n : ℝ) / ((k : ℝ) * n)) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hdiv : (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ) ≤ 2 :=
          (div_le_self (by positivity) hk1).trans hpow
        have hmax1 : (1 : ℝ) ≤ max 1 ((n : ℝ) / ((k : ℝ) * n)) := le_max_left _ _
        linarith
      have hm_nn : 0 ≤ (indepNbrGreedyHigh (k := k) hn le_rfl).expectedMatchingSize G := by
        rw [RandDemandAlg.expectedMatchingSize_eq]
        exact pmfExpect_nonneg _ fun _ ↦ Nat.cast_nonneg _
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 + (μ + 1) ^ ((1 : ℝ) / k) / (k : ℝ))).mp h1
      nlinarith
    · have hlt : q < n := lt_of_le_of_ne hqn hqn_eq
      refine ⟨LowTape n k q hq, inferInstance, indepNbrGreedyLow hq hlt,
        indepNbrGreedyLow_alwaysValid hq hlt, fun G ↦ ?_⟩
      set μ : ℝ := (maxMatchingSize G : ℝ)
      set s : ℝ := (q : ℝ) / (n : ℝ)
      let p := fun j : Fin (k * q) ↦
        @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
          ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hlt⟩,
              Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩, Equiv.refl _)⟩
      set X : LowTape n k q hq → ℝ :=
        runStepSum (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n)
      set A : LowTape n k q hq → ℝ :=
        runStepComp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n)
      have hX_eq : ∀ ω, X ω = ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) :=
        lowStepSum_eq_card hq G
      have hexp_eq : (indepNbrGreedyLow (k := k) hq hlt).expectedMatchingSize G =
          pmfExpect (pi p) X := by
        rw [RandDemandAlg.expectedMatchingSize_eq, indepNbrGreedyLow_dist]
        congr 1; funext ω
        rw [indepNbrGreedyLow_alg]
        have h0 : lowStateAt hq G ω (0 * q) (by omega) = GreedyState.init n := by
          simpa using lowStateAt_zero hq G ω (by omega)
        rw [← h0, lowDetAlgCore_eval_eq_lowStateAt hq G ω k 0 (Nat.zero_add k),
          validMatchingSize_eq_card (lowStateAt_inv hq G ω (k * q) le_rfl).1, ← hX_eq ω]
      rw [hexp_eq]
      have hpw : ∀ ω, ((k : ℝ) * s / 4) * (μ - 2 * X ω) ≤ A ω := by
        intro ω
        have hprog := indep_nbr_progress_low hk hq hlt G ω
        rw [← hX_eq ω] at hprog
        by_cases hμ2 : 0 ≤ μ - 2 * X ω
        · have hXnn : 0 ≤ X ω := by rw [hX_eq ω]; exact Nat.cast_nonneg _
          have hXlen : X ω ≤ (n : ℝ) := by
            rw [hX_eq ω]
            have h1 := card_le_maxMatchingSize_of_isMatching
              (lowStateAt_inv hq G ω (k * q) le_rfl).1
            have h2 := maxMatchingSize_le_n G
            exact_mod_cast h1.trans h2
          have hpow : (X ω + 1) ^ ((1 : ℝ) / k) ≤ 2 :=
            (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans hn1_pow
          dsimp only at hprog
          rw [max_eq_left hμ2] at hprog
          have hdiv : ((k : ℝ) * s / 4) * (μ - 2 * X ω) ≤
              (k : ℝ) * s * (μ - 2 * X ω) / (2 * (X ω + 1) ^ ((1 : ℝ) / k)) := by
            have hL : ((k : ℝ) * s / 4) * (μ - 2 * X ω) =
                (k : ℝ) * s * (μ - 2 * X ω) / 4 := by ring
            rw [hL]
            exact div_le_div_of_nonneg_left (by positivity)
              (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _)) (by linarith)
          exact hdiv.trans hprog
        · push Not at hμ2
          have hAnn : 0 ≤ A ω := by
            dsimp only [A]
            rw [lowStepComp_eq_sum hq hlt G ω]
            refine Finset.sum_nonneg fun j _ ↦ pmfExpect_nonneg _ fun x ↦ ?_
            rcases lowStepVal_zero_or_one hq G j (lowStateAt hq G ω j.1 j.isLt.le) x with h0 | h1
            · linarith
            · linarith
          have hneg : ((k : ℝ) * s / 4) * (μ - 2 * X ω) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hμ2.le
          exact hneg.trans hAnn
      have hA_eq := pmfExpect_runStepSum_eq_comp p (lowStepUpd hq G) (lowStepVal hq G)
        (GreedyState.init n)
      have hmono := pmfExpect_mono (pi p) hpw
      set C : ℝ := (k : ℝ) * s / 4
      have hCpos : 0 < C := by positivity
      have hlin : pmfExpect (pi p) (fun ω ↦ C * (μ - 2 * X ω)) =
          C * μ - 2 * C * pmfExpect (pi p) X := by
        have hfun : (fun ω ↦ C * (μ - 2 * X ω)) = (fun ω ↦ C * μ + (-2 * C) * X ω) := by
          funext ω; ring
        rw [hfun, pmfExpect_add, pmfExpect_const, pmfExpect_smul]; ring
      rw [hlin, ← hA_eq] at hmono
      have h1 : μ ≤ (2 + C⁻¹) * pmfExpect (pi p) X := by
        have hmul := mul_le_mul_of_nonneg_left
          (show C * μ ≤ (1 + 2 * C) * pmfExpect (pi p) X by linarith) (inv_nonneg.mpr hCpos.le)
        have hL : C⁻¹ * (C * μ) = μ := by field_simp
        have hR : C⁻¹ * ((1 + 2 * C) * pmfExpect (pi p) X) = (2 + C⁻¹) * pmfExpect (pi p) X := by
          field_simp; ring
        linarith
      have hCinv : C⁻¹ = 4 * ((n : ℝ) / ((k : ℝ) * (q : ℝ))) := by
        dsimp only [C, s]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        field_simp
      have hden : 2 + C⁻¹ ≤ 6 * max 1 ((n : ℝ) / ((k : ℝ) * (q : ℝ))) := by
        rw [hCinv]
        have h1' : (1 : ℝ) ≤ max 1 ((n : ℝ) / ((k : ℝ) * (q : ℝ))) := le_max_left _ _
        have h2' : (n : ℝ) / ((k : ℝ) * (q : ℝ)) ≤ max 1 ((n : ℝ) / ((k : ℝ) * (q : ℝ))) :=
          le_max_right _ _
        linarith
      have hm_nn : 0 ≤ pmfExpect (pi p) X :=
        pmfExpect_nonneg _ fun ω ↦ by rw [hX_eq ω]; exact Nat.cast_nonneg _
      nlinarith
  · intro Ω _ alg hvalid
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hobs := (single_edge_obstruction hn alg).2 hvalid
    have hex : ∃ e : Fin n × Fin n,
        alg.expectedMatchingSize (singleEdgeGraph n e.1 e.2) ≤
          min 1 ((k : ℝ) * (q : ℝ) / (n : ℝ)) := by
      by_contra hall
      push Not at hall
      let U : PMF (Fin n × Fin n) := uniformOfFintype (Fin n × Fin n)
      have hgt : min 1 ((k : ℝ) * (q : ℝ) / (n : ℝ)) <
          pmfExpect U (fun e ↦ alg.expectedMatchingSize (singleEdgeGraph n e.1 e.2)) := by
        rw [pmfExpect_uniform]
        have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n × Fin n) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Fin n × Fin n)
        rw [lt_div_iff₀ hcard_pos]
        calc
          min 1 ((k : ℝ) * (q : ℝ) / (n : ℝ)) * (Fintype.card (Fin n × Fin n) : ℝ)
              = ∑ _e : Fin n × Fin n, min 1 ((k : ℝ) * (q : ℝ) / (n : ℝ)) := by
            simp [mul_comm]
          _ < ∑ e : Fin n × Fin n, alg.expectedMatchingSize (singleEdgeGraph n e.1 e.2) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun e _ ↦ hall e
      have hcast : (((k * q : ℕ) : ℝ) / (n : ℝ)) = (k : ℝ) * (q : ℝ) / (n : ℝ) := by
        push_cast; rfl
      rw [hcast] at hobs
      linarith
    obtain ⟨⟨u, v⟩, huv⟩ := hex
    exact ⟨singleEdgeGraph n u v, maxMatchingSize_singleEdgeGraph u v, huv⟩

end SingleEdgeAndLongRounds

end Papers.arxiv_2610_18777
