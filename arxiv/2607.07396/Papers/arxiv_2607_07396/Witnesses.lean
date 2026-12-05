module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.TriangleCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for Headline Theorems

This module provides unconditional, non-degenerate, joint-hypothesis non-vacuity witnesses for all
headline results of Sawettamalya–Yu, *Gap-Majority Lemmas in Communication Complexity*
(`arXiv:2607.07396`):

- `witness_gap_majority_and_round`: simultaneously instantiates **Theorem 1.3**
  (`gap_majority_lemma`) and **Theorem 1.4** (`round_gap_majority_lemma`) on `Bool × Bool`, `n = 2`.
- `witness_good_approx_and_round`: simultaneously instantiates **Corollary 1.5**
  (`good_approx_lemma`) and **Corollary 1.6** (`good_approx_lemma_round`) on `Bool × Bool`, `n = 2`.
- `witness_disj_info_lb`: instantiates **Theorem 6.2** (`disj_info_lb`) on `k = 2`.
- `witness_ind_info_lb`: instantiates **Theorem 6.4** (`ind_info_lb`) on `N = 4, k = 2`.
- `witness_gap_hamming_lb`: instantiates **Theorem 6.6** (`gap_hamming_info_lb`,
  `gap_hamming_comm_lb`, `gap_hamming_ecomplexity_lb`) on `n = 4`.
- `witness_triangle_counting_space_lb`: instantiates **Theorem 6.8**
  (`triangle_counting_space_lb`) on a genuine exact adjacency-matrix streaming algorithm with
  `n = 10¹⁴`, `m = 10²¹`, `τ = 10`, `ε = 1 / 1600`, and `S = n²`.
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF Cslib.Streaming

namespace Papers.arxiv_2607_07396

public section

section Witnesses

open CommProtocol

/-- Trivial 1-round Alice-to-Bob protocol where Alice sends her full input `x : X` and Bob
computes `outFn x y`. -/
private noncomputable def fullSendProtocol {X Y A : Type} [Fintype X] [Nonempty X]
    (outFn : X → Y → A) : CommProtocol X Y A where
  rounds := 1
  Msg _ := X
  Pub := PUnit
  PrivA := PUnit
  PrivB := PUnit
  pubDist := PMF.pure PUnit.unit
  privADist _ := PMF.pure PUnit.unit
  privBDist _ := PMF.pure PUnit.unit
  speaker _ _ _ := true
  sendA _ _ x _ _ := x
  sendB _ _ _ _ _ := Classical.arbitrary X
  out m y _ _ := outFn (m ⟨0, Nat.zero_lt_one⟩) y

private theorem fullSendProtocol_outOf {X Y A : Type} [Fintype X] [Nonempty X]
    (outFn : X → Y → A) (ω : (fullSendProtocol outFn).Outcome) :
    (fullSendProtocol outFn).outOf ω = outFn ω.1 ω.2.1 := by
  have htr := (fullSendProtocol outFn).transcript_apply ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    ⟨0, Nat.zero_lt_one⟩
  have h0 : (fullSendProtocol outFn).transcriptOf ω ⟨0, Nat.zero_lt_one⟩ = ω.1 := by
    simpa [fullSendProtocol, transcriptOf] using htr
  change outFn ((fullSendProtocol outFn).transcriptOf ω ⟨0, Nat.zero_lt_one⟩) ω.2.1 = _
  rw [h0]

private theorem fullSendProtocol_success_one {X Y A : Type} [Fintype X] [Nonempty X]
    [Finite Y] (outFn : X → Y → A) (μ : PMF (X × Y)) (R : X → Y → A → Prop)
    (hR : ∀ x y, R x y (outFn x y)) :
    (fullSendProtocol outFn).successProb μ R = 1 := by
  classical
  let _ := Fintype.ofFinite Y
  rw [successProb, toOuterMeasure_toReal_eq_sum_ite]
  trans ∑ ω : (fullSendProtocol outFn).Outcome, ((fullSendProtocol outFn).fullLaw μ ω).toReal
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hmem : R ω.1 ω.2.1 ((fullSendProtocol outFn).outOf ω) := by
      rw [fullSendProtocol_outOf]; exact hR ω.1 ω.2.1
    simp [Set.mem_ofPred_eq, hmem]
  · exact sum_toReal _

private theorem unif_bool_beq_balanced :
    pmfExpect (uniformOfFintype (Bool × Bool)) (fun xy ↦ sign (xy.1 == xy.2)) = 0 := by
  rw [pmfExpect_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [uniformOfFintype_apply]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1.3**
(`gap_majority_lemma`) and **Theorem 1.4** (`round_gap_majority_lemma`) on `Bool × Bool`,
`n = 2`. -/
theorem witness_gap_majority_and_round :
    (∃ η : CommProtocol Bool Bool Bool,
      η.IsObsOutput ∧
      (501 / 1000 : ℝ) ≤ η.successProb (uniformOfFintype (Bool × Bool))
        (fun x y a ↦ a = (x == y))) ∧
    (∃ η : CommProtocol Bool Bool Bool,
      η.rounds = 1 ∧ η.AliceSpeaksLast ∧
      (501 / 1000 : ℝ) ≤ η.successProb (uniformOfFintype (Bool × Bool))
        (fun x y a ↦ a = (x == y))) := by
  let f : Bool → Bool → Bool := fun x y ↦ x == y
  let μ : PMF (Bool × Bool) := uniformOfFintype (Bool × Bool)
  let π : CommProtocol (Fin 2 → Bool) (Fin 2 → Bool) Bool :=
    fullSendProtocol (fun x y ↦ decide (0 ≤ sumFold f x y))
  have hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ 2) (GapMajRel f (1 / 100)) := by
    have h1 : π.successProb (prodPMF μ 2) (GapMajRel f (1 / 100)) = 1 :=
      fullSendProtocol_success_one _ _ _ fun x y ↦ by
        exact ⟨fun hge ↦ decide_eq_true (le_trans (by positivity) hge),
          fun hle ↦ decide_eq_false (not_le.mpr (lt_of_le_of_lt hle
            (neg_lt_zero.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))))⟩
    linarith
  have hlast : π.AliceSpeaksLast := ⟨Nat.zero_lt_one, fun _ _ ↦ rfl⟩
  obtain ⟨η₁, hobs, hsuc₁, _⟩ := gap_majority_lemma (by omega : 1 ≤ 2) f μ
    unif_bool_beq_balanced π hcorr
  obtain ⟨η₂, hr₂, hal₂, hsuc₂, _⟩ := round_gap_majority_lemma (by omega : 1 ≤ 2) f μ
    unif_bool_beq_balanced π hlast hcorr
  exact ⟨⟨η₁, hobs, hsuc₁⟩, ⟨η₂, hr₂, hal₂, hsuc₂⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 1.5**
(`good_approx_lemma`) and **Corollary 1.6** (`good_approx_lemma_round`) on `Bool × Bool`,
`n = 2`. -/
theorem witness_good_approx_and_round :
    (∃ η : CommProtocol Bool Bool Bool,
      η.IsObsOutput ∧
      (501 / 1000 : ℝ) ≤ η.successProb (uniformOfFintype (Bool × Bool))
        (fun x y a ↦ a = (x == y))) ∧
    (∃ η : CommProtocol Bool Bool Bool,
      η.rounds = 1 ∧ η.AliceSpeaksLast ∧
      (501 / 1000 : ℝ) ≤ η.successProb (uniformOfFintype (Bool × Bool))
        (fun x y a ↦ a = (x == y))) := by
  let f : Bool → Bool → Bool := fun x y ↦ x == y
  let μ : PMF (Bool × Bool) := uniformOfFintype (Bool × Bool)
  let π : CommProtocol (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
    fullSendProtocol (fun x y ↦ sumFold f x y)
  have hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ 2) (ApproxSumRel f (1 / 100)) := by
    have h1 : π.successProb (prodPMF μ 2) (ApproxSumRel f (1 / 100)) = 1 :=
      fullSendProtocol_success_one _ _ _ fun x y ↦ by
        rw [approxSumRel_iff, sub_self, abs_zero]
        positivity
    linarith
  have hlast : π.AliceSpeaksLast := ⟨Nat.zero_lt_one, fun _ _ ↦ rfl⟩
  obtain ⟨η₁, hobs, hsuc₁, _⟩ := good_approx_lemma (by omega : 1 ≤ 2) f μ
    unif_bool_beq_balanced π hcorr
  obtain ⟨η₂, hr₂, hal₂, hsuc₂, _⟩ := good_approx_lemma_round (by omega : 1 ≤ 2) f μ
    unif_bool_beq_balanced π hlast hcorr
  exact ⟨⟨η₁, hobs, hsuc₁⟩, ⟨η₂, hr₂, hal₂, hsuc₂⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 6.2** (`disj_info_lb`) on
`k = 2`. -/
theorem witness_disj_info_lb :
    ∃ π : CommProtocol (Finset (Fin 2)) (Finset (Fin 2)) Bool,
      (501 / 1000 : ℝ) ≤ π.successProb (disjDist 2 (by omega)) (fun x y a ↦ a = UniqueDisj 2 x y) ∧
      (2 : ℝ) / 28000000000000 ≤ π.infoCost (disjDist 2 (by omega)) := by
  let π : CommProtocol (Finset (Fin 2)) (Finset (Fin 2)) Bool :=
    fullSendProtocol (UniqueDisj 2)
  have hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (disjDist 2 (by omega)) (fun x y a ↦ a = UniqueDisj 2 x y) := by
    have h1 := fullSendProtocol_success_one (UniqueDisj 2) (disjDist 2 (by omega))
      (fun x y a ↦ a = UniqueDisj 2 x y) (fun _ _ ↦ rfl)
    linarith
  exact ⟨π, hcorr, disj_info_lb (by omega) π hcorr⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 6.4** (`ind_info_lb`) on
`N = 4, k = 2`. -/
theorem witness_ind_info_lb :
    ∃ π : CommProtocol (FixedWeightVec 4 2) (Fin 4) Bool,
      π.rounds = 1 ∧ π.AliceSpeaksLast ∧
      (2 : ℝ) / 500000 ≤ π.infoCost (indDist (N := 4) (k := 2) (by omega) (by omega)) := by
  have _ : Nonempty (FixedWeightVec 4 2) :=
    ⟨encodePairedVec (N := 4) (k := 2) (by omega) (fun _ ↦ true)⟩
  let π : CommProtocol (FixedWeightVec 4 2) (Fin 4) Bool :=
    fullSendProtocol (FixedWeightInd 4 2)
  have hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (indDist (N := 4) (k := 2) (by omega) (by omega))
        (fun S ℓ a ↦ a = FixedWeightInd 4 2 S ℓ) := by
    have h1 := fullSendProtocol_success_one (FixedWeightInd 4 2)
      (indDist (N := 4) (k := 2) (by omega) (by omega))
      (fun S ℓ a ↦ a = FixedWeightInd 4 2 S ℓ) (fun _ _ ↦ rfl)
    linarith
  have hlast : π.AliceSpeaksLast := ⟨Nat.zero_lt_one, fun _ _ ↦ rfl⟩
  exact ⟨π, rfl, hlast, ind_info_lb (by omega) (by omega) π rfl hlast hcorr⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 6.6**
(`gap_hamming_info_lb`, `gap_hamming_comm_lb`, `gap_hamming_ecomplexity_lb`) on `n = 4`. -/
theorem witness_gap_hamming_lb :
    (∃ π : CommProtocol (Fin 4 → Bool) (Fin 4 → Bool) Bool,
      (4 : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ π.infoCost (ghDist 4) ∧
      (4 : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ π.commCost) ∧
    (Nat.ceil ((4 : ℝ) / (12 * (ghBlockK : ℝ) ^ 2)) : ℕ∞) ≤
      Cslib.Communication.PublicCoin.ecomplexity (1 / 100) (GapHammingRel 4) Set.univ Set.univ := by
  let π : CommProtocol (Fin 4 → Bool) (Fin 4 → Bool) Bool :=
    fullSendProtocol (fun x y ↦ decide (0 ≤ ghInner x y))
  have hcorr : (99 / 100 : ℝ) ≤ π.successProb (ghDist 4) (GapHammingRel 4) := by
    have h1 : π.successProb (ghDist 4) (GapHammingRel 4) = 1 :=
      fullSendProtocol_success_one _ _ _ fun x y ↦ by
        rw [gapHammingRel_iff]
        exact ⟨fun hge ↦ decide_eq_true (le_trans (by positivity) hge), fun hle ↦ by
          rw [neg_mul] at hle
          exact decide_eq_false (not_le.mpr (lt_of_le_of_lt hle
            (neg_lt_zero.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))))⟩
    linarith
  exact ⟨⟨π, gap_hamming_info_lb (by omega) π hcorr, gap_hamming_comm_lb (by omega) π hcorr⟩,
    gap_hamming_ecomplexity_lb (n := 4) (by omega)⟩

/-- Exact adjacency-matrix streaming algorithm counting triangles on `Fin n` using `n²` bits of
space. -/
private noncomputable def exactTriangleStreamer (n : ℕ) :
    Algorithm (Fin n × Fin n → Bool) (Fin n × Fin n) ℝ where
  init _ := false
  update M e p := M p || decide (s(p.1, p.2) = s(e.1, e.2))
  output M :=
    let _ := Classical.decRel
      (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ p, M p = true ∧ e = s(p.1, p.2)}).Adj
    (((SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ p, M p = true ∧ e = s(p.1, p.2)}).cliqueFinset
      3).card : ℝ)

private theorem exactTriangleStreamer_state (n : ℕ) (s : List (Fin n × Fin n)) (p : Fin n × Fin n) :
    (exactTriangleStreamer n).state s p = true ↔ s(p.1, p.2) ∈ s.map fun q ↦ s(q.1, q.2) := by
  have hgen : ∀ (M : Fin n × Fin n → Bool) (t : List (Fin n × Fin n)),
      (exactTriangleStreamer n).stateFrom M t p = true ↔
        M p = true ∨ s(p.1, p.2) ∈ t.map fun q ↦ s(q.1, q.2) := by
    intro M t
    induction t generalizing M with
    | nil => simp [Algorithm.stateFrom]
    | cons e rest ih =>
      rw [Algorithm.stateFrom_cons, ih]
      simp [exactTriangleStreamer, or_assoc]
  simpa [Algorithm.state, exactTriangleStreamer] using hgen (exactTriangleStreamer n).init s

private theorem exactTriangleStreamer_run (n : ℕ) (s : List (Fin n × Fin n)) :
    (exactTriangleStreamer n).run s = (triangleCount n s : ℝ) := by
  classical
  have hG : SimpleGraph.fromEdgeSet
      {e : Sym2 (Fin n) | ∃ p, (exactTriangleStreamer n).state s p = true ∧ e = s(p.1, p.2)} =
      graphOfEdgeStream n s := by
    ext u v
    rw [SimpleGraph.fromEdgeSet_adj, graphOfEdgeStream_adj_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp, heq⟩, hne⟩
      rw [exactTriangleStreamer_state] at hp
      exact ⟨heq ▸ hp, hne⟩
    · rintro ⟨hmem, hne⟩
      exact ⟨⟨(u, v), (exactTriangleStreamer_state n s (u, v)).mpr hmem, rfl⟩, hne⟩
  dsimp only [Algorithm.run, exactTriangleStreamer, triangleCount]
  dsimp only [exactTriangleStreamer] at hG
  congr 2
  ext t
  simp only [SimpleGraph.mem_cliqueFinset_iff, hG]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 6.8**
(`triangle_counting_space_lb`) using `exactTriangleStreamer` at `n = 10¹⁴`, `m = 10²¹`, `τ = 10`,
`ε = 1 / 1600`, and `S = n²`. -/
theorem witness_triangle_counting_space_lb :
    ∃ (n m S : ℕ) (τ ε : ℝ) (μ : Randomized (Fin n × Fin n → Bool) (Fin n × Fin n) ℝ),
      m ≤ n ^ 2 ∧ 1 ≤ τ ∧
      τ ≤ (1 / 100000000000000000000 : ℝ) * min (m : ℝ) ((n : ℝ) ^ 3 / m) ∧
      0 < ε ∧ ε ≤ 1 / 1600 ∧
      μ.SpaceLE m S ∧ μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m ∧
      min (m : ℝ) ((m : ℝ) * n / (ε ^ 2 * τ)) / 40000000000000000 ≤ S := by
  let n : ℕ := 100000000000000
  let m : ℕ := 1000000000000000000000
  let S : ℕ := n * n
  let τ : ℝ := 10
  let ε : ℝ := 1 / 1600
  let μ : Randomized (Fin n × Fin n → Bool) (Fin n × Fin n) ℝ :=
    PMF.pure (exactTriangleStreamer n)
  have hm_le : m ≤ n ^ 2 := by norm_num [n, m]
  have hτ_lo : 1 ≤ τ := by norm_num [τ]
  have hτ_hi : τ ≤ (1 / 100000000000000000000 : ℝ) * min (m : ℝ) ((n : ℝ) ^ 3 / m) := by
    norm_num [n, m, τ]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hε_hi : ε ≤ 1 / 1600 := by norm_num [ε]
  have hspace : μ.SpaceLE m S := by
    refine Randomized.spaceLE_pure (Algorithm.spaceLE_of_card_le ?_)
    simp [S]
  have hsol : μ.Solves (1 / 1000) (TriangleCountingRel n τ ε) m := by
    have h0 : μ.Solves 0 (TriangleCountingRel n τ ε) m :=
      Randomized.solves_pure (exactTriangleStreamer n) fun s _ _ ↦ by
        rw [exactTriangleStreamer_run, sub_self, abs_zero]
        exact mul_nonneg hε_pos.le (Nat.cast_nonneg _)
    exact h0.mono (by norm_num) le_rfl
  exact ⟨n, m, S, τ, ε, μ, hm_le, hτ_lo, hτ_hi, hε_pos, hε_hi, hspace, hsol,
    triangle_counting_space_lb hm_le hτ_lo hτ_hi hε_pos hε_hi μ hspace hsol⟩

end Witnesses

end

end Papers.arxiv_2607_07396
