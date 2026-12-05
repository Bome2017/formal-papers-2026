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

public import Papers.arxiv_2607_07396.GapHamming
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Triangle Counting Model, Yao Reduction, and Tripartite Gadget (Section 6.2)

This module formalizes Section 6.2 of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- `graphOfEdgeStream`, `triangleCount`, `TriangleCountingRel`: single-pass streaming triangle
  counting (`6x2-triangle_counting.tex:6-7`) on `SimpleGraph.cliqueFinset 3` and
  `Cslib.Streaming.Randomized`.
- `ofStreamingDet`, `exists_oneWayProtocol_of_streaming`: Yao-averaging reduction from a
  randomized streaming algorithm with `S`-bit space bound to a 1-round Alice-to-Bob
  `CommProtocol` of communication cost `S`.
- **Claim 6.7 (`clm:pi_lb`, `6x2-triangle_counting.tex:29-35`)**: `claim_pi_lb`.
- `triAliceStream`, `triBobStream`, `triangleCount_triStream`: unified tripartite graph stream
  gadget and exact triangle count formula (`6x2-triangle_counting.tex:38-50`).
- **Claim 6.8 (`clm:pi_correct`, `6x2-triangle_counting.tex:47-53`)**: `claim_pi_correct`.
- **Theorem 6.6 (`thm:tricount_lb`, `6x2-triangle_counting.tex:13-15`)**:
  `triangle_counting_space_lb` across all parameter regimes (`ε² τ ≥ n`, `ε² τ < n ∧ τ ≥ n / c₂²`,
  and `τ < n / c₂²`).
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF Cslib.Streaming

namespace Papers.arxiv_2607_07396

public section

section TriangleCounting

open CommProtocol

/-! ### Streaming Triangle Counting Problem (`6x2-triangle_counting.tex:6-7`) -/

/-- Simple undirected graph on `Fin N_v` formed by an edge arrival stream. -/
@[expose] def graphOfEdgeStream (N_v : ℕ) (s : List (Fin N_v × Fin N_v)) :
    SimpleGraph (Fin N_v) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin N_v) | e ∈ s.map fun p ↦ s(p.1, p.2)}

/-- Adjacency characterization of `graphOfEdgeStream`. -/
theorem graphOfEdgeStream_adj_iff (N_v : ℕ) (s : List (Fin N_v × Fin N_v)) (u v : Fin N_v) :
    (graphOfEdgeStream N_v s).Adj u v ↔ s(u, v) ∈ (s.map fun p ↦ s(p.1, p.2)) ∧ u ≠ v := by
  simp only [graphOfEdgeStream, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]

/-- Exact number of triangles (3-cliques) in `graphOfEdgeStream N_v s`. -/
@[expose] noncomputable def triangleCount (N_v : ℕ) (s : List (Fin N_v × Fin N_v)) : ℕ :=
  let _ := Classical.decRel (graphOfEdgeStream N_v s).Adj
  ((graphOfEdgeStream N_v s).cliqueFinset 3).card

/-- **Streaming Triangle Counting** (`TriCount`, `6x2-triangle_counting.tex:6-7`):
given courtesy parameter `τ` (a factor-2 `O(1)`-approximation of `T`: `τ / 2 ≤ T ≤ 2 * τ`) and
multiplicative error `ε`, report `est` satisfying `|est - T| ≤ ε * T`. -/
@[expose] def TriangleCountingRel (N_v : ℕ) (τ ε : ℝ)
    (s : List (Fin N_v × Fin N_v)) (est : ℝ) : Prop :=
  let T : ℝ := triangleCount N_v s
  τ / 2 ≤ T ∧ T ≤ 2 * τ → |est - T| ≤ ε * T

/-- Monotonicity of `TriangleCountingRel` in the error parameter `ε`. -/
theorem triangleCountingRel_mono {N_v : ℕ} {τ ε ε' : ℝ} (hε : ε ≤ ε')
    {s : List (Fin N_v × Fin N_v)} {est : ℝ} (h : TriangleCountingRel N_v τ ε s est) :
    TriangleCountingRel N_v τ ε' s est := fun hT ↦
  (h hT).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-! ### Streaming-to-One-Way-Communication Reduction via Yao Averaging -/

/-- Deterministic 1-round Alice-to-Bob `CommProtocol` simulating a deterministic `S`-bit streaming
algorithm `A` on concatenated streams `u x ++ v y` with post-processing `d`. -/
@[expose] noncomputable def ofStreamingDet {σ α β : Type*} {X Y γ : Type}
    (A : Algorithm σ α β) (m_lim S : ℕ) (enc : σ → Cslib.BitString S)
    (u : X → List α) (v : Y → List α) (d : β → γ) : CommProtocol X Y γ where
  rounds := 1
  Msg _ := Cslib.BitString S
  Pub := PUnit
  PrivA := PUnit
  PrivB := PUnit
  pubDist := PMF.pure PUnit.unit
  privADist _ := PMF.pure PUnit.unit
  privBDist _ := PMF.pure PUnit.unit
  speaker _ _ _ := true
  sendA _ _ x _ _ := enc (A.state (u x))
  sendB _ _ _ _ _ := fun _ ↦ false
  out m y _ _ :=
    let _ : Nonempty σ := ⟨A.init⟩
    d (A.output (A.stateFrom
      (Function.invFunOn enc (A.reachable m_lim) (m ⟨0, Nat.zero_lt_one⟩)) (v y)))

/-- `ofStreamingDet` has 1 round. -/
theorem rounds_ofStreamingDet {σ α β : Type*} {X Y γ : Type}
    (A : Algorithm σ α β) (m_lim S : ℕ) (enc : σ → Cslib.BitString S)
    (u : X → List α) (v : Y → List α) (d : β → γ) :
    (ofStreamingDet A m_lim S enc u v d).rounds = 1 := rfl

/-- `ofStreamingDet` has Alice speaking in its sole round. -/
theorem aliceSpeaksLast_ofStreamingDet {σ α β : Type*} {X Y γ : Type}
    (A : Algorithm σ α β) (m_lim S : ℕ) (enc : σ → Cslib.BitString S)
    (u : X → List α) (v : Y → List α) (d : β → γ) :
    (ofStreamingDet A m_lim S enc u v d).AliceSpeaksLast :=
  ⟨Nat.zero_lt_one, fun _ _ ↦ rfl⟩

/-- `ofStreamingDet` has communication cost exactly `S` bits. -/
theorem commCost_ofStreamingDet {σ α β : Type*} {X Y γ : Type}
    (A : Algorithm σ α β) (m_lim S : ℕ) (enc : σ → Cslib.BitString S)
    (u : X → List α) (v : Y → List α) (d : β → γ) :
    (ofStreamingDet A m_lim S enc u v d).commCost = S := by
  rw [commCost]
  change ∑ _t : Fin 1, Real.logb 2 (Fintype.card (Cslib.BitString S) : ℝ) = S
  rw [Fin.sum_univ_one]
  have hcard : Fintype.card (Cslib.BitString S) = 2 ^ S := by
    simp [Cslib.BitString]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]

/-- Pointwise output of `ofStreamingDet` agrees with `d (A.run (u x ++ v y))` whenever `enc` is
injective on `A.reachable m_lim` and `(u x).length ≤ m_lim`. -/
theorem outOf_ofStreamingDet {σ α β : Type*} {X Y γ : Type}
    (A : Algorithm σ α β) {m_lim S : ℕ} {enc : σ → Cslib.BitString S}
    (henc : Set.InjOn enc (A.reachable m_lim))
    (u : X → List α) (v : Y → List α) (d : β → γ)
    (ω : (ofStreamingDet A m_lim S enc u v d).Outcome) (hu : (u ω.1).length ≤ m_lim) :
    (ofStreamingDet A m_lim S enc u v d).outOf ω = d (A.run (u ω.1 ++ v ω.2.1)) := by
  have _ : Nonempty σ := ⟨A.init⟩
  have htr : (ofStreamingDet A m_lim S enc u v d).transcriptOf ω ⟨0, Nat.zero_lt_one⟩ =
      enc (A.state (u ω.1)) := by
    have h := (ofStreamingDet A m_lim S enc u v d).transcript_apply ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1
      ω.2.2.2.2 ⟨0, Nat.zero_lt_one⟩
    simpa [ofStreamingDet, transcriptOf] using h
  have hdec : Function.invFunOn enc (A.reachable m_lim) (enc (A.state (u ω.1))) =
      A.state (u ω.1) :=
    henc.leftInvOn_invFunOn (A.state_mem_reachable hu)
  change d (A.output (A.stateFrom
    (Function.invFunOn enc (A.reachable m_lim)
      ((ofStreamingDet A m_lim S enc u v d).transcriptOf ω ⟨0, Nat.zero_lt_one⟩))
    (v ω.2.1))) = _
  rw [htr, hdec, Algorithm.run, Algorithm.state_append]

/-- **Yao averaging for randomized streaming**: any `S`-bit randomized streaming algorithm solving
`R_s` on length-`≤ m_lim` streams with error `≤ δ_s` yields a deterministic 1-round `CommProtocol`
of communication cost `S` solving `R_c` over `ν` with error `≤ δ_s + δ_g`, where `δ_g` bounds the
probability of leaving a good input set `G` on which `R_s` implies `R_c ∘ d`. -/
theorem exists_oneWayProtocol_of_streaming {σ α β : Type*} {X Y γ : Type}
    [Finite X] [Finite Y]
    (μ : Randomized σ α β) {m_lim S : ℕ} {δ_s δ_g : ℝ}
    {R_s : List α → β → Prop} {R_c : X → Y → γ → Prop}
    (hspace : μ.SpaceLE m_lim S) (hsol : μ.Solves δ_s R_s m_lim)
    (ν : PMF (X × Y)) (u : X → List α) (v : Y → List α) (d : β → γ)
    (hlen : ∀ x y, (u x ++ v y).length ≤ m_lim)
    (G : Set (X × Y)) (hδs : 0 ≤ δ_s) (hδg : 0 ≤ δ_g)
    (hG_prob : (ν.toOuterMeasure Gᶜ).toReal ≤ δ_g)
    (hG_imp : ∀ x y, (x, y) ∈ G → ∀ est, R_s (u x ++ v y) est → R_c x y (d est)) :
    ∃ π : CommProtocol X Y γ,
      π.rounds = 1 ∧ π.AliceSpeaksLast ∧ π.commCost = S ∧
      π.errorProb ν R_c ≤ δ_s + δ_g := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let bad : Algorithm σ α β → X × Y → Prop :=
    fun A xy ↦ ¬R_c xy.1 xy.2 (d (A.run (u xy.1 ++ v xy.2)))
  have havg_enn : ∑' A : Algorithm σ α β, μ A * ν.toOuterMeasure {xy | bad A xy} ≤
      ENNReal.ofReal (δ_s + δ_g) := by
    have hton : (∑' A : Algorithm σ α β, μ A * ν.toOuterMeasure {xy | bad A xy}) =
        ∑ xy : X × Y, ν xy * μ.toOuterMeasure {A | bad A xy} := by
      have h1 (A : Algorithm σ α β) :
          μ A * ν.toOuterMeasure {xy | bad A xy} =
            ∑' xy : X × Y, if bad A xy then μ A * ν xy else 0 := by
        rw [PMF.toOuterMeasure_apply_fintype, Finset.mul_sum, tsum_fintype]
        refine Finset.sum_congr rfl fun xy _ ↦ ?_
        by_cases h : bad A xy <;> simp [Set.mem_ofPred_eq, h]
      simp_rw [h1]
      rw [tsum_comm, tsum_fintype]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun A ↦ ?_
      by_cases h : bad A xy <;> simp [Set.mem_ofPred_eq, h, mul_comm]
    rw [hton]
    have hpt (xy : X × Y) :
        μ.toOuterMeasure {A | bad A xy} ≤
          if xy ∈ G then ENNReal.ofReal δ_s else 1 := by
      by_cases hxy : xy ∈ G
      · rw [ite_eq_left hxy]
        have hsub : {A | bad A xy} ⊆ {A | ¬R_s (u xy.1 ++ v xy.2) (A.run (u xy.1 ++ v xy.2))} :=
          fun A hA hRs ↦ hA (hG_imp xy.1 xy.2 hxy _ hRs)
        have hle1 : (μ.toOuterMeasure {A | bad A xy}).toReal ≤ δ_s :=
          (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)).trans
            (hsol (u xy.1 ++ v xy.2) (hlen xy.1 xy.2))
        exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδs).mpr hle1
      · rw [ite_eq_right hxy, PMF.toOuterMeasure_apply]
        exact (tsum_le_tsum fun A ↦ by by_cases h : A ∈ {A | bad A xy} <;> simp [h]).trans_eq
          μ.tsum_coe
    calc ∑ xy : X × Y, ν xy * μ.toOuterMeasure {A | bad A xy}
        ≤ ∑ xy : X × Y, ν xy * (if xy ∈ G then ENNReal.ofReal δ_s else 1) :=
          Finset.sum_le_sum fun xy _ ↦ mul_le_mul_of_nonneg_left (hpt xy) zero_le
      _ ≤ ∑ xy : X × Y, (ν xy * ENNReal.ofReal δ_s + if xy ∈ Gᶜ then ν xy else 0) :=
          Finset.sum_le_sum fun xy _ ↦ by
            by_cases hxy : xy ∈ G
            · simp [hxy]
            · simp only [hxy, ↓reduceIte, mul_one, Set.mem_compl_iff, not_false_eq_true]
              exact le_add_self
      _ = (∑ xy : X × Y, ν xy) * ENNReal.ofReal δ_s + ν.toOuterMeasure Gᶜ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.toOuterMeasure_apply_fintype]
          congr 1
          refine Finset.sum_congr rfl fun xy _ ↦ ?_
          by_cases hxy : xy ∈ Gᶜ <;> simp [hxy]
      _ = ENNReal.ofReal δ_s + ν.toOuterMeasure Gᶜ := by
          have hsum1 : ∑ xy : X × Y, ν xy = 1 := (tsum_fintype _).symm.trans ν.tsum_coe
          rw [hsum1, one_mul]
      _ ≤ ENNReal.ofReal δ_s + ENNReal.ofReal δ_g :=
          add_le_add le_rfl
            ((ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδg).mpr hG_prob)
      _ = ENNReal.ofReal (δ_s + δ_g) := (ENNReal.ofReal_add hδs hδg).symm
  have hex : ∃ A ∈ μ.support, ν.toOuterMeasure {xy | bad A xy} ≤ ENNReal.ofReal (δ_s + δ_g) := by
    by_contra hno
    push Not at hno
    obtain ⟨A₀, hA₀⟩ := μ.support_nonempty
    have hlt_A₀ : μ A₀ * ENNReal.ofReal (δ_s + δ_g) <
        μ A₀ * ν.toOuterMeasure {xy | bad A₀ xy} := by
      rw [mul_comm (μ A₀), mul_comm (μ A₀)]
      exact ENNReal.mul_lt_mul_left ((PMF.mem_support_iff μ A₀).mp hA₀) (PMF.apply_ne_top μ A₀)
        (hno A₀ hA₀)
    have hle_other : ∀ A : Algorithm σ α β,
        (if A = A₀ then 0 else μ A * ENNReal.ofReal (δ_s + δ_g)) ≤
          if A = A₀ then 0 else μ A * ν.toOuterMeasure {xy | bad A xy} := fun A ↦ by
      split_ifs with hA
      · exact le_rfl
      · by_cases h0 : μ A = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hno A ((PMF.mem_support_iff μ A).mpr h0)).le zero_le
    have hsplit1 : ENNReal.ofReal (δ_s + δ_g) =
        μ A₀ * ENNReal.ofReal (δ_s + δ_g) +
          ∑' A, if A = A₀ then 0 else μ A * ENNReal.ofReal (δ_s + δ_g) := by
      have h1 : ENNReal.ofReal (δ_s + δ_g) = ∑' A, μ A * ENNReal.ofReal (δ_s + δ_g) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      conv_lhs => rw [h1]
      exact tsum_eq_add_tsum_ite A₀
    have hsplit2 : (∑' A, μ A * ν.toOuterMeasure {xy | bad A xy}) =
        μ A₀ * ν.toOuterMeasure {xy | bad A₀ xy} +
          ∑' A, if A = A₀ then 0 else μ A * ν.toOuterMeasure {xy | bad A xy} :=
      tsum_eq_add_tsum_ite A₀
    have hfin : (∑' A, if A = A₀ then 0 else μ A * ENNReal.ofReal (δ_s + δ_g)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := δ_s + δ_g)) ?_
      calc (∑' A, if A = A₀ then 0 else μ A * ENNReal.ofReal (δ_s + δ_g))
          ≤ μ A₀ * ENNReal.ofReal (δ_s + δ_g) +
              ∑' A, if A = A₀ then 0 else μ A * ENNReal.ofReal (δ_s + δ_g) := le_add_self
        _ = ENNReal.ofReal (δ_s + δ_g) := hsplit1.symm
    have hstrict : ENNReal.ofReal (δ_s + δ_g) < ∑' A, μ A * ν.toOuterMeasure {xy | bad A xy} := by
      rw [hsplit1, hsplit2]
      exact ENNReal.add_lt_add_of_lt_of_le hfin hlt_A₀ (tsum_le_tsum hle_other)
    exact not_lt_of_ge havg_enn hstrict
  rcases hex with ⟨A, hA_supp, hA_err⟩
  obtain ⟨enc, henc⟩ := hspace A hA_supp
  let π := ofStreamingDet A m_lim S enc u v d
  refine ⟨π, rfl, aliceSpeaksLast_ofStreamingDet A m_lim S enc u v d,
    commCost_ofStreamingDet A m_lim S enc u v d, ?_⟩
  have herr_eq : π.errorProb ν R_c = (ν.toOuterMeasure {xy | bad A xy}).toReal := by
    rw [CommProtocol.errorProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite,
      toOuterMeasure_toReal_eq_sum_ite]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum1 (f : PUnit → PUnit → PUnit → ℝ) :
        ∑ a : PUnit, ∑ b : PUnit, ∑ c : PUnit, f a b c = f PUnit.unit PUnit.unit PUnit.unit := by
      simp
    change ∑ a : PUnit, ∑ b : PUnit, ∑ c : PUnit, _ = _
    rw [hsum1]
    have hfl : (ofStreamingDet A m_lim S enc u v d).fullLaw ν
        (x, y, PUnit.unit, PUnit.unit, PUnit.unit) = ν (x, y) :=
      (CommProtocol.fullLaw_apply (ofStreamingDet A m_lim S enc u v d) ν x y
        PUnit.unit PUnit.unit PUnit.unit).trans (by
          have h1 : (PMF.pure PUnit.unit) PUnit.unit = 1 := PMF.pure_apply_self PUnit.unit
          change ν (x, y) * (PMF.pure PUnit.unit) PUnit.unit *
            (PMF.pure PUnit.unit) PUnit.unit * (PMF.pure PUnit.unit) PUnit.unit = ν (x, y)
          rw [h1, mul_one, mul_one, mul_one])
    have hu : (u x).length ≤ m_lim := by
      have := hlen x y; rw [List.length_append] at this; omega
    have hout := outOf_ofStreamingDet A henc u v d (x, y, PUnit.unit, PUnit.unit, PUnit.unit) hu
    dsimp only [π]
    rw [hfl]
    simp only [Set.mem_ofPred_eq, hout, bad]
  rw [herr_eq]
  exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by linarith)).mp hA_err

/-! ### Claim 6.7 (`clm:pi_lb`, `6x2-triangle_counting.tex:29-35`) -/

/-- **Claim 6.7 (`clm:pi_lb`, `6x2-triangle_counting.tex:29-35`)**: any 1-round Alice-to-Bob
protocol computing `FixedWeightInd (k * k) w` summed over `t` i.i.d. instances from `indDist` to
within `± 0.01 √t` with probability `≥ 0.99` has internal information cost (and communication cost)
at least `t * (w / 500000 - 56 - 8 log₂ t)`. -/
theorem claim_pi_lb {t k w : ℕ} (ht : 1 ≤ t) (hw : 1 ≤ w) (h2w : 2 * w ≤ k * k)
    (π : CommProtocol (Fin t → FixedWeightVec (k * k) w) (Fin t → Fin (k * k)) ℝ)
    (h1 : π.rounds = 1) (hlast : π.AliceSpeaksLast)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF (indDist hw h2w) t)
      (ApproxSumRel (FixedWeightInd (k * k) w) (1 / 100))) :
    (t : ℝ) * ((w : ℝ) / 500000 - 56 - 8 * Real.logb 2 t) ≤
      π.infoCost (prodPMF (indDist hw h2w) t) := by
  obtain ⟨η, hrη, halη, hsucη, hICη⟩ := good_approx_lemma_round ht
    (FixedWeightInd (k * k) w) (indDist hw h2w) (indDist_balanced hw h2w) π hlast hcorr
  have hlbη : (w : ℝ) / 500000 ≤ η.infoCost (indDist hw h2w) :=
    ind_info_lb hw h2w η (hrη.trans h1) halη hsucη
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hdiv : (w : ℝ) / 500000 - 56 - 8 * Real.logb 2 t ≤
      π.infoCost (prodPMF (indDist hw h2w) t) / t := by linarith
  have hmul := (le_div_iff₀ ht_pos).mp hdiv
  linarith

/-! ### Tripartite Graph Stream Gadget and Triangle Count (`6x2-triangle_counting.tex:38-50`) -/

/-- Vertex-index helper for apex vertex `q : Fin a` in `[0, a)`. -/
@[expose] def triApexV {n a t b k d_dum : ℕ} (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (q : Fin a) : Fin n :=
  ⟨q.val, by omega⟩

/-- Vertex-index helper for Alice-side bipartite vertex `(i, j, r)` in `[a, a + t b k)`. -/
@[expose] def triLeftV {n a t b k d_dum : ℕ} (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (i : Fin t) (j : Fin b) (r : Fin k) : Fin n :=
  ⟨a + ((i.val * b + j.val) * k + r.val), by
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + r.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [r.isLt]
    have h2tbk : 2 * t * b * k = 2 * (t * b * k) := by ring
    omega⟩

/-- Vertex-index helper for Bob-side bipartite vertex `(i, j, c)` in `[a + t b k, a + 2 t b k)`. -/
@[expose] def triRightV {n a t b k d_dum : ℕ} (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (i : Fin t) (j : Fin b) (c : Fin k) : Fin n :=
  ⟨a + t * b * k + ((i.val * b + j.val) * k + c.val), by
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + c.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [c.isLt]
    have h2tbk : 2 * t * b * k = 2 * (t * b * k) := by ring
    omega⟩

/-- Vertex-index helper for dummy-gadget left vertex `u : Fin d_dum`. -/
@[expose] def triDumLeftV {n a t b k d_dum : ℕ} (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (u : Fin d_dum) : Fin n :=
  ⟨a + 2 * t * b * k + u.val, by omega⟩

/-- Vertex-index helper for dummy-gadget right vertex `u : Fin d_dum`. -/
@[expose] def triDumRightV {n a t b k d_dum : ℕ} (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (u : Fin d_dum) : Fin n :=
  ⟨a + 2 * t * b * k + d_dum + u.val, by omega⟩

/-- Row index `e / k` for `e : Fin (k * k)`. -/
@[expose] def gridRow {k : ℕ} (e : Fin (k * k)) : Fin k :=
  ⟨e.val / k, (Nat.div_lt_iff_lt_mul (by
    by_contra hk; push Not at hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; exact Fin.elim0 e)).mpr e.isLt⟩

/-- Column index `e % k` for `e : Fin (k * k)`. -/
@[expose] def gridCol {k : ℕ} (e : Fin (k * k)) : Fin k :=
  ⟨e.val % k, Nat.mod_lt _ (by
    by_contra hk; push Not at hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; exact Fin.elim0 e)⟩

theorem gridRow_gridCol_inj {k : ℕ} {e₁ e₂ : Fin (k * k)}
    (hr : gridRow e₁ = gridRow e₂) (hc : gridCol e₁ = gridCol e₂) : e₁ = e₂ := by
  apply Fin.ext
  have h1 := congrArg Fin.val hr
  have h2 := congrArg Fin.val hc
  dsimp only [gridRow, gridCol] at h1 h2
  have hd1 := Nat.div_add_mod e₁.val k
  have hd2 := Nat.div_add_mod e₂.val k
  rw [← hd1, ← hd2, h1, h2]

/-- Alice's edge stream: for each block `i : Fin t`, mini-block `j : Fin b`, and `1`-entry `e` of
`S i`, emit the bipartite edge `(triLeftV i j (gridRow e), triRightV i j (gridCol e))`. -/
@[expose] def triAliceStream {n a t b k d_dum w : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (S : Fin t → FixedWeightVec (k * k) w) : List (Fin n × Fin n) :=
  (List.finRange t).flatMap fun i ↦
    (List.finRange b).flatMap fun j ↦
      ((List.finRange (k * k)).filter fun e ↦ (S i).1 e).map fun e ↦
        (triLeftV hV i j (gridRow e), triRightV hV i j (gridCol e))

/-- Bob's edge stream: for each `(i, j)` and apex `q : Fin a`, connect `triApexV q` to both
endpoints of `ℓ i`, plus `d_dum` fixed dummy triangles per apex vertex. -/
@[expose] def triBobStream {n a t b k d_dum : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (ℓ : Fin t → Fin (k * k)) : List (Fin n × Fin n) :=
  ((List.finRange t).flatMap fun i ↦
    (List.finRange b).flatMap fun j ↦
      (List.finRange a).flatMap fun q ↦
        [(triApexV hV q, triLeftV hV i j (gridRow (ℓ i))),
         (triApexV hV q, triRightV hV i j (gridCol (ℓ i)))]) ++
  ((List.finRange d_dum).flatMap fun u ↦
    (triDumLeftV hV u, triDumRightV hV u) ::
      (List.finRange a).flatMap fun q ↦
        [(triApexV hV q, triDumLeftV hV u), (triApexV hV q, triDumRightV hV u)])

/-- Exact length of Alice's stream: `t * b * w`. -/
theorem length_triAliceStream {n a t b k d_dum w : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (S : Fin t → FixedWeightVec (k * k) w) :
    (triAliceStream hV S).length = t * b * w := by
  have hfilt (i : Fin t) : ((List.finRange (k * k)).filter fun e ↦ (S i).1 e).length = w := by
    have hcard := (S i).2
    have hnodup : ((List.finRange (k * k)).filter fun e ↦ (S i).1 e).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    convert hcard using 2
    ext e
    simp
  simp only [triAliceStream, List.length_flatMap, List.length_map, hfilt, List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- Exact length of Bob's stream: `2 * t * b * a + d_dum * (1 + 2 * a)`. -/
theorem length_triBobStream {n a t b k d_dum : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (ℓ : Fin t → Fin (k * k)) :
    (triBobStream hV ℓ).length = 2 * t * b * a + d_dum * (1 + 2 * a) := by
  simp only [triBobStream, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- Injectivity of `triLeftV`. -/
private theorem triLeftV_inj {n a t b k d_dum : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    {i₁ i₂ : Fin t} {j₁ j₂ : Fin b} {r₁ r₂ : Fin k}
    (h : triLeftV hV i₁ j₁ r₁ = triLeftV hV i₂ j₂ r₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h
  dsimp only [triLeftV] at hv
  have h1 : (i₁.val * b + j₁.val) * k + r₁.val = (i₂.val * b + j₂.val) * k + r₂.val := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 r₁
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₁
  have hq : i₁.val * b + j₁.val = i₂.val * b + j₂.val := by
    have d1 := congrArg (· / k) h1
    rw [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt r₁.isLt, add_zero,
      mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt r₂.isLt, add_zero] at d1
    exact d1
  have hr : r₁.val = r₂.val := by
    have m1 := congrArg (· % k) h1
    rw [mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
      mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt r₂.isLt] at m1
    exact m1
  have hi : i₁.val = i₂.val := by
    have d2 := congrArg (· / b) hq
    rw [mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt j₁.isLt, add_zero,
      mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt j₂.isLt, add_zero] at d2
    exact d2
  have hj : j₁.val = j₂.val := by
    have m2 := congrArg (· % b) hq
    rw [mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt,
      mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt] at m2
    exact m2
  exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext hr⟩

/-- Injectivity of `triRightV`. -/
private theorem triRightV_inj {n a t b k d_dum : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    {i₁ i₂ : Fin t} {j₁ j₂ : Fin b} {c₁ c₂ : Fin k}
    (h : triRightV hV i₁ j₁ c₁ = triRightV hV i₂ j₂ c₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ c₁ = c₂ := by
  have hv := congrArg Fin.val h
  dsimp only [triRightV] at hv
  have h1 : (i₁.val * b + j₁.val) * k + c₁.val = (i₂.val * b + j₂.val) * k + c₂.val := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 c₁
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₁
  have hq : i₁.val * b + j₁.val = i₂.val * b + j₂.val := by
    have d1 := congrArg (· / k) h1
    rw [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt c₁.isLt, add_zero,
      mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt c₂.isLt, add_zero] at d1
    exact d1
  have hc : c₁.val = c₂.val := by
    have m1 := congrArg (· % k) h1
    rw [mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt,
      mul_comm _ k, Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.isLt] at m1
    exact m1
  have hi : i₁.val = i₂.val := by
    have d2 := congrArg (· / b) hq
    rw [mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt j₁.isLt, add_zero,
      mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt j₂.isLt, add_zero] at d2
    exact d2
  have hj : j₁.val = j₂.val := by
    have m2 := congrArg (· % b) hq
    rw [mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt,
      mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt] at m2
    exact m2
  exact ⟨Fin.ext hi, Fin.ext hj, Fin.ext hc⟩

/-- Characterization of edges in `graphOfEdgeStream n (triAliceStream hV S ++ triBobStream hV ℓ)`.
-/
private theorem triStream_adj_iff {n a t b k d_dum w : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (S : Fin t → FixedWeightVec (k * k) w) (ℓ : Fin t → Fin (k * k)) (u v : Fin n) :
    (graphOfEdgeStream n (triAliceStream hV S ++ triBobStream hV ℓ)).Adj u v ↔
      (∃ i j e, (S i).1 e = true ∧
        s(u, v) = s(triLeftV hV i j (gridRow e), triRightV hV i j (gridCol e))) ∨
      (∃ i j q, s(u, v) = s(triApexV hV q, triLeftV hV i j (gridRow (ℓ i))) ∨
        s(u, v) = s(triApexV hV q, triRightV hV i j (gridCol (ℓ i)))) ∨
      (∃ u' : Fin d_dum, s(u, v) = s(triDumLeftV hV u', triDumRightV hV u') ∨
        ∃ q : Fin a, s(u, v) = s(triApexV hV q, triDumLeftV hV u') ∨
          s(u, v) = s(triApexV hV q, triDumRightV hV u')) := by
  have hne_of_eq : ∀ {x y : Fin n}, x.val < y.val → s(u, v) = s(x, y) → u ≠ v := by
    intro x y hlt heq huv; subst huv
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hA_lt (i : Fin t) (j : Fin b) (r c : Fin k) :
      (triLeftV hV i j r).val < (triRightV hV i j c).val := by
    dsimp only [triLeftV, triRightV]
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + r.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [r.isLt]
    omega
  have hZL_lt (q : Fin a) (i : Fin t) (j : Fin b) (r : Fin k) :
      (triApexV hV q).val < (triLeftV hV i j r).val := by
    dsimp only [triApexV, triLeftV]; omega
  have hZR_lt (q : Fin a) (i : Fin t) (j : Fin b) (c : Fin k) :
      (triApexV hV q).val < (triRightV hV i j c).val := by
    dsimp only [triApexV, triRightV]; omega
  have hDL_lt (u' : Fin d_dum) : (triDumLeftV hV u').val < (triDumRightV hV u').val := by
    dsimp only [triDumLeftV, triDumRightV]; omega
  have hZDL_lt (q : Fin a) (u' : Fin d_dum) : (triApexV hV q).val < (triDumLeftV hV u').val := by
    dsimp only [triApexV, triDumLeftV]; omega
  have hZDR_lt (q : Fin a) (u' : Fin d_dum) : (triApexV hV q).val < (triDumRightV hV u').val := by
    dsimp only [triApexV, triDumRightV]; omega
  rw [graphOfEdgeStream, SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append, triAliceStream, triBobStream,
    List.mem_flatMap, List.mem_finRange, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false, true_and]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hmem, hxy⟩, _⟩
    rcases hmem with ⟨i, j, e, he, hpeq⟩ | (⟨i, j, q, hpeq | hpeq⟩ | ⟨u', hpeq | ⟨q, hpeq | hpeq⟩⟩)
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inl ⟨i, j, e, he, hxy.symm⟩
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨i, j, q, Or.inl hxy.symm⟩)
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨i, j, q, Or.inr hxy.symm⟩)
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨u', Or.inl hxy.symm⟩)
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨u', Or.inr ⟨q, Or.inl hxy.symm⟩⟩)
    · rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨u', Or.inr ⟨q, Or.inr hxy.symm⟩⟩)
  · rintro (⟨i, j, e, he, heq⟩ | ⟨i, j, q, heq | heq⟩ | ⟨u', heq | ⟨q, heq | heq⟩⟩)
    · exact ⟨⟨_, Or.inl ⟨i, j, e, he, rfl⟩, heq.symm⟩, hne_of_eq (hA_lt i j _ _) heq⟩
    · exact ⟨⟨_, Or.inr (Or.inl ⟨i, j, q, Or.inl rfl⟩), heq.symm⟩,
        hne_of_eq (hZL_lt q i j _) heq⟩
    · exact ⟨⟨_, Or.inr (Or.inl ⟨i, j, q, Or.inr rfl⟩), heq.symm⟩,
        hne_of_eq (hZR_lt q i j _) heq⟩
    · exact ⟨⟨_, Or.inr (Or.inr ⟨u', Or.inl rfl⟩), heq.symm⟩, hne_of_eq (hDL_lt u') heq⟩
    · exact ⟨⟨_, Or.inr (Or.inr ⟨u', Or.inr ⟨q, Or.inl rfl⟩⟩), heq.symm⟩,
        hne_of_eq (hZDL_lt q u') heq⟩
    · exact ⟨⟨_, Or.inr (Or.inr ⟨u', Or.inr ⟨q, Or.inr rfl⟩⟩), heq.symm⟩,
        hne_of_eq (hZDR_lt q u') heq⟩

/-- Exact triangle count of the tripartite graph stream (`6x2-triangle_counting.tex:50`):
`T = a * b * #{i | FixedWeightInd (k * k) w (S i) (ℓ i) = true} + a * d_dum`. -/
theorem triangleCount_triStream {n a t b k d_dum w : ℕ}
    (hV : a + 2 * t * b * k + 2 * d_dum ≤ n)
    (S : Fin t → FixedWeightVec (k * k) w) (ℓ : Fin t → Fin (k * k)) :
    triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) =
      a * b * (Finset.univ.filter fun i : Fin t ↦
        FixedWeightInd (k * k) w (S i) (ℓ i) = true).card + a * d_dum := by
  classical
  have h2tbk : 2 * t * b * k = 2 * (t * b * k) := by ring
  let G := graphOfEdgeStream n (triAliceStream hV S ++ triBobStream hV ℓ)
  let ITrue := {i : Fin t // FixedWeightInd (k * k) w (S i) (ℓ i) = true}
  let f : (ITrue × Fin b × Fin a) ⊕ (Fin d_dum × Fin a) → Finset (Fin n) := fun x ↦
    match x with
    | Sum.inl ⟨⟨i, _⟩, j, q⟩ =>
      {triApexV hV q, triLeftV hV i j (gridRow (ℓ i)), triRightV hV i j (gridCol (ℓ i))}
    | Sum.inr ⟨u, q⟩ => {triApexV hV q, triDumLeftV hV u, triDumRightV hV u}
  have hZL_lt (q : Fin a) (i : Fin t) (j : Fin b) (r : Fin k) :
      (triApexV hV q).val < (triLeftV hV i j r).val := by
    dsimp only [triApexV, triLeftV]; omega
  have hLR_lt (i : Fin t) (j : Fin b) (r c : Fin k) :
      (triLeftV hV i j r).val < (triRightV hV i j c).val := by
    dsimp only [triLeftV, triRightV]
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + r.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [r.isLt]
    omega
  have hZDL_lt (q : Fin a) (u : Fin d_dum) : (triApexV hV q).val < (triDumLeftV hV u).val := by
    dsimp only [triApexV, triDumLeftV]; omega
  have hDLR_lt (u : Fin d_dum) : (triDumLeftV hV u).val < (triDumRightV hV u).val := by
    dsimp only [triDumLeftV, triDumRightV]; omega
  -- Every vertex in the 5 parts falls into disjoint numerical intervals.
  have hZ_lt (q : Fin a) : (triApexV hV q).val < a := q.isLt
  have hL_rng (i : Fin t) (j : Fin b) (r : Fin k) :
      a ≤ (triLeftV hV i j r).val ∧ (triLeftV hV i j r).val < a + t * b * k := by
    dsimp only [triLeftV]
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + r.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [r.isLt]
    omega
  have hR_rng (i : Fin t) (j : Fin b) (c : Fin k) :
      a + t * b * k ≤ (triRightV hV i j c).val ∧
        (triRightV hV i j c).val < a + 2 * t * b * k := by
    dsimp only [triRightV]
    have h1 : i.val * b + j.val < t * b := by
      have : i.val + 1 ≤ t := i.isLt; nlinarith [j.isLt]
    have h2 : (i.val * b + j.val) * k + c.val < t * b * k := by
      have : i.val * b + j.val + 1 ≤ t * b := h1; nlinarith [c.isLt]
    omega
  have hDL_rng (u : Fin d_dum) :
      a + 2 * t * b * k ≤ (triDumLeftV hV u).val ∧
        (triDumLeftV hV u).val < a + 2 * t * b * k + d_dum := by
    dsimp only [triDumLeftV]; omega
  have hDR_rng (u : Fin d_dum) :
      a + 2 * t * b * k + d_dum ≤ (triDumRightV hV u).val ∧
        (triDumRightV hV u).val < a + 2 * t * b * k + 2 * d_dum := by
    dsimp only [triDumRightV]; omega
  -- Helper: adjacent pair `(x, y)` with `x < y` can only have one of 6 exact forms.
  have hadj_ord : ∀ {x y : Fin n}, G.Adj x y → x.val < y.val →
      (∃ i j e, (S i).1 e = true ∧ x = triLeftV hV i j (gridRow e) ∧
        y = triRightV hV i j (gridCol e)) ∨
      (∃ i j q, x = triApexV hV q ∧
        (y = triLeftV hV i j (gridRow (ℓ i)) ∨ y = triRightV hV i j (gridCol (ℓ i)))) ∨
      (∃ u : Fin d_dum, (x = triDumLeftV hV u ∧ y = triDumRightV hV u) ∨
        ∃ q : Fin a, x = triApexV hV q ∧ (y = triDumLeftV hV u ∨ y = triDumRightV hV u)) := by
    intro x y hadj hlt
    rw [triStream_adj_iff] at hadj
    rcases hadj with ⟨i, j, e, he, heq⟩ | ⟨i, j, q, heq | heq⟩ | ⟨u, heq | ⟨q, heq | heq⟩⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨i, j, e, he, rfl, rfl⟩
      · exfalso; have := hLR_lt i j (gridRow e) (gridCol e); omega
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i, j, q, rfl, Or.inl rfl⟩)
      · exfalso; have := hZL_lt q i j (gridRow (ℓ i)); omega
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i, j, q, rfl, Or.inr rfl⟩)
      · exfalso
        have := hZL_lt q i j (gridCol (ℓ i))
        have := hLR_lt i j (gridCol (ℓ i)) (gridCol (ℓ i)); omega
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨u, Or.inl ⟨rfl, rfl⟩⟩)
      · exfalso; have := hDLR_lt u; omega
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨u, Or.inr ⟨q, rfl, Or.inl rfl⟩⟩)
      · exfalso; have := hZDL_lt q u; omega
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨u, Or.inr ⟨q, rfl, Or.inr rfl⟩⟩)
      · exfalso; have := hZDL_lt q u; have := hDLR_lt u; omega
  -- Prove `G.cliqueFinset 3 = Finset.univ.image f` and `f` is injective.
  have hf_mem (x : (ITrue × Fin b × Fin a) ⊕ (Fin d_dum × Fin a)) :
      f x ∈ G.cliqueFinset 3 := by
    rw [SimpleGraph.mem_cliqueFinset_iff]
    rcases x with ⟨⟨i, hi⟩, j, q⟩ | ⟨u, q⟩
    · have h12 : (triApexV hV q).val < (triLeftV hV i j (gridRow (ℓ i))).val :=
        hZL_lt q i j _
      have h23 : (triLeftV hV i j (gridRow (ℓ i))).val <
          (triRightV hV i j (gridCol (ℓ i))).val := hLR_lt i j _ _
      have hne12 : triApexV hV q ≠ triLeftV hV i j (gridRow (ℓ i)) := fun h ↦ by
        have := congrArg Fin.val h; omega
      have hne13 : triApexV hV q ≠ triRightV hV i j (gridCol (ℓ i)) := fun h ↦ by
        have := congrArg Fin.val h; omega
      have hne23 : triLeftV hV i j (gridRow (ℓ i)) ≠ triRightV hV i j (gridCol (ℓ i)) :=
        fun h ↦ by have := congrArg Fin.val h; omega
      have ha12 : G.Adj (triApexV hV q) (triLeftV hV i j (gridRow (ℓ i))) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inr (Or.inl ⟨i, j, q, Or.inl rfl⟩))
      have ha13 : G.Adj (triApexV hV q) (triRightV hV i j (gridCol (ℓ i))) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inr (Or.inl ⟨i, j, q, Or.inr rfl⟩))
      have ha23 : G.Adj (triLeftV hV i j (gridRow (ℓ i))) (triRightV hV i j (gridCol (ℓ i))) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inl ⟨i, j, ℓ i, hi, rfl⟩)
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [f, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact ha12
        · exact ha13
        · exact ha12.symm
        · exact absurd rfl hxy
        · exact ha23
        · exact ha13.symm
        · exact ha23.symm
        · exact absurd rfl hxy
      · simp [f, hne12, hne13, hne23]
    · have h12 : (triApexV hV q).val < (triDumLeftV hV u).val := hZDL_lt q u
      have h23 : (triDumLeftV hV u).val < (triDumRightV hV u).val := hDLR_lt u
      have hne12 : triApexV hV q ≠ triDumLeftV hV u := fun h ↦ by
        have := congrArg Fin.val h; omega
      have hne13 : triApexV hV q ≠ triDumRightV hV u := fun h ↦ by
        have := congrArg Fin.val h; omega
      have hne23 : triDumLeftV hV u ≠ triDumRightV hV u := fun h ↦ by
        have := congrArg Fin.val h; omega
      have ha12 : G.Adj (triApexV hV q) (triDumLeftV hV u) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inr (Or.inr ⟨u, Or.inr ⟨q, Or.inl rfl⟩⟩))
      have ha13 : G.Adj (triApexV hV q) (triDumRightV hV u) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inr (Or.inr ⟨u, Or.inr ⟨q, Or.inr rfl⟩⟩))
      have ha23 : G.Adj (triDumLeftV hV u) (triDumRightV hV u) :=
        (triStream_adj_iff hV S ℓ _ _).mpr (Or.inr (Or.inr ⟨u, Or.inl rfl⟩))
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [f, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact ha12
        · exact ha13
        · exact ha12.symm
        · exact absurd rfl hxy
        · exact ha23
        · exact ha13.symm
        · exact ha23.symm
        · exact absurd rfl hxy
      · simp [f, hne12, hne13, hne23]
  have hf_surj : ∀ s ∈ G.cliqueFinset 3, ∃ x, f x = s := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs.2
    -- Sort `v₁, v₂, v₃` in strictly increasing order `x₁ < x₂ < x₃`.
    have hex_ord : ∃ x₁ x₂ x₃ : Fin n, x₁.val < x₂.val ∧ x₂.val < x₃.val ∧
        ({v₁, v₂, v₃} : Finset (Fin n)) = {x₁, x₂, x₃} := by
      have hne12 : v₁.val ≠ v₂.val := fun h ↦ h12 (Fin.ext h)
      have hne13 : v₁.val ≠ v₃.val := fun h ↦ h13 (Fin.ext h)
      have hne23 : v₂.val ≠ v₃.val := fun h ↦ h23 (Fin.ext h)
      rcases lt_or_gt_of_ne hne12 with h12' | h21'
      · rcases lt_or_gt_of_ne hne23 with h23' | h32'
        · exact ⟨v₁, v₂, v₃, h12', h23', rfl⟩
        · rcases lt_or_gt_of_ne hne13 with h13' | h31'
          · exact ⟨v₁, v₃, v₂, h13', h32', by ext z; simp [or_comm]⟩
          · exact ⟨v₃, v₁, v₂, h31', h12', by ext z; simp [or_left_comm, or_comm]⟩
      · rcases lt_or_gt_of_ne hne13 with h13' | h31'
        · exact ⟨v₂, v₁, v₃, h21', h13', by ext z; simp [or_left_comm]⟩
        · rcases lt_or_gt_of_ne hne23 with h23' | h32'
          · exact ⟨v₂, v₃, v₁, h23', h31', by ext z; simp [or_left_comm, or_comm]⟩
          · exact ⟨v₃, v₂, v₁, h32', h21', by ext z; simp [or_left_comm, or_comm]⟩
    rcases hex_ord with ⟨x₁, x₂, x₃, hlt12, hlt23, hset⟩
    have h12_adj : G.Adj x₁ x₂ := hs.1
      (by rw [hset]; simp) (by rw [hset]; simp) (fun h ↦ by have := congrArg Fin.val h; omega)
    have h13_adj : G.Adj x₁ x₃ := hs.1
      (by rw [hset]; simp) (by rw [hset]; simp) (fun h ↦ by have := congrArg Fin.val h; omega)
    have h23_adj : G.Adj x₂ x₃ := hs.1
      (by rw [hset]; simp) (by rw [hset]; simp) (fun h ↦ by have := congrArg Fin.val h; omega)
    rcases hadj_ord h23_adj hlt23 with
      ⟨i, j, e, he, hx2, hx3⟩ | ⟨i, j, q, hx2, _⟩ | ⟨u, ⟨hx2, hx3⟩ | ⟨q, hx2, _⟩⟩
    · -- `x₂ = triLeftV i j (gridRow e)`, `x₃ = triRightV i j (gridCol e)`.
      subst hx2; subst hx3
      have hx1_lt : x₁.val < a + t * b * k := by
        have := (hL_rng i j (gridRow e)).2; omega
      rcases hadj_ord h12_adj hlt12 with
        ⟨i', j', e', _, _, hbad⟩ | ⟨i', j', q, hx1, hyl | hyr⟩ |
        ⟨u, ⟨_, hbad⟩ | ⟨q, _, hyl | hyr⟩⟩
      · exfalso; have := (hL_rng i j (gridRow e)).2; have := (hR_rng i' j' (gridCol e')).1
        have := congrArg Fin.val hbad; omega
      · rcases triLeftV_inj hV hyl with ⟨rfl, rfl, hrow⟩
        subst hx1
        rcases hadj_ord h13_adj (hlt12.trans hlt23) with
          ⟨i'', j'', e'', _, hbad, _⟩ | ⟨i'', j'', q', hx1', hyl' | hyr'⟩ |
          ⟨u, ⟨hbad, _⟩ | ⟨q', _, hyl' | hyr'⟩⟩
        · exfalso; have := hZ_lt q; have := (hL_rng i'' j'' (gridRow e'')).1
          have := congrArg Fin.val hbad; omega
        · exfalso; have := (hR_rng i j (gridCol e)).1; have := (hL_rng i'' j'' (gridRow (ℓ i''))).2
          have := congrArg Fin.val hyl'; omega
        · rcases triRightV_inj hV hyr' with ⟨rfl, rfl, hcol⟩
          have heℓ : e = ℓ i := gridRow_gridCol_inj hrow hcol
          subst heℓ
          refine ⟨Sum.inl ⟨⟨i, he⟩, j, q⟩, ?_⟩
          rw [hset]
        · exfalso; have := hZ_lt q; have := (hDL_rng u).1; have := congrArg Fin.val hbad; omega
        · exfalso; have := (hR_rng i j (gridCol e)).2; have := (hDL_rng u).1
          have := congrArg Fin.val hyl'; omega
        · exfalso; have := (hR_rng i j (gridCol e)).2; have := (hDR_rng u).1
          have := congrArg Fin.val hyr'; omega
      · exfalso; have := (hL_rng i j (gridRow e)).2; have := (hR_rng i' j' (gridCol (ℓ i'))).1
        have := congrArg Fin.val hyr; omega
      · exfalso; have := (hL_rng i j (gridRow e)).2; have := (hDR_rng u).1
        have := congrArg Fin.val hbad; omega
      · exfalso; have := (hL_rng i j (gridRow e)).2; have := (hDL_rng u).1
        have := congrArg Fin.val hyl; omega
      · exfalso; have := (hL_rng i j (gridRow e)).2; have := (hDR_rng u).1
        have := congrArg Fin.val hyr; omega
    · -- Impossible: `x₂ = triApexV q` has `x₂.val < a`, so `x₁ < x₂ < a` has no adjacent `x₁`.
      exfalso; subst hx2
      rcases hadj_ord h12_adj hlt12 with
        ⟨i', j', e', _, _, hbad⟩ | ⟨i', j', q', _, hyl | hyr⟩ |
        ⟨u, ⟨_, hbad⟩ | ⟨q', _, hyl | hyr⟩⟩
      · have := hZ_lt q; have := (hR_rng i' j' (gridCol e')).1; have := congrArg Fin.val hbad; omega
      · have := hZ_lt q; have := (hL_rng i' j' (gridRow (ℓ i'))).1
        have := congrArg Fin.val hyl; omega
      · have := hZ_lt q; have := (hR_rng i' j' (gridCol (ℓ i'))).1
        have := congrArg Fin.val hyr; omega
      · have := hZ_lt q; have := (hDR_rng u).1; have := congrArg Fin.val hbad; omega
      · have := hZ_lt q; have := (hDL_rng u).1; have := congrArg Fin.val hyl; omega
      · have := hZ_lt q; have := (hDR_rng u).1; have := congrArg Fin.val hyr; omega
    · -- `x₂ = triDumLeftV u`, `x₃ = triDumRightV u`.
      subst hx2; subst hx3
      rcases hadj_ord h12_adj hlt12 with
        ⟨i', j', e', _, _, hbad⟩ | ⟨i', j', q', _, hyl | hyr⟩ |
        ⟨u', ⟨_, hbad⟩ | ⟨q, hx1, hyl | hyr⟩⟩
      · exfalso; have := (hDL_rng u).1; have := (hR_rng i' j' (gridCol e')).2
        have := congrArg Fin.val hbad; omega
      · exfalso; have := (hDL_rng u).1; have := (hL_rng i' j' (gridRow (ℓ i'))).2
        have := congrArg Fin.val hyl; omega
      · exfalso; have := (hDL_rng u).1; have := (hR_rng i' j' (gridCol (ℓ i'))).2
        have := congrArg Fin.val hyr; omega
      · exfalso; have := (hDL_rng u).2; have := (hDR_rng u').1; have := congrArg Fin.val hbad; omega
      · have hu' : u = u' := Fin.ext (by
          have := congrArg Fin.val hyl; dsimp only [triDumLeftV] at this; omega)
        subst hu'; subst hx1
        refine ⟨Sum.inr ⟨u, q⟩, ?_⟩
        rw [hset]
      · exfalso; have := (hDL_rng u).2; have := (hDR_rng u').1; have := congrArg Fin.val hyr; omega
    · -- Impossible: `x₂ = triApexV q`.
      exfalso; subst hx2
      rcases hadj_ord h12_adj hlt12 with
        ⟨i', j', e', _, _, hbad⟩ | ⟨i', j', q', _, hyl | hyr⟩ |
        ⟨u', ⟨_, hbad⟩ | ⟨q', _, hyl | hyr⟩⟩
      · have := hZ_lt q; have := (hR_rng i' j' (gridCol e')).1; have := congrArg Fin.val hbad; omega
      · have := hZ_lt q; have := (hL_rng i' j' (gridRow (ℓ i'))).1
        have := congrArg Fin.val hyl; omega
      · have := hZ_lt q; have := (hR_rng i' j' (gridCol (ℓ i'))).1
        have := congrArg Fin.val hyr; omega
      · have := hZ_lt q; have := (hDR_rng u').1; have := congrArg Fin.val hbad; omega
      · have := hZ_lt q; have := (hDL_rng u').1; have := congrArg Fin.val hyl; omega
      · have := hZ_lt q; have := (hDR_rng u').1; have := congrArg Fin.val hyr; omega
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    rcases x₁ with ⟨⟨i₁, hi₁⟩, j₁, q₁⟩ | ⟨u₁, q₁⟩ <;>
      rcases x₂ with ⟨⟨i₂, hi₂⟩, j₂, q₂⟩ | ⟨u₂, q₂⟩
    · have hmemZ : triApexV hV q₁ ∈ f (Sum.inl ⟨⟨i₂, hi₂⟩, j₂, q₂⟩) := by rw [← h]; simp [f]
      have hmemL : triLeftV hV i₁ j₁ (gridRow (ℓ i₁)) ∈ f (Sum.inl ⟨⟨i₂, hi₂⟩, j₂, q₂⟩) := by
        rw [← h]; simp [f]
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmemZ hmemL
      have hq : q₁ = q₂ := by
        rcases hmemZ with h1 | h1 | h1
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp only [triApexV] at this; omega)
        · exfalso; have := hZ_lt q₁; have := (hL_rng i₂ j₂ (gridRow (ℓ i₂))).1
          have := congrArg Fin.val h1; omega
        · exfalso; have := hZ_lt q₁; have := (hR_rng i₂ j₂ (gridCol (ℓ i₂))).1
          have := congrArg Fin.val h1; omega
      have hij : i₁ = i₂ ∧ j₁ = j₂ := by
        rcases hmemL with h1 | h1 | h1
        · exfalso; have := hZ_lt q₂; have := (hL_rng i₁ j₁ (gridRow (ℓ i₁))).1
          have := congrArg Fin.val h1; omega
        · exact ⟨(triLeftV_inj hV h1).1, (triLeftV_inj hV h1).2.1⟩
        · exfalso; have := (hL_rng i₁ j₁ (gridRow (ℓ i₁))).2
          have := (hR_rng i₂ j₂ (gridCol (ℓ i₂))).1; have := congrArg Fin.val h1; omega
      subst hq; rcases hij with ⟨rfl, rfl⟩; rfl
    · exfalso
      have hmemL : triLeftV hV i₁ j₁ (gridRow (ℓ i₁)) ∈ f (Sum.inr ⟨u₂, q₂⟩) := by
        rw [← h]; simp [f]
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmemL
      rcases hmemL with h1 | h1 | h1
      · have := hZ_lt q₂; have := (hL_rng i₁ j₁ (gridRow (ℓ i₁))).1
        have := congrArg Fin.val h1; omega
      · have := (hL_rng i₁ j₁ (gridRow (ℓ i₁))).2; have := (hDL_rng u₂).1
        have := congrArg Fin.val h1; omega
      · have := (hL_rng i₁ j₁ (gridRow (ℓ i₁))).2; have := (hDR_rng u₂).1
        have := congrArg Fin.val h1; omega
    · exfalso
      have hmemDL : triDumLeftV hV u₁ ∈ f (Sum.inl ⟨⟨i₂, hi₂⟩, j₂, q₂⟩) := by
        rw [← h]; simp [f]
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmemDL
      rcases hmemDL with h1 | h1 | h1
      · have := hZ_lt q₂; have := (hDL_rng u₁).1; have := congrArg Fin.val h1; omega
      · have := (hL_rng i₂ j₂ (gridRow (ℓ i₂))).2; have := (hDL_rng u₁).1
        have := congrArg Fin.val h1; omega
      · have := (hR_rng i₂ j₂ (gridCol (ℓ i₂))).2; have := (hDL_rng u₁).1
        have := congrArg Fin.val h1; omega
    · have hmemZ : triApexV hV q₁ ∈ f (Sum.inr ⟨u₂, q₂⟩) := by rw [← h]; simp [f]
      have hmemDL : triDumLeftV hV u₁ ∈ f (Sum.inr ⟨u₂, q₂⟩) := by rw [← h]; simp [f]
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmemZ hmemDL
      have hq : q₁ = q₂ := by
        rcases hmemZ with h1 | h1 | h1
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp only [triApexV] at this; omega)
        · exfalso; have := hZ_lt q₁; have := (hDL_rng u₂).1; have := congrArg Fin.val h1; omega
        · exfalso; have := hZ_lt q₁; have := (hDR_rng u₂).1; have := congrArg Fin.val h1; omega
      have hu : u₁ = u₂ := by
        rcases hmemDL with h1 | h1 | h1
        · exfalso; have := hZ_lt q₂; have := (hDL_rng u₁).1; have := congrArg Fin.val h1; omega
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp only [triDumLeftV] at this; omega)
        · exfalso; have := (hDL_rng u₁).2; have := (hDR_rng u₂).1
          have := congrArg Fin.val h1; omega
      subst hq; subst hu; rfl
  have himg : G.cliqueFinset 3 = Finset.univ.image f := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hf_surj s, fun ⟨x, hx⟩ ↦ hx ▸ hf_mem x⟩
  have hcard_eq : triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) =
      (G.cliqueFinset 3).card := by
    dsimp only [triangleCount, G]
  rw [hcard_eq, himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_subtype]
  ring

/-- Relation between `triangleCount` (`d_dum = 0`) and `sumFold (FixedWeightInd ...)`. -/
theorem triangleCount_triStream_eq_sumFold {n a t b k w : ℕ}
    (hV : a + 2 * t * b * k + 2 * 0 ≤ n)
    (S : Fin t → FixedWeightVec (k * k) w) (ℓ : Fin t → Fin (k * k)) :
    (triangleCount n (triAliceStream hV S ++ triBobStream hV ℓ) : ℝ) =
      ((a : ℝ) * b / 2) * (t + sumFold (FixedWeightInd (k * k) w) S ℓ) := by
  rw [triangleCount_triStream hV S ℓ, mul_zero, add_zero]
  have hsum : (t : ℝ) + sumFold (FixedWeightInd (k * k) w) S ℓ =
      2 * ((Finset.univ.filter fun i : Fin t ↦
        FixedWeightInd (k * k) w (S i) (ℓ i) = true).card : ℝ) := by
    rw [sumFold_eq_sum]
    have h1 : (t : ℝ) = ∑ _i : Fin t, (1 : ℝ) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    trans ∑ i : Fin t, if FixedWeightInd (k * k) w (S i) (ℓ i) = true then (2 : ℝ) else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases FixedWeightInd (k * k) w (S i) (ℓ i) <;> norm_num [sign_true, sign_false]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
  rw [hsum]
  push_cast
  ring


end TriangleCounting

end

end Papers.arxiv_2607_07396
