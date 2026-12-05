module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21014.Defs

/-!
# Joint-Distribution Factorization Laws for the G-WPIR Protocol

This module establishes the uniform target marginal and the exact joint-distribution factorization
laws of $(\theta, Q_n^{\downarrow}, Q_n^{\uparrow})$, $(\theta, Q_n)$, $(\theta, Q_n^{\uparrow})$,
$(Q_n^{\downarrow}, Q_n^{\uparrow})$, $(\theta, Q_n, A_n)$, and $(Q_n, A_n)$ for the biased
unit-subpacketization G-WPIR protocol over an arbitrary finite simple graph (`arXiv:2607.21014v1`).
All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.desiredEdge_prob`: uniform marginal distribution $1 / K$ of the target
  file index $\theta \in \mathcal{E}$.
* `Papers.arxiv_2607_21014.downQueryProb`,
  `Papers.arxiv_2607_21014.upQueryCondProb`: downstream marginal query mass and conditional
  upstream query distribution $P(Q_n^{\uparrow} = q^{\uparrow} \mid \theta = e)$.
* `Papers.arxiv_2607_21014.prob_desiredEdge_queryDown_queryUp`,
  `Papers.arxiv_2607_21014.prob_desiredEdge_query`,
  `Papers.arxiv_2607_21014.prob_desiredEdge_queryUp`,
  `Papers.arxiv_2607_21014.prob_queryDown_queryUp`: joint and marginal query laws at server `n`.
* `Papers.arxiv_2607_21014.prob_desiredEdge_query_response`,
  `Papers.arxiv_2607_21014.prob_query_response`: conditional parity response laws showing
  $A_n = 0$ when $Q_n = 0$ and $A_n \sim \mathrm{Unif}(\mathbb{F}_2)$ independently of $\theta$
  given $Q_n \neq 0$.

## Source correspondence

* Section III-A (`subsec:scheme`, equations `eq:step1`, `eq:downstream`, `eq:upstream`) and Section
  IV (`subsec:rate_biased`, `subsec:mi_leakage`, `subsec:max_leakage`) of
  `main.tex`: independence of client coins, downstream/upstream
  query factorization, and conditional server-response parity distribution.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section JointLaws

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma card_storedFile :
    Fintype.card (↥G.edgeFinset → ZMod 2) = 2 ^ G.edgeFinset.card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

private lemma sum_prod_coin_real (p : ℝ) :
    (∑ c : V → ZMod 2, ∏ v : V, (if c v = 0 then p else 1 - p)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : V) (b : ZMod 2) ↦ if b = 0 then p else 1 - p)]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- Uniform marginal distribution of the client's desired edge $\theta \in \mathcal{E}$. -/
theorem desiredEdge_prob (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (e : ↥G.edgeFinset) :
    (protocolMeasure G p).real (ProtocolOutcome.desiredEdge ⁻¹' {e}) =
      (G.edgeFinset.card : ℝ)⁻¹ := by
  classical
  rw [protocolMeasure_real_eq_sum hE hp, sum_protocolOutcome]
  have hsingle : ∀ e' : ↥G.edgeFinset,
      (∑ W : ↥G.edgeFinset → ZMod 2, ∑ c : V → ZMod 2,
        if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
            ProtocolOutcome.desiredEdge ⁻¹' {e} then
          (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
        else 0) =
      if e' = e then (G.edgeFinset.card : ℝ)⁻¹ else 0 := by
    intro e'
    by_cases he : e' = e
    · subst he
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ↓reduceIte,
        protocolMeasure_real_singleton hE hp, ← Finset.mul_sum, sum_prod_coin_real, mul_one,
        Finset.sum_const, Finset.card_univ, card_storedFile, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have h20 : (2 : ℝ) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [mul_inv_cancel₀ h20, mul_one]
    · simp [Set.mem_preimage, Set.mem_singleton_iff, he]
  simp_rw [hsingle]
  simp

/-- Marginal probability mass of a downstream query subvector $q^{\downarrow}$ at server `n`. -/
noncomputable def downQueryProb (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) : ℝ :=
  if P.downstreamNeighbors n = ∅ then 1
  else if qd = 0 then p
  else if qd = 1 then 1 - p
  else 0

theorem downQueryProb_def (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) :
    downQueryProb P p n qd =
      if P.downstreamNeighbors n = ∅ then 1
      else if qd = 0 then p
      else if qd = 1 then 1 - p
      else 0 := by
  rfl

theorem downQueryProb_nonneg (P : SeqIndepPartition G) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) :
    0 ≤ downQueryProb P p n qd := by
  rw [downQueryProb_def]
  split_ifs <;> linarith [hp.1, hp.2]

theorem downQueryProb_zero_of_pos (P : SeqIndepPartition G) (p : ℝ) {n : V}
    (hd : 0 < P.downstreamDeg n) :
    downQueryProb P p n 0 = p := by
  have hne : P.downstreamNeighbors n ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (P.downstreamDeg_def n ▸ hd))
  simp [downQueryProb_def, hne]

theorem downQueryProb_one_of_pos (P : SeqIndepPartition G) (p : ℝ) {n : V}
    (hd : 0 < P.downstreamDeg n) :
    downQueryProb P p n 1 = 1 - p := by
  have hne_set : (P.downstreamNeighbors n).Nonempty :=
    Finset.card_pos.mp (P.downstreamDeg_def n ▸ hd)
  obtain ⟨m, hm⟩ := hne_set
  have hne : P.downstreamNeighbors n ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨m, hm⟩
  have h10 : (1 : ↥(P.downstreamNeighbors n) → ZMod 2) ≠ 0 := fun h ↦ by
    have hm_eq : (1 : ZMod 2) = 0 := congrFun h ⟨m, hm⟩
    exact absurd hm_eq (by decide)
  simp [downQueryProb_def, hne, h10]

theorem downQueryProb_zero_of_eq_zero (P : SeqIndepPartition G) (p : ℝ) {n : V}
    (hd : P.downstreamDeg n = 0) :
    downQueryProb P p n 0 = 1 := by
  have hemp : P.downstreamNeighbors n = ∅ :=
    Finset.card_eq_zero.mp (P.downstreamDeg_def n ▸ hd)
  simp [downQueryProb_def, hemp]

theorem sum_downQueryProb_eq_one (P : SeqIndepPartition G) (p : ℝ) (n : V) :
    (∑ qd : ↥(P.downstreamNeighbors n) → ZMod 2, downQueryProb P p n qd) = 1 := by
  by_cases hemp : P.downstreamNeighbors n = ∅
  · have his : IsEmpty ↥(P.downstreamNeighbors n) := by
      rw [hemp]
      infer_instance
    have hconst : ∀ qd : ↥(P.downstreamNeighbors n) → ZMod 2, downQueryProb P p n qd = 1 :=
      fun qd ↦ by simp [downQueryProb_def, hemp]
    simp [hconst]
  · obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have h01 : (0 : ↥(P.downstreamNeighbors n) → ZMod 2) ≠ 1 := fun h ↦ by
      have hm_eq : (0 : ZMod 2) = 1 := congrFun h ⟨m, hm⟩
      exact absurd hm_eq (by decide)
    have hpair : ({0, 1} : Finset (↥(P.downstreamNeighbors n) → ZMod 2)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair h01]
      simp [downQueryProb_def, hemp, h01.symm]
    · intro qd _ hnot
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [downQueryProb_def, hemp, hnot.1, hnot.2]

/-- Conditional probability $P(Q_n^{\uparrow} = q^{\uparrow} \mid \theta = e)$ of an upstream
query subvector at server `n` given target file index `e`. -/
noncomputable def upQueryCondProb (P : SeqIndepPartition G) (p : ℝ) (n : V) (e : ↥G.edgeFinset)
    (qu : ↥(P.upstreamNeighbors n) → ZMod 2) : ℝ :=
  ∏ m : ↥(P.upstreamNeighbors n),
    if qu m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p

theorem upQueryCondProb_def (P : SeqIndepPartition G) (p : ℝ) (n : V) (e : ↥G.edgeFinset)
    (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    upQueryCondProb P p n e qu =
      ∏ m : ↥(P.upstreamNeighbors n),
        if qu m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p := by
  rfl

theorem upQueryCondProb_nonneg (P : SeqIndepPartition G) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (n : V) (e : ↥G.edgeFinset) (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    0 ≤ upQueryCondProb P p n e qu := by
  rw [upQueryCondProb_def]
  refine Finset.prod_nonneg fun m _ ↦ ?_
  split_ifs <;> linarith [hp.1, hp.2]

theorem sum_upQueryCondProb_eq_one (P : SeqIndepPartition G) (p : ℝ) (n : V)
    (e : ↥G.edgeFinset) :
    (∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2, upQueryCondProb P p n e qu) = 1 := by
  simp_rw [upQueryCondProb_def]
  rw [← Fintype.prod_sum
    (fun (m : ↥(P.upstreamNeighbors n)) (b : ZMod 2) ↦
      if b + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p)]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  rw [sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases he : (e : Sym2 V) = s(m.1, n)
  · simp [he, h11]
  · simp [he, h10]

private lemma ite_forall_prod {ι : Type*} [Fintype ι] (Q : ι → Prop) [DecidablePred Q]
    (f : ι → ℝ) :
    (if ∀ i, Q i then ∏ i, f i else 0) = ∏ i, (if Q i then f i else 0) := by
  by_cases h : ∀ i, Q i
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
    exact Finset.prod_congr rfl fun i _ ↦
      (ite_eq_left_iff.mpr fun hi ↦ absurd (h i) hi).symm
  · rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (ite_eq_right_iff.mpr fun hq ↦ absurd hq hi₀)

/-- Exact joint law factorization for $(\theta, Q_n^{\downarrow}, Q_n^{\uparrow})$ at server `n`. -/
theorem prob_desiredEdge_queryDown_queryUp (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) (e : ↥G.edgeFinset)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real
      {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} =
      (G.edgeFinset.card : ℝ)⁻¹ * downQueryProb P p n qd * upQueryCondProb P p n e qu := by
  classical
  let β : ZMod 2 → ℝ := fun b ↦ if b = 0 then p else 1 - p
  have hβsum : (∑ b : ZMod 2, β b) = 1 := by
    rw [sum_zmod2]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [β, h10]
  let req : V → ZMod 2 → Prop := fun v b ↦
    if v = n then
      (fun _ : ↥(P.downstreamNeighbors n) ↦ b) = qd
    else if hv : v ∈ P.upstreamNeighbors n then
      b + (if (e : Sym2 V) = s(v, n) then 1 else 0) = qu ⟨v, hv⟩
    else
      True
  have hn_not_up : n ∉ P.upstreamNeighbors n := fun hn ↦
    G.loopless.irrefl n (P.mem_upstreamNeighbors_iff.mp hn).1
  have hcond_iff : ∀ c : V → ZMod 2,
      (queryDown P n ⟨e, 0, c⟩ = qd ∧ queryUp P n ⟨e, 0, c⟩ = qu) ↔ ∀ v : V, req v (c v) := by
    intro c
    constructor
    · rintro ⟨hqd, hqu⟩ v
      dsimp only [req]
      by_cases hvn : v = n
      · subst hvn
        simpa [queryDown_def] using hqd
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvn]
        by_cases hv : v ∈ P.upstreamNeighbors n
        · rw [dite_eq_left_of_eq_true (eq_true hv)]
          simpa [queryUp_apply] using congrFun hqu ⟨v, hv⟩
        · simp [hv]
    · intro hall
      refine ⟨?_, ?_⟩
      · have hn := hall n
        simpa [req, queryDown_def] using hn
      · funext ⟨m, hm_mem⟩
        have hm_ne : m ≠ n := by
          rintro rfl
          exact hn_not_up hm_mem
        have hm := hall m
        dsimp only [req] at hm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne,
          dite_eq_left_of_eq_true (eq_true hm_mem)] at hm
        simpa [queryUp_apply] using hm
  have hcoin_sum :
      (∑ c : V → ZMod 2,
        if queryDown P n ⟨e, 0, c⟩ = qd ∧ queryUp P n ⟨e, 0, c⟩ = qu then
          ∏ v : V, β (c v)
        else 0) = downQueryProb P p n qd * upQueryCondProb P p n e qu := by
    have hcongr :
        (∑ c : V → ZMod 2,
          if queryDown P n ⟨e, 0, c⟩ = qd ∧ queryUp P n ⟨e, 0, c⟩ = qu then
            ∏ v : V, β (c v)
          else 0) =
        ∑ c : V → ZMod 2, ∏ v : V, (if req v (c v) then β (c v) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← ite_forall_prod (fun v ↦ req v (c v)) (fun v ↦ β (c v))]
      exact if_ctx_congr (hcond_iff c) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hcongr, ← Fintype.prod_sum (fun v b ↦ if req v b then β b else 0)]
    let S : Finset V := insert n (P.upstreamNeighbors n)
    have houtside : ∀ v ∈ Finset.univ, v ∉ S →
        (∑ b : ZMod 2, if req v b then β b else 0) = 1 := by
      intro v _ hvS
      rw [Finset.mem_insert, not_or] at hvS
      have hreq : ∀ b : ZMod 2, req v b := fun b ↦ by
        simp only [req, hvS.1, hvS.2, ↓reduceIte, ↓reduceDIte]
      simp_rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hreq _) hnot]
      exact hβsum
    rw [← Finset.prod_subset (Finset.subset_univ S) houtside,
      Finset.prod_insert hn_not_up]
    congr 1
    · rw [sum_zmod2]
      dsimp only [req]
      simp only [↓reduceIte]
      by_cases hemp : P.downstreamNeighbors n = ∅
      · have his : IsEmpty ↥(P.downstreamNeighbors n) := by
          rw [hemp]
          infer_instance
        have h0 : (fun _ : ↥(P.downstreamNeighbors n) ↦ (0 : ZMod 2)) = qd :=
          Subsingleton.elim _ _
        have h1 : (fun _ : ↥(P.downstreamNeighbors n) ↦ (1 : ZMod 2)) = qd :=
          Subsingleton.elim _ _
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [downQueryProb_def, hemp, h0, h1, β, h10]
      · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have h0_eq : (fun _ : ↥(P.downstreamNeighbors n) ↦ (0 : ZMod 2)) = 0 := rfl
        have h1_eq : (fun _ : ↥(P.downstreamNeighbors n) ↦ (1 : ZMod 2)) = 1 := rfl
        have h01 : (0 : ↥(P.downstreamNeighbors n) → ZMod 2) ≠ 1 := fun h ↦ by
          have hm_eq : (0 : ZMod 2) = 1 := congrFun h ⟨m₀, hm₀⟩
          exact absurd hm_eq (by decide)
        have h10_z : (1 : ZMod 2) ≠ 0 := by decide
        rw [h0_eq, h1_eq, downQueryProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp]
        by_cases hqd0 : qd = 0
        · subst hqd0
          simp [h01.symm, β]
        · by_cases hqd1 : qd = 1
          · subst hqd1
            simp [h01, h01.symm, β, h10_z]
          · simp [hqd0, hqd1, Ne.symm hqd0, Ne.symm hqd1]
    · rw [← Finset.prod_attach (P.upstreamNeighbors n), upQueryCondProb_def]
      refine Finset.prod_congr rfl fun ⟨m, hm_mem⟩ _ ↦ ?_
      have hm_ne : m ≠ n := by
        rintro rfl
        exact hn_not_up hm_mem
      let target : ZMod 2 := qu ⟨m, hm_mem⟩ + if (e : Sym2 V) = s(m, n) then 1 else 0
      rw [Finset.sum_eq_single target]
      · have hreq_t : req m target := by
          dsimp only [req, target]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne,
            dite_eq_left_of_eq_true (eq_true hm_mem), add_assoc, zmod2_add_self, add_zero]
        simp only [hreq_t, ↓reduceIte, β, target]
      · intro b _ hne
        have hreq_b : ¬ req m b := by
          dsimp only [req]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne,
            dite_eq_left_of_eq_true (eq_true hm_mem)]
          intro hb
          apply hne
          calc
            b = b + ((if (e : Sym2 V) = s(m, n) then 1 else 0) +
                  (if (e : Sym2 V) = s(m, n) then 1 else 0)) := by
                  rw [zmod2_add_self, add_zero]
            _ = (b + if (e : Sym2 V) = s(m, n) then 1 else 0) +
                  if (e : Sym2 V) = s(m, n) then 1 else 0 := (add_assoc _ _ _).symm
            _ = target := by rw [hb]
        simp only [hreq_b, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [protocolMeasure_real_eq_sum hE hp, sum_protocolOutcome]
  have houter : ∀ e' : ↥G.edgeFinset,
      (∑ W : ↥G.edgeFinset → ZMod 2, ∑ c : V → ZMod 2,
        if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
            {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} then
          (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
        else 0) =
      if e' = e then
        (G.edgeFinset.card : ℝ)⁻¹ * downQueryProb P p n qd * upQueryCondProb P p n e qu
      else 0 := by
    intro e'
    by_cases he : e' = e
    · subst he
      have hindepW : ∀ W : ↥G.edgeFinset → ZMod 2,
          (∑ c : V → ZMod 2,
            if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} then
              (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
            else 0) =
          (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
            (downQueryProb P p n qd * upQueryCondProb P p n e' qu) := by
        intro W
        have hterm : ∀ c : V → ZMod 2,
            (if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} then
              (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
            else 0) =
            (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
              (if queryDown P n ⟨e', 0, c⟩ = qd ∧ queryUp P n ⟨e', 0, c⟩ = qu then
                ∏ v : V, β (c v)
              else 0) := by
          intro c
          have hmem_iff :
              (({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu}) ↔
                (queryDown P n ⟨e', 0, c⟩ = qd ∧ queryUp P n ⟨e', 0, c⟩ = qu) := by
            simp [queryDown_def, queryUp_def]
          rw [if_ctx_congr hmem_iff (fun _ ↦ rfl) (fun _ ↦ rfl),
            protocolMeasure_real_singleton hE hp]
          dsimp only [β]
          split_ifs <;> ring
        simp_rw [hterm, ← Finset.mul_sum, hcoin_sum]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
      simp_rw [hindepW, Finset.sum_const, Finset.card_univ, card_storedFile, nsmul_eq_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      have h20 : (2 : ℝ) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ two_ne_zero
      calc
        (2 : ℝ) ^ G.edgeFinset.card *
            ((G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
              (downQueryProb P p n qd * upQueryCondProb P p n e' qu))
            = ((2 : ℝ) ^ G.edgeFinset.card * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹) *
                ((G.edgeFinset.card : ℝ)⁻¹ * downQueryProb P p n qd *
                  upQueryCondProb P p n e' qu) := by ring
        _ = (G.edgeFinset.card : ℝ)⁻¹ * downQueryProb P p n qd * upQueryCondProb P p n e' qu := by
              rw [mul_inv_cancel₀ h20, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      refine Finset.sum_eq_zero fun W _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 he
  simp_rw [houter]
  simp

/-- Exact joint law factorization for $(\theta, Q_n)$ at server `n`. -/
theorem prob_desiredEdge_query (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) (e : ↥G.edgeFinset)
    (q : ↥(G.neighborFinset n) → ZMod 2) :
    (protocolMeasure G p).real {ω | ω.desiredEdge = e ∧ query P n ω = q} =
      (G.edgeFinset.card : ℝ)⁻¹ * downQueryProb P p n (queryDecompEquiv P n q).1 *
        upQueryCondProb P p n e (queryDecompEquiv P n q).2 := by
  have hset : {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω = q} =
      {ω | ω.desiredEdge = e ∧ queryDown P n ω = (queryDecompEquiv P n q).1 ∧
        queryUp P n ω = (queryDecompEquiv P n q).2} := by
    ext ω
    simp [query_eq_iff_queryDown_eq_and_queryUp_eq]
  rw [hset, prob_desiredEdge_queryDown_queryUp P hE hp n e]

/-- Exact joint law for $(\theta, Q_n^{\uparrow})$ obtained by marginalizing $Q_n^{\downarrow}$. -/
theorem prob_desiredEdge_queryUp (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) (e : ↥G.edgeFinset)
    (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real {ω | ω.desiredEdge = e ∧ queryUp P n ω = qu} =
      (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e qu := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ queryUp P n ω = qu} =
      ⋃ qd : ↥(P.downstreamNeighbors n) → ZMod 2,
        {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} := by
    ext ω
    simp
  have hdisj : Pairwise fun qd₁ qd₂ : ↥(P.downstreamNeighbors n) → ZMod 2 ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ queryDown P n ω = qd₁ ∧
          queryUp P n ω = qu}
        {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd₂ ∧ queryUp P n ω = qu} := by
    intro qd₁ qd₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.1.symm.trans h₂.2.1)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  change (∑ qd : ↥(P.downstreamNeighbors n) → ZMod 2,
    (protocolMeasure G p).real
      {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu}) = _
  simp_rw [prob_desiredEdge_queryDown_queryUp P hE hp n e _ qu, mul_assoc, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_downQueryProb_eq_one, one_mul]

/-- Marginal independence between $Q_n^{\downarrow}$ and $Q_n^{\uparrow}$ at server `n`. -/
theorem prob_queryDown_queryUp (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (qd : ↥(P.downstreamNeighbors n) → ZMod 2) (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    (protocolMeasure G p).real {ω | queryDown P n ω = qd ∧ queryUp P n ω = qu} =
      downQueryProb P p n qd *
        ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p n e qu := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart : {ω : ProtocolOutcome G | queryDown P n ω = qd ∧ queryUp P n ω = qu} =
      ⋃ e : ↥G.edgeFinset,
        {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} := by
    ext ω
    simp
  have hdisj : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ queryDown P n ω = qd ∧
          queryUp P n ω = qu}
        {ω : ProtocolOutcome G | ω.desiredEdge = e₂ ∧ queryDown P n ω = qd ∧
          queryUp P n ω = qu} := by
    intro e₁ e₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart, Measure.real, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  change (∑ e : ↥G.edgeFinset,
    (protocolMeasure G p).real
      {ω | ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu}) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [prob_desiredEdge_queryDown_queryUp P hE hp n e qd qu]
  ring

private lemma card_filter_response_eq (n : V)
    {q : ↥(G.neighborFinset n) → ZMod 2} (hq : q ≠ 0) (a : ZMod 2) :
    ((Finset.univ.filter fun W : ↥G.edgeFinset → ZMod 2 ↦
      (∑ m : ↥(G.neighborFinset n),
        q m * W ⟨s(n, m.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩) =
          a).card : ℝ) =
      (2 : ℝ) ^ G.edgeFinset.card * (1 / 2) := by
  have hex : ∃ m₀ : ↥(G.neighborFinset n), q m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex
  have hqm₀ : q m₀ = 1 := zmod2_eq_one_of_ne_zero hm₀
  let edgeOf : ↥(G.neighborFinset n) → ↥G.edgeFinset :=
    fun m ↦ ⟨s(n, m.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩
  let e₀ : ↥G.edgeFinset := edgeOf m₀
  have hedge_inj : ∀ m : ↥(G.neighborFinset n), edgeOf m = e₀ ↔ m = m₀ := by
    intro m
    constructor
    · intro h
      have hsym : s(n, m.1) = s(n, m₀.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨-, hm_eq⟩ | ⟨hn_eq, -⟩
      · exact Subtype.ext hm_eq
      · exact absurd hn_eq ((G.mem_neighborFinset n m₀.1).mp m₀.2).ne
    · rintro rfl
      rfl
  let lin : (↥G.edgeFinset → ZMod 2) → ZMod 2 :=
    fun W ↦ ∑ m : ↥(G.neighborFinset n), q m * W (edgeOf m)
  let flipW : (↥G.edgeFinset → ZMod 2) → (↥G.edgeFinset → ZMod 2) :=
    fun W ↦ Function.update W e₀ (W e₀ + 1)
  have hflip_invol : ∀ W, flipW (flipW W) = W := by
    intro W
    funext e
    by_cases he : e = e₀
    · subst he
      simp [flipW, add_assoc, zmod2_add_self]
    · simp [flipW, he]
  have hlin_flip : ∀ W, lin (flipW W) = lin W + 1 := by
    intro W
    have hterm : ∀ m : ↥(G.neighborFinset n),
        q m * flipW W (edgeOf m) = q m * W (edgeOf m) + if m = m₀ then 1 else 0 := by
      intro m
      by_cases hm : m = m₀
      · subst hm
        simp [flipW, e₀, hqm₀]
      · have hne : edgeOf m ≠ e₀ := mt (hedge_inj m).mp hm
        simp [flipW, hne, hm]
    dsimp only [lin]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  let S₀ : Finset (↥G.edgeFinset → ZMod 2) := Finset.univ.filter fun W ↦ lin W = a
  let S₁ : Finset (↥G.edgeFinset → ZMod 2) := Finset.univ.filter fun W ↦ lin W ≠ a
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun W _ ↦ flipW W) (fun W hW ↦ ?_) (fun W₁ _ W₂ _ h ↦ ?_)
      (fun W hW ↦ ?_)
    · rw [Finset.mem_filter] at hW ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlin_flip, hW.2]
      intro heq
      have h10 : (1 : ZMod 2) = 0 := add_left_cancel (heq.trans (add_zero a).symm)
      exact absurd h10 (by decide)
    · rw [← hflip_invol W₁, ← hflip_invol W₂, h]
    · refine ⟨flipW W, ?_, hflip_invol W⟩
      rw [Finset.mem_filter] at hW ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlin_flip]
      have hdiff : lin W + a ≠ 0 := fun h0 ↦
        hW.2 (by
          calc
            lin W = lin W + (a + a) := by rw [zmod2_add_self, add_zero]
            _ = (lin W + a) + a := (add_assoc _ _ _).symm
            _ = a := by rw [h0, zero_add])
      have hdiff1 : lin W + a = 1 := zmod2_eq_one_of_ne_zero hdiff
      calc
        lin W + 1 = lin W + (lin W + a) := by rw [hdiff1]
        _ = (lin W + lin W) + a := (add_assoc _ _ _).symm
        _ = a := by rw [zmod2_add_self, zero_add]
  have hsum_cards : S₀.card + S₁.card = 2 ^ G.edgeFinset.card := by
    have hdisj : Disjoint S₀ S₁ :=
      Finset.disjoint_left.mpr fun W h₀ h₁ ↦ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₀).2
    have hunion : S₀ ∪ S₁ = Finset.univ := by
      ext W
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (lin W = a)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_storedFile]
  have h2S₀ : 2 * (S₀.card : ℝ) = (2 : ℝ) ^ G.edgeFinset.card := by
    have hnat : 2 * S₀.card = 2 ^ G.edgeFinset.card := by omega
    exact_mod_cast hnat
  change (S₀.card : ℝ) = (2 : ℝ) ^ G.edgeFinset.card * (1 / 2)
  linarith

/-- Conditional parity law for $(\theta, Q_n, A_n)$: given $(\theta, Q_n)$, the server response
$A_n$ is deterministically $0$ when $Q_n = 0$ and uniformly distributed on $\mathbb{F}_2$ when
$Q_n \neq 0$. -/
theorem prob_desiredEdge_query_response (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) (e : ↥G.edgeFinset)
    (q : ↥(G.neighborFinset n) → ZMod 2) (a : ZMod 2) :
    (protocolMeasure G p).real
      {ω | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} =
      (protocolMeasure G p).real {ω | ω.desiredEdge = e ∧ query P n ω = q} *
        (if q = 0 then (if a = 0 then 1 else 0) else 1 / 2) := by
  classical
  let wt : (V → ZMod 2) → ℝ := fun c ↦
    (G.edgeFinset.card : ℝ)⁻¹ * ((2 : ℝ) ^ G.edgeFinset.card)⁻¹ *
      ∏ v : V, (if c v = 0 then p else 1 - p)
  rw [protocolMeasure_real_eq_sum hE hp, protocolMeasure_real_eq_sum hE hp,
    sum_protocolOutcome, sum_protocolOutcome, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hec : e' = e ∧ query P n ⟨e', 0, c⟩ = q
  · obtain ⟨rfl, hqc⟩ := hec
    have hqW : ∀ W : ↥G.edgeFinset → ZMod 2, query P n ⟨e', W, c⟩ = q := fun W ↦ by
      rw [query_def]
      rw [query_def] at hqc
      exact hqc
    have hrhs :
        (∑ W : ↥G.edgeFinset → ZMod 2,
          if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ω.desiredEdge = e' ∧ query P n ω = q} then
            (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
          else 0) = (2 : ℝ) ^ G.edgeFinset.card * wt c := by
      have hterm : ∀ W : ↥G.edgeFinset → ZMod 2,
          (if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ω.desiredEdge = e' ∧ query P n ω = q} then
            (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
          else 0) = wt c := by
        intro W
        have hmem :
            ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ω.desiredEdge = e' ∧ query P n ω = q} := ⟨rfl, hqW W⟩
        simp only [hmem, ↓reduceIte, protocolMeasure_real_singleton hE hp, wt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_storedFile, nsmul_eq_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hrhs]
    by_cases hq0 : q = 0
    · subst hq0
      have hresp0 : ∀ W : ↥G.edgeFinset → ZMod 2, response P n ⟨e', W, c⟩ = 0 :=
        fun W ↦ response_of_query_eq_zero (hqW W)
      by_cases ha0 : a = 0
      · subst ha0
        have hterm : ∀ W : ↥G.edgeFinset → ZMod 2,
            (if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ query P n ω = 0 ∧ response P n ω = 0} then
              (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
            else 0) = wt c := by
          intro W
          have hmem :
              ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ query P n ω = 0 ∧ response P n ω = 0} :=
            ⟨rfl, hqW W, hresp0 W⟩
          simp only [hmem, ↓reduceIte, protocolMeasure_real_singleton hE hp, wt]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_storedFile, nsmul_eq_mul]
        simp
      · simp only [↓reduceIte, ha0, mul_zero]
        refine Finset.sum_eq_zero fun W _ ↦ ?_
        have hnot :
            ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∉
              {ω | ω.desiredEdge = e' ∧ query P n ω = 0 ∧ response P n ω = a} :=
          fun h ↦ ha0 (by rw [← h.2.2, hresp0 W])
        simp only [hnot, ↓reduceIte]
    · simp only [hq0, ↓reduceIte]
      have hlhs :
          (∑ W : ↥G.edgeFinset → ZMod 2,
            if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ query P n ω = q ∧ response P n ω = a} then
              (protocolMeasure G p).real
                {{ desiredEdge := e', storedFile := W, clientCoin := c }}
            else 0) =
          ((Finset.univ.filter fun W : ↥G.edgeFinset → ZMod 2 ↦
            (∑ m : ↥(G.neighborFinset n),
              q m * W ⟨s(n, m.1),
                G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩) = a).card : ℝ) *
            wt c := by
        have hterm : ∀ W : ↥G.edgeFinset → ZMod 2,
            (if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ query P n ω = q ∧ response P n ω = a} then
              (protocolMeasure G p).real
                {{ desiredEdge := e', storedFile := W, clientCoin := c }}
            else 0) =
            if (∑ m : ↥(G.neighborFinset n),
                q m * W ⟨s(n, m.1),
                  G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩) = a then
              wt c
            else 0 := by
          intro W
          have hmem_iff :
              (({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
                {ω | ω.desiredEdge = e' ∧ query P n ω = q ∧ response P n ω = a}) ↔
              (∑ m : ↥(G.neighborFinset n),
                q m * W ⟨s(n, m.1),
                  G.mem_edgeFinset.mpr ((G.mem_neighborFinset n m.1).mp m.2)⟩) = a := by
            change (e' = e' ∧ query P n ⟨e', W, c⟩ = q ∧ response P n ⟨e', W, c⟩ = a) ↔ _
            rw [hqW W, response_def]
            simp only [hqW W, true_and]
          rw [if_ctx_congr hmem_iff (fun _ ↦ rfl) (fun _ ↦ rfl),
            protocolMeasure_real_singleton hE hp]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hlhs, card_filter_response_eq n hq0 a]
      ring
  · have hnotW : ∀ W : ↥G.edgeFinset → ZMod 2,
        ¬ (e' = e ∧ query P n ⟨e', W, c⟩ = q) := fun W h ↦ by
      apply hec
      refine ⟨h.1, ?_⟩
      rw [query_def]
      rw [query_def] at h
      exact h.2
    have hlhs0 :
        (∑ W : ↥G.edgeFinset → ZMod 2,
          if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} then
            (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ ↦ ?_
      have hnot :
          ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∉
            {ω | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} :=
        fun h ↦ hnotW W ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceIte]
    have hrhs0 :
        (∑ W : ↥G.edgeFinset → ZMod 2,
          if ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∈
              {ω | ω.desiredEdge = e ∧ query P n ω = q} then
            (protocolMeasure G p).real {{ desiredEdge := e', storedFile := W, clientCoin := c }}
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun W _ ↦ ?_
      have hnot :
          ({ desiredEdge := e', storedFile := W, clientCoin := c } : ProtocolOutcome G) ∉
            {ω | ω.desiredEdge = e ∧ query P n ω = q} :=
        fun h ↦ hnotW W h
      simp only [hnot, ↓reduceIte]
    rw [hlhs0, hrhs0, zero_mul]

/-- Marginal conditional parity law for $(Q_n, A_n)$ obtained by summing over $\theta$. -/
theorem prob_query_response (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (q : ↥(G.neighborFinset n) → ZMod 2) (a : ZMod 2) :
    (protocolMeasure G p).real {ω | query P n ω = q ∧ response P n ω = a} =
      (protocolMeasure G p).real {ω | query P n ω = q} *
        (if q = 0 then (if a = 0 then 1 else 0) else 1 / 2) := by
  have : IsProbabilityMeasure (protocolMeasure G p) := isProbabilityMeasure_protocolMeasure hE hp
  have hpart₁ : {ω : ProtocolOutcome G | query P n ω = q ∧ response P n ω = a} =
      ⋃ e : ↥G.edgeFinset,
        {ω | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} := by
    ext ω
    simp
  have hdisj₁ : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ query P n ω = q ∧
          response P n ω = a}
        {ω : ProtocolOutcome G | ω.desiredEdge = e₂ ∧ query P n ω = q ∧ response P n ω = a} := by
    intro e₁ e₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hpart₂ : {ω : ProtocolOutcome G | query P n ω = q} =
      ⋃ e : ↥G.edgeFinset, {ω | ω.desiredEdge = e ∧ query P n ω = q} := by
    ext ω
    simp
  have hdisj₂ : Pairwise fun e₁ e₂ : ↥G.edgeFinset ↦
      Disjoint {ω : ProtocolOutcome G | ω.desiredEdge = e₁ ∧ query P n ω = q}
        {ω : ProtocolOutcome G | ω.desiredEdge = e₂ ∧ query P n ω = q} := by
    intro e₁ e₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hpart₁, hpart₂, Measure.real, Measure.real,
    measure_iUnion hdisj₁ fun _ ↦ .of_discrete,
    measure_iUnion hdisj₂ fun _ ↦ .of_discrete,
    tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact prob_desiredEdge_query_response P hE hp n e q a

end JointLaws

end Papers.arxiv_2607_21014
